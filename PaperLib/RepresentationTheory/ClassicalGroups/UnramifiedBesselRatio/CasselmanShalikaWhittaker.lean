module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete

import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Casselman–Shalika Spherical Whittaker Formula and Unramified Rankin–Selberg Ratios

Formalizes the Casselman–Shalika formula for unramified spherical Whittaker functions on
$\mathrm{GL}_m(F)$, connecting polynomial and Laurent Schur character evaluations from
`PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant` and `TauCeti` to
Casselman–Shalika unipotent normalization factors, Weyl-orbit invariance, spherical Hecke
eigenrelations, Jacquet–Piatetski-Shapiro–Shalika rank-$1$ and general-rank torus integrals,
Jacquet's $\mathrm{GL}_2 \times \mathrm{GL}_2$ Rankin–Selberg convolution, and the unramified
adjoint $L$-factor Bessel ratio identity of Harris (2014) and Liu (2016).

## Main declarations

* **Schur and complete homogeneous evaluations**: `schurEval`, `schurEval_mul_glWeylDenom`,
  `completeSymPoly`, `completeSymPoly_cons_succ`, `oneRowDiagram`, `schurEval_oneRowDiagram`,
  `completeSymPoly_two_eq_sum`, `completeSymPoly_two_eq_div`, `completeSymPoly_two_add_two`,
  `twoRowDiagram`, `schurEval_twoRowDiagram_eq_mul_completeSymPoly`,
  `schurEval_twoRowDiagram_eq_sum`, `schurEval_twoRowDiagram_eq_div`.
* **Casselman–Shalika unipotent factor and Steinberg degeneracy**: `casselmanShalikaFactor`,
  `casselmanShalikaFactor_two`, `casselmanShalikaFactor_eq_zero_iff`,
  `casselmanShalikaFactor_ne_zero_of_unit_norm`, `casselmanShalikaFactor_eq_zero_of_steinberg_pair`,
  `casselmanShalikaFactor_two_eq_zero_of_steinberg`,
  `casselmanShalikaFactor_two_swap_steinberg_ne_zero`.
* **Dominant coweights, half-modulus, and Laurent Schur characters**: `IsDominantCoweight`,
  `halfModulusExp`, `modulusHalf`, `dominantSchurEval`, `dominantSchurEval_mul_glWeylDenom`,
  `dominantSchurEval_comp_perm`, `dominantSchurEval_fin_one`, `dominantSchurEval_fin_two`.
* **Normalized and unnormalized spherical Whittaker functions and Hecke eigenrelations**:
  `sphericalWhittakerNorm`, `sphericalWhittakerCS`, `sphericalWhittakerNorm_comp_perm`,
  `sphericalWhittakerNorm_mul_glWeylDenom`, `sphericalWhittakerCS_eq_zero_of_steinberg`,
  `sphericalWhittakerNorm_fin_one_hecke`, `sphericalWhittakerNorm_fin_two_hecke_dominant`,
  `sphericalWhittakerNorm_fin_two_hecke_nat`, `sphericalWhittakerCS_fin_two_hecke_nat`,
  `sphericalWhittakerNorm_fin_two_hecke_neg_one_lhs_eq_one`.
* **General-rank $\mathrm{GL}_1 \times \mathrm{GL}_m$ generating series and JPSS integrals**:
  `localEulerFactorGL`, `hasSum_pow_mul_completeSymPoly`, `tsum_pow_mul_completeSymPoly`,
  `embedFirstCoweight`, `tsum_jpss_gl1_gl2_nat`, `tsum_jpss_gl1_gl2_int`,
  `tsum_jpss_gl1_gl2_cs_int`, `tsum_jpss_gl1_glm_int`.
* **$\mathrm{GL}_2 \times \mathrm{GL}_2$ Rankin–Selberg, Cauchy identity, and Bessel ratios**:
  `rankinSelbergEulerGL2`, `tsum_completeSymPoly_two_mul`, `tsum_jacquet_rankinSelberg_gl2_nat`,
  `tsum_jacquet_rankinSelberg_gl2_int`, `tsum_twoRowDiagram_schurEval_cauchy`,
  `tsum_sphericalWhittakerNorm_contragredient_inner`,
  `tsum_sphericalWhittakerCS_contragredient_inner`, `unramifiedBesselWhittakerQuotientGL2`,
  `tsum_completeSymPoly_two_ones_half`, `tsum_twoRowDiagram_cauchy_ones_half`,
  `casselmanShalikaFactor_steinberg_witness`.

## References

* W. Casselman and J. Shalika, *The unramified principal series of $p$-adic groups. II. The
  Whittaker function*, Compositio Math. **41** (1980), 207–231.
* R. N. Harris, *The refined Gross–Prasad conjecture for unitary groups*, Int. Math. Res. Not.
  IMRN **2014** (2014), 303–389, §2.4.
* Y. Liu, *Refined global Gan–Gross–Prasad conjecture for Bessel periods*, J. Reine Angew. Math.
  **717** (2016), 133–194, §2.2 and §3.4.
-/

@[expose] public section

namespace ClassicalGroups.UnramifiedBesselRatio.CasselmanShalikaWhittaker

open Finset MvPolynomial

/-! ## Section 1: Schur Polynomial Evaluations and Complete Homogeneous Recurrences -/

/-- Evaluation `s_μ(α)` of `TauCeti.diagramSchurPoly m ℂ μ` at `α : Fin m → ℂ`. -/
noncomputable def schurEval {m : ℕ} (μ : YoungDiagram) (α : Fin m → ℂ) : ℂ :=
  MvPolynomial.eval α (TauCeti.diagramSchurPoly m ℂ μ)

private theorem bot_colLen_zero : (⊥ : YoungDiagram).colLen 0 = 0 :=
  Nat.eq_zero_of_not_pos fun h => YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)

private theorem bot_rowLen (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun h => YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)

/-- At the empty Young diagram `⊥`, `schurEval ⊥ α = 1` in any rank `m`. -/
@[simp] theorem schurEval_bot {m : ℕ} (α : Fin m → ℂ) : schurEval ⊥ α = 1 := by
  rw [schurEval, TauCeti.diagramSchurPoly_bot, map_one]

/-- `schurEval μ α` vanishes whenever `μ` has strictly more than `m` rows. -/
theorem schurEval_eq_zero_of_lt_colLen {m : ℕ} {μ : YoungDiagram} (hμ : m < μ.colLen 0)
    (α : Fin m → ℂ) : schurEval μ α = 0 := by
  rw [schurEval, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hμ, map_zero]

/-- Weyl-group (`Equiv.Perm (Fin m)`) permutation invariance of `schurEval`. -/
theorem schurEval_comp_perm {m : ℕ} (μ : YoungDiagram) (α : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    schurEval μ (α ∘ ⇑σ) = schurEval μ α := by
  have hsym : MvPolynomial.rename (σ : Fin m ≃ Fin m) (TauCeti.diagramSchurPoly m ℂ μ) =
      TauCeti.diagramSchurPoly m ℂ μ := TauCeti.isSymmetric_diagramSchurPoly m ℂ μ σ
  rw [schurEval, ← MvPolynomial.eval_rename, hsym, schurEval]

/-- Homogeneity of `schurEval`: scaling Satake parameters by `c` scales `s_μ(α)` by `c ^ μ.card`. -/
theorem schurEval_const_mul {m : ℕ} (μ : YoungDiagram) (c : ℂ) (α : Fin m → ℂ) :
    schurEval μ (fun i => c * α i) = c ^ μ.card * schurEval μ α := by
  rw [schurEval, schurEval]
  exact (TauCeti.isHomogeneous_diagramSchurPoly (N := m) (R := ℂ) (μ := μ)).eval₂_const_mul
    (RingHom.id ℂ) α c

/-- Bridge to the `GL(m, ℂ)` polynomial Weyl character `TauCeti.weylFDRepOfShape`. -/
theorem schurEval_eq_char_weylFDRepOfShape {m : ℕ} (μ : YoungDiagram) (α : Fin m → ℂˣ) :
    schurEval μ (fun i => (α i : ℂ)) =
      (TauCeti.weylFDRepOfShape ℂ m μ).character (TauCeti.diagGL α) :=
  (TauCeti.char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly ℂ m μ α).symm

/-- Division-free bialternant bridge for `schurEval` via `WeylCharacter.Bialternant`. -/
theorem schurEval_mul_glWeylDenom {m : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ m)
    (α : Fin m → ℂˣ) :
    schurEval μ (fun i => (α i : ℂ)) * TauCeti.glWeylDenom m α =
      TauCeti.glWeylNum m (TauCeti.weightOfShape m μ).1 α := by
  rw [schurEval_eq_char_weylFDRepOfShape,
    ← TauCeti.char_rationalWeylFDRep_weightOfShape_diagonal ℂ m hμ α,
    TauCeti.char_rationalWeylFDRep_diagGL_mul_glWeylDenom]

/-- Evaluation `h_k(α)` of the degree-`k` complete homogeneous symmetric polynomial on `Fin m`. -/
noncomputable def completeSymPoly (m k : ℕ) (α : Fin m → ℂ) : ℂ :=
  MvPolynomial.eval α (MvPolynomial.hsymm (Fin m) ℂ k)

@[simp] theorem completeSymPoly_zero_right (m : ℕ) (α : Fin m → ℂ) : completeSymPoly m 0 α = 1 := by
  rw [completeSymPoly, MvPolynomial.hsymm_zero, map_one]

@[simp] theorem completeSymPoly_zero_left_succ (k : ℕ) (α : Fin 0 → ℂ) :
    completeSymPoly 0 (k + 1) α = 0 := by
  rw [completeSymPoly, TauCeti.eval_hsymm]
  exact Fintype.sum_empty _

@[simp] theorem completeSymPoly_one_right (m : ℕ) (α : Fin m → ℂ) :
    completeSymPoly m 1 α = ∑ i : Fin m, α i := by
  rw [completeSymPoly, MvPolynomial.hsymm_one, map_sum]
  exact Finset.sum_congr rfl fun i _ => eval_X i

/-- Permutation symmetry of `completeSymPoly`. -/
theorem completeSymPoly_comp_perm (m k : ℕ) (α : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    completeSymPoly m k (α ∘ ⇑σ) = completeSymPoly m k α := by
  have hsym : MvPolynomial.rename (σ : Fin m ≃ Fin m) (MvPolynomial.hsymm (Fin m) ℂ k) =
      MvPolynomial.hsymm (Fin m) ℂ k := MvPolynomial.hsymm_isSymmetric (Fin m) ℂ k σ
  rw [completeSymPoly, ← MvPolynomial.eval_rename, hsym, completeSymPoly]

/-- Homogeneity of `completeSymPoly`: `h_k(c • α) = c ^ k * h_k(α)`. -/
theorem completeSymPoly_const_mul (m k : ℕ) (c : ℂ) (α : Fin m → ℂ) :
    completeSymPoly m k (fun i => c * α i) = c ^ k * completeSymPoly m k α := by
  rw [completeSymPoly, completeSymPoly]
  exact (MvPolynomial.isHomogeneous_hsymm (σ := Fin m) (R := ℂ) k).eval₂_const_mul
    (RingHom.id ℂ) α c

/-- Single-row Young diagram `(k)` with `k` boxes in row `0` and no further rows. -/
def oneRowDiagram (k : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![k]
    (show Antitone ![k] from fun i j _ => by rw [Subsingleton.elim i j])

@[simp] theorem rowLen_oneRowDiagram_zero (k : ℕ) : (oneRowDiagram k).rowLen 0 = k := by
  simpa [oneRowDiagram] using YoungDiagram.rowLen_ofRowLensFin ![k]
    (show Antitone ![k] from fun i j _ => by rw [Subsingleton.elim i j]) 0

@[simp] theorem rowLen_oneRowDiagram_succ (k n : ℕ) : (oneRowDiagram k).rowLen (n + 1) = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![k] _ (Nat.succ_pos n)

@[simp] theorem card_oneRowDiagram (k : ℕ) : (oneRowDiagram k).card = k := by
  rw [oneRowDiagram, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_one]
  rfl

theorem colLen_oneRowDiagram_le_one (k : ℕ) : (oneRowDiagram k).colLen 0 ≤ 1 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le ![k] _

/-- `schurEval` at the single-row diagram `(k)` equals `completeSymPoly m k`. -/
@[simp] theorem schurEval_oneRowDiagram {m : ℕ} (k : ℕ) (α : Fin m → ℂ) :
    schurEval (oneRowDiagram k) α = completeSymPoly m k α := by
  rw [schurEval, TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one
    (colLen_oneRowDiagram_le_one k), card_oneRowDiagram, completeSymPoly]

/-- Variable-peeling convolution identity `h_k(α_0, α') = ∑_{p + q = k} α_0^p h_q(α')`. -/
theorem completeSymPoly_succ_eq_sum_antidiagonal (m k : ℕ) (α : Fin (m + 1) → ℂ) :
    completeSymPoly (m + 1) k α =
      ∑ p ∈ Finset.antidiagonal k, α 0 ^ p.1 * completeSymPoly m p.2 (Fin.tail α) := by
  have hps := TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (S := ℂ) α
  have hps_tail := TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (S := ℂ) (Fin.tail α)
  rw [Fin.prod_univ_succ] at hps
  have hsplit : PowerSeries.mk
      (fun n => MvPolynomial.aeval α (MvPolynomial.hsymm (Fin (m + 1)) ℂ n)) =
      (PowerSeries.mk fun n => α 0 ^ n) *
        PowerSeries.mk (fun n => MvPolynomial.aeval (Fin.tail α) (MvPolynomial.hsymm (Fin m) ℂ n))
      := by
    rw [hps, hps_tail]
    rfl
  have hcoeff := congrArg (PowerSeries.coeff k) hsplit
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hcoeff
  simpa [completeSymPoly, MvPolynomial.aeval_eq_eval] using hcoeff

/-- Fundamental recurrence `h_{k+1}(α_0, α') = α_0 * h_k(α_0, α') + h_{k+1}(α')`. -/
theorem completeSymPoly_succ_succ (m k : ℕ) (α : Fin (m + 1) → ℂ) :
    completeSymPoly (m + 1) (k + 1) α =
      α 0 * completeSymPoly (m + 1) k α + completeSymPoly m (k + 1) (Fin.tail α) := by
  rw [completeSymPoly_succ_eq_sum_antidiagonal m (k + 1) α, Finset.Nat.sum_antidiagonal_succ,
    pow_zero, one_mul, add_comm, completeSymPoly_succ_eq_sum_antidiagonal m k α, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pow_succ']
  ring

/-- `Fin.cons` form of the recurrence `h_{k+1}(α_0, α') = α_0 * h_k(α_0, α') + h_{k+1}(α')`. -/
@[simp] theorem completeSymPoly_cons_succ (m k : ℕ) (α₀ : ℂ) (α' : Fin m → ℂ) :
    completeSymPoly (m + 1) (k + 1) (Fin.cons α₀ α') =
      α₀ * completeSymPoly (m + 1) k (Fin.cons α₀ α') + completeSymPoly m (k + 1) α' := by
  simpa using completeSymPoly_succ_succ m k (Fin.cons α₀ α')

/-- Explicit rank-1 evaluation `completeSymPoly 1 k α = α 0 ^ k`. -/
@[simp] theorem completeSymPoly_one_left (k : ℕ) (α : Fin 1 → ℂ) :
    completeSymPoly 1 k α = α 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [completeSymPoly_succ_succ 0 k α, ih, completeSymPoly_zero_left_succ, add_zero, pow_succ']

/-- Explicit rank-1 Schur evaluation: for `μ.colLen 0 ≤ 1`, `s_μ(α₀) = α₀ ^ μ.rowLen 0`. -/
theorem schurEval_fin_one {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 1) (α : Fin 1 → ℂ) :
    schurEval μ α = α 0 ^ μ.rowLen 0 := by
  have hcard : μ.card = μ.rowLen 0 := by simpa using YoungDiagram.card_eq_sum_range_rowLen μ hμ
  rw [schurEval, TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one hμ, hcard,
    ← completeSymPoly, completeSymPoly_one_left]

/-- Explicit rank-2 complete homogeneous evaluation `∑_{j=0}^k α_0^j α_1^{k-j}`. -/
theorem completeSymPoly_two_eq_sum (k : ℕ) (α : Fin 2 → ℂ) :
    completeSymPoly 2 k α = ∑ j ∈ Finset.range (k + 1), α 0 ^ j * α 1 ^ (k - j) :=
  TauCeti.eval_hsymm_fin_two α k

/-- Rank-2 one-step recurrence `h_{k+1}(α_0, α_1) = α_0 * h_k(α_0, α_1) + α_1 ^ (k + 1)`. -/
theorem completeSymPoly_two_succ (k : ℕ) (α : Fin 2 → ℂ) :
    completeSymPoly 2 (k + 1) α = α 0 * completeSymPoly 2 k α + α 1 ^ (k + 1) := by
  rw [completeSymPoly_succ_succ 1 k α, completeSymPoly_one_left]
  rfl

/-- Division-free bialternant identity `(α 0 - α 1) * h_k(α_0, α_1) = α_0^{k+1} - α_1^{k+1}`. -/
theorem sub_mul_completeSymPoly_two (k : ℕ) (α : Fin 2 → ℂ) :
    (α 0 - α 1) * completeSymPoly 2 k α = α 0 ^ (k + 1) - α 1 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [completeSymPoly_two_succ]
    linear_combination α 0 * ih

/-- Quotient form of `completeSymPoly 2 k` when `α 0 ≠ α 1`. -/
theorem completeSymPoly_two_eq_div {k : ℕ} {α : Fin 2 → ℂ} (hne : α 0 ≠ α 1) :
    completeSymPoly 2 k α = (α 0 ^ (k + 1) - α 1 ^ (k + 1)) / (α 0 - α 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
  exact sub_mul_completeSymPoly_two k α

/-- Confluent evaluation `completeSymPoly 2 k ![z, z] = (k + 1) * z ^ k`. -/
@[simp] theorem completeSymPoly_two_same (k : ℕ) (z : ℂ) :
    completeSymPoly 2 k ![z, z] = (k + 1 : ℂ) * z ^ k := by
  rw [completeSymPoly_two_eq_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (![z, z] : Fin 2 → ℂ) 0 ^ j * (![z, z] : Fin 2 → ℂ) 1 ^ (k - j) = z ^ k := fun j hj => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_add]
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

/-- Three-term Hecke recurrence `h_{k+2}(α) + α_0 α_1 h_k(α) = (α_0 + α_1) h_{k+1}(α)`. -/
theorem completeSymPoly_two_add_two (k : ℕ) (α : Fin 2 → ℂ) :
    completeSymPoly 2 (k + 2) α + α 0 * α 1 * completeSymPoly 2 k α =
      (α 0 + α 1) * completeSymPoly 2 (k + 1) α := by
  rw [completeSymPoly_two_succ (k + 1) α, completeSymPoly_two_succ k α]
  ring

private theorem antitone_pair_of_le {α : Type*} [Preorder α] {a b : α} (hab : b ≤ a) :
    Antitone (![a, b] : Fin 2 → α) := fun i j hij => by
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hab
  · fin_cases j
    · exact absurd hij (by decide)
    · exact le_rfl

/-- Two-row Young diagram `(a, b)` for `b ≤ a`. -/
def twoRowDiagram (a b : ℕ) (hab : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![a, b] (show Antitone ![a, b] from fun i j hij => by
    fin_cases i
    · fin_cases j
      · exact le_rfl
      · exact hab
    · fin_cases j
      · exact absurd hij (by decide)
      · exact le_rfl)

@[simp] theorem rowLen_twoRowDiagram_zero (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).rowLen 0 = a := YoungDiagram.rowLen_ofRowLensFin ![a, b] _ 0

@[simp] theorem rowLen_twoRowDiagram_one (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).rowLen 1 = b := YoungDiagram.rowLen_ofRowLensFin ![a, b] _ 1

@[simp] theorem card_twoRowDiagram (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).card = a + b := by
  rw [twoRowDiagram, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
  rfl

theorem colLen_twoRowDiagram_le_two (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).colLen 0 ≤ 2 := YoungDiagram.colLen_zero_ofRowLensFin_le ![a, b] _

/-- Two-row Schur evaluation `s_{(a, b)}(α_0, α_1) = (α_0 α_1)^b * h_{a-b}(α_0, α_1)`. -/
theorem schurEval_twoRowDiagram_eq_mul_completeSymPoly {a b : ℕ} (hab : b ≤ a) (α : Fin 2 → ℂ) :
    schurEval (twoRowDiagram a b hab) α = (α 0 * α 1) ^ b * completeSymPoly 2 (a - b) α := by
  have h1 : (oneRowDiagram (a - b)).colLen 0 ≤ 2 :=
    (colLen_oneRowDiagram_le_one (a - b)).trans (by decide)
  have hrows :
      ∀ j < 2, (twoRowDiagram a b hab).rowLen j = (oneRowDiagram (a - b)).rowLen j + b := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
    · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj0
      rw [rowLen_twoRowDiagram_zero, rowLen_oneRowDiagram_zero, Nat.sub_add_cancel hab]
    · rw [rowLen_twoRowDiagram_one, rowLen_oneRowDiagram_succ, zero_add]
  rw [schurEval, TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add ℂ h1
    (colLen_twoRowDiagram_le_two a b hab) hrows, map_mul, map_pow, map_prod, Fin.prod_univ_two,
    eval_X, eval_X, ← schurEval, schurEval_oneRowDiagram]

/-- Explicit monomial sum for `s_{(a, b)}(α_0, α_1)`. -/
theorem schurEval_twoRowDiagram_eq_sum {a b : ℕ} (hab : b ≤ a) (α : Fin 2 → ℂ) :
    schurEval (twoRowDiagram a b hab) α =
      (α 0 * α 1) ^ b * ∑ j ∈ Finset.range (a - b + 1), α 0 ^ j * α 1 ^ (a - b - j) := by
  rw [schurEval_twoRowDiagram_eq_mul_completeSymPoly hab, completeSymPoly_two_eq_sum]

/-- Division-free bialternant identity for `s_{(a, b)}(α_0, α_1)`. -/
theorem sub_mul_schurEval_twoRowDiagram {a b : ℕ} (hab : b ≤ a) (α : Fin 2 → ℂ) :
    (α 0 - α 1) * schurEval (twoRowDiagram a b hab) α =
      α 0 ^ (a + 1) * α 1 ^ b - α 0 ^ b * α 1 ^ (a + 1) := by
  rw [schurEval_twoRowDiagram_eq_mul_completeSymPoly hab]
  calc (α 0 - α 1) * ((α 0 * α 1) ^ b * completeSymPoly 2 (a - b) α)
      = α 0 ^ b * α 1 ^ b * (α 0 ^ (a - b + 1) - α 1 ^ (a - b + 1)) := by
        rw [← sub_mul_completeSymPoly_two]
        ring
    _ = α 0 ^ (b + (a - b + 1)) * α 1 ^ b - α 0 ^ b * α 1 ^ (b + (a - b + 1)) := by
        simp only [pow_add]
        ring
    _ = α 0 ^ (a + 1) * α 1 ^ b - α 0 ^ b * α 1 ^ (a + 1) := by
        rw [show b + (a - b + 1) = a + 1 by omega]

/-- Quotient bialternant formula for `s_{(a, b)}(α_0, α_1)` when `α 0 ≠ α 1`. -/
theorem schurEval_twoRowDiagram_eq_div {a b : ℕ} (hab : b ≤ a) {α : Fin 2 → ℂ} (hne : α 0 ≠ α 1) :
    schurEval (twoRowDiagram a b hab) α =
      (α 0 ^ (a + 1) * α 1 ^ b - α 0 ^ b * α 1 ^ (a + 1)) / (α 0 - α 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
  exact sub_mul_schurEval_twoRowDiagram hab α

/-- Confluent evaluation of `s_{(a, b)}` at `![z, z]`. -/
@[simp] theorem schurEval_twoRowDiagram_same {a b : ℕ} (hab : b ≤ a) (z : ℂ) :
    schurEval (twoRowDiagram a b hab) ![z, z] = ((a - b : ℕ) + 1 : ℂ) * z ^ (a + b) := by
  rw [schurEval_twoRowDiagram_eq_mul_completeSymPoly hab, completeSymPoly_two_same]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (z * z) ^ b * (((a - b : ℕ) + 1 : ℂ) * z ^ (a - b))
      = ((a - b : ℕ) + 1 : ℂ) * (z ^ (2 * b) * z ^ (a - b)) := by ring
    _ = ((a - b : ℕ) + 1 : ℂ) * z ^ (a + b) := by
        rw [← pow_add, show 2 * b + (a - b) = a + b by omega]

/-! ## Section 2: Casselman–Shalika Unipotent Prefactor and Steinberg Degeneracy -/

/-- Unramified Casselman–Shalika unipotent prefactor `∏_{0 ≤ i < j < m} (1 - q⁻¹ α_i α_j⁻¹)`. -/
noncomputable def casselmanShalikaFactor (qInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ) : ℂ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - qInv * (α i : ℂ) * ((α j)⁻¹ : ℂ))

@[simp] theorem casselmanShalikaFactor_zero_rank (qInv : ℂ) (α : Fin 0 → ℂˣ) :
    casselmanShalikaFactor qInv α = 1 := by simp [casselmanShalikaFactor]

@[simp] theorem casselmanShalikaFactor_one_rank (qInv : ℂ) (α : Fin 1 → ℂˣ) :
    casselmanShalikaFactor qInv α = 1 := by
  rw [casselmanShalikaFactor, Fin.prod_univ_one,
    show Finset.Ioi (0 : Fin 1) = ∅ by decide, Finset.prod_empty]

@[simp] theorem casselmanShalikaFactor_zero_qInv {m : ℕ} (α : Fin m → ℂˣ) :
    casselmanShalikaFactor 0 α = 1 := by simp [casselmanShalikaFactor]

/-- Explicit rank-2 Casselman–Shalika prefactor `1 - q⁻¹ α_0 α_1⁻¹`. -/
theorem casselmanShalikaFactor_two (qInv : ℂ) (α : Fin 2 → ℂˣ) :
    casselmanShalikaFactor qInv α = 1 - qInv * (α 0 : ℂ) * ((α 1)⁻¹ : ℂ) := by
  rw [casselmanShalikaFactor, Fin.prod_univ_two,
    show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  simp

/-- Projective (`PGL_m`) central-twist invariance of `casselmanShalikaFactor`. -/
@[simp] theorem casselmanShalikaFactor_scale (qInv : ℂ) {m : ℕ} (c : ℂˣ) (α : Fin m → ℂˣ) :
    casselmanShalikaFactor qInv (fun i => c * α i) = casselmanShalikaFactor qInv α := by
  rw [casselmanShalikaFactor, casselmanShalikaFactor]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have hc : (c : ℂ) * (c : ℂ)⁻¹ = 1 := mul_inv_cancel₀ c.ne_zero
  rw [Units.val_mul, Units.val_mul, mul_inv_rev]
  linear_combination -(qInv * (α i : ℂ) * (α j : ℂ)⁻¹) * hc

/-- Vanishing criterion: `casselmanShalikaFactor qInv α = 0` iff `∃ i < j, qInv * α_i = α_j`. -/
theorem casselmanShalikaFactor_eq_zero_iff (qInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ) :
    casselmanShalikaFactor qInv α = 0 ↔
      ∃ i : Fin m, ∃ j ∈ Finset.Ioi i, qInv * (α i : ℂ) = (α j : ℂ) := by
  rw [casselmanShalikaFactor]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  refine ⟨fun ⟨i, j, hij, h⟩ => ⟨i, j, hij, ?_⟩, fun ⟨i, j, hij, h⟩ => ⟨i, j, hij, ?_⟩⟩
  · simpa [mul_assoc, inv_mul_cancel₀ (α j).ne_zero] using congrArg (· * (α j : ℂ)) h.symm
  · rw [h, mul_inv_cancel₀ (α j).ne_zero]

private theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h0 => by
  rw [(sub_eq_zero.mp h0).symm, norm_one] at hw
  exact lt_irrefl 1 hw

/-- Non-vanishing of `casselmanShalikaFactor` when every positive-root ratio has norm `< 1`. -/
theorem casselmanShalikaFactor_ne_zero_of_norm_lt_one {qInv : ℂ} {m : ℕ} {α : Fin m → ℂˣ}
    (h : ∀ i j : Fin m, i < j → ‖qInv * (α i : ℂ) * ((α j)⁻¹ : ℂ)‖ < 1) :
    casselmanShalikaFactor qInv α ≠ 0 := by
  rw [casselmanShalikaFactor, Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  exact fun j hj => one_sub_ne_zero_of_norm_lt_one (h i j (Finset.mem_Ioi.mp hj))

/-- Tempered non-vanishing: when `‖qInv‖ < 1` and `∀ i, ‖α_i‖ = 1`, `casselmanShalikaFactor ≠ 0`. -/
theorem casselmanShalikaFactor_ne_zero_of_unit_norm {qInv : ℂ} (hq : ‖qInv‖ < 1) {m : ℕ}
    {α : Fin m → ℂˣ} (hα : ∀ i : Fin m, ‖(α i : ℂ)‖ = 1) :
    casselmanShalikaFactor qInv α ≠ 0 := by
  refine casselmanShalikaFactor_ne_zero_of_norm_lt_one fun i j _ => ?_
  rw [norm_mul, norm_mul, norm_inv, hα i, hα j, inv_one, mul_one, mul_one]
  exact hq

/-- **Steinberg / Iwahori reducibility degeneracy (general rank)**: whenever `i < j`,
`α_i = q * α_j`, and `qInv * q = 1`, `casselmanShalikaFactor qInv α = 0`. -/
theorem casselmanShalikaFactor_eq_zero_of_steinberg_pair {qInv q : ℂ} (hq : qInv * q = 1)
    {m : ℕ} {α : Fin m → ℂˣ} {i j : Fin m} (hij : i < j) (hstein : (α i : ℂ) = q * (α j : ℂ)) :
    casselmanShalikaFactor qInv α = 0 := by
  rw [casselmanShalikaFactor_eq_zero_iff]
  exact ⟨i, j, Finset.mem_Ioi.mpr hij, by rw [hstein, ← mul_assoc, hq, one_mul]⟩

/-- **Rank-2 Steinberg degeneracy (`α_0 = q α_1`)**: `casselmanShalikaFactor qInv α = 0`. -/
theorem casselmanShalikaFactor_two_eq_zero_of_steinberg {qInv q : ℂ} (hq : qInv * q = 1)
    {α : Fin 2 → ℂˣ} (hstein : (α 0 : ℂ) = q * (α 1 : ℂ)) :
    casselmanShalikaFactor qInv α = 0 :=
  casselmanShalikaFactor_eq_zero_of_steinberg_pair hq (by decide : (0 : Fin 2) < 1) hstein

/-- Weyl asymmetry at the reflected Steinberg point `α_1 = q α_0`: `1 - qInv ^ 2 ≠ 0`. -/
theorem casselmanShalikaFactor_two_swap_steinberg_ne_zero {qInv q : ℂ} (hq : qInv * q = 1)
    (hq2 : qInv ^ 2 ≠ 1) {α : Fin 2 → ℂˣ} (hswap : (α 1 : ℂ) = q * (α 0 : ℂ)) :
    casselmanShalikaFactor qInv α = 1 - qInv ^ 2 ∧ casselmanShalikaFactor qInv α ≠ 0 := by
  have heval : casselmanShalikaFactor qInv α = 1 - qInv ^ 2 := by
    rw [casselmanShalikaFactor_two]
    have hmul : (α 0 : ℂ) * (α 1 : ℂ)⁻¹ = qInv := by
      apply mul_right_cancel₀ (α 1).ne_zero
      rw [mul_assoc, inv_mul_cancel₀ (α 1).ne_zero, mul_one, hswap]
      linear_combination -(α 0 : ℂ) * hq
    rw [mul_assoc, hmul]
    ring
  exact ⟨heval, heval ▸ sub_ne_zero.mpr hq2.symm⟩

/-! ## Section 3: Dominant Coweights, Half-Modulus Character, and Laurent Schur Evaluations -/

/-- Standard dominant coweight cone `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{m-1}` (`Antitone lam`) for `GL_m(F)`. -/
def IsDominantCoweight {m : ℕ} (lam : Fin m → ℤ) : Prop := Antitone lam

theorem isDominantCoweight_def {m : ℕ} (lam : Fin m → ℤ) :
    IsDominantCoweight lam ↔ Antitone lam := Iff.rfl

/-- Decidability of the dominant coweight cone condition `IsDominantCoweight lam`. -/
scoped instance decidableIsDominantCoweight {m : ℕ} (lam : Fin m → ℤ) :
    Decidable (IsDominantCoweight lam) := by
  rw [isDominantCoweight_def]
  infer_instance

@[scoped simp] theorem isDominantCoweight_zero {m : ℕ} : IsDominantCoweight (0 : Fin m → ℤ) :=
  fun _ _ _ => le_rfl

@[scoped simp] theorem isDominantCoweight_fin_one (lam : Fin 1 → ℤ) : IsDominantCoweight lam :=
  fun i j _ => by rw [Subsingleton.elim i j]

@[simp] theorem isDominantCoweight_fin_two_iff (a b : ℤ) :
    IsDominantCoweight (![a, b] : Fin 2 → ℤ) ↔ b ≤ a :=
  ⟨fun h => h (by decide : (0 : Fin 2) ≤ 1), antitone_pair_of_le⟩

@[simp] theorem isDominantCoweight_shift_iff {m : ℕ} (lam : Fin m → ℤ) (r : ℤ) :
    IsDominantCoweight (fun i => lam i + r) ↔ IsDominantCoweight lam := by
  simp [isDominantCoweight_def, Antitone]

/-- Half-sum pairing `⟨2ρ, λ⟩ = ∑_{0 ≤ i < j < m} (λ_i - λ_j)` for `δ_{B_m}(ϖ^λ)^{1/2}`. -/
def halfModulusExp {m : ℕ} (lam : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, (lam i - lam j)

@[simp] theorem halfModulusExp_zero {m : ℕ} : halfModulusExp (0 : Fin m → ℤ) = 0 := by
  simp [halfModulusExp]

theorem halfModulusExp_add {m : ℕ} (lam₁ lam₂ : Fin m → ℤ) :
    halfModulusExp (lam₁ + lam₂) = halfModulusExp lam₁ + halfModulusExp lam₂ := by
  simp only [halfModulusExp, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

@[simp] theorem halfModulusExp_shift {m : ℕ} (lam : Fin m → ℤ) (r : ℤ) :
    halfModulusExp (fun i => lam i + r) = halfModulusExp lam := by
  simp only [halfModulusExp]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem halfModulusExp_nonneg_of_isDominantCoweight {m : ℕ} {lam : Fin m → ℤ}
    (h : IsDominantCoweight lam) : 0 ≤ halfModulusExp lam :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ hj =>
    sub_nonneg.mpr (h (Finset.mem_Ioi.mp hj).le)

@[simp] theorem halfModulusExp_fin_one (lam : Fin 1 → ℤ) : halfModulusExp lam = 0 := by
  rw [halfModulusExp, Fin.sum_univ_one,
    show Finset.Ioi (0 : Fin 1) = ∅ by decide, Finset.sum_empty]

@[simp] theorem halfModulusExp_fin_two (a b : ℤ) :
    halfModulusExp (![a, b] : Fin 2 → ℤ) = a - b := by
  rw [halfModulusExp, Fin.sum_univ_two,
    show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  simp

/-- Borel half-modulus factor `δ_{B_m}(ϖ^λ)^{1/2} = qHalfInv ^ ⟨2ρ, λ⟩`. -/
noncomputable def modulusHalf (qHalfInv : ℂ) {m : ℕ} (lam : Fin m → ℤ) : ℂ :=
  qHalfInv ^ halfModulusExp lam

@[simp] theorem modulusHalf_zero (qHalfInv : ℂ) {m : ℕ} :
    modulusHalf qHalfInv (0 : Fin m → ℤ) = 1 := by simp [modulusHalf]

@[simp] theorem modulusHalf_shift (qHalfInv : ℂ) {m : ℕ} (lam : Fin m → ℤ) (r : ℤ) :
    modulusHalf qHalfInv (fun i => lam i + r) = modulusHalf qHalfInv lam := by
  rw [modulusHalf, halfModulusExp_shift, modulusHalf]

theorem modulusHalf_add {qHalfInv : ℂ} (hq : qHalfInv ≠ 0) {m : ℕ} (lam₁ lam₂ : Fin m → ℤ) :
    modulusHalf qHalfInv (lam₁ + lam₂) = modulusHalf qHalfInv lam₁ * modulusHalf qHalfInv lam₂ := by
  rw [modulusHalf, halfModulusExp_add, zpow_add₀ hq, modulusHalf, modulusHalf]

@[simp] theorem modulusHalf_fin_one (qHalfInv : ℂ) (lam : Fin 1 → ℤ) :
    modulusHalf qHalfInv lam = 1 := by simp [modulusHalf]

@[simp] theorem modulusHalf_fin_two (qHalfInv : ℂ) (a b : ℤ) :
    modulusHalf qHalfInv (![a, b] : Fin 2 → ℤ) = qHalfInv ^ (a - b) := by simp [modulusHalf]

/-- Laurent Schur evaluation `χ_l(α)` of `l : TauCeti.DominantWeight m` at `α : Fin m → ℂˣ`. -/
noncomputable def dominantSchurEval {m : ℕ} (l : TauCeti.DominantWeight m)
    (α : Fin m → ℂˣ) : ℂ :=
  (((∏ i : Fin m, α i) ^ l.detShift : ℂˣ) : ℂ) * schurEval l.detShiftShape (fun i => (α i : ℂ))

/-- Exact bridge to `TauCeti.rationalWeylFDRep` on the diagonal torus of `GL(m, ℂ)`. -/
theorem dominantSchurEval_eq_char_rationalWeylFDRep {m : ℕ} (l : TauCeti.DominantWeight m)
    (α : Fin m → ℂˣ) :
    dominantSchurEval l α =
      (TauCeti.rationalWeylFDRep ℂ m l).character (TauCeti.diagGL α) :=
  (TauCeti.char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly ℂ m l α).symm

/-- Division-free Weyl character identity for `dominantSchurEval` via `Bialternant`. -/
theorem dominantSchurEval_mul_glWeylDenom {m : ℕ} (l : TauCeti.DominantWeight m)
    (α : Fin m → ℂˣ) :
    dominantSchurEval l α * TauCeti.glWeylDenom m α = TauCeti.glWeylNum m l.1 α := by
  rw [dominantSchurEval_eq_char_rationalWeylFDRep,
    TauCeti.char_rationalWeylFDRep_diagGL_mul_glWeylDenom]

/-- Regular-torus Weyl character quotient formula for `dominantSchurEval`. -/
theorem dominantSchurEval_eq_div_of_injective {m : ℕ} (l : TauCeti.DominantWeight m)
    {α : Fin m → ℂˣ} (hα : Function.Injective α) :
    dominantSchurEval l α = TauCeti.glWeylNum m l.1 α / TauCeti.glWeylDenom m α := by
  rw [dominantSchurEval_eq_char_rationalWeylFDRep,
    TauCeti.char_rationalWeylFDRep_diagGL_eq_div l hα]

@[simp] theorem dominantSchurEval_zero {m : ℕ} (α : Fin m → ℂˣ) :
    dominantSchurEval ⟨0, isDominantCoweight_zero⟩ α = 1 := by
  let z : TauCeti.DominantWeight m := ⟨0, isDominantCoweight_zero⟩
  have hz : z = TauCeti.weightOfShape m ⊥ := by
    ext i
    rw [TauCeti.weightOfShape_apply, bot_rowLen]
    rfl
  change dominantSchurEval z α = 1
  rw [hz, dominantSchurEval_eq_char_rationalWeylFDRep,
    TauCeti.char_rationalWeylFDRep_weightOfShape_diagonal ℂ m
      (bot_colLen_zero.trans_le (Nat.zero_le m)),
    ← schurEval_eq_char_weylFDRepOfShape, schurEval_bot]

/-- At `α = 1`, `dominantSchurEval l 1` equals `TauCeti.weylDimension l`. -/
theorem dominantSchurEval_one_torus {m : ℕ} (l : TauCeti.DominantWeight m) :
    dominantSchurEval l 1 = (TauCeti.weylDimension l : ℂ) := by
  rw [dominantSchurEval_eq_char_rationalWeylFDRep, TauCeti.char_rationalWeylFDRep_diagGL_one]

/-- Central-character equivariance of `dominantSchurEval` under `l.shift r`. -/
theorem dominantSchurEval_shift {m : ℕ} (l : TauCeti.DominantWeight m) (r : ℤ)
    (α : Fin m → ℂˣ) :
    dominantSchurEval (TauCeti.DominantWeight.shift l r) α =
      (((∏ i : Fin m, α i) ^ r : ℂˣ) : ℂ) * dominantSchurEval l α := by
  rw [dominantSchurEval_eq_char_rationalWeylFDRep, dominantSchurEval_eq_char_rationalWeylFDRep,
    TauCeti.char_rationalWeylFDRep_shift_diagonal]

/-- On polynomial weights `TauCeti.weightOfShape m μ`, `dominantSchurEval` is `schurEval`. -/
theorem dominantSchurEval_weightOfShape {m : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ m)
    (α : Fin m → ℂˣ) :
    dominantSchurEval (TauCeti.weightOfShape m μ) α = schurEval μ (fun i => (α i : ℂ)) := by
  rw [dominantSchurEval_eq_char_rationalWeylFDRep,
    TauCeti.char_rationalWeylFDRep_weightOfShape_diagonal ℂ m hμ,
    schurEval_eq_char_weylFDRepOfShape]

/-- Weyl-group (`Equiv.Perm (Fin m)`) permutation invariance of `dominantSchurEval`. -/
theorem dominantSchurEval_comp_perm {m : ℕ} (l : TauCeti.DominantWeight m) (α : Fin m → ℂˣ)
    (σ : Equiv.Perm (Fin m)) :
    dominantSchurEval l (α ∘ ⇑σ) = dominantSchurEval l α := by
  rw [dominantSchurEval, dominantSchurEval]
  have hprod : (∏ i : Fin m, α (σ i)) = ∏ i : Fin m, α i := Equiv.prod_comp σ α
  have hschur := schurEval_comp_perm l.detShiftShape (fun i => (α i : ℂ)) σ
  change (((∏ i : Fin m, α (σ i)) ^ l.detShift : ℂˣ) : ℂ) *
      schurEval l.detShiftShape ((fun i => (α i : ℂ)) ∘ ⇑σ) = _
  rw [hprod, hschur]

/-- Explicit rank-1 Laurent Schur evaluation `χ_{(n)}(α₀) = α₀ ^ n`. -/
@[simp] theorem dominantSchurEval_fin_one (l : TauCeti.DominantWeight 1) (α : Fin 1 → ℂˣ) :
    dominantSchurEval l α = ((α 0 ^ l.1 0 : ℂˣ) : ℂ) := by
  have hl : l = TauCeti.DominantWeight.shift (TauCeti.weightOfShape 1 ⊥) (l.1 0) := by
    ext i
    rw [Subsingleton.elim i 0, TauCeti.DominantWeight.shift_apply, TauCeti.weightOfShape_apply,
      Fin.val_zero, bot_rowLen, Nat.cast_zero, zero_add]
  conv_lhs => rw [hl]
  rw [dominantSchurEval_shift,
    dominantSchurEval_weightOfShape (bot_colLen_zero.trans_le (Nat.zero_le 1)),
    schurEval_bot, mul_one, Fin.prod_univ_one]

private theorem vec2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Explicit rank-2 Laurent Schur evaluation on `![b + k, b]`. -/
theorem dominantSchurEval_fin_two (b : ℤ) (k : ℕ) (α : Fin 2 → ℂˣ) :
    dominantSchurEval ⟨![b + (k : ℤ), b], (isDominantCoweight_fin_two_iff _ _).mpr (by omega)⟩ α =
      (((α 0 * α 1) ^ b : ℂˣ) : ℂ) * completeSymPoly 2 k (fun i => (α i : ℂ)) := by
  let l : TauCeti.DominantWeight 2 :=
    ⟨![b + (k : ℤ), b], (isDominantCoweight_fin_two_iff _ _).mpr (by omega)⟩
  have hl : l = TauCeti.DominantWeight.shift (TauCeti.weightOfShape 2 (oneRowDiagram k)) b :=
    Subtype.ext (vec2_ext (by simp [l, add_comm]) (by simp [l]))
  change dominantSchurEval l α = _
  rw [hl, dominantSchurEval_shift,
    dominantSchurEval_weightOfShape ((colLen_oneRowDiagram_le_one k).trans (by decide)),
    schurEval_oneRowDiagram, Fin.prod_univ_two]

/-! ## Section 4: Normalized & Unnormalized Spherical Whittaker Functions and Hecke Relations -/

/-- Normalized unramified spherical Whittaker function `W^\circ_α(ϖ^λ)`: equals
`modulusHalf qHalfInv λ * dominantSchurEval ⟨λ, h⟩ α` on `IsDominantCoweight λ` and `0` outside. -/
noncomputable def sphericalWhittakerNorm (qHalfInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ)
    (lam : Fin m → ℤ) : ℂ :=
  if h : IsDominantCoweight lam then modulusHalf qHalfInv lam * dominantSchurEval ⟨lam, h⟩ α else 0

/-- Evaluation of `sphericalWhittakerNorm` on the dominant chamber. -/
theorem sphericalWhittakerNorm_of_isDominantCoweight (qHalfInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ)
    {lam : Fin m → ℤ} (h : IsDominantCoweight lam) :
    sphericalWhittakerNorm qHalfInv α lam =
      modulusHalf qHalfInv lam * dominantSchurEval ⟨lam, h⟩ α := by
  simp [sphericalWhittakerNorm, h]

/-- Support vanishing of `sphericalWhittakerNorm` outside the dominant chamber. -/
@[simp] theorem sphericalWhittakerNorm_eq_zero_of_not_isDominantCoweight (qHalfInv : ℂ) {m : ℕ}
    (α : Fin m → ℂˣ) {lam : Fin m → ℤ} (h : ¬ IsDominantCoweight lam) :
    sphericalWhittakerNorm qHalfInv α lam = 0 := by simp [sphericalWhittakerNorm, h]

/-- Unnormalized Casselman–Shalika spherical Whittaker function
`W^{\mathrm{CS}}_α(ϖ^λ) = casselmanShalikaFactor qInv α * sphericalWhittakerNorm qHalfInv α λ`. -/
noncomputable def sphericalWhittakerCS (qInv qHalfInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ)
    (lam : Fin m → ℤ) : ℂ :=
  casselmanShalikaFactor qInv α * sphericalWhittakerNorm qHalfInv α lam

/-- Support vanishing of `sphericalWhittakerCS` outside the dominant chamber. -/
theorem sphericalWhittakerCS_eq_zero_of_not_isDominantCoweight (qInv qHalfInv : ℂ) {m : ℕ}
    (α : Fin m → ℂˣ) {lam : Fin m → ℤ} (h : ¬ IsDominantCoweight lam) :
    sphericalWhittakerCS qInv qHalfInv α lam = 0 := by
  rw [sphericalWhittakerCS, sphericalWhittakerNorm_eq_zero_of_not_isDominantCoweight _ _ h,
    mul_zero]

/-- Normalized identity value `W^\circ_α(ϖ^0) = 1`. -/
@[simp] theorem sphericalWhittakerNorm_zero (qHalfInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ) :
    sphericalWhittakerNorm qHalfInv α (0 : Fin m → ℤ) = 1 := by
  rw [sphericalWhittakerNorm_of_isDominantCoweight _ _ isDominantCoweight_zero, modulusHalf_zero,
    dominantSchurEval_zero, one_mul]

/-- Unnormalized Casselman–Shalika identity value `W^{\mathrm{CS}}_α(ϖ^0) = CS(qInv, α)`. -/
@[simp] theorem sphericalWhittakerCS_zero (qInv qHalfInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ) :
    sphericalWhittakerCS qInv qHalfInv α (0 : Fin m → ℤ) = casselmanShalikaFactor qInv α := by
  rw [sphericalWhittakerCS, sphericalWhittakerNorm_zero, mul_one]

/-- On Young-diagram coweights (`μ.colLen 0 ≤ m`), `W^\circ_α = δ_B^{1/2} * schurEval μ α`. -/
theorem sphericalWhittakerNorm_weightOfShape (qHalfInv : ℂ) {m : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ m) (α : Fin m → ℂˣ) :
    sphericalWhittakerNorm qHalfInv α (TauCeti.weightOfShape m μ).1 =
      modulusHalf qHalfInv (TauCeti.weightOfShape m μ).1 * schurEval μ (fun i => (α i : ℂ)) := by
  rw [sphericalWhittakerNorm_of_isDominantCoweight _ _ (TauCeti.weightOfShape m μ).2,
    dominantSchurEval_weightOfShape hμ α]

/-- Central-character equivariance of `sphericalWhittakerNorm` on all `lam : Fin m → ℤ`. -/
theorem sphericalWhittakerNorm_shift (qHalfInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ)
    (lam : Fin m → ℤ) (r : ℤ) :
    sphericalWhittakerNorm qHalfInv α (fun i => lam i + r) =
      (((∏ i : Fin m, α i) ^ r : ℂˣ) : ℂ) * sphericalWhittakerNorm qHalfInv α lam := by
  by_cases h : IsDominantCoweight lam
  · have hr : IsDominantCoweight (fun i => lam i + r) := (isDominantCoweight_shift_iff lam r).mpr h
    rw [sphericalWhittakerNorm_of_isDominantCoweight _ _ hr,
      sphericalWhittakerNorm_of_isDominantCoweight _ _ h, modulusHalf_shift]
    have hl : (⟨fun i => lam i + r, hr⟩ : TauCeti.DominantWeight m) =
        TauCeti.DominantWeight.shift ⟨lam, h⟩ r := rfl
    rw [hl, dominantSchurEval_shift]
    ring
  · have hr : ¬ IsDominantCoweight (fun i => lam i + r) := by rwa [isDominantCoweight_shift_iff]
    rw [sphericalWhittakerNorm_eq_zero_of_not_isDominantCoweight _ _ hr,
      sphericalWhittakerNorm_eq_zero_of_not_isDominantCoweight _ _ h, mul_zero]

/-- Central-character equivariance of `sphericalWhittakerCS`. -/
theorem sphericalWhittakerCS_shift (qInv qHalfInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ)
    (lam : Fin m → ℤ) (r : ℤ) :
    sphericalWhittakerCS qInv qHalfInv α (fun i => lam i + r) =
      (((∏ i : Fin m, α i) ^ r : ℂˣ) : ℂ) * sphericalWhittakerCS qInv qHalfInv α lam := by
  rw [sphericalWhittakerCS, sphericalWhittakerNorm_shift, sphericalWhittakerCS]
  ring

/-- **Weyl-group symmetry of `sphericalWhittakerNorm`** under `Equiv.Perm (Fin m)`. -/
theorem sphericalWhittakerNorm_comp_perm (qHalfInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ)
    (σ : Equiv.Perm (Fin m)) (lam : Fin m → ℤ) :
    sphericalWhittakerNorm qHalfInv (α ∘ ⇑σ) lam = sphericalWhittakerNorm qHalfInv α lam := by
  by_cases h : IsDominantCoweight lam
  · rw [sphericalWhittakerNorm_of_isDominantCoweight _ _ h,
      sphericalWhittakerNorm_of_isDominantCoweight _ _ h, dominantSchurEval_comp_perm]
  · rw [sphericalWhittakerNorm_eq_zero_of_not_isDominantCoweight _ _ h,
      sphericalWhittakerNorm_eq_zero_of_not_isDominantCoweight _ _ h]

/-- Shintani–Casselman–Shalika bialternant relation on the dominant cone. -/
theorem sphericalWhittakerNorm_mul_glWeylDenom (qHalfInv : ℂ) {m : ℕ} (α : Fin m → ℂˣ)
    {lam : Fin m → ℤ} (h : IsDominantCoweight lam) :
    sphericalWhittakerNorm qHalfInv α lam * TauCeti.glWeylDenom m α =
      modulusHalf qHalfInv lam * TauCeti.glWeylNum m lam α := by
  rw [sphericalWhittakerNorm_of_isDominantCoweight _ _ h, mul_assoc,
    dominantSchurEval_mul_glWeylDenom]

/-- **Steinberg degeneracy of `sphericalWhittakerCS`**: vanishes on all `lam` at `α_i = q α_j`. -/
theorem sphericalWhittakerCS_eq_zero_of_steinberg {qInv q : ℂ} (hq : qInv * q = 1)
    (qHalfInv : ℂ) {m : ℕ} {α : Fin m → ℂˣ} {i j : Fin m} (hij : i < j)
    (hstein : (α i : ℂ) = q * (α j : ℂ)) (lam : Fin m → ℤ) :
    sphericalWhittakerCS qInv qHalfInv α lam = 0 := by
  rw [sphericalWhittakerCS, casselmanShalikaFactor_eq_zero_of_steinberg_pair hq hij hstein,
    zero_mul]

/-- Explicit rank-1 spherical Whittaker formula `W^\circ_α(![n]) = α_0 ^ n`. -/
@[simp] theorem sphericalWhittakerNorm_fin_one (qHalfInv : ℂ) (α : Fin 1 → ℂˣ) (n : ℤ) :
    sphericalWhittakerNorm qHalfInv α ![n] = ((α 0 ^ n : ℂˣ) : ℂ) := by
  rw [sphericalWhittakerNorm_of_isDominantCoweight _ _ (isDominantCoweight_fin_one ![n]),
    modulusHalf_fin_one, one_mul, dominantSchurEval_fin_one]
  rfl

/-- **Rank-1 spherical Hecke eigenrelation**: `W^\circ_α(![n + 1]) = α_0 * W^\circ_α(![n])`. -/
theorem sphericalWhittakerNorm_fin_one_hecke (qHalfInv : ℂ) (α : Fin 1 → ℂˣ) (n : ℤ) :
    sphericalWhittakerNorm qHalfInv α ![n + 1] =
      (α 0 : ℂ) * sphericalWhittakerNorm qHalfInv α ![n] := by
  rw [sphericalWhittakerNorm_fin_one, sphericalWhittakerNorm_fin_one, zpow_add_one,
    Units.val_mul, mul_comm]

/-- Vanishing of rank-2 `sphericalWhittakerNorm` outside the dominant chamber (`a < b`). -/
theorem sphericalWhittakerNorm_fin_two_of_lt (qHalfInv : ℂ) (β : Fin 2 → ℂˣ) {a b : ℤ}
    (hab : a < b) : sphericalWhittakerNorm qHalfInv β ![a, b] = 0 :=
  sphericalWhittakerNorm_eq_zero_of_not_isDominantCoweight _ _ fun h =>
    not_le_of_gt hab ((isDominantCoweight_fin_two_iff a b).mp h)

/-- Boundary vanishing `W^\circ_β(![-1, 0]) = 0` at `k = 0` of the `GL_2` Hecke recurrence. -/
theorem sphericalWhittakerNorm_fin_two_neg_one_zero (qHalfInv : ℂ) (β : Fin 2 → ℂˣ) :
    sphericalWhittakerNorm qHalfInv β ![-1, 0] = 0 :=
  sphericalWhittakerNorm_fin_two_of_lt qHalfInv β (by omega)

/-- Explicit rank-2 Whittaker formula `W^\circ_β(![b + k, b]) = qHalfInv^k (β_0 β_1)^b h_k(β)`. -/
theorem sphericalWhittakerNorm_fin_two_add_nat (qHalfInv : ℂ) (β : Fin 2 → ℂˣ) (b : ℤ) (k : ℕ) :
    sphericalWhittakerNorm qHalfInv β ![b + (k : ℤ), b] =
      qHalfInv ^ k * (((β 0 * β 1) ^ b : ℂˣ) : ℂ) * completeSymPoly 2 k (fun i => (β i : ℂ)) := by
  have hdom := (isDominantCoweight_fin_two_iff (b + (k : ℤ)) b).mpr (by omega)
  rw [sphericalWhittakerNorm_of_isDominantCoweight _ _ hdom, modulusHalf_fin_two,
    add_sub_cancel_left, zpow_natCast, dominantSchurEval_fin_two, mul_assoc]

/-- Rank-2 Whittaker evaluation along `(k, 0)`: `W^\circ_β(![k, 0]) = qHalfInv^k h_k(β_0, β_1)`. -/
theorem sphericalWhittakerNorm_fin_two_nat_zero (qHalfInv : ℂ) (β : Fin 2 → ℂˣ) (k : ℕ) :
    sphericalWhittakerNorm qHalfInv β ![(k : ℤ), 0] =
      qHalfInv ^ k * completeSymPoly 2 k (fun i => (β i : ℂ)) := by
  simpa using sphericalWhittakerNorm_fin_two_add_nat qHalfInv β 0 k

/-- Evaluation at `(1, 0)`: `W^\circ_β(![1, 0]) = qHalfInv * (β_0 + β_1)`. -/
theorem sphericalWhittakerNorm_fin_two_one_zero (qHalfInv : ℂ) (β : Fin 2 → ℂˣ) :
    sphericalWhittakerNorm qHalfInv β ![1, 0] = qHalfInv * ((β 0 : ℂ) + (β 1 : ℂ)) := by
  simpa [Fin.sum_univ_two] using sphericalWhittakerNorm_fin_two_nat_zero qHalfInv β 1

/-- **Rank-2 spherical Hecke eigenrelation on the dominant cone** (`b ≤ a`). -/
theorem sphericalWhittakerNorm_fin_two_hecke_dominant (qHalfInv : ℂ) (β : Fin 2 → ℂˣ)
    {a b : ℤ} (hab : b ≤ a) :
    sphericalWhittakerNorm qHalfInv β ![a + 1, b] +
        qHalfInv ^ 2 * sphericalWhittakerNorm qHalfInv β ![a, b + 1] =
      qHalfInv * ((β 0 : ℂ) + (β 1 : ℂ)) * sphericalWhittakerNorm qHalfInv β ![a, b] := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = b + (k : ℤ) := ⟨(a - b).toNat, by omega⟩
  cases k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    have hwall : sphericalWhittakerNorm qHalfInv β ![b, b + 1] = 0 :=
      sphericalWhittakerNorm_fin_two_of_lt qHalfInv β (by omega)
    have h1 : (![b + 1, b] : Fin 2 → ℤ) = ![b + ((1 : ℕ) : ℤ), b] := by simp
    have h0 : (![b, b] : Fin 2 → ℤ) = ![b + ((0 : ℕ) : ℤ), b] := by simp
    rw [hwall, mul_zero, add_zero, h1, h0, sphericalWhittakerNorm_fin_two_add_nat,
      sphericalWhittakerNorm_fin_two_add_nat]
    simp [Fin.sum_univ_two]
    ring
  | succ m =>
    have hL1 : (![b + ((m + 1 : ℕ) : ℤ) + 1, b] : Fin 2 → ℤ) = ![b + ((m + 2 : ℕ) : ℤ), b] :=
      vec2_ext (by simp [add_assoc]) rfl
    have hL2 : (![b + ((m + 1 : ℕ) : ℤ), b + 1] : Fin 2 → ℤ) = ![(b + 1) + (m : ℤ), b + 1] :=
      vec2_ext (by
        simp
        omega) rfl
    rw [hL1, hL2, sphericalWhittakerNorm_fin_two_add_nat,
      sphericalWhittakerNorm_fin_two_add_nat, sphericalWhittakerNorm_fin_two_add_nat,
      zpow_add_one, Units.val_mul, Units.val_mul]
    linear_combination qHalfInv ^ (m + 2) * (((β 0 * β 1) ^ b : ℂˣ) : ℂ) *
      completeSymPoly_two_add_two m (fun i => (β i : ℂ))

/-- **Fundamental `GL_2` spherical Hecke eigenrelation along `(k, 0)`** for all `k : ℕ`
(including `k = 0`, where `W^\circ_β(![-1, 0]) = 0` gives `W^\circ_β(![1, 0])`). -/
theorem sphericalWhittakerNorm_fin_two_hecke_nat (qHalfInv : ℂ) (β : Fin 2 → ℂˣ) (k : ℕ) :
    sphericalWhittakerNorm qHalfInv β ![(k : ℤ) + 1, 0] +
        qHalfInv ^ 2 * ((β 0 : ℂ) * (β 1 : ℂ)) *
          sphericalWhittakerNorm qHalfInv β ![(k : ℤ) - 1, 0] =
      qHalfInv * ((β 0 : ℂ) + (β 1 : ℂ)) * sphericalWhittakerNorm qHalfInv β ![(k : ℤ), 0] := by
  have hshift : (![(k : ℤ), 1] : Fin 2 → ℤ) = fun i => (![(k : ℤ) - 1, 0] : Fin 2 → ℤ) i + 1 :=
    vec2_ext (by simp) (by simp)
  have hterm : sphericalWhittakerNorm qHalfInv β ![(k : ℤ), 1] =
      ((β 0 : ℂ) * (β 1 : ℂ)) * sphericalWhittakerNorm qHalfInv β ![(k : ℤ) - 1, 0] := by
    rw [hshift, sphericalWhittakerNorm_shift, Fin.prod_univ_two, zpow_one, Units.val_mul]
  simpa [hterm, mul_assoc] using
    sphericalWhittakerNorm_fin_two_hecke_dominant qHalfInv β (Int.natCast_nonneg k)

/-- Unnormalized Casselman–Shalika `GL_2` Hecke eigenrelation for all `k : ℕ`. -/
theorem sphericalWhittakerCS_fin_two_hecke_nat {qInv qHalfInv : ℂ} (hq : qInv = qHalfInv ^ 2)
    (β : Fin 2 → ℂˣ) (k : ℕ) :
    sphericalWhittakerCS qInv qHalfInv β ![(k : ℤ) + 1, 0] +
        qInv * ((β 0 : ℂ) * (β 1 : ℂ)) * sphericalWhittakerCS qInv qHalfInv β ![(k : ℤ) - 1, 0] =
      qHalfInv * ((β 0 : ℂ) + (β 1 : ℂ)) * sphericalWhittakerCS qInv qHalfInv β ![(k : ℤ), 0] := by
  simp only [sphericalWhittakerCS, hq]
  linear_combination casselmanShalikaFactor (qHalfInv ^ 2) β *
    sphericalWhittakerNorm_fin_two_hecke_nat qHalfInv β k

/-- Sharpness of `k ≥ 0` in the `GL_2` Whittaker Hecke relation: at `k = -1`, the LHS equals `1`. -/
theorem sphericalWhittakerNorm_fin_two_hecke_neg_one_lhs_eq_one (qHalfInv : ℂ) (β : Fin 2 → ℂˣ) :
    sphericalWhittakerNorm qHalfInv β ![(-1 : ℤ) + 1, 0] +
        qHalfInv ^ 2 * ((β 0 : ℂ) * (β 1 : ℂ)) *
          sphericalWhittakerNorm qHalfInv β ![(-1 : ℤ) - 1, 0] = 1 := by
  have h0 : (![(-1 : ℤ) + 1, 0] : Fin 2 → ℤ) = 0 := vec2_ext (by simp) rfl
  rw [h0, sphericalWhittakerNorm_zero,
    sphericalWhittakerNorm_fin_two_of_lt qHalfInv β (by omega : (-1 : ℤ) - 1 < 0),
    mul_zero, add_zero]

/-! ## Section 5: General-Rank $\mathrm{GL}_1 \times \mathrm{GL}_m$ Generating Series and JPSS
Torus Integrals -/

/-- Unramified local Langlands Euler factor `∏_{j < m} (1 - z β_j)⁻¹` for `GL_1 × GL_m`. -/
noncomputable def localEulerFactorGL (z : ℂ) {m : ℕ} (β : Fin m → ℂ) : ℂ :=
  ∏ j : Fin m, (1 - z * β j)⁻¹

@[simp] theorem localEulerFactorGL_zero_rank (z : ℂ) (β : Fin 0 → ℂ) :
    localEulerFactorGL z β = 1 := by simp [localEulerFactorGL]

@[simp] theorem localEulerFactorGL_fin_one (z : ℂ) (β : Fin 1 → ℂ) :
    localEulerFactorGL z β = (1 - z * β 0)⁻¹ := by simp [localEulerFactorGL]

theorem localEulerFactorGL_fin_two (z : ℂ) (β : Fin 2 → ℂ) :
    localEulerFactorGL z β = ((1 - z * β 0) * (1 - z * β 1))⁻¹ := by
  rw [localEulerFactorGL, Fin.prod_univ_two, ← mul_inv]

theorem localEulerFactorGL_ne_zero {z : ℂ} {m : ℕ} {β : Fin m → ℂ}
    (h : ∀ j : Fin m, ‖z * β j‖ < 1) : localEulerFactorGL z β ≠ 0 := by
  rw [localEulerFactorGL, Finset.prod_ne_zero_iff]
  exact fun j _ => inv_ne_zero (one_sub_ne_zero_of_norm_lt_one (h j))

private theorem pow_mul_completeSymPoly_succ_eq_antidiag (z : ℂ) (m k : ℕ)
    (β : Fin (m + 1) → ℂ) :
    z ^ k * completeSymPoly (m + 1) k β =
      ∑ pq ∈ Finset.antidiagonal k,
        (z * β 0) ^ pq.1 * (z ^ pq.2 * completeSymPoly m pq.2 (Fin.tail β)) := by
  rw [completeSymPoly_succ_eq_sum_antidiagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  rw [← Finset.mem_antidiagonal.mp hpq, pow_add, mul_pow]
  ring

private theorem summable_and_tsum_pow_mul_completeSymPoly (m : ℕ) :
    ∀ {z : ℂ} {β : Fin m → ℂ}, (∀ j : Fin m, ‖z * β j‖ < 1) →
      Summable (fun k : ℕ => ‖z ^ k * completeSymPoly m k β‖) ∧
        (∑' k : ℕ, z ^ k * completeSymPoly m k β) = ∏ j : Fin m, (1 - z * β j)⁻¹ := by
  induction m with
  | zero =>
    intro z β _
    have hfun : (fun k : ℕ => z ^ k * completeSymPoly 0 k β) =
        fun k : ℕ => if k = 0 then (1 : ℂ) else 0 := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp
    have hnorm : (fun k : ℕ => ‖z ^ k * completeSymPoly 0 k β‖) =
        fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      rw [congrFun hfun k]
      split_ifs
      · exact norm_one
      · exact norm_zero
    refine ⟨hnorm ▸ (hasSum_ite_eq 0 (1 : ℝ)).summable, ?_⟩
    rw [hfun, tsum_ite_eq]
    simp
  | succ m ih =>
    intro z β hβ
    obtain ⟨h_tail_norm, h_tail_tsum⟩ := ih (β := Fin.tail β) (fun j => hβ j.succ)
    let f : ℕ → ℂ := fun p => (z * β 0) ^ p
    let g : ℕ → ℂ := fun q => z ^ q * completeSymPoly m q (Fin.tail β)
    have h0_norm : Summable (fun p : ℕ => ‖f p‖) := by
      simp_rw [f, norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hβ 0)
    have h0_tsum : (∑' p : ℕ, f p) = (1 - z * β 0)⁻¹ :=
      (hasSum_geometric_of_norm_lt_one (hβ 0)).tsum_eq
    have hconv : (fun k : ℕ => z ^ k * completeSymPoly (m + 1) k β) =
        fun k : ℕ => ∑ pq ∈ Finset.antidiagonal k, f pq.1 * g pq.2 :=
      funext (pow_mul_completeSymPoly_succ_eq_antidiag z m · β)
    have hcauchy_norm : Summable (fun k : ℕ => ‖∑ pq ∈ Finset.antidiagonal k, f pq.1 * g pq.2‖) :=
      summable_norm_sum_mul_antidiagonal_of_summable_norm h0_norm h_tail_norm
    have hcauchy_tsum : ((∑' p : ℕ, f p) * ∑' q : ℕ, g q) =
        ∑' k : ℕ, ∑ pq ∈ Finset.antidiagonal k, f pq.1 * g pq.2 :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h0_norm h_tail_norm
    have hnorm_eq : (fun k : ℕ => ‖z ^ k * completeSymPoly (m + 1) k β‖) =
        fun k : ℕ => ‖∑ pq ∈ Finset.antidiagonal k, f pq.1 * g pq.2‖ :=
      funext fun k => congrArg norm (congrFun hconv k)
    refine ⟨hnorm_eq ▸ hcauchy_norm, ?_⟩
    rw [hconv, ← hcauchy_tsum, h0_tsum, h_tail_tsum, Fin.prod_univ_succ]
    rfl

/-- Absolute summability of `z ^ k * completeSymPoly m k β` whenever `∀ j, ‖z * β j‖ < 1`. -/
theorem summable_norm_pow_mul_completeSymPoly {m : ℕ} {z : ℂ} {β : Fin m → ℂ}
    (hβ : ∀ j : Fin m, ‖z * β j‖ < 1) :
    Summable (fun k : ℕ => ‖z ^ k * completeSymPoly m k β‖) :=
  (summable_and_tsum_pow_mul_completeSymPoly m hβ).1

/-- **`HasSum` generating-series identity for `completeSymPoly` in arbitrary rank `m`**. -/
theorem hasSum_pow_mul_completeSymPoly {m : ℕ} {z : ℂ} {β : Fin m → ℂ}
    (hβ : ∀ j : Fin m, ‖z * β j‖ < 1) :
    HasSum (fun k : ℕ => z ^ k * completeSymPoly m k β) (∏ j : Fin m, (1 - z * β j)⁻¹) := by
  obtain ⟨hnorm, htsum⟩ := summable_and_tsum_pow_mul_completeSymPoly m hβ
  exact htsum ▸ hnorm.of_norm.hasSum

/-- **Exact `tsum` generating-series identity for `completeSymPoly` in arbitrary rank `m`**,
proved by induction on `m`: `∑' k : ℕ, z^k h_k(β) = ∏_{j < m} (1 - z β_j)⁻¹`. -/
theorem tsum_pow_mul_completeSymPoly {m : ℕ} {z : ℂ} {β : Fin m → ℂ}
    (hβ : ∀ j : Fin m, ‖z * β j‖ < 1) :
    (∑' k : ℕ, z ^ k * completeSymPoly m k β) = ∏ j : Fin m, (1 - z * β j)⁻¹ :=
  (hasSum_pow_mul_completeSymPoly hβ).tsum_eq

private theorem tsum_int_eq_tsum_nat_of_neg_zero {f : ℤ → ℂ} {S : ℂ}
    (hnat : HasSum (fun k : ℕ => f (k : ℤ)) S) (hneg : ∀ n : ℕ, f (-(n + 1 : ℤ)) = 0) :
    (∑' k : ℤ, f k) = S := by
  have hneg_sum : HasSum (fun n : ℕ => f (-(n + 1 : ℤ))) 0 := by
    simp_rw [hneg]
    exact hasSum_zero
  simpa using (HasSum.of_nat_of_neg_add_one hnat hneg_sum).tsum_eq

/-- Coweight `(k, 0, …, 0)` for the JPSS torus embedding `a ↦ diag(a, I_{m-1}) ∈ GL_m(F)`. -/
def embedFirstCoweight (m : ℕ) (k : ℤ) : Fin m → ℤ := fun i => if (i : ℕ) = 0 then k else 0

@[simp] theorem embedFirstCoweight_zero_idx {m : ℕ} (k : ℤ) :
    embedFirstCoweight (m + 1) k 0 = k := rfl

@[simp] theorem embedFirstCoweight_succ_idx {m : ℕ} (k : ℤ) (i : Fin m) :
    embedFirstCoweight (m + 1) k i.succ = 0 := rfl

/-- For rank `m + 2 ≥ 2` and `k < 0`, `sphericalWhittakerNorm` vanishes at `(k, 0, …, 0)`. -/
theorem sphericalWhittakerNorm_embedFirstCoweight_of_neg (qHalfInv : ℂ) {m : ℕ}
    (β : Fin (m + 2) → ℂˣ) {k : ℤ} (hk : k < 0) :
    sphericalWhittakerNorm qHalfInv β (embedFirstCoweight (m + 2) k) = 0 := by
  refine sphericalWhittakerNorm_eq_zero_of_not_isDominantCoweight _ _ fun hdom => ?_
  have hle := hdom (Fin.zero_le (1 : Fin (m + 2)))
  change (0 : ℤ) ≤ k at hle
  omega

/-- For `k : ℕ`, `W^\circ_β(k, 0, …, 0) = (qHalfInv ^ m) ^ k * completeSymPoly (m + 1) k β`. -/
theorem sphericalWhittakerNorm_embedFirstCoweight_nat (qHalfInv : ℂ) (m : ℕ)
    (β : Fin (m + 1) → ℂˣ) (k : ℕ) :
    sphericalWhittakerNorm qHalfInv β (embedFirstCoweight (m + 1) (k : ℤ)) =
      (qHalfInv ^ m) ^ k * completeSymPoly (m + 1) k (fun j => (β j : ℂ)) := by
  have hshape : embedFirstCoweight (m + 1) (k : ℤ) =
      (TauCeti.weightOfShape (m + 1) (oneRowDiagram k)).1 := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  have hexp : halfModulusExp (embedFirstCoweight (m + 1) (k : ℤ)) = (m : ℤ) * (k : ℤ) := by
    rw [halfModulusExp, Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (m + 1))).card = m := by
      rw [Fin.card_Ioi]
      simp
    have hsum0 : (∑ j ∈ Finset.Ioi (0 : Fin (m + 1)),
        (embedFirstCoweight (m + 1) (k : ℤ) 0 - embedFirstCoweight (m + 1) (k : ℤ) j)) =
        (m : ℤ) * (k : ℤ) := by
      have hcongr : ∀ j ∈ Finset.Ioi (0 : Fin (m + 1)),
          embedFirstCoweight (m + 1) (k : ℤ) 0 - embedFirstCoweight (m + 1) (k : ℤ) j =
            (k : ℤ) := fun j hj => by
        have hjpos : (0 : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
        simp [embedFirstCoweight, hjpos.ne']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, h0, nsmul_eq_mul]
    have hrest : (∑ i : Fin m, ∑ j ∈ Finset.Ioi i.succ,
        (embedFirstCoweight (m + 1) (k : ℤ) i.succ - embedFirstCoweight (m + 1) (k : ℤ) j)) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun j hj => by
        have hjpos := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))
        simp [embedFirstCoweight, hjpos.ne']
    rw [hsum0, hrest, add_zero]
  have hmod : modulusHalf qHalfInv (embedFirstCoweight (m + 1) (k : ℤ)) = (qHalfInv ^ m) ^ k := by
    rw [modulusHalf, hexp, ← Nat.cast_mul, zpow_natCast, pow_mul]
  rw [hshape, sphericalWhittakerNorm_weightOfShape qHalfInv
    ((colLen_oneRowDiagram_le_one k).trans (Nat.succ_le_succ (Nat.zero_le m))),
    ← hshape, hmod, schurEval_oneRowDiagram]

/-- **`HasSum` JPSS / GGP `GL_1 × GL_2` unramified Whittaker integral**. -/
theorem hasSum_jpss_gl1_gl2_nat {α qHalfInv : ℂ} {β : Fin 2 → ℂˣ}
    (h : ∀ j : Fin 2, ‖α * (β j : ℂ) * qHalfInv‖ < 1) :
    HasSum (fun k : ℕ => α ^ k * sphericalWhittakerNorm qHalfInv β ![(k : ℤ), 0])
      (((1 - α * (β 0 : ℂ) * qHalfInv) * (1 - α * (β 1 : ℂ) * qHalfInv))⁻¹) := by
  have hz : ∀ j : Fin 2, ‖(α * qHalfInv) * (β j : ℂ)‖ < 1 := fun j => by
    simpa [mul_right_comm] using h j
  have hsum := hasSum_pow_mul_completeSymPoly (m := 2) (z := α * qHalfInv)
    (β := fun j => (β j : ℂ)) hz
  rw [Fin.prod_univ_two, ← mul_inv] at hsum
  have hfun : (fun k : ℕ => α ^ k * sphericalWhittakerNorm qHalfInv β ![(k : ℤ), 0]) =
      fun k : ℕ => (α * qHalfInv) ^ k * completeSymPoly 2 k (fun j => (β j : ℂ)) := funext fun k =>
    by rw [sphericalWhittakerNorm_fin_two_nat_zero, mul_pow, mul_assoc]
  rw [hfun]
  simpa [mul_right_comm] using hsum

/-- **Exact `tsum` JPSS / GGP `GL_1 × GL_2` unramified Whittaker integral (`ℕ`-cone)**. -/
theorem tsum_jpss_gl1_gl2_nat {α qHalfInv : ℂ} {β : Fin 2 → ℂˣ}
    (h : ∀ j : Fin 2, ‖α * (β j : ℂ) * qHalfInv‖ < 1) :
    (∑' k : ℕ, α ^ k * sphericalWhittakerNorm qHalfInv β ![(k : ℤ), 0]) =
      ((1 - α * (β 0 : ℂ) * qHalfInv) * (1 - α * (β 1 : ℂ) * qHalfInv))⁻¹ :=
  (hasSum_jpss_gl1_gl2_nat h).tsum_eq

/-- **Full `ℤ`-indexed JPSS / GGP `GL_1 × GL_2` torus integral over `F^\times / 𝒪^\times ≃ ℤ`**. -/
theorem tsum_jpss_gl1_gl2_int {α : ℂˣ} {qHalfInv : ℂ} {β : Fin 2 → ℂˣ}
    (h : ∀ j : Fin 2, ‖(α : ℂ) * (β j : ℂ) * qHalfInv‖ < 1) :
    (∑' k : ℤ, ((α ^ k : ℂˣ) : ℂ) * sphericalWhittakerNorm qHalfInv β ![k, 0]) =
      ((1 - (α : ℂ) * (β 0 : ℂ) * qHalfInv) * (1 - (α : ℂ) * (β 1 : ℂ) * qHalfInv))⁻¹ := by
  refine tsum_int_eq_tsum_nat_of_neg_zero ?_ fun n => ?_
  · simpa [zpow_natCast] using hasSum_jpss_gl1_gl2_nat h
  · rw [sphericalWhittakerNorm_fin_two_of_lt qHalfInv β (by omega : -(n + 1 : ℤ) < 0), mul_zero]

/-- Unnormalized Casselman–Shalika `GL_1 × GL_2` torus integral over `ℤ`. -/
theorem tsum_jpss_gl1_gl2_cs_int (qInv : ℂ) {α : ℂˣ} {qHalfInv : ℂ} {β : Fin 2 → ℂˣ}
    (h : ∀ j : Fin 2, ‖(α : ℂ) * (β j : ℂ) * qHalfInv‖ < 1) :
    (∑' k : ℤ, ((α ^ k : ℂˣ) : ℂ) * sphericalWhittakerCS qInv qHalfInv β ![k, 0]) =
      casselmanShalikaFactor qInv β *
        ((1 - (α : ℂ) * (β 0 : ℂ) * qHalfInv) * (1 - (α : ℂ) * (β 1 : ℂ) * qHalfInv))⁻¹ := by
  have hpull : (fun k : ℤ => ((α ^ k : ℂˣ) : ℂ) * sphericalWhittakerCS qInv qHalfInv β ![k, 0]) =
      fun k : ℤ => casselmanShalikaFactor qInv β *
        (((α ^ k : ℂˣ) : ℂ) * sphericalWhittakerNorm qHalfInv β ![k, 0]) := funext fun k => by
    rw [sphericalWhittakerCS]
    ring
  rw [hpull, tsum_mul_left, tsum_jpss_gl1_gl2_int h]

/-- **General-rank `GL_1 × GL_{m+2}` JPSS torus integral over `ℤ`**. -/
theorem tsum_jpss_gl1_glm_int {m : ℕ} {α : ℂˣ} {qHalfInv : ℂ} {β : Fin (m + 2) → ℂˣ}
    (h : ∀ j : Fin (m + 2), ‖(α : ℂ) * qHalfInv ^ (m + 1) * (β j : ℂ)‖ < 1) :
    (∑' k : ℤ, ((α ^ k : ℂˣ) : ℂ) *
        sphericalWhittakerNorm qHalfInv β (embedFirstCoweight (m + 2) k)) =
      ∏ j : Fin (m + 2), (1 - (α : ℂ) * qHalfInv ^ (m + 1) * (β j : ℂ))⁻¹ := by
  refine tsum_int_eq_tsum_nat_of_neg_zero ?_ fun n => ?_
  · have hsum := hasSum_pow_mul_completeSymPoly (m := m + 2)
      (z := (α : ℂ) * qHalfInv ^ (m + 1)) (β := fun j => (β j : ℂ)) h
    have hfun : (fun k : ℕ => ((α ^ (k : ℤ) : ℂˣ) : ℂ) *
          sphericalWhittakerNorm qHalfInv β (embedFirstCoweight (m + 2) (k : ℤ))) =
        fun k : ℕ => ((α : ℂ) * qHalfInv ^ (m + 1)) ^ k *
          completeSymPoly (m + 2) k (fun j => (β j : ℂ)) := funext fun k => by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, sphericalWhittakerNorm_embedFirstCoweight_nat,
        mul_pow, mul_assoc]
    exact hfun ▸ hsum
  · rw [sphericalWhittakerNorm_embedFirstCoweight_of_neg qHalfInv β
      (by omega : -(n + 1 : ℤ) < 0), mul_zero]

/-! ## Section 6: $\mathrm{GL}_2 \times \mathrm{GL}_2$ Rankin–Selberg Convolution, Cauchy Identity,
and Bessel Ratio -/

/-- Degree-4 unramified Rankin–Selberg Euler factor `∏_{i, j ∈ Fin 2} (1 - t α_i β_j)⁻¹`. -/
noncomputable def rankinSelbergEulerGL2 (t : ℂ) (α β : Fin 2 → ℂ) : ℂ :=
  ∏ i : Fin 2, ∏ j : Fin 2, (1 - t * α i * β j)⁻¹

/-- Explicit 4-factor reciprocal form of `rankinSelbergEulerGL2`. -/
theorem rankinSelbergEulerGL2_eq_inv_prod (t : ℂ) (α β : Fin 2 → ℂ) :
    rankinSelbergEulerGL2 t α β =
      ((1 - t * α 0 * β 0) * (1 - t * α 0 * β 1) *
        (1 - t * α 1 * β 0) * (1 - t * α 1 * β 1))⁻¹ := by
  rw [rankinSelbergEulerGL2, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    ← mul_inv, ← mul_inv, ← mul_inv]
  exact congrArg Inv.inv (by ring)

/-- Four-tuple `(α_0 β_0, α_0 β_1, α_1 β_0, α_1 β_1)` of Satake pairwise products. -/
def pairProdVec (α β : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![α 0 * β 0, α 0 * β 1, α 1 * β 0, α 1 * β 1]

@[simp] private theorem pairProdVec_zero (α β : Fin 2 → ℂ) : pairProdVec α β 0 = α 0 * β 0 := rfl

@[simp] private theorem pairProdVec_one (α β : Fin 2 → ℂ) : pairProdVec α β 1 = α 0 * β 1 := rfl

@[simp] private theorem pairProdVec_two (α β : Fin 2 → ℂ) : pairProdVec α β 2 = α 1 * β 0 := rfl

@[simp] private theorem pairProdVec_three (α β : Fin 2 → ℂ) : pairProdVec α β 3 = α 1 * β 1 := rfl

/-- Bilinear reduction `h_{j+1}(y) h_{k+1}(y) - y_0 y_1 h_j(y) h_k(y) = h_{j+k+2}(y)`. -/
theorem completeSymPoly_two_mul_sub_eq (j k : ℕ) (y : Fin 2 → ℂ) :
    completeSymPoly 2 (j + 1) y * completeSymPoly 2 (k + 1) y -
        y 0 * y 1 * completeSymPoly 2 j y * completeSymPoly 2 k y =
      completeSymPoly 2 (j + k + 2) y := by
  induction j with
  | zero =>
    rw [completeSymPoly_zero_right, completeSymPoly_one_right, Fin.sum_univ_two, zero_add]
    linear_combination -completeSymPoly_two_add_two k y
  | succ j ih =>
    have hj := completeSymPoly_two_succ (j + 1) y
    have hj0 := completeSymPoly_two_succ j y
    have hk : completeSymPoly 2 (k + 1) y - y 0 * completeSymPoly 2 k y = y 1 ^ (k + 1) := by
      linear_combination completeSymPoly_two_succ k y
    have hstep : completeSymPoly 2 (j + 1 + k + 2) y =
        y 0 * completeSymPoly 2 (j + k + 2) y + y 1 ^ (j + 1 + k + 2) := by
      rw [show j + 1 + k + 2 = (j + k + 2) + 1 by omega, completeSymPoly_two_succ]
    calc completeSymPoly 2 (j + 1 + 1) y * completeSymPoly 2 (k + 1) y -
            y 0 * y 1 * completeSymPoly 2 (j + 1) y * completeSymPoly 2 k y
        = y 0 * (completeSymPoly 2 (j + 1) y * completeSymPoly 2 (k + 1) y -
              y 0 * y 1 * completeSymPoly 2 j y * completeSymPoly 2 k y) +
            y 1 ^ (j + 2) * (completeSymPoly 2 (k + 1) y - y 0 * completeSymPoly 2 k y) := by
          rw [hj, hj0]
          ring
      _ = y 0 * completeSymPoly 2 (j + k + 2) y + y 1 ^ (j + 2) * y 1 ^ (k + 1) := by rw [ih, hk]
      _ = completeSymPoly 2 (j + 1 + k + 2) y := by
          rw [← pow_add, show j + 2 + (k + 1) = j + 1 + k + 2 by omega, ← hstep]

/-- Convolution expansion of `completeSymPoly 4 n (pairProdVec α β)` in `α` and `β`. -/
theorem completeSymPoly_four_pairProd_eq_sum (n : ℕ) (α β : Fin 2 → ℂ) :
    completeSymPoly 4 n (pairProdVec α β) =
      ∑ j ∈ Finset.range (n + 1),
        α 0 ^ j * α 1 ^ (n - j) * (completeSymPoly 2 j β * completeSymPoly 2 (n - j) β) := by
  have hps4 := TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (S := ℂ) (pairProdVec α β)
  have hpsL := TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (S := ℂ) (fun j : Fin 2 => α 0 * β j)
  have hpsR := TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (S := ℂ) (fun j : Fin 2 => α 1 * β j)
  rw [Fin.prod_univ_four] at hps4
  rw [Fin.prod_univ_two] at hpsL hpsR
  have hsplit : PowerSeries.mk
      (fun m => MvPolynomial.aeval (pairProdVec α β) (MvPolynomial.hsymm (Fin 4) ℂ m)) =
      PowerSeries.mk
        (fun m => MvPolynomial.aeval (fun j : Fin 2 => α 0 * β j)
          (MvPolynomial.hsymm (Fin 2) ℂ m)) *
      PowerSeries.mk
        (fun m => MvPolynomial.aeval (fun j : Fin 2 => α 1 * β j)
          (MvPolynomial.hsymm (Fin 2) ℂ m)) := by
    rw [hps4, hpsL, hpsR, pairProdVec_zero, pairProdVec_one, pairProdVec_two, pairProdVec_three,
      mul_assoc]
  have hcoeff := congrArg (PowerSeries.coeff n) hsplit
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hcoeff
  simp only [PowerSeries.coeff_mk, MvPolynomial.aeval_eq_eval] at hcoeff
  change completeSymPoly 4 n (pairProdVec α β) =
    ∑ x ∈ Finset.antidiagonal n,
      completeSymPoly 2 x.1 (fun j => α 0 * β j) *
        completeSymPoly 2 x.2 (fun j => α 1 * β j) at hcoeff
  rw [hcoeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => completeSymPoly 2 j (fun i => α 0 * β i) *
      completeSymPoly 2 k (fun i => α 1 * β i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [completeSymPoly_const_mul, completeSymPoly_const_mul]
  ring

/-- **Jacquet's polynomial identity in degree `n + 2`**:
`h_{n+2}(α_i β_j) - (α_0 α_1 β_0 β_1) h_n(α_i β_j) = h_{n+2}(α) h_{n+2}(β)`. -/
theorem completeSymPoly_four_pairProd_sub_eq (n : ℕ) (α β : Fin 2 → ℂ) :
    completeSymPoly 4 (n + 2) (pairProdVec α β) -
        α 0 * α 1 * β 0 * β 1 * completeSymPoly 4 n (pairProdVec α β) =
      completeSymPoly 2 (n + 2) α * completeSymPoly 2 (n + 2) β := by
  rw [completeSymPoly_four_pairProd_eq_sum (n + 2) α β,
    completeSymPoly_four_pairProd_eq_sum n α β,
    Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [pow_zero, one_mul, Nat.sub_zero, completeSymPoly_zero_right, mul_one,
    Nat.succ_sub_succ_eq_sub, Nat.sub_self]
  rw [Finset.mul_sum]
  have hmid : (∑ k ∈ Finset.range (n + 1),
      (α 0 ^ (k + 1) * α 1 ^ (n + 1 - k) *
        (completeSymPoly 2 (k + 1) β * completeSymPoly 2 (n + 1 - k) β) -
        α 0 * α 1 * β 0 * β 1 *
          (α 0 ^ k * α 1 ^ (n - k) *
            (completeSymPoly 2 k β * completeSymPoly 2 (n - k) β)))) =
      ∑ k ∈ Finset.range (n + 1),
        (α 0 ^ (k + 1) * α 1 ^ (n + 2 - (k + 1))) * completeSymPoly 2 (n + 2) β := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbil := completeSymPoly_two_mul_sub_eq k (n - k) β
    rw [show k + (n - k) + 2 = n + 2 by omega] at hbil
    rw [show n + 1 - k = n - k + 1 by omega, show n + 2 - (k + 1) = n - k + 1 by omega]
    calc α 0 ^ (k + 1) * α 1 ^ (n - k + 1) *
            (completeSymPoly 2 (k + 1) β * completeSymPoly 2 (n - k + 1) β) -
          α 0 * α 1 * β 0 * β 1 *
            (α 0 ^ k * α 1 ^ (n - k) * (completeSymPoly 2 k β * completeSymPoly 2 (n - k) β))
        = (α 0 ^ (k + 1) * α 1 ^ (n - k + 1)) *
            (completeSymPoly 2 (k + 1) β * completeSymPoly 2 (n - k + 1) β -
              β 0 * β 1 * completeSymPoly 2 k β * completeSymPoly 2 (n - k) β) := by
          simp only [pow_succ']
          ring
      _ = (α 0 ^ (k + 1) * α 1 ^ (n - k + 1)) * completeSymPoly 2 (n + 2) β := by rw [hbil]
  have hassoc : ∀ S A B T : ℂ, S + A + B - T = (S - T) + A + B := fun _ _ _ _ => by ring
  rw [hassoc, ← Finset.sum_sub_distrib, hmid, ← Finset.sum_mul]
  conv_rhs =>
    rw [completeSymPoly_two_eq_sum (n + 2) α, Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self]
  ring

private theorem norm_pairProdVec_lt_one {t : ℂ} {α β : Fin 2 → ℂ}
    (h : ∀ i j : Fin 2, ‖t * α i * β j‖ < 1) (idx : Fin 4) :
    ‖t * pairProdVec α β idx‖ < 1 := by
  fin_cases idx
  · simpa [mul_assoc] using h 0 0
  · simpa [mul_assoc] using h 0 1
  · simpa [mul_assoc] using h 1 0
  · simpa [mul_assoc] using h 1 1

private theorem prod_four_pairProdVec_eq_rankinSelberg (t : ℂ) (α β : Fin 2 → ℂ) :
    (∏ idx : Fin 4, (1 - t * pairProdVec α β idx)⁻¹) = rankinSelbergEulerGL2 t α β := by
  rw [Fin.prod_univ_four, pairProdVec_zero, pairProdVec_one, pairProdVec_two, pairProdVec_three,
    rankinSelbergEulerGL2_eq_inv_prod, ← mul_inv, ← mul_inv, ← mul_inv]
  exact congrArg Inv.inv (by ring)

/-- **`HasSum` Jacquet Rankin–Selberg convolution for two-variable `completeSymPoly`**:
`∑_{k = 0}^∞ h_k(α) h_k(β) t^k = (1 - t^2 α_0 α_1 β_0 β_1) * rankinSelbergEulerGL2 t α β`. -/
theorem hasSum_completeSymPoly_two_mul {t : ℂ} {α β : Fin 2 → ℂ}
    (h : ∀ i j : Fin 2, ‖t * α i * β j‖ < 1) :
    HasSum (fun k : ℕ => completeSymPoly 2 k α * completeSymPoly 2 k β * t ^ k)
      ((1 - t ^ 2 * α 0 * α 1 * β 0 * β 1) * rankinSelbergEulerGL2 t α β) := by
  have hg : HasSum (fun n : ℕ => t ^ n * completeSymPoly 4 n (pairProdVec α β))
      (rankinSelbergEulerGL2 t α β) :=
    prod_four_pairProdVec_eq_rankinSelberg t α β ▸
      hasSum_pow_mul_completeSymPoly (norm_pairProdVec_lt_one h)
  let gShift : ℕ → ℂ := fun n => match n with
    | 0 => 0
    | 1 => 0
    | m + 2 => (t ^ 2 * α 0 * α 1 * β 0 * β 1) * (t ^ m * completeSymPoly 4 m (pairProdVec α β))
  have hgShift : HasSum gShift
      ((t ^ 2 * α 0 * α 1 * β 0 * β 1) * rankinSelbergEulerGL2 t α β) := by
    have hfull := (hasSum_nat_add_iff (f := gShift) 2).mp
      (hg.mul_left (t ^ 2 * α 0 * α 1 * β 0 * β 1))
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hfull
    simpa [gShift] using hfull
  have hdiff : (fun k : ℕ => completeSymPoly 2 k α * completeSymPoly 2 k β * t ^ k) =
      fun k : ℕ => t ^ k * completeSymPoly 4 k (pairProdVec α β) - gShift k := funext fun k => by
    match k with
    | 0 => simp [gShift]
    | 1 =>
      simp only [gShift, pow_one, sub_zero, completeSymPoly_one_right, Fin.sum_univ_two,
        Fin.sum_univ_four, pairProdVec_zero, pairProdVec_one, pairProdVec_two, pairProdVec_three]
      ring
    | m + 2 =>
      simp only [gShift]
      rw [← completeSymPoly_four_pairProd_sub_eq m α β, pow_add]
      ring
  rw [hdiff]
  convert hg.sub hgShift using 1
  ring

/-- **Exact `tsum` Jacquet Rankin–Selberg convolution (`L(s, π × σ) / L(2s, ω_π ω_σ)`)**. -/
theorem tsum_completeSymPoly_two_mul {t : ℂ} {α β : Fin 2 → ℂ}
    (h : ∀ i j : Fin 2, ‖t * α i * β j‖ < 1) :
    (∑' k : ℕ, completeSymPoly 2 k α * completeSymPoly 2 k β * t ^ k) =
      (1 - t ^ 2 * α 0 * α 1 * β 0 * β 1) * rankinSelbergEulerGL2 t α β :=
  (hasSum_completeSymPoly_two_mul h).tsum_eq

/-- **Unramified `GL_2 × GL_2` Jacquet Rankin–Selberg Whittaker integral (`ℕ`-cone)**. -/
theorem tsum_jacquet_rankinSelberg_gl2_nat (qHalfInv u : ℂ) {α β : Fin 2 → ℂˣ}
    (h : ∀ i j : Fin 2, ‖(qHalfInv ^ 2 * u) * (α i : ℂ) * (β j : ℂ)‖ < 1) :
    (∑' k : ℕ, sphericalWhittakerNorm qHalfInv α ![(k : ℤ), 0] *
        sphericalWhittakerNorm qHalfInv β ![(k : ℤ), 0] * u ^ k) =
      (1 - (qHalfInv ^ 2 * u) ^ 2 * (α 0 : ℂ) * (α 1 : ℂ) * (β 0 : ℂ) * (β 1 : ℂ)) *
        rankinSelbergEulerGL2 (qHalfInv ^ 2 * u) (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) := by
  have hfun : (fun k : ℕ => sphericalWhittakerNorm qHalfInv α ![(k : ℤ), 0] *
        sphericalWhittakerNorm qHalfInv β ![(k : ℤ), 0] * u ^ k) =
      fun k : ℕ => completeSymPoly 2 k (fun i => (α i : ℂ)) *
        completeSymPoly 2 k (fun j => (β j : ℂ)) * (qHalfInv ^ 2 * u) ^ k := funext fun k => by
    rw [sphericalWhittakerNorm_fin_two_nat_zero, sphericalWhittakerNorm_fin_two_nat_zero, mul_pow]
    ring
  exact hfun ▸ tsum_completeSymPoly_two_mul h

/-- **Full `ℤ`-indexed `GL_2 × GL_2` Jacquet Rankin–Selberg Whittaker torus integral**. -/
theorem tsum_jacquet_rankinSelberg_gl2_int (qHalfInv : ℂ) (u : ℂˣ) {α β : Fin 2 → ℂˣ}
    (h : ∀ i j : Fin 2, ‖(qHalfInv ^ 2 * (u : ℂ)) * (α i : ℂ) * (β j : ℂ)‖ < 1) :
    (∑' k : ℤ, sphericalWhittakerNorm qHalfInv α ![k, 0] *
        sphericalWhittakerNorm qHalfInv β ![k, 0] * ((u ^ k : ℂˣ) : ℂ)) =
      (1 - (qHalfInv ^ 2 * (u : ℂ)) ^ 2 * (α 0 : ℂ) * (α 1 : ℂ) * (β 0 : ℂ) * (β 1 : ℂ)) *
        rankinSelbergEulerGL2 (qHalfInv ^ 2 * (u : ℂ))
          (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) := by
  refine tsum_int_eq_tsum_nat_of_neg_zero ?_ fun n => ?_
  · have hfun : (fun k : ℕ => sphericalWhittakerNorm qHalfInv α ![(k : ℤ), 0] *
          sphericalWhittakerNorm qHalfInv β ![(k : ℤ), 0] * ((u ^ (k : ℤ) : ℂˣ) : ℂ)) =
        fun k : ℕ => completeSymPoly 2 k (fun i => (α i : ℂ)) *
          completeSymPoly 2 k (fun j => (β j : ℂ)) * (qHalfInv ^ 2 * (u : ℂ)) ^ k := funext fun k =>
      by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, sphericalWhittakerNorm_fin_two_nat_zero,
          sphericalWhittakerNorm_fin_two_nat_zero, mul_pow]
        ring
    exact hfun ▸ hasSum_completeSymPoly_two_mul h
  · rw [sphericalWhittakerNorm_fin_two_of_lt qHalfInv α (by omega : -(n + 1 : ℤ) < 0),
      zero_mul, zero_mul]

/-- **Exact two-row Schur Cauchy `tsum` identity (`GL_2 × GL_2` double dominant sum)**:
`∑' r, ∑' k, s_{(k+r, r)}(α) s_{(k+r, r)}(β) t^{k + 2r} = rankinSelbergEulerGL2 t α β`. -/
theorem tsum_twoRowDiagram_schurEval_cauchy {t : ℂ} {α β : Fin 2 → ℂ}
    (h : ∀ i j : Fin 2, ‖t * α i * β j‖ < 1) :
    (∑' r : ℕ, ∑' k : ℕ,
        schurEval (twoRowDiagram (k + r) r (Nat.le_add_left r k)) α *
          schurEval (twoRowDiagram (k + r) r (Nat.le_add_left r k)) β * t ^ (k + 2 * r)) =
      rankinSelbergEulerGL2 t α β := by
  have hcent_norm : ‖t ^ 2 * α 0 * α 1 * β 0 * β 1‖ < 1 := by
    have h00 := h 0 0
    have h11 := h 1 1
    rw [show t ^ 2 * α 0 * α 1 * β 0 * β 1 = (t * α 0 * β 0) * (t * α 1 * β 1) by ring, norm_mul]
    calc ‖t * α 0 * β 0‖ * ‖t * α 1 * β 1‖
        ≤ ‖t * α 0 * β 0‖ * 1 := mul_le_mul_of_nonneg_left h11.le (norm_nonneg _)
      _ < 1 := by linarith
  have hinner : ∀ r : ℕ,
      (∑' k : ℕ, schurEval (twoRowDiagram (k + r) r (Nat.le_add_left r k)) α *
          schurEval (twoRowDiagram (k + r) r (Nat.le_add_left r k)) β * t ^ (k + 2 * r)) =
        (t ^ 2 * α 0 * α 1 * β 0 * β 1) ^ r *
          ((1 - t ^ 2 * α 0 * α 1 * β 0 * β 1) * rankinSelbergEulerGL2 t α β) := fun r => by
    have hterm : (fun k : ℕ =>
          schurEval (twoRowDiagram (k + r) r (Nat.le_add_left r k)) α *
            schurEval (twoRowDiagram (k + r) r (Nat.le_add_left r k)) β * t ^ (k + 2 * r)) =
        fun k : ℕ => (t ^ 2 * α 0 * α 1 * β 0 * β 1) ^ r *
          (completeSymPoly 2 k α * completeSymPoly 2 k β * t ^ k) := funext fun k => by
      rw [schurEval_twoRowDiagram_eq_mul_completeSymPoly,
        schurEval_twoRowDiagram_eq_mul_completeSymPoly, Nat.add_sub_cancel, pow_add, pow_mul]
      ring
    rw [hterm, tsum_mul_left, tsum_completeSymPoly_two_mul h]
  simp_rw [hinner]
  rw [tsum_mul_right, (hasSum_geometric_of_norm_lt_one hcent_norm).tsum_eq, ← mul_assoc,
    inv_mul_cancel₀ (one_sub_ne_zero_of_norm_lt_one hcent_norm), one_mul]

private theorem norm_qInv_lt_one_of_ad {qInv : ℂ} {α : Fin 2 → ℂˣ}
    (h : ∀ i j : Fin 2, ‖qInv * (α i : ℂ) * ((α j)⁻¹ : ℂ)‖ < 1) : ‖qInv‖ < 1 := by
  have h00 := h 0 0
  have hd0 : qInv * (α 0 : ℂ) * (α 0 : ℂ)⁻¹ = qInv := by
    rw [mul_assoc, mul_inv_cancel₀ (α 0).ne_zero, mul_one]
  simpa [hd0] using h00

/-- **Normalized contragredient Whittaker inner product and the adjoint `L`-factor**
(Harris 2014, §2.4, and Liu 2016, §2.2): evaluates `∑' k, W^\circ_α(k, 0) W^\circ_{α⁻¹}(k, 0)` to
`ζ_F(1) L(1, π_α, Ad) / ζ_F(2)`. -/
theorem tsum_sphericalWhittakerNorm_contragredient_inner {qInv qHalfInv : ℂ}
    (hq : qInv = qHalfInv ^ 2) {α : Fin 2 → ℂˣ}
    (h : ∀ i j : Fin 2, ‖qInv * (α i : ℂ) * ((α j)⁻¹ : ℂ)‖ < 1) :
    (∑' k : ℕ, sphericalWhittakerNorm qHalfInv α ![(k : ℤ), 0] *
        sphericalWhittakerNorm qHalfInv α⁻¹ ![(k : ℤ), 0]) =
      (1 - qInv ^ 2) *
        ((1 - qInv) ^ 2 * (1 - qInv * (α 0 : ℂ) * ((α 1)⁻¹ : ℂ)) *
          (1 - qInv * (α 1 : ℂ) * ((α 0)⁻¹ : ℂ)))⁻¹ := by
  have h1 : ∀ i j : Fin 2, ‖(qHalfInv ^ 2 * 1) * (α i : ℂ) * ((α⁻¹ j : ℂˣ) : ℂ)‖ < 1 :=
    fun i j => by simpa [hq, mul_one] using h i j
  have hmain := tsum_jacquet_rankinSelberg_gl2_nat qHalfInv 1 (α := α) (β := α⁻¹) h1
  simp only [one_pow, mul_one, ← hq, Pi.inv_apply, Units.val_inv_eq_inv_val] at hmain
  rw [hmain, rankinSelbergEulerGL2_eq_inv_prod]
  have h0 : (α 0 : ℂ) * (α 0 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (α 0).ne_zero
  have h1' : (α 1 : ℂ) * (α 1 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (α 1).ne_zero
  have hnum : qInv ^ 2 * (α 0 : ℂ) * (α 1 : ℂ) * (α 0 : ℂ)⁻¹ * (α 1 : ℂ)⁻¹ = qInv ^ 2 := by
    linear_combination qInv ^ 2 * (α 1 : ℂ) * (α 1 : ℂ)⁻¹ * h0 + qInv ^ 2 * h1'
  have hd0 : qInv * (α 0 : ℂ) * (α 0 : ℂ)⁻¹ = qInv := by rw [mul_assoc, h0, mul_one]
  have hd1 : qInv * (α 1 : ℂ) * (α 1 : ℂ)⁻¹ = qInv := by rw [mul_assoc, h1', mul_one]
  rw [hnum, hd0, hd1]
  congr 2
  ring

/-- **Unnormalized Casselman–Shalika contragredient inner product cancellation**:
`CS(qInv, α) * CS(qInv, α⁻¹)` cancels both non-trivial adjoint roots, leaving `(1 + qInv) /
(1 - qInv)`. -/
theorem tsum_sphericalWhittakerCS_contragredient_inner {qInv qHalfInv : ℂ}
    (hq : qInv = qHalfInv ^ 2) {α : Fin 2 → ℂˣ}
    (h : ∀ i j : Fin 2, ‖qInv * (α i : ℂ) * ((α j)⁻¹ : ℂ)‖ < 1) :
    (∑' k : ℕ, sphericalWhittakerCS qInv qHalfInv α ![(k : ℤ), 0] *
        sphericalWhittakerCS qInv qHalfInv α⁻¹ ![(k : ℤ), 0]) =
      (1 + qInv) / (1 - qInv) := by
  have h1q := one_sub_ne_zero_of_norm_lt_one (norm_qInv_lt_one_of_ad h)
  set u : ℂ := qInv * (α 0 : ℂ) * (α 1 : ℂ)⁻¹
  set v : ℂ := qInv * (α 1 : ℂ) * (α 0 : ℂ)⁻¹
  have hu : 1 - u ≠ 0 := one_sub_ne_zero_of_norm_lt_one (h 0 1)
  have hv : 1 - v ≠ 0 := one_sub_ne_zero_of_norm_lt_one (h 1 0)
  have hpull : (fun k : ℕ => sphericalWhittakerCS qInv qHalfInv α ![(k : ℤ), 0] *
        sphericalWhittakerCS qInv qHalfInv α⁻¹ ![(k : ℤ), 0]) =
      fun k : ℕ => (casselmanShalikaFactor qInv α * casselmanShalikaFactor qInv α⁻¹) *
        (sphericalWhittakerNorm qHalfInv α ![(k : ℤ), 0] *
          sphericalWhittakerNorm qHalfInv α⁻¹ ![(k : ℤ), 0]) := funext fun k => by
    rw [sphericalWhittakerCS, sphericalWhittakerCS]
    ring
  rw [hpull, tsum_mul_left, tsum_sphericalWhittakerNorm_contragredient_inner hq h,
    casselmanShalikaFactor_two, casselmanShalikaFactor_two]
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, inv_inv]
  have hv_eq : 1 - qInv * (α 0 : ℂ)⁻¹ * (α 1 : ℂ) = 1 - v := by
    dsimp [v]
    ring
  rw [hv_eq]
  change ((1 - u) * (1 - v)) * ((1 - qInv ^ 2) * ((1 - qInv) ^ 2 * (1 - u) * (1 - v))⁻¹) =
    (1 + qInv) / (1 - qInv)
  field_simp [h1q, hu, hv]
  ring

/-- **Unramified GGP / Harris–Liu Bessel–Whittaker `L`-value quotient (`GL_1 × GL_2`)**:
dividing the paired Casselman–Shalika `GL_1 × GL_2` torus periods by the contragredient inner
product yields `(ζ_F(2) / (ζ_F(1) L(1, π_β, Ad))) * L(1/2, π_β × χ) * L(1/2, π̃_β × χ⁻¹)`. -/
theorem unramifiedBesselWhittakerQuotientGL2 {qInv qHalfInv : ℂ} (hq : qInv = qHalfInv ^ 2)
    {χ : ℂˣ} {β : Fin 2 → ℂˣ}
    (hχ₁ : ∀ j : Fin 2, ‖(χ : ℂ) * (β j : ℂ) * qHalfInv‖ < 1)
    (hχ₂ : ∀ j : Fin 2, ‖((χ⁻¹ : ℂˣ) : ℂ) * ((β⁻¹ j : ℂˣ) : ℂ) * qHalfInv‖ < 1)
    (hAd : ∀ i j : Fin 2, ‖qInv * (β i : ℂ) * ((β j)⁻¹ : ℂ)‖ < 1) :
    ((∑' k : ℤ, ((χ ^ k : ℂˣ) : ℂ) * sphericalWhittakerCS qInv qHalfInv β ![k, 0]) *
      (∑' k : ℤ, (((χ⁻¹ : ℂˣ) ^ k : ℂˣ) : ℂ) *
        sphericalWhittakerCS qInv qHalfInv β⁻¹ ![k, 0])) /
      (∑' k : ℕ, sphericalWhittakerCS qInv qHalfInv β ![(k : ℤ), 0] *
        sphericalWhittakerCS qInv qHalfInv β⁻¹ ![(k : ℤ), 0]) =
      ((1 - qInv) * (1 - qInv * (β 0 : ℂ) * ((β 1)⁻¹ : ℂ)) *
        (1 - qInv * (β 1 : ℂ) * ((β 0)⁻¹ : ℂ)) / (1 + qInv)) *
        localEulerFactorGL ((χ : ℂ) * qHalfInv) (fun j => (β j : ℂ)) *
        localEulerFactorGL (((χ⁻¹ : ℂˣ) : ℂ) * qHalfInv) (fun j => ((β j)⁻¹ : ℂ)) := by
  have hq_norm := norm_qInv_lt_one_of_ad hAd
  have h1_sub := one_sub_ne_zero_of_norm_lt_one hq_norm
  have h1_add : 1 + qInv ≠ 0 := fun h0 => by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hq_norm
    exact lt_irrefl 1 hq_norm
  rw [tsum_jpss_gl1_gl2_cs_int qInv hχ₁, tsum_jpss_gl1_gl2_cs_int qInv hχ₂,
    tsum_sphericalWhittakerCS_contragredient_inner hq hAd,
    casselmanShalikaFactor_two, casselmanShalikaFactor_two,
    localEulerFactorGL_fin_two, localEulerFactorGL_fin_two]
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, inv_inv]
  set u : ℂ := qInv * (β 0 : ℂ) * (β 1 : ℂ)⁻¹
  set v : ℂ := qInv * (β 1 : ℂ) * (β 0 : ℂ)⁻¹
  set E1 : ℂ := ((1 - (χ : ℂ) * (β 0 : ℂ) * qHalfInv) * (1 - (χ : ℂ) * (β 1 : ℂ) * qHalfInv))⁻¹
  set E2 : ℂ := ((1 - (χ : ℂ)⁻¹ * (β 0 : ℂ)⁻¹ * qHalfInv) *
    (1 - (χ : ℂ)⁻¹ * (β 1 : ℂ)⁻¹ * qHalfInv))⁻¹
  have hv_eq : 1 - qInv * (β 0 : ℂ)⁻¹ * (β 1 : ℂ) = 1 - v := by
    dsimp [v]
    ring
  rw [hv_eq,
    show ((1 - (χ : ℂ) * qHalfInv * (β 0 : ℂ)) * (1 - (χ : ℂ) * qHalfInv * (β 1 : ℂ)))⁻¹ = E1 from
      congrArg Inv.inv (by ring),
    show ((1 - (χ : ℂ)⁻¹ * qHalfInv * (β 0 : ℂ)⁻¹) *
        (1 - (χ : ℂ)⁻¹ * qHalfInv * (β 1 : ℂ)⁻¹))⁻¹ = E2 from
      congrArg Inv.inv (by ring)]
  change ((1 - u) * E1 * ((1 - v) * E2)) / ((1 + qInv) / (1 - qInv)) =
    ((1 - qInv) * (1 - u) * (1 - v) / (1 + qInv)) * E1 * E2
  field_simp [h1_sub, h1_add]

/-! ## Section 7: Concrete Numerical and Sharpness Witnesses -/

private theorem norm_half_ones_lt_one (i j : Fin 2) :
    ‖(1 / 2 : ℂ) * (![1, 1] : Fin 2 → ℂ) i * (![1, 1] : Fin 2 → ℂ) j‖ < 1 := by
  fin_cases i
  · fin_cases j
    · norm_num
    · norm_num
  · fin_cases j
    · norm_num
    · norm_num

/-- Numerical verification of Jacquet's `L(2s, ω_π ω_σ)⁻¹` numerator at `α = β = (1, 1)` and
`t = 1 / 2`: `∑_{k = 0}^∞ (k + 1)^2 (1/2)^k = (1 - 1/4) / (1 - 1/2)^4 = 12`. -/
theorem tsum_completeSymPoly_two_ones_half :
    (∑' k : ℕ, completeSymPoly 2 k ![1, 1] * completeSymPoly 2 k ![1, 1] * (1 / 2 : ℂ) ^ k) =
      12 := by
  rw [tsum_completeSymPoly_two_mul norm_half_ones_lt_one, rankinSelbergEulerGL2_eq_inv_prod]
  norm_num

/-- Numerical contrast with the full 2-row Schur Cauchy sum at `α = β = (1, 1)` and `t = 1 / 2`:
`∑_{r = 0}^∞ ∑_{k = 0}^∞ s_{(k+r, r)}(1, 1)^2 (1/2)^{k + 2r} = 1 / (1 - 1/2)^4 = 16`. -/
theorem tsum_twoRowDiagram_cauchy_ones_half :
    (∑' r : ℕ, ∑' k : ℕ,
        schurEval (twoRowDiagram (k + r) r (Nat.le_add_left r k)) ![1, 1] *
          schurEval (twoRowDiagram (k + r) r (Nat.le_add_left r k)) ![1, 1] *
            (1 / 2 : ℂ) ^ (k + 2 * r)) = 16 := by
  rw [tsum_twoRowDiagram_schurEval_cauchy norm_half_ones_lt_one, rankinSelbergEulerGL2_eq_inv_prod]
  norm_num

/-- Sharpness witness at `q = 2` (`qInv = 1 / 2`): `casselmanShalikaFactor` vanishes at the
Steinberg point `α = (2, 1)` while evaluating to `3 / 4 ≠ 0` at the reflected point `(1, 2)`. -/
theorem casselmanShalikaFactor_steinberg_witness :
    casselmanShalikaFactor (1 / 2 : ℂ) ![Units.mk0 2 two_ne_zero, 1] = 0 ∧
      casselmanShalikaFactor (1 / 2 : ℂ) ![1, Units.mk0 2 two_ne_zero] = 3 / 4 := by
  rw [casselmanShalikaFactor_two, casselmanShalikaFactor_two]
  norm_num

end ClassicalGroups.UnramifiedBesselRatio.CasselmanShalikaWhittaker
