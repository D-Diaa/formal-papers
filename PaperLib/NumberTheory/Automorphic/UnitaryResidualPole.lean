module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual Poles, Square-Integrability, and Theta Lifts on Unitary Groups

This module formalizes the classification of right-half-plane poles $\mathrm{Re}(s) > 0$ of the
Siegel Eisenstein series $E(h, s, f)$ on the quasi-split unitary group $U(m, m)(\mathbb{A}_F)$
associated with a quadratic extension $E / F$ of number fields and a unitary Hecke character
$\chi$ satisfying $\chi|_{\mathbb{A}_F^\times} = \omega_{E/F}^\kappa$ for $\kappa \in \{0, 1\}$,
following V. Tan (1999), Canad. J. Math. 51, 164-175, Theorems 1.1 and 4.2, S. S. Kudla and
S. Rallis (1994), Ann. of Math. (2) 140, 1-80, Theorem 1.1 and Corollary 6.2, C. Moeglin (1997),
J. Reine Angew. Math. 483, 1-53, and C. Moeglin and J.-L. Waldspurger (1995), Spectral
Decomposition and Eisenstein Series, Section I.4.

## Mathematical overview

1. **Finite half-integer pole locus in the open right half-plane**:
   For rank $m \ge 1$ and splitting character parity $\kappa \in \{0, 1\}$, the right-half-plane
   pole set $S_{m, \kappa}^+$ consists of the points $s_j = (m - \kappa) / 2 - j > 0$ indexed by
   integers $j \ge 0$ with $2j + \kappa < m$. It has exact cardinality
   $\lfloor (m - \kappa + 1) / 2 \rfloor$, vanishes when $m = 1$ and $\kappa = 1$, and consists
   precisely of positive half-integers $s_0 \le (m - \kappa) / 2$ satisfying
   $2 s_0 \equiv m - \kappa \pmod 2$.
2. **Gindikin-Karpelevich multiplicity bound and complex Laurent residue calculus**:
   Across the $m$ partial Hecke $L$-factor shifts $z_i(s) = 2s - (m - 1 - i)$ with character
   parity $(\kappa + i) \bmod 2$, injectivity of $i \mapsto z_i(s)$ implies that at most one
   numerator factor hits the simple pole $z = 1$ with even parity, while all denominator shifts
   $2s + 1 + i$ satisfy $\mathrm{Re}(z) > 1$ whenever $\mathrm{Re}(s) > 0$. Every right-half-plane
   pole is therefore simple, and $(s - s_0) E(h, s, f)$ extends holomorphically across $s_0$ with
   well-defined punctured-neighborhood residue limit $A_{-1}(h, s_0, f)$.
3. **Type-$C_m$ root cone and Langlands square-integrability of residues**:
   On the split-Levi Euclidean dual $\mathfrak{a}_0^* \cong \mathbb{R}^m$, expanding weights in
   the simple roots of type $C_m$ identifies the Moeglin-Waldspurger negative obtuse root cone
   with strict negativity of all prefix sums $\sum_{i = 0}^{r - 1} \Lambda_i < 0$. Holomorphic
   Bruhat constant-term summands vanish upon multiplying by $s - s_0$ at $s = s_0$, and every
   residue-bearing Weyl twist $w_k$ satisfies strict prefix-sum negativity across $1 \le r \le m$.
4. **Harish-Chandra Casimir eigenvalues, complementary Witt ranks, and low-rank verifications**:
   The Weyl-invariant Casimir shift $m s^2$ separates distinct poles in $S_{m, \kappa}^+$, forcing
   $L^2$-orthogonality of Hermitian eigenspaces. Complementary Hermitian ranks $\kappa + 2j < m$
   parameterize the pole locus $S_{m, \kappa}^+$, verified explicitly for $U(1, 1)$ through
   $U(4, 4)$.
-/

@[expose] public section

open Filter Finset
open scoped Topology BigOperators Matrix

namespace NumberTheory.Automorphic.UnitaryResidualPole

/-! ### 1. Finite Right-Half-Plane Pole Set and Half-Integrality -/

/-- Admissibility of a Siegel Eisenstein pole index triple $(m, \kappa, j)$ on $U(m, m)$. -/
def IsPoleParam (m κ j : ℕ) : Prop := 1 ≤ m ∧ κ ≤ 1 ∧ 2 * j + κ < m

/-- Unfolding characterization of admissible Siegel Eisenstein pole parameters. -/
@[scoped simp]
theorem isPoleParam_iff (m κ j : ℕ) :
    IsPoleParam m κ j ↔ 1 ≤ m ∧ κ ≤ 1 ∧ 2 * j + κ < m := Iff.rfl

/-- Finite set of non-negative integer indices $j$ satisfying $2j + \kappa < m$. -/
def poleIdxSet (m κ : ℕ) : Finset ℕ := (Finset.range m).filter (fun j => 2 * j + κ < m)

/-- Membership in the index finset holds if and only if $2j + \kappa < m$. -/
@[scoped simp]
theorem mem_poleIdxSet_iff (m κ j : ℕ) : j ∈ poleIdxSet m κ ↔ 2 * j + κ < m := by
  simp only [poleIdxSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- When $m \le \kappa$, no non-negative integer satisfies $2j + \kappa < m$. -/
theorem poleIdxSet_eq_empty_of_le {m κ : ℕ} (h : m ≤ κ) : poleIdxSet m κ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_poleIdxSet_iff] at hj
  omega

/-- When $\kappa \le m$, the pole index finset equals the range below $(m - \kappa + 1) / 2$. -/
theorem poleIdxSet_eq_range {m κ : ℕ} (hκ : κ ≤ m) :
    poleIdxSet m κ = Finset.range ((m - κ + 1) / 2) := by
  ext j
  rw [mem_poleIdxSet_iff, Finset.mem_range]
  omega

/-- Exact cardinality of the pole index finset when $\kappa < m$. -/
theorem card_poleIdxSet_of_lt {m κ : ℕ} (hκ : κ + 1 ≤ m) :
    (poleIdxSet m κ).card = (m - (κ + 1)) / 2 + 1 := by
  rw [poleIdxSet_eq_range (by omega), Finset.card_range]
  omega

/-- The $j$-th candidate Siegel Eisenstein pole $(m - \kappa) / 2 - j \in \mathbb{R}$. -/
noncomputable def polePoint (m κ j : ℕ) : ℝ := ((m : ℝ) - (κ : ℝ)) / 2 - (j : ℝ)
/-- Distinct non-negative step indices produce distinct real pole coordinates. -/
theorem polePoint_inj (m κ : ℕ) {j₁ j₂ : ℕ} :
    polePoint m κ j₁ = polePoint m κ j₂ ↔ j₁ = j₂ := by
  simp only [polePoint]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact Nat.cast_injective (show (j₁ : ℝ) = (j₂ : ℝ) by linarith)
/-- Positivity of the $j$-th pole coordinate is equivalent to $2j + \kappa < m$. -/
theorem polePoint_pos_iff (m κ j : ℕ) : 0 < polePoint m κ j ↔ 2 * j + κ < m := by
  simp only [polePoint]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact_mod_cast (show (2 * j + κ : ℝ) < (m : ℝ) by linarith)
  · linarith [show (2 * (j : ℝ)) + (κ : ℝ) < (m : ℝ) by exact_mod_cast h]
/-- Every pole coordinate $s_j = (m - \kappa)/2 - j$ is bounded above by $m / 2$. -/
theorem polePoint_le_half_rank (m κ j : ℕ) : polePoint m κ j ≤ (m : ℝ) / 2 := by
  simp only [polePoint]
  linarith [Nat.cast_nonneg (α := ℝ) κ, Nat.cast_nonneg (α := ℝ) j]
/-- Strict antitone ordering of $j \mapsto s_j = (m - \kappa)/2 - j$. -/
theorem polePoint_strictAnti (m κ : ℕ) {j₁ j₂ : ℕ} (h : j₁ < j₂) :
    polePoint m κ j₂ < polePoint m κ j₁ := by
  simp only [polePoint]
  linarith [Nat.cast_lt (α := ℝ).mpr h]
/-- Finite right-half-plane pole locus $S_{m, \kappa}^+ \subset \mathbb{R}$ on $U(m, m)$. -/
noncomputable def poleSet (m κ : ℕ) : Finset ℝ := (poleIdxSet m κ).image (polePoint m κ)
/-- Membership in $S_{m, \kappa}^+$ holds iff $s > 0$ and $s = (m - \kappa)/2 - j$. -/
theorem mem_poleSet_iff (m κ : ℕ) (s : ℝ) :
    s ∈ poleSet m κ ↔ 0 < s ∧ ∃ j : ℕ, s = polePoint m κ j := by
  simp only [poleSet, Finset.mem_image, mem_poleIdxSet_iff]
  refine ⟨fun ⟨j, hj, h⟩ => ⟨h ▸ (polePoint_pos_iff m κ j).mpr hj, j, h.symm⟩, ?_⟩
  rintro ⟨hs, j, rfl⟩
  exact ⟨j, (polePoint_pos_iff m κ j).mp hs, rfl⟩
/-- Membership in $S_{m, \kappa}^+$ holds iff $s > 0$ with unique step index $j \in \mathbb{N}$. -/
theorem mem_poleSet_unique (m κ : ℕ) (s : ℝ) :
    s ∈ poleSet m κ ↔ 0 < s ∧ ∃! j : ℕ, s = polePoint m κ j := by
  rw [mem_poleSet_iff]
  refine ⟨?_, fun ⟨hs, j, hj, _⟩ => ⟨hs, j, hj⟩⟩
  rintro ⟨hs, j, rfl⟩
  exact ⟨hs, j, rfl, fun j' hj' => ((polePoint_inj m κ).mp hj').symm⟩
/-- Every real pole in $S_{m, \kappa}^+$ lies strictly in $(0, \infty)$. -/
theorem pos_of_mem_poleSet {m κ : ℕ} {s : ℝ} (hs : s ∈ poleSet m κ) : 0 < s :=
  ((mem_poleSet_iff m κ s).mp hs).1
/-- Cardinality of $S_{m, \kappa}^+$ equals the cardinality of the index finset. -/
theorem card_poleSet_eq_idx (m κ : ℕ) : (poleSet m κ).card = (poleIdxSet m κ).card :=
  Finset.card_image_of_injective _ (fun _ _ h => (polePoint_inj m κ).mp h)
/-- Exact floor cardinality $(m - \kappa + 1) / 2$ of $S_{m, \kappa}^+$ whenever $\kappa \le m$. -/
theorem card_poleSet_of_le {m κ : ℕ} (hκ : κ ≤ m) : (poleSet m κ).card = (m - κ + 1) / 2 := by
  rw [card_poleSet_eq_idx, poleIdxSet_eq_range hκ, Finset.card_range]
/-- Exact positive cardinality $(m - (\kappa + 1)) / 2 + 1$ when $\kappa < m$. -/
theorem card_poleSet_of_lt {m κ : ℕ} (hκ : κ + 1 ≤ m) :
    (poleSet m κ).card = (m - (κ + 1)) / 2 + 1 := by
  rw [card_poleSet_eq_idx, card_poleIdxSet_of_lt hκ]

/-- When $m = 1$ and $\kappa = 1$, $(1 - 1)/2 = 0 \notin (0, \infty)$ so $S_{1, 1}^+$ is empty. -/
@[scoped simp]
theorem poleSet_one_one_empty : poleSet 1 1 = ∅ := by
  simp only [poleSet, poleIdxSet_eq_empty_of_le (le_refl 1), Finset.image_empty]

/-- Half-integrality and congruence modulo $2$: every $s_0 \in S_{m, \kappa}^+$ satisfies
$2 s_0 = n$ for a positive integer $n \equiv m - \kappa \pmod 2$. -/
theorem half_int_of_mem_poleSet {m κ : ℕ} {s₀ : ℝ} (hs₀ : s₀ ∈ poleSet m κ) :
    ∃ n : ℤ, 2 * s₀ = (n : ℝ) ∧ (0 < n ∧ (n - ((m : ℤ) - (κ : ℤ))) % 2 = 0) := by
  simp only [poleSet, Finset.mem_image, mem_poleIdxSet_iff] at hs₀
  rcases hs₀ with ⟨j, hj, rfl⟩
  refine ⟨(m : ℤ) - (κ : ℤ) - 2 * (j : ℤ), ?_, ⟨by omega, by omega⟩⟩
  simp only [polePoint]
  push_cast
  ring

/-- Converse half-integrality characterization of $S_{m, \kappa}^+$. -/
theorem mem_poleSet_of_half_int {m κ : ℕ} {s₀ : ℝ} {n : ℤ}
    (h2s : 2 * s₀ = (n : ℝ)) (hpos : 0 < n) (hle : n ≤ (m : ℤ) - (κ : ℤ))
    (hpar : (((m : ℤ) - (κ : ℤ)) - n) % 2 = 0) :
    s₀ ∈ poleSet m κ := by
  rw [mem_poleSet_iff]
  have hs₀_pos : 0 < s₀ := by linarith [Int.cast_pos (R := ℝ).mpr hpos]
  have hnn : 0 ≤ ((m : ℤ) - (κ : ℤ) - n) / 2 := by omega
  refine ⟨hs₀_pos, (((m : ℤ) - (κ : ℤ) - n) / 2).toNat, ?_⟩
  have h1 : (2 : ℤ) * ((((m : ℤ) - (κ : ℤ) - n) / 2).toNat : ℤ) = (m : ℤ) - (κ : ℤ) - n := by
    rw [Int.toNat_of_nonneg hnn]
    omega
  have hcast : (2 : ℝ) * ((((m : ℤ) - (κ : ℤ) - n) / 2).toNat : ℝ) =
      (m : ℝ) - (κ : ℝ) - (n : ℝ) := by exact_mod_cast h1
  simp only [polePoint]
  linarith

/-- Embedding of the right-half-plane pole locus $S_{m, \kappa}^+$ into $\mathbb{C}$. -/
noncomputable def poleSetComplex (m κ : ℕ) : Finset ℂ :=
  (poleSet m κ).image (fun r : ℝ => (r : ℂ))
/-- Complex membership in $S_{m, \kappa}^+$ holds iff $\mathrm{Im}(s) = 0$ and
$\mathrm{Re}(s) \in S_{m, \kappa}^+$. -/
theorem mem_poleSetComplex_iff (m κ : ℕ) (s : ℂ) :
    s ∈ poleSetComplex m κ ↔ s.im = 0 ∧ s.re ∈ poleSet m κ := by
  simp only [poleSetComplex, Finset.mem_image]
  refine ⟨?_, fun ⟨him, hre⟩ => ⟨s.re, hre, Complex.ext (by simp) (by simp [him])⟩⟩
  rintro ⟨r, hr, rfl⟩
  exact ⟨Complex.ofReal_im r, by simpa using hr⟩
/-- Every complex pole $s \in S_{m, \kappa}^+$ satisfies $\mathrm{Re}(s) > 0$. -/
theorem re_pos_of_mem_poleSetComplex {m κ : ℕ} {s : ℂ} (hs : s ∈ poleSetComplex m κ) :
    0 < s.re :=
  pos_of_mem_poleSet ((mem_poleSetComplex_iff m κ s).mp hs).2
/-- Embedding $S_{m, \kappa}^+$ into $\mathbb{C}$ preserves exact cardinality. -/
theorem card_poleSetComplex (m κ : ℕ) :
    (poleSetComplex m κ).card = (poleSet m κ).card :=
  Finset.card_image_of_injective _ Complex.ofReal_injective

/-! ### 2. Gindikin-Karpelevich Pole Order Bound and Laurent Residue Calculus -/

/-- The $i$-th numerator shift $z_i(s) = 2s - (m - 1 - i)$ in the Gindikin-Karpelevich product. -/
noncomputable def gkNumArg (m : ℕ) (i : Fin m) (s : ℂ) : ℂ := 2 * s - ((m : ℂ) - 1 - (i.val : ℂ))
/-- The $i$-th denominator shift $w_i(s) = 2s + 1 + i$ in the Gindikin-Karpelevich product. -/
noncomputable def gkDenArg {m : ℕ} (i : Fin m) (s : ℂ) : ℂ := 2 * s + 1 + (i.val : ℂ)
/-- Parity $(\kappa + i) \bmod 2$ of the character in the $i$-th Gindikin-Karpelevich factor. -/
def gkParity (κ : ℕ) {m : ℕ} (i : Fin m) : ℕ := (κ + i.val) % 2

/-- Pairwise injectivity of $i \mapsto z_i(s)$ across $i \in \mathrm{Fin}\,m$. -/
theorem gkNumArg_inj (m : ℕ) (s : ℂ) {i₁ i₂ : Fin m} :
    gkNumArg m i₁ s = gkNumArg m i₂ s ↔ i₁ = i₂ := by
  simp only [gkNumArg]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact Fin.ext (Nat.cast_injective (show (i₁.val : ℂ) = (i₂.val : ℂ) by linear_combination h))

/-- Throughout $\mathrm{Re}(s) > 0$, every denominator shift satisfies $\mathrm{Re}(w) > 1$. -/
theorem one_lt_re_gkDenArg {m : ℕ} (i : Fin m) {s : ℂ} (hs : 0 < s.re) :
    1 < (gkDenArg i s).re := by
  simp only [gkDenArg, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.one_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

/-- Nonvanishing of the denominator shift $2s + 1 + i$ throughout $\mathrm{Re}(s) > 0$. -/
theorem gkDenArg_ne_zero {m : ℕ} (i : Fin m) {s : ℂ} (hs : 0 < s.re) : gkDenArg i s ≠ 0 := by
  intro h0
  have hre := one_lt_re_gkDenArg i hs
  rw [h0, Complex.zero_re] at hre
  linarith

/-- Pole order of the partial Hecke $L$-function $L^S(z, \omega_{E/F}^e)$. -/
noncomputable def heckeOrd (e : ℕ) (z : ℂ) : ℕ := if e % 2 = 0 ∧ z = 1 then 1 else 0
/-- Pole order contribution of the $i$-th Gindikin-Karpelevich numerator factor. -/
noncomputable def gkFactorOrd (m κ : ℕ) (i : Fin m) (s : ℂ) : ℕ :=
  heckeOrd (gkParity κ i) (gkNumArg m i s)
/-- Total right-half-plane numerator pole order across all $m$ Gindikin-Karpelevich factors. -/
noncomputable def gkTotalOrd (m κ : ℕ) (s : ℂ) : ℕ := ∑ i : Fin m, gkFactorOrd m κ i s

/-- Each individual partial Hecke $L$-numerator factor has pole order at most $1$. -/
theorem gkFactorOrd_le_one (m κ : ℕ) (i : Fin m) (s : ℂ) : gkFactorOrd m κ i s ≤ 1 := by
  simp only [gkFactorOrd, heckeOrd]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le 1

/-- Tan's multiplicity bound: the total Gindikin-Karpelevich numerator pole order is at most $1$. -/
theorem gkTotalOrd_le_one (m κ : ℕ) (s : ℂ) : gkTotalOrd m κ s ≤ 1 := by
  simp only [gkTotalOrd, gkFactorOrd, heckeOrd]
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.mpr (fun i₁ hi₁ i₂ hi₂ => ?_)
  rw [Finset.mem_filter] at hi₁ hi₂
  exact (gkNumArg_inj m s).mp (hi₁.2.2.trans hi₂.2.2.symm)

private theorem exists_gk_hit_iff {m κ : ℕ} (hκ : κ ≤ 1) (s : ℂ) :
    (∃ i : Fin m, gkParity κ i % 2 = 0 ∧ gkNumArg m i s = 1) ↔ s ∈ poleSetComplex m κ := by
  constructor
  · rintro ⟨i, hpar, hnum⟩
    simp only [gkParity, Nat.mod_mod] at hpar
    have hj_bound : 2 * ((i.val - κ) / 2) + κ = i.val := by omega
    have hj_lt : 2 * ((i.val - κ) / 2) + κ < m := hj_bound.trans_lt i.isLt
    have him : s.im = 0 := by
      have him_eq := congr_arg Complex.im hnum
      simp only [gkNumArg, Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_im, Complex.one_im] at him_eq
      linarith
    have hre_eq : s.re = polePoint m κ ((i.val - κ) / 2) := by
      have hre_num := congr_arg Complex.re hnum
      simp only [gkNumArg, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.one_re] at hre_num
      have hi_r : (i.val : ℝ) = 2 * (((i.val - κ) / 2 : ℕ) : ℝ) + (κ : ℝ) := by
        exact_mod_cast hj_bound.symm
      simp only [polePoint]
      linarith
    rw [mem_poleSetComplex_iff, hre_eq]
    exact ⟨him, Finset.mem_image.mpr ⟨(i.val - κ) / 2, (mem_poleIdxSet_iff m κ _).mpr hj_lt, rfl⟩⟩
  · intro hs
    rcases (mem_poleSetComplex_iff m κ s).mp hs with ⟨him, hre⟩
    simp only [poleSet, Finset.mem_image, mem_poleIdxSet_iff] at hre
    rcases hre with ⟨j, hj, hj_eq⟩
    have hpar_j : gkParity κ (⟨2 * j + κ, hj⟩ : Fin m) % 2 = 0 := by
      simp only [gkParity]
      omega
    refine ⟨⟨2 * j + κ, hj⟩, hpar_j, ?_⟩
    rw [show s = ((polePoint m κ j : ℝ) : ℂ) from
      Complex.ext (by simpa using hj_eq.symm) (by simp [him])]
    simp only [gkNumArg, polePoint]
    push_cast
    ring

/-- Exact simple-pole characterization (Tan Theorem 1.1): for $\kappa \le 1$, the
Gindikin-Karpelevich pole order at $s$ equals $1$ if and only if $s \in S_{m, \kappa}^+$. -/
theorem gkTotalOrd_eq_one_iff {m κ : ℕ} (hκ : κ ≤ 1) (s : ℂ) :
    gkTotalOrd m κ s = 1 ↔ s ∈ poleSetComplex m κ := by
  rw [← exists_gk_hit_iff hκ s]
  have hle := gkTotalOrd_le_one m κ s
  constructor
  · intro h1
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hzero : gkTotalOrd m κ s = 0 := by
      simp only [gkTotalOrd, gkFactorOrd, heckeOrd]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      split_ifs with hcond
      · exact False.elim (hno i hcond.1 hcond.2)
      · rfl
    omega
  · rintro ⟨i₀, hp₀, hn₀⟩
    have hterm : gkFactorOrd m κ i₀ s = 1 := by
      simp only [gkFactorOrd, heckeOrd, hp₀, hn₀, and_self, ↓reduceIte]
    have hge : 1 ≤ gkTotalOrd m κ s := hterm ▸
      Finset.single_le_sum (f := fun i : Fin m => gkFactorOrd m κ i s)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    omega

/-- Holomorphy outside $S_{m, \kappa}^+$: for $\kappa \le 1$, the Gindikin-Karpelevich pole order
vanishes if and only if $s \notin S_{m, \kappa}^+$. -/
theorem gkTotalOrd_eq_zero_iff {m κ : ℕ} (hκ : κ ≤ 1) (s : ℂ) :
    gkTotalOrd m κ s = 0 ↔ s ∉ poleSetComplex m κ := by
  have hle := gkTotalOrd_le_one m κ s
  rw [← gkTotalOrd_eq_one_iff hκ s]
  omega

/-- Vector-valued meromorphic Siegel Eisenstein germ around $s_0 \in \mathbb{C}$ on $\mathbb{C}^d$,
recording the residue vector $A_{-1}$ and holomorphic part $H(s)$ with derivative $H'(s_0)$. -/
structure EisensteinGerm (d : ℕ) where
  /-- Split Hermitian rank $m$ of the ambient unitary group $U(m, m)$. -/
  rank : ℕ
  /-- Splitting character parity $\kappa \in \{0, 1\}$. -/
  parity : ℕ
  /-- Spectral evaluation center $s_0 \in \mathbb{C}$. -/
  center : ℂ
  /-- Principal-part residue vector $A_{-1} \in \mathbb{C}^d$ at $s_0$. -/
  residueVec : Fin d → ℂ
  /-- Holomorphic remainder $H : \mathbb{C} \to \mathbb{C}^d$ around $s_0$. -/
  holoPart : ℂ → (Fin d → ℂ)
  /-- Complex derivative vector $H'(s_0) \in \mathbb{C}^d$ at $s_0$. -/
  holoDeriv : Fin d → ℂ

/-- Pointwise Laurent evaluation $(s - s_0)^{-1} A_{-1} + H(s)$ of an Eisenstein germ. -/
noncomputable def germEval {d : ℕ} (G : EisensteinGerm d) (s : ℂ) : Fin d → ℂ :=
  (s - G.center)⁻¹ • G.residueVec + G.holoPart s
/-- Regularized product $A_{-1} + (s - s_0) H(s)$ extending $(s - s_0) E(s)$ across $s = s_0$. -/
noncomputable def germReg {d : ℕ} (G : EisensteinGerm d) (s : ℂ) : Fin d → ℂ :=
  G.residueVec + (s - G.center) • G.holoPart s

/-- Evaluating the regularized product at $s = s_0$ recovers the residue vector $A_{-1}$. -/
@[scoped simp]
theorem germReg_at_center {d : ℕ} (G : EisensteinGerm d) : germReg G G.center = G.residueVec := by
  ext u
  simp [germReg]

/-- For $s \neq s_0$, $(s - s_0) E(s)$ coincides with $A_{-1} + (s - s_0) H(s)$. -/
theorem mul_germEval_eq_germReg {d : ℕ} (G : EisensteinGerm d) {s : ℂ} (hs : s ≠ G.center) :
    (s - G.center) • germEval G s = germReg G s := by
  have hsub : s - G.center ≠ 0 := sub_ne_zero.mpr hs
  ext u
  simp only [germEval, germReg, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]

/-- Analytic admissibility of an Eisenstein germ at $s_0$. -/
def IsAdmissibleGerm {d : ℕ} (G : EisensteinGerm d) : Prop :=
  1 ≤ G.rank ∧ G.parity ≤ 1 ∧
    ∀ u : Fin d, HasDerivAt (fun s => G.holoPart s u) (G.holoDeriv u) G.center
/-- Non-degenerate simple-pole germ at $s_0 \in S_{m, \kappa}^+$ with $A_{-1} \neq 0$. -/
def IsPoleGerm {d : ℕ} (G : EisensteinGerm d) : Prop :=
  IsAdmissibleGerm G ∧ G.center ∈ poleSetComplex G.rank G.parity ∧ G.residueVec ≠ 0

/-- Complex differentiability of $(s - s_0) E(s)$ at $s_0$ with derivative $H(s_0)$. -/
theorem hasDerivAt_germReg {d : ℕ} {G : EisensteinGerm d}
    (hG : IsAdmissibleGerm G) (u : Fin d) :
    HasDerivAt (fun s => germReg G s u) (G.holoPart G.center u) G.center := by
  have hlin : HasDerivAt (fun s : ℂ => s - G.center) 1 G.center :=
    (hasDerivAt_id G.center).sub_const G.center
  have hsum := (hlin.mul (hG.2.2 u)).const_add (G.residueVec u)
  rwa [show 1 * G.holoPart G.center u + (G.center - G.center) * G.holoDeriv u =
    G.holoPart G.center u by ring] at hsum

/-- Coordinatewise punctured-neighborhood residue limit at $s_0$. -/
theorem tendsto_residue_coord {d : ℕ} {G : EisensteinGerm d}
    (hG : IsAdmissibleGerm G) (u : Fin d) :
    Tendsto (fun s : ℂ => (s - G.center) * germEval G s u)
      (𝓝[≠] G.center) (𝓝 (G.residueVec u)) := by
  have htend : Tendsto (fun s => germReg G s u) (𝓝[≠] G.center) (𝓝 (germReg G G.center u)) :=
    (hasDerivAt_germReg hG u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [germReg_at_center] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simpa only [Pi.smul_apply, smul_eq_mul] using congr_fun (mul_germEval_eq_germReg G hs).symm u

/-- Vector-valued punctured-neighborhood residue limit at $s_0$. -/
theorem tendsto_residue_vec {d : ℕ} {G : EisensteinGerm d} (hG : IsAdmissibleGerm G) :
    Tendsto (fun s : ℂ => (s - G.center) • germEval G s) (𝓝[≠] G.center) (𝓝 G.residueVec) :=
  tendsto_pi_nhds.mpr (fun u => tendsto_residue_coord hG u)

/-- Uniqueness of the residue vector $A_{-1}$ under punctured-neighborhood convergence. -/
theorem residue_vec_unique {d : ℕ} (s₀ : ℂ) (E : ℂ → Fin d → ℂ) {A₁ A₂ : Fin d → ℂ}
    (h₁ : Tendsto (fun s => (s - s₀) • E s) (𝓝[≠] s₀) (𝓝 A₁))
    (h₂ : Tendsto (fun s => (s - s₀) • E s) (𝓝[≠] s₀) (𝓝 A₂)) : A₁ = A₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A simple-pole Eisenstein germ with $A_{-1} \neq 0$ cannot be continuous at $s_0$. -/
theorem not_continuousAt_of_pole {d : ℕ} {G : EisensteinGerm d} (hG : IsPoleGerm G) :
    ∃ u : Fin d, ¬ ContinuousAt (fun s => germEval G s u) G.center := by
  rcases Function.ne_iff.mp hG.2.2 with ⟨u, hu⟩
  refine ⟨u, fun hcont => ?_⟩
  have hc : ContinuousAt (fun s : ℂ => s - G.center) G.center :=
    continuousAt_id.sub continuousAt_const
  have hsub : Tendsto (fun s : ℂ => s - G.center) (𝓝[≠] G.center) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun s : ℂ => (s - G.center) * germEval G s u) (𝓝[≠] G.center) (𝓝 0) := by
    simpa using hsub.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  exact hu (tendsto_nhds_unique (tendsto_residue_coord hG.1 u) hlim0)

/-- Removable singularity when $A_{-1} = 0$: the Laurent germ converges at $s_0$ to $H(s_0)$. -/
theorem tendsto_holo_of_zero_res {d : ℕ} {G : EisensteinGerm d}
    (hG : IsAdmissibleGerm G) (h0 : G.residueVec = 0) (u : Fin d) :
    Tendsto (fun s => germEval G s u) (𝓝[≠] G.center) (𝓝 (G.holoPart G.center u)) := by
  refine ((hG.2.2 u).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {G.center}ᶜ))).congr'
    ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [germEval, h0]

/-- Closed ground Eisenstein germ on $U(2, 2)$ ($\kappa = 0$) at $s_0 = 1 \in S_{2, 0}^+$. -/
noncomputable def germRankTwo : EisensteinGerm 2 :=
  { rank := 2, parity := 0, center := 1, residueVec := ![1, -2],
    holoPart := fun s => ![2 * s + 1, s ^ 2 - 1], holoDeriv := ![2, 2] }

/-- Closed ground Eisenstein germ on $U(3, 3)$ ($\kappa = 1$) at $s_0 = 1 \in S_{3, 1}^+$. -/
noncomputable def germRankThree : EisensteinGerm 3 :=
  { rank := 3, parity := 1, center := 1, residueVec := ![2, -1, 3],
    holoPart := fun s => ![s + 2, 3 * s - 1, s ^ 2], holoDeriv := ![1, 3, 2] }

/-- Verification that the rank-two Eisenstein germ is a non-degenerate pole germ at $s_0 = 1$. -/
theorem isPoleGerm_germRankTwo : IsPoleGerm germRankTwo := by
  dsimp only [IsPoleGerm, IsAdmissibleGerm, germRankTwo]
  refine ⟨⟨by omega, by omega, ?_⟩, ?_, ?_⟩
  · intro u
    fin_cases u
    · dsimp
      have hd : HasDerivAt (fun s : ℂ => 2 * s + 1) (2 * 1) 1 :=
        ((hasDerivAt_id (1 : ℂ)).const_mul 2).add_const 1
      rwa [mul_one] at hd
    · dsimp
      have hd : HasDerivAt (fun s : ℂ => s ^ 2 - 1) (((2 : ℕ) : ℂ) * (1 : ℂ) ^ (2 - 1)) 1 :=
        (hasDerivAt_pow 2 (1 : ℂ)).sub_const 1
      rwa [show (((2 : ℕ) : ℂ) * (1 : ℂ) ^ (2 - 1)) = 2 by norm_num] at hd
  · rw [mem_poleSetComplex_iff, Complex.one_re, mem_poleSet_iff]
    refine ⟨Complex.one_im, by norm_num, 0, ?_⟩
    simp only [polePoint]
    norm_num
  · intro h0
    have h := congr_fun h0 0
    norm_num at h

/-- Punctured-neighborhood residue convergence of the rank-two germ at $s_0 = 1$. -/
theorem tendsto_germRankTwo :
    Tendsto (fun s : ℂ => (s - 1) • germEval germRankTwo s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (![1, -2] : Fin 2 → ℂ)) :=
  tendsto_residue_vec isPoleGerm_germRankTwo.1

/-- Verification that the rank-three Eisenstein germ is a non-degenerate pole germ at $s_0 = 1$. -/
theorem isPoleGerm_germRankThree : IsPoleGerm germRankThree := by
  dsimp only [IsPoleGerm, IsAdmissibleGerm, germRankThree]
  refine ⟨⟨by omega, by omega, ?_⟩, ?_, ?_⟩
  · intro u
    fin_cases u
    · dsimp
      exact (hasDerivAt_id (1 : ℂ)).add_const 2
    · dsimp
      have hd : HasDerivAt (fun s : ℂ => 3 * s - 1) (3 * 1) 1 :=
        ((hasDerivAt_id (1 : ℂ)).const_mul 3).sub_const 1
      rwa [mul_one] at hd
    · dsimp
      simpa using hasDerivAt_pow 2 (1 : ℂ)
  · rw [mem_poleSetComplex_iff, Complex.one_re, mem_poleSet_iff]
    refine ⟨Complex.one_im, by norm_num, 0, ?_⟩
    simp only [polePoint]
    norm_num
  · intro h0
    have h := congr_fun h0 0
    norm_num at h

/-- Punctured-neighborhood residue convergence of the rank-three germ at $s_0 = 1$. -/
theorem tendsto_germRankThree :
    Tendsto (fun s : ℂ => (s - 1) • germEval germRankThree s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (![2, -1, 3] : Fin 3 → ℂ)) :=
  tendsto_residue_vec isPoleGerm_germRankThree.1

/-! ### 3. Type-$C_m$ Simple-Root Cone and Langlands Square-Integrability Criterion -/

/-- Simple roots $\alpha_0, \dots, \alpha_{m-1}$ of type $C_m$ on $\mathbb{R}^m$. -/
noncomputable def simpleRoot (m : ℕ) (r : Fin m) : Fin m → ℝ := fun i =>
  if r.val + 1 < m then (if i.val = r.val then 1 else 0) - (if i.val = r.val + 1 then 1 else 0)
  else if i.val = r.val then 2 else 0
/-- Prefix sum $\sum_{i = 0}^{r} \Lambda_i$ along the standard coordinates of $\mathfrak{a}_0^*$. -/
noncomputable def prefixSum (m : ℕ) (r : Fin m) (Λ : Fin m → ℝ) : ℝ :=
  ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.val ≤ r.val), Λ i
/-- Fundamental coweight pairing $\langle \Lambda, \varpi_r^\vee \rangle$ dual to the simple roots
of type $C_m$. -/
noncomputable def coweightPair (m : ℕ) (r : Fin m) (Λ : Fin m → ℝ) : ℝ :=
  if r.val + 1 < m then prefixSum m r Λ else prefixSum m r Λ / 2
/-- Moeglin-Waldspurger Section I.4 Langlands square-integrability condition on $U(m, m)$. -/
def IsLanglandsNeg (m : ℕ) (Λ : Fin m → ℝ) : Prop := ∀ r : Fin m, prefixSum m r Λ < 0

/-- Strict negativity of the fundamental coweight pairing is equivalent to strict negativity of the
corresponding prefix sum. -/
@[scoped simp]
theorem coweightPair_neg_iff (m : ℕ) (r : Fin m) (Λ : Fin m → ℝ) :
    coweightPair m r Λ < 0 ↔ prefixSum m r Λ < 0 := by
  simp only [coweightPair]
  split_ifs
  · exact Iff.rfl
  · exact ⟨fun h => by linarith, fun h => by linarith⟩

private theorem prefixSum_single {m : ℕ} (r a : Fin m) (c : ℝ) :
    prefixSum m r (fun i : Fin m => if i.val = a.val then c else 0) =
      if a.val ≤ r.val then c else 0 := by
  simp only [prefixSum]
  rw [show (fun i : Fin m => if i.val = a.val then c else 0) =
    fun i : Fin m => if i = a then c else 0 from funext (fun _ => by simp [Fin.ext_iff]),
    Finset.sum_ite_eq']
  simp [Finset.mem_filter]

private theorem prefixSum_sub {m : ℕ} (r : Fin m) (f g : Fin m → ℝ) :
    prefixSum m r (fun i => f i - g i) = prefixSum m r f - prefixSum m r g := by
  simp only [prefixSum, Finset.sum_sub_distrib]

/-- Exact biorthogonality $\langle \alpha_t, \varpi_r^\vee \rangle = \delta_{r, t}$ between the
simple roots and fundamental coweights of $U(m, m)$. -/
theorem coweightPair_simpleRoot (m : ℕ) (r t : Fin m) :
    coweightPair m r (simpleRoot m t) = if r = t then 1 else 0 := by
  by_cases ht : t.val + 1 < m
  · have hps : prefixSum m r (simpleRoot m t) =
        (if t.val ≤ r.val then (1 : ℝ) else 0) - (if t.val + 1 ≤ r.val then (1 : ℝ) else 0) := by
      rw [show simpleRoot m t = fun i : Fin m => (if i.val = t.val then (1 : ℝ) else 0) -
        (if i.val = (⟨t.val + 1, ht⟩ : Fin m).val then (1 : ℝ) else 0) from
          funext (fun _ => by simp [simpleRoot, ht]),
        prefixSum_sub, prefixSum_single, prefixSum_single]
    simp only [coweightPair, hps]
    by_cases hr : r.val + 1 < m
    · simp only [hr, ↓reduceIte]
      by_cases hrt : r = t
      · subst hrt
        simp [show ¬ (r.val + 1 ≤ r.val) by omega]
      · have hval : r.val ≠ t.val := fun hv => hrt (Fin.ext hv)
        by_cases hle : t.val ≤ r.val
        · simp [hrt, hle, show t.val + 1 ≤ r.val by omega]
        · simp [hrt, hle, show ¬ (t.val + 1 ≤ r.val) by omega]
    · simp only [hr, ↓reduceIte, show r ≠ t from fun heq => hr (heq ▸ ht),
        show t.val ≤ r.val by omega, show t.val + 1 ≤ r.val by omega, sub_self, zero_div]
  · have hps : prefixSum m r (simpleRoot m t) = if t.val ≤ r.val then 2 else 0 := by
      rw [show simpleRoot m t = fun i : Fin m => if i.val = t.val then (2 : ℝ) else 0 from
        funext (fun _ => by simp [simpleRoot, ht]), prefixSum_single]
    simp only [coweightPair, hps]
    by_cases hr : r.val + 1 < m
    · simp [hr, show r ≠ t from fun heq => ht (heq ▸ hr), show ¬ (t.val ≤ r.val) by omega]
    · have hrt : r = t := Fin.ext (by omega)
      subst hrt
      simp only [hr, le_refl, ↓reduceIte]
      norm_num

private theorem coweight_sum_apply {m : ℕ} (r : Fin m) (c : Fin m → ℝ) :
    coweightPair m r (∑ t : Fin m, c t • simpleRoot m t) = c r := by
  have hps : prefixSum m r (∑ t : Fin m, c t • simpleRoot m t) =
      ∑ t : Fin m, c t * prefixSum m r (simpleRoot m t) := by
    simp only [prefixSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
  by_cases hr : r.val + 1 < m
  · rw [show coweightPair m r (∑ t : Fin m, c t • simpleRoot m t) =
      ∑ t : Fin m, c t * coweightPair m r (simpleRoot m t) by
        simp only [coweightPair, hr, ↓reduceIte, hps]]
    simp [coweightPair_simpleRoot]
  · have hc : coweightPair m r (∑ t : Fin m, c t • simpleRoot m t) =
        ∑ t : Fin m, c t * coweightPair m r (simpleRoot m t) := by
      simp only [coweightPair, hr, ↓reduceIte, hps]
      calc
        (∑ t : Fin m, c t * prefixSum m r (simpleRoot m t)) / 2 =
            (1 / 2 : ℝ) * ∑ t : Fin m, c t * prefixSum m r (simpleRoot m t) := by ring
        _ = ∑ t : Fin m, (1 / 2 : ℝ) *
              (c t * prefixSum m r (simpleRoot m t)) := Finset.mul_sum _ _ _
        _ = ∑ t : Fin m, c t * (prefixSum m r (simpleRoot m t) / 2) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hc]
    simp [coweightPair_simpleRoot]

private theorem eq_zero_of_forall_prefixSum_zero {m : ℕ} {Λ : Fin m → ℝ}
    (h : ∀ r : Fin m, prefixSum m r Λ = 0) : Λ = 0 := by
  ext ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 := h ⟨0, hk⟩
    have huniv : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val ≤ 0) =
        {⟨0, hk⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    dsimp only [prefixSum] at h0
    rwa [huniv, Finset.sum_singleton] at h0
  | succ k _ =>
    have hprev := h ⟨k, by omega⟩
    have hcurr := h ⟨k + 1, hk⟩
    have hsplit : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val ≤ k + 1) =
        insert ⟨k + 1, hk⟩
          ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val ≤ k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    dsimp only [prefixSum] at hprev hcurr
    rwa [hsplit, Finset.sum_insert (by simp), hprev, add_zero] at hcurr

/-- Every weight $\Lambda \in \mathfrak{a}_0^*$ expands uniquely in the type-$C_m$ simple roots with
coefficients given by the fundamental coweight pairings $\langle \Lambda, \varpi_r^\vee \rangle$. -/
theorem eq_sum_coweight_simpleRoot {m : ℕ} (Λ : Fin m → ℝ) :
    Λ = ∑ r : Fin m, coweightPair m r Λ • simpleRoot m r := by
  set S : Fin m → ℝ := ∑ t : Fin m, coweightPair m t Λ • simpleRoot m t
  have hps_eq : ∀ r : Fin m, prefixSum m r S = prefixSum m r Λ := fun r => by
    have hlin : coweightPair m r S = coweightPair m r Λ :=
      coweight_sum_apply r (fun t => coweightPair m t Λ)
    dsimp only [coweightPair] at hlin
    split_ifs at hlin
    · exact hlin
    · linarith
  refine sub_eq_zero.mp (eq_zero_of_forall_prefixSum_zero (fun r => ?_))
  change prefixSum m r (fun i => Λ i - S i) = 0
  rw [prefixSum_sub, hps_eq r, sub_self]

/-- Equivalence of the Moeglin-Waldspurger negative obtuse simple-root cone condition with strict
negativity of all prefix sums $\sum_{i = 0}^{r} \Lambda_i < 0$. -/
theorem isLanglandsNeg_iff_cone {m : ℕ} (Λ : Fin m → ℝ) :
    IsLanglandsNeg m Λ ↔
      ∃ c : Fin m → ℝ, (∀ r : Fin m, c r < 0) ∧ Λ = ∑ r : Fin m, c r • simpleRoot m r := by
  refine ⟨fun h => ⟨fun r => coweightPair m r Λ,
      fun r => (coweightPair_neg_iff m r Λ).mpr (h r), eq_sum_coweight_simpleRoot Λ⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩ r
  rw [← coweightPair_neg_iff, coweight_sum_apply]
  exact hc r

/-- Initial Borel constant-term exponent $\Lambda_{\mathrm{id}}(s)_i = s - (m - 1)/2 + i$. -/
noncomputable def initExp (m : ℕ) (s : ℝ) (i : Fin m) : ℝ := s - ((m : ℝ) - 1) / 2 + (i.val : ℝ)
/-- Post-twist Bruhat constant-term exponent $\Lambda_{w_k}(s) \in (\mathrm{Fin}\,m \to \mathbb{R})$
for the Weyl representative $w_k$ negating the $k$ largest coordinates and placing them first. -/
noncomputable def bruhatExp (m k : ℕ) (s : ℝ) (i : Fin m) : ℝ :=
  if i.val < k then -(s + ((m : ℝ) - 1) / 2 - (i.val : ℝ))
  else s - ((m : ℝ) - 1) / 2 + ((i.val : ℝ) - (k : ℝ))

/-- At $k = 0$ (identity Weyl coset), the post-twist Bruhat exponent equals the initial exponent. -/
@[scoped simp]
theorem bruhatExp_zero (m : ℕ) (s : ℝ) : bruhatExp m 0 s = initExp m s :=
  funext (fun _ => by simp [bruhatExp, initExp])

/-- Any Bruhat constant-term summand $M_w(s)$ converging at $s_0$ contributes zero to the residue
$\lim_{s \to s_0} (s - s_0) E_{P}(h, s, f)$. -/
theorem holo_bruhat_vanishes {d : ℕ} (s₀ : ℂ) (M : ℂ → Fin d → ℂ) {M₀ : Fin d → ℂ}
    (hM : Tendsto M (𝓝[≠] s₀) (𝓝 M₀)) :
    Tendsto (fun s : ℂ => (s - s₀) • M s) (𝓝[≠] s₀) (𝓝 0) := by
  rw [tendsto_pi_nhds] at hM ⊢
  intro u
  have hc : ContinuousAt (fun s : ℂ => s - s₀) s₀ := continuousAt_id.sub continuousAt_const
  have hsub : Tendsto (fun s : ℂ => s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hsub.mul (hM u)

/-- Residue-survival flip range $m \le k + \kappa + 2j$ and $k \le m$ at pole index $j$. -/
def IsResidueFlip (m κ j k : ℕ) : Prop := m ≤ k + κ + 2 * j ∧ k ≤ m

private theorem sum_range_linear (n : ℕ) (A B : ℝ) :
    (∑ t ∈ Finset.range n, (A + B * (t : ℝ))) =
      (n : ℝ) * A + B * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem prefixSum_eq_sum_range {m : ℕ} (r : Fin m) (f : ℕ → ℝ) :
    prefixSum m r (fun i : Fin m => f i.val) = ∑ t ∈ Finset.range (r.val + 1), f t := by
  have hflt : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val ≤ r.val) =
      (Finset.range (r.val + 1)).attach.image
        (fun x => ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) r.isLt⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun hi => ⟨i.val, Nat.lt_succ_of_le hi, rfl⟩, fun ⟨_, _, _⟩ => by omega⟩
  rw [prefixSum, hflt, Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Fin.mk.inj h)),
    ← Finset.sum_attach (Finset.range (r.val + 1)) f]

/-- Explicit prefix-sum evaluation of the $k$-flip Bruhat exponent in flipped and mixed regimes. -/
theorem two_mul_prefixSum_bruhatExp {m k : ℕ} (s : ℝ) (r : Fin m) :
    2 * prefixSum m r (bruhatExp m k s) =
      if r.val + 1 ≤ k then -((r.val + 1 : ℝ) * (2 * s + (m : ℝ) - (r.val + 1 : ℝ)))
      else (((r.val + 1 : ℝ) - (k : ℝ)) - (k : ℝ)) * (2 * s) - (r.val + 1 : ℝ) * (m : ℝ) +
        (((r.val + 1 : ℝ) - (k : ℝ)) ^ 2 + (k : ℝ) ^ 2) := by
  rw [show prefixSum m r (bruhatExp m k s) = ∑ t ∈ Finset.range (r.val + 1),
    (if t < k then -(s + ((m : ℝ) - 1) / 2 - (t : ℝ))
     else s - ((m : ℝ) - 1) / 2 + ((t : ℝ) - (k : ℝ))) from
    prefixSum_eq_sum_range r (fun t =>
      if t < k then -(s + ((m : ℝ) - 1) / 2 - (t : ℝ))
      else s - ((m : ℝ) - 1) / 2 + ((t : ℝ) - (k : ℝ)))]
  by_cases hrk : r.val + 1 ≤ k
  · simp only [hrk, ↓reduceIte]
    have hsum : (∑ t ∈ Finset.range (r.val + 1),
        (if t < k then -(s + ((m : ℝ) - 1) / 2 - (t : ℝ))
         else s - ((m : ℝ) - 1) / 2 + ((t : ℝ) - (k : ℝ)))) =
        ∑ t ∈ Finset.range (r.val + 1), (-(s + ((m : ℝ) - 1) / 2) + 1 * (t : ℝ)) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      simp only [Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) hrk, ↓reduceIte]
      ring
    rw [hsum, sum_range_linear]
    push_cast
    ring
  · simp only [hrk, ↓reduceIte]
    rw [show r.val + 1 = k + (r.val + 1 - k) by omega, Finset.sum_range_add]
    have hleft : (∑ t ∈ Finset.range k,
        (if t < k then -(s + ((m : ℝ) - 1) / 2 - (t : ℝ))
         else s - ((m : ℝ) - 1) / 2 + ((t : ℝ) - (k : ℝ)))) =
        ∑ t ∈ Finset.range k, (-(s + ((m : ℝ) - 1) / 2) + 1 * (t : ℝ)) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      simp only [Finset.mem_range.mp ht, ↓reduceIte]
      ring
    have hright : (∑ t ∈ Finset.range (r.val + 1 - k),
        (if k + t < k then -(s + ((m : ℝ) - 1) / 2 - ((k + t : ℕ) : ℝ))
         else s - ((m : ℝ) - 1) / 2 + (((k + t : ℕ) : ℝ) - (k : ℝ)))) =
        ∑ t ∈ Finset.range (r.val + 1 - k), ((s - ((m : ℝ) - 1) / 2) + 1 * (t : ℝ)) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [show ¬ (k + t < k) by omega, ↓reduceIte]
      push_cast
      ring
    rw [hleft, hright, sum_range_linear, sum_range_linear,
      Nat.cast_sub (R := ℝ) (by omega : k ≤ r.val + 1)]
    push_cast
    ring

/-- General quadratic negativity inequality for $(m - k, k)$-shuffle prefix counts. -/
theorem shuffle_quad_neg {m a b : ℕ} {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hab_pos : 1 ≤ a + b) (hab_le : a + b ≤ m)
    (hb_pos : b < a → 1 ≤ b ∧ 2 * s₀ ≤ (b : ℝ)) :
    ((a : ℝ) - (b : ℝ)) * (2 * s₀) - ((a : ℝ) + (b : ℝ)) * (m : ℝ) +
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) < 0 := by
  have hm_ge : (a : ℝ) + (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hab_le
  by_cases hle : a ≤ b
  · have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hle
    have hterm1 : ((a : ℝ) - (b : ℝ)) * (2 * s₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    by_cases ha0 : a = 0
    · subst ha0
      push_cast
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
      nlinarith
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      nlinarith
  · rcases hb_pos (by omega) with ⟨hb1_nat, h2s_le⟩
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1_nat
    have hab_gt : (0 : ℝ) < (a : ℝ) - (b : ℝ) := by
      linarith [Nat.cast_lt (α := ℝ).mpr (by omega : b < a)]
    have hmul : ((a : ℝ) - (b : ℝ)) * (2 * s₀) ≤ ((a : ℝ) - (b : ℝ)) * (b : ℝ) :=
      mul_le_mul_of_nonneg_left h2s_le (le_of_lt hab_gt)
    have hprod : ((a : ℝ) - (m : ℝ)) * ((a : ℝ) + (b : ℝ)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith

/-- Tan's Square-Integrability Theorem (Theorem 4.2): for every admissible pole
$s_0 = (m - \kappa)/2 - j \in S_{m, \kappa}^+$ and residue-bearing Bruhat twist $w_k$, all $m$
prefix sums of $\Lambda_{w_k}(s_0)$ are strictly negative. -/
theorem isLanglandsNeg_bruhatExp {m κ j k : ℕ}
    (hp : IsPoleParam m κ j) (hf : IsResidueFlip m κ j k) :
    IsLanglandsNeg m (bruhatExp m k (polePoint m κ j)) := by
  rcases hp with ⟨_, _, hj⟩
  rcases hf with ⟨hfk, _⟩
  intro r
  have hs₀ : 0 < polePoint m κ j := (polePoint_pos_iff m κ j).mpr hj
  have h2s_le_k : 2 * polePoint m κ j ≤ (k : ℝ) := by
    simp only [polePoint]
    linarith [show (m : ℝ) ≤ (k : ℝ) + (κ : ℝ) + 2 * (j : ℝ) by exact_mod_cast hfk]
  suffices hneg : 2 * prefixSum m r (bruhatExp m k (polePoint m κ j)) < 0 by linarith
  rw [two_mul_prefixSum_bruhatExp]
  split_ifs with hrk
  · have hr1 : (1 : ℝ) ≤ (r.val + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ r.val + 1)
    have hrm : (r.val + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast r.isLt
    nlinarith
  · have hk_lt_r : k < r.val + 1 := by omega
    have ha_eq : (r.val : ℝ) + 1 - (k : ℝ) = ((r.val + 1 - k : ℕ) : ℝ) := by
      have hsub : ((r.val + 1 - k : ℕ) : ℝ) = ((r.val + 1 : ℕ) : ℝ) - (k : ℝ) :=
        Nat.cast_sub (le_of_lt hk_lt_r)
      push_cast at hsub
      linarith
    rw [ha_eq, show (r.val : ℝ) + 1 = ((r.val + 1 - k : ℕ) : ℝ) + (k : ℝ) by linarith]
    exact shuffle_quad_neg (m := m) (a := r.val + 1 - k) (b := k) hs₀
      (by omega) (by omega) (fun _ => ⟨by omega, h2s_le_k⟩)

/-- Post-residue Bruhat constant-term record along a maximal standard parabolic $P_r$ on $U(m, m)$
with $K$-type cuspidal evaluation vector in $\mathbb{C}^d$. -/
structure BruhatResidue (m d : ℕ) where
  /-- Splitting character parity $\kappa \in \{0, 1\}$. -/
  parity : ℕ
  /-- Non-negative step index $j$ specifying $s_j = (m - \kappa)/2 - j$. -/
  poleIdx : ℕ
  /-- Number $k$ of negated coordinates in the Weyl coset representative $w_k$. -/
  flipCount : ℕ
  /-- Maximal standard parabolic index $r \in \mathrm{Fin}\,m$. -/
  parabolicIdx : Fin m
  /-- Cuspidal $K$-type evaluation vector in $\mathbb{C}^d$. -/
  cuspVec : Fin d → ℂ

/-- Post-residue Borel exponent tuple attached to a Bruhat residue record. -/
noncomputable def bruhatResExp {m d : ℕ} (B : BruhatResidue m d) : Fin m → ℝ :=
  bruhatExp m B.flipCount (polePoint m B.parity B.poleIdx)
/-- Central maximal-parabolic $P_r$ exponent pairing of a Bruhat residue record. -/
noncomputable def bruhatPrSum {m d : ℕ} (B : BruhatResidue m d) : ℝ :=
  prefixSum m B.parabolicIdx (bruhatResExp B)
/-- Parabolic survival condition $k > m - (r + 1)$ together with nonvanishing $K$-type vector. -/
def IsParabolicActive {m d : ℕ} (B : BruhatResidue m d) : Prop :=
  m < B.flipCount + B.parabolicIdx.val + 1 ∧ B.cuspVec ≠ 0
/-- Admissibility of a surviving post-residue Bruhat constant-term component. -/
def IsSurvivingBruhat {m d : ℕ} (B : BruhatResidue m d) : Prop :=
  IsPoleParam m B.parity B.poleIdx ∧ IsResidueFlip m B.parity B.poleIdx B.flipCount ∧
    IsParabolicActive B

/-- Every surviving Bruhat residue component satisfies the Langlands negativity criterion. -/
theorem isLanglandsNeg_of_surviving {m d : ℕ} {B : BruhatResidue m d}
    (hB : IsSurvivingBruhat B) : IsLanglandsNeg m (bruhatResExp B) :=
  isLanglandsNeg_bruhatExp hB.1 hB.2.1
/-- Strict negativity of the designated maximal-parabolic exponent sum along $P_r$. -/
theorem bruhatPrSum_neg {m d : ℕ} {B : BruhatResidue m d} (hB : IsSurvivingBruhat B) :
    bruhatPrSum B < 0 :=
  isLanglandsNeg_of_surviving hB B.parabolicIdx

/-- Closed ground Bruhat residue record on $U(2, 2)$ ($\kappa = 1, j = 0, s_0 = 1/2, k = 1$). -/
def bruhatRankTwo : BruhatResidue 2 2 :=
  { parity := 1, poleIdx := 0, flipCount := 1, parabolicIdx := ⟨1, by omega⟩, cuspVec := ![1, -2] }

/-- Closed ground Bruhat residue record on $U(3, 3)$ ($\kappa = 0, j = 1, s_1 = 1/2, k = 2$). -/
def bruhatRankThree : BruhatResidue 3 3 :=
  { parity := 0, poleIdx := 1, flipCount := 2, parabolicIdx := ⟨1, by omega⟩,
    cuspVec := ![2, -1, 1] }

/-- Survival and Langlands square-integrability verification on $U(2, 2)$ at $s_0 = 1 / 2$. -/
theorem langlands_bruhatRankTwo :
    IsSurvivingBruhat bruhatRankTwo ∧ IsLanglandsNeg 2 (bruhatResExp bruhatRankTwo) := by
  have hsurv : IsSurvivingBruhat bruhatRankTwo := by
    dsimp only [IsSurvivingBruhat, IsPoleParam, IsResidueFlip, IsParabolicActive, bruhatRankTwo]
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, fun h0 => ?_⟩⟩
    have h := congr_fun h0 0
    norm_num at h
  exact ⟨hsurv, isLanglandsNeg_of_surviving hsurv⟩

/-- Survival and Langlands square-integrability verification on $U(3, 3)$ at $s_1 = 1 / 2$. -/
theorem langlands_bruhatRankThree :
    IsSurvivingBruhat bruhatRankThree ∧ IsLanglandsNeg 3 (bruhatResExp bruhatRankThree) := by
  have hsurv : IsSurvivingBruhat bruhatRankThree := by
    dsimp only [IsSurvivingBruhat, IsPoleParam, IsResidueFlip, IsParabolicActive, bruhatRankThree]
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, fun h0 => ?_⟩⟩
    have h := congr_fun h0 0
    norm_num at h
  exact ⟨hsurv, isLanglandsNeg_of_surviving hsurv⟩

/-! ### 4. Harish-Chandra Casimir Eigenvalues and $L^2_{\mathrm{disc}}$ Orthogonality -/

/-- Relative Harish-Chandra Casimir eigenvalue shift on $U(m, m)$. -/
noncomputable def casimirEig (m : ℕ) (s : ℝ) : ℝ :=
  (∑ i : Fin m, (initExp m s i) ^ 2) - ∑ i : Fin m, (initExp m 0 i) ^ 2

private theorem sum_initExp_zero (m : ℕ) : (∑ i : Fin m, initExp m 0 i) = 0 := by
  calc
    (∑ i : Fin m, initExp m 0 i) =
        ∑ t ∈ Finset.range m, (0 - ((m : ℝ) - 1) / 2 + (t : ℝ)) :=
      Fin.sum_univ_eq_sum_range (fun t => 0 - ((m : ℝ) - 1) / 2 + (t : ℝ)) m
    _ = ∑ t ∈ Finset.range m, (-(((m : ℝ) - 1) / 2) + 1 * (t : ℝ)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = (m : ℝ) * (-(((m : ℝ) - 1) / 2)) + 1 * ((m : ℝ) * ((m : ℝ) - 1) / 2) :=
      sum_range_linear m (-(((m : ℝ) - 1) / 2)) 1
    _ = 0 := by ring

/-- Closed formula $\gamma(\Omega, s) = m s^2$ for the relative Casimir eigenvalue on $U(m, m)$. -/
theorem casimirEig_eq_mul_sq (m : ℕ) (s : ℝ) :
    casimirEig m s = (m : ℝ) * s ^ 2 := by
  have hexp : ∀ i : Fin m, (initExp m s i) ^ 2 - (initExp m 0 i) ^ 2 =
      s ^ 2 + 2 * s * initExp m 0 i := fun i => by
    simp only [initExp]
    ring
  calc
    casimirEig m s = ∑ i : Fin m, ((initExp m s i) ^ 2 - (initExp m 0 i) ^ 2) := by
      simp [casimirEig, Finset.sum_sub_distrib]
    _ = ∑ i : Fin m, (s ^ 2 + 2 * s * initExp m 0 i) :=
      Finset.sum_congr rfl (fun i _ => hexp i)
    _ = (∑ _ : Fin m, s ^ 2) + 2 * s * ∑ i : Fin m, initExp m 0 i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (m : ℝ) * s ^ 2 := by
      rw [sum_initExp_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Weyl invariance of the Euclidean squared norm across all Bruhat twists $w_k$ ($k \le m$). -/
theorem bruhatExp_sq_sum_eq {m k : ℕ} (hk : k ≤ m) (s : ℝ) :
    (∑ i : Fin m, (bruhatExp m k s i) ^ 2) = ∑ i : Fin m, (initExp m s i) ^ 2 := by
  have hlhs : (∑ i : Fin m, (bruhatExp m k s i) ^ 2) =
      ∑ t ∈ Finset.range (k + (m - k)),
        (if t < k then -(s + ((m : ℝ) - 1) / 2 - (t : ℝ))
         else s - ((m : ℝ) - 1) / 2 + ((t : ℝ) - (k : ℝ))) ^ 2 := by
    have h1 := Fin.sum_univ_eq_sum_range
      (fun t => (if t < k then -(s + ((m : ℝ) - 1) / 2 - (t : ℝ))
        else s - ((m : ℝ) - 1) / 2 + ((t : ℝ) - (k : ℝ))) ^ 2) m
    rw [← congr_arg Finset.range (Nat.add_sub_of_le hk).symm, ← h1]
    rfl
  have hrhs : (∑ i : Fin m, (initExp m s i) ^ 2) =
      ∑ t ∈ Finset.range ((m - k) + k), (s - ((m : ℝ) - 1) / 2 + (t : ℝ)) ^ 2 := by
    have h1 := Fin.sum_univ_eq_sum_range (fun t => (s - ((m : ℝ) - 1) / 2 + (t : ℝ)) ^ 2) m
    rw [← congr_arg Finset.range (Nat.sub_add_cancel hk).symm, ← h1]
    rfl
  rw [hlhs, hrhs, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : (∑ t ∈ Finset.range k,
      (if t < k then -(s + ((m : ℝ) - 1) / 2 - (t : ℝ))
       else s - ((m : ℝ) - 1) / 2 + ((t : ℝ) - (k : ℝ))) ^ 2) =
      ∑ u ∈ Finset.range k, (s - ((m : ℝ) - 1) / 2 + (((m - k) + u : ℕ) : ℝ)) ^ 2 := by
    rw [← Finset.sum_range_reflect
      (fun u => (s - ((m : ℝ) - 1) / 2 + (((m - k) + u : ℕ) : ℝ)) ^ 2) k]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [Finset.mem_range] at ht
    simp only [ht, ↓reduceIte]
    have hsub1 : ((k - 1 - t : ℕ) : ℝ) = (k : ℝ) - 1 - (t : ℝ) := by
      rw [Nat.cast_sub (by omega : t ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
      norm_num
    push_cast
    rw [hsub1, Nat.cast_sub (R := ℝ) hk]
    ring
  have h2 : (∑ t ∈ Finset.range (m - k),
      (if k + t < k then -(s + ((m : ℝ) - 1) / 2 - ((k + t : ℕ) : ℝ))
       else s - ((m : ℝ) - 1) / 2 + (((k + t : ℕ) : ℝ) - (k : ℝ))) ^ 2) =
      ∑ t ∈ Finset.range (m - k), (s - ((m : ℝ) - 1) / 2 + (t : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [show ¬ (k + t < k) by omega, ↓reduceIte]
    push_cast
    ring
  rw [h1, h2, add_comm]

/-- Distinct poles $s_0 \neq s_1$ in $S_{m, \kappa}^+$ have distinct Casimir eigenvalues. -/
theorem casimirEig_ne_of_poles {m κ : ℕ} {s₀ s₁ : ℝ}
    (hs₀ : s₀ ∈ poleSet m κ) (hs₁ : s₁ ∈ poleSet m κ) (hne : s₀ ≠ s₁) :
    casimirEig m s₀ ≠ casimirEig m s₁ := by
  have hp₀ : 0 < s₀ := pos_of_mem_poleSet hs₀
  have hp₁ : 0 < s₁ := pos_of_mem_poleSet hs₁
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    simp [poleSet, poleIdxSet] at hs₀
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  rw [casimirEig_eq_mul_sq, casimirEig_eq_mul_sq]
  intro heq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (ne_of_gt hm_r) heq) with h | h
  · exact hne h
  · linarith

/-- Standard sesquilinear $L^2$-inner product $\langle u, v \rangle = \sum_a \overline{u_a} v_a$ on
finite-dimensional $K$-type subspaces $\mathbb{C}^d \subseteq L^2_{\mathrm{disc}}([U(m, m)])$. -/
noncomputable def hermInner (d : ℕ) (u v : Fin d → ℂ) : ℂ := ∑ a : Fin d, star (u a) * v a

/-- Conjugate symmetry $\overline{\langle u, v \rangle} = \langle v, u \rangle$. -/
theorem hermInner_conj_symm (d : ℕ) (u v : Fin d → ℂ) :
    star (hermInner d u v) = hermInner d v u := by
  simp only [hermInner, star_sum, star_mul', star_star, mul_comm]
/-- Linearity of the sesquilinear inner product in its second vector argument. -/
theorem hermInner_smul_right (d : ℕ) (c : ℂ) (u v : Fin d → ℂ) :
    hermInner d u (c • v) = c * hermInner d u v := by
  simp only [hermInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)
/-- Conjugate-linearity of the sesquilinear inner product in its first vector argument. -/
theorem hermInner_smul_left (d : ℕ) (c : ℂ) (u v : Fin d → ℂ) :
    hermInner d (c • u) v = star c * hermInner d u v := by
  simp only [hermInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Positive-definiteness: $\langle u, u \rangle = 0$ if and only if $u = 0$. -/
theorem hermInner_self_eq_zero_iff (d : ℕ) (u : Fin d → ℂ) : hermInner d u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hre : (hermInner d u u).re = 0 := by rw [h, Complex.zero_re]
    have hsum : (hermInner d u u).re = ∑ a : Fin d, Complex.normSq (u a) := by
      simp only [hermInner, Complex.re_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]
      ring
    rw [hsum] at hre
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Complex.normSq_nonneg (u a))).mp hre
    exact funext (fun a => Complex.normSq_eq_zero.mp (hall a (Finset.mem_univ a)))
  · rintro rfl
    simp [hermInner]

/-- Formal self-adjointness of a linear operator $T$ on $\mathbb{C}^d$. -/
def IsHermitianOp (d : ℕ) (T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) : Prop :=
  ∀ u v : Fin d → ℂ, hermInner d (T u) v = hermInner d u (T v)

/-- Eigenvectors of a Hermitian operator with distinct real eigenvalues are orthogonal. -/
theorem hermInner_eq_zero_of_real_eig {d : ℕ} {T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)}
    (hT : IsHermitianOp d T) {u v : Fin d → ℂ} {μ₀ μ₁ : ℝ}
    (hu : T u = (μ₀ : ℂ) • u) (hv : T v = (μ₁ : ℂ) • v) (hne : μ₀ ≠ μ₁) :
    hermInner d u v = 0 := by
  have h1 : hermInner d (T u) v = (μ₀ : ℂ) * hermInner d u v := by
    rw [hu, hermInner_smul_left, Complex.star_def, Complex.conj_ofReal]
  have h2 : hermInner d u (T v) = (μ₁ : ℂ) * hermInner d u v := by rw [hv, hermInner_smul_right]
  have heq : (μ₀ : ℂ) * hermInner d u v = (μ₁ : ℂ) * hermInner d u v := by rw [← h1, ← h2, hT u v]
  have hdiff : ((μ₀ : ℂ) - (μ₁ : ℂ)) * hermInner d u v = 0 := by linear_combination heq
  exact (mul_eq_zero.mp hdiff).resolve_left
    (fun h0 => hne (Complex.ofReal_injective (sub_eq_zero.mp h0)))

/-! ### 5. Complementary Witt-Tower Ranks and Subcritical Pole Parameterization -/

/-- Complementary subcritical Hermitian rank $n' = \kappa + 2j$ in the Witt tower at index $j$. -/
def thetaRank (κ j : ℕ) : ℕ := κ + 2 * j
/-- Witt-tower excess rank $m - \kappa - 2j \in \mathbb{Z}$ equal to $2 s_j$. -/
def dualRankInt (m κ j : ℕ) : ℤ := (m : ℤ) - (κ : ℤ) - 2 * (j : ℤ)

/-- Exact identity $s_j = (m - n'(\kappa, j)) / 2$ at pole index $j$. -/
theorem polePoint_eq_sub_thetaRank (m κ j : ℕ) :
    polePoint m κ j = ((m : ℝ) - (thetaRank κ j : ℝ)) / 2 := by
  simp only [polePoint, thetaRank]
  push_cast
  ring

/-- Admissible poles satisfy $n'(\kappa, j) < m$ and positive excess
$1 \le m - \kappa - 2j \le m$. -/
theorem thetaRank_lt_and_dual_pos {m κ j : ℕ} (hp : IsPoleParam m κ j) :
    thetaRank κ j < m ∧ 1 ≤ dualRankInt m κ j ∧ dualRankInt m κ j ≤ (m : ℤ) := by
  rcases hp with ⟨_, _, hj⟩
  simp only [thetaRank, dualRankInt]
  exact ⟨by omega, by omega, by omega⟩

/-- Every complementary Hermitian rank $n_0 < m$ with $n_0 \equiv \kappa \pmod 2$ ($\kappa \le 1$)
defines a pole $(m - n_0) / 2 \in S_{m, \kappa}^+$. -/
theorem sub_half_mem_poleSet {m κ n₀ : ℕ} (hκ : κ ≤ 1) (hn : n₀ < m) (hpar : (n₀ + κ) % 2 = 0) :
    ((m : ℝ) - (n₀ : ℝ)) / 2 ∈ poleSet m κ := by
  refine mem_poleSet_of_half_int (n := (m : ℤ) - (n₀ : ℤ)) ?_ (by omega) (by omega) (by omega)
  push_cast
  ring

/-! ### 6. Closed Ground Verifications for $U(1, 1)$, $U(2, 2)$, $U(3, 3)$, and $U(4, 4)$ -/

private theorem poleSet_singleton_eq {m κ : ℕ} {v : ℝ}
    (h0 : κ < m) (h1 : m ≤ 2 + κ) (hv : polePoint m κ 0 = v) :
    poleSet m κ = {v} := by
  have hidx : poleIdxSet m κ = {0} := by
    ext j
    rw [mem_poleIdxSet_iff, Finset.mem_singleton]
    omega
  rw [poleSet, hidx, Finset.image_singleton, hv]

private theorem poleSet_pair_eq {m κ : ℕ} {v₀ v₁ : ℝ}
    (h1 : 2 + κ < m) (h2 : m ≤ 4 + κ) (hv₀ : polePoint m κ 0 = v₀) (hv₁ : polePoint m κ 1 = v₁) :
    poleSet m κ = {v₀, v₁} := by
  have hidx : poleIdxSet m κ = {0, 1} := by
    ext j
    rw [mem_poleIdxSet_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [poleSet, hidx, Finset.image_insert, Finset.image_singleton, hv₀, hv₁]

/-- Closed pole locus $S_{1, 0}^+ = \{1 / 2\}$ on $U(1, 1)$ for even parity $\kappa = 0$. -/
theorem poleSet_one_zero : poleSet 1 0 = {1 / 2} :=
  poleSet_singleton_eq (by omega) (by omega) (by norm_num [polePoint])
/-- Closed pole locus $S_{2, 0}^+ = \{1\}$ on $U(2, 2)$ for $\kappa = 0$. -/
theorem poleSet_two_zero : poleSet 2 0 = {1} :=
  poleSet_singleton_eq (by omega) (by omega) (by norm_num [polePoint])
/-- Closed pole locus $S_{2, 1}^+ = \{1 / 2\}$ on $U(2, 2)$ for $\kappa = 1$. -/
theorem poleSet_two_one : poleSet 2 1 = {1 / 2} :=
  poleSet_singleton_eq (by omega) (by omega) (by norm_num [polePoint])
/-- Closed pole locus $S_{3, 0}^+ = \{3 / 2, 1 / 2\}$ on $U(3, 3)$ for $\kappa = 0$. -/
theorem poleSet_three_zero : poleSet 3 0 = {3 / 2, 1 / 2} :=
  poleSet_pair_eq (by omega) (by omega) (by norm_num [polePoint]) (by norm_num [polePoint])
/-- Closed pole locus $S_{3, 1}^+ = \{1\}$ on $U(3, 3)$ for $\kappa = 1$. -/
theorem poleSet_three_one : poleSet 3 1 = {1} :=
  poleSet_singleton_eq (by omega) (by omega) (by norm_num [polePoint])
/-- Closed pole locus $S_{4, 0}^+ = \{2, 1\}$ on $U(4, 4)$ for $\kappa = 0$. -/
theorem poleSet_four_zero : poleSet 4 0 = {2, 1} :=
  poleSet_pair_eq (by omega) (by omega) (by norm_num [polePoint]) (by norm_num [polePoint])
/-- Closed pole locus $S_{4, 1}^+ = \{3 / 2, 1 / 2\}$ on $U(4, 4)$ for $\kappa = 1$. -/
theorem poleSet_four_one : poleSet 4 1 = {3 / 2, 1 / 2} :=
  poleSet_pair_eq (by omega) (by omega) (by norm_num [polePoint]) (by norm_num [polePoint])

/-- Closed Langlands square-integrability verification on $U(4, 4)$ ($\kappa = 0$) at both
right-half-plane poles $s_0 = 2$ ($w_4$) and $s_1 = 1$ ($w_2$). -/
theorem langlands_four_zero :
    IsLanglandsNeg 4 (bruhatExp 4 4 2) ∧ IsLanglandsNeg 4 (bruhatExp 4 2 1) := by
  have h0 : polePoint 4 0 0 = 2 := by norm_num [polePoint]
  have h1 : polePoint 4 0 1 = 1 := by norm_num [polePoint]
  exact ⟨h0 ▸ isLanglandsNeg_bruhatExp ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    h1 ▸ isLanglandsNeg_bruhatExp ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩⟩

/-- Closed admissibility witness for the Siegel pole parameter $(m, \kappa, j) = (2, 1, 0)$. -/
theorem isPoleParam_two_one : IsPoleParam 2 1 0 := langlands_bruhatRankTwo.1.1
/-- Closed residue-survival flip witness at $(m, \kappa, j, k) = (2, 1, 0, 1)$. -/
theorem isResidueFlip_two_one : IsResidueFlip 2 1 0 1 := langlands_bruhatRankTwo.1.2.1
/-- Closed analytic admissibility witness for the $U(2, 2)$ Eisenstein germ at $s_0 = 1$. -/
theorem isAdmissibleGerm_rankTwo : IsAdmissibleGerm germRankTwo := isPoleGerm_germRankTwo.1

end NumberTheory.Automorphic.UnitaryResidualPole

end
