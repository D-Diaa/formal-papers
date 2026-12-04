/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.MatroidHodge.LorentzianLogConcave
public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolarize
public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial
public import PaperLib.Combinatorics.MatroidHodge.MasonULC
public import PaperLib.Combinatorics.MatroidHodge.MixedLorentzian

/-!
# Lorentzian Polynomials, Matroid Generating Functions, and Mason Log-Concavity Bridges

Cross-stack interoperability bridges connecting Brändén–Huh Lorentzian and strongly log-concave
multivariate polynomials, matroid basis and homogenized independent-set generating functions,
symmetric basis exchange, bivariate Lorentzian coefficient characterizations, `Enumerative`
log-concave and strictly log-concave sequences, unimodality, product-polarization preservation, and
concrete uniform and graphic matroid witnesses.

## Main declarations

* `Combinatorics.Matroid.LorentzianInterop.hasDegBound_one_basisGenPoly`,
  `Combinatorics.Matroid.LorentzianInterop.basisGenPoly_support_symmetric_exchange`,
  `Combinatorics.Matroid.LorentzianInterop.basisGeneratingPoly_isLorentzian_bridge`:
  multiaffine degree bound, two-sided symmetric $\mathrm{M}$-convex exchange on the support of
  `Matroid.basisGenPoly`, and the Lorentzian / strongly log-concave / normalization bridge.
* `Combinatorics.Matroid.LorentzianInterop.coeff_bivarHomogenize_pair`,
  `Combinatorics.Matroid.LorentzianInterop.isMConvex_support_bivarHomogenize_iff`,
  `Combinatorics.Matroid.LorentzianInterop.isLorentzian_bivarHomogenize_iff`,
  `Combinatorics.Matroid.LorentzianInterop.lorentzianCoeff_to_ultraLogConcaveSeq`:
  exact equivalence between bivariate Lorentzian polynomials and nonnegative internal-zero-free
  ultra-log-concave sequences.
* `Combinatorics.Matroid.LorentzianInterop.natExtendFin`,
  `Combinatorics.Matroid.LorentzianInterop.IsUltraLogConcaveFin_strict_logConcave_of_pos`,
  `Combinatorics.Matroid.LorentzianInterop.ultraLogConcave_implies_logConcaveSeq_unimodal`:
  zero-extension to $\mathbb{N}$, strict interior log-concavity at positive entries, global
  `IsLogConcaveSeq` and `IsStrictLogConcaveAt`, and finite unimodality `IsUnimodalFin`.
* `Combinatorics.Matroid.LorentzianInterop.indepCount_eq_natExtendFin_ground`,
  `Combinatorics.Matroid.LorentzianInterop.independentSetCounts_mason_ultraLogConcave`,
  `Combinatorics.Matroid.LorentzianInterop.indepCount_strictLogConcaveAt_of_le_rank`,
  `Combinatorics.Matroid.LorentzianInterop.indepGenPoly_isStronglyLogConcave_bridge`,
  `Combinatorics.Matroid.LorentzianInterop.chowMixedWeight_bergman_sigPos_le_one_bridge`:
  Mason's strongest ultra-log-concavity inequalities in cleared and normalized binomial-ratio form,
  strict `IsStrictLogConcaveAt` up to `M.rank`, strong log-concavity of `indepGenPoly`, and the
  Chow-ring mixed-weight Lorentzian signature bound.
* `Combinatorics.Matroid.LorentzianInterop.hasDegBound_mul`,
  `Combinatorics.Matroid.LorentzianInterop.hasDegBound_finset_prod`,
  `Combinatorics.Matroid.LorentzianInterop.product_polarization_preserves_lorentzian`,
  `Combinatorics.Matroid.LorentzianInterop.finset_prod_basisGenPoly_polarize_isLorentzian`:
  additive degree bounds under multiplication and polarization preservation of Lorentzianity for
  products and finite families of matroid basis-generating polynomials.
* `Combinatorics.Matroid.LorentzianInterop.unifTwoFour_mason_lorentzian_witness`,
  `Combinatorics.Matroid.LorentzianInterop.bananaThree_cycleMatroid_lorentzian_witness`:
  concrete uniform ($U_{2, 4}$) and graphic ($3$-edge parallel multigraph) matroid witnesses.
-/

@[expose] public section

open Finset MvPolynomial Set
open scoped Graph Matroid

namespace Combinatorics.Matroid.LorentzianInterop

/-! ### 1. Matroid Basis Generating Polynomials, Symmetric Exchange, and Strong Log-Concavity -/

section BasisGenPolyBridge

/-- The basis-generating polynomial of any finite matroid is multiaffine (`HasDegBound 1`). -/
theorem hasDegBound_one_basisGenPoly {I R : Type*} [CommSemiring R] (M : Matroid I) [M.Finite] :
    MvPolynomial.HasDegBound (fun _ : I ↦ 1) (M.basisGenPoly R) := by
  classical
  rw [MvPolynomial.hasDegBound_iff]
  intro m hm i
  rw [MvPolynomial.mem_support_iff, Matroid.coeff_basisGenPoly_eq] at hm
  split_ifs at hm with hcond
  · exact hcond.2 i
  · exact False.elim (hm rfl)

/-- **Two-Sided Symmetric Support Exchange for `Matroid.basisGenPoly`**: via
`Matroid.IsBase.symmetric_exchange`, any two exponent vectors `a, b` in the support of
`M.basisGenPoly R` satisfy simultaneous mutual exchange whenever `b i < a i`. -/
theorem basisGenPoly_support_symmetric_exchange {I R : Type*} [CommSemiring R] [Nontrivial R]
    (M : Matroid I) [M.Finite] {a b : I →₀ ℕ}
    (ha : a ∈ (M.basisGenPoly R).support) (hb : b ∈ (M.basisGenPoly R).support)
    {i : I} (hbi : b i < a i) :
    ∃ j : I, a j < b j ∧
      a - Finsupp.single i 1 + Finsupp.single j 1 ∈ (M.basisGenPoly R).support ∧
      b - Finsupp.single j 1 + Finsupp.single i 1 ∈ (M.basisGenPoly R).support := by
  classical
  obtain ⟨haB, hale⟩ := (Matroid.mem_support_basisGenPoly_iff (R := R) M a).mp ha
  obtain ⟨hbB, hble⟩ := (Matroid.mem_support_basisGenPoly_iff (R := R) M b).mp hb
  have hai1 : a i = 1 := by have := hale i; omega
  have hbi0 : b i = 0 := by omega
  have hi_mem : i ∈ (a.support : Set I) \ (b.support : Set I) :=
    ⟨Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by omega)),
      fun h ↦ by have := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp h); omega⟩
  obtain ⟨j, ⟨hj_b, hj_a⟩, hB₁, hB₂⟩ := haB.symmetric_exchange hbB hi_mem
  have haj0 : a j = 0 := by simpa [Finsupp.mem_support_iff] using hj_a
  have hbj1 : b j = 1 := by
    have := hble j
    have hne : b j ≠ 0 := by simpa [Finsupp.mem_support_iff] using hj_b
    omega
  have hij : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨j, by omega,
    (Matroid.mem_support_basisGenPoly_iff (R := R) M _).mpr ⟨?_, fun k ↦ ?_⟩,
    (Matroid.mem_support_basisGenPoly_iff (R := R) M _).mpr ⟨?_, fun k ↦ ?_⟩⟩
  · convert hB₁ using 1
    ext k
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.tsub_apply,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hkj : k = j
    · subst hkj; simp [hij]
    · by_cases hki : k = i
      · subst hki; simp [hai1, hkj]
      · simp [hkj, hki]
  · simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    have := hale k
    by_cases hkj : j = k
    · subst hkj; simp [hij, haj0]
    · by_cases hki : i = k
      · subst hki; simp [hkj, hai1]
      · simp [hkj, hki, this]
  · convert hB₂ using 1
    ext k
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.tsub_apply,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hki : k = i
    · subst hki; simp [hij.symm]
    · by_cases hkj : k = j
      · subst hkj; simp [hbj1, hki]
      · simp [hki, hkj]
  · simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    have := hble k
    by_cases hki : i = k
    · subst hki; simp [hij.symm, hbi0]
    · by_cases hkj : j = k
      · subst hkj; simp [hki, hbj1]
      · simp [hki, hkj, this]

/-- **Matroid Basis-Generating Polynomial Lorentzian and Strong Log-Concavity Bridge**: for every
matroid `M` on a finite ambient type `I`, the real basis-generating polynomial `M.basisGenPoly ℝ`
is Lorentzian of degree `M.rank`, strongly log-concave on the positive orthant, invariant under
factorial normalization `MvPolynomial.normalizePoly`, multiaffine (`HasDegBound 1`), and has
$\mathrm{M}$-convex support. -/
theorem basisGeneratingPoly_isLorentzian_bridge {I : Type*} [Fintype I] (M : Matroid I) :
    (M.basisGenPoly ℝ).IsLorentzian M.rank ∧
      (M.basisGenPoly ℝ).IsStronglyLogConcave ∧
      MvPolynomial.normalizePoly (M.basisGenPoly ℝ) = M.basisGenPoly ℝ ∧
      MvPolynomial.HasDegBound (fun _ : I ↦ 1) (M.basisGenPoly ℝ) ∧
      IsMConvex ((M.basisGenPoly ℝ).support : Set (I →₀ ℕ)) := by
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  have hlor := Matroid.isLorentzian_basisGenPoly (K := ℝ) M
  exact ⟨hlor, hlor.isStronglyLogConcave, Matroid.normalizePoly_basisGenPoly M,
    hasDegBound_one_basisGenPoly M, Matroid.isMConvex_support_basisGenPoly M⟩

end BasisGenPolyBridge

/-! ### 2. Bivariate Lorentzian Polynomials and Internal-Zero-Free Ultra-Log-Concave Sequences -/

section BivariateLorentzianBridge

private lemma bivarMonomial_eq {R : Type*} [CommSemiring R] (d : ℕ) (b : Fin (d + 1) → R)
    (k : Fin (d + 1)) :
    C (b k) * (X 0 : MvPolynomial (Fin 2) R) ^ (k : ℕ) * X 1 ^ (d - (k : ℕ)) =
      monomial (Finsupp.single 0 (k : ℕ) + Finsupp.single 1 (d - (k : ℕ))) (b k) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_apply, monomial_mul_monomial, monomial_mul_monomial,
    zero_add, mul_one, mul_one]

/-- Coefficient extraction for `MvPolynomial.bivarHomogenize`: the coefficient of
$x_0^k x_1^{d - k}$ equals $b_k$. -/
theorem coeff_bivarHomogenize_pair {R : Type*} [CommSemiring R] (d : ℕ) (b : Fin (d + 1) → R)
    (k : Fin (d + 1)) :
    (MvPolynomial.bivarHomogenize d b).coeff
        (Finsupp.single 0 (k : ℕ) + Finsupp.single 1 (d - (k : ℕ))) = b k := by
  rw [MvPolynomial.bivarHomogenize_def, coeff_sum]
  simp_rw [bivarMonomial_eq, coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hne
    refine ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext ?_) hne
    have h0 := Finsupp.ext_iff.mp heq 0
    simpa using h0
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

private lemma mem_support_bivarHomogenize_iff {R : Type*} [CommSemiring R] {d : ℕ}
    {b : Fin (d + 1) → R} {m : Fin 2 →₀ ℕ} :
    m ∈ (MvPolynomial.bivarHomogenize d b).support ↔
      ∃ k : Fin (d + 1), b k ≠ 0 ∧
        m = Finsupp.single 0 (k : ℕ) + Finsupp.single 1 (d - (k : ℕ)) := by
  rw [MvPolynomial.mem_support_iff]
  refine ⟨fun hm ↦ ?_, ?_⟩
  · rw [MvPolynomial.bivarHomogenize_def, coeff_sum] at hm
    obtain ⟨k, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [bivarMonomial_eq, coeff_monomial] at hne
    split_ifs at hne with heq
    · exact ⟨k, hne, heq.symm⟩
    · exact False.elim (hne rfl)
  · rintro ⟨k, hbk, rfl⟩
    rwa [coeff_bivarHomogenize_pair]

/-- For a nonnegative sequence $b : \mathrm{Fin}\, (d + 1) \to R$ over a linearly ordered
commutative semiring, $\mathrm{supp}(F_b)$ is $\mathrm{M}$-convex if and only if $b$ has no
internal zeros. -/
theorem isMConvex_support_bivarHomogenize_iff {R : Type*} [CommSemiring R] [LinearOrder R]
    {d : ℕ} {b : Fin (d + 1) → R} (hb : ∀ i, 0 ≤ b i) :
    IsMConvex ((MvPolynomial.bivarHomogenize d b).support : Set (Fin 2 →₀ ℕ)) ↔
      HasNoInternalZerosFin b := by
  refine ⟨fun hM i j k hij hjk hi hk ↦ ?_, fun hnoz α hα β hβ u hβu ↦ ?_⟩
  · have hstep : ∀ n : ℕ, i.1 ≤ n → (hnk : n ≤ k.1) →
        0 < b ⟨n, lt_of_le_of_lt hnk k.2⟩ := by
      intro n hin
      induction n, hin using Nat.le_induction with
      | base =>
        intro _
        simpa using hi
      | succ m him ih =>
        intro hmk
        have hm_pos : 0 < b ⟨m, lt_of_le_of_lt (Nat.le_of_succ_le hmk) k.2⟩ :=
          ih (Nat.le_of_succ_le hmk)
        let β : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 (d - m)
        let α : Fin 2 →₀ ℕ := Finsupp.single 0 k.1 + Finsupp.single 1 (d - k.1)
        have hβ_mem : β ∈ ((MvPolynomial.bivarHomogenize d b).support : Set (Fin 2 →₀ ℕ)) :=
          Finset.mem_coe.mpr (mem_support_bivarHomogenize_iff.mpr ⟨⟨m, by omega⟩, hm_pos.ne', rfl⟩)
        have hα_mem : α ∈ ((MvPolynomial.bivarHomogenize d b).support : Set (Fin 2 →₀ ℕ)) :=
          Finset.mem_coe.mpr (mem_support_bivarHomogenize_iff.mpr ⟨k, hk.ne', rfl⟩)
        have hlt1 : α 1 < β 1 := by
          have hk_le : k.1 ≤ d := Nat.lt_succ_iff.mp k.2
          have hα1 : α 1 = d - k.1 := by simp [α]
          have hβ1 : β 1 = d - m := by simp [β]
          omega
        obtain ⟨v, hβv, hmem⟩ := hM β hβ_mem α hα_mem 1 hlt1
        have hv0 : v = 0 := by
          fin_cases v
          · rfl
          · exact False.elim ((lt_asymm hlt1) hβv)
        subst hv0
        have heq : β - Finsupp.single 1 1 + Finsupp.single 0 1 =
            Finsupp.single 0 (m + 1) + Finsupp.single 1 (d - (m + 1)) := by
          have hk_le : k.1 ≤ d := Nat.lt_succ_iff.mp k.2
          ext w
          fin_cases w
          · simp [β]
          · suffices d - m - 1 = d - (m + 1) by simpa [β] using this
            omega
        rw [heq] at hmem
        have hne : b ⟨m + 1, lt_of_le_of_lt hmk k.2⟩ ≠ 0 := by
          have hc := MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hmem)
          rwa [coeff_bivarHomogenize_pair d b ⟨m + 1, lt_of_le_of_lt hmk k.2⟩] at hc
        exact lt_of_le_of_ne (hb _) hne.symm
    simpa using hstep j.1 (Fin.le_iff_val_le_val.mp hij) (Fin.le_iff_val_le_val.mp hjk)
  · obtain ⟨r, hr_ne, rfl⟩ := mem_support_bivarHomogenize_iff.mp (Finset.mem_coe.mp hα)
    obtain ⟨s, hs_ne, rfl⟩ := mem_support_bivarHomogenize_iff.mp (Finset.mem_coe.mp hβ)
    have hr_pos : 0 < b r := lt_of_le_of_ne (hb r) hr_ne.symm
    have hs_pos : 0 < b s := lt_of_le_of_ne (hb s) hs_ne.symm
    have hr_le : r.1 ≤ d := Nat.lt_succ_iff.mp r.2
    have hs_le : s.1 ≤ d := Nat.lt_succ_iff.mp s.2
    fin_cases u
    · have hsr : s.1 < r.1 := by simpa using hβu
      have hmid_pos : 0 < b ⟨r.1 - 1, by omega⟩ :=
        hnoz (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) hs_pos hr_pos
      refine ⟨1, ?_, Finset.mem_coe.mpr (mem_support_bivarHomogenize_iff.mpr
        ⟨⟨r.1 - 1, by omega⟩, hmid_pos.ne', ?_⟩)⟩
      · suffices d - r.1 < d - s.1 by simpa using this
        omega
      · ext w
        fin_cases w
        · simp
        · suffices d - r.1 + 1 = d - (r.1 - 1) by simpa using this
          omega
    · have hrs : r.1 < s.1 := by
        have hlt : d - s.1 < d - r.1 := by simpa using hβu
        omega
      have hmid_pos : 0 < b ⟨r.1 + 1, by omega⟩ :=
        hnoz (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) hr_pos hs_pos
      refine ⟨0, by simpa using hrs, Finset.mem_coe.mpr (mem_support_bivarHomogenize_iff.mpr
        ⟨⟨r.1 + 1, by omega⟩, hmid_pos.ne', ?_⟩)⟩
      ext w
      fin_cases w
      · simp
      · suffices d - r.1 - 1 = d - (r.1 + 1) by simpa using this
        omega

/-- **Exact Bivariate Lorentzian Characterization**: for a nonnegative sequence
$b : \mathrm{Fin}\, (d + 1) \to K$ over a linearly ordered field $K$, its degree-$d$ bivariate
homogenization is Lorentzian of degree $d$ if and only if $b$ is ultra-log-concave of order $d$ and
has no internal zeros. -/
theorem isLorentzian_bivarHomogenize_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {b : Fin (d + 1) → K} (hb : ∀ i, 0 ≤ b i) :
    (MvPolynomial.bivarHomogenize d b).IsLorentzian d ↔
      IsUltraLogConcaveFin b ∧ HasNoInternalZerosFin b := by
  rw [MvPolynomial.isLorentzian_iff, MvPolynomial.hasLorentzianQuadDerivs_bivarHomogenize_iff hb,
    isMConvex_support_bivarHomogenize_iff hb]

/-- **Bivariate Lorentzian Coefficients to Ultra-Log-Concave Sequence Bridge**: if the degree-$d$
bivariate homogenization of $b : \mathrm{Fin}\, (d + 1) \to K$ over a linearly ordered field $K$ is
Lorentzian of degree $d$, then $b$ is entrywise nonnegative, ultra-log-concave of order $d$, and
free of internal zeros. -/
theorem lorentzianCoeff_to_ultraLogConcaveSeq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {b : Fin (d + 1) → K}
    (hf : (MvPolynomial.bivarHomogenize d b).IsLorentzian d) :
    (∀ i, 0 ≤ b i) ∧ IsUltraLogConcaveFin b ∧ HasNoInternalZerosFin b := by
  have hb : ∀ i : Fin (d + 1), 0 ≤ b i := fun i ↦ by
    rw [← coeff_bivarHomogenize_pair d b i]
    exact hf.coeff_nonneg _
  exact ⟨hb, (isLorentzian_bivarHomogenize_iff hb).mp hf⟩

end BivariateLorentzianBridge

/-! ### 3. Ultra-Log-Concavity, Strict `LogConcaveSeq`, and Unimodality -/

section UltraLogConcaveToSeqBridge

/-- Zero-extension of a finite sequence $b : \mathrm{Fin}\, n \to R$ to $\mathbb{N} \to R$. -/
def natExtendFin {R : Type*} [Zero R] {n : ℕ} (b : Fin n → R) (k : ℕ) : R :=
  if hk : k < n then b ⟨k, hk⟩ else 0

/-- Definitional equation for `natExtendFin`. -/
lemma natExtendFin_def {R : Type*} [Zero R] {n : ℕ} (b : Fin n → R) (k : ℕ) :
    natExtendFin b k = if hk : k < n then b ⟨k, hk⟩ else 0 := rfl

/-- Evaluating `natExtendFin b` below `n` returns `b ⟨k, hk⟩`. -/
@[simp, grind =]
lemma natExtendFin_of_lt {R : Type*} [Zero R] {n : ℕ} (b : Fin n → R) {k : ℕ} (hk : k < n) :
    natExtendFin b k = b ⟨k, hk⟩ := dite_eq_left hk

/-- Evaluating `natExtendFin b` at or above `n` returns `0`. -/
@[simp, grind =]
lemma natExtendFin_of_le {R : Type*} [Zero R] {n : ℕ} (b : Fin n → R) {k : ℕ} (hk : n ≤ k) :
    natExtendFin b k = 0 := dite_eq_right (Nat.not_lt.mpr hk)

/-- **Strict Interior Log-Concavity of Ultra-Log-Concave Sequences**: over a linearly ordered
integral domain, any sequence $b : \mathrm{Fin}\, (d + 1) \to R$ that is ultra-log-concave of order
$d$ satisfies strict log-concavity $b_k b_{k + 2} < b_{k + 1}^2$ whenever $k + 2 \le d$ and
$0 < b_{k + 1}$. -/
theorem IsUltraLogConcaveFin_strict_logConcave_of_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {b : Fin (d + 1) → R} (hulc : IsUltraLogConcaveFin b)
    {k : ℕ} (hk : k + 2 ≤ d) (hpos : 0 < b ⟨k + 1, by omega⟩) :
    b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩ < b ⟨k + 1, by omega⟩ ^ 2 := by
  have hcl := (isUltraLogConcaveFin_iff_cleared.mp hulc) k hk
  have hlt_nat : (k + 1) * (d - k - 1) < (k + 2) * (d - k) := by
    have h1 : k + 1 < k + 2 := by omega
    have h2 : d - k - 1 < d - k := by omega
    exact Nat.mul_lt_mul'' h1 h2
  have hlt_R : ((k + 1 : R) * (d - k - 1 : ℕ)) < ((k + 2 : R) * (d - k : ℕ)) := by
    exact_mod_cast hlt_nat
  have hsq_pos : 0 < b ⟨k + 1, by omega⟩ ^ 2 := pow_pos hpos 2
  have hpos_kd : (0 : R) < (k + 2 : R) * (d - k : ℕ) := by
    have h1 : (0 : R) < (k + 2 : ℕ) := by exact_mod_cast (by omega : 0 < k + 2)
    have h2 : (0 : R) < (d - k : ℕ) := by exact_mod_cast (by omega : 0 < d - k)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using mul_pos h1 h2
  exact lt_of_mul_lt_mul_left
    (lt_of_le_of_lt hcl (mul_lt_mul_of_pos_right hlt_R hsq_pos)) hpos_kd.le

/-- **Ultra-Log-Concave to Strict `LogConcaveSeq` and Unimodality Bridge**: for every nonnegative
internal-zero-free ultra-log-concave sequence $b : \mathrm{Fin}\, (d + 1) \to R$ over a linearly
ordered integral domain, $b$ is finite-prefix log-concave, its $\mathbb{N}$-zero-extension
`natExtendFin b` is globally log-concave (`IsLogConcaveSeq`) and strictly log-concave
(`IsStrictLogConcaveAt`) at every index $m \ge 1$ where it is positive, and $b$ is unimodal
(`IsUnimodalFin`). -/
theorem ultraLogConcave_implies_logConcaveSeq_unimodal {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {b : Fin (d + 1) → R}
    (hb0 : ∀ i, 0 ≤ b i) (hulc : IsUltraLogConcaveFin b) (hnoz : HasNoInternalZerosFin b) :
    IsLogConcaveFin b ∧
      IsLogConcaveSeq (natExtendFin b) ∧
      (∀ m : ℕ, 1 ≤ m → 0 < natExtendFin b m → IsStrictLogConcaveAt (natExtendFin b) m) ∧
      IsUnimodalFin b := by
  have hlc : IsLogConcaveFin b := hulc.isLogConcaveFin
  refine ⟨hlc, isLogConcaveSeq_iff_succ.mpr fun k ↦ ?_, fun m hm hpos ↦ ?_,
    hlc.isUnimodalFin (Nat.succ_pos d) hb0 hnoz⟩
  · by_cases hk : k + 2 < d + 1
    · rw [natExtendFin_of_lt b (by omega), natExtendFin_of_lt b hk,
        natExtendFin_of_lt b (by omega)]
      exact hlc k hk
    · rw [natExtendFin_of_le b (Nat.not_lt.mp hk), mul_zero]
      exact sq_nonneg _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [isStrictLogConcaveAt_succ_iff]
    have hk1_lt : k + 1 < d + 1 := by
      by_contra hge
      rw [natExtendFin_of_le b (Nat.not_lt.mp hge)] at hpos
      exact lt_irrefl 0 hpos
    rw [natExtendFin_of_lt b hk1_lt] at hpos ⊢
    by_cases hk2 : k + 2 ≤ d
    · rw [natExtendFin_of_lt b (by omega), natExtendFin_of_lt b (by omega)]
      exact IsUltraLogConcaveFin_strict_logConcave_of_pos hulc hk2 hpos
    · rw [natExtendFin_of_le b (k := k + 2) (by omega), mul_zero]
      exact pow_pos hpos 2

end UltraLogConcaveToSeqBridge

/-! ### 4. Mason's Ultra-Log-Concavity Inequalities and Independent-Set Sequence Bridges -/

section MasonBridge

/-- For any finite matroid `M`, the infinite independent-set count sequence `M.indepCount` equals
the $\mathbb{N}$-zero-extension of `(I_0(M), …, I_{|E|}(M))`. -/
theorem indepCount_eq_natExtendFin_ground {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) :
    M.indepCount k = natExtendFin (fun i : Fin (M.E.ncard + 1) ↦ M.indepCount i.1) k := by
  by_cases hk : k < M.E.ncard + 1
  · rw [natExtendFin_of_lt _ hk]
  · rw [natExtendFin_of_le _ (Nat.not_lt.mp hk)]
    refine Matroid.indepCount_eq_zero_of_rank_lt M ?_
    have hle : M.rank ≤ M.E.ncard := M.rk_ground ▸ Matroid.rk_le_ncard M.ground_finite
    omega

private lemma isUltraLogConcaveFin_indepCount_int {α : Type*} (M : Matroid α) [M.Finite] :
    IsUltraLogConcaveFin (fun i : Fin (M.E.ncard + 1) ↦ (M.indepCount i.1 : ℤ)) := by
  intro k hk
  have hN := Matroid.isUltraLogConcaveFin_indepCount M k hk
  dsimp only at hN ⊢
  rw [← Nat.cast_le (α := ℤ)] at hN
  push_cast at hN
  exact hN

private lemma hasNoInternalZerosFin_indepCount_int {α : Type*} (M : Matroid α) [M.Finite] :
    HasNoInternalZerosFin (fun i : Fin (M.E.ncard + 1) ↦ (M.indepCount i.1 : ℤ)) := by
  intro i j k hij hjk hi hk
  dsimp only at hi hk ⊢
  exact Nat.cast_pos.mpr (Matroid.hasNoInternalZerosFin_indepCount_ground M hij hjk
    (Nat.cast_pos.mp hi) (Nat.cast_pos.mp hk))

/-- **Mason's Strongest Ultra-Log-Concavity Bridge**: for every finite matroid `M` on ground set
`E` of cardinality $n = |E|$, the independent-set counts $I_k = M.\mathrm{indepCount}\, k$ satisfy:
1. Cleared ultra-log-concavity `IsUltraLogConcaveFin` on `Fin (n + 1)`.
2. Explicit binomial-normalized ratio inequality
   $(I_{k - 1} / \binom{n}{k - 1}) (I_{k + 1} / \binom{n}{k + 1}) \le (I_k / \binom{n}{k})^2$
   for all $1 \le k$ with $k + 1 \le n$.
3. Global log-concavity `IsLogConcaveSeq (fun k ↦ M.indepCount k)`.
4. Finite unimodality `IsUnimodalFin` on `Fin (n + 1)`. -/
theorem independentSetCounts_mason_ultraLogConcave {α : Type*} (M : Matroid α) [M.Finite] :
    IsUltraLogConcaveFin (fun i : Fin (M.E.ncard + 1) ↦ M.indepCount i.1) ∧
      (∀ k : ℕ, 1 ≤ k → k + 1 ≤ M.E.ncard →
        ((M.indepCount (k - 1) : ℝ) / (M.E.ncard.choose (k - 1) : ℝ)) *
            ((M.indepCount (k + 1) : ℝ) / (M.E.ncard.choose (k + 1) : ℝ)) ≤
          ((M.indepCount k : ℝ) / (M.E.ncard.choose k : ℝ)) ^ 2) ∧
      IsLogConcaveSeq (fun k ↦ M.indepCount k) ∧
      IsUnimodalFin (fun i : Fin (M.E.ncard + 1) ↦ M.indepCount i.1) := by
  obtain ⟨_, hseqZ, _, _⟩ := ultraLogConcave_implies_logConcaveSeq_unimodal
    (fun _ ↦ Nat.cast_nonneg _) (isUltraLogConcaveFin_indepCount_int M)
    (hasNoInternalZerosFin_indepCount_int M)
  have hseqN : IsLogConcaveSeq (fun k ↦ M.indepCount k) := by
    rw [← isLogConcaveSeq_natCast_iff (R := ℤ)]
    convert hseqZ using 1
    ext k
    rw [indepCount_eq_natExtendFin_ground M k]
    by_cases hk : k < M.E.ncard + 1 <;> simp [natExtendFin, hk]
  refine ⟨Matroid.isUltraLogConcaveFin_indepCount M, fun k hk1 hkn ↦ ?_, hseqN,
    Matroid.isUnimodalFin_indepCount_ground M⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hm2 : m + 2 ≤ M.E.ncard := by omega
  have hR := Matroid.isUltraLogConcaveFin_indepCount_real M m hm2
  dsimp only at hR
  have hc0 : (0 : ℝ) < (M.E.ncard.choose m : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : m ≤ M.E.ncard)
  have hc1 : (0 : ℝ) < (M.E.ncard.choose (m + 1) : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : m + 1 ≤ M.E.ncard)
  have hc2 : (0 : ℝ) < (M.E.ncard.choose (m + 2) : ℝ) :=
    by exact_mod_cast Nat.choose_pos hm2
  simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by ring]
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hc0 hc2) (pow_pos hc1 2)]
  calc (M.indepCount m : ℝ) * (M.indepCount (m + 2) : ℝ) * ((M.E.ncard.choose (m + 1) : ℝ) ^ 2)
      = ((M.E.ncard.choose (m + 1) : ℝ) ^ 2) *
          ((M.indepCount m : ℝ) * (M.indepCount (m + 2) : ℝ)) := by ring
    _ ≤ (M.E.ncard.choose m : ℝ) * (M.E.ncard.choose (m + 2) : ℝ) *
          ((M.indepCount (m + 1) : ℝ) ^ 2) := hR
    _ = ((M.indepCount (m + 1) : ℝ) ^ 2) *
          ((M.E.ncard.choose m : ℝ) * (M.E.ncard.choose (m + 2) : ℝ)) := by ring

/-- Strict log-concavity `I_{k - 1} I_{k + 1} < I_k^2` holds at every positive size $1 \le k \le r$
up to the matroid rank $r = M.\mathrm{rank}$. -/
theorem indepCount_strictLogConcaveAt_of_le_rank {α : Type*} (M : Matroid α) [M.Finite]
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ M.rank) :
    IsStrictLogConcaveAt (fun m ↦ M.indepCount m) k := by
  obtain ⟨_, _, hstrictZ, _⟩ := ultraLogConcave_implies_logConcaveSeq_unimodal
    (fun _ ↦ Nat.cast_nonneg _) (isUltraLogConcaveFin_indepCount_int M)
    (hasNoInternalZerosFin_indepCount_int M)
  have hposN : 0 < M.indepCount k := Matroid.indepCount_pos_of_le_rank hkr
  have hext : (fun m ↦ (M.indepCount m : ℤ)) =
      natExtendFin (fun i : Fin (M.E.ncard + 1) ↦ (M.indepCount i.1 : ℤ)) := by
    ext m
    rw [indepCount_eq_natExtendFin_ground M m]
    by_cases hm : m < M.E.ncard + 1 <;> simp [natExtendFin, hm]
  rw [← isStrictLogConcaveAt_natCast_iff (R := ℤ), hext]
  refine hstrictZ k hk1 ?_
  rw [← congrFun hext k]
  exact Nat.cast_pos.mpr hposN

/-- For every matroid `M` with finite ground subtype `[Fintype M.E]`, the real homogenized
independent-set generating polynomial `M.indepGenPoly ℝ` is both Lorentzian of degree `M.E.ncard`
and strongly log-concave on the positive orthant. -/
theorem indepGenPoly_isStronglyLogConcave_bridge {α : Type*} (M : Matroid α) [Fintype M.E] :
    (M.indepGenPoly ℝ).IsLorentzian M.E.ncard ∧
      (M.indepGenPoly ℝ).IsStronglyLogConcave := by
  have hlor := Matroid.isLorentzian_indepGenPoly (K := ℝ) M
  exact ⟨hlor, hlor.isStronglyLogConcave⟩

/-- Chow-ring mixed-weight Lorentzian signature bound specialized to the canonical Bergman pair
$(\beta_M, \alpha_M)$ on any finite loopless matroid of rank $d + 1$. -/
theorem chowMixedWeight_bergman_sigPos_le_one_bridge {α : Type*} (M : Matroid α) [M.Finite]
    [M.Loopless] {d : ℕ} (hd : M.rank = d + 1) (k : ℕ) (hk : k + 2 ≤ d) :
    sigPos (GradedAlgebra.mixedWeightBilin (Matroid.chowPiece ℝ M) d
      (Matroid.chowDeg M hd) (Matroid.bergmanBetaClass_mem_chowPiece_one ℝ M)
      (Matroid.bergmanAlphaClass_mem_chowPiece_one ℝ M) k hk).toQuadraticMap ≤ 1 := by
  have h := Matroid.sigPos_mixedWeightBilin_bergmanBeta_bergmanAlpha_le_one M hd 0 le_rfl k hk
  simpa only [zero_smul, add_zero] using h

end MasonBridge

/-! ### 5. Product and Polarization Preservation of Lorentzian Polynomials -/

section ProductPolarizationBridge

/-- Coordinatewise degree bounds add under polynomial multiplication. -/
theorem hasDegBound_mul {I R : Type*} [CommSemiring R] {κ₁ κ₂ : I → ℕ}
    {f g : MvPolynomial I R} (hf : MvPolynomial.HasDegBound κ₁ f)
    (hg : MvPolynomial.HasDegBound κ₂ g) :
    MvPolynomial.HasDegBound (κ₁ + κ₂) (f * g) := by
  classical
  rw [MvPolynomial.hasDegBound_iff] at hf hg ⊢
  intro m hm i
  rw [MvPolynomial.mem_support_iff] at hm
  have hexp : f * g = ∑ m₁ ∈ f.support, ∑ m₂ ∈ g.support,
      monomial (m₁ + m₂) (f.coeff m₁ * g.coeff m₂) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₂ _ ↦ monomial_mul_monomial
  rw [hexp, coeff_sum] at hm
  obtain ⟨m₁, hm₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_sum] at hne₁
  obtain ⟨m₂, hm₂, hne₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne₁
  rw [coeff_monomial] at hne₂
  split_ifs at hne₂ with heq
  · rw [← heq, Finsupp.add_apply, Pi.add_apply]
    exact Nat.add_le_add (hf m₁ hm₁ i) (hg m₂ hm₂ i)
  · exact False.elim (hne₂ rfl)

/-- Coordinatewise degree bounds sum over finite products of multivariate polynomials. -/
theorem hasDegBound_finset_prod {ι I R : Type*} [CommSemiring R] (s : Finset ι)
    (κ : ι → I → ℕ) (f : ι → MvPolynomial I R)
    (h : ∀ j ∈ s, MvPolynomial.HasDegBound (κ j) (f j)) :
    MvPolynomial.HasDegBound (fun i ↦ ∑ j ∈ s, κ j i) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, MvPolynomial.hasDegBound_iff]
    intro m hm i
    rw [MvPolynomial.one_def, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with h0
    · subst h0; simp
    · exact False.elim (hm rfl)
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hsum : (fun i ↦ ∑ j ∈ insert a t, κ j i) = κ a + fun i ↦ ∑ j ∈ t, κ j i := by
      ext i; simp [Finset.sum_insert hat]
    rw [hsum]
    exact hasDegBound_mul (h a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Product and Polarization Preservation of Lorentzian Polynomials**: for Lorentzian polynomials
$f, g \in \mathbb{R}[x_i : i \in I]$ of degrees $d_1, d_2$ with coordinatewise degree bounds
$\kappa_1, \kappa_2$, the product $f g$ is Lorentzian of degree $d_1 + d_2$ with degree bound
$\kappa_1 + \kappa_2$, and its polarization $\Pi_{\kappa_1 + \kappa_2}(f g)$ is a multiaffine
Lorentzian polynomial of degree $d_1 + d_2$ collapsing back to $f g$ under `Sigma.fst`. -/
theorem product_polarization_preserves_lorentzian {I : Type*} [Fintype I]
    {d₁ d₂ : ℕ} {κ₁ κ₂ : I → ℕ} {f g : MvPolynomial I ℝ}
    (hf : f.IsLorentzian d₁) (hg : g.IsLorentzian d₂)
    (hb₁ : MvPolynomial.HasDegBound κ₁ f) (hb₂ : MvPolynomial.HasDegBound κ₂ g) :
    (f * g).IsLorentzian (d₁ + d₂) ∧
      MvPolynomial.HasDegBound (κ₁ + κ₂) (f * g) ∧
      (MvPolynomial.polarize (κ₁ + κ₂) (f * g)).IsLorentzian (d₁ + d₂) ∧
      MvPolynomial.HasDegBound (fun _ ↦ 1) (MvPolynomial.polarize (κ₁ + κ₂) (f * g)) ∧
      MvPolynomial.rename Sigma.fst (MvPolynomial.polarize (κ₁ + κ₂) (f * g)) = f * g := by
  have hprod_lor := hf.mul hg
  have hprod_deg := hasDegBound_mul hb₁ hb₂
  exact ⟨hprod_lor, hprod_deg, hprod_lor.polarize (κ₁ + κ₂) hprod_deg,
    MvPolynomial.hasDegBound_one_polarize (κ₁ + κ₂) (f * g),
    MvPolynomial.rename_sigmaFst_polarize hprod_deg⟩

/-- **Polarized Finite Products of Matroid Basis-Generating Polynomials**: for any finite family
of matroids $(M_j)_{j \in s}$ on a finite ambient type $I$, polarizing
$\prod_{j \in s} g_{M_j}(x)$ with uniform capacity $|s|$ yields a multiaffine Lorentzian polynomial
of degree $\sum_{j \in s} r(M_j)$ whose fiber projection recovers $\prod_{j \in s} g_{M_j}(x)$. -/
theorem finset_prod_basisGenPoly_polarize_isLorentzian {ι I : Type*} [Fintype I] (s : Finset ι)
    (M : ι → Matroid I) :
    (MvPolynomial.polarize (fun _ : I ↦ s.card)
        (∏ j ∈ s, (M j).basisGenPoly ℝ)).IsLorentzian (∑ j ∈ s, (M j).rank) ∧
      MvPolynomial.HasDegBound (fun _ ↦ 1)
        (MvPolynomial.polarize (fun _ : I ↦ s.card) (∏ j ∈ s, (M j).basisGenPoly ℝ)) ∧
      MvPolynomial.rename Sigma.fst
        (MvPolynomial.polarize (fun _ : I ↦ s.card) (∏ j ∈ s, (M j).basisGenPoly ℝ)) =
        ∏ j ∈ s, (M j).basisGenPoly ℝ := by
  have hdeg : MvPolynomial.HasDegBound (fun _ : I ↦ s.card) (∏ j ∈ s, (M j).basisGenPoly ℝ) := by
    have h := hasDegBound_finset_prod s (fun _ _ ↦ 1) (fun j ↦ (M j).basisGenPoly ℝ)
      fun j _ ↦ by
        have _ : (M j).Finite := ⟨Set.toFinite (M j).E⟩
        exact hasDegBound_one_basisGenPoly (M j)
    simpa using h
  have hlor := Matroid.isLorentzian_finset_prod_basisGenPoly s M
  exact ⟨hlor.polarize _ hdeg, MvPolynomial.hasDegBound_one_polarize _ _,
    MvPolynomial.rename_sigmaFst_polarize hdeg⟩

end ProductPolarizationBridge

/-! ### 6. Concrete Uniform and Graphic Matroid Witnesses -/

section ConcreteWitnesses

/-- **Uniform Matroid $U_{2, 4}$ Witness**: on `Fin 4`, `Matroid.unif 2 4` has rank $2$,
ground size $4$, Lorentzian and strongly log-concave basis-generating polynomial, exact independent
set counts $(I_0, I_1, I_2, I_3) = (1, 4, 6, 0)$, tight Mason ultra-log-concavity equality at
$k = 1$, and strict ordinary log-concavity $I_0 I_2 < I_1^2$ and $I_1 I_3 < I_2^2$. -/
theorem unifTwoFour_mason_lorentzian_witness :
    let M : Matroid (Fin 4) := Matroid.unif 2 4
    (M.basisGenPoly ℝ).IsLorentzian 2 ∧
      (M.basisGenPoly ℝ).IsStronglyLogConcave ∧
      M.indepCount 0 = 1 ∧
      M.indepCount 1 = 4 ∧
      M.indepCount 2 = 6 ∧
      M.indepCount 3 = 0 ∧
      IsStrictLogConcaveAt (fun k ↦ M.indepCount k) 1 ∧
      IsStrictLogConcaveAt (fun k ↦ M.indepCount k) 2 := by
  dsimp only
  let M : Matroid (Fin 4) := Matroid.unif 2 4
  have hrank : M.rank = 2 := by
    simp [M]
  have hbridge := basisGeneratingPoly_isLorentzian_bridge M
  rw [hrank] at hbridge
  have hcount : ∀ k ≤ 2, M.indepCount k = Nat.choose 4 k := fun k hk ↦ by
    rw [Matroid.indepCount_def]
    have heq : {I : Set (Fin 4) | M.Indep I ∧ I.ncard = k} =
        (Finset.powersetCard k (Finset.univ : Finset (Fin 4))).image
          (fun s : Finset (Fin 4) ↦ (s : Set (Fin 4))) := by
      ext I
      simp only [M, Matroid.unif_indep_iff, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨fun ⟨_, hcard⟩ ↦ ⟨(Set.toFinite I).toFinset, ?_, (Set.toFinite I).coe_toFinset⟩, ?_⟩
      · rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite I)]
        exact hcard
      · rintro ⟨s, hscard, rfl⟩
        rw [Set.ncard_coe_finset, ← (s.finite_toSet).cast_ncard_eq, Set.ncard_coe_finset, hscard]
        exact ⟨Nat.cast_le.mpr hk, rfl⟩
    rw [heq, Finset.coe_image, Set.ncard_image_of_injective _ Finset.coe_injective,
      Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h0 : M.indepCount 0 = 1 := by rw [hcount 0 (by omega)]; decide
  have h1 : M.indepCount 1 = 4 := by rw [hcount 1 (by omega)]; decide
  have h2 : M.indepCount 2 = 6 := by rw [hcount 2 (by omega)]; decide
  have h3 : M.indepCount 3 = 0 :=
    Matroid.indepCount_eq_zero_of_rank_lt M (by omega)
  exact ⟨hbridge.1, hbridge.2.1, h0, h1, h2, h3,
    indepCount_strictLogConcaveAt_of_le_rank M (by omega) (by omega),
    indepCount_strictLogConcaveAt_of_le_rank M (by omega) (by omega)⟩

/-- **Graphic Matroid Witness ($3$-Edge Parallel Banana Multigraph)**: the cycle matroid
`G.cycleMatroid` of `G = Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))` has ground size $3$,
rank $1$, Lorentzian and strongly log-concave basis-generating polynomial, exact independent-set
counts $(I_0, I_1, I_2) = (1, 3, 0)$, and strict log-concavity at $k = 1$. -/
theorem bananaThree_cycleMatroid_lorentzian_witness :
    let G : Graph (Fin 2) (Fin 3) := Graph.banana 0 1 Set.univ
    let M : Matroid (Fin 3) := G.cycleMatroid
    (M.basisGenPoly ℝ).IsLorentzian 1 ∧
      (M.basisGenPoly ℝ).IsStronglyLogConcave ∧
      M.rank = 1 ∧
      M.indepCount 0 = 1 ∧
      M.indepCount 1 = 3 ∧
      M.indepCount 2 = 0 ∧
      IsStrictLogConcaveAt (fun k ↦ M.indepCount k) 1 := by
  dsimp only
  let G : Graph (Fin 2) (Fin 3) := Graph.banana 0 1 Set.univ
  let M : Matroid (Fin 3) := G.cycleMatroid
  have hpair_cir : ∀ ⦃e₁ e₂ : Fin 3⦄, e₁ ≠ e₂ → M.IsCircuit {e₁, e₂} := fun e₁ e₂ hne ↦ by
    have hl₁ : G.IsLink e₁ 0 1 := by simp [G]
    have hl₂ : G.IsLink e₂ 1 0 := by simp [G]
    let c : G.Walk 0 0 := Graph.Walk.cons e₁ hl₁ hl₂.toWalk
    have hc : c.IsCycle := by
      change (Graph.Walk.cons e₁ hl₁ hl₂.toWalk).IsCycle
      rw [Graph.Walk.cons_isCycle_iff]
      exact ⟨hl₂.isPath_toWalk_iff.mpr (by decide), by simp [hne]⟩
    have hc_edges : {e | e ∈ c.edges} = ({e₁, e₂} : Set (Fin 3)) := by
      ext e
      simp [c]
    exact Graph.cycleMatroid_isCircuit_iff.mpr ⟨0, by simp [G], c, hc, hc_edges⟩
  have hsingle_indep : ∀ e : Fin 3, M.Indep {e} := fun e ↦ by
    have hne : e ≠ e + 1 := by fin_cases e <;> decide
    have hcir := hpair_cir hne
    have hind := (M.isCircuit_iff_dep_forall_sdiff_singleton_indep.mp hcir).2 (e + 1) (by simp)
    have hset : ({e, e + 1} : Set (Fin 3)) \ {e + 1} = {e} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hxne⟩ ↦ hx.resolve_right hxne, fun hxe ↦ ⟨Or.inl hxe, hxe ▸ hne⟩⟩
    rwa [hset] at hind
  have hrank : M.rank = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      obtain ⟨B, hB⟩ := M.exists_isBase
      have hcard : 2 ≤ B.ncard := by rw [hB.ncard_eq_rank]; omega
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite B)).mp (by omega)
      exact (hpair_cir hne).not_indep (hB.indep.subset (Set.pair_subset he₁ he₂))
    · have := (hsingle_indep 0).encard_le_eRank
      rw [Set.encard_singleton, ← M.cast_rank_eq] at this
      exact_mod_cast this
  have hbridge := basisGeneratingPoly_isLorentzian_bridge M
  rw [hrank] at hbridge
  have h0 : M.indepCount 0 = 1 := by
    rw [Matroid.indepCount_def, show {I : Set (Fin 3) | M.Indep I ∧ I.ncard = 0} = {∅} by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hc⟩ ↦ (Set.ncard_eq_zero (Set.toFinite I)).mp hc,
        fun h ↦ h ▸ ⟨M.empty_indep, Set.ncard_empty _⟩⟩,
      Set.ncard_singleton]
  have h1 : M.indepCount 1 = 3 := by
    rw [Matroid.indepCount_def]
    have heq : {I : Set (Fin 3) | M.Indep I ∧ I.ncard = 1} =
        (Set.range fun e : Fin 3 ↦ ({e} : Set (Fin 3))) := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun ⟨_, hc⟩ ↦ ?_, ?_⟩
      · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp hc
        exact ⟨e, rfl⟩
      · rintro ⟨e, rfl⟩
        exact ⟨hsingle_indep e, Set.ncard_singleton e⟩
    rw [heq, Set.ncard_range_of_injective fun _ _ h ↦ Set.singleton_injective h, Nat.card_fin]
  have h2 : M.indepCount 2 = 0 :=
    Matroid.indepCount_eq_zero_of_rank_lt M (by omega)
  exact ⟨hbridge.1, hbridge.2.1, hrank, h0, h1, h2,
    indepCount_strictLogConcaveAt_of_le_rank M le_rfl (by omega)⟩

end ConcreteWitnesses

end Combinatorics.Matroid.LorentzianInterop
