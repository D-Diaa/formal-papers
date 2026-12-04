module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal Compact Weight Lattice, Capelli Polynomials, and Siegel Transition Calculus

Algebraic and representation-theoretic foundations of the maximal compact $(U(n) \times U(n))$-type
decomposition, Cayley–Capelli determinantal eigenvalue polynomials, and rational Gamma-ratio Lie
algebra $(\mathfrak{p}^+ \oplus \mathfrak{p}^-)$ transition operators on the real unitary
degenerate Siegel principal series $I_n(s, \chi_\ell)$ of $U(n, n)$, following Kudla–Rallis (1990),
Lee–Zhu (1998), and Johnson–Wallach (1977):

1. **Maximal compact highest-weight lattice**: dominant signatures, polynomial partitions,
   contragredient duality, determinantal twists, and multiplicity-one $(U(n) \times U(n))$ pairing.
2. **Single-box $\mathfrak{p}^\pm$ weight shifts**: dominance preservation criteria, $L^1$ degree
   gradings, and central-character degree conservation.
3. **Polynomial Fock monomials and Capelli eigenvalues**: $(\det Z)^k$ equivariance, strictly
   decreasing axial contents, and monic degree-$n$ Capelli polynomials $b_\mu(X)$.
4. **Rational Gamma-ratio transition scalars and Rallis walls**: $A_j^\pm(n, \ell, s, \mu)$,
   Knapp–Stein intertwining ratios, $(p, q)$ barrier vanishing, and generic nonvanishing.
5. **Non-scalar ladder operators and ground checks**: Cartan-graded operators on $K^d$, cutoff
   invariance vs. cyclic generation, and closed ground checks on $U(1, 1)$, $U(2, 2)$, $U(3, 3)$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Polynomial

namespace RepresentationTheory.RealReductive.PolynomialFockSection

/-! ### Maximal compact highest-weight lattice and multiplicity-one parameterization -/

/-- A weight tuple $\mu : \mathrm{Fin}\,n \to \mathbb{Z}$ is dominant for $U(n)$ if its entries
are weakly decreasing: $\mu_0 \ge \mu_1 \ge \dots \ge \mu_{n-1}$. -/
def IsDominantWeight {n : ℕ} (μ : Fin n → ℤ) : Prop := Antitone μ

/-- A weight tuple $\mu : \mathrm{Fin}\,n \to \mathbb{Z}$ lies in the polynomial partition cone
if it is dominant and every entry is nonnegative: $\mu_0 \ge \dots \ge \mu_{n-1} \ge 0$. -/
def IsPolyWeight {n : ℕ} (μ : Fin n → ℤ) : Prop := Antitone μ ∧ ∀ i : Fin n, 0 ≤ μ i

/-- The contragredient weight $\mu^\vee$ of $\mu : \mathrm{Fin}\,n \to \mathbb{Z}$, obtained by
reversing the coordinate order and negating entries: $(\mu^\vee)_i = -\mu_{n - 1 - i}$. -/
def contragredientWeight {n : ℕ} (μ : Fin n → ℤ) : Fin n → ℤ := fun i ↦ -μ i.rev

/-- The uniform determinantal character twist $\mu + (\ell, \dots, \ell)$ shifting every
coordinate of $\mu : \mathrm{Fin}\,n \to \mathbb{Z}$ by $\ell \in \mathbb{Z}$. -/
def detShiftWeight {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) : Fin n → ℤ := fun i ↦ μ i + ℓ

/-- The central-character partner weight $\mu^-$ paired with $\mu^+ = \mu$ inside the Siegel
degenerate principal series $I_n(s, \chi_\ell)$, given by $\mu^-_i = \ell - \mu_{n - 1 - i}$. -/
def partnerWeight {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) : Fin n → ℤ := fun i ↦ ℓ - μ i.rev
/-- Coordinate evaluation of the contragredient weight $\mu^\vee$. -/
@[scoped simp] theorem contragredientWeight_apply {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) :
    contragredientWeight μ i = -μ i.rev := rfl
/-- Coordinate evaluation of the determinantal shift $\mu + (\ell, \dots, \ell)$. -/
@[scoped simp] theorem detShiftWeight_apply {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) (i : Fin n) :
    detShiftWeight ℓ μ i = μ i + ℓ := rfl
/-- Coordinate evaluation of the character-compatible partner weight. -/
@[scoped simp] theorem partnerWeight_apply {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) (i : Fin n) :
    partnerWeight ℓ μ i = ℓ - μ i.rev := rfl

/-- The zero weight tuple $(0, \dots, 0)$ is dominant for every rank $n$. -/
theorem isDominantWeight_zero (n : ℕ) : IsDominantWeight (0 : Fin n → ℤ) := by
  intro _ _ _
  exact le_rfl

/-- Every constant integer tuple $(c, \dots, c)$ is dominant for $U(n)$. -/
theorem isDominantWeight_const (n : ℕ) (c : ℤ) : IsDominantWeight (fun _ : Fin n ↦ c) := by
  intro _ _ _
  exact le_rfl

/-- The zero weight tuple lies in the polynomial partition cone for every rank $n$. -/
theorem isPolyWeight_zero (n : ℕ) : IsPolyWeight (0 : Fin n → ℤ) :=
  ⟨isDominantWeight_zero n, fun _ ↦ le_rfl⟩

/-- Every nonnegative constant tuple $(c, \dots, c)$ with $c \ge 0$ lies in the polynomial
partition cone. -/
theorem isPolyWeight_const (n : ℕ) {c : ℤ} (hc : 0 ≤ c) : IsPolyWeight (fun _ : Fin n ↦ c) :=
  ⟨isDominantWeight_const n c, fun _ ↦ hc⟩

/-- Contragredient duality on $U(n)$ weight tuples is strictly involutive: $(\mu^\vee)^\vee =
\mu$. -/
theorem contragredient_involutive {n : ℕ} (μ : Fin n → ℤ) :
    contragredientWeight (contragredientWeight μ) = μ := by
  ext i
  simp

/-- Contragredient duality preserves and reflects $U(n)$-dominance. -/
theorem isDominant_contragredient_iff {n : ℕ} (μ : Fin n → ℤ) :
    IsDominantWeight (contragredientWeight μ) ↔ IsDominantWeight μ := by
  constructor
  · intro h i j hij
    have hneg : contragredientWeight μ i.rev ≤ contragredientWeight μ j.rev :=
      h (Fin.rev_le_rev.mpr hij)
    simp only [contragredientWeight_apply, Fin.rev_rev] at hneg
    omega
  · intro h i j hij
    have hle : μ i.rev ≤ μ j.rev := h (Fin.rev_le_rev.mpr hij)
    simp only [contragredientWeight_apply]
    omega

/-- Shifting by $\ell = 0$ acts as the identity on weight tuples. -/
theorem detShiftWeight_zero_shift {n : ℕ} (μ : Fin n → ℤ) : detShiftWeight 0 μ = μ := by
  ext i
  simp

/-- Iterated determinantal shifts add in the character exponent. -/
theorem detShiftWeight_add {n : ℕ} (ℓ₁ ℓ₂ : ℤ) (μ : Fin n → ℤ) :
    detShiftWeight ℓ₂ (detShiftWeight ℓ₁ μ) = detShiftWeight (ℓ₁ + ℓ₂) μ := by
  ext i
  simp only [detShiftWeight_apply]
  omega

/-- Uniform determinantal twisting preserves and reflects dominance. -/
theorem isDominant_detShift_iff {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) :
    IsDominantWeight (detShiftWeight ℓ μ) ↔ IsDominantWeight μ := by
  constructor
  · intro h i j hij
    have hle := h hij
    simp only [detShiftWeight_apply] at hle
    omega
  · intro h i j hij
    have hle := h hij
    simp only [detShiftWeight_apply]
    omega

/-- Every dominant $U(n)$-weight $\mu$ enters the polynomial partition cone after twisting by a
sufficiently positive power of the determinant character. -/
theorem exists_detShift_isPoly {n : ℕ} {μ : Fin n → ℤ} (hμ : IsDominantWeight μ) :
    ∃ ℓ : ℤ, IsPolyWeight (detShiftWeight ℓ μ) := by
  refine ⟨∑ j : Fin n, |μ j|, (isDominant_detShift_iff _ μ).mpr hμ, fun i ↦ ?_⟩
  have hmem : |μ i| ≤ ∑ j : Fin n, |μ j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (μ j)) (Finset.mem_univ i)
  have habs : -|μ i| ≤ μ i := neg_abs_le (μ i)
  simp only [detShiftWeight_apply]
  omega

/-- The partner weight $\mu^-$ in $I_n(s, \chi_\ell)$ decomposes as the contragredient of $\mu$
twisted by $\det^\ell$. -/
theorem partnerWeight_eq_detShift {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) :
    partnerWeight ℓ μ = detShiftWeight ℓ (contragredientWeight μ) := by
  ext i
  simp only [partnerWeight_apply, detShiftWeight_apply, contragredientWeight_apply]
  omega

/-- The central-character partner involution $\mu \mapsto \ell - \mu^{\mathrm{rev}}$ is strictly
involutive for every $\ell \in \mathbb{Z}$. -/
theorem partnerWeight_involutive {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) :
    partnerWeight ℓ (partnerWeight ℓ μ) = μ := by
  ext i
  simp

/-- The partner weight $\mu^-$ is dominant if and only if $\mu$ is dominant. -/
theorem isDominant_partnerWeight_iff {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) :
    IsDominantWeight (partnerWeight ℓ μ) ↔ IsDominantWeight μ := by
  rw [partnerWeight_eq_detShift, isDominant_detShift_iff, isDominant_contragredient_iff]

/-- A candidate $(U(n) \times U(n))$-type sector for the degenerate Siegel principal series
$I_n(s, \chi_\ell)$, consisting of the $U(n)_+$ signature $\mu^+$, the $U(n)_-$ signature
$\mu^-$, and the central twist exponent $\ell \in \mathbb{Z}$. -/
structure SiegelKType (n : ℕ) where
  /-- Highest-weight signature on the first compact factor $U(n)_+$. -/
  posSig : Fin n → ℤ
  /-- Highest-weight signature on the second compact factor $U(n)_-$. -/
  negSig : Fin n → ℤ
  /-- Integer character exponent $\ell$ of $\chi_\ell(z) = (z / |z|)^\ell$ on the Siegel Levi. -/
  twistExp : ℤ

/-- Extensionality for candidate $(U(n) \times U(n))$-type sectors. -/
theorem siegelKType_ext {n : ℕ} {τ₁ τ₂ : SiegelKType n}
    (hp : τ₁.posSig = τ₂.posSig) (hn : τ₁.negSig = τ₂.negSig)
    (ht : τ₁.twistExp = τ₂.twistExp) : τ₁ = τ₂ := by
  cases τ₁
  cases τ₂
  subst hp hn ht
  rfl

/-- Canonical constructor pairing a $U(n)_+$ signature $\mu$ with its forced $U(n)_-$ partner
$\ell - \mu^{\mathrm{rev}}$ at twist exponent $\ell$. -/
def mkCompatibleKType {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) : SiegelKType n where
  posSig := μ
  negSig := partnerWeight ℓ μ
  twistExp := ℓ
/-- Positive signature projection of the canonical compatible sector $\tau_{\ell, \mu}$. -/
@[scoped simp] theorem mkCompatibleKType_posSig {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) :
    (mkCompatibleKType ℓ μ).posSig = μ := rfl
/-- Negative signature projection of the canonical compatible sector $\tau_{\ell, \mu}$. -/
@[scoped simp] theorem mkCompatibleKType_negSig {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) :
    (mkCompatibleKType ℓ μ).negSig = partnerWeight ℓ μ := rfl
/-- Central twist exponent of the canonical compatible sector $\tau_{\ell, \mu}$. -/
@[scoped simp] theorem mkCompatibleKType_twistExp {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) :
    (mkCompatibleKType ℓ μ).twistExp = ℓ := rfl

/-- A $(U(n) \times U(n))$-sector $\tau$ occurs in the Siegel degenerate principal series
$I_n(s, \chi_\ell)$ when both $\mu^+$ and $\mu^-$ are dominant and satisfy $\mu^+_i + \mu^-_{n -
1 - i} = \ell$ for all $0 \le i < n$. -/
def IsAdmissibleKType {n : ℕ} (τ : SiegelKType n) : Prop :=
  IsDominantWeight τ.posSig ∧ IsDominantWeight τ.negSig ∧
    ∀ i : Fin n, τ.posSig i + τ.negSig i.rev = τ.twistExp

/-- For every dominant weight $\mu$ and twist $\ell \in \mathbb{Z}$, the canonical sector
$\tau_{\ell, \mu}$ is an admissible $(U(n) \times U(n))$-type of $I_n(s, \chi_\ell)$. -/
theorem isAdmissibleKType_mkCompatible {n : ℕ} (ℓ : ℤ) {μ : Fin n → ℤ} (hμ : IsDominantWeight μ) :
    IsAdmissibleKType (mkCompatibleKType ℓ μ) := by
  refine ⟨hμ, (isDominant_partnerWeight_iff ℓ μ).mpr hμ, fun i ↦ ?_⟩
  simp only [mkCompatibleKType_posSig, mkCompatibleKType_negSig, mkCompatibleKType_twistExp,
    partnerWeight_apply, Fin.rev_rev]
  omega

/-- Multiplicity-one partner uniqueness: in every admissible $(U(n) \times U(n))$-type $\tau$,
the negative signature $\mu^-$ is uniquely determined by $\mu^+$ and $\ell$. -/
theorem negSig_eq_partnerWeight {n : ℕ} {τ : SiegelKType n} (hτ : IsAdmissibleKType τ) :
    τ.negSig = partnerWeight τ.twistExp τ.posSig := by
  ext i
  have hcompat := hτ.2.2 i.rev
  rw [Fin.rev_rev] at hcompat
  simp only [partnerWeight_apply]
  omega

/-- Every admissible $(U(n) \times U(n))$-type $\tau$ reconstructs canonically from its central
twist and positive signature. -/
theorem admissibleKType_eq_mkCompatible {n : ℕ} {τ : SiegelKType n} (hτ : IsAdmissibleKType τ) :
    τ = mkCompatibleKType τ.twistExp τ.posSig :=
  siegelKType_ext rfl (negSig_eq_partnerWeight hτ) rfl

/-- Multiplicity-one injectivity at fixed central twist $\ell$: two admissible $K$-types with
the same twist exponent and positive signature coincide. -/
theorem admissibleKType_ext_posSig {n : ℕ} {τ₁ τ₂ : SiegelKType n}
    (h₁ : IsAdmissibleKType τ₁) (h₂ : IsAdmissibleKType τ₂)
    (hℓ : τ₁.twistExp = τ₂.twistExp) (hμ : τ₁.posSig = τ₂.posSig) : τ₁ = τ₂ := by
  rw [admissibleKType_eq_mkCompatible h₁, admissibleKType_eq_mkCompatible h₂, hℓ, hμ]

/-- Exact Kudla–Rallis / Johnson–Wallach bijection between dominant $U(n)$-signatures and
admissible $(U(n) \times U(n))$-types of $I_n(s, \chi_\ell)$ at fixed twist $\ell$. -/
theorem admissibleKType_bijective (n : ℕ) (ℓ : ℤ) : Function.Bijective
      (fun μ : {μ : Fin n → ℤ // IsDominantWeight μ} ↦
        (⟨mkCompatibleKType ℓ μ.1, isAdmissibleKType_mkCompatible ℓ μ.2, rfl⟩ :
          {τ : SiegelKType n // IsAdmissibleKType τ ∧ τ.twistExp = ℓ})) := by
  constructor
  · intro μ₁ μ₂ h
    apply Subtype.ext
    exact congrArg SiegelKType.posSig (congrArg Subtype.val h)
  · rintro ⟨τ, hτ, hℓ⟩
    refine ⟨⟨τ.posSig, hτ.1⟩, Subtype.ext ?_⟩
    dsimp only
    rw [← hℓ]
    exact (admissibleKType_eq_mkCompatible hτ).symm

/-! ### Single-box raising and lowering steps, dominance walls, and degree gradings -/

/-- Single-box forward $\mathfrak{p}^+$ weight shift $\mu + e_j$, incrementing coordinate $j$ by
$1$ and leaving all other coordinates unchanged. -/
def raiseWeight {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) : Fin n → ℤ :=
  fun i ↦ if i = j then μ i + 1 else μ i

/-- Single-box backward $\mathfrak{p}^-$ weight shift $\mu - e_j$, decrementing coordinate $j$
by $1$ and leaving all other coordinates unchanged. -/
def lowerWeight {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) : Fin n → ℤ :=
  fun i ↦ if i = j then μ i - 1 else μ i

/-- Total $L^1$ weight degree $\sum_{i=0}^{n-1} \mu_i \in \mathbb{Z}$ governing the central
$\mathfrak{k}$-eigenvalue grading on polynomial and rational Fock sections. -/
def weightDegree {n : ℕ} (μ : Fin n → ℤ) : ℤ := ∑ i : Fin n, μ i
/-- Evaluating the raised weight $\mu + e_j$ at the shifted index $j$. -/
@[scoped simp] theorem raiseWeight_same {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) :
    raiseWeight μ j j = μ j + 1 := by simp [raiseWeight]
/-- Evaluating the raised weight $\mu + e_j$ away from the shifted index $j$. -/
@[scoped simp] theorem raiseWeight_ne {n : ℕ} (μ : Fin n → ℤ) {i j : Fin n} (h : i ≠ j) :
    raiseWeight μ j i = μ i := by simp [raiseWeight, h]
/-- Evaluating the lowered weight $\mu - e_j$ at the shifted index $j$. -/
@[scoped simp] theorem lowerWeight_same {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) :
    lowerWeight μ j j = μ j - 1 := by simp [lowerWeight]
/-- Evaluating the lowered weight $\mu - e_j$ away from the shifted index $j$. -/
@[scoped simp] theorem lowerWeight_ne {n : ℕ} (μ : Fin n → ℤ) {i j : Fin n} (h : i ≠ j) :
    lowerWeight μ j i = μ i := by simp [lowerWeight, h]

/-- Raising and then lowering at the same coordinate $j$ recovers $\mu$. -/
theorem lowerWeight_raiseWeight {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) :
    lowerWeight (raiseWeight μ j) j = μ := by
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Lowering and then raising at the same coordinate $j$ recovers $\mu$. -/
theorem raiseWeight_lowerWeight {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) :
    raiseWeight (lowerWeight μ j) j = μ := by
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Single-box raising operators at any two coordinates commute. -/
theorem raiseWeight_comm {n : ℕ} (μ : Fin n → ℤ) (i j : Fin n) :
    raiseWeight (raiseWeight μ i) j = raiseWeight (raiseWeight μ j) i := by
  ext k
  simp only [raiseWeight]
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij
      rfl
    · simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

/-- Raising $\mu^+$ at coordinate $j$ simultaneously lowers its character-compatible partner
$\mu^-$ at the reversed coordinate $j^{\mathrm{rev}}$. -/
theorem partnerWeight_raiseWeight {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) (j : Fin n) :
    partnerWeight ℓ (raiseWeight μ j) = lowerWeight (partnerWeight ℓ μ) j.rev := by
  ext i
  simp only [partnerWeight_apply, raiseWeight, lowerWeight]
  by_cases h : i.rev = j
  · subst h
    simp only [↓reduceIte, Fin.rev_rev]
    ring
  · have hi : i ≠ j.rev := fun heq ↦ h (by rw [heq, Fin.rev_rev])
    simp only [h, hi, ↓reduceIte]

/-- Exact criterion for single-box forward shift $\mu + e_j$ of a dominant weight $\mu$ to
remain dominant: $\mu_j + 1 \le \mu_i$ for every strictly preceding index $i < j$. -/
theorem isDominant_raiseWeight_iff {n : ℕ} {μ : Fin n → ℤ} (hμ : IsDominantWeight μ) (j : Fin n) :
    IsDominantWeight (raiseWeight μ j) ↔ ∀ i : Fin n, i < j → μ j + 1 ≤ μ i := by
  constructor
  · intro hdom i hij
    have hle := hdom (le_of_lt hij)
    rw [raiseWeight_ne μ (ne_of_lt hij), raiseWeight_same] at hle
    exact hle
  · intro hcond a b hab
    by_cases hbj : b = j
    · subst hbj
      rcases lt_or_eq_of_le hab with hlt | rfl
      · rw [raiseWeight_ne μ (ne_of_lt hlt), raiseWeight_same]
        exact hcond a hlt
      · exact le_rfl
    · rw [raiseWeight_ne μ hbj]
      by_cases haj : a = j
      · subst haj
        rw [raiseWeight_same]
        exact le_trans (hμ hab) (by omega)
      · rw [raiseWeight_ne μ haj]
        exact hμ hab

/-- Raising at the top coordinate $j = 0$ always preserves dominance of a dominant weight $\mu$. -/
theorem isDominant_raiseWeight_zero {n : ℕ} {μ : Fin n → ℤ} (hμ : IsDominantWeight μ)
    {j : Fin n} (hj : j.1 = 0) : IsDominantWeight (raiseWeight μ j) := by
  rw [isDominant_raiseWeight_iff hμ]
  intro i hij
  rw [Fin.lt_def, hj] at hij
  omega

/-- Exact criterion for single-box backward shift $\mu - e_j$ of a dominant weight $\mu$ to
remain dominant: $\mu_k \le \mu_j - 1$ for every strictly succeeding index $j < k$. -/
theorem isDominant_lowerWeight_iff {n : ℕ} {μ : Fin n → ℤ} (hμ : IsDominantWeight μ) (j : Fin n) :
    IsDominantWeight (lowerWeight μ j) ↔ ∀ k : Fin n, j < k → μ k ≤ μ j - 1 := by
  constructor
  · intro hdom k hjk
    have hle := hdom (le_of_lt hjk)
    rw [lowerWeight_same, lowerWeight_ne μ (ne_of_gt hjk)] at hle
    exact hle
  · intro hcond a b hab
    by_cases haj : a = j
    · subst haj
      rcases lt_or_eq_of_le hab with hlt | rfl
      · rw [lowerWeight_same, lowerWeight_ne μ (ne_of_gt hlt)]
        exact hcond b hlt
      · exact le_rfl
    · rw [lowerWeight_ne μ haj]
      by_cases hbj : b = j
      · subst hbj
        rw [lowerWeight_same]
        have hle := hμ hab
        omega
      · rw [lowerWeight_ne μ hbj]
        exact hμ hab

/-- Lowering at the bottom coordinate $j = n - 1$ ($j + 1 = n$) always preserves dominance of a
dominant weight $\mu$. -/
theorem isDominant_lowerWeight_last {n : ℕ} {μ : Fin n → ℤ} (hμ : IsDominantWeight μ)
    {j : Fin n} (hj : j.1 + 1 = n) : IsDominantWeight (lowerWeight μ j) := by
  rw [isDominant_lowerWeight_iff hμ]
  intro k hjk
  rw [Fin.lt_def] at hjk
  have hk := k.2
  omega

/-- Raising a polynomial weight $\mu$ preserves the polynomial partition cone whenever dominance
holds. -/
theorem isPolyWeight_raiseWeight {n : ℕ} {μ : Fin n → ℤ} (hμ : IsPolyWeight μ) (j : Fin n)
    (hstep : ∀ i : Fin n, i < j → μ j + 1 ≤ μ i) : IsPolyWeight (raiseWeight μ j) := by
  refine ⟨(isDominant_raiseWeight_iff hμ.1 j).mpr hstep, fun i ↦ ?_⟩
  by_cases h : i = j
  · subst h
    rw [raiseWeight_same]
    have h0 := hμ.2 i
    omega
  · rw [raiseWeight_ne μ h]
    exact hμ.2 i
/-- The weight degree of the zero weight tuple vanishes. -/
@[scoped simp]
theorem weightDegree_zero (n : ℕ) : weightDegree (0 : Fin n → ℤ) = 0 := by simp [weightDegree]

/-- Uniform determinantal shift by $\ell$ adds $n \ell$ to the total weight degree. -/
theorem weightDegree_detShift {n : ℕ} (ℓ : ℤ) (μ : Fin n → ℤ) :
    weightDegree (detShiftWeight ℓ μ) = weightDegree μ + (n : ℤ) * ℓ := by
  simp only [weightDegree, detShiftWeight_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Contragredient duality negates the total weight degree: $\mathrm{deg}(\mu^\vee) =
-\mathrm{deg}(\mu)$. -/
theorem weightDegree_contragredient {n : ℕ} (μ : Fin n → ℤ) :
    weightDegree (contragredientWeight μ) = -weightDegree μ := by
  simp only [weightDegree, contragredientWeight_apply, Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm μ

/-- Single-box raising $\mu \mapsto \mu + e_j$ increments the total weight degree by $1$. -/
theorem weightDegree_raiseWeight {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) :
    weightDegree (raiseWeight μ j) = weightDegree μ + 1 := by
  simp only [weightDegree, raiseWeight]
  have hsplit : (∑ i : Fin n, if i = j then μ i + 1 else μ i) =
      ∑ i : Fin n, (μ i + if i = j then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [hsplit, Finset.sum_add_distrib]
  simp

/-- Single-box lowering $\mu \mapsto \mu - e_j$ decrements the total weight degree by $1$. -/
theorem weightDegree_lowerWeight {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) :
    weightDegree (lowerWeight μ j) = weightDegree μ - 1 := by
  have h := weightDegree_raiseWeight (lowerWeight μ j) j
  rw [raiseWeight_lowerWeight] at h
  omega

/-- Central-character degree conservation: for every admissible $K$-type $\tau$ of $I_n(s,
\chi_\ell)$, the sum of the $U(n)_+$ and $U(n)_-$ weight degrees equals $n \ell$. -/
theorem weightDegree_admissible_sum {n : ℕ} {τ : SiegelKType n} (hτ : IsAdmissibleKType τ) :
    weightDegree τ.posSig + weightDegree τ.negSig = (n : ℤ) * τ.twistExp := by
  rw [negSig_eq_partnerWeight hτ, partnerWeight_eq_detShift, weightDegree_detShift,
    weightDegree_contragredient]
  ring

/-! ### Polynomial Fock determinantal monomials and Cayley–Capelli eigenvalue polynomials -/

/-- The generic $n \times n$ matrix of polynomial coordinate indeterminates $X_{i, j}$ in
$R[X_{i, j}]_{0 \le i, j < n}$. -/
def genericVarMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

/-- The determinantal polynomial Fock vector $(\det Z)^k$ of uniform $U(n) \times U(n)$ weight
$(k, \dots, k)$ inside $R[X_{i, j}]_{0 \le i, j < n}$. -/
def detFockMonomial (R : Type*) [CommRing R] (n k : ℕ) : MvPolynomial (Fin n × Fin n) R :=
  (genericVarMatrix R n).det ^ k
/-- Matrix entry evaluation of the generic coordinate matrix $\mathcal{X}_n$. -/
@[scoped simp] theorem genericVarMatrix_apply (R : Type*) [CommRing R] (n : ℕ) (i j : Fin n) :
    genericVarMatrix R n i j = MvPolynomial.X (i, j) := rfl
/-- At exponent $k = 0$, the determinantal Fock monomial is the constant polynomial $1$. -/
@[scoped simp] theorem detFockMonomial_zero (R : Type*) [CommRing R] (n : ℕ) :
    detFockMonomial R n 0 = 1 := pow_zero _

/-- Multiplicativity of determinantal Fock monomials in the exponent $k$. -/
theorem detFockMonomial_add (R : Type*) [CommRing R] (n k m : ℕ) :
    detFockMonomial R n (k + m) = detFockMonomial R n k * detFockMonomial R n m :=
  pow_add _ k m

/-- Evaluating the determinantal monomial $\Delta_{n, k}$ on any concrete $n \times n$ matrix
$Z$ produces $(\det Z)^k$. -/
theorem detFockMonomial_eval {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (Z : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.eval (fun p : Fin n × Fin n ↦ Z p.1 p.2) (detFockMonomial R n k) = Z.det ^ k := by
  simp only [detFockMonomial, map_pow]
  congr 1
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Two-sided $\mathrm{GL}_n \times \mathrm{GL}_n$ determinantal equivariance of the polynomial
Fock monomial: evaluating $(\det Z)^k$ on $A Z B^{\mathsf{T}}$ scales by $(\det A)^k (\det
B)^k$. -/
theorem detFockMonomial_equivariance {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A Z B : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.eval (fun p : Fin n × Fin n ↦ (A * Z * B.transpose) p.1 p.2)
      (detFockMonomial R n k) =
      A.det ^ k * B.det ^ k *
        MvPolynomial.eval (fun p : Fin n × Fin n ↦ Z p.1 p.2) (detFockMonomial R n k) := by
  rw [detFockMonomial_eval, detFockMonomial_eval, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

/-- The Cayley–Capelli axial content $c_j(\mu) = \mu_j - j \in \mathbb{Z}$ at coordinate $j \in
\mathrm{Fin}\,n$ of a signature $\mu$. -/
def axialContent {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) : ℤ := μ j - (j.1 : ℤ)
/-- Coordinate evaluation of the Cayley--Capelli axial content $c_j(\mu) = \mu_j - j$. -/
@[scoped simp] theorem axialContent_apply {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) :
    axialContent μ j = μ j - (j.1 : ℤ) := rfl

/-- For any dominant signature $\mu$, the Cayley–Capelli axial contents $c_j(\mu) = \mu_j - j$
are strictly decreasing in $j$, and therefore pairwise distinct. -/
theorem axialContent_strictAnti {n : ℕ} {μ : Fin n → ℤ} (hμ : IsDominantWeight μ) :
    StrictAnti (axialContent μ) := by
  intro i j hij
  have hle : μ j ≤ μ i := hμ (le_of_lt hij)
  rw [Fin.lt_def] at hij
  simp only [axialContent_apply]
  omega

/-- Uniform determinantal shift $\mu \mapsto \mu + (d, \dots, d)$ translates every axial content
by $d$. -/
theorem axialContent_detShift {n : ℕ} (d : ℤ) (μ : Fin n → ℤ) (j : Fin n) :
    axialContent (detShiftWeight d μ) j = axialContent μ j + d := by
  simp only [axialContent_apply, detShiftWeight_apply]
  omega

/-- The central Cayley–Capelli eigenvalue polynomial $b_\mu(X) = \prod_{j=0}^{n-1} (X + \mu_j -
j) \in R[X]$ governing degree-$1$ determinantal shifts $\mu \mapsto \mu + (1, \dots, 1)$. -/
def capelliPoly (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → ℤ) : Polynomial R :=
  ∏ j : Fin n, (Polynomial.X + Polynomial.C (axialContent μ j : R))

/-- Multi-step Cayley–Capelli Pochhammer polynomial $B_{\mu, d}(X) = \prod_{r=0}^{d-1} b_{\mu +
(r, \dots, r)}(X) \in R[X]$ governing $d$-fold determinantal shifts $\mu \mapsto \mu + (d,
\dots, d)$. -/
def multiCapelliPoly (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → ℤ) (d : ℕ) : Polynomial R :=
  ∏ r ∈ Finset.range d, capelliPoly R (detShiftWeight (r : ℤ) μ)

/-- Evaluating the Cayley--Capelli polynomial $b_\mu(X)$ at any scalar $s \in R$ gives the
product $\prod_{j=0}^{n-1} (s + \mu_j - j)$. -/
@[scoped simp] theorem capelliPoly_eval (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → ℤ) (s : R) :
    Polynomial.eval s (capelliPoly R μ) = ∏ j : Fin n, (s + (axialContent μ j : R)) := by
  simp [capelliPoly, Polynomial.eval_prod]

/-- Every Cayley–Capelli polynomial $b_\mu(X)$ is monic. -/
theorem capelliPoly_monic (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → ℤ) :
    (capelliPoly R μ).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_add_C _

/-- Over a nontrivial commutative ring $R$, $b_\mu(X)$ has exact degree $n$. -/
theorem capelliPoly_natDegree (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (μ : Fin n → ℤ) :
    (capelliPoly R μ).natDegree = n := by
  rw [capelliPoly, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_add_C _)]
  have hdeg : (∑ j : Fin n, (Polynomial.X + Polynomial.C (axialContent μ j : R)).natDegree) =
      ∑ _j : Fin n, 1 :=
    Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_X_add_C (axialContent μ j : R)
  rw [hdeg]
  simp

/-- Twisting $\mu$ by $(d, \dots, d)$ translates the indeterminate of the Capelli polynomial by
$X \mapsto X + d$. -/
theorem capelliPoly_detShift_comp (R : Type*) [CommRing R] {n : ℕ} (d : ℤ) (μ : Fin n → ℤ) :
    capelliPoly R (detShiftWeight d μ) =
      (capelliPoly R μ).comp (Polynomial.X + Polynomial.C (d : R)) := by
  simp only [capelliPoly, Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.C_comp, axialContent_detShift, Int.cast_add, map_add]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- Classical Capelli minor-vanishing wall: for $0 \le k < n$, evaluating the Capelli polynomial
of the uniform weight $(k, \dots, k)$ at $s = 0$ vanishes because the $j = k$ factor is $k - k =
0$. -/
theorem capelliPoly_eval_zero_of_lt (R : Type*) [CommRing R] {n k : ℕ} (hkn : k < n) :
    Polynomial.eval (0 : R) (capelliPoly R (detShiftWeight (k : ℤ) (0 : Fin n → ℤ))) = 0 := by
  rw [capelliPoly_eval]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨k, hkn⟩ : Fin n)) ?_
  simp
/-- At step $d = 0$, the multi-step Capelli polynomial is $1$. -/
@[scoped simp] theorem multiCapelliPoly_zero (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → ℤ) :
    multiCapelliPoly R μ 0 = 1 := by simp [multiCapelliPoly]

/-- Multi-step Capelli cocycle multiplicativity across $d_1 + d_2$ determinantal shifts. -/
theorem multiCapelliPoly_add (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → ℤ) (d₁ d₂ : ℕ) :
    multiCapelliPoly R μ (d₁ + d₂) =
      multiCapelliPoly R μ d₁ * multiCapelliPoly R (detShiftWeight (d₁ : ℤ) μ) d₂ := by
  simp only [multiCapelliPoly, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [detShiftWeight_add, Nat.cast_add]

/-- Evaluating the multi-step Capelli polynomial $B_{\mu, d}(X)$ at $s \in R$ expands as the
product of shifted Capelli evaluations across $0 \le r < d$. -/
theorem multiCapelliPoly_eval (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → ℤ) (d : ℕ) (s : R) :
    Polynomial.eval s (multiCapelliPoly R μ d) =
      ∏ r ∈ Finset.range d, Polynomial.eval s (capelliPoly R (detShiftWeight (r : ℤ) μ)) := by
  simp [multiCapelliPoly, Polynomial.eval_prod]

/-! ### Rational Gamma-ratio Lie algebra transition scalars and Kudla–Rallis walls -/

/-- Forward ($\mathfrak{p}^+$, $\mu \to \mu + e_j$) Kudla–Rallis / Lee–Zhu linear transition
factor $A_j^+(n, \ell, s, \mu) = s + \frac{n + \ell}{2} + \mu_j - j$ on $I_n(s, \chi_\ell)$. -/
def transitionPlus (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) : ℂ :=
  s + ((n : ℂ) + (ℓ : ℂ)) / 2 + (μ j : ℂ) - (j.1 : ℂ)

/-- Backward ($\mathfrak{p}^-$, $\mu \to \mu - e_j$) linear transition factor $A_j^-(n, \ell, s,
\mu) = s + \frac{n - \ell}{2} - \mu_j + j$. -/
def transitionMinus (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) : ℂ :=
  s + ((n : ℂ) - (ℓ : ℂ)) / 2 - (μ j : ℂ) + (j.1 : ℂ)

/-- Reversed contragredient backward ($\mathfrak{p}^-$) transition factor obtained by applying
$A^+$ to $\mu^\vee$ at twist $-\ell$ and reversed index $j^{\mathrm{rev}}$. -/
def revTransitionMinus (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) : ℂ :=
  transitionPlus n (-ℓ) s (contragredientWeight μ) j.rev
/-- Linear formula for the forward transition scalar $A_j^+(n, \ell, s, \mu)$. -/
@[scoped simp] theorem transitionPlus_apply (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionPlus n ℓ s μ j = s + ((n : ℂ) + (ℓ : ℂ)) / 2 + (μ j : ℂ) - (j.1 : ℂ) := rfl
/-- Linear formula for the backward transition scalar $A_j^-(n, \ell, s, \mu)$. -/
@[scoped simp] theorem transitionMinus_apply (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionMinus n ℓ s μ j = s + ((n : ℂ) - (ℓ : ℂ)) / 2 - (μ j : ℂ) + (j.1 : ℂ) := rfl

/-- Explicit linear formula for the contragredient-indexed $\mathfrak{p}^-$ transition factor. -/
theorem revTransitionMinus_eq (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    revTransitionMinus n ℓ s μ j = s + ((n : ℂ) - (ℓ : ℂ)) / 2 - (μ j : ℂ) - (j.rev.1 : ℂ) := by
  simp only [revTransitionMinus, transitionPlus_apply, contragredientWeight_apply, Int.cast_neg,
    Fin.rev_rev]
  ring

/-- Central Capelli synthesis: the product of all $n$ forward $\mathfrak{p}^+$ transition
factors at $(n, \ell, s, \mu)$ equals $b_\mu$ evaluated at $s + \frac{n + \ell}{2}$. -/
theorem prod_transitionPlus_eq_capelli (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) :
    (∏ j : Fin n, transitionPlus n ℓ s μ j) =
      Polynomial.eval (s + ((n : ℂ) + (ℓ : ℂ)) / 2) (capelliPoly ℂ μ) := by
  rw [capelliPoly_eval]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [transitionPlus_apply, axialContent_apply, Int.cast_sub, Int.cast_natCast]
  ring

/-- Exact spectral cancellation: the sum of the forward and backward transition factors at any
weight $\mu$ and index $j$ equals $2s + n$. -/
theorem transitionPlus_add_minus (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionPlus n ℓ s μ j + transitionMinus n ℓ s μ j = 2 * s + (n : ℂ) := by
  simp only [transitionPlus_apply, transitionMinus_apply]
  ring

/-- Opposite-twist spectral duality: $A_j^-(n, \ell, -s, \mu) = -A_j^+(n, -\ell, s - n + \ell,
\mu)$. -/
theorem transitionMinus_neg_twist (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionMinus n ℓ (-s) μ j = -transitionPlus n (-ℓ) (s - (n : ℂ) + (ℓ : ℂ)) μ j := by
  simp only [transitionPlus_apply, transitionMinus_apply, Int.cast_neg]
  ring

/-- Step-shift linearity of forward and backward transition factors at coordinate $j$. -/
theorem transition_step_shift (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionPlus n ℓ s (raiseWeight μ j) j = transitionPlus n ℓ s μ j + 1 ∧
      transitionMinus n ℓ s (lowerWeight μ j) j = transitionMinus n ℓ s μ j + 1 := by
  refine ⟨?_, ?_⟩
  · simp only [transitionPlus_apply, raiseWeight_same, Int.cast_add, Int.cast_one]
    ring
  · simp only [transitionMinus_apply, lowerWeight_same, Int.cast_sub, Int.cast_one]
    ring

/-- Twisting $\mu$ by $\det^d$ shifts the twist parameter in $A_j^+$ by $\ell \mapsto \ell +
2d$. -/
theorem transitionPlus_detShift (n : ℕ) (ℓ d : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionPlus n ℓ s (detShiftWeight d μ) j = transitionPlus n (ℓ + 2 * d) s μ j := by
  simp only [transitionPlus_apply, detShiftWeight_apply, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat]
  ring

/-- Single-step Knapp–Stein / Johnson–Wallach rational Gamma-ratio intertwining transition
factor $R_j(n, \ell, s, \mu) = \frac{A_j^+(n, \ell, -s, \mu)}{A_j^+(n, \ell, s, \mu)}$ governing
the intertwining map $M(s) : I_n(s, \chi_\ell) \to I_n(-s, \chi_\ell)$ on $\mu \to \mu + e_j$. -/
def intertwiningRatio (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) : ℂ :=
  transitionPlus n ℓ (-s) μ j / transitionPlus n ℓ s μ j

/-- Clearing the denominator of the single-step intertwining ratio under the explicit
nonvanishing guard $A_j^+(n, \ell, s, \mu) \neq 0$. -/
theorem intertwiningRatio_mul_denom {n : ℕ} {ℓ : ℤ} {s : ℂ} {μ : Fin n → ℤ} {j : Fin n}
    (hpos : transitionPlus n ℓ s μ j ≠ 0) :
    intertwiningRatio n ℓ s μ j * transitionPlus n ℓ s μ j = transitionPlus n ℓ (-s) μ j :=
  div_mul_cancel₀ (transitionPlus n ℓ (-s) μ j) hpos

/-- Functional equation $R_j(s) R_j(-s) = 1$ of the single-step intertwining ratio whenever both
$A_j^+(n, \ell, s, \mu)$ and $A_j^+(n, \ell, -s, \mu)$ are nonzero. -/
theorem intertwiningRatio_mul_neg {n : ℕ} {ℓ : ℤ} {s : ℂ} {μ : Fin n → ℤ} {j : Fin n}
    (hpos : transitionPlus n ℓ s μ j ≠ 0) (hneg : transitionPlus n ℓ (-s) μ j ≠ 0) :
    intertwiningRatio n ℓ s μ j * intertwiningRatio n ℓ (-s) μ j = 1 := by
  simp only [intertwiningRatio, neg_neg]
  field_simp

/-- At the unitary symmetry origin $s = 0$, every non-singular intertwining ratio equals $1$. -/
theorem intertwiningRatio_at_zero {n : ℕ} {ℓ : ℤ} {μ : Fin n → ℤ} {j : Fin n}
    (hpos : transitionPlus n ℓ 0 μ j ≠ 0) : intertwiningRatio n ℓ 0 μ j = 1 := by
  simp only [intertwiningRatio, neg_zero]
  exact div_self hpos

/-- Unitarity on the imaginary tempered axis $s = i t$ ($t \in \mathbb{R}$): whenever the
denominator $A_j^+(n, \ell, i t, \mu)$ is nonzero, the intertwining step ratio has norm squared
equal to $1$. -/
theorem intertwiningRatio_normSq_im {n : ℕ} {ℓ : ℤ} {t : ℝ} {μ : Fin n → ℤ} {j : Fin n}
    (hpos : transitionPlus n ℓ ((t : ℂ) * Complex.I) μ j ≠ 0) :
    Complex.normSq (intertwiningRatio n ℓ ((t : ℂ) * Complex.I) μ j) = 1 := by
  have hconj : transitionPlus n ℓ (-((t : ℂ) * Complex.I)) μ j =
      star (transitionPlus n ℓ ((t : ℂ) * Complex.I) μ j) := by
    simp only [transitionPlus_apply, map_sub, map_add, map_div₀, Complex.star_def, map_mul,
      Complex.conj_ofReal, Complex.conj_I, map_natCast, map_intCast, Complex.conj_ofNat]
    ring
  rw [intertwiningRatio, hconj, Complex.star_def, map_div₀, Complex.normSq_conj]
  exact div_self (Complex.normSq_pos.mpr hpos).ne'

/-- The Kudla–Rallis Siegel–Weil critical spectral point $s_0 = \frac{p + q - n}{2} \in
\mathbb{C}$ attached to a Hermitian space of signature $(p, q)$ paired with $U(n, n)$. -/
def rallisPoint (n p q : ℕ) : ℂ := ((p : ℂ) + (q : ℂ) - (n : ℂ)) / 2

/-- The Kudla–Rallis central character exponent $\ell = p - q \in \mathbb{Z}$ attached to a
Hermitian form of signature $(p, q)$. -/
def rallisTwist (p q : ℕ) : ℤ := (p : ℤ) - (q : ℤ)
/-- Along the balanced unitary range $p + q = n$, the Rallis point lies at $s_0 = 0$. -/
@[scoped simp] theorem rallisPoint_balanced (p q : ℕ) : rallisPoint (p + q) p q = 0 := by
  simp only [rallisPoint, Nat.cast_add]
  ring

/-- For split Hermitian signature $(p, p)$, the Rallis character twist is spherical ($\ell =
0$). -/
@[scoped simp] theorem rallisTwist_diag (p : ℕ) : rallisTwist p p = 0 := by simp [rallisTwist]

/-- Exact spectral zero locus of the forward transition factor $A_j^+(n, \ell, s, \mu)$. -/
theorem transitionPlus_eq_zero_iff (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionPlus n ℓ s μ j = 0 ↔ s = -(((n : ℂ) + (ℓ : ℂ)) / 2 + (μ j : ℂ) - (j.1 : ℂ)) := by
  simp only [transitionPlus_apply]
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h]
    ring

/-- Exact spectral zero locus of the backward transition factor $A_j^-(n, \ell, s, \mu)$. -/
theorem transitionMinus_eq_zero_iff (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionMinus n ℓ s μ j = 0 ↔ s = -(((n : ℂ) - (ℓ : ℂ)) / 2 - (μ j : ℂ) + (j.1 : ℂ)) := by
  simp only [transitionMinus_apply]
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h]
    ring

/-- Evaluation of $A_j^+$ at the Kudla–Rallis Siegel–Weil point $s_0 = (p + q - n)/2$ with $\ell
= p - q$: $A_j^+(n, p - q, s_0, \mu) = p + \mu_j - j$. -/
theorem transitionPlus_at_rallis_eq (n p q : ℕ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionPlus n (rallisTwist p q) (rallisPoint n p q) μ j =
      (p : ℂ) + (μ j : ℂ) - (j.1 : ℂ) := by
  simp only [transitionPlus_apply, rallisTwist, rallisPoint, Int.cast_sub, Int.cast_natCast]
  ring

/-- Evaluation of $A_j^-$ at the Kudla–Rallis Siegel–Weil point $s_0 = (p + q - n)/2$ with $\ell
= p - q$: $A_j^-(n, p - q, s_0, \mu) = q - \mu_j + j$. -/
theorem transitionMinus_at_rallis_eq (n p q : ℕ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionMinus n (rallisTwist p q) (rallisPoint n p q) μ j =
      (q : ℂ) - (μ j : ℂ) + (j.1 : ℂ) := by
  simp only [transitionMinus_apply, rallisTwist, rallisPoint, Int.cast_sub, Int.cast_natCast]
  ring

/-- Evaluation of the contragredient-reversed backward transition factor $\widetilde{A}_j^-$ at
the Kudla–Rallis point $s_0 = (p + q - n)/2$ with $\ell = p - q$. -/
theorem revTransitionMinus_at_rallis (n p q : ℕ) (μ : Fin n → ℤ) (j : Fin n) :
    revTransitionMinus n (rallisTwist p q) (rallisPoint n p q) μ j =
      (q : ℂ) - (μ j : ℂ) - (j.rev.1 : ℂ) := by
  rw [revTransitionMinus_eq]
  simp only [rallisTwist, rallisPoint, Int.cast_sub, Int.cast_natCast]
  ring

/-- Forward Rallis barrier wall: at $\mu_j = 0$, $A_j^+(n, p - q, s_0, \mu) = 0$ if and only if
$j = p$, preventing a $(p + 1)$-st positive entry in the theta lift from $U(p, q)$. -/
theorem rallis_plus_zero_iff {n p q : ℕ} {μ : Fin n → ℤ} {j : Fin n} (hμ : μ j = 0) :
    transitionPlus n (rallisTwist p q) (rallisPoint n p q) μ j = 0 ↔ j.1 = p := by
  rw [transitionPlus_at_rallis_eq, hμ]
  have hcast : ((p : ℂ) + ((0 : ℤ) : ℂ) - (j.1 : ℂ)) = (((p : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Int.cast_eq_zero]
  omega

/-- Backward zero locus at the Rallis point: $A_j^-(n, p - q, s_0, \mu) = 0$ if and only if
$\mu_j = q + j$. -/
theorem rallis_minus_zero_iff (n p q : ℕ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionMinus n (rallisTwist p q) (rallisPoint n p q) μ j = 0 ↔
      μ j = (q : ℤ) + (j.1 : ℤ) := by
  rw [transitionMinus_at_rallis_eq]
  have hcast : ((q : ℂ) - (μ j : ℂ) + (j.1 : ℂ)) = (((q : ℤ) - μ j + (j.1 : ℤ) : ℤ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Int.cast_eq_zero]
  omega

/-- Backward Rallis barrier wall under contragredient indexing: at $\mu_j = 0$,
$\widetilde{A}_j^-(n, p - q, s_0, \mu) = 0$ if and only if $j^{\mathrm{rev}} = q$, preventing a
$(q + 1)$-st negative entry in the theta lift from $U(p, q)$. -/
theorem rallis_revMinus_zero_iff {n p q : ℕ} {μ : Fin n → ℤ} {j : Fin n} (hμ : μ j = 0) :
    revTransitionMinus n (rallisTwist p q) (rallisPoint n p q) μ j = 0 ↔ j.rev.1 = q := by
  rw [revTransitionMinus_at_rallis, hμ]
  have hcast : ((q : ℂ) - ((0 : ℤ) : ℂ) - (j.rev.1 : ℂ)) =
      (((q : ℤ) - (j.rev.1 : ℤ) : ℤ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Int.cast_eq_zero]
  omega

/-- Generic irreducibility criterion outside half-integer reducible walls: whenever $2s \notin
\mathbb{Z}$, all forward and backward Lie algebra transition scalars across the entire weight
lattice of $I_n(s, \chi_\ell)$ are simultaneously nonzero. -/
theorem forall_transition_ne_zero {s : ℂ} (hs : ∀ m : ℤ, 2 * s ≠ (m : ℂ))
    (n : ℕ) (ℓ : ℤ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionPlus n ℓ s μ j ≠ 0 ∧
      transitionMinus n ℓ s μ j ≠ 0 ∧ revTransitionMinus n ℓ s μ j ≠ 0 := by
  refine ⟨fun h ↦ hs (-(n : ℤ) - ℓ - 2 * μ j + 2 * (j.1 : ℤ)) ?_,
    fun h ↦ hs (-(n : ℤ) + ℓ + 2 * μ j - 2 * (j.1 : ℤ)) ?_,
    fun h ↦ hs (-(n : ℤ) + ℓ + 2 * μ j + 2 * (j.rev.1 : ℤ)) ?_⟩
  · simp only [transitionPlus_apply] at h
    push_cast
    linear_combination 2 * h
  · simp only [transitionMinus_apply] at h
    push_cast
    linear_combination 2 * h
  · rw [revTransitionMinus_eq] at h
    push_cast
    linear_combination 2 * h

/-- Every spectral parameter $s \in \mathbb{C}$ with $\mathrm{Im}(s) \neq 0$ lies outside all
half-integer walls, so all forward and backward transition factors are nonzero. -/
theorem transition_ne_zero_of_im_ne {s : ℂ} (hsim : s.im ≠ 0)
    (n : ℕ) (ℓ : ℤ) (μ : Fin n → ℤ) (j : Fin n) :
    transitionPlus n ℓ s μ j ≠ 0 ∧
      transitionMinus n ℓ s μ j ≠ 0 ∧ revTransitionMinus n ℓ s μ j ≠ 0 := by
  refine forall_transition_ne_zero (fun m hm ↦ hsim ?_) n ℓ μ j
  have him : (2 * s).im = (m : ℂ).im := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
    Complex.intCast_im, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at him
  exact him

/-- Multi-step coordinate shift $\mu + k e_j$ raising coordinate $j$ by $k \in \mathbb{N}$. -/
def multiRaiseWeight {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) (k : ℕ) : Fin n → ℤ :=
  fun i ↦ if i = j then μ i + (k : ℤ) else μ i

/-- Multi-step forward Gamma-ratio Pochhammer product $\prod_{r=0}^{k-1} A_j^+(n, \ell, s, \mu +
r e_j)$ along coordinate ray $j$. -/
def rayPlusProduct (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) (k : ℕ) : ℂ :=
  ∏ r ∈ Finset.range k, transitionPlus n ℓ s (multiRaiseWeight μ j r) j

/-- Multi-step intertwining eigenvalue ratio $\prod_{r=0}^{k-1} \frac{A_j^+(n, \ell, -s, \mu + r
e_j)}{A_j^+(n, \ell, s, \mu + r e_j)}$ along coordinate ray $j$. -/
def rayIntertwiningProd (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) (k : ℕ) : ℂ :=
  ∏ r ∈ Finset.range k, intertwiningRatio n ℓ s (multiRaiseWeight μ j r) j
/-- Zero-step coordinate shift leaves $\mu$ unchanged. -/
@[scoped simp] theorem multiRaiseWeight_zero {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) :
    multiRaiseWeight μ j 0 = μ := by
  ext i
  simp [multiRaiseWeight]

/-- Additivity of multi-step coordinate shifts along the same coordinate $j$. -/
theorem multiRaiseWeight_add {n : ℕ} (μ : Fin n → ℤ) (j : Fin n) (k₁ k₂ : ℕ) :
    multiRaiseWeight (multiRaiseWeight μ j k₁) j k₂ = multiRaiseWeight μ j (k₁ + k₂) := by
  ext i
  simp only [multiRaiseWeight, Nat.cast_add]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
/-- Zero-step base case $\Pi_j^+(n, \ell, s, \mu, 0) = 1$. -/
@[scoped simp] theorem rayPlusProduct_zero (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    rayPlusProduct n ℓ s μ j 0 = 1 := by simp [rayPlusProduct]

/-- Path-concatenation cocycle identity for multi-step forward transition products. -/
theorem rayPlusProduct_add (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) (k₁ k₂ : ℕ) :
    rayPlusProduct n ℓ s μ j (k₁ + k₂) =
      rayPlusProduct n ℓ s μ j k₁ * rayPlusProduct n ℓ s (multiRaiseWeight μ j k₁) j k₂ := by
  simp only [rayPlusProduct, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [multiRaiseWeight_add]
/-- Zero-step base case $\mathcal{R}_j(n, \ell, s, \mu, 0) = 1$. -/
@[scoped simp]
theorem rayIntertwiningProd_zero (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) :
    rayIntertwiningProd n ℓ s μ j 0 = 1 := by simp [rayIntertwiningProd]

/-- Multi-step Gamma-ratio telescoping identity: whenever every intermediate forward transition
factor is nonzero, the multi-step intertwining ratio clears denominators. -/
theorem rayIntertwiningProd_mul_denom {n : ℕ} {ℓ : ℤ} {s : ℂ} {μ : Fin n → ℤ} {j : Fin n}
    {k : ℕ} (hnz : ∀ r < k, transitionPlus n ℓ s (multiRaiseWeight μ j r) j ≠ 0) :
    rayIntertwiningProd n ℓ s μ j k * rayPlusProduct n ℓ s μ j k =
      rayPlusProduct n ℓ (-s) μ j k := by
  simp only [rayIntertwiningProd, rayPlusProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  exact intertwiningRatio_mul_denom (hnz r (Finset.mem_range.mp hr))

/-- Explicit quotient formula for the $k$-step intertwining multiplier under explicit
nonvanishing of all intermediate denominators and their product. -/
theorem rayIntertwiningProd_eq_div {n : ℕ} {ℓ : ℤ} {s : ℂ} {μ : Fin n → ℤ} {j : Fin n}
    {k : ℕ} (hnz : ∀ r < k, transitionPlus n ℓ s (multiRaiseWeight μ j r) j ≠ 0)
    (hprod : rayPlusProduct n ℓ s μ j k ≠ 0) :
    rayIntertwiningProd n ℓ s μ j k =
      rayPlusProduct n ℓ (-s) μ j k / rayPlusProduct n ℓ s μ j k := by
  rw [eq_div_iff hprod]
  exact rayIntertwiningProd_mul_denom hnz

/-! ### Non-scalar finite-dimensional ladder operators and submodule transitivity -/

/-- Diagonal Cartan weight-grading endomorphism $H_w$ on $R^d$, scaling the $i$-th weight basis
coordinate by $w_i \in \mathbb{Z}$. -/
def cartanDiagOp (R : Type*) [CommRing R] {d : ℕ} (w : Fin d → ℤ) :
    (Fin d → R) →ₗ[R] (Fin d → R) where
  toFun v i := (w i : R) * v i
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Superdiagonal $\mathfrak{p}^+$ raising operator $E^+(a)$ on $R^d$, mapping each weight basis
vector $e_k$ ($k + 1 < d$) to $a_k e_{k+1}$ and annihilating the top truncation vector
$e_{d-1}$. -/
def rayRaiseOp (R : Type*) [CommRing R] {d : ℕ} (a : Fin d → R) :
    (Fin d → R) →ₗ[R] (Fin d → R) where
  toFun v i := ∑ k : Fin d, if k.1 + 1 = i.1 then a k * v k else 0
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : k.1 + 1 = i.1
    · simp only [h, ↓reduceIte]
      ring
    · simp [h]
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : k.1 + 1 = i.1
    · simp only [h, ↓reduceIte]
      ring
    · simp [h]

/-- Subdiagonal $\mathfrak{p}^-$ lowering operator $E^-(b)$ on $R^d$, mapping each weight basis
vector $e_{k+1}$ to $b_{k+1} e_k$ and annihilating the minimal weight vector $e_0$. -/
def rayLowerOp (R : Type*) [CommRing R] {d : ℕ} (b : Fin d → R) :
    (Fin d → R) →ₗ[R] (Fin d → R) where
  toFun v i := ∑ k : Fin d, if i.1 + 1 = k.1 then b k * v k else 0
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : i.1 + 1 = k.1
    · simp only [h, ↓reduceIte]
      ring
    · simp [h]
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : i.1 + 1 = k.1
    · simp only [h, ↓reduceIte]
      ring
    · simp [h]
/-- Coordinate evaluation of the diagonal Cartan grading endomorphism $H_w$. -/
@[scoped simp]
theorem cartanDiagOp_apply (R : Type*) [CommRing R] {d : ℕ} (w : Fin d → ℤ) (v : Fin d → R)
    (i : Fin d) : cartanDiagOp R w v i = (w i : R) * v i := rfl
/-- Coordinate evaluation of the superdiagonal raising operator $E^+(a)$. -/
@[scoped simp]
theorem rayRaiseOp_apply (R : Type*) [CommRing R] {d : ℕ} (a : Fin d → R) (v : Fin d → R)
    (i : Fin d) : rayRaiseOp R a v i = ∑ k : Fin d, if k.1 + 1 = i.1 then a k * v k else 0 := rfl
/-- Coordinate evaluation of the subdiagonal lowering operator $E^-(b)$. -/
@[scoped simp]
theorem rayLowerOp_apply (R : Type*) [CommRing R] {d : ℕ} (b : Fin d → R) (v : Fin d → R)
    (i : Fin d) : rayLowerOp R b v i = ∑ k : Fin d, if i.1 + 1 = k.1 then b k * v k else 0 := rfl

/-- The diagonal Cartan operator $H_w$ acts on the $i$-th standard basis vector with eigenvalue
$w_i$. -/
theorem cartanDiagOp_single (R : Type*) [CommRing R] {d : ℕ} (w : Fin d → ℤ) (i : Fin d) :
    cartanDiagOp R w (Pi.single i 1) = (w i : R) • Pi.single i 1 := by
  ext j
  simp only [cartanDiagOp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- The superdiagonal raising operator $E^+(a)$ maps $e_k$ ($k + 1 < d$) to $a_k e_{k+1}$. -/
theorem rayRaiseOp_single_lt (R : Type*) [CommRing R] {d : ℕ} (a : Fin d → R) {k : Fin d}
    (hk : k.1 + 1 < d) : rayRaiseOp R a (Pi.single k 1) = a k • Pi.single ⟨k.1 + 1, hk⟩ 1 := by
  ext i
  simp only [rayRaiseOp_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ j : Fin d, if j.1 + 1 = i.1 then
        a j * (Pi.single k (1 : R) : Fin d → R) j else 0) =
      ∑ j : Fin d, if j = k then (if k.1 + 1 = i.1 then a k else 0) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk]
  rw [hsum, Finset.sum_ite_eq' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hi : i = ⟨k.1 + 1, hk⟩
  · subst hi
    simp
  · have hval : k.1 + 1 ≠ i.1 := fun heq ↦ hi (Fin.ext heq.symm)
    simp [Pi.single_eq_of_ne hi, hval]

/-- The superdiagonal raising operator $E^+(a)$ annihilates the top truncation basis vector
$e_{d-1}$ ($k + 1 = d$). -/
theorem rayRaiseOp_single_top (R : Type*) [CommRing R] {d : ℕ} (a : Fin d → R) {k : Fin d}
    (hk : k.1 + 1 = d) : rayRaiseOp R a (Pi.single k 1) = 0 := by
  ext i
  simp only [rayRaiseOp_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    have hne : j.1 + 1 ≠ i.1 := by
      have hi := i.2
      omega
    simp [hne]
  · simp [Pi.single_eq_of_ne hjk]

/-- The subdiagonal lowering operator $E^-(b)$ maps $e_{k+1}$ ($k + 1 < d$) to $b_{k+1} e_k$. -/
theorem rayLowerOp_single_succ (R : Type*) [CommRing R] {d : ℕ} (b : Fin d → R) {k : Fin d}
    (hk : k.1 + 1 < d) :
    rayLowerOp R b (Pi.single ⟨k.1 + 1, hk⟩ 1) = b ⟨k.1 + 1, hk⟩ • Pi.single k 1 := by
  ext i
  simp only [rayLowerOp_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ j : Fin d, if i.1 + 1 = j.1 then
        b j * (Pi.single (⟨k.1 + 1, hk⟩ : Fin d) (1 : R) : Fin d → R) j else 0) =
      ∑ j : Fin d,
        if j = ⟨k.1 + 1, hk⟩ then (if i.1 + 1 = k.1 + 1 then b ⟨k.1 + 1, hk⟩ else 0) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = ⟨k.1 + 1, hk⟩
    · subst hjk
      simp
    · simp [hjk]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (⟨k.1 + 1, hk⟩ : Fin d)]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hik : i = k
  · subst hik
    simp
  · have hval : i.1 ≠ k.1 := fun heq ↦ hik (Fin.ext heq)
    simp [Pi.single_eq_of_ne hik, hval]

/-- The subdiagonal lowering operator $E^-(b)$ annihilates the minimal weight basis vector
$e_0$. -/
theorem rayLowerOp_single_zero (R : Type*) [CommRing R] {d : ℕ} (b : Fin d → R) (hd : 0 < d) :
    rayLowerOp R b (Pi.single ⟨0, hd⟩ 1) = 0 := by
  ext i
  simp only [rayLowerOp_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = ⟨0, hd⟩
  · subst hj
    simp
  · simp [Pi.single_eq_of_ne hj]

/-- A finite-dimensional $(\mathfrak{p}^+ \oplus \mathfrak{p}^-)$ transition ladder of
truncation depth $d$ over $R$, bundling a forward raising operator, a backward lowering
operator, and the underlying Cartan weight-degree tuple. -/
structure FockTransitionLadder (R : Type*) [CommRing R] (d : ℕ) where
  /-- Forward $\mathfrak{p}^+$ raising endomorphism on $R^d$. -/
  raiseOp : (Fin d → R) →ₗ[R] (Fin d → R)
  /-- Backward $\mathfrak{p}^-$ lowering endomorphism on $R^d$. -/
  lowerOp : (Fin d → R) →ₗ[R] (Fin d → R)
  /-- Strictly increasing Cartan degree grading on the $d$ weight basis vectors. -/
  weightGrading : Fin d → ℤ

/-- A transition ladder $L$ is Cartan-compatible when its weight grading is strictly increasing
and its raising and lowering operators satisfy the Lie algebra Cartan commutation relations $[H,
E^+] = E^+$ and $[H, E^-] = -E^-$. -/
def IsCartanLadder {R : Type*} [CommRing R] {d : ℕ} (L : FockTransitionLadder R d) : Prop :=
  StrictMono L.weightGrading ∧
    (cartanDiagOp R L.weightGrading).comp L.raiseOp -
      L.raiseOp.comp (cartanDiagOp R L.weightGrading) = L.raiseOp ∧
    (cartanDiagOp R L.weightGrading).comp L.lowerOp -
      L.lowerOp.comp (cartanDiagOp R L.weightGrading) = -L.lowerOp

/-- Canonical $d$-step Kudla–Rallis coordinate-ray ladder starting from signature $\mu$ along
coordinate $j$ inside $I_n(s, \chi_\ell)$. -/
def krRayLadder (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) (d : ℕ) :
    FockTransitionLadder ℂ d where
  raiseOp := rayRaiseOp ℂ (fun k : Fin d ↦ transitionPlus n ℓ s (multiRaiseWeight μ j k.1) j)
  lowerOp := rayLowerOp ℂ (fun k : Fin d ↦ transitionMinus n ℓ s (multiRaiseWeight μ j k.1) j)
  weightGrading := fun k : Fin d ↦ weightDegree μ + (k.1 : ℤ)
/-- Cartan degree grading $w_k = \deg(\mu) + k$ of the Kudla--Rallis coordinate-ray ladder. -/
@[scoped simp]
theorem krRayLadder_weightGrading (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) (d : ℕ)
    (k : Fin d) : (krRayLadder n ℓ s μ j d).weightGrading k = weightDegree μ + (k.1 : ℤ) := rfl

/-- Every Kudla–Rallis coordinate-ray ladder satisfies the Cartan grading and Lie bracket
commutation relations $[H, E^\pm] = \pm E^\pm$. -/
theorem isCartanLadder_krRayLadder (n : ℕ) (ℓ : ℤ) (s : ℂ) (μ : Fin n → ℤ) (j : Fin n) (d : ℕ) :
    IsCartanLadder (krRayLadder n ℓ s μ j d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [Fin.lt_def] at hab
    simp only [krRayLadder_weightGrading]
    omega
  · ext1 v
    ext i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, krRayLadder,
      cartanDiagOp_apply, rayRaiseOp_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : k.1 + 1 = i.1
    · simp only [h, ↓reduceIte]
      rw [← h]
      push_cast
      ring
    · simp [h]
  · ext1 v
    ext i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, Pi.sub_apply,
      Pi.neg_apply, krRayLadder, cartanDiagOp_apply, rayLowerOp_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : i.1 + 1 = k.1
    · simp only [h, ↓reduceIte]
      rw [← h]
      push_cast
      ring
    · simp [h]

/-- The lower weight cutoff submodule $V_{< p} \le R^d$ consisting of vectors supported in
weight indices strictly below $p$. -/
def lowerCutoffSubmodule (R : Type*) [CommRing R] (d p : ℕ) : Submodule R (Fin d → R) :=
  ⟨⟨⟨{v : Fin d → R | ∀ i : Fin d, p ≤ i.1 → v i = 0},
      fun {u v} hu hv i hi ↦ by simp [hu i hi, hv i hi]⟩,
    fun _ _ ↦ rfl⟩,
   fun c {v} hv i hi ↦ by simp [hv i hi]⟩
/-- Membership characterization for the lower cutoff submodule $V_{< p}$. -/
@[scoped simp] theorem mem_lowerCutoffSubmodule {R : Type*} [CommRing R] {d p : ℕ} {v : Fin d → R} :
    v ∈ lowerCutoffSubmodule R d p ↔ ∀ i : Fin d, p ≤ i.1 → v i = 0 := Iff.rfl
/-- Endpoint characterizations $V_{< 0} = \bot$ and $V_{< d} = \top$ of the cutoff submodule. -/
theorem lowerCutoff_endpoints (R : Type*) [CommRing R] (d : ℕ) :
    lowerCutoffSubmodule R d 0 = ⊥ ∧ lowerCutoffSubmodule R d d = ⊤ := by
  refine ⟨eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot R).mpr (funext fun i ↦ hv i i.1.zero_le),
    eq_top_iff.mpr fun v _ i hi ↦ False.elim (Nat.not_lt_of_ge hi i.2)⟩
/-- Exact Rallis wall-invariance equivalence: for $k + 1 < d$, the lower cutoff submodule $V_{<
k + 1}$ is invariant under $E^+(a)$ if and only if $a_k = 0$. -/
theorem lowerCutoff_invariant_iff {R : Type*} [CommRing R] {d : ℕ} (a : Fin d → R) {k : Fin d}
    (hk : k.1 + 1 < d) :
    (∀ v ∈ lowerCutoffSubmodule R d (k.1 + 1),
        rayRaiseOp R a v ∈ lowerCutoffSubmodule R d (k.1 + 1)) ↔ a k = 0 := by
  constructor
  · intro hinv
    have hmem : Pi.single k (1 : R) ∈ lowerCutoffSubmodule R d (k.1 + 1) := by
      intro i hi
      have hne : i ≠ k := fun heq ↦ by
        rw [heq] at hi
        omega
      exact Pi.single_eq_of_ne hne 1
    have himg := hinv (Pi.single k 1) hmem ⟨k.1 + 1, hk⟩ le_rfl
    rw [rayRaiseOp_single_lt R a hk] at himg
    simpa using himg
  · intro hak v hv i hi
    simp only [rayRaiseOp_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j.1 + 1 = i.1
    · rcases eq_or_lt_of_le hi with heq | hlt
      · have hjk : j = k := Fin.ext (by omega)
        subst hjk
        simp [hak]
      · have hjge : k.1 + 1 ≤ j.1 := by omega
        simp [hv j hjge]
    · simp [hji]

private theorem exists_pow_rayRaise_single {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    {a : Fin d → K} (hnz : ∀ k : Fin d, k.1 + 1 < d → a k ≠ 0) :
    ∀ (m : ℕ) (hm : m < d), ∃ c : K, c ≠ 0 ∧
      ((rayRaiseOp K a) ^ m) (Pi.single ⟨0, hd⟩ 1) = c • Pi.single ⟨m, hm⟩ 1 := by
  intro m
  induction m with
  | zero =>
    intro hm
    exact ⟨1, one_ne_zero, by simp⟩
  | succ m ih =>
    intro hm1
    have hm : m < d := Nat.lt_of_succ_lt hm1
    rcases ih hm with ⟨c, hc, hpow⟩
    refine ⟨c * a ⟨m, hm⟩, mul_ne_zero hc (hnz ⟨m, hm⟩ hm1), ?_⟩
    rw [pow_succ']
    change rayRaiseOp K a (((rayRaiseOp K a) ^ m) (Pi.single ⟨0, hd⟩ 1)) = _
    rw [hpow, map_smul, rayRaiseOp_single_lt K a hm1, smul_smul]
/-- Cyclic transitivity of the forward raising operator: over any field $K$, if all interior
raising scalars $a_k$ ($k + 1 < d$) are nonzero, iterating $E^+(a)$ on $e_0$ spans $K^d$. -/
theorem span_pow_rayRaiseOp_eq_top {K : Type*} [Field K] {d : ℕ} (hd : 0 < d) {a : Fin d → K}
    (hnz : ∀ k : Fin d, k.1 + 1 < d → a k ≠ 0) :
    Submodule.span K (Set.range fun m : ℕ ↦ ((rayRaiseOp K a) ^ m) (Pi.single ⟨0, hd⟩ 1)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hdecomp : v = ∑ i : Fin d, v i • Pi.single i (1 : K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) ?_
  rcases exists_pow_rayRaise_single hd hnz i.1 i.2 with ⟨c, hc, hpow⟩
  have hmem : c • Pi.single i (1 : K) ∈ Submodule.span K
      (Set.range fun m : ℕ ↦ ((rayRaiseOp K a) ^ m) (Pi.single ⟨0, hd⟩ 1)) := by
    rw [← hpow]
    exact Submodule.subset_span ⟨i.1, rfl⟩
  simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hmem
/-- Outside the half-integer reducible walls ($2s \notin \mathbb{Z}$), every Kudla–Rallis
coordinate-ray ladder generates the full truncated module from its minimal weight vector. -/
theorem krRayLadder_span_eq_top {n d : ℕ} (hd : 0 < d) (ℓ : ℤ) {s : ℂ}
    (hs : ∀ m : ℤ, 2 * s ≠ (m : ℂ)) (μ : Fin n → ℤ) (j : Fin n) :
    Submodule.span ℂ
      (Set.range fun m : ℕ ↦
        ((krRayLadder n ℓ s μ j d).raiseOp ^ m) (Pi.single ⟨0, hd⟩ 1)) = ⊤ :=
  span_pow_rayRaiseOp_eq_top hd fun k _ ↦
    (forall_transition_ne_zero hs n ℓ (multiRaiseWeight μ j k.1) j).1

/-! ### Closed ground verifications on $U(1, 1)$, $U(2, 2)$, and $U(3, 3)$ -/
/-- Closed ground dominant polynomial signature $(3, 1)$ for $U(2)$. -/
def u2GroundSig : Fin 2 → ℤ := ![3, 1]
/-- Closed ground mixed-sign dominant signature $(4, 2, -1)$ for $U(3)$. -/
def u3GroundSig : Fin 3 → ℤ := ![4, 2, -1]
/-- Closed ground admissible $(U(2) \times U(2))$-type of $I_2(s, \chi_1)$ with positive
signature $(3, 1)$ and forced partner $(0, -2)$. -/
def u2GroundKType : SiegelKType 2 := mkCompatibleKType 1 u2GroundSig
/-- Closed ground admissible $(U(3) \times U(3))$-type of $I_3(s, \chi_1)$ with positive
signature $(4, 2, -1)$ and forced partner $(2, -1, -3)$. -/
def u3GroundKType : SiegelKType 3 := mkCompatibleKType 1 u3GroundSig
/-- Closed $3$-state truncated polynomial Fock ladder on $U(1, 1)$ at $s = 1 / 3$ and $\ell =
0$. -/
def u1GroundLadder : FockTransitionLadder ℂ 3 :=
  krRayLadder 1 0 (1 / 3 : ℂ) (fun _ ↦ 0) ⟨0, Nat.zero_lt_one⟩ 3
/-- Closed $3$-state Kudla–Rallis coordinate-ray ladder on $U(2, 2)$ along $j = 1$ at the split
Siegel–Weil point $s_0 = 0$ ($\ell = 0$, $p = q = 1$), exhibiting wall vanishing at $e_0$. -/
def u2RallisLadder : FockTransitionLadder ℂ 3 := krRayLadder 2 0 0 ![0, 0] ⟨1, by decide⟩ 3
/-- Closed $4$-state generic coordinate-ray ladder on $U(3, 3)$ along $j = 0$ at $s = 1 / 4$ and
$\ell = 1$ starting from signature $(4, 2, -1)$. -/
def u3GenericLadder : FockTransitionLadder ℂ 4 :=
  krRayLadder 3 1 (1 / 4 : ℂ) u3GroundSig ⟨0, by decide⟩ 4
/-- Coordinate evaluation of the ground $U(2)$ polynomial signature $(3, 1)$. -/
theorem u2GroundSig_eval : u2GroundSig 0 = 3 ∧ u2GroundSig 1 = 1 := by decide
/-- Coordinate evaluation of the ground $U(3)$ mixed-sign signature $(4, 2, -1)$. -/
theorem u3GroundSig_eval : u3GroundSig 0 = 4 ∧ u3GroundSig 1 = 2 ∧ u3GroundSig 2 = -1 := by decide
/-- Closed ground witness that the ground $U(2)$ signature $(3, 1)$ lies in the polynomial
partition cone. -/
theorem isPolyWeight_u2Ground : IsPolyWeight u2GroundSig := by
  unfold IsPolyWeight Antitone u2GroundSig
  decide
/-- Closed ground witness that the ground $U(2)$ signature $(3, 1)$ is dominant. -/
theorem isDominantWeight_u2Ground : IsDominantWeight u2GroundSig := isPolyWeight_u2Ground.1
/-- Closed ground witness that the ground $U(3)$ signature $(4, 2, -1)$ is dominant (while
mixed-sign). -/
theorem isDominantWeight_u3Ground : IsDominantWeight u3GroundSig := by
  unfold IsDominantWeight Antitone u3GroundSig
  decide
/-- Closed ground witness of $(U(2) \times U(2))$ character admissibility for the ground $(U(2)
\times U(2))$-sector $\tau^{(2)}$. -/
theorem isAdmissibleKType_u2Ground : IsAdmissibleKType u2GroundKType :=
  isAdmissibleKType_mkCompatible 1 isDominantWeight_u2Ground
/-- Closed ground witness of $(U(3) \times U(3))$ character admissibility for the ground $(U(3)
\times U(3))$-sector $\tau^{(3)}$. -/
theorem isAdmissibleKType_u3Ground : IsAdmissibleKType u3GroundKType :=
  isAdmissibleKType_mkCompatible 1 isDominantWeight_u3Ground
/-- Exact field evaluation of the ground $(U(2) \times U(2))$-sector $\tau^{(2)}$, verifying
distinct positive and negative signatures and nonzero central twist. -/
theorem u2GroundKType_fields : u2GroundKType.posSig = ![3, 1] ∧ u2GroundKType.negSig = ![0, -2] ∧
      u2GroundKType.twistExp = 1 := by
  refine ⟨rfl, ?_, rfl⟩
  ext i
  fin_cases i
  · decide
  · decide

/-- Exact field evaluation of the ground $(U(3) \times U(3))$-sector $\tau^{(3)}$, verifying
distinct $3$-component signatures $(4, 2, -1)$ and $(2, -1, -3)$ at twist $\ell = 1$. -/
theorem u3GroundKType_fields : u3GroundKType.posSig = ![4, 2, -1] ∧
      u3GroundKType.negSig = ![2, -1, -3] ∧ u3GroundKType.twistExp = 1 := by
  refine ⟨rfl, ?_, rfl⟩
  ext i
  fin_cases i
  · decide
  · decide
  · decide

/-- Closed ground Cartan-compatibility witness for the ground ladder $\mathcal{L}^{(1)}$ on
$U(1, 1)$. -/
theorem isCartanLadder_u1Ground : IsCartanLadder u1GroundLadder :=
  isCartanLadder_krRayLadder 1 0 (1 / 3 : ℂ) (fun _ ↦ 0) ⟨0, Nat.zero_lt_one⟩ 3

/-- Closed ground Cartan-compatibility witness for the Rallis-wall ladder $\mathcal{L}^{(2)}$ on
$U(2, 2)$. -/
theorem isCartanLadder_u2Rallis : IsCartanLadder u2RallisLadder :=
  isCartanLadder_krRayLadder 2 0 0 ![0, 0] ⟨1, by decide⟩ 3

/-- Closed ground Cartan-compatibility witness for the generic ladder $\mathcal{L}^{(3)}$ on
$U(3, 3)$. -/
theorem isCartanLadder_u3Generic : IsCartanLadder u3GenericLadder :=
  isCartanLadder_krRayLadder 3 1 (1 / 4 : ℂ) u3GroundSig ⟨0, by decide⟩ 4

/-- Non-scalar rational off-diagonal matrix-element and grading evaluations for the ground
ladder $\mathcal{L}^{(1)}$ on $U(1, 1)$ at $s = 1 / 3$, $\ell = 0$. -/
theorem u1GroundLadder_eval : u1GroundLadder.raiseOp (Pi.single 0 1) 1 = (5 / 6 : ℂ) ∧
      u1GroundLadder.lowerOp (Pi.single 1 1) 0 = (-1 / 6 : ℂ) ∧
      u1GroundLadder.weightGrading = ![0, 1, 2] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [u1GroundLadder, krRayLadder, rayRaiseOp_apply, Fin.sum_univ_three,
      transitionPlus_apply, multiRaiseWeight, Pi.single_apply]
    norm_num
  · simp only [u1GroundLadder, krRayLadder, rayLowerOp_apply, Fin.sum_univ_three,
      transitionMinus_apply, multiRaiseWeight, Pi.single_apply]
    norm_num
  · ext i
    fin_cases i
    · simp [u1GroundLadder, krRayLadder, weightDegree]
    · simp [u1GroundLadder, krRayLadder, weightDegree]
    · simp [u1GroundLadder, krRayLadder, weightDegree]

/-- Exact Rallis $(1, 1)$-wall vanishing at $e_0$ paired with nonvanishing higher transition at
$e_1$ and nonvanishing lowering on the Rallis-wall ladder $\mathcal{L}^{(2)}$ for $U(2, 2)$. -/
theorem u2RallisLadder_wall : u2RallisLadder.raiseOp (Pi.single 0 1) = 0 ∧
      u2RallisLadder.raiseOp (Pi.single 1 1) 2 = 1 ∧
      u2RallisLadder.lowerOp (Pi.single 1 1) 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [u2RallisLadder, krRayLadder, rayRaiseOp_apply]
    · simp [u2RallisLadder, krRayLadder, rayRaiseOp_apply,
        transitionPlus_apply, multiRaiseWeight, Pi.single_apply]
    · simp [u2RallisLadder, krRayLadder, rayRaiseOp_apply, Fin.sum_univ_three, Pi.single_apply]
  · simp only [u2RallisLadder, krRayLadder, rayRaiseOp_apply, Fin.sum_univ_three,
      transitionPlus_apply, multiRaiseWeight, Pi.single_apply]
    norm_num
  · simp only [u2RallisLadder, krRayLadder, rayLowerOp_apply, Fin.sum_univ_three,
      transitionMinus_apply, multiRaiseWeight, Pi.single_apply]
    norm_num

/-- Weight grading and Rallis cutoff submodule invariance of the Rallis-wall ladder
$\mathcal{L}^{(2)}$ on $U(2, 2)$. -/
theorem u2RallisLadder_invariance : u2RallisLadder.weightGrading = ![0, 1, 2] ∧
      ∀ v ∈ lowerCutoffSubmodule ℂ 3 1, u2RallisLadder.raiseOp v ∈ lowerCutoffSubmodule ℂ 3 1 := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp [u2RallisLadder, krRayLadder, weightDegree]
    · simp [u2RallisLadder, krRayLadder, weightDegree]
    · simp [u2RallisLadder, krRayLadder, weightDegree]
  · have hinv : ∀ v ∈ lowerCutoffSubmodule ℂ 3 ((0 : Fin 3).1 + 1),
        rayRaiseOp ℂ (fun k : Fin 3 ↦ transitionPlus 2 0 0
          (multiRaiseWeight ![0, 0] ⟨1, by decide⟩ k.1) ⟨1, by decide⟩) v ∈
          lowerCutoffSubmodule ℂ 3 ((0 : Fin 3).1 + 1) := by
      rw [lowerCutoff_invariant_iff _ (k := (0 : Fin 3)) (by decide)]
      simp [transitionPlus, multiRaiseWeight]
    exact hinv

/-- Non-scalar rational off-diagonal matrix-element and grading evaluations for the generic
ladder $\mathcal{L}^{(3)}$ on $U(3, 3)$ at $s = 1 / 4$, $\ell = 1$, starting from $(4, 2, -1)$. -/
theorem u3GenericLadder_eval : u3GenericLadder.raiseOp (Pi.single 0 1) 1 = (25 / 4 : ℂ) ∧
      u3GenericLadder.lowerOp (Pi.single 1 1) 0 = (-15 / 4 : ℂ) ∧
      u3GenericLadder.weightGrading = ![5, 6, 7, 8] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [u3GenericLadder, krRayLadder, rayRaiseOp_apply, Fin.sum_univ_four,
      transitionPlus_apply, multiRaiseWeight, u3GroundSig, Pi.single_apply]
    norm_num
  · simp only [u3GenericLadder, krRayLadder, rayLowerOp_apply, Fin.sum_univ_four,
      transitionMinus_apply, multiRaiseWeight, u3GroundSig, Pi.single_apply]
    norm_num
  · ext i
    have hdeg : weightDegree u3GroundSig = 5 := by decide
    fin_cases i
    · simp [u3GenericLadder, krRayLadder, hdeg]
    · simp [u3GenericLadder, krRayLadder, hdeg]
    · simp [u3GenericLadder, krRayLadder, hdeg]
    · simp [u3GenericLadder, krRayLadder, hdeg]

/-- Closed ground evaluations of the Capelli eigenvalue polynomial, intertwining step ratio, and
$2 \times 2$ determinantal Fock monomial. -/
theorem ground_capelli_and_fock_eval : Polynomial.eval (2 : ℂ) (capelliPoly ℂ u2GroundSig) = 10 ∧
      intertwiningRatio 2 0 1 u2GroundSig 0 = (3 / 5 : ℂ) ∧
      MvPolynomial.eval (fun p : Fin 2 × Fin 2 ↦ Matrix.of ![![(3 : ℤ), 1], ![2, 3]] p.1 p.2)
        (detFockMonomial ℤ 2 2) = 49 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [capelliPoly_eval, Fin.prod_univ_two]
    simp [axialContent, u2GroundSig]
    norm_num
  · simp only [intertwiningRatio, transitionPlus_apply, u2GroundSig]
    norm_num
  · rw [detFockMonomial_eval, Matrix.det_fin_two]
    norm_num

end RepresentationTheory.RealReductive.PolynomialFockSection
