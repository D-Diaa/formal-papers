module

public import PaperLib.RingTheory.Groebner.MonomialSupport

/-!
# Leading Monomials, Monic Normalization, Linear Independence, and Leading Monomial Sets

Given a linear order on $\mathcal{M}^{\nu \times \ell}$ (`NCMonomial ν ℓ g`), every nonzero matrix
polynomial $p \in R^{\nu \times \ell}\langle x, x^* \rangle$ (`MatrixNCPoly R ν ℓ g`) over a
semiring $R$ possesses a unique greatest monomial support index $\mathrm{lm}(p)$
(`MatrixNCPoly.leadingMonomial`). This module develops leading monomials, extended leading
monomials valued in `WithBot (NCMonomial ν ℓ g)` (`MatrixNCPoly.leadingMonomialOpt`), leading
coefficients (`MatrixNCPoly.leadingCoeff`), monicity (`MatrixNCPoly.IsMonic`), leading terms
(`MatrixNCPoly.leadingTerm`), monic normalization over division rings
(`MatrixNCPoly.normalizeMonic`), scalar multiplication and leading-term cancellation laws, binary
and finite sum formulas, $R$-linear independence of families with pairwise distinct leading
monomials, and the leading and non-leading monomial sets (`MatrixNCPoly.leadingMonomialSet`,
`MatrixNCPoly.nonLeadingMonomialSet`) together with disjointness of any submodule from the span of
its non-leading monomials.

## Main declarations

- `PaperLib.MatrixNCPoly.leadingMonomial`, `PaperLib.MatrixNCPoly.leadingMonomialOpt`,
  `PaperLib.MatrixNCPoly.leadingCoeff`, `PaperLib.MatrixNCPoly.IsMonic`,
  `PaperLib.MatrixNCPoly.leadingTerm`, `PaperLib.MatrixNCPoly.normalizeMonic`: leading monomial
  $\mathrm{lm}(p)$, extended leading monomial $\widehat{\mathrm{lm}}(p)$, leading coefficient
  $\mathrm{lc}(p)$, monicity, leading term $\mathrm{lt}(p)$, and monic normalization
  $\mathrm{lc}(p)^{-1} p$.
- `PaperLib.MatrixNCPoly.leadingMonomial_eq_iff`, `PaperLib.MatrixNCPoly.leadingMonomialOpt_eq_coe`,
  `PaperLib.MatrixNCPoly.leadingMonomial_toMatrixPoly`,
  `PaperLib.MatrixNCPoly.leadingCoeff_toMatrixPoly`, `PaperLib.MatrixNCPoly.isMonic_toMatrixPoly`:
  support bounds, extended leading monomials, monomial evaluations, and nontrivial positive and
  negative monicity witnesses.
- `PaperLib.MatrixNCPoly.smul_ne_zero_of_ne_zero`, `PaperLib.MatrixNCPoly.leadingMonomial_smul`,
  `PaperLib.MatrixNCPoly.leadingCoeff_smul`, `PaperLib.MatrixNCPoly.monomialSupport_leadingTerm`,
  `PaperLib.MatrixNCPoly.leadingMonomial_leadingTerm`,
  `PaperLib.MatrixNCPoly.leadingCoeff_leadingTerm`, `PaperLib.MatrixNCPoly.isMonic_normalizeMonic`,
  `PaperLib.MatrixNCPoly.lt_leadingMonomial_of_mem_support_sub_of_leadingCoeff_eq`,
  `PaperLib.MatrixNCPoly.leadingMonomial_sub_lt_of_leadingMonomial_eq_of_leadingCoeff_eq`,
  `PaperLib.MatrixNCPoly.leadingMonomial_sub_leadingTerm_lt`,
  `PaperLib.MatrixNCPoly.leadingMonomial_sub_lt_of_isMonic`,
  `PaperLib.MatrixNCPoly.leadingMonomial_add_of_lt`, `PaperLib.MatrixNCPoly.leadingCoeff_add_of_lt`:
  scalar operations, leading-term cancellation, and binary sums.
- `PaperLib.MatrixNCPoly.sum_ne_zero_of_lt_leadingMonomial`,
  `PaperLib.MatrixNCPoly.leadingMonomial_sum_eq_of_lt_leadingMonomial`,
  `PaperLib.MatrixNCPoly.leadingCoeff_sum_eq_of_lt_leadingMonomial`,
  `PaperLib.MatrixNCPoly.sum_ne_zero_of_pairwise_ne_leadingMonomial`,
  `PaperLib.MatrixNCPoly.leadingMonomial_sum_eq_sup'_of_pairwise_ne_leadingMonomial`,
  `PaperLib.MatrixNCPoly.linearIndependent_of_injective_leadingMonomial`,
  `PaperLib.MatrixNCPoly.linearIndependent_of_strictMono_leadingMonomial`: finite sums and linear
  independence of families with distinct leading monomials.
- `PaperLib.MatrixNCPoly.leadingMonomialSet`, `PaperLib.MatrixNCPoly.nonLeadingMonomialSet`,
  `PaperLib.MatrixNCPoly.mem_leadingMonomialSet_submodule_iff_exists_isMonic`,
  `PaperLib.MatrixNCPoly.leadingMonomialSet_span_toMatrixPoly`,
  `PaperLib.MatrixNCPoly.disjoint_span_nonLeadingMonomialSet`: leading and non-leading monomial
  sets, lattice properties, monic subspace characterization, monomial span recovery, and
  disjointness of $W$ from $\mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$.
-/

public section

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

namespace MatrixNCPoly

section SmulNeZero

variable {R : Type*} [Semiring R] [NoZeroDivisors R] {ν ℓ g : ℕ}

/-- Over a semiring $R$ without zero divisors, left scalar multiplication of a nonzero matrix
polynomial by a nonzero scalar yields a nonzero matrix polynomial. -/
lemma smul_ne_zero_of_ne_zero {c : R} (hc : c ≠ 0) {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    c • p ≠ 0 := by
  rw [← monomialSupport_nonempty_iff, monomialSupport_smul_of_ne_zero hc]
  exact monomialSupport_nonempty_iff.mpr hp

end SmulNeZero

section LeadingMonomialSemiring

variable {R : Type*} [Semiring R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

/-- The leading monomial $\mathrm{lm}(p) := \max(\mathrm{supp}_{\mathcal{M}}(p)) \in
\mathcal{M}^{\nu \times \ell}$ of a nonzero matrix polynomial
$p \in R^{\nu \times \ell}\langle x, x^* \rangle$. -/
def leadingMonomial (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) : NCMonomial ν ℓ g :=
  p.monomialSupport.max' (monomialSupport_nonempty_iff.mpr hp)

/-- Definitional unfolding of `MatrixNCPoly.leadingMonomial` as the maximum of
`p.monomialSupport`. -/
lemma leadingMonomial_def (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.leadingMonomial hp = p.monomialSupport.max' (monomialSupport_nonempty_iff.mpr hp) := by rfl

/-- The extended leading monomial $\widehat{\mathrm{lm}}(p) :=
\sup(\mathrm{supp}_{\mathcal{M}}(p))$ valued in `WithBot (NCMonomial ν ℓ g)`, equal to `⊥` when
$p = 0$. -/
def leadingMonomialOpt (p : MatrixNCPoly R ν ℓ g) : WithBot (NCMonomial ν ℓ g) :=
  p.monomialSupport.max

/-- Definitional unfolding of `MatrixNCPoly.leadingMonomialOpt` as `p.monomialSupport.max`. -/
lemma leadingMonomialOpt_def (p : MatrixNCPoly R ν ℓ g) :
    p.leadingMonomialOpt = p.monomialSupport.max := by rfl

/-- The leading coefficient $\mathrm{lc}(p) := p_{\mathrm{lm}(p)} \in R$ of a nonzero matrix
polynomial $p \in R^{\nu \times \ell}\langle x, x^* \rangle$. -/
def leadingCoeff (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) : R :=
  (p (p.leadingMonomial hp).row (p.leadingMonomial hp).col).coeff (p.leadingMonomial hp).word

/-- Definitional unfolding of `MatrixNCPoly.leadingCoeff` in terms of entry word coefficients. -/
lemma leadingCoeff_def (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.leadingCoeff hp =
      (p (p.leadingMonomial hp).row (p.leadingMonomial hp).col).coeff
        (p.leadingMonomial hp).word := by rfl

/-- `p.leadingCoeff hp` equals `p.monomialCoeff (p.leadingMonomial hp)`. -/
lemma leadingCoeff_eq_monomialCoeff (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.leadingCoeff hp = p.monomialCoeff (p.leadingMonomial hp) :=
  (p.monomialCoeff_apply (p.leadingMonomial hp)).symm

/-- A matrix polynomial $p \in R^{\nu \times \ell}\langle x, x^* \rangle$ is monic if $p \neq 0$
and $\mathrm{lc}(p) = 1$. -/
def IsMonic (p : MatrixNCPoly R ν ℓ g) : Prop :=
  ∃ hp : p ≠ 0, p.leadingCoeff hp = 1

/-- Definitional unfolding of `MatrixNCPoly.IsMonic`. -/
lemma isMonic_def (p : MatrixNCPoly R ν ℓ g) :
    p.IsMonic = ∃ hp : p ≠ 0, p.leadingCoeff hp = 1 := by rfl

/-- Logical characterization of `MatrixNCPoly.IsMonic`. -/
@[grind =] lemma isMonic_iff {p : MatrixNCPoly R ν ℓ g} :
    p.IsMonic ↔ ∃ hp : p ≠ 0, p.leadingCoeff hp = 1 := Iff.rfl

/-- Every monic matrix polynomial is nonzero. -/
lemma IsMonic.ne_zero {p : MatrixNCPoly R ν ℓ g} (hp : p.IsMonic) : p ≠ 0 := hp.1

/-- The leading coefficient of a monic matrix polynomial is $1$. -/
lemma IsMonic.leadingCoeff_eq_one {p : MatrixNCPoly R ν ℓ g} (hp : p.IsMonic) :
    p.leadingCoeff hp.ne_zero = 1 := hp.2

/-- The leading term $\mathrm{lt}(p) := \mathrm{lc}(p) \, \iota_R(\mathrm{lm}(p))$ of a nonzero
matrix polynomial $p \in R^{\nu \times \ell}\langle x, x^* \rangle$. -/
noncomputable def leadingTerm (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) : MatrixNCPoly R ν ℓ g :=
  p.leadingCoeff hp • (p.leadingMonomial hp).toMatrixPoly R

/-- Definitional unfolding of `MatrixNCPoly.leadingTerm`. -/
lemma leadingTerm_def (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.leadingTerm hp = p.leadingCoeff hp • (p.leadingMonomial hp).toMatrixPoly R := by rfl

/-- The leading monomial of a nonzero matrix polynomial belongs to `p.monomialSupport`. -/
lemma leadingMonomial_mem_support (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.leadingMonomial hp ∈ p.monomialSupport :=
  Finset.max'_mem _ _

/-- The word component of `p.leadingMonomial hp` belongs to the word support `p.support`. -/
lemma leadingMonomial_word_mem_support (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    (p.leadingMonomial hp).word ∈ p.support := by
  rw [← image_word_monomialSupport]
  exact Finset.mem_image_of_mem _ (p.leadingMonomial_mem_support hp)

/-- The leading coefficient of a nonzero matrix polynomial is nonzero. -/
lemma leadingCoeff_ne_zero (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.leadingCoeff hp ≠ 0 :=
  mem_monomialSupport_iff.mp (p.leadingMonomial_mem_support hp)

/-- Every monomial in `p.monomialSupport` is at most `p.leadingMonomial hp`. -/
lemma le_leadingMonomial_of_mem_support {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0)
    {m : NCMonomial ν ℓ g} (hm : m ∈ p.monomialSupport) :
    m ≤ p.leadingMonomial hp :=
  Finset.le_max' _ _ hm

/-- Every monomial in `p.monomialSupport` distinct from `p.leadingMonomial hp` is strictly less
than `p.leadingMonomial hp`. -/
lemma lt_leadingMonomial_of_mem_support_of_ne {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0)
    {m : NCMonomial ν ℓ g} (hm : m ∈ p.monomialSupport) (hne : m ≠ p.leadingMonomial hp) :
    m < p.leadingMonomial hp :=
  lt_of_le_of_ne (le_leadingMonomial_of_mem_support hp hm) hne

/-- Every monomial index strictly greater than `p.leadingMonomial hp` has zero coefficient in
$p$. -/
lemma monomialCoeff_eq_zero_of_leadingMonomial_lt {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0)
    {m : NCMonomial ν ℓ g} (hlt : p.leadingMonomial hp < m) :
    p.monomialCoeff m = 0 := by
  by_contra hm
  exact not_le_of_gt hlt
    (le_leadingMonomial_of_mem_support hp (mem_monomialSupport_iff_monomialCoeff.mpr hm))

/-- Characterization of the leading monomial: `p.leadingMonomial hp = m` if and only if
$m \in \mathrm{supp}_{\mathcal{M}}(p)$ and $m' \le m$ for all
$m' \in \mathrm{supp}_{\mathcal{M}}(p)$. -/
lemma leadingMonomial_eq_iff {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) {m : NCMonomial ν ℓ g} :
    p.leadingMonomial hp = m ↔
      m ∈ p.monomialSupport ∧ ∀ m' ∈ p.monomialSupport, m' ≤ m :=
  ⟨by rintro rfl; exact ⟨p.leadingMonomial_mem_support hp,
      fun m' hm' ↦ le_leadingMonomial_of_mem_support hp hm'⟩,
    fun ⟨hm, hmax⟩ ↦ le_antisymm (Finset.max'_le _ _ _ hmax)
      (le_leadingMonomial_of_mem_support hp hm)⟩

/-- For $p \neq 0$, `p.leadingMonomialOpt` equals the coercion of `p.leadingMonomial hp`. -/
lemma leadingMonomialOpt_eq_coe (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.leadingMonomialOpt = p.leadingMonomial hp :=
  le_antisymm
    (Finset.sup_le fun _ hm ↦ WithBot.coe_le_coe.mpr (le_leadingMonomial_of_mem_support hp hm))
    (Finset.le_max (p.leadingMonomial_mem_support hp))

/-- The extended leading monomial of $0$ is `⊥`. -/
@[simp, grind =] lemma leadingMonomialOpt_zero :
    (0 : MatrixNCPoly R ν ℓ g).leadingMonomialOpt = ⊥ := by
  rw [leadingMonomialOpt_def, monomialSupport_zero, Finset.max_empty]

/-- `p.leadingMonomialOpt = ⊥` if and only if $p = 0$. -/
@[simp, grind =] lemma leadingMonomialOpt_eq_bot_iff {p : MatrixNCPoly R ν ℓ g} :
    p.leadingMonomialOpt = ⊥ ↔ p = 0 := by
  rw [leadingMonomialOpt_def, Finset.max_eq_bot, monomialSupport_eq_empty_iff]

variable (R) in
/-- Over a nontrivial semiring $R$, the leading monomial of $\iota_R(m)$ is $m$. -/
@[simp, grind =] lemma leadingMonomial_toMatrixPoly [Nontrivial R] (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).leadingMonomial (m.toMatrixPoly_ne_zero R) = m := by
  rw [leadingMonomial_eq_iff, monomialSupport_toMatrixPoly]; simp

variable (R) in
/-- Over a nontrivial semiring $R$, the leading coefficient of $\iota_R(m)$ is $1$. -/
@[simp, grind =] lemma leadingCoeff_toMatrixPoly [Nontrivial R] (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).leadingCoeff (m.toMatrixPoly_ne_zero R) = 1 := by
  rw [leadingCoeff_eq_monomialCoeff, leadingMonomial_toMatrixPoly, monomialCoeff_toMatrixPoly_self]

variable (R) in
/-- Over a nontrivial semiring $R$, every basis matrix monomial $\iota_R(m)$ is monic. -/
lemma isMonic_toMatrixPoly [Nontrivial R] (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).IsMonic :=
  ⟨m.toMatrixPoly_ne_zero R, leadingCoeff_toMatrixPoly R m⟩

variable (R ν ℓ g) in
/-- Over a nontrivial semiring $R$, when $\nu, \ell \ge 1$, there exists a monic matrix polynomial
in $R^{\nu \times \ell}\langle x, x^* \rangle$. -/
lemma exists_isMonic [Nontrivial R] [NeZero ν] [NeZero ℓ] :
    ∃ p : MatrixNCPoly R ν ℓ g, p.IsMonic :=
  ⟨(⟨0, 0, 1⟩ : NCMonomial ν ℓ g).toMatrixPoly R, isMonic_toMatrixPoly R ⟨0, 0, 1⟩⟩

/-- Over any semiring $R$, the zero matrix polynomial is not monic. -/
lemma not_isMonic_zero : ¬ (0 : MatrixNCPoly R ν ℓ g).IsMonic :=
  fun ⟨hp, _⟩ ↦ hp rfl

/-- Over a semiring without zero divisors, left scalar multiplication by a nonzero scalar $c$
preserves the leading monomial. -/
@[simp, grind =] lemma leadingMonomial_smul [NoZeroDivisors R] {c : R} (hc : c ≠ 0)
    {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (c • p).leadingMonomial (smul_ne_zero_of_ne_zero hc hp) = p.leadingMonomial hp := by
  simp only [leadingMonomial_def, monomialSupport_smul_of_ne_zero hc]

/-- Over a semiring without zero divisors, left scalar multiplication by a nonzero scalar $c$
multiplies the leading coefficient on the left by $c$. -/
@[simp, grind =] lemma leadingCoeff_smul [NoZeroDivisors R] {c : R} (hc : c ≠ 0)
    {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (c • p).leadingCoeff (smul_ne_zero_of_ne_zero hc hp) = c * p.leadingCoeff hp := by
  rw [leadingCoeff_eq_monomialCoeff, leadingMonomial_smul hc hp, monomialCoeff_smul,
    ← leadingCoeff_eq_monomialCoeff]

/-- Over any semiring $R$, $\mathrm{supp}_{\mathcal{M}}(\mathrm{lt}(p)) = \{\mathrm{lm}(p)\}$. -/
@[simp, grind =] lemma monomialSupport_leadingTerm (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    (p.leadingTerm hp).monomialSupport = {p.leadingMonomial hp} := by
  ext m
  rw [mem_monomialSupport_iff_monomialCoeff, leadingTerm_def, monomialCoeff_smul,
    monomialCoeff_toMatrixPoly, Finset.mem_singleton]
  by_cases h : p.leadingMonomial hp = m
  · subst h; simp [p.leadingCoeff_ne_zero hp]
  · simp [h, Ne.symm h]

/-- Over any semiring $R$, the leading term of a nonzero matrix polynomial is nonzero. -/
lemma leadingTerm_ne_zero (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.leadingTerm hp ≠ 0 := by
  rw [← monomialSupport_nonempty_iff, monomialSupport_leadingTerm]
  exact Finset.singleton_nonempty _

/-- Over any semiring $R$, $\mathrm{lm}(\mathrm{lt}(p)) = \mathrm{lm}(p)$. -/
@[simp, grind =] lemma leadingMonomial_leadingTerm (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    (p.leadingTerm hp).leadingMonomial (p.leadingTerm_ne_zero hp) = p.leadingMonomial hp := by
  rw [leadingMonomial_eq_iff, monomialSupport_leadingTerm]; simp

/-- Over any semiring $R$, $\mathrm{lc}(\mathrm{lt}(p)) = \mathrm{lc}(p)$. -/
@[simp, grind =] lemma leadingCoeff_leadingTerm (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    (p.leadingTerm hp).leadingCoeff (p.leadingTerm_ne_zero hp) = p.leadingCoeff hp := by
  rw [leadingCoeff_eq_monomialCoeff, leadingMonomial_leadingTerm, leadingTerm_def,
    monomialCoeff_smul, monomialCoeff_toMatrixPoly_self, mul_one]

/-- For all matrix polynomials $p, q$,
$\widehat{\mathrm{lm}}(p + q) \le \max(\widehat{\mathrm{lm}}(p), \widehat{\mathrm{lm}}(q))$. -/
lemma leadingMonomialOpt_add_le (p q : MatrixNCPoly R ν ℓ g) :
    (p + q).leadingMonomialOpt ≤ max p.leadingMonomialOpt q.leadingMonomialOpt := by
  rw [leadingMonomialOpt_def, leadingMonomialOpt_def, leadingMonomialOpt_def, Finset.max,
    Finset.max, Finset.max, ← Finset.sup_union]
  exact Finset.sup_mono (monomialSupport_add_subset p q)

/-- If $p, q, p + q \neq 0$, then $\mathrm{lm}(p + q) \le \max(\mathrm{lm}(p), \mathrm{lm}(q))$. -/
lemma leadingMonomial_add_le {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : p + q ≠ 0) :
    (p + q).leadingMonomial hpq ≤ max (p.leadingMonomial hp) (q.leadingMonomial hq) := by
  have h := leadingMonomialOpt_add_le p q
  rwa [leadingMonomialOpt_eq_coe (p + q) hpq, leadingMonomialOpt_eq_coe p hp,
    leadingMonomialOpt_eq_coe q hq, ← WithBot.coe_max, WithBot.coe_le_coe] at h

/-- If $\mathrm{lm}(q) < \mathrm{lm}(p)$, then $p + q \neq 0$. -/
lemma add_ne_zero_of_leadingMonomial_lt {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlt : q.leadingMonomial hq < p.leadingMonomial hp) :
    p + q ≠ 0 := by
  intro h0
  have hcoeff : (p + q).monomialCoeff (p.leadingMonomial hp) = 0 := by
    rw [h0, monomialCoeff_zero]
  rw [monomialCoeff_add, q.monomialCoeff_eq_zero_of_leadingMonomial_lt hq hlt, add_zero,
    ← leadingCoeff_eq_monomialCoeff] at hcoeff
  exact p.leadingCoeff_ne_zero hp hcoeff

/-- If $\mathrm{lm}(q) < \mathrm{lm}(p)$, then $\mathrm{lm}(p + q) = \mathrm{lm}(p)$. -/
lemma leadingMonomial_add_of_lt {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlt : q.leadingMonomial hq < p.leadingMonomial hp) :
    (p + q).leadingMonomial (add_ne_zero_of_leadingMonomial_lt hp hq hlt) =
      p.leadingMonomial hp := by
  have hpq := add_ne_zero_of_leadingMonomial_lt hp hq hlt
  refine le_antisymm ((leadingMonomial_add_le hp hq hpq).trans (max_eq_left hlt.le).le) ?_
  apply le_leadingMonomial_of_mem_support hpq
  rw [mem_monomialSupport_iff_monomialCoeff, monomialCoeff_add,
    q.monomialCoeff_eq_zero_of_leadingMonomial_lt hq hlt, add_zero,
    ← leadingCoeff_eq_monomialCoeff]
  exact p.leadingCoeff_ne_zero hp

/-- If $\mathrm{lm}(q) < \mathrm{lm}(p)$, then $\mathrm{lc}(p + q) = \mathrm{lc}(p)$. -/
lemma leadingCoeff_add_of_lt {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlt : q.leadingMonomial hq < p.leadingMonomial hp) :
    (p + q).leadingCoeff (add_ne_zero_of_leadingMonomial_lt hp hq hlt) =
      p.leadingCoeff hp := by
  rw [leadingCoeff_eq_monomialCoeff, leadingMonomial_add_of_lt hp hq hlt, monomialCoeff_add,
    q.monomialCoeff_eq_zero_of_leadingMonomial_lt hq hlt, add_zero,
    ← leadingCoeff_eq_monomialCoeff]

/-- If $\mathrm{lm}(p) < \mathrm{lm}(q)$, then $p + q \neq 0$. -/
lemma add_ne_zero_of_leadingMonomial_lt' {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlt : p.leadingMonomial hp < q.leadingMonomial hq) :
    p + q ≠ 0 := by
  rw [add_comm]
  exact add_ne_zero_of_leadingMonomial_lt hq hp hlt

/-- If $\mathrm{lm}(p) < \mathrm{lm}(q)$, then $\mathrm{lm}(p + q) = \mathrm{lm}(q)$. -/
lemma leadingMonomial_add_of_lt' {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlt : p.leadingMonomial hp < q.leadingMonomial hq) :
    (p + q).leadingMonomial (add_ne_zero_of_leadingMonomial_lt' hp hq hlt) =
      q.leadingMonomial hq := by
  have hcomm : p + q = q + p := add_comm p q
  simp_rw [hcomm]
  exact leadingMonomial_add_of_lt hq hp hlt

/-- If $\mathrm{lm}(p) < \mathrm{lm}(q)$, then $\mathrm{lc}(p + q) = \mathrm{lc}(q)$. -/
lemma leadingCoeff_add_of_lt' {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlt : p.leadingMonomial hp < q.leadingMonomial hq) :
    (p + q).leadingCoeff (add_ne_zero_of_leadingMonomial_lt' hp hq hlt) =
      q.leadingCoeff hq := by
  rw [leadingCoeff_eq_monomialCoeff, leadingMonomial_add_of_lt' hp hq hlt, monomialCoeff_add,
    p.monomialCoeff_eq_zero_of_leadingMonomial_lt hp hlt, zero_add,
    ← leadingCoeff_eq_monomialCoeff]

/-- If every summand $p_i$ ($i \in s$) is nonzero with $\mathrm{lm}(p_i) < m$, then every monomial
in $\mathrm{supp}_{\mathcal{M}}(\sum_{i \in s} p_i)$ satisfies $m' < m$. -/
lemma lt_of_mem_monomialSupport_sum {ι : Type*} {s : Finset ι} {p : ι → MatrixNCPoly R ν ℓ g}
    (hp : ∀ i ∈ s, p i ≠ 0) {m : NCMonomial ν ℓ g}
    (hlt : ∀ (i : ι) (hi : i ∈ s), (p i).leadingMonomial (hp i hi) < m)
    {m' : NCMonomial ν ℓ g} (hm' : m' ∈ (∑ i ∈ s, p i).monomialSupport) :
    m' < m := by
  classical
  rcases Finset.mem_biUnion.mp (monomialSupport_sum_subset s p hm') with ⟨i, his, hmi⟩
  exact (le_leadingMonomial_of_mem_support (hp i his) hmi).trans_lt (hlt i his)

private lemma lt_leadingMonomial_sum_erase {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {p : ι → MatrixNCPoly R ν ℓ g} (hp : ∀ i ∈ s, p i ≠ 0) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hlt : ∀ (i : ι) (hi : i ∈ s), i ≠ i₀ →
      (p i).leadingMonomial (hp i hi) < (p i₀).leadingMonomial (hp i₀ hi₀))
    (herase : ∑ i ∈ s.erase i₀, p i ≠ 0) :
    (∑ i ∈ s.erase i₀, p i).leadingMonomial herase < (p i₀).leadingMonomial (hp i₀ hi₀) :=
  lt_of_mem_monomialSupport_sum
    (fun i hi ↦ hp i (Finset.mem_of_mem_erase hi))
    (fun i hi ↦ hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
    ((∑ i ∈ s.erase i₀, p i).leadingMonomial_mem_support herase)

/-- If $p_i \neq 0$ for all $i \in s$ and $i_0 \in s$ satisfies
$\mathrm{lm}(p_i) < \mathrm{lm}(p_{i_0})$ for all $i \in s \setminus \{i_0\}$, then
$\sum_{i \in s} p_i \neq 0$. -/
theorem sum_ne_zero_of_lt_leadingMonomial {ι : Type*} {s : Finset ι}
    {p : ι → MatrixNCPoly R ν ℓ g} (hp : ∀ i ∈ s, p i ≠ 0) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hlt : ∀ (i : ι) (hi : i ∈ s), i ≠ i₀ →
      (p i).leadingMonomial (hp i hi) < (p i₀).leadingMonomial (hp i₀ hi₀)) :
    ∑ i ∈ s, p i ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase s p hi₀]
  by_cases herase : ∑ i ∈ s.erase i₀, p i = 0
  · rw [herase, add_zero]; exact hp i₀ hi₀
  · exact add_ne_zero_of_leadingMonomial_lt (hp i₀ hi₀) herase
      (lt_leadingMonomial_sum_erase hp hi₀ hlt herase)

/-- If $p_i \neq 0$ for all $i \in s$ and $i_0 \in s$ satisfies
$\mathrm{lm}(p_i) < \mathrm{lm}(p_{i_0})$ for all $i \in s \setminus \{i_0\}$, then
$\mathrm{lm}(\sum_{i \in s} p_i) = \mathrm{lm}(p_{i_0})$. -/
theorem leadingMonomial_sum_eq_of_lt_leadingMonomial {ι : Type*} {s : Finset ι}
    {p : ι → MatrixNCPoly R ν ℓ g} (hp : ∀ i ∈ s, p i ≠ 0) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hlt : ∀ (i : ι) (hi : i ∈ s), i ≠ i₀ →
      (p i).leadingMonomial (hp i hi) < (p i₀).leadingMonomial (hp i₀ hi₀)) :
    (∑ i ∈ s, p i).leadingMonomial (sum_ne_zero_of_lt_leadingMonomial hp hi₀ hlt) =
      (p i₀).leadingMonomial (hp i₀ hi₀) := by
  classical
  have hsum : ∑ i ∈ s, p i = p i₀ + ∑ i ∈ s.erase i₀, p i :=
    (Finset.add_sum_erase s p hi₀).symm
  by_cases herase : ∑ i ∈ s.erase i₀, p i = 0
  · have hsum0 : ∑ i ∈ s, p i = p i₀ := by rw [hsum, herase, add_zero]
    simp_rw [hsum0]
  · simp_rw [hsum]
    exact leadingMonomial_add_of_lt (hp i₀ hi₀) herase
      (lt_leadingMonomial_sum_erase hp hi₀ hlt herase)

/-- If $p_i \neq 0$ for all $i \in s$ and $i_0 \in s$ satisfies
$\mathrm{lm}(p_i) < \mathrm{lm}(p_{i_0})$ for all $i \in s \setminus \{i_0\}$, then
$\mathrm{lc}(\sum_{i \in s} p_i) = \mathrm{lc}(p_{i_0})$. -/
theorem leadingCoeff_sum_eq_of_lt_leadingMonomial {ι : Type*} {s : Finset ι}
    {p : ι → MatrixNCPoly R ν ℓ g} (hp : ∀ i ∈ s, p i ≠ 0) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hlt : ∀ (i : ι) (hi : i ∈ s), i ≠ i₀ →
      (p i).leadingMonomial (hp i hi) < (p i₀).leadingMonomial (hp i₀ hi₀)) :
    (∑ i ∈ s, p i).leadingCoeff (sum_ne_zero_of_lt_leadingMonomial hp hi₀ hlt) =
      (p i₀).leadingCoeff (hp i₀ hi₀) := by
  rw [leadingCoeff_eq_monomialCoeff, leadingMonomial_sum_eq_of_lt_leadingMonomial hp hi₀ hlt,
    monomialCoeff_sum, Finset.sum_eq_single i₀]
  · rw [← leadingCoeff_eq_monomialCoeff]
  · intro i his hne
    exact (p i).monomialCoeff_eq_zero_of_leadingMonomial_lt (hp i his) (hlt i his hne)
  · exact fun h ↦ (h hi₀).elim

/-- For a nonempty finite index set $s$ of nonzero matrix polynomials with pairwise distinct
leading monomials, $\sum_{i \in s} p_i \neq 0$. -/
theorem sum_ne_zero_of_pairwise_ne_leadingMonomial {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p : ι → MatrixNCPoly R ν ℓ g} (hp : ∀ i ∈ s, p i ≠ 0)
    (hdist : ∀ (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s), i ≠ j →
      (p i).leadingMonomial (hp i hi) ≠ (p j).leadingMonomial (hp j hj)) :
    ∑ i ∈ s, p i ≠ 0 := by
  have hattach : s.attach.Nonempty := Finset.attach_nonempty_iff.mpr hs
  obtain ⟨⟨i₀, hi₀⟩, _, hmax⟩ :=
    Finset.exists_max_image s.attach
      (fun x : {i // i ∈ s} ↦ (p x.1).leadingMonomial (hp x.1 x.2)) hattach
  refine sum_ne_zero_of_lt_leadingMonomial hp hi₀ fun i hi hne ↦ ?_
  exact lt_of_le_of_ne (hmax ⟨i, hi⟩ (Finset.mem_attach _ _)) (hdist i hi i₀ hi₀ hne)

/-- For a nonempty finite index set $s$ of nonzero matrix polynomials with pairwise distinct
leading monomials, $\mathrm{lm}(\sum_{i \in s} p_i) = \max_{i \in s} \mathrm{lm}(p_i)$. -/
theorem leadingMonomial_sum_eq_sup'_of_pairwise_ne_leadingMonomial {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {p : ι → MatrixNCPoly R ν ℓ g} (hp : ∀ i ∈ s, p i ≠ 0)
    (hdist : ∀ (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s), i ≠ j →
      (p i).leadingMonomial (hp i hi) ≠ (p j).leadingMonomial (hp j hj)) :
    (∑ i ∈ s, p i).leadingMonomial
      (sum_ne_zero_of_pairwise_ne_leadingMonomial hs hp hdist) =
      s.attach.sup' (Finset.attach_nonempty_iff.mpr hs)
        (fun x ↦ (p x.1).leadingMonomial (hp x.1 x.2)) := by
  have hattach : s.attach.Nonempty := Finset.attach_nonempty_iff.mpr hs
  obtain ⟨⟨i₀, hi₀⟩, _, hmax⟩ :=
    Finset.exists_mem_eq_sup' hattach (fun x ↦ (p x.1).leadingMonomial (hp x.1 x.2))
  rw [hmax]
  refine leadingMonomial_sum_eq_of_lt_leadingMonomial hp hi₀ fun i hi hne ↦ ?_
  have hle : (p i).leadingMonomial (hp i hi) ≤ (p i₀).leadingMonomial (hp i₀ hi₀) := by
    rw [← hmax]
    exact Finset.le_sup' (fun x : {j // j ∈ s} ↦ (p x.1).leadingMonomial (hp x.1 x.2))
      (Finset.mem_attach _ ⟨i, hi⟩)
  exact lt_of_le_of_ne hle (hdist i hi i₀ hi₀ hne)

/-- The leading monomial set $\mathrm{lm}(S) :=
\{m \in \mathcal{M}^{\nu \times \ell} \mid \exists p \in S \setminus \{0\},\ \mathrm{lm}(p) = m\}$
of a subset $S \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$. -/
def leadingMonomialSet (S : Set (MatrixNCPoly R ν ℓ g)) : Set (NCMonomial ν ℓ g) :=
  {m | ∃ p ∈ S, ∃ hp : p ≠ 0, p.leadingMonomial hp = m}

/-- Definitional unfolding of `MatrixNCPoly.leadingMonomialSet`. -/
lemma leadingMonomialSet_def (S : Set (MatrixNCPoly R ν ℓ g)) :
    leadingMonomialSet S = {m | ∃ p ∈ S, ∃ hp : p ≠ 0, p.leadingMonomial hp = m} := by rfl

/-- The non-leading monomial set $\mathrm{Nlm}(S) :=
\mathcal{M}^{\nu \times \ell} \setminus \mathrm{lm}(S)$ of a subset
$S \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$. -/
def nonLeadingMonomialSet (S : Set (MatrixNCPoly R ν ℓ g)) : Set (NCMonomial ν ℓ g) :=
  {m | m ∉ leadingMonomialSet S}

/-- Definitional unfolding of `MatrixNCPoly.nonLeadingMonomialSet`. -/
lemma nonLeadingMonomialSet_def (S : Set (MatrixNCPoly R ν ℓ g)) :
    nonLeadingMonomialSet S = {m | m ∉ leadingMonomialSet S} := by rfl

/-- Membership in `leadingMonomialSet S` holds if and only if $m = \mathrm{lm}(p)$ for some
nonzero $p \in S$. -/
@[grind =] lemma mem_leadingMonomialSet_iff {S : Set (MatrixNCPoly R ν ℓ g)}
    {m : NCMonomial ν ℓ g} :
    m ∈ leadingMonomialSet S ↔ ∃ p ∈ S, ∃ hp : p ≠ 0, p.leadingMonomial hp = m := Iff.rfl

/-- Membership in `nonLeadingMonomialSet S` holds if and only if $m \notin \mathrm{lm}(S)$. -/
@[simp, grind =] lemma mem_nonLeadingMonomialSet_iff {S : Set (MatrixNCPoly R ν ℓ g)}
    {m : NCMonomial ν ℓ g} :
    m ∈ nonLeadingMonomialSet S ↔ m ∉ leadingMonomialSet S := Iff.rfl

/-- `nonLeadingMonomialSet S` equals the complement `(leadingMonomialSet S)ᶜ`. -/
lemma nonLeadingMonomialSet_eq_compl (S : Set (MatrixNCPoly R ν ℓ g)) :
    nonLeadingMonomialSet S = (leadingMonomialSet S)ᶜ := by rfl

/-- If $p \in S$ and $p \neq 0$, then $\mathrm{lm}(p) \in \mathrm{lm}(S)$. -/
lemma leadingMonomial_mem_leadingMonomialSet {S : Set (MatrixNCPoly R ν ℓ g)}
    {p : MatrixNCPoly R ν ℓ g} (hpS : p ∈ S) (hp : p ≠ 0) :
    p.leadingMonomial hp ∈ leadingMonomialSet S :=
  ⟨p, hpS, hp, rfl⟩

/-- $\mathrm{lm}(\emptyset) = \emptyset$. -/
@[simp, grind =] lemma leadingMonomialSet_empty :
    leadingMonomialSet (∅ : Set (MatrixNCPoly R ν ℓ g)) = ∅ := by
  ext m; simp [mem_leadingMonomialSet_iff]

/-- $\mathrm{lm}(\{0\}) = \emptyset$. -/
@[simp, grind =] lemma leadingMonomialSet_singleton_zero :
    leadingMonomialSet ({0} : Set (MatrixNCPoly R ν ℓ g)) = ∅ := by
  ext m; simp [mem_leadingMonomialSet_iff]

/-- The leading monomial set of the zero submodule `⊥` is empty. -/
lemma leadingMonomialSet_bot :
    leadingMonomialSet ((⊥ : Submodule R (MatrixNCPoly R ν ℓ g)) : Set (MatrixNCPoly R ν ℓ g)) =
      ∅ := by ext m; simp

/-- Over a nontrivial semiring $R$, $\mathrm{lm}(R^{\nu \times \ell}\langle x, x^* \rangle) =
\mathcal{M}^{\nu \times \ell}$. -/
@[simp, grind =] lemma leadingMonomialSet_univ [Nontrivial R] :
    leadingMonomialSet (Set.univ : Set (MatrixNCPoly R ν ℓ g)) = Set.univ := by
  ext m
  simp only [mem_leadingMonomialSet_iff, Set.mem_univ, true_and, iff_true]
  exact ⟨m.toMatrixPoly R, m.toMatrixPoly_ne_zero R, leadingMonomial_toMatrixPoly R m⟩

/-- Over a nontrivial semiring $R$, the leading monomial set of the top submodule `⊤` is
`Set.univ`. -/
lemma leadingMonomialSet_top [Nontrivial R] :
    leadingMonomialSet ((⊤ : Submodule R (MatrixNCPoly R ν ℓ g)) : Set (MatrixNCPoly R ν ℓ g)) =
      Set.univ :=
  leadingMonomialSet_univ

/-- `leadingMonomialSet` is monotone under set inclusion. -/
lemma leadingMonomialSet_mono {S₁ S₂ : Set (MatrixNCPoly R ν ℓ g)} (h : S₁ ⊆ S₂) :
    leadingMonomialSet S₁ ⊆ leadingMonomialSet S₂ :=
  fun _ ⟨p, hpS, hp, hlm⟩ ↦ ⟨p, h hpS, hp, hlm⟩

/-- `nonLeadingMonomialSet` is antitone under set inclusion. -/
lemma nonLeadingMonomialSet_antitone {S₁ S₂ : Set (MatrixNCPoly R ν ℓ g)} (h : S₁ ⊆ S₂) :
    nonLeadingMonomialSet S₂ ⊆ nonLeadingMonomialSet S₁ := by
  rw [nonLeadingMonomialSet_eq_compl, nonLeadingMonomialSet_eq_compl]
  exact Set.compl_subset_compl.mpr (leadingMonomialSet_mono h)

/-- `leadingMonomialSet` commutes with binary unions:
$\mathrm{lm}(S_1 \cup S_2) = \mathrm{lm}(S_1) \cup \mathrm{lm}(S_2)$. -/
@[simp, grind =] lemma leadingMonomialSet_union (S₁ S₂ : Set (MatrixNCPoly R ν ℓ g)) :
    leadingMonomialSet (S₁ ∪ S₂) = leadingMonomialSet S₁ ∪ leadingMonomialSet S₂ := by
  ext m
  simp only [mem_leadingMonomialSet_iff, Set.mem_union]
  exact ⟨fun ⟨p, hpU, hp, hlm⟩ ↦ hpU.imp (fun h₁ ↦ ⟨p, h₁, hp, hlm⟩) (fun h₂ ↦ ⟨p, h₂, hp, hlm⟩),
    fun h ↦ h.elim (fun ⟨p, h₁, hp, hlm⟩ ↦ ⟨p, Or.inl h₁, hp, hlm⟩)
      (fun ⟨p, h₂, hp, hlm⟩ ↦ ⟨p, Or.inr h₂, hp, hlm⟩)⟩

variable (R) in
/-- Over a nontrivial semiring $R$, $\mathrm{lm}(\mathrm{Span}_R(\iota_R(M))) = M$ for every
$M \subseteq \mathcal{M}^{\nu \times \ell}$. -/
@[simp, grind =] lemma leadingMonomialSet_span_toMatrixPoly [Nontrivial R]
    (M : Set (NCMonomial ν ℓ g)) :
    leadingMonomialSet
      ((Submodule.span R (MatrixMonomial.toMatrixPoly R '' M) :
        Submodule R (MatrixNCPoly R ν ℓ g)) : Set (MatrixNCPoly R ν ℓ g)) = M := by
  ext m
  simp only [mem_leadingMonomialSet_iff, SetLike.mem_coe]
  refine ⟨?_, fun hm ↦ ⟨m.toMatrixPoly R, Submodule.subset_span ⟨m, hm, rfl⟩,
    m.toMatrixPoly_ne_zero R, leadingMonomial_toMatrixPoly R m⟩⟩
  rintro ⟨p, hpM, hp, rfl⟩
  exact monomialSupport_subset_of_mem_span_toMatrixPoly hpM (p.leadingMonomial_mem_support hp)

/-- Over any semiring $R$, every $R$-submodule $W \subseteq R^{\nu \times \ell}\langle x, x^*
\rangle$ is disjoint from $\mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$, i.e.
$W \cap \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W))) = \{0\}$. -/
theorem disjoint_span_nonLeadingMonomialSet (W : Submodule R (MatrixNCPoly R ν ℓ g)) :
    Disjoint W
      (Submodule.span R
        (MatrixMonomial.toMatrixPoly R ''
          nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)))) := by
  rw [Submodule.disjoint_def]
  intro p hpW hpNlm
  by_contra hp
  exact monomialSupport_subset_of_mem_span_toMatrixPoly hpNlm (p.leadingMonomial_mem_support hp)
    (leadingMonomial_mem_leadingMonomialSet hpW hp)

end LeadingMonomialSemiring

section SemiringMonicWitnesses

/-- Non-vacuity witness for `MatrixNCPoly.IsMonic` over a nontrivial semiring $R$: the
off-diagonal basis monomial $E_{0, 1} \otimes x_0$ in
$R^{(\nu + 2) \times (\ell + 2)}\langle x, x^* \rangle$ with $g + 2$ generator pairs (specializing
at $\nu = \ell = g = 0$ to $\nu = \ell = g = 2$) is monic. -/
lemma isMonic_offDiag_x (R : Type*) [Semiring R] [Nontrivial R] {ν ℓ g : ℕ}
    [LinearOrder (NCMonomial (ν + 2) (ℓ + 2) (g + 2))] :
    ((⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial (ν + 2) (ℓ + 2) (g + 2)).toMatrixPoly R).IsMonic :=
  isMonic_toMatrixPoly R ⟨0, 1, FreeStarGen.wordX 0⟩

/-- Concrete non-vacuity witness over $\mathbb{Z}$: $E_{0, 1} \otimes x_0$ in
`MatrixNCPoly ℤ (ν + 2) (ℓ + 2) (g + 2)` (specializing at $\nu = \ell = g = 0$ to
`MatrixNCPoly ℤ 2 2 2`) is monic. -/
lemma isMonic_int_offDiag_x {ν ℓ g : ℕ} [LinearOrder (NCMonomial (ν + 2) (ℓ + 2) (g + 2))] :
    ((⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial (ν + 2) (ℓ + 2) (g + 2)).toMatrixPoly ℤ).IsMonic :=
  isMonic_offDiag_x ℤ

/-- Concrete non-vacuity witness over $\mathbb{Z}$: when $\nu, \ell \ge 1$, there exists a monic
matrix polynomial in `MatrixNCPoly ℤ ν ℓ g`. -/
lemma exists_int_isMonic {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)] [NeZero ν] [NeZero ℓ] :
    ∃ p : MatrixNCPoly ℤ ν ℓ g, p.IsMonic :=
  exists_isMonic ℤ ν ℓ g

end SemiringMonicWitnesses

section LeadingMonomialRing

variable {R : Type*} [Ring R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

variable (R) in
/-- Over any nontrivial ring $R$, $2 \iota_R(m)$ is not monic for any
$m \in \mathcal{M}^{\nu \times \ell}$. -/
lemma not_isMonic_two_smul_toMatrixPoly [Nontrivial R] (m : NCMonomial ν ℓ g) :
    ¬ ((2 : R) • m.toMatrixPoly R).IsMonic := by
  rintro ⟨hp2, hlc⟩
  have hsub : ((2 : R) • m.toMatrixPoly R).monomialSupport ⊆ {m} := by
    refine (monomialSupport_smul_subset (2 : R) (m.toMatrixPoly R)).trans ?_
    rw [monomialSupport_toMatrixPoly]
  have hlm : ((2 : R) • m.toMatrixPoly R).leadingMonomial hp2 = m :=
    Finset.mem_singleton.mp (hsub (leadingMonomial_mem_support _ hp2))
  rw [leadingCoeff_eq_monomialCoeff, hlm, monomialCoeff_smul, monomialCoeff_toMatrixPoly_self,
    mul_one] at hlc
  have h1 : (1 : R) + 1 = 1 + 0 := by rw [one_add_one_eq_two, hlc, add_zero]
  exact one_ne_zero (add_left_cancel h1)

/-- Over any ring $R$, negating a nonzero matrix polynomial preserves its leading monomial. -/
@[simp, grind =] lemma leadingMonomial_neg {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (-p).leadingMonomial (neg_ne_zero.mpr hp) = p.leadingMonomial hp := by
  simp only [leadingMonomial_def, monomialSupport_neg]

/-- Over any ring $R$, negating a nonzero matrix polynomial negates its leading coefficient. -/
@[simp, grind =] lemma leadingCoeff_neg {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (-p).leadingCoeff (neg_ne_zero.mpr hp) = -p.leadingCoeff hp := by
  rw [leadingCoeff_eq_monomialCoeff, leadingMonomial_neg hp, monomialCoeff_neg,
    ← leadingCoeff_eq_monomialCoeff]

/-- Over any ring $R$, if nonzero matrix polynomials $p$ and $q$ satisfy
$\mathrm{lm}(p) = \mathrm{lm}(q)$ and $\mathrm{lc}(p) = \mathrm{lc}(q)$, then
$\mathrm{lm}(p) \notin \mathrm{supp}_{\mathcal{M}}(p - q)$. -/
lemma leadingMonomial_notMem_support_sub_of_leadingCoeff_eq
    {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlm : p.leadingMonomial hp = q.leadingMonomial hq)
    (hlc : p.leadingCoeff hp = q.leadingCoeff hq) :
    p.leadingMonomial hp ∉ (p - q).monomialSupport := by
  rw [mem_monomialSupport_iff_monomialCoeff, monomialCoeff_sub, ← leadingCoeff_eq_monomialCoeff,
    hlc, hlm, ← leadingCoeff_eq_monomialCoeff, sub_self]
  exact not_not.mpr rfl

/-- Over any ring $R$, if nonzero matrix polynomials $p$ and $q$ satisfy
$\mathrm{lm}(p) = \mathrm{lm}(q)$ and $\mathrm{lc}(p) = \mathrm{lc}(q)$, then every
$m \in \mathrm{supp}_{\mathcal{M}}(p - q)$ satisfies $m < \mathrm{lm}(p)$. -/
lemma lt_leadingMonomial_of_mem_support_sub_of_leadingCoeff_eq
    {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlm : p.leadingMonomial hp = q.leadingMonomial hq)
    (hlc : p.leadingCoeff hp = q.leadingCoeff hq)
    {m : NCMonomial ν ℓ g} (hm : m ∈ (p - q).monomialSupport) :
    m < p.leadingMonomial hp := by
  have hne : m ≠ p.leadingMonomial hp := fun h ↦
    leadingMonomial_notMem_support_sub_of_leadingCoeff_eq hp hq hlm hlc (h ▸ hm)
  rcases Finset.mem_union.mp (monomialSupport_sub_subset p q hm) with hmp | hmq
  · exact lt_leadingMonomial_of_mem_support_of_ne hp hmp hne
  · rw [hlm] at hne ⊢
    exact lt_leadingMonomial_of_mem_support_of_ne hq hmq hne

/-- Over any ring $R$, if nonzero matrix polynomials $p$ and $q$ satisfy
$\mathrm{lm}(p) = \mathrm{lm}(q)$, $\mathrm{lc}(p) = \mathrm{lc}(q)$, and $p - q \neq 0$, then
$\mathrm{lm}(p - q) < \mathrm{lm}(p)$. -/
lemma leadingMonomial_sub_lt_of_leadingMonomial_eq_of_leadingCoeff_eq
    {p q : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlm : p.leadingMonomial hp = q.leadingMonomial hq)
    (hlc : p.leadingCoeff hp = q.leadingCoeff hq) (hsub : p - q ≠ 0) :
    (p - q).leadingMonomial hsub < p.leadingMonomial hp :=
  lt_leadingMonomial_of_mem_support_sub_of_leadingCoeff_eq hp hq hlm hlc
    ((p - q).leadingMonomial_mem_support hsub)

/-- Decomposition of a nonzero matrix polynomial over a ring into its leading term and remainder:
$p = \mathrm{lt}(p) + (p - \mathrm{lt}(p))$. -/
lemma eq_leadingTerm_add_sub (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p = p.leadingTerm hp + (p - p.leadingTerm hp) :=
  (add_sub_cancel _ _).symm

/-- Over any ring $R$, subtracting `p.leadingTerm hp` cancels `p.leadingMonomial hp` from the
monomial support. -/
lemma leadingMonomial_notMem_support_sub_leadingTerm (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.leadingMonomial hp ∉ (p - p.leadingTerm hp).monomialSupport :=
  leadingMonomial_notMem_support_sub_of_leadingCoeff_eq hp (p.leadingTerm_ne_zero hp)
    (p.leadingMonomial_leadingTerm hp).symm (p.leadingCoeff_leadingTerm hp).symm

/-- Over any ring $R$, every monomial in $\mathrm{supp}_{\mathcal{M}}(p - \mathrm{lt}(p))$ is
strictly less than $\mathrm{lm}(p)$. -/
lemma lt_leadingMonomial_of_mem_support_sub_leadingTerm {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0)
    {m : NCMonomial ν ℓ g} (hm : m ∈ (p - p.leadingTerm hp).monomialSupport) :
    m < p.leadingMonomial hp :=
  lt_leadingMonomial_of_mem_support_sub_of_leadingCoeff_eq hp (p.leadingTerm_ne_zero hp)
    (p.leadingMonomial_leadingTerm hp).symm (p.leadingCoeff_leadingTerm hp).symm hm

/-- Over any ring $R$, if $p - \mathrm{lt}(p) \neq 0$, then
$\mathrm{lm}(p - \mathrm{lt}(p)) < \mathrm{lm}(p)$. -/
lemma leadingMonomial_sub_leadingTerm_lt {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0)
    (hr : p - p.leadingTerm hp ≠ 0) :
    (p - p.leadingTerm hp).leadingMonomial hr < p.leadingMonomial hp :=
  leadingMonomial_sub_lt_of_leadingMonomial_eq_of_leadingCoeff_eq hp (p.leadingTerm_ne_zero hp)
    (p.leadingMonomial_leadingTerm hp).symm (p.leadingCoeff_leadingTerm hp).symm hr

/-- Over any ring $R$, if $p$ and $q$ are monic with $\mathrm{lm}(p) = \mathrm{lm}(q)$, then every
monomial in $\mathrm{supp}_{\mathcal{M}}(p - q)$ satisfies $m < \mathrm{lm}(p)$. -/
lemma lt_leadingMonomial_of_mem_support_sub_of_isMonic {p q : MatrixNCPoly R ν ℓ g}
    (hp : p.IsMonic) (hq : q.IsMonic)
    (heq : p.leadingMonomial hp.ne_zero = q.leadingMonomial hq.ne_zero)
    {m : NCMonomial ν ℓ g} (hm : m ∈ (p - q).monomialSupport) :
    m < p.leadingMonomial hp.ne_zero :=
  lt_leadingMonomial_of_mem_support_sub_of_leadingCoeff_eq hp.ne_zero hq.ne_zero heq
    (hp.leadingCoeff_eq_one.trans hq.leadingCoeff_eq_one.symm) hm

/-- Over any ring $R$, if $p$ and $q$ are monic with $\mathrm{lm}(p) = \mathrm{lm}(q)$ and
$p - q \neq 0$, then $\mathrm{lm}(p - q) < \mathrm{lm}(p)$. -/
lemma leadingMonomial_sub_lt_of_isMonic {p q : MatrixNCPoly R ν ℓ g}
    (hp : p.IsMonic) (hq : q.IsMonic)
    (heq : p.leadingMonomial hp.ne_zero = q.leadingMonomial hq.ne_zero)
    (hsub : p - q ≠ 0) :
    (p - q).leadingMonomial hsub < p.leadingMonomial hp.ne_zero :=
  leadingMonomial_sub_lt_of_leadingMonomial_eq_of_leadingCoeff_eq hp.ne_zero hq.ne_zero heq
    (hp.leadingCoeff_eq_one.trans hq.leadingCoeff_eq_one.symm) hsub

/-- Over a ring $R$ without zero divisors, any family of nonzero matrix polynomials with injective
leading monomial map $i \mapsto \mathrm{lm}(p_i)$ is $R$-linearly independent. -/
theorem linearIndependent_of_injective_leadingMonomial [NoZeroDivisors R] {ι : Type*}
    {p : ι → MatrixNCPoly R ν ℓ g} (hp : ∀ i, p i ≠ 0)
    (hinj : Function.Injective fun i ↦ (p i).leadingMonomial (hp i)) :
    LinearIndependent R p := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hci
  let s' := s.filter fun j ↦ c j ≠ 0
  have his' : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hci⟩
  have hsum' : ∑ j ∈ s', c j • p j = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset (fun j ↦ c j ≠ 0) s) fun j hjs hjs' ↦ ?_
    rw [Finset.mem_filter, not_and] at hjs'
    push Not at hjs'
    rw [hjs' hjs, zero_smul]
  have hsmul_ne : ∀ j ∈ s', c j • p j ≠ 0 :=
    fun j hj ↦ smul_ne_zero_of_ne_zero (Finset.mem_filter.mp hj).2 (hp j)
  have hne : ∑ j ∈ s', c j • p j ≠ 0 := by
    refine sum_ne_zero_of_pairwise_ne_leadingMonomial ⟨i, his'⟩ hsmul_ne fun j₁ hj₁ j₂ hj₂ h ↦ ?_
    rw [leadingMonomial_smul (Finset.mem_filter.mp hj₁).2 (hp j₁),
      leadingMonomial_smul (Finset.mem_filter.mp hj₂).2 (hp j₂)]
    exact fun heq ↦ h (hinj heq)
  exact hne hsum'

/-- Over a ring $R$ without zero divisors, any family of nonzero matrix polynomials indexed by a
linearly ordered type with strictly monotone leading monomials is $R$-linearly independent. -/
theorem linearIndependent_of_strictMono_leadingMonomial [NoZeroDivisors R] {ι : Type*}
    [LinearOrder ι] {p : ι → MatrixNCPoly R ν ℓ g} (hp : ∀ i, p i ≠ 0)
    (hmono : StrictMono fun i ↦ (p i).leadingMonomial (hp i)) :
    LinearIndependent R p :=
  linearIndependent_of_injective_leadingMonomial hp hmono.injective

end LeadingMonomialRing

section RingNonMonicWitnesses

/-- Non-tautology witness for `MatrixNCPoly.IsMonic`: over any nontrivial ring $R$, there exists a
matrix polynomial in $R^{(\nu + 2) \times (\ell + 2)}\langle x, x^* \rangle$ with $g + 2$
generator pairs (specializing at $\nu = \ell = g = 0$ to $\nu = \ell = g = 2$), namely
$2(E_{0, 1} \otimes x_0)$, that is not monic. -/
lemma exists_not_isMonic (R : Type*) [Ring R] [Nontrivial R] {ν ℓ g : ℕ}
    [LinearOrder (NCMonomial (ν + 2) (ℓ + 2) (g + 2))] :
    ∃ p : MatrixNCPoly R (ν + 2) (ℓ + 2) (g + 2), ¬ p.IsMonic :=
  ⟨(2 : R) • (⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial (ν + 2) (ℓ + 2) (g + 2)).toMatrixPoly R,
    not_isMonic_two_smul_toMatrixPoly R ⟨0, 1, FreeStarGen.wordX 0⟩⟩

/-- Concrete non-tautology witness over $\mathbb{Z}$: there exists a matrix polynomial in
`MatrixNCPoly ℤ (ν + 2) (ℓ + 2) (g + 2)` (specializing at $\nu = \ell = g = 0$ to
`MatrixNCPoly ℤ 2 2 2`) that is not monic. -/
lemma exists_int_not_isMonic {ν ℓ g : ℕ} [LinearOrder (NCMonomial (ν + 2) (ℓ + 2) (g + 2))] :
    ∃ p : MatrixNCPoly ℤ (ν + 2) (ℓ + 2) (g + 2), ¬ p.IsMonic :=
  exists_not_isMonic ℤ

end RingNonMonicWitnesses

section LeadingMonomialDivisionRing

variable {R : Type*} [DivisionRing R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

/-- Over a division ring $R$, the monic normalization $\mathrm{lc}(p)^{-1} p$ of a nonzero matrix
polynomial $p \in R^{\nu \times \ell}\langle x, x^* \rangle$. -/
noncomputable def normalizeMonic (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) : MatrixNCPoly R ν ℓ g :=
  (p.leadingCoeff hp)⁻¹ • p

/-- Definitional unfolding of `MatrixNCPoly.normalizeMonic`. -/
lemma normalizeMonic_def (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.normalizeMonic hp = (p.leadingCoeff hp)⁻¹ • p := by rfl

/-- Over a division ring $R$, the monic normalization of a nonzero matrix polynomial is
nonzero. -/
lemma normalizeMonic_ne_zero (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    p.normalizeMonic hp ≠ 0 :=
  smul_ne_zero_of_ne_zero (inv_ne_zero (p.leadingCoeff_ne_zero hp)) hp

/-- Over a division ring $R$, the monic normalization of a nonzero matrix polynomial is monic. -/
lemma isMonic_normalizeMonic (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    (p.normalizeMonic hp).IsMonic := by
  refine ⟨p.normalizeMonic_ne_zero hp, ?_⟩
  change (((p.leadingCoeff hp)⁻¹ • p).leadingCoeff
    (smul_ne_zero_of_ne_zero (inv_ne_zero (p.leadingCoeff_ne_zero hp)) hp)) = 1
  rw [leadingCoeff_smul (inv_ne_zero (p.leadingCoeff_ne_zero hp)) hp,
    inv_mul_cancel₀ (p.leadingCoeff_ne_zero hp)]

/-- Over a division ring $R$, $\mathrm{lm}(\mathrm{lc}(p)^{-1} p) = \mathrm{lm}(p)$. -/
@[simp, grind =] lemma leadingMonomial_normalizeMonic (p : MatrixNCPoly R ν ℓ g) (hp : p ≠ 0) :
    (p.normalizeMonic hp).leadingMonomial (p.normalizeMonic_ne_zero hp) =
      p.leadingMonomial hp :=
  leadingMonomial_smul (inv_ne_zero (p.leadingCoeff_ne_zero hp)) hp

/-- Over a division ring $R$, for any $R$-subspace
$W \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$ and $m \in \mathcal{M}^{\nu \times \ell}$,
$m \in \mathrm{lm}(W)$ if and only if there exists a monic $p \in W$ with $\mathrm{lm}(p) = m$. -/
lemma mem_leadingMonomialSet_submodule_iff_exists_isMonic
    {W : Submodule R (MatrixNCPoly R ν ℓ g)} {m : NCMonomial ν ℓ g} :
    m ∈ leadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)) ↔
      ∃ p ∈ W, ∃ hp : p.IsMonic, p.leadingMonomial hp.ne_zero = m :=
  ⟨by rintro ⟨p, hpW, hp, rfl⟩
      exact ⟨p.normalizeMonic hp, W.smul_mem _ hpW, p.isMonic_normalizeMonic hp,
        p.leadingMonomial_normalizeMonic hp⟩,
    by rintro ⟨p, hpW, hp, rfl⟩; exact ⟨p, hpW, hp.ne_zero, rfl⟩⟩

end LeadingMonomialDivisionRing

end MatrixNCPoly

end PaperLib
