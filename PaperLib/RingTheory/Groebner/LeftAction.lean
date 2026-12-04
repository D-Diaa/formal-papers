module

public import PaperLib.RingTheory.Groebner.LeadingMonomial
public import PaperLib.RingTheory.Groebner.MonomialOrder

/-!
# Left Scalar Action on Leading Monomials and Monomial Left Submodules

This module determines how left multiplication by scalar monomials and scalar polynomials in
$R\langle x, x^* \rangle$ (`FreeStarPoly R g`) acts on basis matrix monomials, monomial supports,
leading monomials, leading coefficients, leading and non-leading monomial sets, and left monomial
spans in $R^{\nu \times \ell}\langle x, x^* \rangle$ (`MatrixNCPoly R ν ℓ g`) over a semiring $R$.

## Main declarations

- `PaperLib.FreeStarPoly.coeff_monomial_mul_mul`,
  `PaperLib.MatrixNCPoly.monomial_smul_toMatrixPoly`,
  `PaperLib.MatrixNCPoly.monomialCoeff_monomial_smul_smul`,
  `PaperLib.MatrixNCPoly.monomialSupport_monomial_one_smul`,
  `PaperLib.MatrixNCPoly.monomial_one_smul_ne_zero`,
  `PaperLib.MatrixNCPoly.monomialSupport_monomial_smul`,
  `PaperLib.MatrixNCPoly.monomial_smul_ne_zero`,
  `PaperLib.MatrixNCPoly.ncPoly_smul_eq_sum_support`: coefficient and support shifting under left
  scalar monomial action and support expansion of $q \cdot p$.
- `PaperLib.MatrixNCPoly.leadingMonomial_monomial_one_smul`,
  `PaperLib.MatrixNCPoly.leadingCoeff_monomial_one_smul`,
  `PaperLib.MatrixNCPoly.IsMonic.monomial_one_smul`,
  `PaperLib.MatrixNCPoly.mem_leadingMonomialSet_of_rightDivides`,
  `PaperLib.MatrixNCPoly.mem_nonLeadingMonomialSet_of_rightDivides`: unit-word action on leading
  monomials and right-divisor closure of $\mathrm{Nlm}(I)$ under left admissible orders.
- `PaperLib.MatrixNCPoly.leadingMonomial_monomial_smul`,
  `PaperLib.MatrixNCPoly.leadingCoeff_monomial_smul`,
  `PaperLib.MatrixNCPoly.ncPoly_smul_ne_zero_of_isLeftAdmissibleOrder`,
  `PaperLib.MatrixNCPoly.leadingMonomial_ncPoly_smul_eq_sup'`,
  `PaperLib.MatrixNCPoly.exists_mem_support_leadingMonomial_ncPoly_smul_eq`,
  `PaperLib.MatrixNCPoly.rightDivides_leadingMonomial_ncPoly_smul`,
  `PaperLib.MatrixNCPoly.int_ncPoly_smul_offDiag_ne_zero`: leading-monomial formulas and
  non-vanishing of $q \cdot p$ without zero divisors under left admissible orders, plus an
  off-diagonal $\mathbb{Z}$ witness.
- `PaperLib.MatrixNCPoly.ncPoly_smul_ne_zero`,
  `PaperLib.MatrixNCPoly.ncPoly_smul_mem_span_toMatrixPoly_of_smul_mem`,
  `PaperLib.MatrixNCPoly.restrictScalars_span_ncPoly_toMatrixPoly`,
  `PaperLib.MatrixNCPoly.toMatrixPoly_mem_span_ncPoly_image_iff`: unconditional non-vanishing of
  $q \cdot p$ without zero divisors and right-divisibility characterization of monomial left
  submodules.
-/

public section

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

namespace FreeStarPoly

/-- Over any semiring $R$, $((r w) q)_{w u} = r \, q_u$ for $q \in R\langle x, x^* \rangle$. -/
@[simp, grind =] lemma coeff_monomial_mul_mul {R : Type*} [Semiring R] {g : ℕ}
    (w u : FreeMonoid (FreeStarGen g)) (r : R) (q : FreeStarPoly R g) :
    (monomial w r * q).coeff (w * u) = r * q.coeff u := by
  simp [monomial_eq_single]

end FreeStarPoly

namespace MatrixNCPoly

private lemma monomial_smul_smul_toMatrixPoly {R : Type*} [Semiring R] {ν ℓ g : ℕ}
    (w : FreeMonoid (FreeStarGen g)) (r c : R) (m : NCMonomial ν ℓ g) :
    FreeStarPoly.monomial w r • (c • m.toMatrixPoly R) = (r * c) • (w • m).toMatrixPoly R := by
  apply Matrix.ext; intro i j
  rw [ncPoly_smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    MatrixMonomial.toMatrixPoly_eq_single, MatrixMonomial.toMatrixPoly_eq_single]
  simp only [MatrixMonomial.row_smul, MatrixMonomial.col_smul, MatrixMonomial.word_smul,
    Matrix.single_apply]
  split_ifs <;> simp

section MonomialActionSemiring

variable {R : Type*} [Semiring R] {ν ℓ g : ℕ}

/-- Over any semiring $R$, $(r w) \cdot \iota_R(m) = r \, \iota_R(w \cdot m)$. -/
@[simp, grind =] lemma monomial_smul_toMatrixPoly (w : FreeMonoid (FreeStarGen g)) (r : R)
    (m : NCMonomial ν ℓ g) :
    FreeStarPoly.monomial w r • m.toMatrixPoly R = r • (w • m).toMatrixPoly R := by
  simpa using monomial_smul_smul_toMatrixPoly w r (1 : R) m

/-- Over any semiring $R$, $((r w) \cdot p)_{w \cdot m} = r \, p_m$. -/
@[simp high, grind =] lemma monomialCoeff_monomial_smul_smul (w : FreeMonoid (FreeStarGen g))
    (r : R) (p : MatrixNCPoly R ν ℓ g) (m : NCMonomial ν ℓ g) :
    (FreeStarPoly.monomial w r • p).monomialCoeff (w • m) = r * p.monomialCoeff m := by
  simp [monomialCoeff_apply]

/-- Over any semiring $R$, every $m' \in \mathrm{supp}_{\mathcal{M}}((r w) \cdot p)$ has the form
$m' = w \cdot m$ for some $m \in \mathrm{supp}_{\mathcal{M}}(p)$. -/
lemma exists_mem_monomialSupport_smul_eq_of_mem_monomialSupport_monomial_smul
    {w : FreeMonoid (FreeStarGen g)} {r : R} {p : MatrixNCPoly R ν ℓ g} {m' : NCMonomial ν ℓ g}
    (hm' : m' ∈ (FreeStarPoly.monomial w r • p).monomialSupport) :
    ∃ m ∈ p.monomialSupport, w • m = m' := by
  rw [mem_monomialSupport_iff, ncPoly_smul_apply, FreeStarPoly.monomial_eq_single,
    ← Finsupp.mem_support_iff] at hm'
  rcases Finset.mem_image.mp (MonoidAlgebra.support_coeff_single_mul_subset _ _ _ hm') with
    ⟨u, hu, hwu⟩
  exact ⟨⟨m'.row, m'.col, u⟩, mem_monomialSupport_iff.mpr (Finsupp.mem_support_iff.mp hu),
    MatrixMonomial.ext rfl rfl hwu⟩

/-- Over any semiring $R$, $\mathrm{supp}_{\mathcal{M}}((1 \cdot w) \cdot p)$ is the image of
$\mathrm{supp}_{\mathcal{M}}(p)$ under $m \mapsto w \cdot m$. -/
@[simp, grind =] lemma monomialSupport_monomial_one_smul (w : FreeMonoid (FreeStarGen g))
    (p : MatrixNCPoly R ν ℓ g) :
    (FreeStarPoly.monomial w (1 : R) • p).monomialSupport =
      p.monomialSupport.map ⟨fun m ↦ w • m, MatrixMonomial.smul_right_injective w⟩ := by
  ext m'
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨exists_mem_monomialSupport_smul_eq_of_mem_monomialSupport_monomial_smul, ?_⟩
  rintro ⟨m, hm, rfl⟩
  rw [mem_monomialSupport_iff_monomialCoeff, monomialCoeff_monomial_smul_smul, one_mul]
  exact mem_monomialSupport_iff_monomialCoeff.mp hm

/-- Over any semiring $R$, $p \neq 0 \implies (1 \cdot w) \cdot p \neq 0$. -/
lemma monomial_one_smul_ne_zero (w : FreeMonoid (FreeStarGen g))
    {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    FreeStarPoly.monomial w (1 : R) • p ≠ 0 := by
  rw [← monomialSupport_nonempty_iff, monomialSupport_monomial_one_smul, Finset.map_nonempty]
  exact monomialSupport_nonempty_iff.mpr hp

/-- Over any semiring $R$, $q \cdot p = \sum_{w \in \mathrm{supp}(q)} (q_w w) \cdot p$. -/
lemma ncPoly_smul_eq_sum_support (q : FreeStarPoly R g) (p : MatrixNCPoly R ν ℓ g) :
    q • p = ∑ w ∈ q.coeff.support, FreeStarPoly.monomial w (q.coeff w) • p := by
  conv_lhs => rw [← FreeStarPoly.sum_support_monomial q, Finset.sum_smul]

end MonomialActionSemiring

section MonomialActionNoZeroDivisors

variable {R : Type*} [Semiring R] [NoZeroDivisors R] {ν ℓ g : ℕ}

/-- Over a semiring $R$ without zero divisors, for $r \neq 0$,
$\mathrm{supp}_{\mathcal{M}}((r w) \cdot p)$ is the image of $\mathrm{supp}_{\mathcal{M}}(p)$ under
$m \mapsto w \cdot m$. -/
@[simp, grind =] lemma monomialSupport_monomial_smul {w : FreeMonoid (FreeStarGen g)} {r : R}
    (hr : r ≠ 0) (p : MatrixNCPoly R ν ℓ g) :
    (FreeStarPoly.monomial w r • p).monomialSupport =
      p.monomialSupport.map ⟨fun m ↦ w • m, MatrixMonomial.smul_right_injective w⟩ := by
  ext m'
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨exists_mem_monomialSupport_smul_eq_of_mem_monomialSupport_monomial_smul, ?_⟩
  rintro ⟨m, hm, rfl⟩
  rw [mem_monomialSupport_iff_monomialCoeff, monomialCoeff_monomial_smul_smul]
  exact mul_ne_zero hr (mem_monomialSupport_iff_monomialCoeff.mp hm)

/-- Over a semiring $R$ without zero divisors, $r \neq 0$ and $p \neq 0$ imply
$(r w) \cdot p \neq 0$. -/
lemma monomial_smul_ne_zero {w : FreeMonoid (FreeStarGen g)} {r : R} (hr : r ≠ 0)
    {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    FreeStarPoly.monomial w r • p ≠ 0 := by
  rw [← monomialSupport_nonempty_iff, monomialSupport_monomial_smul hr, Finset.map_nonempty]
  exact monomialSupport_nonempty_iff.mpr hp

end MonomialActionNoZeroDivisors

section LeadingMonomialActionSemiring

variable {R : Type*} [Semiring R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

/-- Over any semiring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$,
$\mathrm{lm}((1 \cdot w) \cdot p) = w \cdot \mathrm{lm}(p)$ for $p \neq 0$. -/
theorem leadingMonomial_monomial_one_smul
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    (w : FreeMonoid (FreeStarGen g)) {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (FreeStarPoly.monomial w (1 : R) • p).leadingMonomial (monomial_one_smul_ne_zero w hp) =
      w • p.leadingMonomial hp := by
  rw [leadingMonomial_eq_iff, monomialSupport_monomial_one_smul]
  refine ⟨Finset.mem_map.mpr ⟨p.leadingMonomial hp, p.leadingMonomial_mem_support hp, rfl⟩, ?_⟩
  intro m' hm'
  rcases Finset.mem_map.mp hm' with ⟨m, hm, rfl⟩
  exact hadm.smul_le_smul_left w (le_leadingMonomial_of_mem_support hp hm)

/-- Over any semiring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$,
$\mathrm{lc}((1 \cdot w) \cdot p) = \mathrm{lc}(p)$ for $p \neq 0$. -/
theorem leadingCoeff_monomial_one_smul
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    (w : FreeMonoid (FreeStarGen g)) {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (FreeStarPoly.monomial w (1 : R) • p).leadingCoeff (monomial_one_smul_ne_zero w hp) =
      p.leadingCoeff hp := by
  rw [leadingCoeff_eq_monomialCoeff, leadingMonomial_monomial_one_smul hadm w hp,
    monomialCoeff_monomial_smul_smul, one_mul, ← leadingCoeff_eq_monomialCoeff]

/-- Over any semiring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$, left
multiplication by `FreeStarPoly.monomial w (1 : R)` preserves monicity. -/
theorem IsMonic.monomial_one_smul {p : MatrixNCPoly R ν ℓ g} (hp : p.IsMonic)
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    (w : FreeMonoid (FreeStarGen g)) :
    (FreeStarPoly.monomial w (1 : R) • p).IsMonic :=
  isMonic_iff.mpr
    ⟨monomial_one_smul_ne_zero w hp.ne_zero,
      (leadingCoeff_monomial_one_smul hadm w hp.ne_zero).trans hp.leadingCoeff_eq_one⟩

/-- Over any semiring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$, for
any left $R\langle x, x^* \rangle$-submodule $I$, $m_0 \in \mathrm{lm}(I)$ and
$m_0 \mid_{\mathrm{r}} m$ imply $m \in \mathrm{lm}(I)$. -/
theorem mem_leadingMonomialSet_of_rightDivides
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {m₀ m : NCMonomial ν ℓ g}
    (hm₀ : m₀ ∈ leadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)))
    (hdiv : m₀.RightDivides m) :
    m ∈ leadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)) := by
  rcases mem_leadingMonomialSet_iff.mp hm₀ with ⟨p, hpI, hp, rfl⟩
  rcases MatrixMonomial.rightDivides_iff.mp hdiv with ⟨w, rfl⟩
  exact mem_leadingMonomialSet_iff.mpr
    ⟨FreeStarPoly.monomial w (1 : R) • p, I.smul_mem _ hpI, monomial_one_smul_ne_zero w hp,
      leadingMonomial_monomial_one_smul hadm w hp⟩

/-- Over any semiring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$, for
any left $R\langle x, x^* \rangle$-submodule $I$, $\mathrm{Nlm}(I)$ is closed under right divisors:
$m \in \mathrm{Nlm}(I)$ and $m' \mid_{\mathrm{r}} m$ imply $m' \in \mathrm{Nlm}(I)$. -/
theorem mem_nonLeadingMonomialSet_of_rightDivides
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {m m' : NCMonomial ν ℓ g}
    (hm : m ∈ nonLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)))
    (hdiv : m'.RightDivides m) :
    m' ∈ nonLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)) := by
  rw [mem_nonLeadingMonomialSet_iff] at hm ⊢
  exact fun hm' ↦ hm (mem_leadingMonomialSet_of_rightDivides hadm hm' hdiv)

end LeadingMonomialActionSemiring

section LeadingMonomialActionNoZeroDivisors

variable {R : Type*} [Semiring R] [NoZeroDivisors R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

/-- Over a semiring $R$ without zero divisors, under a left admissible order on
$\mathcal{M}^{\nu \times \ell}$, $\mathrm{lm}((r w) \cdot p) = w \cdot \mathrm{lm}(p)$ for
$r \neq 0$ and $p \neq 0$. -/
theorem leadingMonomial_monomial_smul
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    (w : FreeMonoid (FreeStarGen g)) {r : R} (hr : r ≠ 0)
    {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (FreeStarPoly.monomial w r • p).leadingMonomial (monomial_smul_ne_zero hr hp) =
      w • p.leadingMonomial hp := by
  rw [leadingMonomial_eq_iff, monomialSupport_monomial_smul hr]
  refine ⟨Finset.mem_map.mpr ⟨p.leadingMonomial hp, p.leadingMonomial_mem_support hp, rfl⟩, ?_⟩
  intro m' hm'
  rcases Finset.mem_map.mp hm' with ⟨m, hm, rfl⟩
  exact hadm.smul_le_smul_left w (le_leadingMonomial_of_mem_support hp hm)

/-- Over a semiring $R$ without zero divisors, under a left admissible order on
$\mathcal{M}^{\nu \times \ell}$, $\mathrm{lc}((r w) \cdot p) = r \, \mathrm{lc}(p)$ for $r \neq 0$
and $p \neq 0$. -/
theorem leadingCoeff_monomial_smul
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    (w : FreeMonoid (FreeStarGen g)) {r : R} (hr : r ≠ 0)
    {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (FreeStarPoly.monomial w r • p).leadingCoeff (monomial_smul_ne_zero hr hp) =
      r * p.leadingCoeff hp := by
  rw [leadingCoeff_eq_monomialCoeff, leadingMonomial_monomial_smul hadm w hr hp,
    monomialCoeff_monomial_smul_smul, ← leadingCoeff_eq_monomialCoeff]

/-- Over a semiring $R$ without zero divisors, under a left admissible order on
$\mathcal{M}^{\nu \times \ell}$, $q \neq 0$ and $p \neq 0$ imply $q \cdot p \neq 0$. -/
theorem ncPoly_smul_ne_zero_of_isLeftAdmissibleOrder
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    {q : FreeStarPoly R g} (hq : q ≠ 0) {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    q • p ≠ 0 := by
  rw [ncPoly_smul_eq_sum_support]
  have hne : ∀ w ∈ q.coeff.support, FreeStarPoly.monomial w (q.coeff w) • p ≠ 0 :=
    fun w hw ↦ monomial_smul_ne_zero (Finsupp.mem_support_iff.mp hw) hp
  refine sum_ne_zero_of_pairwise_ne_leadingMonomial
    (FreeStarPoly.coeff_support_nonempty_iff.mpr hq) hne fun w₁ hw₁ w₂ hw₂ hne_w ↦ ?_
  rw [leadingMonomial_monomial_smul hadm w₁ (Finsupp.mem_support_iff.mp hw₁) hp,
    leadingMonomial_monomial_smul hadm w₂ (Finsupp.mem_support_iff.mp hw₂) hp]
  exact fun hEq ↦ hne_w (MatrixMonomial.smul_left_injective (p.leadingMonomial hp) hEq)

/-- Over a semiring $R$ without zero divisors, under a left admissible order on
$\mathcal{M}^{\nu \times \ell}$, $\mathrm{lm}(q \cdot p) = \max_{w \in \mathrm{supp}(q)}
(w \cdot \mathrm{lm}(p))$ for $q \neq 0$ and $p \neq 0$. -/
theorem leadingMonomial_ncPoly_smul_eq_sup'
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    {q : FreeStarPoly R g} (hq : q ≠ 0) {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (q • p).leadingMonomial (ncPoly_smul_ne_zero_of_isLeftAdmissibleOrder hadm hq hp) =
      q.coeff.support.sup' (FreeStarPoly.coeff_support_nonempty_iff.mpr hq)
        (fun w ↦ w • p.leadingMonomial hp) := by
  have hsupp : q.coeff.support.Nonempty := FreeStarPoly.coeff_support_nonempty_iff.mpr hq
  obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_mem_eq_sup' hsupp (fun w ↦ w • p.leadingMonomial hp)
  rw [hmax]
  have hne : ∀ w ∈ q.coeff.support, FreeStarPoly.monomial w (q.coeff w) • p ≠ 0 :=
    fun w hw ↦ monomial_smul_ne_zero (Finsupp.mem_support_iff.mp hw) hp
  have hlt : ∀ (w : FreeMonoid (FreeStarGen g)) (hw : w ∈ q.coeff.support), w ≠ w₀ →
      (FreeStarPoly.monomial w (q.coeff w) • p).leadingMonomial (hne w hw) <
        (FreeStarPoly.monomial w₀ (q.coeff w₀) • p).leadingMonomial (hne w₀ hw₀) := by
    intro w hw hne_w
    rw [leadingMonomial_monomial_smul hadm w (Finsupp.mem_support_iff.mp hw) hp,
      leadingMonomial_monomial_smul hadm w₀ (Finsupp.mem_support_iff.mp hw₀) hp]
    exact lt_of_le_of_ne (hmax ▸ Finset.le_sup' (fun u ↦ u • p.leadingMonomial hp) hw)
      fun hEq ↦ hne_w (MatrixMonomial.smul_left_injective (p.leadingMonomial hp) hEq)
  have hlm := leadingMonomial_sum_eq_of_lt_leadingMonomial hne hw₀ hlt
  simp_rw [← ncPoly_smul_eq_sum_support q p] at hlm
  rw [hlm, leadingMonomial_monomial_smul hadm w₀ (Finsupp.mem_support_iff.mp hw₀) hp]

/-- Over a semiring $R$ without zero divisors, under a left admissible order on
$\mathcal{M}^{\nu \times \ell}$, for $q \neq 0$ and $p \neq 0$ there exists
$w_0 \in \mathrm{supp}(q)$ with $\mathrm{lm}(q \cdot p) = w_0 \cdot \mathrm{lm}(p)$. -/
theorem exists_mem_support_leadingMonomial_ncPoly_smul_eq
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    {q : FreeStarPoly R g} (hq : q ≠ 0) {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    ∃ w₀ ∈ q.coeff.support,
      (q • p).leadingMonomial (ncPoly_smul_ne_zero_of_isLeftAdmissibleOrder hadm hq hp) =
        w₀ • p.leadingMonomial hp := by
  obtain ⟨w₀, hw₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' (FreeStarPoly.coeff_support_nonempty_iff.mpr hq)
      (fun w ↦ w • p.leadingMonomial hp)
  exact ⟨w₀, hw₀, (leadingMonomial_ncPoly_smul_eq_sup' hadm hq hp).trans hmax⟩

/-- Over a semiring $R$ without zero divisors, under a left admissible order on
$\mathcal{M}^{\nu \times \ell}$, $\mathrm{lm}(p) \mid_{\mathrm{r}} \mathrm{lm}(q \cdot p)$ for
$q \neq 0$ and $p \neq 0$. -/
theorem rightDivides_leadingMonomial_ncPoly_smul
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    {q : FreeStarPoly R g} (hq : q ≠ 0) {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    (p.leadingMonomial hp).RightDivides
      ((q • p).leadingMonomial (ncPoly_smul_ne_zero_of_isLeftAdmissibleOrder hadm hq hp)) := by
  obtain ⟨w₀, _, hw₀⟩ := exists_mem_support_leadingMonomial_ncPoly_smul_eq hadm hq hp
  exact MatrixMonomial.rightDivides_iff.mpr ⟨w₀, hw₀.symm⟩

end LeadingMonomialActionNoZeroDivisors

/-- Over a semiring $R$ without zero divisors, $q \cdot p \neq 0$ for every nonzero
$q \in R\langle x, x^* \rangle$ and nonzero $p \in R^{\nu \times \ell}\langle x, x^* \rangle$. -/
theorem ncPoly_smul_ne_zero {R : Type*} [Semiring R] [NoZeroDivisors R] {ν ℓ g : ℕ}
    {q : FreeStarPoly R g} (hq : q ≠ 0) {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) :
    q • p ≠ 0 :=
  @ncPoly_smul_ne_zero_of_isLeftAdmissibleOrder R _ _ ν ℓ g
    (MatrixMonomial.degLexLinearOrder ν ℓ (FreeStarGen g))
    NCMonomial.isLeftAdmissibleOrder_degLexLinearOrder q hq p hp

/-- Concrete non-vacuity witness over $\mathbb{Z}$: $x_0 \cdot (E_{0, 1} \otimes x_1) \neq 0$ in
$\mathbb{Z}^{2 \times 2}\langle x, x^* \rangle$ ($g = 2$). -/
lemma int_ncPoly_smul_offDiag_ne_zero :
    FreeStarPoly.x ℤ (0 : Fin 2) •
      (⟨0, 1, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ ≠ 0 := by
  refine ncPoly_smul_ne_zero ?_ (MatrixMonomial.toMatrixPoly_ne_zero ℤ _)
  rw [FreeStarPoly.x_eq_monomial]
  exact FreeStarPoly.monomial_ne_zero one_ne_zero

section MonomialLeftSpan

variable {R : Type*} [Semiring R] {ν ℓ g : ℕ}

/-- Over any semiring $R$, if $S \subseteq \mathcal{M}^{\nu \times \ell}$ is stable under left word
action, then $\mathrm{Span}_R(\iota_R(S))$ is closed under left multiplication by
$R\langle x, x^* \rangle$. -/
lemma ncPoly_smul_mem_span_toMatrixPoly_of_smul_mem {S : Set (NCMonomial ν ℓ g)}
    (hS : ∀ w : FreeMonoid (FreeStarGen g), ∀ m ∈ S, w • m ∈ S) (q : FreeStarPoly R g)
    {p : MatrixNCPoly R ν ℓ g} (hp : p ∈ Submodule.span R (MatrixMonomial.toMatrixPoly R '' S)) :
    q • p ∈ Submodule.span R (MatrixMonomial.toMatrixPoly R '' S) := by
  rw [ncPoly_smul_eq_sum_support]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  have hsupp := monomialSupport_subset_of_mem_span_toMatrixPoly hp
  rw [← sum_monomialSupport p, Finset.smul_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [monomial_smul_smul_toMatrixPoly]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w • m, hS w m (hsupp hm), rfl⟩)

variable (R) in
/-- Over any semiring $R$, for any $M \subseteq \mathcal{M}^{\nu \times \ell}$, the underlying
$R$-submodule of $\mathrm{Span}_{R\langle x, x^* \rangle}(\iota_R(M))$ equals
$\mathrm{Span}_R(\iota_R(\{m \in \mathcal{M}^{\nu \times \ell} \mid
\exists m_0 \in M,\ m_0 \mid_{\mathrm{r}} m\}))$. -/
theorem restrictScalars_span_ncPoly_toMatrixPoly (M : Set (NCMonomial ν ℓ g)) :
    (Submodule.span (FreeStarPoly R g) (MatrixMonomial.toMatrixPoly R '' M)).restrictScalars R =
      Submodule.span R (MatrixMonomial.toMatrixPoly R ''
        {m : NCMonomial ν ℓ g | ∃ m₀ ∈ M, m₀.RightDivides m}) := by
  let S : Set (NCMonomial ν ℓ g) := {m : NCMonomial ν ℓ g | ∃ m₀ ∈ M, m₀.RightDivides m}
  have hS : ∀ w : FreeMonoid (FreeStarGen g), ∀ m ∈ S, w • m ∈ S := by
    rintro w m ⟨m₀, hm₀, hdiv⟩
    exact ⟨m₀, hm₀, hdiv.trans (MatrixMonomial.rightDivides_smul_self w m)⟩
  apply le_antisymm
  · intro p hp
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun q _ _ hx ↦ ncPoly_smul_mem_span_toMatrixPoly_of_smul_mem hS q hx) hp
    rintro _ ⟨m₀, hm₀, rfl⟩
    exact Submodule.subset_span ⟨m₀, ⟨m₀, hm₀, MatrixMonomial.RightDivides.refl m₀⟩, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, ⟨m₀, hm₀, hdiv⟩, rfl⟩
    rcases MatrixMonomial.rightDivides_iff.mp hdiv with ⟨w, rfl⟩
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, MatrixMonomial.toMatrixPoly_smul]
    exact Submodule.smul_mem _ (FreeStarPoly.monomial w 1) (Submodule.subset_span ⟨m₀, hm₀, rfl⟩)

variable (R) in
/-- Over a nontrivial semiring $R$, $\iota_R(m) \in
\mathrm{Span}_{R\langle x, x^* \rangle}(\iota_R(M))$ iff $\exists m_0 \in M,\ m_0 \mid_{\mathrm{r}}
m$. -/
@[grind =] theorem toMatrixPoly_mem_span_ncPoly_image_iff [Nontrivial R]
    {M : Set (NCMonomial ν ℓ g)} {m : NCMonomial ν ℓ g} :
    m.toMatrixPoly R ∈ Submodule.span (FreeStarPoly R g) (MatrixMonomial.toMatrixPoly R '' M) ↔
      ∃ m₀ ∈ M, m₀.RightDivides m := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_span_ncPoly_toMatrixPoly R,
    toMatrixPoly_mem_span_image_iff R]
  rfl

end MonomialLeftSpan

end MatrixNCPoly

end PaperLib
