module

public import PaperLib.RingTheory.Groebner.LeadingMonomial
public import PaperLib.RingTheory.Groebner.MonomialOrder

/-!
# Monomial Submodule Direct Sums and Complementary Non-Leading Decompositions

This module connects monomial submodules (`MatrixNCPoly.IsMonomialSubspace`) and leading monomial
sets (`MatrixNCPoly.leadingMonomialSet`) to internal direct sums, proves that leading monomials
attain the polynomial degree under any degree order (`MatrixMonomial.IsDegreeOrder`), and
establishes the complementary normal-form decomposition
$R^{\nu \times \ell}\langle x, x^* \rangle = W \oplus \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$
together with normal-form projections (`MatrixNCPoly.normalFormProj`) and canonical monic
reductions modulo $\mathrm{Nlm}(W)$.

## Main declarations

- `PaperLib.MatrixNCPoly.isMonomialSubspace_iff_exists_eq_span_image`,
  `PaperLib.MatrixNCPoly.IsMonomialSubspace.eq_span_leadingMonomialSet`,
  `PaperLib.MatrixNCPoly.IsMonomialSubspace.toMatrixPoly_mem_iff`,
  `PaperLib.MatrixNCPoly.IsMonomialSubspace.mem_iff_monomialSupport_subset`: monomial submodule
  characterizations via monomial spans and leading monomial sets.
- `PaperLib.MatrixNCPoly.degree_leadingMonomial_eq_natDegree`,
  `PaperLib.MatrixNCPoly.coe_degree_leadingMonomial_eq_degree`: degree attainment under any degree
  order.
- `PaperLib.MatrixNCPoly.disjoint_of_disjoint_leadingMonomialSet`,
  `PaperLib.MatrixNCPoly.leadingMonomialSet_sup_of_disjoint_leadingMonomialSet`,
  `PaperLib.MatrixNCPoly.disjoint_leadingMonomialSet_iff_disjoint_of_isMonomialSubspace`,
  `PaperLib.MatrixNCPoly.leadingMonomialSet_sup_of_isMonomialSubspace`,
  `PaperLib.MatrixNCPoly.disjoint_leadingMonomialSet_iff_disjoint_of_isLowerSet`,
  `PaperLib.MatrixNCPoly.leadingMonomialSet_sup_of_disjoint_of_isLowerSet`: direct-sum criteria and
  leading monomial decompositions.
- `PaperLib.MatrixNCPoly.isCompl_span_nonLeadingMonomialSet`,
  `PaperLib.MatrixNCPoly.existsUnique_mem_and_sub_mem_span_nonLeadingMonomialSet`,
  `PaperLib.MatrixNCPoly.normalFormProj`: complementary direct sum and normal-form projection.
- `PaperLib.MatrixNCPoly.sub_toMatrixPoly_mem_span_nonLeadingMonomialSet_iff`,
  `PaperLib.MatrixNCPoly.eq_of_isMonic_of_leadingMonomial_eq_of_nonLeadingMonomialSet`,
  `PaperLib.MatrixNCPoly.existsUnique_isMonic_leadingMonomial_eq_and_nonLeadingMonomialSet`:
  canonical monic reduction modulo $\mathrm{Nlm}(W)$ and unique reduced monic elements.
-/

public section

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

namespace MatrixNCPoly

section MonomialSubspaceSpan
variable {R : Type*} [Semiring R] {ν ℓ g : ℕ}

/-- Over any semiring $R$, $S$ is a monomial submodule iff $S = \mathrm{Span}_R(\iota_R(M))$ for
some $M \subseteq \mathcal{M}^{\nu \times \ell}$. -/
lemma isMonomialSubspace_iff_exists_eq_span_image {S : Submodule R (MatrixNCPoly R ν ℓ g)} :
    IsMonomialSubspace S ↔
      ∃ M : Set (NCMonomial ν ℓ g), S = Submodule.span R (MatrixMonomial.toMatrixPoly R '' M) := by
  refine ⟨fun hS ↦ ⟨{m : NCMonomial ν ℓ g | m.toMatrixPoly R ∈ S}, ?_⟩,
    fun ⟨M, hM⟩ ↦ hM ▸ isMonomialSubspace_span_image R M⟩
  conv_lhs => rw [← isMonomialSubspace_iff.mp hS]
  congr 1; ext p
  simp only [Set.mem_inter_iff, SetLike.mem_coe, MatrixMonomial.mem_monomialSet_iff,
    Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hp, m, hm⟩ ↦ ⟨m, hm ▸ hp, hm⟩, fun ⟨m, hm, hmp⟩ ↦ ⟨hmp ▸ hm, m, hmp⟩⟩
end MonomialSubspaceSpan

section DirectSumSemiring
variable {R : Type*} [Semiring R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

/-- Every monomial submodule $S$ satisfies $S = \mathrm{Span}_R(\iota_R(\mathrm{lm}(S)))$. -/
lemma IsMonomialSubspace.eq_span_leadingMonomialSet {S : Submodule R (MatrixNCPoly R ν ℓ g)}
    (hS : IsMonomialSubspace S) : S = Submodule.span R
      (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet (S : Set (MatrixNCPoly R ν ℓ g))) := by
  by_cases hR : Nontrivial R
  · rcases isMonomialSubspace_iff_exists_eq_span_image.mp hS with ⟨M, rfl⟩
    rw [leadingMonomialSet_span_toMatrixPoly R]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR; exact Subsingleton.elim _ _

/-- Over a nontrivial semiring $R$, for a monomial submodule $S$,
$\iota_R(m) \in S \iff m \in \mathrm{lm}(S)$. -/
lemma IsMonomialSubspace.toMatrixPoly_mem_iff [Nontrivial R]
    {S : Submodule R (MatrixNCPoly R ν ℓ g)} (hS : IsMonomialSubspace S) {m : NCMonomial ν ℓ g} :
    m.toMatrixPoly R ∈ S ↔ m ∈ leadingMonomialSet (S : Set (MatrixNCPoly R ν ℓ g)) :=
  ⟨fun hm ↦ mem_leadingMonomialSet_iff.mpr
      ⟨m.toMatrixPoly R, hm, m.toMatrixPoly_ne_zero R, leadingMonomial_toMatrixPoly R m⟩,
    fun hm ↦ hS.eq_span_leadingMonomialSet ▸ Submodule.subset_span ⟨m, hm, rfl⟩⟩

/-- For a monomial submodule $S$, $p \in S \iff \mathrm{supp}_{\mathcal{M}}(p) \subseteq
\mathrm{lm}(S)$. -/
lemma IsMonomialSubspace.mem_iff_monomialSupport_subset {S : Submodule R (MatrixNCPoly R ν ℓ g)}
    (hS : IsMonomialSubspace S) {p : MatrixNCPoly R ν ℓ g} : p ∈ S ↔
      (p.monomialSupport : Set (NCMonomial ν ℓ g)) ⊆
        leadingMonomialSet (S : Set (MatrixNCPoly R ν ℓ g)) := by
  conv_lhs => rw [hS.eq_span_leadingMonomialSet]
  exact mem_span_toMatrixPoly_iff

/-- Under any degree order, every nonzero $p$ satisfies $\deg(\mathrm{lm}(p)) =
\deg_{\mathbb{N}}(p)$. -/
theorem degree_leadingMonomial_eq_natDegree
    (hdeg : MatrixMonomial.IsDegreeOrder ν ℓ (FreeStarGen g)) {p : MatrixNCPoly R ν ℓ g}
    (hp : p ≠ 0) : (p.leadingMonomial hp).degree = p.natDegree := by
  rw [natDegree_eq_sup_monomialSupport]
  refine le_antisymm (Finset.le_sup (p.leadingMonomial_mem_support hp)) (Finset.sup_le_iff.mpr ?_)
  exact fun _ hm ↦ hdeg.degree_le_of_le (le_leadingMonomial_of_mem_support hp hm)

/-- Under any degree order, every nonzero $p$ satisfies $\deg(\mathrm{lm}(p)) = \deg(p)$ in
`WithBot ℕ`. -/
theorem coe_degree_leadingMonomial_eq_degree
    (hdeg : MatrixMonomial.IsDegreeOrder ν ℓ (FreeStarGen g)) {p : MatrixNCPoly R ν ℓ g}
    (hp : p ≠ 0) : ((p.leadingMonomial hp).degree : WithBot ℕ) = p.degree := by
  rw [degree_eq_natDegree hp, degree_leadingMonomial_eq_natDegree hdeg hp]

/-- If $\mathrm{lm}(S_1) \cap \mathrm{lm}(S_2) = \emptyset$, then $S_1 \cap S_2 = \{0\}$. -/
theorem disjoint_of_disjoint_leadingMonomialSet {S₁ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)}
    (h : Disjoint (leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)))
      (leadingMonomialSet (S₂ : Set (MatrixNCPoly R ν ℓ g)))) : Disjoint S₁ S₂ :=
  Submodule.disjoint_def.mpr fun p hp₁ hp₂ ↦ by
    by_contra hp; exact Set.disjoint_iff.mp h
      ⟨leadingMonomial_mem_leadingMonomialSet hp₁ hp, leadingMonomial_mem_leadingMonomialSet hp₂ hp⟩

/-- If $\mathrm{lm}(S_1) \cap \mathrm{lm}(S_2) = \emptyset$, then
$\mathrm{lm}(S_1 + S_2) = \mathrm{lm}(S_1) \cup \mathrm{lm}(S_2)$. -/
theorem leadingMonomialSet_sup_of_disjoint_leadingMonomialSet
    {S₁ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)}
    (h : Disjoint (leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)))
      (leadingMonomialSet (S₂ : Set (MatrixNCPoly R ν ℓ g)))) :
    leadingMonomialSet ((S₁ ⊔ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)) :
      Set (MatrixNCPoly R ν ℓ g)) = leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)) ∪
        leadingMonomialSet (S₂ : Set (MatrixNCPoly R ν ℓ g)) := by
  refine Set.Subset.antisymm (fun m hm ↦ ?_) (Set.union_subset
    (leadingMonomialSet_mono (le_sup_left : S₁ ≤ S₁ ⊔ S₂))
    (leadingMonomialSet_mono (le_sup_right : S₂ ≤ S₁ ⊔ S₂)))
  rcases mem_leadingMonomialSet_iff.mp hm with ⟨p, hp, hp0, hpm⟩
  subst hpm; rcases Submodule.mem_sup.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
  by_cases hp₁0 : p₁ = 0
  · subst hp₁0; simp only [zero_add] at hp0 ⊢
    exact Or.inr (leadingMonomial_mem_leadingMonomialSet hp₂ hp0)
  · by_cases hp₂0 : p₂ = 0
    · subst hp₂0; simp only [add_zero] at hp0 ⊢
      exact Or.inl (leadingMonomial_mem_leadingMonomialSet hp₁ hp0)
    · rcases lt_or_gt_of_ne (fun heq : p₁.leadingMonomial hp₁0 = p₂.leadingMonomial hp₂0 ↦
          Set.disjoint_iff.mp h ⟨leadingMonomial_mem_leadingMonomialSet hp₁ hp₁0,
            heq ▸ leadingMonomial_mem_leadingMonomialSet hp₂ hp₂0⟩) with hlt | hgt
      · rw [leadingMonomial_add_of_lt' hp₁0 hp₂0 hlt]
        exact Or.inr (leadingMonomial_mem_leadingMonomialSet hp₂ hp₂0)
      · rw [leadingMonomial_add_of_lt hp₁0 hp₂0 hgt]
        exact Or.inl (leadingMonomial_mem_leadingMonomialSet hp₁ hp₁0)

/-- Disjoint monomial submodules $S_1, S_2$ have disjoint leading monomial sets. -/
theorem disjoint_leadingMonomialSet_of_disjoint_of_isMonomialSubspace
    {S₁ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)}
    (hS₁ : IsMonomialSubspace S₁) (hS₂ : IsMonomialSubspace S₂) (hdisj : Disjoint S₁ S₂) :
    Disjoint (leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)))
      (leadingMonomialSet (S₂ : Set (MatrixNCPoly R ν ℓ g))) := by
  rw [Set.disjoint_iff]; by_cases hR : Nontrivial R
  · exact fun m ⟨hm₁, hm₂⟩ ↦ m.toMatrixPoly_ne_zero R (Submodule.disjoint_def.mp hdisj _
      (hS₁.toMatrixPoly_mem_iff.mpr hm₁) (hS₂.toMatrixPoly_mem_iff.mpr hm₂))
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact fun _ ⟨hm₁, _⟩ ↦ by
      rcases mem_leadingMonomialSet_iff.mp hm₁ with ⟨p, _, hp0, _⟩
      exact hp0 (Subsingleton.elim p 0)

/-- For monomial submodules $S_1, S_2$, $\mathrm{lm}(S_1) \cap \mathrm{lm}(S_2) = \emptyset \iff
S_1 \cap S_2 = \{0\}$. -/
theorem disjoint_leadingMonomialSet_iff_disjoint_of_isMonomialSubspace
    {S₁ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)}
    (hS₁ : IsMonomialSubspace S₁) (hS₂ : IsMonomialSubspace S₂) :
    Disjoint (leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)))
        (leadingMonomialSet (S₂ : Set (MatrixNCPoly R ν ℓ g))) ↔ Disjoint S₁ S₂ :=
  ⟨disjoint_of_disjoint_leadingMonomialSet,
    disjoint_leadingMonomialSet_of_disjoint_of_isMonomialSubspace hS₁ hS₂⟩

/-- For monomial submodules $S_1, S_2$, $\mathrm{lm}(S_1 + S_2) = \mathrm{lm}(S_1) \cup
\mathrm{lm}(S_2)$. -/
theorem leadingMonomialSet_sup_of_isMonomialSubspace {S₁ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)}
    (hS₁ : IsMonomialSubspace S₁) (hS₂ : IsMonomialSubspace S₂) :
    leadingMonomialSet ((S₁ ⊔ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)) :
      Set (MatrixNCPoly R ν ℓ g)) = leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)) ∪
        leadingMonomialSet (S₂ : Set (MatrixNCPoly R ν ℓ g)) := by
  by_cases hR : Nontrivial R
  · conv_lhs => rw [hS₁.eq_span_leadingMonomialSet, hS₂.eq_span_leadingMonomialSet,
      ← Submodule.span_union, ← Set.image_union, leadingMonomialSet_span_toMatrixPoly R]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    ext m; simp only [mem_leadingMonomialSet_iff, Set.mem_union]
    exact ⟨fun ⟨p, _, hp0, _⟩ ↦ (hp0 (Subsingleton.elim p 0)).elim,
      fun h ↦ h.elim (fun ⟨p, _, hp0, _⟩ ↦ (hp0 (Subsingleton.elim p 0)).elim)
        (fun ⟨p, _, hp0, _⟩ ↦ (hp0 (Subsingleton.elim p 0)).elim)⟩

/-- If $S_1$ is a monomial submodule with lower-set $\mathrm{lm}(S_1)$ and $S_1 \cap S_2 = \{0\}$,
then $\mathrm{lm}(S_1) \cap \mathrm{lm}(S_2) = \emptyset$. -/
theorem disjoint_leadingMonomialSet_of_disjoint_of_isLowerSet
    {S₁ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)} (hS₁ : IsMonomialSubspace S₁)
    (hlow : IsLowerSet (leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g))))
    (hdisj : Disjoint S₁ S₂) : Disjoint (leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)))
      (leadingMonomialSet (S₂ : Set (MatrixNCPoly R ν ℓ g))) :=
  Set.disjoint_iff.mpr fun _ ⟨hm₁, hm₂⟩ ↦ by
    rcases mem_leadingMonomialSet_iff.mp hm₂ with ⟨p, hp₂, hp0, hpm⟩
    exact hp0 (Submodule.disjoint_def.mp hdisj p
      (hS₁.mem_iff_monomialSupport_subset.mpr fun _ hm' ↦
        hlow (hpm ▸ le_leadingMonomial_of_mem_support hp0 hm') hm₁) hp₂)

/-- If $S_1$ is a monomial submodule with lower-set $\mathrm{lm}(S_1)$, then
$\mathrm{lm}(S_1) \cap \mathrm{lm}(S_2) = \emptyset \iff S_1 \cap S_2 = \{0\}$. -/
theorem disjoint_leadingMonomialSet_iff_disjoint_of_isLowerSet
    {S₁ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)} (hS₁ : IsMonomialSubspace S₁)
    (hlow : IsLowerSet (leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)))) :
    Disjoint (leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)))
        (leadingMonomialSet (S₂ : Set (MatrixNCPoly R ν ℓ g))) ↔ Disjoint S₁ S₂ :=
  ⟨disjoint_of_disjoint_leadingMonomialSet,
    disjoint_leadingMonomialSet_of_disjoint_of_isLowerSet hS₁ hlow⟩

/-- If $S_1$ is a monomial submodule with lower-set $\mathrm{lm}(S_1)$ and $S_1 \cap S_2 = \{0\}$,
then $\mathrm{lm}(S_1 + S_2) = \mathrm{lm}(S_1) \cup \mathrm{lm}(S_2)$. -/
theorem leadingMonomialSet_sup_of_disjoint_of_isLowerSet
    {S₁ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)} (hS₁ : IsMonomialSubspace S₁)
    (hlow : IsLowerSet (leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g))))
    (hdisj : Disjoint S₁ S₂) :
    leadingMonomialSet ((S₁ ⊔ S₂ : Submodule R (MatrixNCPoly R ν ℓ g)) :
      Set (MatrixNCPoly R ν ℓ g)) = leadingMonomialSet (S₁ : Set (MatrixNCPoly R ν ℓ g)) ∪
        leadingMonomialSet (S₂ : Set (MatrixNCPoly R ν ℓ g)) :=
  leadingMonomialSet_sup_of_disjoint_leadingMonomialSet
    (disjoint_leadingMonomialSet_of_disjoint_of_isLowerSet hS₁ hlow hdisj)
end DirectSumSemiring

section DirectSumWitness
attribute [local instance] MatrixMonomial.degLexLinearOrder

/-- Under $\le_{\mathrm{deglex}}$ on $\mathcal{M}^{2 \times 2}$ at $g = 2$, the $\mathbb{Z}$-spans
of $E_{0, 1} \otimes x_0$ and $E_{1, 0} \otimes x_1$ have disjoint leading monomial sets and are
disjoint submodules. -/
lemma disjoint_leadingMonomialSet_int_span_offDiag_monomials :
    Disjoint
      (leadingMonomialSet
        ((Submodule.span ℤ {(⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ} :
          Submodule ℤ (MatrixNCPoly ℤ 2 2 2)) : Set (MatrixNCPoly ℤ 2 2 2)))
      (leadingMonomialSet
        ((Submodule.span ℤ {(⟨1, 0, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ} :
          Submodule ℤ (MatrixNCPoly ℤ 2 2 2)) : Set (MatrixNCPoly ℤ 2 2 2))) ∧
    Disjoint
      (Submodule.span ℤ {(⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ})
      (Submodule.span ℤ {(⟨1, 0, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ}) := by
  have hlm :
      Disjoint
        (leadingMonomialSet
          ((Submodule.span ℤ {(⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ} :
            Submodule ℤ (MatrixNCPoly ℤ 2 2 2)) : Set (MatrixNCPoly ℤ 2 2 2)))
        (leadingMonomialSet
          ((Submodule.span ℤ {(⟨1, 0, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ} :
            Submodule ℤ (MatrixNCPoly ℤ 2 2 2)) : Set (MatrixNCPoly ℤ 2 2 2))) := by
    rw [← Set.image_singleton (f := MatrixMonomial.toMatrixPoly ℤ),
      ← Set.image_singleton (f := MatrixMonomial.toMatrixPoly ℤ),
      leadingMonomialSet_span_toMatrixPoly ℤ, leadingMonomialSet_span_toMatrixPoly ℤ,
      Set.disjoint_singleton]
    intro h; have hrow := congr_arg MatrixMonomial.row h; simp at hrow
  exact ⟨hlm, disjoint_of_disjoint_leadingMonomialSet hlm⟩
end DirectSumWitness

section CanonicalMonicReductionRing
variable {R : Type*} [Ring R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

/-- Over a nontrivial ring $R$, when $p \in W$ and $m \in \mathrm{lm}(W)$,
$p - \iota_R(m) \in \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$ iff $p$ is monic with
$\mathrm{lm}(p) = m$ and $\mathrm{supp}_{\mathcal{M}}(p) \setminus \{m\} \subseteq
\mathrm{Nlm}(W)$. -/
theorem sub_toMatrixPoly_mem_span_nonLeadingMonomialSet_iff [Nontrivial R]
    {W : Submodule R (MatrixNCPoly R ν ℓ g)} {p : MatrixNCPoly R ν ℓ g} (hpW : p ∈ W)
    {m : NCMonomial ν ℓ g} (hmW : m ∈ leadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g))) :
    p - m.toMatrixPoly R ∈ Submodule.span R
        (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g))) ↔
      ∃ hp : p.IsMonic, p.leadingMonomial hp.ne_zero = m ∧
        ∀ m' ∈ p.monomialSupport, m' ≠ m →
          m' ∈ nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)) := by
  rw [mem_span_toMatrixPoly_iff]
  refine ⟨fun hsupp ↦ ?_, fun ⟨hpM, hlm, hother⟩ m' hm' ↦ ?_⟩
  · have hpm : p.monomialCoeff m = 1 := by
      by_contra hne1
      exact mem_nonLeadingMonomialSet_iff.mp
        (hsupp (mem_monomialSupport_iff_monomialCoeff.mpr (by
          rw [monomialCoeff_sub, monomialCoeff_toMatrixPoly_self R]
          exact sub_ne_zero.mpr hne1)))
        hmW
    have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hpm
    have hother : ∀ m' ∈ p.monomialSupport, m' ≠ m →
        m' ∈ nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)) := fun m' hm' hne ↦
      hsupp (Finset.mem_coe.mpr (mem_monomialSupport_iff_monomialCoeff.mpr (by
        rw [monomialCoeff_sub, monomialCoeff_toMatrixPoly_of_ne R hne.symm, sub_zero]
        exact mem_monomialSupport_iff_monomialCoeff.mp hm')))
    have hlm : p.leadingMonomial hp0 = m := by
      by_contra hne
      exact mem_nonLeadingMonomialSet_iff.mp
        (hother _ (p.leadingMonomial_mem_support hp0) hne)
        (leadingMonomial_mem_leadingMonomialSet hpW hp0)
    exact ⟨isMonic_iff.mpr ⟨hp0, by rw [leadingCoeff_eq_monomialCoeff, hlm, hpm]⟩, hlm, hother⟩
  · rw [Finset.mem_coe, mem_monomialSupport_iff_monomialCoeff, monomialCoeff_sub] at hm'
    by_cases hEq : m' = m
    · subst hEq; rw [monomialCoeff_toMatrixPoly_self R, ← hlm, ← leadingCoeff_eq_monomialCoeff,
        hpM.leadingCoeff_eq_one, sub_self] at hm'; exact (hm' rfl).elim
    · rw [monomialCoeff_toMatrixPoly_of_ne R (Ne.symm hEq), sub_zero] at hm'
      exact hother m' (mem_monomialSupport_iff_monomialCoeff.mpr hm') hEq

/-- Over any ring $R$, in any subtraction-closed subset $W$, at most one monic $p \in W$ has a
given leading monomial with remaining support in $\mathrm{Nlm}(W)$. -/
theorem eq_of_isMonic_of_leadingMonomial_eq_of_nonLeadingMonomialSet
    {W : Set (MatrixNCPoly R ν ℓ g)} (hsub_mem : ∀ {a b}, a ∈ W → b ∈ W → a - b ∈ W)
    {p₁ p₂ : MatrixNCPoly R ν ℓ g} (hp₁W : p₁ ∈ W) (hp₂W : p₂ ∈ W)
    (hp₁M : p₁.IsMonic) (hp₂M : p₂.IsMonic)
    (hlm : p₁.leadingMonomial hp₁M.ne_zero = p₂.leadingMonomial hp₂M.ne_zero)
    (hother₁ : ∀ m' ∈ p₁.monomialSupport, m' ≠ p₁.leadingMonomial hp₁M.ne_zero →
      m' ∈ nonLeadingMonomialSet W)
    (hother₂ : ∀ m' ∈ p₂.monomialSupport, m' ≠ p₂.leadingMonomial hp₂M.ne_zero →
      m' ∈ nonLeadingMonomialSet W) : p₁ = p₂ := by
  by_contra hne; have hsub : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hm₀_lt : (p₁ - p₂).leadingMonomial hsub < p₁.leadingMonomial hp₁M.ne_zero :=
    leadingMonomial_sub_lt_of_isMonic hp₁M hp₂M hlm hsub
  have hm₀_W := leadingMonomial_mem_leadingMonomialSet (hsub_mem hp₁W hp₂W) hsub
  rcases Finset.mem_union.mp
      (monomialSupport_sub_subset p₁ p₂ ((p₁ - p₂).leadingMonomial_mem_support hsub)) with hm₁ | hm₂
  · exact mem_nonLeadingMonomialSet_iff.mp (hother₁ _ hm₁ hm₀_lt.ne) hm₀_W
  · rw [hlm] at hm₀_lt
    exact mem_nonLeadingMonomialSet_iff.mp (hother₂ _ hm₂ hm₀_lt.ne) hm₀_W
end CanonicalMonicReductionRing

section ComplementaryDirectSumDivisionRing
variable {R : Type*} [DivisionRing R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]
  [WellFoundedLT (NCMonomial ν ℓ g)]

/-- Over a division ring $R$ with well-founded `<`, every $R$-subspace $W$ satisfies
$W + \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W))) = R^{\nu \times \ell}\langle x, x^* \rangle$. -/
theorem sup_span_nonLeadingMonomialSet_eq_top (W : Submodule R (MatrixNCPoly R ν ℓ g)) :
    W ⊔ Submodule.span R
      (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g))) =
        ⊤ := by
  let N := Submodule.span R
    (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)))
  have hmain : ∀ m : NCMonomial ν ℓ g, ∀ p : MatrixNCPoly R ν ℓ g, ∀ hp : p ≠ 0,
      p.leadingMonomial hp = m → p ∈ W ⊔ N := fun m ↦ by
    induction m using WellFoundedLT.induction with
    | ind m ih =>
      intro p hp hpm; by_cases hmW : m ∈ leadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g))
      · rcases mem_leadingMonomialSet_submodule_iff_exists_isMonic.mp hmW with ⟨w, hwW, hwM, hwm⟩
        let q : MatrixNCPoly R ν ℓ g := p.leadingCoeff hp • w
        have hq : q ≠ 0 := smul_ne_zero (p.leadingCoeff_ne_zero hp) hwM.ne_zero
        have hqW : q ∈ W := W.smul_mem _ hwW
        have hlm : p.leadingMonomial hp = q.leadingMonomial hq := by
          rw [leadingMonomial_smul (p.leadingCoeff_ne_zero hp) hwM.ne_zero, hwm, hpm]
        have hlc : p.leadingCoeff hp = q.leadingCoeff hq := by
          rw [leadingCoeff_smul (p.leadingCoeff_ne_zero hp) hwM.ne_zero, hwM.leadingCoeff_eq_one,
            mul_one]
        by_cases hsub : p - q = 0
        · rw [sub_eq_zero.mp hsub]; exact Submodule.mem_sup_left hqW
        · simpa using Submodule.add_mem _ (Submodule.mem_sup_left hqW) (ih _ (hpm ▸
            leadingMonomial_sub_lt_of_leadingMonomial_eq_of_leadingCoeff_eq hp hq hlm hlc hsub)
            (p - q) hsub rfl)
      · have hlt_N : p.leadingTerm hp ∈ N := by
          rw [leadingTerm_def]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨m, mem_nonLeadingMonomialSet_iff.mpr hmW, hpm ▸ rfl⟩)
        by_cases hsub : p - p.leadingTerm hp = 0
        · rw [sub_eq_zero.mp hsub]; exact Submodule.mem_sup_right hlt_N
        · rw [p.eq_leadingTerm_add_sub hp]
          exact Submodule.add_mem _ (Submodule.mem_sup_right hlt_N)
            (ih _ (hpm ▸ p.leadingMonomial_sub_leadingTerm_lt hp hsub) _ hsub rfl)
  exact eq_top_iff.mpr fun p _ ↦ (em (p = 0)).elim (fun hp ↦ hp ▸ Submodule.zero_mem _)
    fun hp ↦ hmain (p.leadingMonomial hp) p hp rfl

/-- Over a division ring $R$ with well-founded `<`, every $R$-subspace $W$ satisfies
$R^{\nu \times \ell}\langle x, x^* \rangle = W \oplus \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$. -/
theorem isCompl_span_nonLeadingMonomialSet (W : Submodule R (MatrixNCPoly R ν ℓ g)) :
    IsCompl W (Submodule.span R
      (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)))) :=
  ⟨disjoint_span_nonLeadingMonomialSet W,
    codisjoint_iff.mpr (sup_span_nonLeadingMonomialSet_eq_top W)⟩

/-- Over a division ring $R$ with well-founded `<`, for every $R$-subspace $W$ and $q$, there
exists a unique $p \in W$ such that $p - q \in \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$. -/
theorem existsUnique_mem_and_sub_mem_span_nonLeadingMonomialSet
    (W : Submodule R (MatrixNCPoly R ν ℓ g)) (q : MatrixNCPoly R ν ℓ g) :
    ∃! p : MatrixNCPoly R ν ℓ g, p ∈ W ∧ p - q ∈ Submodule.span R
      (MatrixMonomial.toMatrixPoly R ''
        nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g))) := by
  let N := Submodule.span R
    (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)))
  have htop : q ∈ W ⊔ N := by rw [sup_span_nonLeadingMonomialSet_eq_top W]; trivial
  rcases Submodule.mem_sup.mp htop with ⟨p, hpW, r, hrN, hpr⟩
  have hsub : p - q ∈ N := (show p - q = -r by rw [← hpr, sub_add_cancel_left]) ▸ N.neg_mem hrN
  exact ⟨p, ⟨hpW, hsub⟩, fun p' ⟨hp'W, hp'N⟩ ↦ sub_eq_zero.mp
    (Submodule.disjoint_def.mp (disjoint_span_nonLeadingMonomialSet W) (p' - p)
      (W.sub_mem hp'W hpW) ((show p' - p = (p' - q) - (p - q) by abel) ▸ N.sub_mem hp'N hsub))⟩

/-- The unique normal-form projection of $q \in R^{\nu \times \ell}\langle x, x^* \rangle$ onto an
$R$-subspace $W$ along $\mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$. -/
noncomputable def normalFormProj (W : Submodule R (MatrixNCPoly R ν ℓ g))
    (q : MatrixNCPoly R ν ℓ g) : MatrixNCPoly R ν ℓ g :=
  (existsUnique_mem_and_sub_mem_span_nonLeadingMonomialSet W q).choose

/-- Definitional unfolding of `MatrixNCPoly.normalFormProj`. -/
lemma normalFormProj_def (W : Submodule R (MatrixNCPoly R ν ℓ g)) (q : MatrixNCPoly R ν ℓ g) :
    normalFormProj W q =
      (existsUnique_mem_and_sub_mem_span_nonLeadingMonomialSet W q).choose := by rfl

/-- Specification of `MatrixNCPoly.normalFormProj W q`: membership in $W$ and difference in
$\mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$. -/
lemma normalFormProj_spec (W : Submodule R (MatrixNCPoly R ν ℓ g)) (q : MatrixNCPoly R ν ℓ g) :
    normalFormProj W q ∈ W ∧ normalFormProj W q - q ∈ Submodule.span R
      (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g))) :=
  (existsUnique_mem_and_sub_mem_span_nonLeadingMonomialSet W q).choose_spec.1

/-- The normal-form projection `normalFormProj W q` belongs to $W$. -/
@[simp] lemma normalFormProj_mem (W : Submodule R (MatrixNCPoly R ν ℓ g))
    (q : MatrixNCPoly R ν ℓ g) : normalFormProj W q ∈ W := (normalFormProj_spec W q).1

/-- The difference `normalFormProj W q - q` lies in
$\mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$. -/
lemma normalFormProj_sub_mem (W : Submodule R (MatrixNCPoly R ν ℓ g)) (q : MatrixNCPoly R ν ℓ g) :
    normalFormProj W q - q ∈ Submodule.span R
      (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g))) :=
  (normalFormProj_spec W q).2

/-- Uniqueness characterization of `MatrixNCPoly.normalFormProj W q`: any $p \in W$ with
$p - q \in \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(W)))$ equals `normalFormProj W q`. -/
lemma eq_normalFormProj_of_mem_of_sub_mem {W : Submodule R (MatrixNCPoly R ν ℓ g)}
    {p q : MatrixNCPoly R ν ℓ g} (hpW : p ∈ W) (hsub : p - q ∈ Submodule.span R
      (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)))) :
    p = normalFormProj W q :=
  (existsUnique_mem_and_sub_mem_span_nonLeadingMonomialSet W q).choose_spec.2 p ⟨hpW, hsub⟩

/-- On elements $q \in W$, `normalFormProj W` acts as the identity. -/
@[simp, grind =] lemma normalFormProj_eq_self {W : Submodule R (MatrixNCPoly R ν ℓ g)}
    {q : MatrixNCPoly R ν ℓ g} (hq : q ∈ W) : normalFormProj W q = q :=
  (eq_normalFormProj_of_mem_of_sub_mem hq (by rw [sub_self]; exact Submodule.zero_mem _)).symm

/-- `normalFormProj W 0 = 0`. -/
@[grind =] lemma normalFormProj_zero (W : Submodule R (MatrixNCPoly R ν ℓ g)) :
    normalFormProj W 0 = 0 := normalFormProj_eq_self W.zero_mem

/-- Over a division ring $R$ with well-founded `<`, for every $R$-subspace $W$ and
$m \in \mathrm{lm}(W)$, there exists a monic $p \in W$ with $\mathrm{lm}(p) = m$ and
$\mathrm{supp}_{\mathcal{M}}(p) \setminus \{m\} \subseteq \mathrm{Nlm}(W)$. -/
theorem exists_isMonic_leadingMonomial_eq_and_nonLeadingMonomialSet
    {W : Submodule R (MatrixNCPoly R ν ℓ g)} {m : NCMonomial ν ℓ g}
    (hmW : m ∈ leadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g))) :
    ∃ p ∈ W, ∃ hp : p.IsMonic, p.leadingMonomial hp.ne_zero = m ∧
      ∀ m' ∈ p.monomialSupport, m' ≠ m →
        m' ∈ nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)) :=
  ⟨normalFormProj W (m.toMatrixPoly R), normalFormProj_mem W _,
    (sub_toMatrixPoly_mem_span_nonLeadingMonomialSet_iff (normalFormProj_mem W _) hmW).mp
      (normalFormProj_sub_mem W _)⟩

/-- Over a division ring $R$ with well-founded `<`, for every $R$-subspace $W$ and
$m \in \mathrm{lm}(W)$, there exists a unique $p \in W$ that is monic with $\mathrm{lm}(p) = m$ and
$\mathrm{supp}_{\mathcal{M}}(p) \setminus \{m\} \subseteq \mathrm{Nlm}(W)$. -/
theorem existsUnique_isMonic_leadingMonomial_eq_and_nonLeadingMonomialSet
    {W : Submodule R (MatrixNCPoly R ν ℓ g)} {m : NCMonomial ν ℓ g}
    (hmW : m ∈ leadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g))) :
    ∃! p : MatrixNCPoly R ν ℓ g, p ∈ W ∧ ∃ hp : p.IsMonic,
      p.leadingMonomial hp.ne_zero = m ∧
        ∀ m' ∈ p.monomialSupport, m' ≠ m →
          m' ∈ nonLeadingMonomialSet (W : Set (MatrixNCPoly R ν ℓ g)) :=
  ⟨normalFormProj W (m.toMatrixPoly R), ⟨normalFormProj_mem W _,
    (sub_toMatrixPoly_mem_span_nonLeadingMonomialSet_iff (normalFormProj_mem W _) hmW).mp
      (normalFormProj_sub_mem W _)⟩, fun _ ⟨hpW, hpM⟩ ↦ eq_normalFormProj_of_mem_of_sub_mem hpW
    ((sub_toMatrixPoly_mem_span_nonLeadingMonomialSet_iff hpW hmW).mpr hpM)⟩
end ComplementaryDirectSumDivisionRing

end MatrixNCPoly

end PaperLib
