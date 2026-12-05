module

public import PaperLib.RingTheory.Groebner.LeadingMonomial
public import PaperLib.RingTheory.Groebner.MonomialOrder

import PaperLib.RingTheory.Groebner.LeftAction
import PaperLib.RingTheory.Groebner.MonomialDirectSum

/-!
# Noncommutative Left Gröbner Bases and Green's Proposition

This module develops left Gröbner bases (`MatrixNCPoly.IsLeftGrobnerBasis`) and reduced left
Gröbner bases (`MatrixNCPoly.IsReducedLeftGrobnerBasis`) for arbitrary left
$R\langle x, x^* \rangle$-submodules $I \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$
(`Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)`), culminating in Green's Proposition over
division rings under left admissible monomial orders (`MatrixMonomial.IsLeftAdmissibleOrder`):
unconditional existence of left Gröbner bases, left-module generation, complementary left-module
direct-sum decomposition via non-leading monomials, and existence and uniqueness of reduced left
Gröbner bases (`MatrixNCPoly.reducedLeftGrobnerBasis`).

## Main declarations

- `PaperLib.MatrixNCPoly.IsLeftGrobnerBasis`,
  `PaperLib.MatrixNCPoly.isLeftGrobnerBasis_iff_rightDivides`,
  `PaperLib.MatrixNCPoly.isLeftGrobnerBasis_coe`,
  `PaperLib.MatrixNCPoly.isLeftGrobnerBasis_image_toMatrixPoly`,
  `PaperLib.MatrixNCPoly.isLeftGrobnerBasis_setOf_isMonic`,
  `PaperLib.MatrixNCPoly.exists_isLeftGrobnerBasis`: left Gröbner bases, right-divisibility
  characterization over semirings, monomial left Gröbner bases, and unconditional existence over
  division rings.
- `PaperLib.MatrixNCPoly.IsLeftGrobnerBasis.span_eq`,
  `PaperLib.MatrixNCPoly.sup_span_nonLeadingMonomialSet_restrictScalars_eq_top`,
  `PaperLib.MatrixNCPoly.isCompl_restrictScalars_span_nonLeadingMonomialSet`, and
  `PaperLib.MatrixNCPoly.existsUnique_mem_isMonic_leadingMonomial_eq_and_nonLeadingMonomialSet`
  — Green's left-module generation, complementary normal-form decomposition
  $R^{\nu \times \ell}\langle x, x^* \rangle = I \oplus \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(I)))$,
  and unique reduced monic elements over division rings.
- `PaperLib.MatrixNCPoly.IsReducedLeftGrobnerBasis`,
  `PaperLib.MatrixNCPoly.minimalLeadingMonomialSet`,
  `PaperLib.MatrixNCPoly.reducedLeftGrobnerBasis`: reduced left Gröbner bases, minimal leading
  monomials $\mathrm{Min}(\mathrm{lm}(S))$ under right divisibility, and the canonical reduced left
  Gröbner basis $\mathcal{G}_{\mathrm{red}}(I)$.
- `PaperLib.MatrixNCPoly.exists_mem_minimalLeadingMonomialSet_rightDivides`,
  `PaperLib.MatrixNCPoly.IsReducedLeftGrobnerBasis.leadingMonomialSet_eq_minimalLeadingMonomialSet`,
  `PaperLib.MatrixNCPoly.IsReducedLeftGrobnerBasis.subset_reducedLeftGrobnerBasis`,
  `PaperLib.MatrixNCPoly.IsReducedLeftGrobnerBasis.eq_reducedLeftGrobnerBasis`,
  `PaperLib.MatrixNCPoly.isReducedLeftGrobnerBasis_reducedLeftGrobnerBasis`,
  `PaperLib.MatrixNCPoly.isReducedLeftGrobnerBasis_iff_eq_reducedLeftGrobnerBasis`,
  `PaperLib.MatrixNCPoly.existsUnique_isReducedLeftGrobnerBasis`: minimal right-divisor existence,
  inclusion over semirings, uniqueness over rings, and existence and uniqueness of reduced left
  Gröbner bases over division rings.
- `PaperLib.MatrixNCPoly.isReducedLeftGrobnerBasis_image_toMatrixPoly`,
  `PaperLib.MatrixNCPoly.offDiagAntichain`, `PaperLib.MatrixNCPoly.offDiagTwoGenSubmodule`,
  `PaperLib.MatrixNCPoly.reducedLeftGrobnerBasis_rat_offDiagTwoGenSubmodule_eq`: antichain reduced
  left Gröbner bases, sharpness of the distinctness guard in reducedness, and concrete off-diagonal
  witnesses in $\mathcal{M}^{2 \times 2}$ over $\mathbb{Z}$ and $\mathbb{Q}$.
-/

public section

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

namespace MatrixNCPoly

section LeftGrobnerBasisSemiring
variable {R : Type*} [Semiring R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

/-- Over any semiring $R$, a subset $\mathcal{G} \subseteq R^{\nu \times \ell}\langle x, x^*
\rangle$ is a left Gröbner basis of a left $R\langle x, x^* \rangle$-submodule $I$ if
$\mathcal{G} \subseteq I$ and $\mathrm{Span}_{R\langle x, x^* \rangle}(\iota_R(\mathrm{lm}
(\mathcal{G}))) = \mathrm{Span}_{R\langle x, x^* \rangle}(\iota_R(\mathrm{lm}(I)))$. -/
def IsLeftGrobnerBasis (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g))
    (G : Set (MatrixNCPoly R ν ℓ g)) : Prop :=
  G ⊆ (I : Set (MatrixNCPoly R ν ℓ g)) ∧
    Submodule.span (FreeStarPoly R g) (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet G) =
      Submodule.span (FreeStarPoly R g)
        (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)))

/-- Definitional unfolding of `MatrixNCPoly.IsLeftGrobnerBasis`. -/
lemma isLeftGrobnerBasis_def (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g))
    (G : Set (MatrixNCPoly R ν ℓ g)) :
    IsLeftGrobnerBasis I G = (G ⊆ (I : Set (MatrixNCPoly R ν ℓ g)) ∧
      Submodule.span (FreeStarPoly R g) (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet G) =
        Submodule.span (FreeStarPoly R g)
          (MatrixMonomial.toMatrixPoly R ''
            leadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)))) := by rfl

/-- Characterization of `MatrixNCPoly.IsLeftGrobnerBasis I G`. -/
@[grind =] lemma isLeftGrobnerBasis_iff
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)} :
    IsLeftGrobnerBasis I G ↔ G ⊆ (I : Set (MatrixNCPoly R ν ℓ g)) ∧
      Submodule.span (FreeStarPoly R g) (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet G) =
        Submodule.span (FreeStarPoly R g)
          (MatrixMonomial.toMatrixPoly R ''
            leadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g))) := Iff.rfl

/-- Every left Gröbner basis of $I$ is contained in $I$. -/
lemma IsLeftGrobnerBasis.subset {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)}
    {G : Set (MatrixNCPoly R ν ℓ g)} (hG : IsLeftGrobnerBasis I G) :
    G ⊆ (I : Set (MatrixNCPoly R ν ℓ g)) := hG.1

/-- For a left Gröbner basis $\mathcal{G}$ of $I$,
$\mathrm{Span}_{R\langle x, x^* \rangle}(\iota_R(\mathrm{lm}(\mathcal{G}))) =
\mathrm{Span}_{R\langle x, x^* \rangle}(\iota_R(\mathrm{lm}(I)))$. -/
lemma IsLeftGrobnerBasis.span_leadingMonomialSet_eq
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsLeftGrobnerBasis I G) :
    Submodule.span (FreeStarPoly R g) (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet G) =
      Submodule.span (FreeStarPoly R g)
        (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g))) :=
  hG.2

/-- Over any semiring $R$, $\mathcal{G}$ is a left Gröbner basis of $I$ iff $\mathcal{G} \subseteq
I$ and for every nonzero $p \in I$ there exists a nonzero $g_0 \in \mathcal{G}$ such that
$\mathrm{lm}(g_0) \mid_{\mathrm{r}} \mathrm{lm}(p)$. -/
theorem isLeftGrobnerBasis_iff_rightDivides
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)} :
    IsLeftGrobnerBasis I G ↔ G ⊆ (I : Set (MatrixNCPoly R ν ℓ g)) ∧
      ∀ p ∈ I, ∀ hp : p ≠ 0, ∃ g₀ ∈ G, ∃ hg₀ : g₀ ≠ 0,
        (g₀.leadingMonomial hg₀).RightDivides (p.leadingMonomial hp) := by
  by_cases hR : Nontrivial R
  · refine and_congr_right fun hGI ↦ ?_
    have hle : Submodule.span (FreeStarPoly R g)
        (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet G) ≤
      Submodule.span (FreeStarPoly R g)
        (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g))) :=
      Submodule.span_mono (Set.image_mono (leadingMonomialSet_mono hGI))
    refine ⟨fun hEq p hpI hp ↦ ?_, fun hdiv ↦ le_antisymm hle ?_⟩
    · have hmem : (p.leadingMonomial hp).toMatrixPoly R ∈ Submodule.span (FreeStarPoly R g)
          (MatrixMonomial.toMatrixPoly R '' leadingMonomialSet G) :=
        hEq ▸ Submodule.subset_span
          ⟨p.leadingMonomial hp, leadingMonomial_mem_leadingMonomialSet hpI hp, rfl⟩
      rcases (toMatrixPoly_mem_span_ncPoly_image_iff R).mp hmem with ⟨_, hmG, hd⟩
      rcases mem_leadingMonomialSet_iff.mp hmG with ⟨g₀, hg₀G, hg₀, rfl⟩
      exact ⟨g₀, hg₀G, hg₀, hd⟩
    · rw [Submodule.span_le]
      rintro _ ⟨_, hmI, rfl⟩
      rcases mem_leadingMonomialSet_iff.mp hmI with ⟨p, hpI, hp, rfl⟩
      rcases hdiv p hpI hp with ⟨g₀, hg₀G, hg₀, hdiv₀⟩
      exact (toMatrixPoly_mem_span_ncPoly_image_iff R).mpr
        ⟨g₀.leadingMonomial hg₀, leadingMonomial_mem_leadingMonomialSet hg₀G hg₀, hdiv₀⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact ⟨fun ⟨hGI, _⟩ ↦ ⟨hGI, fun p _ hp ↦ (hp (Subsingleton.elim p 0)).elim⟩,
      fun ⟨hGI, _⟩ ↦ ⟨hGI, Subsingleton.elim _ _⟩⟩

/-- Over any semiring $R$, if $\mathcal{G}$ is a left Gröbner basis of $I$, then every nonzero
$p \in I$ has $\mathrm{lm}(g_0) \mid_{\mathrm{r}} \mathrm{lm}(p)$ for some nonzero
$g_0 \in \mathcal{G}$. -/
theorem IsLeftGrobnerBasis.exists_rightDivides_leadingMonomial
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsLeftGrobnerBasis I G) {p : MatrixNCPoly R ν ℓ g} (hpI : p ∈ I) (hp : p ≠ 0) :
    ∃ g₀ ∈ G, ∃ hg₀ : g₀ ≠ 0, (g₀.leadingMonomial hg₀).RightDivides (p.leadingMonomial hp) :=
  (isLeftGrobnerBasis_iff_rightDivides.mp hG).2 p hpI hp

/-- Over any semiring $R$, every left submodule $I$ is a left Gröbner basis of itself. -/
@[simp] lemma isLeftGrobnerBasis_coe (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    IsLeftGrobnerBasis I (I : Set (MatrixNCPoly R ν ℓ g)) := ⟨Set.Subset.rfl, rfl⟩

variable (R) in
/-- Over any semiring $R$, for any $M \subseteq \mathcal{M}^{\nu \times \ell}$, $\iota_R(M)$ is a
left Gröbner basis of $\mathrm{Span}_{R\langle x, x^* \rangle}(\iota_R(M))$. -/
theorem isLeftGrobnerBasis_image_toMatrixPoly (M : Set (NCMonomial ν ℓ g)) :
    IsLeftGrobnerBasis (Submodule.span (FreeStarPoly R g) (MatrixMonomial.toMatrixPoly R '' M))
      (MatrixMonomial.toMatrixPoly R '' M) := by
  by_cases hR : Nontrivial R
  · rw [isLeftGrobnerBasis_iff_rightDivides]
    refine ⟨Submodule.subset_span, fun p hpI hp ↦ ?_⟩
    have hp_mem : p ∈ Submodule.span R
        (MatrixMonomial.toMatrixPoly R '' {m : NCMonomial ν ℓ g | ∃ m₀ ∈ M, m₀.RightDivides m}) :=
      (restrictScalars_span_ncPoly_toMatrixPoly R M) ▸ hpI
    rcases mem_span_toMatrixPoly_iff.mp hp_mem (p.leadingMonomial_mem_support hp) with
      ⟨m₀, hm₀M, hdiv⟩
    exact ⟨m₀.toMatrixPoly R, ⟨m₀, hm₀M, rfl⟩, m₀.toMatrixPoly_ne_zero R, by simpa using hdiv⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact ⟨Submodule.subset_span, Subsingleton.elim _ _⟩

variable (R) in
/-- Over any semiring $R$, $\emptyset$ is a left Gröbner basis of the zero left submodule `⊥`. -/
@[simp] lemma isLeftGrobnerBasis_empty_bot :
    IsLeftGrobnerBasis (⊥ : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) ∅ := by
  rw [isLeftGrobnerBasis_iff]
  have hbot : ((⊥ : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
      Set (MatrixNCPoly R ν ℓ g)) = {0} := by ext p; simp
  rw [leadingMonomialSet_empty, hbot, leadingMonomialSet_singleton_zero]
  exact ⟨Set.empty_subset _, rfl⟩

variable (R) in
/-- Over a nontrivial semiring $R$, when $\nu, \ell \ge 1$, $\emptyset$ is not a left Gröbner basis
of `⊤`. -/
lemma not_isLeftGrobnerBasis_empty_top [Nontrivial R] [NeZero ν] [NeZero ℓ] :
    ¬ IsLeftGrobnerBasis (⊤ : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) ∅ := by
  intro h
  let m₀ : NCMonomial ν ℓ g := ⟨0, 0, 1⟩
  rcases h.exists_rightDivides_leadingMonomial (p := m₀.toMatrixPoly R) trivial
    (m₀.toMatrixPoly_ne_zero R) with ⟨_, hg₀, _⟩
  exact hg₀

/-- Over any semiring $R$, $\mathcal{G} \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$ is a
reduced left Gröbner basis of $I$ if $\mathcal{G}$ is a left Gröbner basis of $I$, every element of
$\mathcal{G}$ is monic, and for all $g_1, g_2 \in \mathcal{G}$ with $g_1 \neq g_2$ and every
$m \in \mathrm{supp}_{\mathcal{M}}(g_2)$, $\mathrm{lm}(g_1) \nmid_{\mathrm{r}} m$. -/
def IsReducedLeftGrobnerBasis (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g))
    (G : Set (MatrixNCPoly R ν ℓ g)) : Prop :=
  IsLeftGrobnerBasis I G ∧ (∀ g₀ ∈ G, g₀.IsMonic) ∧
    ∀ g₁ ∈ G, ∀ hg₁ : g₁ ≠ 0, ∀ g₂ ∈ G, g₁ ≠ g₂ →
      ∀ m ∈ g₂.monomialSupport, ¬ (g₁.leadingMonomial hg₁).RightDivides m

/-- Definitional unfolding of `MatrixNCPoly.IsReducedLeftGrobnerBasis`. -/
lemma isReducedLeftGrobnerBasis_def (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g))
    (G : Set (MatrixNCPoly R ν ℓ g)) :
    IsReducedLeftGrobnerBasis I G = (IsLeftGrobnerBasis I G ∧ (∀ g₀ ∈ G, g₀.IsMonic) ∧
      ∀ g₁ ∈ G, ∀ hg₁ : g₁ ≠ 0, ∀ g₂ ∈ G, g₁ ≠ g₂ →
        ∀ m ∈ g₂.monomialSupport, ¬ (g₁.leadingMonomial hg₁).RightDivides m) := by rfl

/-- Characterization of `MatrixNCPoly.IsReducedLeftGrobnerBasis I G`. -/
@[grind =] lemma isReducedLeftGrobnerBasis_iff
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)} :
    IsReducedLeftGrobnerBasis I G ↔ IsLeftGrobnerBasis I G ∧ (∀ g₀ ∈ G, g₀.IsMonic) ∧
      ∀ g₁ ∈ G, ∀ hg₁ : g₁ ≠ 0, ∀ g₂ ∈ G, g₁ ≠ g₂ →
        ∀ m ∈ g₂.monomialSupport, ¬ (g₁.leadingMonomial hg₁).RightDivides m := Iff.rfl

/-- Every reduced left Gröbner basis of $I$ is a left Gröbner basis of $I$. -/
lemma IsReducedLeftGrobnerBasis.isLeftGrobnerBasis
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G) : IsLeftGrobnerBasis I G := hG.1

/-- Every element of a reduced left Gröbner basis is monic. -/
lemma IsReducedLeftGrobnerBasis.isMonic
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G) {g₀ : MatrixNCPoly R ν ℓ g} (hg₀ : g₀ ∈ G) :
    g₀.IsMonic := hG.2.1 g₀ hg₀

/-- Every element of a reduced left Gröbner basis is nonzero. -/
lemma IsReducedLeftGrobnerBasis.ne_zero
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G) {g₀ : MatrixNCPoly R ν ℓ g} (hg₀ : g₀ ∈ G) :
    g₀ ≠ 0 := (hG.isMonic hg₀).ne_zero

/-- In a reduced left Gröbner basis $\mathcal{G}$, for any $g_1 \neq g_2$ in $\mathcal{G}$,
$\mathrm{lm}(g_1)$ right divides no $m \in \mathrm{supp}_{\mathcal{M}}(g_2)$. -/
lemma IsReducedLeftGrobnerBasis.not_rightDivides_of_ne
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G) {g₁ : MatrixNCPoly R ν ℓ g} (hg₁G : g₁ ∈ G) (hg₁ : g₁ ≠ 0)
    {g₂ : MatrixNCPoly R ν ℓ g} (hg₂G : g₂ ∈ G) (hne : g₁ ≠ g₂)
    {m : NCMonomial ν ℓ g} (hm : m ∈ g₂.monomialSupport) :
    ¬ (g₁.leadingMonomial hg₁).RightDivides m :=
  hG.2.2 g₁ hg₁G hg₁ g₂ hg₂G hne m hm

/-- Over any semiring $R$, `{0}` is never a reduced left Gröbner basis of any left submodule $I$. -/
lemma not_isReducedLeftGrobnerBasis_singleton_zero
    (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    ¬ IsReducedLeftGrobnerBasis I {0} :=
  fun hG ↦ hG.ne_zero (Set.mem_singleton 0) rfl

/-- Over any semiring $R$, if $g_1 \neq g_2$ is omitted from reducedness, any set $\mathcal{G}$ of
monic polynomials satisfying the unguarded condition must be empty. -/
lemma eq_empty_of_forall_isMonic_of_forall_not_rightDivides_self
    {G : Set (MatrixNCPoly R ν ℓ g)} (hmonic : ∀ g₀ ∈ G, g₀.IsMonic)
    (hunreduced : ∀ g₁ ∈ G, ∀ hg₁ : g₁ ≠ 0, ∀ g₂ ∈ G,
      ∀ m ∈ g₂.monomialSupport, ¬ (g₁.leadingMonomial hg₁).RightDivides m) :
    G = ∅ := by
  ext g₀; simp only [Set.mem_empty_iff_false, iff_false]; intro hg₀
  have hg₀_ne : g₀ ≠ 0 := (hmonic g₀ hg₀).ne_zero
  exact hunreduced g₀ hg₀ hg₀_ne g₀ hg₀ (g₀.leadingMonomial hg₀_ne)
    (g₀.leadingMonomial_mem_support hg₀_ne) (MatrixMonomial.RightDivides.refl _)

/-- In any reduced left Gröbner basis $\mathcal{G}$ of $I$, $g_1 \neq g_2$ implies
$\mathrm{lm}(g_1) \nmid_{\mathrm{r}} \mathrm{lm}(g_2)$. -/
theorem IsReducedLeftGrobnerBasis.not_rightDivides_leadingMonomial_of_ne
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G) {g₁ g₂ : MatrixNCPoly R ν ℓ g}
    (hg₁G : g₁ ∈ G) (hg₁ : g₁ ≠ 0) (hg₂G : g₂ ∈ G) (hg₂ : g₂ ≠ 0) (hne : g₁ ≠ g₂) :
    ¬ (g₁.leadingMonomial hg₁).RightDivides (g₂.leadingMonomial hg₂) :=
  hG.not_rightDivides_of_ne hg₁G hg₁ hg₂G hne (g₂.leadingMonomial_mem_support hg₂)

/-- Distinct elements of a reduced left Gröbner basis have distinct leading monomials. -/
theorem IsReducedLeftGrobnerBasis.eq_of_leadingMonomial_eq
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G) {g₁ g₂ : MatrixNCPoly R ν ℓ g}
    (hg₁G : g₁ ∈ G) (hg₁ : g₁ ≠ 0) (hg₂G : g₂ ∈ G) (hg₂ : g₂ ≠ 0)
    (hlm : g₁.leadingMonomial hg₁ = g₂.leadingMonomial hg₂) : g₁ = g₂ := by
  by_contra hne
  exact hG.not_rightDivides_leadingMonomial_of_ne hg₁G hg₁ hg₂G hg₂ hne
    (hlm ▸ MatrixMonomial.RightDivides.refl _)

/-- Minimal leading monomial set $\mathrm{Min}(\mathrm{lm}(S)) :=
\{m \in \mathrm{lm}(S) \mid \forall m' \in \mathrm{lm}(S),\ m' \mid_{\mathrm{r}} m \implies
m' = m\}$ under right divisibility. -/
def minimalLeadingMonomialSet (S : Set (MatrixNCPoly R ν ℓ g)) : Set (NCMonomial ν ℓ g) :=
  {m : NCMonomial ν ℓ g |
    m ∈ leadingMonomialSet S ∧ ∀ m' ∈ leadingMonomialSet S, m'.RightDivides m → m' = m}

/-- Definitional unfolding of `MatrixNCPoly.minimalLeadingMonomialSet`. -/
lemma minimalLeadingMonomialSet_def (S : Set (MatrixNCPoly R ν ℓ g)) :
    minimalLeadingMonomialSet S = {m : NCMonomial ν ℓ g |
      m ∈ leadingMonomialSet S ∧ ∀ m' ∈ leadingMonomialSet S, m'.RightDivides m → m' = m} := by
  rfl

/-- Membership characterization for `MatrixNCPoly.minimalLeadingMonomialSet S`. -/
@[grind =] lemma mem_minimalLeadingMonomialSet_iff {S : Set (MatrixNCPoly R ν ℓ g)}
    {m : NCMonomial ν ℓ g} :
    m ∈ minimalLeadingMonomialSet S ↔
      m ∈ leadingMonomialSet S ∧ ∀ m' ∈ leadingMonomialSet S, m'.RightDivides m → m' = m :=
  Iff.rfl

/-- Every minimal leading monomial of $S$ belongs to $\mathrm{lm}(S)$. -/
lemma minimalLeadingMonomialSet_subset (S : Set (MatrixNCPoly R ν ℓ g)) :
    minimalLeadingMonomialSet S ⊆ leadingMonomialSet S := fun _ hm ↦ hm.1

/-- Canonical reduced left Gröbner basis $\mathcal{G}_{\mathrm{red}}(I)$ of a left submodule
$I \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$, consisting of all monic $p \in I$ with
$\mathrm{lm}(p) \in \mathrm{Min}(\mathrm{lm}(I))$ and
$\mathrm{supp}_{\mathcal{M}}(p) \setminus \{\mathrm{lm}(p)\} \subseteq \mathrm{Nlm}(I)$. -/
def reducedLeftGrobnerBasis (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    Set (MatrixNCPoly R ν ℓ g) :=
  {p : MatrixNCPoly R ν ℓ g |
    p ∈ I ∧ ∃ hp : p.IsMonic,
      p.leadingMonomial hp.ne_zero ∈ minimalLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)) ∧
        ∀ m' ∈ p.monomialSupport, m' ≠ p.leadingMonomial hp.ne_zero →
          m' ∈ nonLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g))}

/-- Definitional unfolding of `MatrixNCPoly.reducedLeftGrobnerBasis`. -/
lemma reducedLeftGrobnerBasis_def (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    reducedLeftGrobnerBasis I = {p : MatrixNCPoly R ν ℓ g |
      p ∈ I ∧ ∃ hp : p.IsMonic,
        p.leadingMonomial hp.ne_zero ∈ minimalLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)) ∧
          ∀ m' ∈ p.monomialSupport, m' ≠ p.leadingMonomial hp.ne_zero →
            m' ∈ nonLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g))} := by rfl

/-- Membership characterization for `MatrixNCPoly.reducedLeftGrobnerBasis I`. -/
@[grind =] lemma mem_reducedLeftGrobnerBasis_iff
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {p : MatrixNCPoly R ν ℓ g} :
    p ∈ reducedLeftGrobnerBasis I ↔
      p ∈ I ∧ ∃ hp : p.IsMonic,
        p.leadingMonomial hp.ne_zero ∈ minimalLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)) ∧
          ∀ m' ∈ p.monomialSupport, m' ≠ p.leadingMonomial hp.ne_zero →
            m' ∈ nonLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)) := Iff.rfl

/-- The canonical reduced left Gröbner basis $\mathcal{G}_{\mathrm{red}}(I)$ is contained in $I$. -/
lemma reducedLeftGrobnerBasis_subset (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    reducedLeftGrobnerBasis I ⊆ (I : Set (MatrixNCPoly R ν ℓ g)) := fun _ hp ↦ hp.1

/-- Over any semiring $R$, for any $S \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$ and
$m \in \mathrm{lm}(S)$, there exists $m_0 \in \mathrm{Min}(\mathrm{lm}(S))$ such that
$m_0 \mid_{\mathrm{r}} m$. -/
theorem exists_mem_minimalLeadingMonomialSet_rightDivides {S : Set (MatrixNCPoly R ν ℓ g)}
    {m : NCMonomial ν ℓ g} (hm : m ∈ leadingMonomialSet S) :
    ∃ m₀ ∈ minimalLeadingMonomialSet S, m₀.RightDivides m := by
  induction m using MatrixMonomial.instWellFoundedProperRightDivides.induction with
  | h m ih =>
    by_cases hmin : ∀ m' ∈ leadingMonomialSet S, m'.RightDivides m → m' = m
    · exact ⟨m, ⟨hm, hmin⟩, MatrixMonomial.RightDivides.refl m⟩
    · push Not at hmin
      rcases hmin with ⟨m', hm'S, hdiv, hne⟩
      have hprop : m'.ProperRightDivides m :=
        MatrixMonomial.properRightDivides_iff_rightDivides_and_ne.mpr ⟨hdiv, hne.symm⟩
      rcases ih m' hprop hm'S with ⟨m₀, hm₀, hdiv₀⟩
      exact ⟨m₀, hm₀, hdiv₀.trans hdiv⟩

/-- Over any semiring $R$, for any reduced left Gröbner basis $\mathcal{G}$ of $I$,
$\mathrm{lm}(\mathcal{G}) = \mathrm{Min}(\mathrm{lm}(I))$. -/
theorem IsReducedLeftGrobnerBasis.leadingMonomialSet_eq_minimalLeadingMonomialSet
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G) :
    leadingMonomialSet G = minimalLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)) := by
  ext m; simp only [mem_minimalLeadingMonomialSet_iff, mem_leadingMonomialSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g₂, hg₂G, hg₂, rfl⟩
    refine ⟨⟨g₂, hG.isLeftGrobnerBasis.subset hg₂G, hg₂, rfl⟩, ?_⟩
    rintro _ ⟨p, hpI, hp, rfl⟩ hdiv
    rcases hG.isLeftGrobnerBasis.exists_rightDivides_leadingMonomial hpI hp with
      ⟨g₁, hg₁G, hg₁, hdiv₁⟩
    have hEq : g₁ = g₂ := by
      by_contra hne
      exact hG.not_rightDivides_leadingMonomial_of_ne hg₁G hg₁ hg₂G hg₂ hne (hdiv₁.trans hdiv)
    subst hEq; exact MatrixMonomial.RightDivides.antisymm hdiv hdiv₁
  · rintro ⟨⟨p, hpI, hp, rfl⟩, hmin⟩
    rcases hG.isLeftGrobnerBasis.exists_rightDivides_leadingMonomial hpI hp with
      ⟨g₁, hg₁G, hg₁, hdiv₁⟩
    exact ⟨g₁, hg₁G, hg₁, hmin (g₁.leadingMonomial hg₁)
      ⟨g₁, hG.isLeftGrobnerBasis.subset hg₁G, hg₁, rfl⟩ hdiv₁⟩

/-- Over any semiring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$, every
element $g_0$ of a reduced left Gröbner basis $\mathcal{G}$ of $I$ satisfies
$\mathrm{supp}_{\mathcal{M}}(g_0) \setminus \{\mathrm{lm}(g_0)\} \subseteq \mathrm{Nlm}(I)$. -/
theorem IsReducedLeftGrobnerBasis.mem_nonLeadingMonomialSet_of_mem_monomialSupport_of_ne
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G)
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    {g₀ : MatrixNCPoly R ν ℓ g} (hg₀G : g₀ ∈ G) {m : NCMonomial ν ℓ g}
    (hm : m ∈ g₀.monomialSupport) (hne : m ≠ g₀.leadingMonomial (hG.ne_zero hg₀G)) :
    m ∈ nonLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)) := by
  rw [mem_nonLeadingMonomialSet_iff, mem_leadingMonomialSet_iff]
  rintro ⟨p, hpI, hp, rfl⟩
  rcases hG.isLeftGrobnerBasis.exists_rightDivides_leadingMonomial hpI hp with
    ⟨g₁, hg₁G, hg₁, hdiv₁⟩
  have hEq : g₁ = g₀ := by
    by_contra hne_g; exact hG.not_rightDivides_of_ne hg₁G hg₁ hg₀G hne_g hm hdiv₁
  subst hEq
  exact not_lt_of_ge (hadm.le_of_rightDivides hdiv₁)
    (lt_leadingMonomial_of_mem_support_of_ne (hG.ne_zero hg₁G) hm hne)

/-- Over any semiring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$, every
reduced left Gröbner basis $\mathcal{G}$ of $I$ satisfies
$\mathcal{G} \subseteq \mathcal{G}_{\mathrm{red}}(I)$. -/
theorem IsReducedLeftGrobnerBasis.subset_reducedLeftGrobnerBasis
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G)
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g)) :
    G ⊆ reducedLeftGrobnerBasis I := fun _ hpG ↦
  ⟨hG.isLeftGrobnerBasis.subset hpG, hG.isMonic hpG,
    hG.leadingMonomialSet_eq_minimalLeadingMonomialSet ▸
      leadingMonomial_mem_leadingMonomialSet hpG (hG.ne_zero hpG),
    fun _ hm' hne ↦ hG.mem_nonLeadingMonomialSet_of_mem_monomialSupport_of_ne hadm hpG hm' hne⟩

variable (R) in
/-- Over a nontrivial semiring $R$, if $M \subseteq \mathcal{M}^{\nu \times \ell}$ is an antichain
under $\mid_{\mathrm{r}}$, then $\iota_R(M)$ is a reduced left Gröbner basis of
$\mathrm{Span}_{R\langle x, x^* \rangle}(\iota_R(M))$. -/
theorem isReducedLeftGrobnerBasis_image_toMatrixPoly [Nontrivial R] {M : Set (NCMonomial ν ℓ g)}
    (hanti : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ → ¬ m₁.RightDivides m₂) :
    IsReducedLeftGrobnerBasis
      (Submodule.span (FreeStarPoly R g) (MatrixMonomial.toMatrixPoly R '' M))
      (MatrixMonomial.toMatrixPoly R '' M) := by
  refine ⟨isLeftGrobnerBasis_image_toMatrixPoly R M,
    by rintro _ ⟨m₀, _, rfl⟩; exact isMonic_toMatrixPoly R m₀, ?_⟩
  rintro _ ⟨m₁, hm₁M, rfl⟩ _ _ ⟨m₂, hm₂M, rfl⟩ hne m hm
  rw [monomialSupport_toMatrixPoly R, Finset.mem_singleton] at hm
  subst m; rw [leadingMonomial_toMatrixPoly R]
  exact hanti m₁ hm₁M m₂ hm₂M fun hEq ↦ hne (congr_arg (MatrixMonomial.toMatrixPoly R) hEq)
end LeftGrobnerBasisSemiring

section LeftGrobnerBasisRing
variable {R : Type*} [Ring R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

/-- Over any ring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$, any
reduced left Gröbner basis $\mathcal{G}$ of $I$ satisfies
$\mathcal{G} = \mathcal{G}_{\mathrm{red}}(I)$. -/
theorem IsReducedLeftGrobnerBasis.eq_reducedLeftGrobnerBasis
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsReducedLeftGrobnerBasis I G)
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g)) :
    G = reducedLeftGrobnerBasis I := by
  refine Set.Subset.antisymm (hG.subset_reducedLeftGrobnerBasis hadm) ?_
  rintro p ⟨hpI, hpM, hm_min, hother⟩
  rcases mem_leadingMonomialSet_iff.mp
    (hG.leadingMonomialSet_eq_minimalLeadingMonomialSet.symm ▸ hm_min) with ⟨g₀, hg₀G, _, hlm₀⟩
  have hEq : p = g₀ :=
    eq_of_isMonic_of_leadingMonomial_eq_of_nonLeadingMonomialSet
      (fun ha hb ↦ I.sub_mem ha hb) hpI (hG.isLeftGrobnerBasis.subset hg₀G)
      hpM (hG.isMonic hg₀G) hlm₀.symm hother
      (fun m' hm' hne ↦ hG.mem_nonLeadingMonomialSet_of_mem_monomialSupport_of_ne hadm hg₀G hm' hne)
  exact hEq ▸ hg₀G
end LeftGrobnerBasisRing

section LeftGrobnerBasisDivisionRing
variable {R : Type*} [DivisionRing R] {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]

/-- Over a division ring $R$, the set of all monic elements of $I$ is a left Gröbner basis of
$I$. -/
theorem isLeftGrobnerBasis_setOf_isMonic (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    IsLeftGrobnerBasis I {p : MatrixNCPoly R ν ℓ g | p ∈ I ∧ p.IsMonic} := by
  rw [isLeftGrobnerBasis_iff_rightDivides]
  refine ⟨fun _ hp ↦ hp.1, fun p hpI hp ↦ ?_⟩
  refine ⟨p.normalizeMonic hp,
    ⟨by rw [p.normalizeMonic_def hp]; exact (I.restrictScalars R).smul_mem _ hpI,
      p.isMonic_normalizeMonic hp⟩,
    p.normalizeMonic_ne_zero hp, ?_⟩
  rw [p.leadingMonomial_normalizeMonic hp]

/-- Green's Proposition (existence): over any division ring $R$, every left
$R\langle x, x^* \rangle$-submodule $I \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$ admits
a left Gröbner basis. -/
theorem exists_isLeftGrobnerBasis (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    ∃ G : Set (MatrixNCPoly R ν ℓ g), IsLeftGrobnerBasis I G :=
  ⟨{p : MatrixNCPoly R ν ℓ g | p ∈ I ∧ p.IsMonic}, isLeftGrobnerBasis_setOf_isMonic I⟩

/-- Green's left-module generation: over a division ring $R$, under a left admissible order on
$\mathcal{M}^{\nu \times \ell}$, every left Gröbner basis $\mathcal{G}$ of $I$ generates $I$ as a
left $R\langle x, x^* \rangle$-submodule:
$\mathrm{Span}_{R\langle x, x^* \rangle}(\mathcal{G}) = I$. -/
theorem IsLeftGrobnerBasis.span_eq
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)}
    (hG : IsLeftGrobnerBasis I G)
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g)) :
    Submodule.span (FreeStarPoly R g) G = I := by
  refine le_antisymm (Submodule.span_le.mpr hG.subset) ?_
  have hmain : ∀ m : NCMonomial ν ℓ g, ∀ p ∈ I, ∀ hp : p ≠ 0,
      p.leadingMonomial hp = m → p ∈ Submodule.span (FreeStarPoly R g) G := fun m ↦ by
    induction m using hadm.wellFoundedLT.induction with
    | ind m ih =>
      intro p hpI hp hpm
      rcases hG.exists_rightDivides_leadingMonomial hpI hp with ⟨g₀, hg₀G, hg₀, hdiv⟩
      rcases MatrixMonomial.rightDivides_iff.mp hdiv with ⟨w, hw⟩
      let c : R := p.leadingCoeff hp * (g₀.leadingCoeff hg₀)⁻¹
      have hc : c ≠ 0 :=
        mul_ne_zero (p.leadingCoeff_ne_zero hp) (inv_ne_zero (g₀.leadingCoeff_ne_zero hg₀))
      let q : MatrixNCPoly R ν ℓ g := FreeStarPoly.monomial w c • g₀
      have hq : q ≠ 0 := monomial_smul_ne_zero hc hg₀
      have hq_span : q ∈ Submodule.span (FreeStarPoly R g) G :=
        Submodule.smul_mem _ _ (Submodule.subset_span hg₀G)
      have hqI : q ∈ I := Submodule.span_le.mpr hG.subset hq_span
      have hlm_eq : p.leadingMonomial hp = q.leadingMonomial hq := by
        rw [leadingMonomial_monomial_smul hadm w hc hg₀, hw]
      have hlc_eq : p.leadingCoeff hp = q.leadingCoeff hq := by
        rw [leadingCoeff_monomial_smul hadm w hc hg₀]
        exact (inv_mul_cancel_right₀ (g₀.leadingCoeff_ne_zero hg₀) (p.leadingCoeff hp)).symm
      by_cases hsub : p - q = 0
      · rw [sub_eq_zero.mp hsub]; exact hq_span
      · have hlt : (p - q).leadingMonomial hsub < m :=
          hpm ▸ leadingMonomial_sub_lt_of_leadingMonomial_eq_of_leadingCoeff_eq hp hq
            hlm_eq hlc_eq hsub
        simpa using Submodule.add_mem _ hq_span (ih _ hlt (p - q) (I.sub_mem hpI hqI) hsub rfl)
  exact fun p hpI ↦ (em (p = 0)).elim (fun hp ↦ hp ▸ Submodule.zero_mem _)
    fun hp ↦ hmain (p.leadingMonomial hp) p hpI hp rfl

/-- Over a division ring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$, the
underlying $R$-subspace of any left submodule $I$ satisfies
$I + \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(I))) = R^{\nu \times \ell}\langle x, x^* \rangle$. -/
theorem sup_span_nonLeadingMonomialSet_restrictScalars_eq_top
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    I.restrictScalars R ⊔ Submodule.span R
      (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g))) =
        ⊤ :=
  have := hadm.wellFoundedLT
  sup_span_nonLeadingMonomialSet_eq_top (I.restrictScalars R)

/-- Green's left-module direct-sum decomposition: over a division ring $R$, under a left admissible
order on $\mathcal{M}^{\nu \times \ell}$, the underlying $R$-subspace of $I$ and
$\mathrm{Span}_R(\iota_R(\mathrm{Nlm}(I)))$ form an internal direct sum
$R^{\nu \times \ell}\langle x, x^* \rangle = I \oplus \mathrm{Span}_R(\iota_R(\mathrm{Nlm}(I)))$. -/
theorem isCompl_restrictScalars_span_nonLeadingMonomialSet
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    IsCompl (I.restrictScalars R) (Submodule.span R
      (MatrixMonomial.toMatrixPoly R '' nonLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)))) :=
  have := hadm.wellFoundedLT
  isCompl_span_nonLeadingMonomialSet (I.restrictScalars R)

/-- Over a division ring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$, for
every left submodule $I$ and every $m \in \mathrm{lm}(I)$, there exists a unique monic $p \in I$
with $\mathrm{lm}(p) = m$ and
$\mathrm{supp}_{\mathcal{M}}(p) \setminus \{m\} \subseteq \mathrm{Nlm}(I)$. -/
theorem existsUnique_mem_isMonic_leadingMonomial_eq_and_nonLeadingMonomialSet
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {m : NCMonomial ν ℓ g}
    (hmI : m ∈ leadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g))) :
    ∃! p : MatrixNCPoly R ν ℓ g, p ∈ I ∧ ∃ hp : p.IsMonic,
      p.leadingMonomial hp.ne_zero = m ∧
        ∀ m' ∈ p.monomialSupport, m' ≠ m →
          m' ∈ nonLeadingMonomialSet (I : Set (MatrixNCPoly R ν ℓ g)) :=
  have := hadm.wellFoundedLT
  existsUnique_isMonic_leadingMonomial_eq_and_nonLeadingMonomialSet (W := I.restrictScalars R) hmI

/-- Green's Proposition (reduced existence): over any division ring $R$, under a left admissible
order on $\mathcal{M}^{\nu \times \ell}$, $\mathcal{G}_{\mathrm{red}}(I)$ is a reduced left Gröbner
basis of $I$. -/
theorem isReducedLeftGrobnerBasis_reducedLeftGrobnerBasis
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    IsReducedLeftGrobnerBasis I (reducedLeftGrobnerBasis I) := by
  have := hadm.wellFoundedLT
  refine ⟨?_, fun _ hp ↦ hp.2.choose, ?_⟩
  · rw [isLeftGrobnerBasis_iff_rightDivides]
    refine ⟨reducedLeftGrobnerBasis_subset I, fun p hpI hp ↦ ?_⟩
    rcases exists_mem_minimalLeadingMonomialSet_rightDivides
      (leadingMonomial_mem_leadingMonomialSet hpI hp) with ⟨m₀, hm₀, hdiv₀⟩
    obtain ⟨g₀, hg₀I, hg₀M, hlm₀, hother₀⟩ :=
      exists_isMonic_leadingMonomial_eq_and_nonLeadingMonomialSet
        (W := I.restrictScalars R) hm₀.1
    refine ⟨g₀, ⟨hg₀I, hg₀M, hlm₀ ▸ hm₀, fun m' hm' hne ↦ hother₀ m' hm' (hlm₀ ▸ hne)⟩,
      hg₀M.ne_zero, hlm₀ ▸ hdiv₀⟩
  · rintro g₁ ⟨hg₁I, hg₁M, hm₁, hother₁⟩ _ g₂ ⟨hg₂I, hg₂M, hm₂, hother₂⟩ hne m hm hdiv
    by_cases hEq_m : m = g₂.leadingMonomial hg₂M.ne_zero
    · subst hEq_m
      have hlm_eq : g₁.leadingMonomial hg₁M.ne_zero = g₂.leadingMonomial hg₂M.ne_zero :=
        hm₂.2 (g₁.leadingMonomial hg₁M.ne_zero) hm₁.1 hdiv
      exact hne (eq_of_isMonic_of_leadingMonomial_eq_of_nonLeadingMonomialSet
        (fun ha hb ↦ I.sub_mem ha hb) hg₁I hg₂I hg₁M hg₂M hlm_eq hother₁ hother₂)
    · exact mem_nonLeadingMonomialSet_iff.mp (hother₂ m hm hEq_m)
        (mem_leadingMonomialSet_of_rightDivides hadm hm₁.1 hdiv)

/-- Over any division ring $R$, under a left admissible order on $\mathcal{M}^{\nu \times \ell}$,
$\mathcal{G}$ is a reduced left Gröbner basis of $I$ iff $\mathcal{G} =
\mathcal{G}_{\mathrm{red}}(I)$. -/
theorem isReducedLeftGrobnerBasis_iff_eq_reducedLeftGrobnerBasis
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    {I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)} {G : Set (MatrixNCPoly R ν ℓ g)} :
    IsReducedLeftGrobnerBasis I G ↔ G = reducedLeftGrobnerBasis I :=
  ⟨fun hG ↦ hG.eq_reducedLeftGrobnerBasis hadm,
    fun hEq ↦ hEq ▸ isReducedLeftGrobnerBasis_reducedLeftGrobnerBasis hadm I⟩

/-- Green's Proposition (unique reduced left Gröbner basis): over any division ring $R$, under a
left admissible order on $\mathcal{M}^{\nu \times \ell}$, every left
$R\langle x, x^* \rangle$-submodule $I \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$ admits
a unique reduced left Gröbner basis. -/
theorem existsUnique_isReducedLeftGrobnerBasis
    (hadm : MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g))
    (I : Submodule (FreeStarPoly R g) (MatrixNCPoly R ν ℓ g)) :
    ∃! G : Set (MatrixNCPoly R ν ℓ g), IsReducedLeftGrobnerBasis I G :=
  ⟨reducedLeftGrobnerBasis I, isReducedLeftGrobnerBasis_reducedLeftGrobnerBasis hadm I,
    fun _ hG ↦ hG.eq_reducedLeftGrobnerBasis hadm⟩
end LeftGrobnerBasisDivisionRing

section LeftGrobnerBasisWitnesses

/-- Two-element off-diagonal monomial set
$A := \{(0, 1, x_0), (1, 0, x_1)\} \subseteq \mathcal{M}^{2 \times 2}$ at $g = 2$. -/
def offDiagAntichain : Set (NCMonomial 2 2 2) :=
  {⟨0, 1, FreeStarGen.wordX 0⟩, ⟨1, 0, FreeStarGen.wordX 1⟩}

/-- Definitional unfolding of `MatrixNCPoly.offDiagAntichain`. -/
lemma offDiagAntichain_def :
    offDiagAntichain =
      ({⟨0, 1, FreeStarGen.wordX 0⟩, ⟨1, 0, FreeStarGen.wordX 1⟩} :
        Set (NCMonomial 2 2 2)) := by rfl

/-- Membership characterization for `MatrixNCPoly.offDiagAntichain`. -/
@[grind =] lemma mem_offDiagAntichain_iff {m : NCMonomial 2 2 2} :
    m ∈ offDiagAntichain ↔ m = ⟨0, 1, FreeStarGen.wordX 0⟩ ∨ m = ⟨1, 0, FreeStarGen.wordX 1⟩ :=
  Iff.rfl

/-- Left $R\langle x, x^* \rangle$-submodule $I_R := \mathrm{Span}_{R\langle x, x^*
\rangle}(\iota_R(A)) \subseteq R^{2 \times 2}\langle x, x^* \rangle$ ($g = 2$) generated by the
off-diagonal antichain $A = \{(0, 1, x_0), (1, 0, x_1)\}$. -/
noncomputable def offDiagTwoGenSubmodule (R : Type*) [Semiring R] :
    Submodule (FreeStarPoly R 2) (MatrixNCPoly R 2 2 2) :=
  Submodule.span (FreeStarPoly R 2) (MatrixMonomial.toMatrixPoly R '' offDiagAntichain)

/-- Definitional unfolding of `MatrixNCPoly.offDiagTwoGenSubmodule`. -/
lemma offDiagTwoGenSubmodule_def (R : Type*) [Semiring R] :
    offDiagTwoGenSubmodule R =
      Submodule.span (FreeStarPoly R 2) (MatrixMonomial.toMatrixPoly R '' offDiagAntichain) := by
  rfl

/-- The off-diagonal monomial set $A = \{(0, 1, x_0), (1, 0, x_1)\} \subseteq
\mathcal{M}^{2 \times 2}$ ($g = 2$) is an antichain under right divisibility. -/
lemma not_rightDivides_of_mem_offDiagAntichain {m₁ m₂ : NCMonomial 2 2 2}
    (hm₁ : m₁ ∈ offDiagAntichain) (hm₂ : m₂ ∈ offDiagAntichain) (hne : m₁ ≠ m₂) :
    ¬ m₁.RightDivides m₂ := by
  intro hdiv
  rcases MatrixMonomial.rightDivides_iff.mp hdiv with ⟨w, rfl⟩
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with h | h
  · exact hne h.symm
  · have hr := congr_arg MatrixMonomial.row h; simp at hr
  · have hr := congr_arg MatrixMonomial.row h; simp at hr
  · exact hne h.symm

/-- Over a nontrivial semiring $R$, the off-diagonal basis monomials $E_{0, 1} \otimes x_0$ and
$E_{1, 0} \otimes x_1$ in $R^{2 \times 2}\langle x, x^* \rangle$ ($g = 2$) are distinct. -/
lemma offDiag_x0_toMatrixPoly_ne_offDiag_x1_toMatrixPoly (R : Type*) [Semiring R] [Nontrivial R] :
    (⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial 2 2 2).toMatrixPoly R ≠
      (⟨1, 0, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly R := by
  intro hEq
  have hr := congr_arg MatrixMonomial.row (MatrixMonomial.toMatrixPoly_injective R hEq)
  simp at hr

/-- Over any semiring $R$ and under any linear order `inst` on $\mathcal{M}^{2 \times 2}$ ($g = 2$),
$\iota_R(A)$ is a left Gröbner basis of `offDiagTwoGenSubmodule R`. -/
lemma isLeftGrobnerBasis_offDiagAntichain (R : Type*) [Semiring R]
    (inst : LinearOrder (NCMonomial 2 2 2)) :
    @IsLeftGrobnerBasis R _ 2 2 2 inst (offDiagTwoGenSubmodule R)
      (MatrixMonomial.toMatrixPoly R '' offDiagAntichain) := by
  let _ : LinearOrder (NCMonomial 2 2 2) := inst
  exact isLeftGrobnerBasis_image_toMatrixPoly R offDiagAntichain

/-- Over any semiring $R$ and under any linear order `inst` on $\mathcal{M}^{2 \times 2}$ ($g = 2$),
the degree-$0$ off-diagonal monomial $(0, 1, 1)$ belongs to $\mathrm{Nlm}(I_R)$. -/
lemma mem_nonLeadingMonomialSet_offDiagTwoGenSubmodule (R : Type*) [Semiring R]
    (inst : LinearOrder (NCMonomial 2 2 2)) :
    (⟨0, 1, 1⟩ : NCMonomial 2 2 2) ∈
      @nonLeadingMonomialSet R _ 2 2 2 inst
        (offDiagTwoGenSubmodule R : Set (MatrixNCPoly R 2 2 2)) := by
  let _ : LinearOrder (NCMonomial 2 2 2) := inst
  rw [mem_nonLeadingMonomialSet_iff, mem_leadingMonomialSet_iff]
  rintro ⟨p, hpI, hp, hlm⟩
  by_cases hR : Nontrivial R
  · rcases (isLeftGrobnerBasis_offDiagAntichain R inst).exists_rightDivides_leadingMonomial hpI hp
      with ⟨_, ⟨m, hm, rfl⟩, _, hdiv⟩
    rw [leadingMonomial_toMatrixPoly R, hlm] at hdiv
    have hle : m.degree ≤ (⟨0, 1, 1⟩ : NCMonomial 2 2 2).degree := hdiv.degree_le
    rcases hm with rfl | rfl <;> simp [MatrixMonomial.degree_eq_length] at hle
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact hp (Subsingleton.elim p 0)

/-- Over a nontrivial semiring $R$, `offDiagTwoGenSubmodule R` is nonzero. -/
lemma offDiagTwoGenSubmodule_ne_bot (R : Type*) [Semiring R] [Nontrivial R] :
    offDiagTwoGenSubmodule R ≠ ⊥ := by
  intro hbot
  let m₁ : NCMonomial 2 2 2 := ⟨0, 1, FreeStarGen.wordX 0⟩
  have hmem : m₁.toMatrixPoly R ∈ offDiagTwoGenSubmodule R :=
    Submodule.subset_span ⟨m₁, Or.inl rfl, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact m₁.toMatrixPoly_ne_zero R hmem

/-- Over a nontrivial semiring $R$, `offDiagTwoGenSubmodule R` is a proper left submodule. -/
lemma offDiagTwoGenSubmodule_ne_top (R : Type*) [Semiring R] [Nontrivial R] :
    offDiagTwoGenSubmodule R ≠ ⊤ := by
  let inst : LinearOrder (NCMonomial 2 2 2) := MatrixMonomial.degLexLinearOrder 2 2 (FreeStarGen 2)
  let m₀ : NCMonomial 2 2 2 := ⟨0, 1, 1⟩
  intro htop
  exact mem_nonLeadingMonomialSet_iff.mp (mem_nonLeadingMonomialSet_offDiagTwoGenSubmodule R inst)
    (mem_leadingMonomialSet_iff.mpr ⟨m₀.toMatrixPoly R,
      htop ▸ trivial, m₀.toMatrixPoly_ne_zero R, leadingMonomial_toMatrixPoly R m₀⟩)

/-- Over a nontrivial semiring $R$ and under any linear order `inst` on $\mathcal{M}^{2 \times 2}$
($g = 2$), $\iota_R(A)$ is a reduced left Gröbner basis of `offDiagTwoGenSubmodule R`. -/
lemma isReducedLeftGrobnerBasis_offDiagAntichain (R : Type*) [Semiring R] [Nontrivial R]
    (inst : LinearOrder (NCMonomial 2 2 2)) :
    @IsReducedLeftGrobnerBasis R _ 2 2 2 inst (offDiagTwoGenSubmodule R)
      (MatrixMonomial.toMatrixPoly R '' offDiagAntichain) := by
  let _ : LinearOrder (NCMonomial 2 2 2) := inst
  exact isReducedLeftGrobnerBasis_image_toMatrixPoly R fun _ hm₁ _ hm₂ hne ↦
    not_rightDivides_of_mem_offDiagAntichain hm₁ hm₂ hne

/-- Over a nontrivial ring $R$ and under any left admissible linear order `inst` on
$\mathcal{M}^{2 \times 2}$ ($g = 2$), $\mathcal{G}_{\mathrm{red}}(I_R) = \iota_R(A)$. -/
lemma reducedLeftGrobnerBasis_offDiagTwoGenSubmodule_eq (R : Type*) [Ring R] [Nontrivial R]
    (inst : LinearOrder (NCMonomial 2 2 2))
    (hadm : @MatrixMonomial.IsLeftAdmissibleOrder 2 2 (FreeStarGen 2) inst) :
    @reducedLeftGrobnerBasis R _ 2 2 2 inst (offDiagTwoGenSubmodule R) =
      MatrixMonomial.toMatrixPoly R '' offDiagAntichain := by
  let _ : LinearOrder (NCMonomial 2 2 2) := inst
  exact ((isReducedLeftGrobnerBasis_offDiagAntichain R inst).eq_reducedLeftGrobnerBasis hadm).symm

/-- Concrete witness over $\mathbb{Z}$: `offDiagTwoGenSubmodule ℤ` is nonzero. -/
lemma offDiagTwoGenSubmodule_int_ne_bot : offDiagTwoGenSubmodule ℤ ≠ ⊥ :=
  offDiagTwoGenSubmodule_ne_bot ℤ

/-- Concrete witness over $\mathbb{Z}$: `offDiagTwoGenSubmodule ℤ` is proper. -/
lemma offDiagTwoGenSubmodule_int_ne_top : offDiagTwoGenSubmodule ℤ ≠ ⊤ :=
  offDiagTwoGenSubmodule_ne_top ℤ

/-- Concrete witness over $\mathbb{Z}$: under any linear order `inst` on $\mathcal{M}^{2 \times 2}$
($g = 2$), $\iota_{\mathbb{Z}}(A)$ is a reduced left Gröbner basis of `offDiagTwoGenSubmodule ℤ`. -/
lemma isReducedLeftGrobnerBasis_int_offDiagAntichain (inst : LinearOrder (NCMonomial 2 2 2)) :
    @IsReducedLeftGrobnerBasis ℤ _ 2 2 2 inst (offDiagTwoGenSubmodule ℤ)
      (MatrixMonomial.toMatrixPoly ℤ '' offDiagAntichain) :=
  isReducedLeftGrobnerBasis_offDiagAntichain ℤ inst

/-- Concrete division-ring witness over $\mathbb{Q}$: under $\le_{\mathrm{deglex}}$ on
$\mathcal{M}^{2 \times 2}$ ($g = 2$), the unique reduced left Gröbner basis of
`offDiagTwoGenSubmodule ℚ` equals $\iota_{\mathbb{Q}}(A)$. -/
lemma reducedLeftGrobnerBasis_rat_offDiagTwoGenSubmodule_eq :
    @reducedLeftGrobnerBasis ℚ _ 2 2 2 (MatrixMonomial.degLexLinearOrder 2 2 (FreeStarGen 2))
      (offDiagTwoGenSubmodule ℚ) =
      MatrixMonomial.toMatrixPoly ℚ '' offDiagAntichain :=
  reducedLeftGrobnerBasis_offDiagTwoGenSubmodule_eq ℚ
    (MatrixMonomial.degLexLinearOrder 2 2 (FreeStarGen 2))
    NCMonomial.isLeftAdmissibleOrder_degLexLinearOrder

end LeftGrobnerBasisWitnesses

end MatrixNCPoly

end PaperLib
