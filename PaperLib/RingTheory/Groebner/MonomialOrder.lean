module

public import PaperLib.RingTheory.Groebner.MatrixMonomial
public import PaperLib.RingTheory.Groebner.WordOrder

/-!
# Degree Orders, Left Admissible Monomial Orders, and Levi's Lemma

This module lifts word degree orders, lexicographic and canonical degree-lexicographic linear
orders, left admissible orders (left monomial orders), and Levi's suffix divisibility lemma from
free monoids `FreeMonoid α` to the matrix monomial index space
$\mathcal{M}^{\nu \times \ell}(\alpha)$ (`MatrixMonomial ν ℓ α`) over an arbitrary alphabet `α`,
specializing at `α = FreeStarGen g` to
$\mathcal{M}^{\nu \times \ell}$ (`NCMonomial ν ℓ g`).

## Main declarations

- `PaperLib.MatrixMonomial.IsDegreeOrder`, `PaperLib.MatrixMonomial.finite_degree_le`,
  `PaperLib.MatrixMonomial.IsDegreeOrder.wellFoundedLT`,
  `PaperLib.MatrixMonomial.toLexWordRowCol`, `PaperLib.MatrixMonomial.lexLinearOrder`,
  `PaperLib.MatrixMonomial.degLexLinearOrder`,
  `PaperLib.MatrixMonomial.isDegreeOrder_lexLinearOrder`,
  `PaperLib.MatrixMonomial.isDegreeOrder_degLexLinearOrder`: monomial degree orders
  ($\deg(m_1) < \deg(m_2) \implies m_1 < m_2$), bounded-degree finiteness and well-foundedness over
  finite alphabets, and induced lexicographic and canonical degree-lexicographic linear orders.
- `PaperLib.MatrixMonomial.IsLeftAdmissibleOrder`,
  `PaperLib.MatrixMonomial.IsLeftAdmissibleOrder.le_smul_self`,
  `PaperLib.MatrixMonomial.IsLeftAdmissibleOrder.lt_smul_self_of_ne_one`,
  `PaperLib.MatrixMonomial.IsLeftAdmissibleOrder.le_of_rightDivides`,
  `PaperLib.MatrixMonomial.IsLeftAdmissibleOrder.lt_of_properRightDivides`: left admissible
  monomial orders, strict monotonicity of left word multiplication, self-action bounds, and
  right-divisibility compatibility.
- `PaperLib.MatrixMonomial.isLeftAdmissibleOrder_lexLinearOrder`,
  `PaperLib.MatrixMonomial.isLeftAdmissibleOrder_degLexLinearOrder`,
  `PaperLib.MatrixMonomial.exists_isLeftAdmissibleOrder`,
  `PaperLib.MatrixMonomial.rightDivides_of_smul_eq_smul_of_degree_le`,
  `PaperLib.MatrixMonomial.rightDivides_or_rightDivides_of_smul_eq_smul`: admissibility of
  lexicographic and degree-lexicographic monomial orders, existence over any finite alphabet, and
  Levi's lemma for matrix monomials.
- `PaperLib.NCMonomial.isDegreeOrder_degLexLinearOrder`,
  `PaperLib.NCMonomial.exists_isDegreeOrder`, `PaperLib.NCMonomial.exists_not_isDegreeOrder`,
  `PaperLib.NCMonomial.isLeftAdmissibleOrder_degLexLinearOrder`,
  `PaperLib.NCMonomial.exists_isLeftAdmissibleOrder`,
  `PaperLib.NCMonomial.exists_not_isLeftAdmissibleOrder`: specializations and positive/negative
  witnesses on $\mathcal{M}^{\nu \times \ell}$ (`NCMonomial ν ℓ g`).
-/

public section

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

namespace MatrixMonomial

section MonomialDegreeOrder

variable {ν ℓ : ℕ} {α : Type*}

variable (ν ℓ α) in
/-- A linear order on `MatrixMonomial ν ℓ α` is a degree order if
$\deg(m_1) < \deg(m_2) \implies m_1 < m_2$ for all
$m_1, m_2 \in \mathcal{M}^{\nu \times \ell}(\alpha)$. -/
def IsDegreeOrder [LinearOrder (MatrixMonomial ν ℓ α)] : Prop :=
  ∀ m₁ m₂ : MatrixMonomial ν ℓ α, m₁.degree < m₂.degree → m₁ < m₂

variable (ν ℓ α) in
/-- Definitional unfolding of `MatrixMonomial.IsDegreeOrder`. -/
lemma isDegreeOrder_def [LinearOrder (MatrixMonomial ν ℓ α)] :
    IsDegreeOrder ν ℓ α = ∀ m₁ m₂ : MatrixMonomial ν ℓ α, m₁.degree < m₂.degree → m₁ < m₂ := by
  rfl

/-- Characterization of `MatrixMonomial.IsDegreeOrder`. -/
@[grind =]
lemma isDegreeOrder_iff [LinearOrder (MatrixMonomial ν ℓ α)] :
    IsDegreeOrder ν ℓ α ↔ ∀ m₁ m₂ : MatrixMonomial ν ℓ α, m₁.degree < m₂.degree → m₁ < m₂ :=
  Iff.rfl

/-- Under a degree order on `MatrixMonomial ν ℓ α`, $\deg(m_1) < \deg(m_2)$ implies $m_1 < m_2$. -/
lemma IsDegreeOrder.lt_of_degree_lt [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsDegreeOrder ν ℓ α) {m₁ m₂ : MatrixMonomial ν ℓ α} (hdeg : m₁.degree < m₂.degree) :
    m₁ < m₂ :=
  h m₁ m₂ hdeg

/-- Under a degree order on `MatrixMonomial ν ℓ α`, $m_1 \le m_2$ implies
$\deg(m_1) \le \deg(m_2)$. -/
lemma IsDegreeOrder.degree_le_of_le [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsDegreeOrder ν ℓ α) {m₁ m₂ : MatrixMonomial ν ℓ α} (hle : m₁ ≤ m₂) :
    m₁.degree ≤ m₂.degree := by
  by_contra! hlt; exact not_lt_of_ge hle (h m₂ m₁ hlt)

/-- Lexicographic encoding $\Psi_{\mathrm{lex}} : \mathcal{M}^{\nu \times \ell}(\alpha) \to
F(\alpha) \times_{\mathrm{lex}} (\mathrm{Fin}\,\nu \times_{\mathrm{lex}} \mathrm{Fin}\,\ell)$
sending $(r, c, w) \mapsto (w, (r, c))$. -/
@[expose] def toLexWordRowCol (m : MatrixMonomial ν ℓ α) : FreeMonoid α ×ₗ (Fin ν ×ₗ Fin ℓ) :=
  toLex (m.word, toLex (m.row, m.col))

/-- Evaluation of `MatrixMonomial.toLexWordRowCol` as `toLex (m.word, toLex (m.row, m.col))`. -/
@[simp, grind =]
lemma toLexWordRowCol_eq (m : MatrixMonomial ν ℓ α) :
    toLexWordRowCol m = toLex (m.word, toLex (m.row, m.col)) := by
  rfl

/-- The lexicographic encoding `MatrixMonomial.toLexWordRowCol` is injective. -/
lemma toLexWordRowCol_injective :
    Function.Injective (toLexWordRowCol (ν := ν) (ℓ := ℓ) (α := α)) := by
  intro m₁ m₂ h
  have hw : m₁.word = m₂.word := congr_arg (Prod.fst ∘ ofLex) h
  have hrc : (m₁.row, m₁.col) = (m₂.row, m₂.col) := congr_arg (ofLex ∘ Prod.snd ∘ ofLex) h
  exact MatrixMonomial.ext (congr_arg Prod.fst hrc) (congr_arg Prod.snd hrc) hw

/-- Over any finite alphabet `α`, the set of matrix monomials in `MatrixMonomial ν ℓ α` of degree
at most $d$ is finite. -/
lemma finite_degree_le [Finite α] (d : ℕ) :
    {m : MatrixMonomial ν ℓ α | m.degree ≤ d}.Finite := by
  have hprod :
      (Set.univ ×ˢ (Set.univ ×ˢ {w : FreeMonoid α | w.toList.length ≤ d}) :
        Set (Fin ν × Fin ℓ × FreeMonoid α)).Finite :=
    Set.Finite.prod Set.finite_univ
      (Set.Finite.prod Set.finite_univ (FreeMonoid.finite_length_le d))
  refine Set.Finite.subset (hprod.image equivProd.symm) fun m hm ↦ ?_
  rw [Set.mem_ofPred_eq, degree_eq_length] at hm
  exact ⟨equivProd m, ⟨trivial, trivial, by simpa using hm⟩, equivProd.symm_apply_apply m⟩

/-- Every degree order on `MatrixMonomial ν ℓ α` over a finite alphabet `α` has well-founded
`<`. -/
theorem IsDegreeOrder.wellFoundedLT [Finite α] [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsDegreeOrder ν ℓ α) : WellFoundedLT (MatrixMonomial ν ℓ α) := by
  refine ⟨fun m₀ ↦ ?_⟩
  have hfin : {m : MatrixMonomial ν ℓ α | m.degree ≤ m₀.degree}.Finite :=
    finite_degree_le m₀.degree
  have hwf : WellFounded
      (fun a b : {m : MatrixMonomial ν ℓ α | m.degree ≤ m₀.degree} ↦
        (a : MatrixMonomial ν ℓ α) < b) :=
    @Finite.wellFounded_of_trans_of_irrefl _ hfin.to_subtype _
      ⟨fun _ _ _ ↦ lt_trans⟩ ⟨fun _ ↦ lt_irrefl _⟩
  have hacc : ∀ x : {m : MatrixMonomial ν ℓ α | m.degree ≤ m₀.degree},
      Acc (· < ·) (x : MatrixMonomial ν ℓ α) := fun x ↦
    hwf.induction x fun x ih ↦ Acc.intro (x : MatrixMonomial ν ℓ α) fun y hy ↦
      ih ⟨y, (h.degree_le_of_le hy.le).trans x.2⟩ hy
  exact hacc ⟨m₀, le_rfl (a := m₀.degree)⟩

variable (ν ℓ α) in
/-- Induced lexicographic linear order $\le_{\mathrm{lex}}$ on `MatrixMonomial ν ℓ α` pulled back
from `FreeMonoid α ×ₗ (Fin ν ×ₗ Fin ℓ)` along `toLexWordRowCol`, comparing first `m.word`, then
`m.row`, and finally `m.col`. -/
@[instance_reducible]
def lexLinearOrder [LinearOrder (FreeMonoid α)] : LinearOrder (MatrixMonomial ν ℓ α) :=
  LinearOrder.lift' (toLexWordRowCol (ν := ν) (ℓ := ℓ) (α := α)) toLexWordRowCol_injective

end MonomialDegreeOrder

/-- Every degree order on $\mathcal{M}^{\nu \times \ell}$ (`NCMonomial ν ℓ g`) has well-founded
`<`. -/
lemma IsDegreeOrder.wellFoundedLT_ncMonomial {ν ℓ g : ℕ} [LinearOrder (NCMonomial ν ℓ g)]
    (h : IsDegreeOrder ν ℓ (FreeStarGen g)) : WellFoundedLT (NCMonomial ν ℓ g) :=
  h.wellFoundedLT

section LexDegreeOrder

variable {ν ℓ : ℕ} {α : Type*} [LinearOrder (FreeMonoid α)]

attribute [local instance] lexLinearOrder

/-- Strict inequality in `lexLinearOrder ν ℓ α` reduces to `toLexWordRowCol`. -/
lemma lexLinearOrder_lt_iff {m₁ m₂ : MatrixMonomial ν ℓ α} :
    m₁ < m₂ ↔ toLexWordRowCol m₁ < toLexWordRowCol m₂ :=
  Iff.rfl

/-- Weak inequality in `lexLinearOrder ν ℓ α` reduces to `toLexWordRowCol`. -/
lemma lexLinearOrder_le_iff {m₁ m₂ : MatrixMonomial ν ℓ α} :
    m₁ ≤ m₂ ↔ toLexWordRowCol m₁ ≤ toLexWordRowCol m₂ :=
  Iff.rfl

/-- Any degree order on `FreeMonoid α` induces a degree order `lexLinearOrder ν ℓ α` on
`MatrixMonomial ν ℓ α`. -/
theorem isDegreeOrder_lexLinearOrder (hdeg : FreeMonoid.IsDegreeOrder α) :
    IsDegreeOrder ν ℓ α := by
  intro m₁ m₂ hlt
  rw [degree_eq_length, degree_eq_length] at hlt
  rw [lexLinearOrder_lt_iff]
  exact Prod.Lex.left _ _ (hdeg.lt_of_length_lt hlt)

end LexDegreeOrder

section DegLexDegreeOrder

variable {ν ℓ : ℕ} {α : Type*} [LinearOrder α]

attribute [local instance] FreeMonoid.degLexLinearOrder

variable (ν ℓ α) in
/-- Canonical degree-lexicographic linear order $\le_{\mathrm{deglex}}$ on `MatrixMonomial ν ℓ α`
induced by `FreeMonoid.degLexLinearOrder α`, while preserving `MatrixMonomial.instDecidableEq`
definitionally. -/
@[instance_reducible]
def degLexLinearOrder : LinearOrder (MatrixMonomial ν ℓ α) :=
  let inst := lexLinearOrder ν ℓ α
  { inst with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b ↦
      (inst.compare_eq_compareOfLessAndEq a b).trans (by
        simp only [compareOfLessAndEq]; split_ifs <;> rfl) }

attribute [local instance] degLexLinearOrder

/-- Strict inequality in `degLexLinearOrder ν ℓ α` unfolds to `FreeMonoid.degLexLinearOrder α`
on words with lexicographic row-column tie-breaking. -/
lemma degLexLinearOrder_lt_iff {m₁ m₂ : MatrixMonomial ν ℓ α} :
    m₁ < m₂ ↔
      m₁.word < m₂.word ∨
        m₁.word = m₂.word ∧ toLex (m₁.row, m₁.col) < toLex (m₂.row, m₂.col) :=
  Prod.Lex.lt_iff

/-- Weak inequality in `degLexLinearOrder ν ℓ α` unfolds to `FreeMonoid.degLexLinearOrder α`
on words with lexicographic row-column tie-breaking. -/
lemma degLexLinearOrder_le_iff {m₁ m₂ : MatrixMonomial ν ℓ α} :
    m₁ ≤ m₂ ↔
      m₁.word < m₂.word ∨
        m₁.word = m₂.word ∧ toLex (m₁.row, m₁.col) ≤ toLex (m₂.row, m₂.col) :=
  Prod.Lex.le_iff

/-- For any linearly ordered alphabet `α`, `degLexLinearOrder ν ℓ α` is a degree order on
`MatrixMonomial ν ℓ α`. -/
theorem isDegreeOrder_degLexLinearOrder : IsDegreeOrder ν ℓ α :=
  fun m₁ m₂ hlt ↦
    isDegreeOrder_lexLinearOrder FreeMonoid.isDegreeOrder_degLexLinearOrder m₁ m₂ hlt

/-- Non-vacuity witness for `MatrixMonomial.IsDegreeOrder`: for any linearly ordered alphabet `α`,
there exists a linear order on `MatrixMonomial ν ℓ α` that is a degree order. -/
lemma exists_isDegreeOrder :
    ∃ inst : LinearOrder (MatrixMonomial ν ℓ α), @IsDegreeOrder ν ℓ α inst :=
  ⟨degLexLinearOrder ν ℓ α, isDegreeOrder_degLexLinearOrder⟩

/-- When $\nu, \ell \ge 1$ and `α` is nonempty and linearly ordered, the reverse linear order
`(MatrixMonomial ν ℓ α)ᵒᵈ` of `degLexLinearOrder ν ℓ α` is not a degree order. -/
lemma not_isDegreeOrder_orderDual_degLexLinearOrder [NeZero ν] [NeZero ℓ] [Nonempty α] :
    ¬ @IsDegreeOrder ν ℓ α (inferInstanceAs (LinearOrder (MatrixMonomial ν ℓ α)ᵒᵈ)) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro hdeg
  let m₀ : MatrixMonomial ν ℓ α := ⟨0, 0, 1⟩
  let m₁ : MatrixMonomial ν ℓ α := ⟨0, 0, FreeMonoid.of a⟩
  have hlt_deg : m₀.degree < m₁.degree := by simp [m₀, m₁]
  exact lt_asymm (isDegreeOrder_degLexLinearOrder m₀ m₁ hlt_deg) (hdeg m₀ m₁ hlt_deg)

/-- Non-tautology witness for `MatrixMonomial.IsDegreeOrder`: when $\nu, \ell \ge 1$ and `α` is
nonempty and linearly ordered, there exists a linear order on `MatrixMonomial ν ℓ α` that is not a
degree order. -/
lemma exists_not_isDegreeOrder [NeZero ν] [NeZero ℓ] [Nonempty α] :
    ∃ inst : LinearOrder (MatrixMonomial ν ℓ α), ¬ @IsDegreeOrder ν ℓ α inst :=
  ⟨inferInstanceAs (LinearOrder (MatrixMonomial ν ℓ α)ᵒᵈ),
    not_isDegreeOrder_orderDual_degLexLinearOrder⟩

/-- Non-tautology `[Nontrivial]` witness for `MatrixMonomial.IsDegreeOrder`: when $\nu, \ell \ge 1$
and `α` is nontrivial and linearly ordered, there exists a linear order on `MatrixMonomial ν ℓ α`
that is not a degree order. -/
lemma exists_not_isDegreeOrder_of_nontrivial [NeZero ν] [NeZero ℓ] [Nontrivial α] :
    ∃ inst : LinearOrder (MatrixMonomial ν ℓ α), ¬ @IsDegreeOrder ν ℓ α inst :=
  exists_not_isDegreeOrder

end DegLexDegreeOrder

section LeftAdmissibleMonomialOrder

variable {ν ℓ : ℕ} {α : Type*}

variable (ν ℓ α) in
/-- A linear order on `MatrixMonomial ν ℓ α` is a left admissible order (or left monomial order) if
`<` is well-founded and left multiplication by any word $c \in F(\alpha)$ strictly preserves `<`
($a < b \implies c \cdot a < c \cdot b$ for all $a, b \in \mathcal{M}^{\nu \times \ell}(\alpha)$
and $c \in F(\alpha)$). -/
def IsLeftAdmissibleOrder [LinearOrder (MatrixMonomial ν ℓ α)] : Prop :=
  WellFoundedLT (MatrixMonomial ν ℓ α) ∧
    ∀ (a b : MatrixMonomial ν ℓ α) (c : FreeMonoid α), a < b → c • a < c • b

variable (ν ℓ α) in
/-- Definitional unfolding of `MatrixMonomial.IsLeftAdmissibleOrder`. -/
lemma isLeftAdmissibleOrder_def [LinearOrder (MatrixMonomial ν ℓ α)] :
    IsLeftAdmissibleOrder ν ℓ α =
      (WellFoundedLT (MatrixMonomial ν ℓ α) ∧
        ∀ (a b : MatrixMonomial ν ℓ α) (c : FreeMonoid α), a < b → c • a < c • b) := by
  rfl

/-- Characterization of `MatrixMonomial.IsLeftAdmissibleOrder`. -/
@[grind =]
lemma isLeftAdmissibleOrder_iff [LinearOrder (MatrixMonomial ν ℓ α)] :
    IsLeftAdmissibleOrder ν ℓ α ↔
      WellFoundedLT (MatrixMonomial ν ℓ α) ∧
        ∀ (a b : MatrixMonomial ν ℓ α) (c : FreeMonoid α), a < b → c • a < c • b := Iff.rfl

/-- Every left admissible order on `MatrixMonomial ν ℓ α` has well-founded `<`. -/
lemma IsLeftAdmissibleOrder.wellFoundedLT [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) : WellFoundedLT (MatrixMonomial ν ℓ α) := h.1

/-- Every left admissible order on `MatrixMonomial ν ℓ α` satisfies `CovariantClass` for left word
action and strict inequality. -/
lemma IsLeftAdmissibleOrder.covariantClass_smul_lt [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) :
    CovariantClass (FreeMonoid α) (MatrixMonomial ν ℓ α) (· • ·) (· < ·) :=
  ⟨fun c a b hab ↦ h.2 a b c hab⟩

/-- A linear order on `MatrixMonomial ν ℓ α` is left admissible if and only if `<` is well-founded
and left word multiplication satisfies `CovariantClass` for `<`. -/
lemma isLeftAdmissibleOrder_iff_wellFoundedLT_and_covariantClass
    [LinearOrder (MatrixMonomial ν ℓ α)] :
    IsLeftAdmissibleOrder ν ℓ α ↔
      WellFoundedLT (MatrixMonomial ν ℓ α) ∧
        CovariantClass (FreeMonoid α) (MatrixMonomial ν ℓ α) (· • ·) (· < ·) :=
  ⟨fun h ↦ ⟨h.wellFoundedLT, h.covariantClass_smul_lt⟩,
    fun ⟨hwf, hcov⟩ ↦ ⟨hwf, fun _ _ c hab ↦ hcov.elim c hab⟩⟩

/-- A linear order on `MatrixMonomial ν ℓ α` is left admissible if and only if `<` is well-founded
and $m \mapsto c \cdot m$ is strictly monotone for every $c \in F(\alpha)$. -/
lemma isLeftAdmissibleOrder_iff_wellFoundedLT_and_strictMono
    [LinearOrder (MatrixMonomial ν ℓ α)] :
    IsLeftAdmissibleOrder ν ℓ α ↔
      WellFoundedLT (MatrixMonomial ν ℓ α) ∧
        ∀ c : FreeMonoid α, StrictMono (fun m : MatrixMonomial ν ℓ α ↦ c • m) :=
  ⟨fun h ↦ ⟨h.wellFoundedLT, fun c _ _ hab ↦ h.2 _ _ c hab⟩,
    fun ⟨hwf, hmono⟩ ↦ ⟨hwf, fun _ _ c hab ↦ hmono c hab⟩⟩

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, $a < b$ implies
$c \cdot a < c \cdot b$. -/
lemma IsLeftAdmissibleOrder.smul_lt_smul_left [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) {a b : MatrixMonomial ν ℓ α} (c : FreeMonoid α)
    (hab : a < b) : c • a < c • b :=
  h.covariantClass_smul_lt.elim c hab

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, $a \le b$ implies
$c \cdot a \le c \cdot b$. -/
lemma IsLeftAdmissibleOrder.smul_le_smul_left [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) {a b : MatrixMonomial ν ℓ α} (c : FreeMonoid α)
    (hab : a ≤ b) : c • a ≤ c • b :=
  hab.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦ (h.smul_lt_smul_left c hlt).le

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, $c \cdot a < c \cdot b$ implies
$a < b$. -/
lemma IsLeftAdmissibleOrder.lt_of_smul_lt_smul_left [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) {a b : MatrixMonomial ν ℓ α} {c : FreeMonoid α}
    (hcab : c • a < c • b) : a < b := by
  by_contra! hle; exact not_le_of_gt hcab (h.smul_le_smul_left c hle)

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, $c \cdot a \le c \cdot b$ implies
$a \le b$. -/
lemma IsLeftAdmissibleOrder.le_of_smul_le_smul_left [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) {a b : MatrixMonomial ν ℓ α} {c : FreeMonoid α}
    (hcab : c • a ≤ c • b) : a ≤ b := by
  by_contra! hlt; exact not_lt_of_ge hcab (h.smul_lt_smul_left c hlt)

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, $c \cdot a < c \cdot b$ if and only if
$a < b$. -/
lemma IsLeftAdmissibleOrder.smul_lt_smul_left_iff [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) {a b : MatrixMonomial ν ℓ α} {c : FreeMonoid α} :
    c • a < c • b ↔ a < b :=
  ⟨h.lt_of_smul_lt_smul_left, h.smul_lt_smul_left c⟩

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, $c \cdot a \le c \cdot b$ if and only
if $a \le b$. -/
lemma IsLeftAdmissibleOrder.smul_le_smul_left_iff [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) {a b : MatrixMonomial ν ℓ α} {c : FreeMonoid α} :
    c • a ≤ c • b ↔ a ≤ b :=
  ⟨h.le_of_smul_le_smul_left, h.smul_le_smul_left c⟩

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, left word multiplication
$m \mapsto c \cdot m$ is strictly monotone for every $c \in F(\alpha)$. -/
lemma IsLeftAdmissibleOrder.strictMono_smul_right [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) (c : FreeMonoid α) :
    StrictMono (fun m : MatrixMonomial ν ℓ α ↦ c • m) :=
  fun _ _ hab ↦ h.smul_lt_smul_left c hab

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, $m \le c \cdot m$ for all
$c \in F(\alpha)$ and $m \in \mathcal{M}^{\nu \times \ell}(\alpha)$. -/
theorem IsLeftAdmissibleOrder.le_smul_self [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) (c : FreeMonoid α) (m : MatrixMonomial ν ℓ α) :
    m ≤ c • m := by
  induction m using h.wellFoundedLT.induction with
  | ind m ih =>
    by_contra! hlt
    exact not_lt_of_ge (ih (c • m) hlt) (h.smul_lt_smul_left c hlt)

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, $m < c \cdot m$ whenever $c \neq 1$. -/
theorem IsLeftAdmissibleOrder.lt_smul_self_of_ne_one [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) {c : FreeMonoid α} (hc : c ≠ 1)
    (m : MatrixMonomial ν ℓ α) : m < c • m :=
  lt_of_le_of_ne (h.le_smul_self c m) (Ne.symm (mt smul_eq_self_iff.mp hc))

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, if $m_2 \mid_{\mathrm{r}} m_1$, then
$m_2 \le m_1$. -/
theorem IsLeftAdmissibleOrder.le_of_rightDivides [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) {m₂ m₁ : MatrixMonomial ν ℓ α}
    (hdiv : m₂.RightDivides m₁) : m₂ ≤ m₁ := by
  rcases rightDivides_iff.mp hdiv with ⟨c, rfl⟩
  exact h.le_smul_self c m₂

/-- Under a left admissible order on `MatrixMonomial ν ℓ α`, if $m_2$ properly right divides $m_1$,
then $m_2 < m_1$. -/
theorem IsLeftAdmissibleOrder.lt_of_properRightDivides [LinearOrder (MatrixMonomial ν ℓ α)]
    (h : IsLeftAdmissibleOrder ν ℓ α) {m₂ m₁ : MatrixMonomial ν ℓ α}
    (hdiv : m₂.ProperRightDivides m₁) : m₂ < m₁ := by
  rcases properRightDivides_iff.mp hdiv with ⟨c, hc, rfl⟩
  exact h.lt_smul_self_of_ne_one hc m₂

/-- Levi's lemma for matrix monomials in `MatrixMonomial ν ℓ α`: if $w_1 \cdot m_1 = w_2 \cdot m_2$
with $\deg(m_1) \le \deg(m_2)$, then $m_1 \mid_{\mathrm{r}} m_2$. -/
theorem rightDivides_of_smul_eq_smul_of_degree_le {w₁ w₂ : FreeMonoid α}
    {m₁ m₂ : MatrixMonomial ν ℓ α} (h : w₁ • m₁ = w₂ • m₂) (hdeg : m₁.degree ≤ m₂.degree) :
    m₁.RightDivides m₂ := by
  have hrow : m₂.row = m₁.row := by simpa using (congr_arg row h).symm
  have hcol : m₂.col = m₁.col := by simpa using (congr_arg col h).symm
  have hword : w₁ * m₁.word = w₂ * m₂.word := by simpa using congr_arg word h
  rw [degree_eq_length, degree_eq_length] at hdeg
  exact rightDivides_iff_components.mpr
    ⟨hrow, hcol, FreeMonoid.exists_mul_eq_of_mul_eq_mul_of_length_le hword hdeg⟩

/-- Levi's divisibility disjunction for matrix monomials in `MatrixMonomial ν ℓ α`: if
$w_1 \cdot m_1 = w_2 \cdot m_2$, then either $m_1 \mid_{\mathrm{r}} m_2$ or
$m_2 \mid_{\mathrm{r}} m_1$. -/
theorem rightDivides_or_rightDivides_of_smul_eq_smul {w₁ w₂ : FreeMonoid α}
    {m₁ m₂ : MatrixMonomial ν ℓ α} (h : w₁ • m₁ = w₂ • m₂) :
    m₁.RightDivides m₂ ∨ m₂.RightDivides m₁ :=
  (le_total m₁.degree m₂.degree).imp
    (rightDivides_of_smul_eq_smul_of_degree_le h)
    (rightDivides_of_smul_eq_smul_of_degree_le h.symm)

end LeftAdmissibleMonomialOrder

section LexLeftAdmissibleOrder

variable {ν ℓ : ℕ} {α : Type*} [LinearOrder (FreeMonoid α)]

attribute [local instance] lexLinearOrder

/-- For any left admissible order on `FreeMonoid α`, the induced lexicographic order
`lexLinearOrder ν ℓ α` on `MatrixMonomial ν ℓ α` is left admissible. -/
theorem isLeftAdmissibleOrder_lexLinearOrder (hadm : FreeMonoid.IsLeftAdmissibleOrder α) :
    IsLeftAdmissibleOrder ν ℓ α := by
  have hwf : WellFoundedLT (MatrixMonomial ν ℓ α) :=
    ⟨fun m ↦ (InvImage.wf toLexWordRowCol
      (WellFounded.prod_lex hadm.wellFoundedLT wellFounded_lt)).apply m⟩
  refine ⟨hwf, fun a b c hab ↦ ?_⟩
  rw [lexLinearOrder_lt_iff] at hab ⊢
  rcases Prod.Lex.lt_iff.mp hab with hword | ⟨hword, hrc⟩
  · exact Prod.Lex.left _ _ (hadm.mul_lt_mul_left c hword)
  · simp only [toLexWordRowCol_eq, ofLex_toLex] at hword hrc
    refine (Prod.Lex.lt_iff (x := toLexWordRowCol (c • a))
      (y := toLexWordRowCol (c • b))).mpr (Or.inr ⟨?_, ?_⟩)
    · simp [toLexWordRowCol_eq, hword]
    · simpa [toLexWordRowCol_eq] using hrc

end LexLeftAdmissibleOrder

section DegLexLeftAdmissibleOrder

variable {ν ℓ : ℕ} {α : Type*} [LinearOrder α]

attribute [local instance] FreeMonoid.degLexLinearOrder degLexLinearOrder

/-- Over any finite linearly ordered alphabet `α`, `degLexLinearOrder ν ℓ α` on
`MatrixMonomial ν ℓ α` is left admissible. -/
theorem isLeftAdmissibleOrder_degLexLinearOrder [Finite α] :
    IsLeftAdmissibleOrder ν ℓ α :=
  let hadm := isLeftAdmissibleOrder_lexLinearOrder
    (ν := ν) (ℓ := ℓ) FreeMonoid.isLeftAdmissibleOrder_degLexLinearOrder
  ⟨hadm.1, hadm.2⟩

/-- Over any finite linearly ordered alphabet `α`, `MatrixMonomial ν ℓ α` admits a left admissible
linear order. -/
lemma exists_isLeftAdmissibleOrder_of_linearOrder [Finite α] :
    ∃ inst : LinearOrder (MatrixMonomial ν ℓ α), @IsLeftAdmissibleOrder ν ℓ α inst :=
  ⟨degLexLinearOrder ν ℓ α, isLeftAdmissibleOrder_degLexLinearOrder⟩

/-- When $\nu, \ell \ge 1$ and `α` is nonempty and linearly ordered, the reverse linear order
`(MatrixMonomial ν ℓ α)ᵒᵈ` of `degLexLinearOrder ν ℓ α` is not left admissible. -/
lemma not_isLeftAdmissibleOrder_orderDual_degLexLinearOrder [NeZero ν] [NeZero ℓ] [Nonempty α] :
    ¬ @IsLeftAdmissibleOrder ν ℓ α (inferInstanceAs (LinearOrder (MatrixMonomial ν ℓ α)ᵒᵈ)) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro hadm
  let m₀ : MatrixMonomial ν ℓ α := ⟨0, 0, 1⟩
  let c : FreeMonoid α := FreeMonoid.of a
  have hle : c • m₀ ≤ m₀ :=
    @IsLeftAdmissibleOrder.le_smul_self ν ℓ α
      (inferInstanceAs (LinearOrder (MatrixMonomial ν ℓ α)ᵒᵈ)) hadm c m₀
  have hlt : m₀ < c • m₀ :=
    isDegreeOrder_degLexLinearOrder m₀ (c • m₀) (by simp [m₀, c])
  exact not_lt_of_ge hle hlt

/-- Non-tautology witness for `MatrixMonomial.IsLeftAdmissibleOrder`: when $\nu, \ell \ge 1$ and
`α` is nonempty and linearly ordered, there exists a linear order on `MatrixMonomial ν ℓ α` that
is not left admissible. -/
lemma exists_not_isLeftAdmissibleOrder [NeZero ν] [NeZero ℓ] [Nonempty α] :
    ∃ inst : LinearOrder (MatrixMonomial ν ℓ α), ¬ @IsLeftAdmissibleOrder ν ℓ α inst :=
  ⟨inferInstanceAs (LinearOrder (MatrixMonomial ν ℓ α)ᵒᵈ),
    not_isLeftAdmissibleOrder_orderDual_degLexLinearOrder⟩

/-- Non-tautology `[Nontrivial]` witness for `MatrixMonomial.IsLeftAdmissibleOrder`: when
$\nu, \ell \ge 1$ and `α` is nontrivial and linearly ordered, there exists a linear order on
`MatrixMonomial ν ℓ α` that is not left admissible. -/
lemma exists_not_isLeftAdmissibleOrder_of_nontrivial [NeZero ν] [NeZero ℓ] [Nontrivial α] :
    ∃ inst : LinearOrder (MatrixMonomial ν ℓ α), ¬ @IsLeftAdmissibleOrder ν ℓ α inst :=
  exists_not_isLeftAdmissibleOrder

end DegLexLeftAdmissibleOrder

/-- Every `MatrixMonomial ν ℓ α` over a finite alphabet `α` admits a left admissible linear
order. -/
theorem exists_isLeftAdmissibleOrder {ν ℓ : ℕ} {α : Type*} [Finite α] :
    ∃ inst : LinearOrder (MatrixMonomial ν ℓ α), @IsLeftAdmissibleOrder ν ℓ α inst := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let instα : LinearOrder α := LinearOrder.lift' e e.injective
  exact ⟨@degLexLinearOrder ν ℓ α instα, @isLeftAdmissibleOrder_degLexLinearOrder ν ℓ α instα _⟩

end MatrixMonomial

namespace NCMonomial

section Specializations

variable {ν ℓ g : ℕ}

attribute [local instance] MatrixMonomial.degLexLinearOrder

/-- The canonical degree-lexicographic linear order `MatrixMonomial.degLexLinearOrder` on
`NCMonomial ν ℓ g` is a degree order. -/
theorem isDegreeOrder_degLexLinearOrder : MatrixMonomial.IsDegreeOrder ν ℓ (FreeStarGen g) :=
  MatrixMonomial.isDegreeOrder_degLexLinearOrder

/-- For all $\nu, \ell, g \in \mathbb{N}$, $\mathcal{M}^{\nu \times \ell}$ (`NCMonomial ν ℓ g`)
admits a degree order. -/
lemma exists_isDegreeOrder :
    ∃ inst : LinearOrder (NCMonomial ν ℓ g),
      @MatrixMonomial.IsDegreeOrder ν ℓ (FreeStarGen g) inst :=
  MatrixMonomial.exists_isDegreeOrder

/-- When $\nu, \ell, g \ge 1$, the reverse linear order `(NCMonomial ν ℓ g)ᵒᵈ` of
`MatrixMonomial.degLexLinearOrder` is not a degree order. -/
lemma not_isDegreeOrder_orderDual_degLexLinearOrder [NeZero ν] [NeZero ℓ] [NeZero g] :
    ¬ @MatrixMonomial.IsDegreeOrder ν ℓ (FreeStarGen g)
        (inferInstanceAs (LinearOrder (NCMonomial ν ℓ g)ᵒᵈ)) :=
  have : Nonempty (FreeStarGen g) := ⟨FreeStarGen.x 0⟩
  MatrixMonomial.not_isDegreeOrder_orderDual_degLexLinearOrder

/-- When $\nu, \ell, g \ge 1$, there exists a linear order on $\mathcal{M}^{\nu \times \ell}$
(`NCMonomial ν ℓ g`) that is not a degree order. -/
lemma exists_not_isDegreeOrder [NeZero ν] [NeZero ℓ] [NeZero g] :
    ∃ inst : LinearOrder (NCMonomial ν ℓ g),
      ¬ @MatrixMonomial.IsDegreeOrder ν ℓ (FreeStarGen g) inst :=
  have : Nonempty (FreeStarGen g) := ⟨FreeStarGen.x 0⟩
  MatrixMonomial.exists_not_isDegreeOrder

/-- Concrete non-tautology witness for `MatrixMonomial.IsDegreeOrder` on `NCMonomial 2 2 2`. -/
lemma exists_not_isDegreeOrder_two :
    ∃ inst : LinearOrder (NCMonomial 2 2 2),
      ¬ @MatrixMonomial.IsDegreeOrder 2 2 (FreeStarGen 2) inst :=
  exists_not_isDegreeOrder

/-- For all $\nu, \ell, g \in \mathbb{N}$, `MatrixMonomial.degLexLinearOrder` on
`NCMonomial ν ℓ g` is left admissible. -/
theorem isLeftAdmissibleOrder_degLexLinearOrder :
    MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g) :=
  MatrixMonomial.isLeftAdmissibleOrder_degLexLinearOrder

/-- For all $\nu, \ell, g \in \mathbb{N}$, $\mathcal{M}^{\nu \times \ell}$ (`NCMonomial ν ℓ g`)
admits a left admissible linear order. -/
lemma exists_isLeftAdmissibleOrder :
    ∃ inst : LinearOrder (NCMonomial ν ℓ g),
      @MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g) inst :=
  MatrixMonomial.exists_isLeftAdmissibleOrder

/-- When $\nu, \ell, g \ge 1$, the reverse linear order `(NCMonomial ν ℓ g)ᵒᵈ` of
`MatrixMonomial.degLexLinearOrder` is not left admissible. -/
lemma not_isLeftAdmissibleOrder_orderDual_degLexLinearOrder [NeZero ν] [NeZero ℓ] [NeZero g] :
    ¬ @MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g)
        (inferInstanceAs (LinearOrder (NCMonomial ν ℓ g)ᵒᵈ)) :=
  have : Nonempty (FreeStarGen g) := ⟨FreeStarGen.x 0⟩
  MatrixMonomial.not_isLeftAdmissibleOrder_orderDual_degLexLinearOrder

/-- When $\nu, \ell, g \ge 1$, there exists a linear order on $\mathcal{M}^{\nu \times \ell}$
(`NCMonomial ν ℓ g`) that is not left admissible. -/
lemma exists_not_isLeftAdmissibleOrder [NeZero ν] [NeZero ℓ] [NeZero g] :
    ∃ inst : LinearOrder (NCMonomial ν ℓ g),
      ¬ @MatrixMonomial.IsLeftAdmissibleOrder ν ℓ (FreeStarGen g) inst :=
  have : Nonempty (FreeStarGen g) := ⟨FreeStarGen.x 0⟩
  MatrixMonomial.exists_not_isLeftAdmissibleOrder

/-- Concrete non-tautology witness for `MatrixMonomial.IsLeftAdmissibleOrder` on
`NCMonomial 2 2 2`. -/
lemma exists_not_isLeftAdmissibleOrder_two :
    ∃ inst : LinearOrder (NCMonomial 2 2 2),
      ¬ @MatrixMonomial.IsLeftAdmissibleOrder 2 2 (FreeStarGen 2) inst :=
  exists_not_isLeftAdmissibleOrder

end Specializations

end NCMonomial

end PaperLib
