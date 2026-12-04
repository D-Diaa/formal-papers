module

public import PaperLib.RingTheory.Groebner.StarPolynomial

/-!
# Matrix Monomial Indices, Left Word Action, and Right Divisibility

This module develops the matrix monomial index space $\mathcal{M}^{\nu \times \ell}(\Sigma)$
(`MatrixMonomial ν ℓ α`) over an arbitrary alphabet $\Sigma$ (`α : Type*`), together with its
canonical free $*$-monoid specialization $\mathcal{M}^{\nu \times \ell} :=
\mathcal{M}^{\nu \times \ell}(\Sigma_g)$ (`NCMonomial ν ℓ g`), the left multiplicative action of
the free monoid $F(\Sigma)$ (`FreeMonoid α`) fixing row and column indices while shifting the word
component on the left, and the right divisibility (`MatrixMonomial.RightDivides`) and proper right
divisibility (`MatrixMonomial.ProperRightDivides`) partial and strict well-founded order relations
(also known as right chips and proper right chips).

## Main declarations

- `PaperLib.MatrixMonomial`, `PaperLib.MatrixMonomial.equivProd`,
  `PaperLib.MatrixMonomial.instDecidableEq`, `PaperLib.MatrixMonomial.degree`,
  `PaperLib.NCMonomial`: matrix monomial index triples
  $(i, j, u) \in I_\nu \times I_\ell \times F(\Sigma)$, their product equivalence, decidable
  equality, monomial degree $\deg(m) := |u|$, and the specialization
  $\mathcal{M}^{\nu \times \ell}$ to `FreeStarGen g`.
- `PaperLib.MatrixMonomial.instSMulFreeMonoid`,
  `PaperLib.MatrixMonomial.instMulActionFreeMonoid`, `PaperLib.MatrixMonomial.degree_smul`,
  `PaperLib.MatrixMonomial.smul_right_injective`, `PaperLib.MatrixMonomial.smul_left_injective`,
  `PaperLib.MatrixMonomial.smul_eq_self_iff`: left action of `FreeMonoid α` on
  `MatrixMonomial ν ℓ α`, degree additivity, and left/right action injectivity.
- `PaperLib.MatrixMonomial.RightDivides`, `PaperLib.MatrixMonomial.ProperRightDivides`: right
  divisibility ($m_2 \mid_{\mathrm{r}} m_1$, i.e., $w \cdot m_2 = m_1$) and proper right
  divisibility ($w \cdot m_2 = m_1$ with $w \neq 1$).
- `PaperLib.MatrixMonomial.instIsPartialOrderRightDivides`,
  `PaperLib.MatrixMonomial.instIsStrictOrderProperRightDivides`,
  `PaperLib.MatrixMonomial.instWellFoundedProperRightDivides`,
  `PaperLib.MatrixMonomial.properRightDivides_tfae`,
  `PaperLib.MatrixMonomial.finite_setOf_rightDivides`: partial order, strict partial order,
  well-foundedness, threefold equivalence of proper right divisibility, and finiteness of right
  divisors.
- `PaperLib.NCMonomial.offDiag_x_ne_mul_x`, `PaperLib.NCMonomial.properRightDivides_offDiag_mul_x`,
  `PaperLib.NCMonomial.rightDivides_offDiag_mul_x`,
  `PaperLib.NCMonomial.not_rightDivides_offDiag_swap`,
  `PaperLib.NCMonomial.not_properRightDivides_offDiag_swap`: concrete off-diagonal positive and
  negative right-divisibility witnesses in $\mathcal{M}^{2 \times 2}$ ($g = 2$).
-/

public section

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

section MatrixMonomialCarrier

/-- Index structure for a $\nu \times \ell$ matrix monomial $(i, j, w) \in
\mathcal{M}^{\nu \times \ell}(\alpha)$ over an alphabet $\alpha$, consisting of a row index
`row : Fin ν`, a column index `col : Fin ℓ`, and a word `word : FreeMonoid α`. -/
@[ext]
structure MatrixMonomial (ν ℓ : ℕ) (α : Type*) where
  /-- The row index $0 \le i < \nu$. -/
  row : Fin ν
  /-- The column index $0 \le j < \ell$. -/
  col : Fin ℓ
  /-- The word $w \in F(\alpha)$. -/
  word : FreeMonoid α

/-- Canonical specialization $\mathcal{M}^{\nu \times \ell} :=
\mathcal{M}^{\nu \times \ell}(\Sigma_g)$ to the free $*$-generator alphabet `FreeStarGen g`. -/
abbrev NCMonomial (ν ℓ g : ℕ) : Type :=
  MatrixMonomial ν ℓ (FreeStarGen g)

namespace MatrixMonomial

section Basic

variable {ν ℓ : ℕ} {α : Type*}

/-- Canonical equivalence between `MatrixMonomial ν ℓ α` and `Fin ν × Fin ℓ × FreeMonoid α`. -/
def equivProd : MatrixMonomial ν ℓ α ≃ Fin ν × Fin ℓ × FreeMonoid α where
  toFun m := (m.row, m.col, m.word)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv m := by cases m; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

/-- Definitional unfolding of `MatrixMonomial.equivProd`. -/
lemma equivProd_def :
    equivProd (ν := ν) (ℓ := ℓ) (α := α) =
      { toFun := fun m ↦ (m.row, m.col, m.word)
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun m ↦ by cases m; rfl
        right_inv := fun p ↦ by rcases p with ⟨_, _, _⟩; rfl } := by
  rfl

/-- `MatrixMonomial.equivProd` sends a monomial index `m` to `(m.row, m.col, m.word)`. -/
@[simp, grind =]
lemma equivProd_apply (m : MatrixMonomial ν ℓ α) :
    equivProd m = (m.row, m.col, m.word) := by
  rfl

/-- `MatrixMonomial.equivProd.symm` constructs a monomial index from a triple `(i, j, w)`. -/
@[simp, grind =]
lemma equivProd_symm_apply (p : Fin ν × Fin ℓ × FreeMonoid α) :
    equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := by
  rfl

/-- Computable decidable equality on `MatrixMonomial ν ℓ α` induced by `equivProd`. -/
@[instance_reducible]
def instDecidableEq [DecidableEq α] : DecidableEq (MatrixMonomial ν ℓ α) :=
  equivProd.decidableEq

attribute [instance] instDecidableEq

/-- The monomial degree $\deg(m) := |u|$ of a matrix monomial index $m = (i, j, u) \in
\mathcal{M}^{\nu \times \ell}(\alpha)$, given by the length of the word `m.word`. -/
def degree (m : MatrixMonomial ν ℓ α) : ℕ :=
  m.word.toList.length

/-- The monomial degree `m.degree` equals the word length `m.word.toList.length`. -/
lemma degree_eq_length (m : MatrixMonomial ν ℓ α) :
    m.degree = m.word.toList.length := by
  rfl

/-- The monomial degree of `⟨i, j, w⟩` is `w.toList.length`. -/
@[simp, grind =]
lemma degree_mk (i : Fin ν) (j : Fin ℓ) (w : FreeMonoid α) :
    (⟨i, j, w⟩ : MatrixMonomial ν ℓ α).degree = w.toList.length := by
  rfl

end Basic

section WordActionAndRightDivides

variable {ν ℓ : ℕ} {α : Type*}

/-- Left action of a word $w \in F(\alpha)$ on a matrix monomial index
$m = (i, j, u) \in \mathcal{M}^{\nu \times \ell}(\alpha)$, defined by
$w \cdot (i, j, u) := (i, j, w u)$. -/
instance instSMulFreeMonoid : SMul (FreeMonoid α) (MatrixMonomial ν ℓ α) where
  smul w m := ⟨m.row, m.col, w * m.word⟩

/-- Explicit formula for the left action of $w \in F(\alpha)$ on
$m \in \mathcal{M}^{\nu \times \ell}(\alpha)$. -/
lemma smul_def (w : FreeMonoid α) (m : MatrixMonomial ν ℓ α) :
    w • m = ⟨m.row, m.col, w * m.word⟩ := by
  rfl

/-- Left action of $w \in F(\alpha)$ on a triple `⟨i, j, u⟩`. -/
@[simp, grind =]
lemma smul_mk (w : FreeMonoid α) (i : Fin ν) (j : Fin ℓ) (u : FreeMonoid α) :
    w • (⟨i, j, u⟩ : MatrixMonomial ν ℓ α) = ⟨i, j, w * u⟩ := by
  rfl

/-- Left word multiplication preserves the row index of a matrix monomial index. -/
@[simp, grind =]
lemma row_smul (w : FreeMonoid α) (m : MatrixMonomial ν ℓ α) :
    (w • m).row = m.row := by
  rfl

/-- Left word multiplication preserves the column index of a matrix monomial index. -/
@[simp, grind =]
lemma col_smul (w : FreeMonoid α) (m : MatrixMonomial ν ℓ α) :
    (w • m).col = m.col := by
  rfl

/-- Left word multiplication prepends $w$ to the word of a matrix monomial index. -/
@[simp, grind =]
lemma word_smul (w : FreeMonoid α) (m : MatrixMonomial ν ℓ α) :
    (w • m).word = w * m.word := by
  rfl

/-- Multiplicative left action of the free monoid `FreeMonoid α` on `MatrixMonomial ν ℓ α`. -/
instance instMulActionFreeMonoid : MulAction (FreeMonoid α) (MatrixMonomial ν ℓ α) where
  one_smul m := MatrixMonomial.ext rfl rfl (one_mul m.word)
  mul_smul u v m := MatrixMonomial.ext rfl rfl (mul_assoc u v m.word)

/-- Monomial degree is additive under the left word action:
$\deg(w \cdot m) = |w| + \deg(m)$. -/
@[simp, grind =]
lemma degree_smul (w : FreeMonoid α) (m : MatrixMonomial ν ℓ α) :
    (w • m).degree = w.toList.length + m.degree := by
  simp [degree_eq_length]

/-- Left translation $m \mapsto w \cdot m$ on `MatrixMonomial ν ℓ α` by a fixed word
$w \in F(\alpha)$ is injective. -/
lemma smul_right_injective (w : FreeMonoid α) :
    Function.Injective (fun m : MatrixMonomial ν ℓ α ↦ w • m) := by
  intro m₁ m₂ h
  have hrow : m₁.row = m₂.row := by simpa using congr_arg row h
  have hcol : m₁.col = m₂.col := by simpa using congr_arg col h
  have hword : w * m₁.word = w * m₂.word := by simpa using congr_arg word h
  exact MatrixMonomial.ext hrow hcol (mul_left_cancel hword)

/-- The orbit map $w \mapsto w \cdot m$ from `FreeMonoid α` into `MatrixMonomial ν ℓ α` at a fixed
index $m$ is injective. -/
lemma smul_left_injective (m : MatrixMonomial ν ℓ α) :
    Function.Injective (fun w : FreeMonoid α ↦ w • m) := by
  intro w₁ w₂ h
  have hword : w₁ * m.word = w₂ * m.word := by simpa using congr_arg word h
  exact mul_right_cancel hword

/-- The left action of $w \in F(\alpha)$ fixes $m \in \mathcal{M}^{\nu \times \ell}(\alpha)$ if and
only if $w = 1$. -/
@[simp]
lemma smul_eq_self_iff {w : FreeMonoid α} {m : MatrixMonomial ν ℓ α} :
    w • m = m ↔ w = 1 := by
  conv_lhs => rw [← one_smul (FreeMonoid α) m]
  exact (smul_left_injective m).eq_iff

grind_pattern smul_eq_self_iff => w • m

/-- Given matrix monomial indices $m_1, m_2 \in \mathcal{M}^{\nu \times \ell}(\alpha)$, $m_2$
*right divides* $m_1$ ($m_2 \mid_{\mathrm{r}} m_1$, or $m_2$ is a *right chip* of $m_1$) if
$w \cdot m_2 = m_1$ for some word $w \in F(\alpha)$. -/
def RightDivides (m₂ m₁ : MatrixMonomial ν ℓ α) : Prop :=
  ∃ w : FreeMonoid α, w • m₂ = m₁

/-- Definitional unfolding of `MatrixMonomial.RightDivides`. -/
lemma rightDivides_def (m₂ m₁ : MatrixMonomial ν ℓ α) :
    m₂.RightDivides m₁ = (∃ w : FreeMonoid α, w • m₂ = m₁) := by
  rfl

/-- Logical characterization of `MatrixMonomial.RightDivides`: $m_2$ right divides $m_1$ if and
only if $w \cdot m_2 = m_1$ for some $w \in F(\alpha)$. -/
@[grind =]
lemma rightDivides_iff {m₂ m₁ : MatrixMonomial ν ℓ α} :
    m₂.RightDivides m₁ ↔ ∃ w : FreeMonoid α, w • m₂ = m₁ :=
  Iff.rfl

/-- Given matrix monomial indices $m_1, m_2 \in \mathcal{M}^{\nu \times \ell}(\alpha)$, $m_2$
*properly right divides* $m_1$ (or $m_2$ is a *proper right chip* of $m_1$) if $w \cdot m_2 = m_1$
for some nonempty word $w \in F(\alpha) \setminus \{1\}$. -/
def ProperRightDivides (m₂ m₁ : MatrixMonomial ν ℓ α) : Prop :=
  ∃ w : FreeMonoid α, w ≠ 1 ∧ w • m₂ = m₁

/-- Definitional unfolding of `MatrixMonomial.ProperRightDivides`. -/
lemma properRightDivides_def (m₂ m₁ : MatrixMonomial ν ℓ α) :
    m₂.ProperRightDivides m₁ = (∃ w : FreeMonoid α, w ≠ 1 ∧ w • m₂ = m₁) := by
  rfl

/-- Logical characterization of `MatrixMonomial.ProperRightDivides`: $m_2$ properly right divides
$m_1$ if and only if $w \cdot m_2 = m_1$ for some $w \in F(\alpha)$ with $w \neq 1$. -/
@[grind =]
lemma properRightDivides_iff {m₂ m₁ : MatrixMonomial ν ℓ α} :
    m₂.ProperRightDivides m₁ ↔ ∃ w : FreeMonoid α, w ≠ 1 ∧ w • m₂ = m₁ :=
  Iff.rfl

/-- Componentwise criterion for right divisibility: $m_2 \mid_{\mathrm{r}} m_1$ if and only if
$m_1$ and $m_2$ share the same row and column indices and `m₁.word` is a left multiple of
`m₂.word` in `FreeMonoid α`. -/
lemma rightDivides_iff_components {m₂ m₁ : MatrixMonomial ν ℓ α} :
    m₂.RightDivides m₁ ↔
      m₁.row = m₂.row ∧ m₁.col = m₂.col ∧ ∃ w : FreeMonoid α, w * m₂.word = m₁.word := by
  rw [rightDivides_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨rfl, rfl, w, rfl⟩
  · rintro ⟨hrow, hcol, w, hword⟩
    exact ⟨w, MatrixMonomial.ext hrow.symm hcol.symm hword⟩

/-- Every matrix monomial index $m$ right divides $w \cdot m$ for every word $w \in F(\alpha)$. -/
lemma rightDivides_smul_self (w : FreeMonoid α) (m : MatrixMonomial ν ℓ α) :
    m.RightDivides (w • m) :=
  ⟨w, rfl⟩

/-- Every matrix monomial index $m$ properly right divides $w \cdot m$ whenever $w \neq 1$. -/
lemma properRightDivides_smul_self {w : FreeMonoid α} (hw : w ≠ 1) (m : MatrixMonomial ν ℓ α) :
    m.ProperRightDivides (w • m) :=
  ⟨w, hw, rfl⟩

/-- Right divisibility is reflexive on `MatrixMonomial ν ℓ α`. -/
@[refl]
lemma RightDivides.refl (m : MatrixMonomial ν ℓ α) : m.RightDivides m :=
  ⟨1, one_smul _ m⟩

/-- Right divisibility is transitive on `MatrixMonomial ν ℓ α`. -/
lemma RightDivides.trans {m₃ m₂ m₁ : MatrixMonomial ν ℓ α}
    (h₁ : m₃.RightDivides m₂) (h₂ : m₂.RightDivides m₁) :
    m₃.RightDivides m₁ := by
  rcases h₁ with ⟨w₁, rfl⟩
  rcases h₂ with ⟨w₂, rfl⟩
  exact ⟨w₂ * w₁, mul_smul w₂ w₁ m₃⟩

/-- If $m_2$ right divides $m_1$, then $m_1$ and $m_2$ have equal row indices. -/
lemma RightDivides.row_eq {m₂ m₁ : MatrixMonomial ν ℓ α} (h : m₂.RightDivides m₁) :
    m₁.row = m₂.row := by
  rcases h with ⟨_, rfl⟩
  rfl

/-- If $m_2$ right divides $m_1$, then $m_1$ and $m_2$ have equal column indices. -/
lemma RightDivides.col_eq {m₂ m₁ : MatrixMonomial ν ℓ α} (h : m₂.RightDivides m₁) :
    m₁.col = m₂.col := by
  rcases h with ⟨_, rfl⟩
  rfl

/-- If $m_2$ right divides $m_1$, then $\deg(m_2) \le \deg(m_1)$. -/
lemma RightDivides.degree_le {m₂ m₁ : MatrixMonomial ν ℓ α} (h : m₂.RightDivides m₁) :
    m₂.degree ≤ m₁.degree := by
  rcases h with ⟨w, rfl⟩
  simp

/-- If $m_2$ right divides $m_1$ and $\deg(m_1) \le \deg(m_2)$, then $m_1 = m_2$. -/
lemma RightDivides.eq_of_degree_le {m₂ m₁ : MatrixMonomial ν ℓ α}
    (h : m₂.RightDivides m₁) (hd : m₁.degree ≤ m₂.degree) :
    m₁ = m₂ := by
  rcases h with ⟨w, rfl⟩
  rw [degree_smul] at hd
  have hw0 : w.toList.length = 0 := by omega
  have hw1 : w = 1 := FreeMonoid.toListEquiv.injective (List.length_eq_zero_iff.mp hw0)
  rw [hw1, one_smul]

/-- Right divisibility is antisymmetric on `MatrixMonomial ν ℓ α`. -/
lemma RightDivides.antisymm {m₂ m₁ : MatrixMonomial ν ℓ α}
    (h₁ : m₂.RightDivides m₁) (h₂ : m₁.RightDivides m₂) :
    m₂ = m₁ :=
  (h₁.eq_of_degree_le h₂.degree_le).symm

/-- `MatrixMonomial.RightDivides` is a partial order relation on `MatrixMonomial ν ℓ α`. -/
instance instIsPartialOrderRightDivides : IsPartialOrder (MatrixMonomial ν ℓ α) RightDivides where
  refl := RightDivides.refl
  trans _ _ _ := RightDivides.trans
  antisymm _ _ := RightDivides.antisymm

/-- Every proper right divisor is a right divisor. -/
lemma ProperRightDivides.rightDivides {m₂ m₁ : MatrixMonomial ν ℓ α}
    (h : m₂.ProperRightDivides m₁) :
    m₂.RightDivides m₁ := by
  rcases h with ⟨w, _, hw⟩
  exact ⟨w, hw⟩

/-- If $m_2$ properly right divides $m_1$, then $\deg(m_2) < \deg(m_1)$. -/
lemma ProperRightDivides.degree_lt {m₂ m₁ : MatrixMonomial ν ℓ α}
    (h : m₂.ProperRightDivides m₁) :
    m₂.degree < m₁.degree := by
  rcases h with ⟨w, hw, rfl⟩
  rw [degree_smul]
  have hw_pos : 0 < w.toList.length := Nat.pos_of_ne_zero fun h0 ↦
    hw (FreeMonoid.toListEquiv.injective (List.length_eq_zero_iff.mp h0))
  omega

/-- If $m_2$ properly right divides $m_1$, then $m_2 \neq m_1$. -/
lemma ProperRightDivides.ne {m₂ m₁ : MatrixMonomial ν ℓ α}
    (h : m₂.ProperRightDivides m₁) :
    m₂ ≠ m₁ :=
  mt (congr_arg degree) h.degree_lt.ne

/-- Proper right divisibility is irreflexive on `MatrixMonomial ν ℓ α`. -/
lemma not_properRightDivides_self (m : MatrixMonomial ν ℓ α) :
    ¬ m.ProperRightDivides m :=
  fun h ↦ h.ne rfl

/-- $m_2$ properly right divides $m_1$ if and only if $m_2$ right divides $m_1$ and $m_1 \neq m_2$.
-/
lemma properRightDivides_iff_rightDivides_and_ne {m₂ m₁ : MatrixMonomial ν ℓ α} :
    m₂.ProperRightDivides m₁ ↔ m₂.RightDivides m₁ ∧ m₁ ≠ m₂ := by
  refine ⟨fun h ↦ ⟨h.rightDivides, h.ne.symm⟩, ?_⟩
  rintro ⟨⟨w, rfl⟩, hne⟩
  refine ⟨w, ?_, rfl⟩
  rintro rfl
  exact hne (one_smul _ m₂)

/-- $m_2$ properly right divides $m_1$ if and only if $m_2$ right divides $m_1$ and
$\deg(m_2) < \deg(m_1)$. -/
lemma properRightDivides_iff_rightDivides_and_degree_lt {m₂ m₁ : MatrixMonomial ν ℓ α} :
    m₂.ProperRightDivides m₁ ↔ m₂.RightDivides m₁ ∧ m₂.degree < m₁.degree := by
  refine ⟨fun h ↦ ⟨h.rightDivides, h.degree_lt⟩, ?_⟩
  rintro ⟨hdiv, hlt⟩
  rw [properRightDivides_iff_rightDivides_and_ne]
  refine ⟨hdiv, ?_⟩
  rintro rfl
  exact lt_irrefl _ hlt

/-- Threefold equivalence for proper right divisibility on $\mathcal{M}^{\nu \times \ell}(\alpha)$:
(1) $m_2$ properly right divides $m_1$;
(2) $m_2$ right divides $m_1$ and $m_1 \neq m_2$;
(3) $m_2$ right divides $m_1$ and $\deg(m_2) < \deg(m_1)$. -/
lemma properRightDivides_tfae (m₁ m₂ : MatrixMonomial ν ℓ α) :
    List.TFAE [m₂.ProperRightDivides m₁, m₂.RightDivides m₁ ∧ m₁ ≠ m₂,
      m₂.RightDivides m₁ ∧ m₂.degree < m₁.degree] := by
  tfae_have 1 ↔ 2 := properRightDivides_iff_rightDivides_and_ne
  tfae_have 1 ↔ 3 := properRightDivides_iff_rightDivides_and_degree_lt
  tfae_finish

/-- Proper right divisibility is transitive on `MatrixMonomial ν ℓ α`. -/
lemma ProperRightDivides.trans {m₃ m₂ m₁ : MatrixMonomial ν ℓ α}
    (h₁ : m₃.ProperRightDivides m₂) (h₂ : m₂.ProperRightDivides m₁) :
    m₃.ProperRightDivides m₁ :=
  properRightDivides_iff_rightDivides_and_degree_lt.mpr
    ⟨h₁.rightDivides.trans h₂.rightDivides, h₁.degree_lt.trans h₂.degree_lt⟩

/-- `MatrixMonomial.ProperRightDivides` is a strict partial order relation on
`MatrixMonomial ν ℓ α`. -/
instance instIsStrictOrderProperRightDivides :
    IsStrictOrder (MatrixMonomial ν ℓ α) ProperRightDivides where
  irrefl := not_properRightDivides_self
  trans _ _ _ := ProperRightDivides.trans

/-- `MatrixMonomial.ProperRightDivides` is well-founded on `MatrixMonomial ν ℓ α`, since proper
right divisibility strictly decreases `MatrixMonomial.degree`. -/
instance instWellFoundedProperRightDivides :
    WellFounded (ProperRightDivides (ν := ν) (ℓ := ℓ) (α := α)) :=
  Subrelation.wf (fun h ↦ h.degree_lt) (InvImage.wf degree wellFounded_lt)

/-- Every matrix monomial index $m_1 \in \mathcal{M}^{\nu \times \ell}(\alpha)$ has only finitely
many right divisors. -/
lemma finite_setOf_rightDivides (m₁ : MatrixMonomial ν ℓ α) :
    {m₂ : MatrixMonomial ν ℓ α | m₂.RightDivides m₁}.Finite := by
  let f : Fin (m₁.degree + 1) → MatrixMonomial ν ℓ α :=
    fun d ↦ ⟨m₁.row, m₁.col, FreeMonoid.ofList (m₁.word.toList.drop d.1)⟩
  refine (Set.finite_range f).subset ?_
  rintro m₂ ⟨w, rfl⟩
  have hlen : w.toList.length < (w • m₂).degree + 1 := by simp
  refine ⟨⟨w.toList.length, hlen⟩, ?_⟩
  refine MatrixMonomial.ext rfl rfl (FreeMonoid.toListEquiv.injective ?_)
  simp [f]

/-- For every matrix monomial index $m = (i, j, u) \in \mathcal{M}^{\nu \times \ell}(\alpha)$, the
degree-$0$ index $(i, j, 1)$ with the same row and column indices right divides $m$. -/
lemma rightDivides_mk_one (m : MatrixMonomial ν ℓ α) :
    (⟨m.row, m.col, 1⟩ : MatrixMonomial ν ℓ α).RightDivides m :=
  ⟨m.word, MatrixMonomial.ext rfl rfl (mul_one m.word)⟩

/-- In $\mathcal{M}^{1 \times 1}(\alpha)$, the identity index $(0, 0, 1)$ right divides every
matrix monomial index. -/
lemma rightDivides_one_of_subsingleton (m : MatrixMonomial 1 1 α) :
    (⟨0, 0, 1⟩ : MatrixMonomial 1 1 α).RightDivides m := by
  simpa [Subsingleton.elim m.row 0, Subsingleton.elim m.col 0] using rightDivides_mk_one m

end WordActionAndRightDivides

end MatrixMonomial

end MatrixMonomialCarrier

section RightDividesWitnesses

namespace NCMonomial

/-- Non-vacuity witness: the off-diagonal indices $(0, 1, x_1)$ and $(0, 1, x_0 x_1)$ in
$\mathcal{M}^{2 \times 2}$ ($g = 2$) are distinct. -/
lemma offDiag_x_ne_mul_x :
    (⟨0, 1, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2) ≠
      ⟨0, 1, FreeStarGen.wordX 0 * FreeStarGen.wordX 1⟩ := by
  intro h
  have hdeg := congr_arg MatrixMonomial.degree h
  simp at hdeg

/-- Non-vacuity witness for `MatrixMonomial.ProperRightDivides`: $(0, 1, x_1)$ properly right
divides $(0, 1, x_0 x_1)$ in $\mathcal{M}^{2 \times 2}$ ($g = 2$). -/
lemma properRightDivides_offDiag_mul_x :
    (⟨0, 1, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).ProperRightDivides
      ⟨0, 1, FreeStarGen.wordX 0 * FreeStarGen.wordX 1⟩ :=
  ⟨FreeStarGen.wordX 0, FreeStarGen.wordX_ne_one 0, rfl⟩

/-- Non-vacuity witness for `MatrixMonomial.RightDivides`: $(0, 1, x_1)$ right divides
$(0, 1, x_0 x_1)$ in $\mathcal{M}^{2 \times 2}$ ($g = 2$). -/
lemma rightDivides_offDiag_mul_x :
    (⟨0, 1, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).RightDivides
      ⟨0, 1, FreeStarGen.wordX 0 * FreeStarGen.wordX 1⟩ :=
  properRightDivides_offDiag_mul_x.rightDivides

/-- Non-tautology witness for `MatrixMonomial.RightDivides`: between the distinct off-diagonal
indices $(0, 1, x_1)$ and $(1, 0, x_0)$ in $\mathcal{M}^{2 \times 2}$ ($g = 2$), $(0, 1, x_1)$ does
not right divide $(1, 0, x_0)$. -/
lemma not_rightDivides_offDiag_swap :
    ¬ (⟨0, 1, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).RightDivides
        ⟨1, 0, FreeStarGen.wordX 0⟩ := by
  intro h
  have hrow := h.row_eq
  simp at hrow

/-- Non-tautology witness for `MatrixMonomial.ProperRightDivides`: between the distinct
off-diagonal indices $(0, 1, x_1)$ and $(1, 0, x_0)$ in $\mathcal{M}^{2 \times 2}$ ($g = 2$),
$(0, 1, x_1)$ does not properly right divide $(1, 0, x_0)$. -/
lemma not_properRightDivides_offDiag_swap :
    ¬ (⟨0, 1, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).ProperRightDivides
        ⟨1, 0, FreeStarGen.wordX 0⟩ :=
  fun h ↦ not_rightDivides_offDiag_swap h.rightDivides

end NCMonomial

end RightDividesWitnesses

end PaperLib
