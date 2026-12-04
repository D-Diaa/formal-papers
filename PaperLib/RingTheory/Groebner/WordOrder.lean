module

public import PaperLib.RingTheory.Groebner.StarPolynomial

/-!
# Degree Orders, Left Admissible Word Orders, and Scalar Leading Words

This module formalizes generator orderings, word degree orders, canonical degree-lexicographic
linear orders, left admissible word orders, and Levi's suffix divisibility lemma on free monoids
`FreeMonoid α` over an arbitrary alphabet `α` (specializing to `FreeStarGen g`, i.e.
$\langle x, x^* \rangle$), together with leading words, extended leading words, leading
coefficients, monicity, and degree-order identities for scalar noncommutative $*$-polynomials
$R\langle x, x^* \rangle$ (`FreeStarPoly R g`) over a polymorphic coefficient semiring $R$.

## Main declarations

- `PaperLib.FreeStarGen.equivFinAdd`, `PaperLib.FreeStarGen.instLinearOrder`,
  `PaperLib.FreeStarGen.x_lt_x_iff`, `PaperLib.FreeStarGen.xStar_lt_xStar_iff`,
  `PaperLib.FreeStarGen.x_lt_xStar`: generator index equivalence
  $\varphi_g : \Sigma_g \xrightarrow{\sim} \mathrm{Fin}(g + g)$ and canonical linear order
  $x_0 < \cdots < x_{g-1} < x_0^* < \cdots < x_{g-1}^*$ on `PaperLib.FreeStarGen g`.
- `PaperLib.FreeMonoid.IsDegreeOrder`, `PaperLib.FreeMonoid.finite_length_le`,
  `PaperLib.FreeMonoid.IsDegreeOrder.wellFoundedLT`, `PaperLib.FreeMonoid.toDegLexPair`,
  `PaperLib.FreeMonoid.degLexLinearOrder`,
  `PaperLib.FreeMonoid.isDegreeOrder_degLexLinearOrder`: word degree orders, bounded-length
  finiteness and well-foundedness over finite alphabets, and the canonical degree-lexicographic
  linear order.
- `PaperLib.FreeMonoid.IsLeftAdmissibleOrder`,
  `PaperLib.FreeMonoid.IsLeftAdmissibleOrder.le_mul_self`,
  `PaperLib.FreeMonoid.IsLeftAdmissibleOrder.lt_mul_self_of_ne_one`,
  `PaperLib.FreeMonoid.isLeftAdmissibleOrder_degLexLinearOrder`,
  `PaperLib.FreeMonoid.exists_isLeftAdmissibleOrder`,
  `PaperLib.FreeMonoid.exists_mul_eq_of_mul_eq_mul_of_length_le`,
  `PaperLib.FreeMonoid.exists_mul_eq_or_exists_mul_eq_of_mul_eq_mul`: left admissible word orders,
  monotonicity and self-multiplication bounds, degree-lexicographic admissibility, existence over
  any finite alphabet, and Levi's suffix divisibility lemma.
- `PaperLib.FreeStarPoly.leadingWord`, `PaperLib.FreeStarPoly.leadingWordOpt`,
  `PaperLib.FreeStarPoly.leadingCoeff`, `PaperLib.FreeStarPoly.IsMonic`,
  `PaperLib.FreeStarPoly.length_leadingWord_eq_natDegree`,
  `PaperLib.FreeStarPoly.coe_length_leadingWord_eq_degree`: leading word $\mathrm{lw}(p)$, extended
  leading word $\widehat{\mathrm{lw}}(p)$, leading coefficient $\mathrm{lc}(p)$, monicity, support
  and monomial formulas, witnesses, and $|\mathrm{lw}(p)| = \deg_{\mathbb{N}}(p) = \deg(p)$.
-/

public section

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

namespace FreeStarGen

variable {g : ℕ}

/-- Generator index bijection $\varphi_g : \Sigma_g \xrightarrow{\sim} \mathrm{Fin}(g + g)$
sending $x_i \mapsto i$ and $x_i^* \mapsto g + i$. -/
def equivFinAdd : FreeStarGen g ≃ Fin (g + g) := equivSum.trans finSumFinEquiv

/-- Definitional unfolding of `FreeStarGen.equivFinAdd`. -/
lemma equivFinAdd_def : equivFinAdd (g := g) = equivSum.trans finSumFinEquiv := by rfl

/-- `FreeStarGen.equivFinAdd` applies `finSumFinEquiv` after `FreeStarGen.equivSum`. -/
lemma equivFinAdd_apply (a : FreeStarGen g) :
    equivFinAdd a = finSumFinEquiv (equivSum a) := by rfl

/-- `FreeStarGen.equivFinAdd.symm` applies `equivSum.symm` after `finSumFinEquiv.symm`. -/
@[simp, grind =]
lemma equivFinAdd_symm_apply (k : Fin (g + g)) :
    equivFinAdd.symm k = equivSum.symm (finSumFinEquiv.symm k) := by rfl

/-- `FreeStarGen.equivFinAdd` maps `FreeStarGen.x i` to `Fin.castAdd g i`. -/
@[simp, grind =]
lemma equivFinAdd_x (i : Fin g) : equivFinAdd (x i) = Fin.castAdd g i := by
  simp [equivFinAdd_apply]

/-- `FreeStarGen.equivFinAdd` maps `FreeStarGen.xStar i` to `Fin.natAdd g i`. -/
@[simp, grind =]
lemma equivFinAdd_xStar (i : Fin g) : equivFinAdd (xStar i) = Fin.natAdd g i := by
  simp [equivFinAdd_apply]

/-- Canonical linear order on `FreeStarGen g` pulled back along `FreeStarGen.equivFinAdd`,
ordering $x_0 < \cdots < x_{g-1} < x_0^* < \cdots < x_{g-1}^*$ while preserving
`FreeStarGen.instDecidableEq` definitionally. -/
instance instLinearOrder : LinearOrder (FreeStarGen g) :=
  let inst := LinearOrder.lift' (equivFinAdd (g := g)) equivFinAdd.injective
  { inst with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b ↦
      (inst.compare_eq_compareOfLessAndEq a b).trans (by
        simp only [compareOfLessAndEq]; split_ifs <;> rfl) }

private lemma lt_iff_equivFinAdd_lt {a b : FreeStarGen g} :
    a < b ↔ equivFinAdd a < equivFinAdd b := Iff.rfl

/-- Strict order on `x`-generators matches the index order on `Fin g`. -/
@[simp, grind =]
lemma x_lt_x_iff {i j : Fin g} : (x i : FreeStarGen g) < x j ↔ i < j := by
  rw [lt_iff_equivFinAdd_lt, equivFinAdd_x, equivFinAdd_x, Fin.lt_def, Fin.val_castAdd,
    Fin.val_castAdd, ← Fin.lt_def]

/-- Strict order on `xStar`-generators matches the index order on `Fin g`. -/
@[simp, grind =]
lemma xStar_lt_xStar_iff {i j : Fin g} : (xStar i : FreeStarGen g) < xStar j ↔ i < j := by
  rw [lt_iff_equivFinAdd_lt, equivFinAdd_xStar, equivFinAdd_xStar, Fin.lt_def, Fin.val_natAdd,
    Fin.val_natAdd, add_lt_add_iff_left, ← Fin.lt_def]

/-- Every `x`-generator is strictly less than every `xStar`-generator. -/
@[simp, grind ←]
lemma x_lt_xStar (i j : Fin g) : (x i : FreeStarGen g) < xStar j := by
  rw [lt_iff_equivFinAdd_lt, equivFinAdd_x, equivFinAdd_xStar, Fin.lt_def, Fin.val_castAdd,
    Fin.val_natAdd]
  exact i.isLt.trans_le (Nat.le_add_right g j)

end FreeStarGen

namespace FreeMonoid

open _root_.FreeMonoid

section WordDegreeOrder

variable {α : Type*}

variable (α) in
/-- A linear order on `FreeMonoid α` is a degree order if $|w_1| < |w_2| \implies w_1 < w_2$
for all words $w_1, w_2 \in F(\alpha)$. -/
def IsDegreeOrder [LinearOrder (FreeMonoid α)] : Prop :=
  ∀ w₁ w₂ : FreeMonoid α, w₁.toList.length < w₂.toList.length → w₁ < w₂

variable (α) in
/-- Definitional unfolding of `FreeMonoid.IsDegreeOrder`. -/
lemma isDegreeOrder_def [LinearOrder (FreeMonoid α)] :
    IsDegreeOrder α =
      ∀ w₁ w₂ : FreeMonoid α, w₁.toList.length < w₂.toList.length → w₁ < w₂ := by rfl

/-- Characterization of `FreeMonoid.IsDegreeOrder`. -/
@[grind =]
lemma isDegreeOrder_iff [LinearOrder (FreeMonoid α)] :
    IsDegreeOrder α ↔ ∀ w₁ w₂ : FreeMonoid α, w₁.toList.length < w₂.toList.length → w₁ < w₂ :=
  Iff.rfl

/-- Under a degree order on `FreeMonoid α`, $|w_1| < |w_2|$ implies $w_1 < w_2$. -/
lemma IsDegreeOrder.lt_of_length_lt [LinearOrder (FreeMonoid α)] (h : IsDegreeOrder α)
    {w₁ w₂ : FreeMonoid α} (hlen : w₁.toList.length < w₂.toList.length) : w₁ < w₂ :=
  h w₁ w₂ hlen

/-- Under a degree order on `FreeMonoid α`, $w_1 \le w_2$ implies $|w_1| \le |w_2|$. -/
lemma IsDegreeOrder.length_le_of_le [LinearOrder (FreeMonoid α)] (h : IsDegreeOrder α)
    {w₁ w₂ : FreeMonoid α} (hle : w₁ ≤ w₂) : w₁.toList.length ≤ w₂.toList.length := by
  by_contra! hlt; exact not_lt_of_ge hle (h w₂ w₁ hlt)

/-- Under a degree order on `FreeMonoid α`, $1 \le w$ for all `w : FreeMonoid α`. -/
lemma IsDegreeOrder.one_le [LinearOrder (FreeMonoid α)] (h : IsDegreeOrder α) (w : FreeMonoid α) :
    (1 : FreeMonoid α) ≤ w := by
  by_cases hw : w = 1
  · subst hw; exact le_rfl
  · have hne : w.toList.length ≠ 0 := by
      rwa [ne_eq, List.length_eq_zero_iff, ← toList_one, ← _root_.FreeMonoid.ext_iff]
    exact (h 1 w (by simpa using Nat.pos_of_ne_zero hne)).le

/-- Under a degree order on `FreeMonoid α`, $1 < w$ for every $w \neq 1$. -/
lemma IsDegreeOrder.one_lt_of_ne_one [LinearOrder (FreeMonoid α)] (h : IsDegreeOrder α)
    {w : FreeMonoid α} (hw : w ≠ 1) : (1 : FreeMonoid α) < w :=
  lt_of_le_of_ne (h.one_le w) hw.symm

/-- Under a degree order on `FreeMonoid α`, $w \le 1$ if and only if $w = 1$. -/
lemma IsDegreeOrder.le_one_iff_eq_one [LinearOrder (FreeMonoid α)] (h : IsDegreeOrder α)
    {w : FreeMonoid α} : w ≤ 1 ↔ w = 1 :=
  ⟨fun hw ↦ le_antisymm hw (h.one_le w), fun hw ↦ hw.le⟩

/-- Over any finite alphabet `α`, the set of words in `FreeMonoid α` of length at most $d$ is
finite. -/
lemma finite_length_le [Finite α] (d : ℕ) : {w : FreeMonoid α | w.toList.length ≤ d}.Finite := by
  let f : (Σ k : Fin (d + 1), Fin k → α) → FreeMonoid α := fun s ↦ ofList (List.ofFn s.2)
  refine Set.Finite.subset (Set.finite_range f) fun w hw ↦ ?_
  rw [Set.mem_ofPred_eq] at hw
  exact ⟨⟨⟨w.toList.length, Nat.lt_succ_of_le hw⟩, w.toList.get⟩, by ext1; simp [f]⟩

/-- Every degree order on `FreeMonoid α` over a finite alphabet `α` has well-founded `<`. -/
theorem IsDegreeOrder.wellFoundedLT [Finite α] [LinearOrder (FreeMonoid α)] (h : IsDegreeOrder α) :
    WellFoundedLT (FreeMonoid α) := by
  refine ⟨fun w₀ ↦ ?_⟩
  have hfin : {w : FreeMonoid α | w.toList.length ≤ w₀.toList.length}.Finite :=
    finite_length_le w₀.toList.length
  have hwf : WellFounded
      (fun a b : {w : FreeMonoid α | w.toList.length ≤ w₀.toList.length} ↦
        (a : FreeMonoid α) < b) :=
    @Finite.wellFounded_of_trans_of_irrefl _ hfin.to_subtype _
      ⟨fun _ _ _ ↦ lt_trans⟩ ⟨fun _ ↦ lt_irrefl _⟩
  have hacc : ∀ x : {w : FreeMonoid α | w.toList.length ≤ w₀.toList.length},
      Acc (· < ·) (x : FreeMonoid α) := fun x ↦
    hwf.induction x fun x ih ↦ Acc.intro (x : FreeMonoid α) fun y hy ↦
      ih ⟨y, (h.length_le_of_le hy.le).trans x.2⟩ hy
  exact hacc ⟨w₀, le_rfl (a := w₀.toList.length)⟩

/-- Every degree order on $\langle x, x^* \rangle$ (`FreeMonoid (FreeStarGen g)`) has
well-founded `<`. -/
lemma IsDegreeOrder.wellFoundedLT_freeStarGen {g : ℕ} [LinearOrder (FreeMonoid (FreeStarGen g))]
    (h : IsDegreeOrder (FreeStarGen g)) : WellFoundedLT (FreeMonoid (FreeStarGen g)) :=
  h.wellFoundedLT

/-- Encoding $\Phi_{\mathrm{deglex}} : F(\alpha) \to \mathbb{N} \times_{\mathrm{lex}} \alpha^*$
sending $w \mapsto (|w|, w)$ for the canonical degree-lexicographic order. -/
@[expose] def toDegLexPair (w : FreeMonoid α) : ℕ ×ₗ List α := toLex (w.toList.length, w.toList)

/-- Evaluation of `FreeMonoid.toDegLexPair` as `toLex (w.toList.length, w.toList)`. -/
@[simp, grind =]
lemma toDegLexPair_eq (w : FreeMonoid α) :
    toDegLexPair w = toLex (w.toList.length, w.toList) := by rfl

/-- The degree-lexicographic encoding `FreeMonoid.toDegLexPair` is injective. -/
lemma toDegLexPair_injective : Function.Injective (toDegLexPair (α := α)) :=
  fun _ _ h ↦ toListEquiv.injective (congr_arg (Prod.snd ∘ ofLex) h)

variable (α) in
/-- Canonical degree-lexicographic linear order $\le_{\mathrm{deglex}}$ on `FreeMonoid α` induced
by a linear order on `α`, comparing first by word length and breaking ties lexicographically on
`toList`, while preserving `FreeMonoid.instDecidableEq` definitionally. -/
@[instance_reducible]
def degLexLinearOrder [LinearOrder α] : LinearOrder (FreeMonoid α) :=
  let inst := LinearOrder.lift' (toDegLexPair (α := α)) toDegLexPair_injective
  { inst with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b ↦
      (inst.compare_eq_compareOfLessAndEq a b).trans (by
        simp only [compareOfLessAndEq]; split_ifs <;> rfl) }

end WordDegreeOrder

section DegLexDegreeOrder

variable {α : Type*} [LinearOrder α]

attribute [local instance] degLexLinearOrder

/-- Strict inequality in `degLexLinearOrder α` reduces to `toDegLexPair`. -/
lemma degLexLinearOrder_lt_iff {w₁ w₂ : FreeMonoid α} :
    w₁ < w₂ ↔ toDegLexPair w₁ < toDegLexPair w₂ :=
  Iff.rfl

/-- Weak inequality in `degLexLinearOrder α` reduces to `toDegLexPair`. -/
lemma degLexLinearOrder_le_iff {w₁ w₂ : FreeMonoid α} :
    w₁ ≤ w₂ ↔ toDegLexPair w₁ ≤ toDegLexPair w₂ :=
  Iff.rfl

/-- For any linearly ordered alphabet `α`, `degLexLinearOrder α` is a degree order on
`FreeMonoid α`. -/
theorem isDegreeOrder_degLexLinearOrder : IsDegreeOrder α :=
  fun _ _ hlen ↦ Prod.Lex.left _ _ hlen

/-- Non-vacuity witness for `FreeMonoid.IsDegreeOrder`: for any linearly ordered alphabet `α`,
there exists a linear order on `FreeMonoid α` that is a degree order. -/
lemma exists_isDegreeOrder : ∃ inst : LinearOrder (FreeMonoid α), @IsDegreeOrder α inst :=
  ⟨degLexLinearOrder α, isDegreeOrder_degLexLinearOrder⟩

/-- When `α` is nonempty and linearly ordered, the reverse linear order `(FreeMonoid α)ᵒᵈ` of
`degLexLinearOrder α` is not a degree order. -/
lemma not_isDegreeOrder_orderDual_degLexLinearOrder [Nonempty α] :
    ¬ @IsDegreeOrder α (inferInstanceAs (LinearOrder (FreeMonoid α)ᵒᵈ)) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro hdeg
  have hlen : (1 : FreeMonoid α).toList.length < (of a).toList.length := by simp
  exact lt_asymm (isDegreeOrder_degLexLinearOrder 1 (of a) hlen) (hdeg 1 (of a) hlen)

/-- Non-tautology witness for `FreeMonoid.IsDegreeOrder`: when `α` is nonempty and linearly
ordered, there exists a linear order on `FreeMonoid α` that is not a degree order. -/
lemma exists_not_isDegreeOrder [Nonempty α] :
    ∃ inst : LinearOrder (FreeMonoid α), ¬ @IsDegreeOrder α inst :=
  ⟨inferInstanceAs (LinearOrder (FreeMonoid α)ᵒᵈ), not_isDegreeOrder_orderDual_degLexLinearOrder⟩

/-- Non-tautology `[Nontrivial]` witness for `FreeMonoid.IsDegreeOrder`: when `α` is nontrivial
and linearly ordered, there exists a linear order on `FreeMonoid α` that is not a degree order. -/
lemma exists_not_isDegreeOrder_of_nontrivial [Nontrivial α] :
    ∃ inst : LinearOrder (FreeMonoid α), ¬ @IsDegreeOrder α inst :=
  exists_not_isDegreeOrder

end DegLexDegreeOrder

/-- For every $g \in \mathbb{N}$, $\langle x, x^* \rangle$ admits a degree order. -/
lemma exists_isDegreeOrder_freeStarGen (g : ℕ) :
    ∃ inst : LinearOrder (FreeMonoid (FreeStarGen g)), @IsDegreeOrder (FreeStarGen g) inst :=
  exists_isDegreeOrder

/-- For every $g \ge 1$, there exists a linear order on $\langle x, x^* \rangle$ that is not a
degree order. -/
lemma exists_not_isDegreeOrder_freeStarGen (g : ℕ) [NeZero g] :
    ∃ inst : LinearOrder (FreeMonoid (FreeStarGen g)), ¬ @IsDegreeOrder (FreeStarGen g) inst :=
  have : Nonempty (FreeStarGen g) := ⟨FreeStarGen.x 0⟩
  exists_not_isDegreeOrder

/-- Concrete non-tautology witness for `FreeMonoid.IsDegreeOrder` on `FreeMonoid (FreeStarGen 2)`.
-/
lemma exists_not_isDegreeOrder_freeStarGen_two :
    ∃ inst : LinearOrder (FreeMonoid (FreeStarGen 2)), ¬ @IsDegreeOrder (FreeStarGen 2) inst :=
  exists_not_isDegreeOrder_freeStarGen 2

section LeftAdmissibleWordOrder

variable {α : Type*}

variable (α) in
/-- A linear order on `FreeMonoid α` is a left admissible order if `<` is well-founded and left
multiplication strictly preserves `<` ($a < b \implies c a < c b$ for all $a, b, c$). -/
def IsLeftAdmissibleOrder [LinearOrder (FreeMonoid α)] : Prop :=
  WellFoundedLT (FreeMonoid α) ∧ ∀ a b c : FreeMonoid α, a < b → c * a < c * b

variable (α) in
/-- Definitional unfolding of `FreeMonoid.IsLeftAdmissibleOrder`. -/
lemma isLeftAdmissibleOrder_def [LinearOrder (FreeMonoid α)] :
    IsLeftAdmissibleOrder α =
      (WellFoundedLT (FreeMonoid α) ∧
        ∀ a b c : FreeMonoid α, a < b → c * a < c * b) := by rfl

/-- Characterization of `FreeMonoid.IsLeftAdmissibleOrder`. -/
@[grind =]
lemma isLeftAdmissibleOrder_iff [LinearOrder (FreeMonoid α)] :
    IsLeftAdmissibleOrder α ↔
      WellFoundedLT (FreeMonoid α) ∧ ∀ a b c : FreeMonoid α, a < b → c * a < c * b := Iff.rfl

/-- Every left admissible order on `FreeMonoid α` has well-founded `<`. -/
lemma IsLeftAdmissibleOrder.wellFoundedLT [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) : WellFoundedLT (FreeMonoid α) := h.1

/-- Every left admissible order on `FreeMonoid α` satisfies `MulLeftStrictMono`. -/
lemma IsLeftAdmissibleOrder.mulLeftStrictMono [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) : MulLeftStrictMono (FreeMonoid α) :=
  ⟨fun c a b hab ↦ h.2 a b c hab⟩

/-- A linear order on `FreeMonoid α` is left admissible if and only if `<` is well-founded and
$w \mapsto c w$ is strictly monotone for all $c \in F(\alpha)$ (`MulLeftStrictMono`). -/
lemma isLeftAdmissibleOrder_iff_wellFoundedLT_and_mulLeftStrictMono [LinearOrder (FreeMonoid α)] :
    IsLeftAdmissibleOrder α ↔ WellFoundedLT (FreeMonoid α) ∧ MulLeftStrictMono (FreeMonoid α) :=
  ⟨fun h ↦ ⟨h.wellFoundedLT, h.mulLeftStrictMono⟩,
    fun ⟨hwf, hmono⟩ ↦ ⟨hwf, fun _ _ c hab ↦ hmono.elim c hab⟩⟩

/-- Under a left admissible order on `FreeMonoid α`, $a < b$ implies $c a < c b$. -/
lemma IsLeftAdmissibleOrder.mul_lt_mul_left [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) {a b : FreeMonoid α} (c : FreeMonoid α) (hab : a < b) :
    c * a < c * b := h.mulLeftStrictMono.elim c hab

/-- Under a left admissible order on `FreeMonoid α`, $a \le b$ implies $c a \le c b$. -/
lemma IsLeftAdmissibleOrder.mul_le_mul_left [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) {a b : FreeMonoid α} (c : FreeMonoid α) (hab : a ≤ b) :
    c * a ≤ c * b :=
  hab.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦ (h.mul_lt_mul_left c hlt).le

/-- Under a left admissible order on `FreeMonoid α`, $c a < c b$ implies $a < b$. -/
lemma IsLeftAdmissibleOrder.lt_of_mul_lt_mul_left [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) {a b c : FreeMonoid α} (hcab : c * a < c * b) : a < b := by
  by_contra! hle; exact not_le_of_gt hcab (h.mul_le_mul_left c hle)

/-- Under a left admissible order on `FreeMonoid α`, $c a \le c b$ implies $a \le b$. -/
lemma IsLeftAdmissibleOrder.le_of_mul_le_mul_left [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) {a b c : FreeMonoid α} (hcab : c * a ≤ c * b) : a ≤ b := by
  by_contra! hlt; exact not_lt_of_ge hcab (h.mul_lt_mul_left c hlt)

/-- Under a left admissible order on `FreeMonoid α`, $c a < c b$ if and only if $a < b$. -/
lemma IsLeftAdmissibleOrder.mul_lt_mul_left_iff [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) {a b c : FreeMonoid α} : c * a < c * b ↔ a < b :=
  ⟨h.lt_of_mul_lt_mul_left, h.mul_lt_mul_left c⟩

/-- Under a left admissible order on `FreeMonoid α`, $c a \le c b$ if and only if $a \le b$. -/
lemma IsLeftAdmissibleOrder.mul_le_mul_left_iff [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) {a b c : FreeMonoid α} : c * a ≤ c * b ↔ a ≤ b :=
  ⟨h.le_of_mul_le_mul_left, h.mul_le_mul_left c⟩

/-- Under a left admissible order on `FreeMonoid α`, $a \le c a$ for all words $a, c$. -/
theorem IsLeftAdmissibleOrder.le_mul_self [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) (c a : FreeMonoid α) : a ≤ c * a := by
  induction a using h.wellFoundedLT.induction with
  | ind a ih =>
    by_contra! hlt
    exact not_lt_of_ge (ih (c * a) hlt) (h.mul_lt_mul_left c hlt)

/-- Under a left admissible order on `FreeMonoid α`, $a < c a$ whenever $c \neq 1$. -/
theorem IsLeftAdmissibleOrder.lt_mul_self_of_ne_one [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) {c : FreeMonoid α} (hc : c ≠ 1) (a : FreeMonoid α) :
    a < c * a :=
  lt_of_le_of_ne (h.le_mul_self c a) (Ne.symm (mt mul_eq_right.mp hc))

/-- Under a left admissible order on `FreeMonoid α`, $1 \le c$ for all words $c$. -/
lemma IsLeftAdmissibleOrder.one_le [LinearOrder (FreeMonoid α)] (h : IsLeftAdmissibleOrder α)
    (c : FreeMonoid α) : (1 : FreeMonoid α) ≤ c := by simpa using h.le_mul_self c 1

/-- Under a left admissible order on `FreeMonoid α`, $1 < c$ whenever $c \neq 1$. -/
lemma IsLeftAdmissibleOrder.one_lt_of_ne_one [LinearOrder (FreeMonoid α)]
    (h : IsLeftAdmissibleOrder α) {c : FreeMonoid α} (hc : c ≠ 1) : (1 : FreeMonoid α) < c := by
  simpa using h.lt_mul_self_of_ne_one hc 1

/-- Levi's lemma for words in `FreeMonoid α`: if $u_1 w_1 = u_2 w_2$ and $|w_1| \le |w_2|$,
then there exists $v \in F(\alpha)$ such that $v w_1 = w_2$. -/
theorem exists_mul_eq_of_mul_eq_mul_of_length_le {u₁ u₂ w₁ w₂ : FreeMonoid α}
    (h : u₁ * w₁ = u₂ * w₂) (hlen : w₁.toList.length ≤ w₂.toList.length) :
    ∃ v : FreeMonoid α, v * w₁ = w₂ := by
  have hlist : u₁.toList ++ w₁.toList = u₂.toList ++ w₂.toList := by
    simpa [toList_mul] using congr_arg toList h
  have hlen_eq : u₁.toList.length + w₁.toList.length = u₂.toList.length + w₂.toList.length := by
    simpa using congr_arg List.length hlist
  have hu : u₂.toList.length ≤ u₁.toList.length := by omega
  refine ⟨ofList (u₁.toList.drop u₂.toList.length), ?_⟩
  ext1; rw [toList_mul, toList_ofList, ← List.drop_append_of_le_length hu, hlist, List.drop_left]

/-- Levi's suffix divisibility disjunction in `FreeMonoid α`: if $u_1 w_1 = u_2 w_2$, then
either $w_1$ right divides $w_2$ ($\exists v,\, v w_1 = w_2$) or $w_2$ right divides $w_1$
($\exists v,\, v w_2 = w_1$). -/
theorem exists_mul_eq_or_exists_mul_eq_of_mul_eq_mul {u₁ u₂ w₁ w₂ : FreeMonoid α}
    (h : u₁ * w₁ = u₂ * w₂) :
    (∃ v : FreeMonoid α, v * w₁ = w₂) ∨ (∃ v : FreeMonoid α, v * w₂ = w₁) :=
  (le_total w₁.toList.length w₂.toList.length).imp
    (exists_mul_eq_of_mul_eq_mul_of_length_le h)
    (exists_mul_eq_of_mul_eq_mul_of_length_le h.symm)

end LeftAdmissibleWordOrder

section DegLexLeftAdmissibleWordOrder

variable {α : Type*} [LinearOrder α]

attribute [local instance] degLexLinearOrder

/-- Over any finite linearly ordered alphabet `α`, `degLexLinearOrder α` on `FreeMonoid α` is left
admissible. -/
theorem isLeftAdmissibleOrder_degLexLinearOrder [Finite α] : IsLeftAdmissibleOrder α := by
  refine ⟨isDegreeOrder_degLexLinearOrder.wellFoundedLT, fun a b c hab ↦ ?_⟩
  rw [degLexLinearOrder_lt_iff] at hab ⊢
  rcases Prod.Lex.lt_iff.mp hab with hlen | ⟨hlen, hlex⟩
  · apply Prod.Lex.left
    simp only [toDegLexPair_eq, ofLex_toLex, toList_mul, List.length_append] at hlen ⊢; omega
  · refine (Prod.Lex.lt_iff (x := toDegLexPair (c * a)) (y := toDegLexPair (c * b))).mpr
      (Or.inr ⟨?_, ?_⟩)
    · simp only [toDegLexPair_eq, ofLex_toLex, toList_mul, List.length_append] at hlen ⊢; omega
    · simp only [toDegLexPair_eq, ofLex_toLex, toList_mul] at hlex ⊢
      exact List.Lex.append_left (· < ·) hlex c.toList

/-- Over any finite linearly ordered alphabet `α`, `FreeMonoid α` admits a left admissible order. -/
lemma exists_isLeftAdmissibleOrder_of_linearOrder [Finite α] :
    ∃ inst : LinearOrder (FreeMonoid α), @IsLeftAdmissibleOrder α inst :=
  ⟨degLexLinearOrder α, isLeftAdmissibleOrder_degLexLinearOrder⟩

/-- When `α` is nonempty and linearly ordered, the reverse linear order `(FreeMonoid α)ᵒᵈ` of
`degLexLinearOrder α` is not left admissible. -/
lemma not_isLeftAdmissibleOrder_orderDual_degLexLinearOrder [Nonempty α] :
    ¬ @IsLeftAdmissibleOrder α (inferInstanceAs (LinearOrder (FreeMonoid α)ᵒᵈ)) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro hadm
  have h1 : of a ≤ (1 : FreeMonoid α) :=
    @IsLeftAdmissibleOrder.one_le α (inferInstanceAs (LinearOrder (FreeMonoid α)ᵒᵈ)) hadm (of a)
  exact not_lt_of_ge h1 (isDegreeOrder_degLexLinearOrder 1 (of a) (by simp))

/-- Non-tautology witness for `FreeMonoid.IsLeftAdmissibleOrder`: when `α` is nonempty and
linearly ordered, the dual of `degLexLinearOrder α` is not left admissible. -/
lemma exists_not_isLeftAdmissibleOrder [Nonempty α] :
    ∃ inst : LinearOrder (FreeMonoid α), ¬ @IsLeftAdmissibleOrder α inst :=
  ⟨inferInstanceAs (LinearOrder (FreeMonoid α)ᵒᵈ),
    not_isLeftAdmissibleOrder_orderDual_degLexLinearOrder⟩

/-- Non-tautology `[Nontrivial]` witness for `FreeMonoid.IsLeftAdmissibleOrder`: when `α` is
nontrivial and linearly ordered, there exists a linear order on `FreeMonoid α` that is not left
admissible. -/
lemma exists_not_isLeftAdmissibleOrder_of_nontrivial [Nontrivial α] :
    ∃ inst : LinearOrder (FreeMonoid α), ¬ @IsLeftAdmissibleOrder α inst :=
  exists_not_isLeftAdmissibleOrder

end DegLexLeftAdmissibleWordOrder

/-- Every `FreeMonoid α` over a finite alphabet `α` admits a left admissible order. -/
theorem exists_isLeftAdmissibleOrder {α : Type*} [Finite α] :
    ∃ inst : LinearOrder (FreeMonoid α), @IsLeftAdmissibleOrder α inst := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let instα : LinearOrder α := LinearOrder.lift' e e.injective
  exact ⟨@degLexLinearOrder α instα, @isLeftAdmissibleOrder_degLexLinearOrder α instα _⟩

/-- For every $g \in \mathbb{N}$, $\langle x, x^* \rangle$ admits a left admissible order. -/
lemma exists_isLeftAdmissibleOrder_freeStarGen (g : ℕ) :
    ∃ inst : LinearOrder (FreeMonoid (FreeStarGen g)),
      @IsLeftAdmissibleOrder (FreeStarGen g) inst :=
  exists_isLeftAdmissibleOrder

/-- For every $g \ge 1$, there exists a linear order on $\langle x, x^* \rangle$ that is not left
admissible. -/
lemma exists_not_isLeftAdmissibleOrder_freeStarGen (g : ℕ) [NeZero g] :
    ∃ inst : LinearOrder (FreeMonoid (FreeStarGen g)),
      ¬ @IsLeftAdmissibleOrder (FreeStarGen g) inst :=
  have : Nonempty (FreeStarGen g) := ⟨FreeStarGen.x 0⟩
  exists_not_isLeftAdmissibleOrder

/-- Concrete non-tautology witness for `FreeMonoid.IsLeftAdmissibleOrder` on
`FreeMonoid (FreeStarGen 2)`. -/
lemma exists_not_isLeftAdmissibleOrder_freeStarGen_two :
    ∃ inst : LinearOrder (FreeMonoid (FreeStarGen 2)),
      ¬ @IsLeftAdmissibleOrder (FreeStarGen 2) inst :=
  exists_not_isLeftAdmissibleOrder_freeStarGen 2

end FreeMonoid

namespace FreeStarPoly

section ScalarLeadingWord

variable {R : Type*} [Semiring R] {g : ℕ} [LinearOrder (FreeMonoid (FreeStarGen g))]

/-- Given a linear order on $\langle x, x^* \rangle$, the leading word $\mathrm{lw}(p)$ of a
nonzero scalar polynomial $p \in R\langle x, x^* \rangle$ is the greatest word in its support. -/
def leadingWord (p : FreeStarPoly R g) (hp : p ≠ 0) : FreeMonoid (FreeStarGen g) :=
  p.coeff.support.max' (coeff_support_nonempty_iff.mpr hp)

/-- Definitional unfolding of `FreeStarPoly.leadingWord`. -/
lemma leadingWord_def (p : FreeStarPoly R g) (hp : p ≠ 0) :
    p.leadingWord hp = p.coeff.support.max' (coeff_support_nonempty_iff.mpr hp) := by rfl

/-- The extended leading word $\widehat{\mathrm{lw}}(p)$ of $p \in R\langle x, x^* \rangle$ valued
in `WithBot (FreeMonoid (FreeStarGen g))`, equal to $\sup(\mathrm{supp}(p))$ (`⊥` when $p = 0$). -/
def leadingWordOpt (p : FreeStarPoly R g) : WithBot (FreeMonoid (FreeStarGen g)) :=
  p.coeff.support.max

/-- Definitional unfolding of `FreeStarPoly.leadingWordOpt`. -/
lemma leadingWordOpt_def (p : FreeStarPoly R g) :
    p.leadingWordOpt = p.coeff.support.max := by rfl

/-- The leading coefficient $\mathrm{lc}(p) := p_{\mathrm{lw}(p)} \in R$ of a nonzero scalar
polynomial $p \in R\langle x, x^* \rangle$. -/
def leadingCoeff (p : FreeStarPoly R g) (hp : p ≠ 0) : R := p.coeff (p.leadingWord hp)

/-- Definitional unfolding of `FreeStarPoly.leadingCoeff`. -/
lemma leadingCoeff_def (p : FreeStarPoly R g) (hp : p ≠ 0) :
    p.leadingCoeff hp = p.coeff (p.leadingWord hp) := by rfl

/-- A scalar polynomial $p \in R\langle x, x^* \rangle$ is monic if $p \neq 0$ and
$\mathrm{lc}(p) = 1$. -/
def IsMonic (p : FreeStarPoly R g) : Prop := ∃ hp : p ≠ 0, p.leadingCoeff hp = 1

/-- Definitional unfolding of `FreeStarPoly.IsMonic`. -/
lemma isMonic_def (p : FreeStarPoly R g) :
    p.IsMonic = ∃ hp : p ≠ 0, p.leadingCoeff hp = 1 := by rfl

/-- Characterization of `FreeStarPoly.IsMonic`. -/
@[grind =]
lemma isMonic_iff {p : FreeStarPoly R g} : p.IsMonic ↔ ∃ hp : p ≠ 0, p.leadingCoeff hp = 1 :=
  Iff.rfl

/-- Every monic scalar polynomial is nonzero. -/
lemma IsMonic.ne_zero {p : FreeStarPoly R g} (hp : p.IsMonic) : p ≠ 0 := hp.1

/-- The leading coefficient of a monic scalar polynomial is $1$. -/
lemma IsMonic.leadingCoeff_eq_one {p : FreeStarPoly R g} (hp : p.IsMonic) :
    p.leadingCoeff hp.ne_zero = 1 := hp.2

/-- The leading word of a nonzero scalar polynomial belongs to `p.coeff.support`. -/
lemma leadingWord_mem_support (p : FreeStarPoly R g) (hp : p ≠ 0) :
    p.leadingWord hp ∈ p.coeff.support := Finset.max'_mem _ _

/-- The leading coefficient of a nonzero scalar polynomial is nonzero. -/
lemma leadingCoeff_ne_zero (p : FreeStarPoly R g) (hp : p ≠ 0) : p.leadingCoeff hp ≠ 0 :=
  Finsupp.mem_support_iff.mp (p.leadingWord_mem_support hp)

/-- Every word in the support of a nonzero scalar polynomial $p$ is at most `p.leadingWord hp`. -/
lemma le_leadingWord_of_mem_support {p : FreeStarPoly R g} (hp : p ≠ 0)
    {w : FreeMonoid (FreeStarGen g)} (hw : w ∈ p.coeff.support) : w ≤ p.leadingWord hp :=
  Finset.le_max' _ _ hw

/-- Characterization of `p.leadingWord hp = w`: $w \in \mathrm{supp}(p)$ and $w' \le w$ for all
$w' \in \mathrm{supp}(p)$. -/
lemma leadingWord_eq_iff {p : FreeStarPoly R g} (hp : p ≠ 0) {w : FreeMonoid (FreeStarGen g)} :
    p.leadingWord hp = w ↔ w ∈ p.coeff.support ∧ ∀ w' ∈ p.coeff.support, w' ≤ w :=
  ⟨by rintro rfl; exact ⟨p.leadingWord_mem_support hp, fun _ ↦ le_leadingWord_of_mem_support hp⟩,
    fun ⟨hw, hmax⟩ ↦ le_antisymm (Finset.max'_le _ _ _ hmax) (le_leadingWord_of_mem_support hp hw)⟩

/-- For $p \neq 0$, `p.leadingWordOpt` equals the coercion of `p.leadingWord hp`. -/
lemma leadingWordOpt_eq_coe (p : FreeStarPoly R g) (hp : p ≠ 0) :
    p.leadingWordOpt = p.leadingWord hp :=
  le_antisymm
    (Finset.sup_le fun _ hw ↦ WithBot.coe_le_coe.mpr (le_leadingWord_of_mem_support hp hw))
    (Finset.le_max (p.leadingWord_mem_support hp))

/-- The extended leading word of $0$ is `⊥`. -/
@[simp, grind =]
lemma leadingWordOpt_zero : (0 : FreeStarPoly R g).leadingWordOpt = ⊥ := by simp [leadingWordOpt]

/-- `p.leadingWordOpt = ⊥` if and only if $p = 0$. -/
@[simp, grind =]
lemma leadingWordOpt_eq_bot_iff {p : FreeStarPoly R g} : p.leadingWordOpt = ⊥ ↔ p = 0 := by
  rw [leadingWordOpt, Finset.max_eq_bot, Finsupp.support_eq_empty, coeff_eq_zero_iff]

/-- For $r \neq 0$, the leading word of `monomial w r` is $w$. -/
@[simp, grind =]
lemma leadingWord_monomial {w : FreeMonoid (FreeStarGen g)} {r : R} (hr : r ≠ 0) :
    (monomial w r).leadingWord (monomial_ne_zero hr) = w := by
  rw [leadingWord_eq_iff, support_monomial_of_ne_zero hr]; simp

/-- For $r \neq 0$, the leading coefficient of `monomial w r` is $r$. -/
@[simp, grind =]
lemma leadingCoeff_monomial {w : FreeMonoid (FreeStarGen g)} {r : R} (hr : r ≠ 0) :
    (monomial w r).leadingCoeff (monomial_ne_zero hr) = r := by
  rw [leadingCoeff, leadingWord_monomial hr, coeff_monomial_self]

variable (R) in
/-- Over a nontrivial semiring $R$, every unit-coefficient monomial `monomial w 1` is monic. -/
lemma isMonic_monomial_one [Nontrivial R] (w : FreeMonoid (FreeStarGen g)) :
    (monomial w (1 : R)).IsMonic :=
  ⟨monomial_ne_zero one_ne_zero, leadingCoeff_monomial one_ne_zero⟩

variable (R) in
/-- Over a nontrivial semiring $R$, every generator $x_i \in R\langle x, x^* \rangle$ is monic. -/
lemma isMonic_x [Nontrivial R] (i : Fin g) : (x R i).IsMonic := by
  rw [x_eq_monomial]; exact isMonic_monomial_one R (FreeStarGen.wordX i)

variable (R g) in
/-- Over a nontrivial semiring $R$, there exists a monic scalar polynomial in
$R\langle x, x^* \rangle$. -/
lemma exists_isMonic [Nontrivial R] : ∃ p : FreeStarPoly R g, p.IsMonic :=
  ⟨monomial 1 1, isMonic_monomial_one R 1⟩

/-- The zero scalar polynomial is never monic. -/
lemma not_isMonic_zero : ¬ (0 : FreeStarPoly R g).IsMonic := fun ⟨hp, _⟩ ↦ hp rfl

/-- Under any degree order on $\langle x, x^* \rangle$, the length of the leading word of a
nonzero scalar polynomial $p \in R\langle x, x^* \rangle$ equals `p.natDegree`. -/
theorem length_leadingWord_eq_natDegree (hdeg : FreeMonoid.IsDegreeOrder (FreeStarGen g))
    {p : FreeStarPoly R g} (hp : p ≠ 0) :
    (p.leadingWord hp).toList.length = p.natDegree :=
  le_antisymm (length_le_natDegree_of_mem_support (p.leadingWord_mem_support hp))
    (natDegree_le_iff.mpr fun _ hw ↦ hdeg.length_le_of_le (le_leadingWord_of_mem_support hp hw))

/-- Under any degree order on $\langle x, x^* \rangle$, the coerced length of the leading word of
a nonzero scalar polynomial $p \in R\langle x, x^* \rangle$ equals `p.degree`. -/
theorem coe_length_leadingWord_eq_degree (hdeg : FreeMonoid.IsDegreeOrder (FreeStarGen g))
    {p : FreeStarPoly R g} (hp : p ≠ 0) :
    ((p.leadingWord hp).toList.length : WithBot ℕ) = p.degree := by
  rw [degree_eq_natDegree hp, length_leadingWord_eq_natDegree hdeg hp]

end ScalarLeadingWord

section ScalarLeadingWordRing

variable {R : Type*} [Ring R] [Nontrivial R] {g : ℕ} [LinearOrder (FreeMonoid (FreeStarGen g))]

variable (R) in
/-- Over any nontrivial ring $R$, `monomial w 2` is not monic. -/
lemma not_isMonic_monomial_two (w : FreeMonoid (FreeStarGen g)) :
    ¬ (monomial w (2 : R)).IsMonic := by
  by_cases h2 : (2 : R) = 0
  · rw [h2, monomial_zero]; exact not_isMonic_zero
  · rintro ⟨_, hlc⟩
    rw [leadingCoeff_monomial h2] at hlc
    have h1 : (1 : R) + 1 = 1 + 0 := by rw [one_add_one_eq_two, hlc, add_zero]
    exact one_ne_zero (add_left_cancel h1)

variable (R g) in
/-- Over any nontrivial ring $R$, there exists a scalar polynomial in $R\langle x, x^* \rangle$
that is not monic. -/
lemma exists_not_isMonic : ∃ p : FreeStarPoly R g, ¬ p.IsMonic :=
  ⟨monomial 1 2, not_isMonic_monomial_two R 1⟩

/-- Concrete non-vacuity witness over $\mathbb{Z}$: every generator `x ℤ i` is monic. -/
lemma isMonic_int_x (i : Fin g) : (x ℤ i).IsMonic := isMonic_x ℤ i

/-- Concrete non-vacuity witness over $\mathbb{Z}$: there exists a monic scalar polynomial in
`FreeStarPoly ℤ g`. -/
lemma exists_int_isMonic : ∃ p : FreeStarPoly ℤ g, p.IsMonic := exists_isMonic ℤ g

/-- Concrete non-tautology witness over $\mathbb{Z}$: `monomial w (2 : ℤ)` is not monic. -/
lemma not_isMonic_int_monomial_two (w : FreeMonoid (FreeStarGen g)) :
    ¬ (monomial w (2 : ℤ)).IsMonic := not_isMonic_monomial_two ℤ w

/-- Concrete non-tautology witness over $\mathbb{Z}$: there exists a scalar polynomial in
`FreeStarPoly ℤ g` that is not monic. -/
lemma exists_int_not_isMonic : ∃ p : FreeStarPoly ℤ g, ¬ p.IsMonic := exists_not_isMonic ℤ g

end ScalarLeadingWordRing

end FreeStarPoly

end PaperLib
