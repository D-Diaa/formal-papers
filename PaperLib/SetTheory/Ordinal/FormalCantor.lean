module

public import PaperLib.Order.Hom.SumLex
public import Mathlib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Lexicographic Sums, Transfinite Progressiveness, and Formal Cantor Normal Forms

This module develops the order-theoretic foundations of transfinite progressiveness and formal
Cantor normal forms:
- lexicographic ordered sums `X₀ ⊕ₗ X₁` (`OrderEmbedding.inlₗ`, `OrderEmbedding.inrₗ`,
  `OrderEmbedding.sumLexMapLeft`, `OrderEmbedding.sumLexMapRight`), strict initial segments
  `Set.Iio x` (`OrderEmbedding.iioOfLE`, `OrderIso.iioIio`, `OrderIso.iioWithTopTop`,
  `OrderIso.iioSumLexInl`, `OrderIso.iioSumLexInr`, `OrderIso.iioSumLexInrTop`), transfinite
  progressiveness `Order.IsProgressive`, and progressive transfer along ordered sums
  (`Sum.Lex.progressive_transfer`);
- formal Cantor normal forms `Order.CantorNormalForm X` ($\omega^X$), finite supports,
  **Girard–Hirst's Theorem** (`Order.CantorNormalForm.wellFoundedLT_iff`) that $\omega^X$ is
  well-founded if and only if $X$ is well-founded, and the canonical order isomorphisms
  `Order.CantorNormalForm Ordinal ≃o Ordinal` (`Order.CantorNormalForm.ordinalOrderIso`),
  `Order.CantorNormalForm (Set.Iio ε₀) ≃o Set.Iio ε₀`
  (`Order.CantorNormalForm.epsilonZeroOrderIso`), and
  `Order.CantorNormalForm ε₀.ToType ≃o ε₀.ToType`
  (`Order.CantorNormalForm.epsilonZeroToTypeOrderIso`).

## Main declarations

- `OrderEmbedding.inlₗ`, `OrderEmbedding.inrₗ`, `OrderEmbedding.sumLexMapLeft`,
  `OrderEmbedding.sumLexMapRight`, `Sum.Lex.wellFoundedLT_iff`: functorial embeddings and
  well-foundedness of `X₀ ⊕ₗ X₁`.
- `OrderEmbedding.iioOfLE`, `OrderIso.iioIio`, `OrderIso.iioWithTopTop`,
  `OrderIso.iioSumLexInl`, `OrderIso.iioSumLexInr`, `OrderIso.iioSumLexInrTop`,
  `Set.wellFoundedLT_iff_forall_Iio`: initial-segment embeddings and order isomorphisms.
- `Order.IsProgressive`, `Order.IsProgressive.forall_of_wellFoundedLT`,
  `Sum.Lex.progressive_transfer`: transfinite progressiveness and progressive transfer.
- `Order.CantorNormalForm`, `Order.CantorNormalForm.monomial`, `Order.CantorNormalForm.map`,
  `Order.CantorNormalForm.mapIso`, `Order.CantorNormalForm.supp`,
  `Order.CantorNormalForm.mem_range_map_iff`, `Order.CantorNormalForm.wellFoundedLT_iff`,
  `Order.CantorNormalForm.ordinalOrderIso`, `Order.CantorNormalForm.epsilonZeroOrderIso`,
  `Order.CantorNormalForm.epsilonZeroToTypeOrderIso`: formal Cantor normal forms $\omega^X$,
  Girard–Hirst's Theorem, and canonical ordinal order isomorphisms.
-/

@[expose] public section

section LexSumAndInitialSegments

universe u v

namespace OrderEmbedding

variable {X₀ : Type u} {X₁ : Type v} {Y₀ : Type*} {Y₁ : Type*}

/-- The canonical left order embedding $\mathrm{inl}_\ell : X_0 \hookrightarrow_o X_0 \oplus_\ell
X_1$ into a lexicographic sum. -/
def inlₗ [LE X₀] [LE X₁] : X₀ ↪o X₀ ⊕ₗ X₁ where
  toFun x := Sum.inlₗ x
  inj' _ _ h := Sum.inl.inj (ofLex.injective h)
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

@[simp, grind =]
theorem inlₗ_apply [LE X₀] [LE X₁] (x : X₀) : (inlₗ x : X₀ ⊕ₗ X₁) = Sum.inlₗ x := rfl

/-- The canonical right order embedding $\mathrm{inr}_\ell : X_1 \hookrightarrow_o X_0 \oplus_\ell
X_1$ into a lexicographic sum. -/
def inrₗ [LE X₀] [LE X₁] : X₁ ↪o X₀ ⊕ₗ X₁ where
  toFun x := Sum.inrₗ x
  inj' _ _ h := Sum.inr.inj (ofLex.injective h)
  map_rel_iff' := Sum.Lex.inr_le_inr_iff

@[simp, grind =]
theorem inrₗ_apply [LE X₀] [LE X₁] (x : X₁) : (inrₗ x : X₀ ⊕ₗ X₁) = Sum.inrₗ x := rfl

/-- Left functoriality of `⊕ₗ`: an order embedding $f : X_0 \hookrightarrow_o Y_0$ induces an order
embedding $X_0 \oplus_\ell X_1 \hookrightarrow_o Y_0 \oplus_\ell X_1$. -/
def sumLexMapLeft [LE X₀] [LE X₁] [LE Y₀] (f : X₀ ↪o Y₀) : X₀ ⊕ₗ X₁ ↪o Y₀ ⊕ₗ X₁ :=
  sumLexMap f (.refl (· ≤ ·))

/-- Unfolding identity for `OrderEmbedding.sumLexMapLeft`. -/
lemma sumLexMapLeft_def [LE X₀] [LE X₁] [LE Y₀] (f : X₀ ↪o Y₀) :
    (sumLexMapLeft f : X₀ ⊕ₗ X₁ ↪o Y₀ ⊕ₗ X₁) = sumLexMap f (.refl (· ≤ ·)) := rfl

/-- Right functoriality of `⊕ₗ`: an order embedding $g : X_1 \hookrightarrow_o Y_1$ induces an
order embedding $X_0 \oplus_\ell X_1 \hookrightarrow_o X_0 \oplus_\ell Y_1$. -/
def sumLexMapRight [LE X₀] [LE X₁] [LE Y₁] (g : X₁ ↪o Y₁) : X₀ ⊕ₗ X₁ ↪o X₀ ⊕ₗ Y₁ :=
  sumLexMap (.refl (· ≤ ·)) g

/-- Unfolding identity for `OrderEmbedding.sumLexMapRight`. -/
lemma sumLexMapRight_def [LE X₀] [LE X₁] [LE Y₁] (g : X₁ ↪o Y₁) :
    (sumLexMapRight g : X₀ ⊕ₗ X₁ ↪o X₀ ⊕ₗ Y₁) = sumLexMap (.refl (· ≤ ·)) g := rfl

/-- For $x \le y$ in a preorder $Y$, the canonical inclusion order embedding
$\mathrm{Iio}\;x \hookrightarrow_o \mathrm{Iio}\;y$ of initial segments. -/
def iioOfLE {Y : Type u} [Preorder Y] {x y : Y} (hxy : x ≤ y) :
    Set.Iio x ↪o Set.Iio y where
  toFun z := ⟨z.1, lt_of_lt_of_le z.2 hxy⟩
  inj' _ _ h := Subtype.ext (congrArg (fun u : Set.Iio y ↦ u.1) h)
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem coe_iioOfLE {Y : Type u} [Preorder Y] {x y : Y} (hxy : x ≤ y) (z : Set.Iio x) :
    (iioOfLE hxy z : Y) = z.1 := rfl

end OrderEmbedding

/-- A lexicographic sum $X_0 \oplus_\ell X_1$ of preorders is well-founded with respect to `<` if
and only if both $X_0$ and $X_1$ are well-founded with respect to `<`. -/
theorem Sum.Lex.wellFoundedLT_iff {X₀ : Type u} {X₁ : Type v} [Preorder X₀] [Preorder X₁] :
    WellFoundedLT (X₀ ⊕ₗ X₁) ↔ WellFoundedLT X₀ ∧ WellFoundedLT X₁ :=
  ⟨fun _ ↦ ⟨(OrderEmbedding.inlₗ : X₀ ↪o X₀ ⊕ₗ X₁).wellFoundedLT,
      (OrderEmbedding.inrₗ : X₁ ↪o X₀ ⊕ₗ X₁).wellFoundedLT⟩,
   fun ⟨h₀, h₁⟩ ↦ Sum.lex_wf h₀ h₁⟩

namespace OrderIso

/-- The iterated initial segment $\mathrm{Iio}\;z$ inside $\mathrm{Iio}\;x$ for $z \in
\mathrm{Iio}\;x$ is canonically order-isomorphic to $\mathrm{Iio}\;z.1$. -/
def iioIio {Y : Type u} [Preorder Y] {x : Y} (z : Set.Iio x) :
    Set.Iio z ≃o Set.Iio z.1 where
  toFun w := ⟨w.1.1, Subtype.mk_lt_mk.mp (Set.mem_Iio.mp w.2)⟩
  invFun u := ⟨⟨u.1, lt_trans u.2 z.2⟩, Set.mem_Iio.mpr (Subtype.mk_lt_mk.mpr u.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem coe_iioIio {Y : Type u} [Preorder Y] {x : Y} (z : Set.Iio x) (w : Set.Iio z) :
    ((iioIio z w : Set.Iio z.1) : Y) = w.1.1 := rfl

@[simp, grind =]
theorem coe_iioIio_symm {Y : Type u} [Preorder Y] {x : Y} (z : Set.Iio x) (u : Set.Iio z.1) :
    ((((iioIio z).symm u : Set.Iio z) : Set.Iio x) : Y) = u.1 := rfl

/-- The initial segment $\mathrm{Iio}\;\top$ below $\top$ in `WithTop X` is canonically
order-isomorphic to $X$. -/
def iioWithTopTop (X : Type u) [Preorder X] :
    Set.Iio (⊤ : WithTop X) ≃o X where
  toFun z := z.1.untop (Set.mem_Iio.mp z.2).ne
  invFun x := ⟨(x : WithTop X), WithTop.coe_lt_top x⟩
  left_inv z := Subtype.ext (WithTop.coe_untop z.1 (Set.mem_Iio.mp z.2).ne)
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    cases a using WithTop.recTopCoe with
    | top => exact ((Set.mem_Iio.mp ha).ne rfl).elim
    | coe a =>
      cases b using WithTop.recTopCoe with
      | top => exact ((Set.mem_Iio.mp hb).ne rfl).elim
      | coe b => exact WithTop.coe_le_coe.symm

@[simp, grind =]
theorem iioWithTopTop_apply (X : Type u) [Preorder X] (z : Set.Iio (⊤ : WithTop X)) :
    iioWithTopTop X z = z.1.untop (Set.mem_Iio.mp z.2).ne := rfl

@[simp, grind =]
theorem coe_iioWithTopTop_symm (X : Type u) [Preorder X] (x : X) :
    ((iioWithTopTop X).symm x : WithTop X) = (x : WithTop X) := rfl

/-- The initial segment $\mathrm{Iio}(\mathrm{inl}_\ell\;y)$ of a lexicographic sum $Y \oplus_\ell
Z$ below $\mathrm{inl}_\ell\;y$ is canonically order-isomorphic to $\mathrm{Iio}\;y$. -/
def iioSumLexInl {Y : Type u} {Z : Type v} [Preorder Y] [Preorder Z] (y : Y) :
    Set.Iio (Sum.inlₗ y : Y ⊕ₗ Z) ≃o Set.Iio y where
  toFun w := match hw : ofLex w.1 with
    | Sum.inl y' => ⟨y', by
        have hlt : w.1 < Sum.inlₗ y := w.2
        rw [← toLex_ofLex w.1, hw] at hlt
        exact Sum.Lex.inl_lt_inl_iff.mp hlt⟩
    | Sum.inr _ => False.elim (by
        have hlt : w.1 < Sum.inlₗ y := w.2
        rw [← toLex_ofLex w.1, hw] at hlt
        exact Sum.Lex.not_inr_lt_inl hlt)
  invFun u := ⟨Sum.inlₗ u.1, Sum.Lex.inl_lt_inl_iff.mpr u.2⟩
  left_inv w := by
    rcases w with ⟨w, hw⟩
    cases w using _root_.Lex.rec with | h w =>
    cases w with
    | inl _ => rfl
    | inr _ => exact (Sum.Lex.not_inr_lt_inl hw).elim
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    cases a using Lex.rec with | h a =>
    cases b using Lex.rec with | h b =>
    cases a with
    | inl y₁ =>
      cases b with
      | inl y₂ => exact (@Sum.Lex.inl_le_inl_iff Y Z _ _ y₁ y₂).symm
      | inr _ => exact (Sum.Lex.not_inr_lt_inl hb).elim
    | inr _ => exact (Sum.Lex.not_inr_lt_inl ha).elim

@[simp, grind =]
theorem coe_iioSumLexInl_symm {Y : Type u} {Z : Type v} [Preorder Y] [Preorder Z] (y : Y)
    (u : Set.Iio y) :
    ((iioSumLexInl (Z := Z) y).symm u : Y ⊕ₗ Z) = Sum.inlₗ u.1 := rfl

/-- The initial segment $\mathrm{Iio}(\mathrm{inr}_\ell\;z)$ of a lexicographic sum $Y \oplus_\ell
Z$ below $\mathrm{inr}_\ell\;z$ is canonically order-isomorphic to $Y \oplus_\ell
\mathrm{Iio}\;z$. -/
def iioSumLexInr {Y : Type u} {Z : Type v} [Preorder Y] [Preorder Z] (z : Z) :
    Set.Iio (Sum.inrₗ z : Y ⊕ₗ Z) ≃o Y ⊕ₗ Set.Iio z where
  toFun w := match hw : ofLex w.1 with
    | Sum.inl y' => Sum.inlₗ y'
    | Sum.inr z' => Sum.inrₗ ⟨z', by
        have hlt : w.1 < Sum.inrₗ z := w.2
        rw [← toLex_ofLex w.1, hw] at hlt
        exact Sum.Lex.inr_lt_inr_iff.mp hlt⟩
  invFun u := match ofLex u with
    | Sum.inl y' => ⟨Sum.inlₗ y', Sum.Lex.inl_lt_inr y' z⟩
    | Sum.inr z' => ⟨Sum.inrₗ z'.1, Sum.Lex.inr_lt_inr_iff.mpr z'.2⟩
  left_inv w := by
    rcases w with ⟨w, _⟩
    cases w using _root_.Lex.rec with | h w => cases w <;> rfl
  right_inv u := by
    cases u using Lex.rec with | h u => cases u <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨a, _⟩
    rcases b with ⟨b, _⟩
    cases a using Lex.rec with | h a =>
    cases b using Lex.rec with | h b =>
    cases a <;> cases b <;> simp

@[simp, grind =]
theorem coe_iioSumLexInr_symm_inlₗ {Y : Type u} {Z : Type v} [Preorder Y] [Preorder Z] (z : Z)
    (y : Y) :
    ((iioSumLexInr z).symm (Sum.inlₗ y) : Y ⊕ₗ Z) = Sum.inlₗ y := rfl

@[simp, grind =]
theorem coe_iioSumLexInr_symm_inrₗ {Y : Type u} {Z : Type v} [Preorder Y] [Preorder Z] (z : Z)
    (u : Set.Iio z) :
    ((iioSumLexInr (Y := Y) z).symm (Sum.inrₗ u) : Y ⊕ₗ Z) = Sum.inrₗ u.1 := rfl

/-- The initial segment $\mathrm{Iio}(\mathrm{inr}_\ell\;\top)$ of
$Y \oplus_\ell \mathrm{WithTop}\;X$ below $\mathrm{inr}_\ell\;\top$ is canonically
order-isomorphic to $Y \oplus_\ell X$. -/
def iioSumLexInrTop (Y : Type u) (X : Type v) [Preorder Y] [Preorder X] :
    Set.Iio (Sum.inrₗ (⊤ : WithTop X) : Y ⊕ₗ WithTop X) ≃o Y ⊕ₗ X :=
  (iioSumLexInr (⊤ : WithTop X)).trans (OrderIso.sumLexCongr (OrderIso.refl Y) (iioWithTopTop X))

/-- Unfolding identity for `OrderIso.iioSumLexInrTop`. -/
lemma iioSumLexInrTop_def (Y : Type u) (X : Type v) [Preorder Y] [Preorder X] :
    iioSumLexInrTop Y X =
      (iioSumLexInr (⊤ : WithTop X)).trans
        (OrderIso.sumLexCongr (OrderIso.refl Y) (iioWithTopTop X)) := rfl

end OrderIso

/-- A preorder $Y$ is well-founded with respect to `<` if and only if every initial segment
$\mathrm{Iio}\;x$ ($x \in Y$) is well-founded with respect to `<`. -/
theorem Set.wellFoundedLT_iff_forall_Iio {Y : Type u} [Preorder Y] :
    WellFoundedLT Y ↔ ∀ x : Y, WellFoundedLT (Set.Iio x) := by
  refine ⟨fun _ x ↦ (OrderEmbedding.subtype (· ∈ Set.Iio x)).wellFoundedLT, fun h ↦ ?_⟩
  refine WellFounded.intro fun x ↦ ?_
  have hacc : ∀ z : Set.Iio x, Acc (· < ·) z.1 := by
    intro z
    induction z using (h x).induction with
    | ind z ih => exact Acc.intro z.1 (fun w hw ↦ ih ⟨w, lt_trans hw z.2⟩ hw)
  exact Acc.intro x (fun z hz ↦ hacc ⟨z, hz⟩)

namespace Order

/-- A predicate $P : Y \to \mathrm{Prop}$ on a type $Y$ with `<` is progressive if for every
$x \in Y$, $(\forall z < x,\; P(z)) \to P(x)$. -/
def IsProgressive {Y : Type u} [LT Y] (P : Y → Prop) : Prop :=
  ∀ x : Y, (∀ z < x, P z) → P x

/-- Unfolding characterization of `Order.IsProgressive`. -/
@[simp, grind =]
theorem isProgressive_iff {Y : Type u} [LT Y] (P : Y → Prop) :
    IsProgressive P ↔ ∀ x : Y, (∀ z < x, P z) → P x := Iff.rfl

/-- If $Y$ is well-founded with respect to `<` and $P : Y \to \mathrm{Prop}$ is progressive, then
$P(x)$ holds for every $x \in Y$. -/
theorem IsProgressive.forall_of_wellFoundedLT {Y : Type u} [LT Y] [WellFoundedLT Y]
    {P : Y → Prop} (hP : IsProgressive P) (x : Y) : P x :=
  WellFoundedLT.induction x hP

/-- The accessibility predicate `Acc (· < ·)` is progressive on any type $Y$ with `<`. -/
theorem isProgressive_acc (Y : Type u) [LT Y] :
    IsProgressive (Acc ((· < ·) : Y → Y → Prop)) :=
  fun x hx ↦ Acc.intro x hx

/-- On any type $Y$ with `<`, there exists a progressive predicate. -/
theorem exists_isProgressive (Y : Type u) [LT Y] : ∃ P : Y → Prop, IsProgressive P :=
  ⟨Acc (· < ·), isProgressive_acc Y⟩

/-- On any nontrivial linear order $Y$, `Order.IsProgressive` is non-tautological. -/
theorem exists_not_isProgressive (Y : Type u) [LinearOrder Y] [Nontrivial Y] :
    ∃ P : Y → Prop, ¬ IsProgressive P := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨fun z ↦ z ≠ x, fun hprog ↦ hprog x (fun z hz ↦ ne_of_lt hz) rfl⟩
  · exact ⟨fun z ↦ z ≠ y, fun hprog ↦ hprog y (fun z hz ↦ ne_of_lt hz) rfl⟩

end Order

/-- Transfinite progressiveness transfer along $Y \oplus_\ell \mathrm{WithTop}\;X$: if $X$ is
well-founded and a predicate $P$ on $Y \oplus_\ell \mathrm{WithTop}\;X$ is progressive along the
right summand, then $P$ holds at $\mathrm{inr}_\ell\;\top$ whenever $P$ holds at
$\mathrm{inl}_\ell\;y$ for all $y \in Y$. -/
theorem Sum.Lex.progressive_withTop_inr_top {Y : Type u} {X : Type v}
    [Preorder Y] [Preorder X] [WellFoundedLT X] {P : Y ⊕ₗ WithTop X → Prop}
    (hY : ∀ y : Y, P (Sum.inlₗ y))
    (hprog : ∀ z : WithTop X, (∀ w < (Sum.inrₗ z : Y ⊕ₗ WithTop X), P w) → P (Sum.inrₗ z)) :
    P (Sum.inrₗ (⊤ : WithTop X)) := by
  have hall : ∀ z : WithTop X, P (Sum.inrₗ z) := by
    intro z
    induction z using WellFoundedLT.induction with
    | ind z ih =>
      refine hprog z (fun w hw ↦ ?_)
      cases w using _root_.Lex.rec with | h w =>
      cases w with
      | inl y => exact hY y
      | inr z' => exact ih z' (Sum.Lex.inr_lt_inr_iff.mp hw)
  exact hall ⊤

/- `Y` and `X` share universe `u` so that `Set.Iio y`, `Set.Iio z` in `Y ⊕ₗ WithTop X`, and
`Y ⊕ₗ X` all lie in `Type u` as arguments to `Q`. -/
/-- **Progressive Transfer along Lexicographic Sums**: if $X$ is well-founded, a property $Q$ of
linear orders is invariant under order isomorphism and progressive along initial segments of
$Y \oplus_\ell \mathrm{WithTop}\;X$, and $Q(\mathrm{Iio}\;y)$ holds for every $y \in Y$, then
$Q(Y \oplus_\ell X)$ holds. -/
theorem Sum.Lex.progressive_transfer {Y X : Type u} [LinearOrder Y] [LinearOrder X]
    [WellFoundedLT X] {Q : ∀ (A : Type u) [LinearOrder A], Prop}
    (hiso : ∀ {A B : Type u} [LinearOrder A] [LinearOrder B], (A ≃o B) → Q A → Q B)
    (hprog : Order.IsProgressive (fun z : Y ⊕ₗ WithTop X ↦ Q (Set.Iio z)))
    (hY : ∀ y : Y, Q (Set.Iio y)) :
    Q (Y ⊕ₗ X) :=
  hiso (OrderIso.iioSumLexInrTop Y X)
    (Sum.Lex.progressive_withTop_inr_top
      (fun y ↦ hiso (OrderIso.iioSumLexInl y).symm (hY y))
      (fun z hz ↦ hprog (Sum.inrₗ z) hz))

end LexSumAndInitialSegments

section CantorNormalFormAndGirardHirst

universe u v w

namespace Order

/-- The formal Cantor normal form order $\omega^X$ over a preorder $X$, consisting of weakly
decreasing finite lists `[x₀, x₁, ..., xₙ₋₁]` ($x_0 \ge x_1 \ge \dots \ge x_{n-1}$) ordered
lexicographically by `List.Lex (· < ·)`. -/
@[ext]
structure CantorNormalForm (X : Type u) [Preorder X] : Type u where
  /-- The underlying weakly decreasing list of exponents. -/
  toList : List X
  /-- Proof that `toList` is weakly decreasing (`List.SortedGE`). -/
  sortedGE : toList.SortedGE

namespace CantorNormalForm

variable {X : Type u}

/- Global `Zero` instance on the dedicated structure `Order.CantorNormalForm X`. -/
/-- The empty formal Cantor normal form $0 := []$. -/
instance instZero [Preorder X] : Zero (CantorNormalForm X) := ⟨⟨[], List.sortedGE_nil⟩⟩

@[simp, grind =]
theorem toList_zero [Preorder X] : (0 : CantorNormalForm X).toList = [] := rfl

private theorem sortedGE_of_cons [Preorder X] {a : X} {l : List X} (h : (a :: l).SortedGE) :
    l.SortedGE := h.pairwise.of_cons.sortedGE

private theorem le_head_of_mem [Preorder X] {a : X} {l : List X} (h : (a :: l).SortedGE)
    {z : X} (hz : z ∈ a :: l) : z ≤ a := by
  rcases List.mem_cons.mp hz with rfl | hmem
  · exact le_rfl
  · exact List.rel_of_pairwise_cons h.pairwise hmem

/- Global `Nontrivial` instance on `Order.CantorNormalForm X` when `X` is nonempty. -/
/-- Whenever $X$ is nonempty, `Order.CantorNormalForm X` is nontrivial ($0 \ne [x]$). -/
instance instNontrivial [Preorder X] [Nonempty X] : Nontrivial (CantorNormalForm X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨0, ⟨[x], (List.pairwise_singleton (· ≥ ·) x).sortedGE⟩, fun h ↦ ?_⟩⟩
  have hlist := congrArg CantorNormalForm.toList h
  simp at hlist

/- Global `LinearOrder` instance on `Order.CantorNormalForm X` constructed via term-mode `where`
for transparency. -/
/-- Lexicographic linear order on `Order.CantorNormalForm X` induced by a linear order on $X$. -/
instance instLinearOrder [LinearOrder X] : LinearOrder (CantorNormalForm X) where
  le a b := a.toList ≤ b.toList
  lt a b := a.toList < b.toList
  le_refl a := le_refl a.toList
  le_trans a b c := @le_trans (List X) _ a.toList b.toList c.toList
  lt_iff_le_not_ge a b := @lt_iff_le_not_ge (List X) _ a.toList b.toList
  le_antisymm a b h₁ h₂ := CantorNormalForm.ext (@le_antisymm (List X) _ a.toList b.toList h₁ h₂)
  le_total a b := le_total a.toList b.toList
  toDecidableLE a b := inferInstanceAs (Decidable (a.toList ≤ b.toList))
  toDecidableLT a b := inferInstanceAs (Decidable (a.toList < b.toList))
  toDecidableEq a b := decidable_of_iff (a.toList = b.toList) CantorNormalForm.ext_iff.symm

@[simp, grind =]
theorem toList_le_toList [LinearOrder X] {a b : CantorNormalForm X} :
    a.toList ≤ b.toList ↔ a ≤ b := Iff.rfl

@[simp, grind =]
theorem toList_lt_toList [LinearOrder X] {a b : CantorNormalForm X} :
    a.toList < b.toList ↔ a < b := Iff.rfl

/- Global `OrderBot` instance on the dedicated structure `Order.CantorNormalForm X`. -/
/-- The empty list $0 = []$ is the bottom element of `Order.CantorNormalForm X`. -/
instance instOrderBot [LinearOrder X] : OrderBot (CantorNormalForm X) where
  bot := 0
  bot_le a := not_lt.mp (List.not_lt_nil a.toList)

@[simp, grind =]
theorem bot_eq_zero [LinearOrder X] : (⊥ : CantorNormalForm X) = 0 := rfl

/-- The canonical order embedding $x \mapsto \omega^x = [x]$ of $X$ into
`Order.CantorNormalForm X`. -/
def monomial [LinearOrder X] : X ↪o CantorNormalForm X :=
  OrderEmbedding.ofMapLEIff
    (fun x ↦ ⟨[x], (List.pairwise_singleton (· ≥ ·) x).sortedGE⟩)
    fun _ _ ↦ by rw [← toList_le_toList, ← not_lt, ← not_lt, List.cons_lt_cons_iff]; simp

@[simp, grind =]
theorem toList_monomial [LinearOrder X] (x : X) : (monomial x).toList = [x] := rfl

/-- Functorial action of the formal Cantor normal form transformation $X \mapsto \omega^X$ on an
order embedding $f : X \hookrightarrow_o Y$, sending $\langle x_0, \dots, x_{n-1} \rangle \mapsto
\langle f(x_0), \dots, f(x_{n-1}) \rangle$. -/
def map {Y : Type v} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) :
    CantorNormalForm X ↪o CantorNormalForm Y :=
  OrderEmbedding.ofMapLEIff
    (fun c ↦ ⟨c.toList.map f,
      (List.Pairwise.map f
        (fun {a b} (hab : a ≥ b) ↦ (f.map_rel_iff.mpr hab : f a ≥ f b))
        c.sortedGE.pairwise).sortedGE⟩)
    fun a b ↦ by
      change a.toList.map f ≤ b.toList.map f ↔ a.toList ≤ b.toList
      rw [le_iff_eq_or_lt, le_iff_eq_or_lt, (List.map_injective_iff.mpr f.injective).eq_iff]
      have hlt : ∀ l₁ l₂ : List X, l₁.map f < l₂.map f ↔ l₁ < l₂ := by
        intro l₁ l₂
        induction l₁ generalizing l₂ with
        | nil => cases l₂ <;> simp
        | cons x xs ih =>
          cases l₂ with
          | nil => simp
          | cons y ys =>
            simp only [List.map_cons, List.cons_lt_cons_iff, f.lt_iff_lt, f.injective.eq_iff, ih]
      exact or_congr_right (hlt a.toList b.toList)

@[simp, grind =]
theorem toList_map {Y : Type v} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y)
    (c : CantorNormalForm X) : (map f c).toList = c.toList.map f := rfl

@[simp, grind =]
theorem map_zero {Y : Type v} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) :
    map f (0 : CantorNormalForm X) = 0 := rfl

@[simp, grind =]
theorem map_monomial {Y : Type v} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) (x : X) :
    map f (monomial x) = monomial (f x) := rfl

@[simp, grind =]
theorem map_id [LinearOrder X] : map (.refl (· ≤ ·) : X ↪o X) = .refl (· ≤ ·) := by
  ext c : 2; exact List.map_id c.toList

/-- Functorial composition law for `Order.CantorNormalForm.map`. -/
theorem map_comp {Y : Type v} {Z : Type w} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    (f : X ↪o Y) (g : Y ↪o Z) : (map f).trans (map g) = map (f.trans g) := by
  ext c : 2; simp [toList_map]

/-- Order isomorphism $\omega^X \simeq_o \omega^Y$ induced by an order isomorphism
$e : X \simeq_o Y$. -/
def mapIso {Y : Type v} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) :
    CantorNormalForm X ≃o CantorNormalForm Y where
  toFun := map e.toOrderEmbedding
  invFun := map e.symm.toOrderEmbedding
  left_inv c := by ext : 1; simp [toList_map, List.map_map, Function.comp_def]
  right_inv c := by ext : 1; simp [toList_map, List.map_map, Function.comp_def]
  map_rel_iff' := (map e.toOrderEmbedding).map_rel_iff'

@[simp, grind =]
theorem mapIso_apply {Y : Type v} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y)
    (c : CantorNormalForm X) : mapIso e c = map e.toOrderEmbedding c := rfl

@[simp, grind =]
theorem mapIso_symm_apply {Y : Type v} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y)
    (c : CantorNormalForm Y) : (mapIso e).symm c = map e.symm.toOrderEmbedding c := rfl

/-- The finite support $\mathrm{supp}_X(c) \in [X]^{<\omega}$ of a formal Cantor normal form
$c = \langle x_0, \dots, x_{n-1} \rangle \in \omega^X$, consisting of the exponents $x_i$ occurring
in $c$. -/
noncomputable def supp [Preorder X] (c : CantorNormalForm X) : Finset X := by
  classical exact c.toList.toFinset

/-- Membership in `Order.CantorNormalForm.supp` coincides with membership in `c.toList`. -/
@[simp, grind =]
theorem mem_supp_iff [Preorder X] {c : CantorNormalForm X} {x : X} :
    x ∈ supp c ↔ x ∈ c.toList := by classical simp [supp]

/-- The support of the empty formal Cantor normal form $0$ is $\emptyset$. -/
@[simp, grind =]
theorem supp_zero [Preorder X] : supp (0 : CantorNormalForm X) = ∅ := by ext x; simp

/-- The support of a monomial formal Cantor normal form $[x]$ is $\{x\}$. -/
@[simp, grind =]
theorem supp_monomial [LinearOrder X] (x : X) : supp (monomial x) = {x} := by ext y; simp

/-- Naturality of finite support under `Order.CantorNormalForm.map`:
$\mathrm{supp}_Y(\omega^f(c)) = (\mathrm{supp}_X(c)).\mathrm{map}\;f$. -/
@[simp, grind =]
theorem supp_map {Y : Type v} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y)
    (c : CantorNormalForm X) : supp (map f c) = (supp c).map f.toEmbedding := by
  ext y; simp [Finset.mem_map]

/-- Support-pullback range characterization for `Order.CantorNormalForm.map`: a formal Cantor
normal form $d \in \omega^Y$ belongs to $\mathrm{Set.range}(\omega^f)$ if and only if
$\uparrow(\mathrm{supp}_Y(d)) \subseteq \mathrm{Set.range}\;f$. -/
theorem mem_range_map_iff {Y : Type v} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y)
    (d : CantorNormalForm Y) : d ∈ Set.range (map f) ↔ (↑(supp d) : Set Y) ⊆ Set.range f := by
  constructor
  · rintro ⟨c, rfl⟩ y hy
    rw [Finset.mem_coe, supp_map, Finset.mem_map] at hy
    rcases hy with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · intro hsub
    have hpre : ∀ l : List Y, (∀ y ∈ l, y ∈ Set.range f) → ∃ l₀ : List X, l₀.map f = l := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons y ys ih =>
        rcases hl y List.mem_cons_self with ⟨x, rfl⟩
        rcases ih (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)) with ⟨xs, hxs⟩
        exact ⟨x :: xs, congrArg (f x :: ·) hxs⟩
    rcases hpre d.toList (fun y hy ↦ hsub (Finset.mem_coe.mpr (mem_supp_iff.mpr hy))) with
      ⟨l₀, hl₀⟩
    have hsort : l₀.SortedGE := by
      have hd := d.sortedGE.pairwise
      rw [← hl₀] at hd
      exact (List.Pairwise.of_map f
        (fun {a b} (hab : f a ≥ f b) ↦ (f.map_rel_iff.mp hab : a ≥ b)) hd).sortedGE
    exact ⟨⟨l₀, hsort⟩, CantorNormalForm.ext hl₀⟩

/-- Prepending $b$ to an accessible Cantor normal form preserves accessibility whenever all Cantor
normal forms with entries strictly below $b$ are accessible. -/
theorem acc_cons [LinearOrder X] {b : X}
    (hlt : ∀ m : CantorNormalForm X, (∀ z ∈ m.toList, z < b) → Acc (· < ·) m)
    {tail : CantorNormalForm X} (htail : Acc (· < ·) tail) (h : (b :: tail.toList).SortedGE) :
    Acc (· < ·) (⟨b :: tail.toList, h⟩ : CantorNormalForm X) := by
  induction htail with
  | intro tail _ ih =>
    refine Acc.intro (⟨b :: tail.toList, h⟩ : CantorNormalForm X) (fun m hm ↦ ?_)
    rcases m with ⟨ml, hml⟩
    cases ml with
    | nil => exact hlt ⟨[], hml⟩ (fun _ hz ↦ False.elim (List.not_mem_nil hz))
    | cons a mtail =>
      have hlex : a :: mtail < b :: tail.toList := hm
      rw [List.cons_lt_cons_iff] at hlex
      rcases hlex with hab | ⟨rfl, hmtail⟩
      · exact hlt ⟨a :: mtail, hml⟩ (fun z hz ↦ lt_of_le_of_lt (le_head_of_mem hml hz) hab)
      · exact ih ⟨mtail, sortedGE_of_cons hml⟩ hmtail hml

/-- Every Cantor normal form whose entries are bounded above by $b$ is accessible whenever all
Cantor normal forms with entries strictly below $b$ are accessible. -/
theorem acc_of_forall_le [LinearOrder X] {b : X}
    (hlt : ∀ m : CantorNormalForm X, (∀ z ∈ m.toList, z < b) → Acc (· < ·) m) :
    ∀ (l : List X) (hl : l.SortedGE), (∀ z ∈ l, z ≤ b) →
      Acc (· < ·) (⟨l, hl⟩ : CantorNormalForm X)
  | [], hl, _ => hlt ⟨[], hl⟩ (fun _ hz ↦ False.elim (List.not_mem_nil hz))
  | a :: tail, hl, hle => by
    have htail_le : ∀ z ∈ tail, z ≤ b := fun z hz ↦ hle z (List.mem_cons_of_mem a hz)
    have htail_acc : Acc (· < ·) (⟨tail, sortedGE_of_cons hl⟩ : CantorNormalForm X) :=
      acc_of_forall_le hlt tail (sortedGE_of_cons hl) htail_le
    rcases lt_or_eq_of_le (hle a List.mem_cons_self) with hab_lt | rfl
    · exact hlt ⟨a :: tail, hl⟩ (fun z hz ↦ lt_of_le_of_lt (le_head_of_mem hl hz) hab_lt)
    · exact acc_cons hlt htail_acc hl

/-- **Girard–Hirst's Theorem**: for any linear order $X$, the formal Cantor normal form order
`Order.CantorNormalForm X` ($\omega^X$) is well-founded with respect to `<` if and only if $X$ is
well-founded with respect to `<`. -/
theorem wellFoundedLT_iff [LinearOrder X] :
    WellFoundedLT (CantorNormalForm X) ↔ WellFoundedLT X := by
  refine ⟨fun _ ↦ (monomial : X ↪o CantorNormalForm X).wellFoundedLT, fun hX ↦ ?_⟩
  have hbound : ∀ b : X, ∀ m : CantorNormalForm X, (∀ z ∈ m.toList, z ≤ b) → Acc (· < ·) m := by
    intro b
    induction b using hX.induction with
    | ind b ih =>
      have hlt : ∀ m : CantorNormalForm X, (∀ z ∈ m.toList, z < b) → Acc (· < ·) m := by
        rintro ⟨ml, hml⟩ hmb
        cases ml with
        | nil =>
          exact Acc.intro (⟨[], hml⟩ : CantorNormalForm X)
            (fun k hk ↦ False.elim (List.not_lt_nil k.toList hk))
        | cons a mtail =>
          exact ih a (hmb a List.mem_cons_self) ⟨a :: mtail, hml⟩
            (fun z hz ↦ le_head_of_mem hml hz)
      exact fun m hm ↦ acc_of_forall_le hlt m.toList m.sortedGE hm
  refine WellFounded.intro fun ⟨ml, hml⟩ ↦ ?_
  cases ml with
  | nil =>
    exact Acc.intro (⟨[], hml⟩ : CantorNormalForm X)
      (fun k hk ↦ False.elim (List.not_lt_nil k.toList hk))
  | cons a mtail => exact hbound a ⟨a :: mtail, hml⟩ (fun z hz ↦ le_head_of_mem hml hz)

/- Global `WellFoundedLT` instance on the dedicated structure `Order.CantorNormalForm X`. -/
/-- If $X$ is a well-ordered linear order, then its formal Cantor normal form order
`Order.CantorNormalForm X` ($\omega^X$) is well-ordered. -/
instance instWellFoundedLT [LinearOrder X] [WellFoundedLT X] :
    WellFoundedLT (CantorNormalForm X) :=
  wellFoundedLT_iff.mpr inferInstance

/-- Forward well-order preservation of $X \mapsto \omega^X$ (Girard–Hirst): if a linear order $X$
is well-founded with respect to `<`, then `Order.CantorNormalForm X` is well-founded with respect
to `<`. -/
theorem wellFoundedLT_of_wellFoundedLT [LinearOrder X] (hX : WellFoundedLT X) :
    WellFoundedLT (CantorNormalForm X) :=
  wellFoundedLT_iff.mpr hX

/-- Reflection of well-foundedness along `Order.CantorNormalForm.monomial`: if
`Order.CantorNormalForm X` is well-founded with respect to `<`, then $X$ is well-founded with
respect to `<`. -/
theorem wellFoundedLT_of_cantorNormalForm [LinearOrder X]
    (h : WellFoundedLT (CantorNormalForm X)) : WellFoundedLT X :=
  wellFoundedLT_iff.mp h

open Ordinal

/-- Evaluates a formal Cantor normal form `c : Order.CantorNormalForm Ordinal` as the ordinal sum
$\sum_{i} \omega^{e_i}$. -/
noncomputable def evalOrdinal (c : CantorNormalForm Ordinal.{u}) : Ordinal.{u} :=
  c.toList.foldr (fun a r ↦ ω ^ a + r) 0

/-- Unfolding identity for `Order.CantorNormalForm.evalOrdinal`. -/
lemma evalOrdinal_def (c : CantorNormalForm Ordinal.{u}) :
    evalOrdinal c = c.toList.foldr (fun a r ↦ ω ^ a + r) 0 := rfl

@[simp, grind =]
theorem evalOrdinal_zero : evalOrdinal (0 : CantorNormalForm Ordinal.{u}) = 0 := rfl

@[simp, grind =]
theorem evalOrdinal_monomial (a : Ordinal.{u}) :
    evalOrdinal (monomial a) = ω ^ a := by simp [evalOrdinal]

private lemma foldr_opow_append (l₁ l₂ : List Ordinal.{u}) :
    (l₁ ++ l₂).foldr (fun a r ↦ ω ^ a + r) 0 =
      l₁.foldr (fun a r ↦ ω ^ a + r) 0 + l₂.foldr (fun a r ↦ ω ^ a + r) 0 := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => simp [ih, add_assoc]

private lemma foldr_opow_replicate (n : ℕ) (a : Ordinal.{u}) :
    (List.replicate n a).foldr (fun x r ↦ ω ^ x + r) 0 = ω ^ a * (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ', foldr_opow_append, ih]; simp [Nat.cast_succ, mul_add_one]

private lemma foldr_opow_lt_opow {b : Ordinal.{u}} :
    ∀ {l : List Ordinal.{u}}, (∀ z ∈ l, z < b) → l.foldr (fun a r ↦ ω ^ a + r) 0 < ω ^ b
  | [], _ => opow_pos b omega0_pos
  | a :: _, h =>
    (isPrincipal_add_omega0_opow b)
      ((isNormal_opow one_lt_omega0).strictMono (h a List.mem_cons_self))
      (foldr_opow_lt_opow fun z hz ↦ h z (List.mem_cons_of_mem a hz))

private lemma le_foldr_opow_of_mem {z : Ordinal.{u}} :
    ∀ {l : List Ordinal.{u}}, z ∈ l → ω ^ z ≤ l.foldr (fun a r ↦ ω ^ a + r) 0
  | _ :: _, hz => by
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact le_self_add
    · exact (le_foldr_opow_of_mem hmem).trans le_add_self

/-- Every exponent $z$ in `c.toList` for `c : Order.CantorNormalForm Ordinal` satisfies
$\omega^z \le \mathrm{evalOrdinal}(c)$. -/
theorem opow_le_evalOrdinal_of_mem_toList {c : CantorNormalForm Ordinal.{u}} {z : Ordinal.{u}}
    (hz : z ∈ c.toList) : ω ^ z ≤ evalOrdinal c :=
  le_foldr_opow_of_mem hz

/-- Every exponent $z$ in the support of `c : Order.CantorNormalForm Ordinal` satisfies
$\omega^z \le \mathrm{evalOrdinal}(c)$. -/
theorem opow_le_evalOrdinal_of_mem_supp {c : CantorNormalForm Ordinal.{u}} {z : Ordinal.{u}}
    (hz : z ∈ supp c) : ω ^ z ≤ evalOrdinal c :=
  le_foldr_opow_of_mem (mem_supp_iff.mp hz)

/-- Evaluating weakly decreasing lists of ordinals as sums of powers of $\omega$ is strictly
monotone with respect to `List.Lex (· < ·)`. -/
private lemma foldr_opow_strictMono :
    ∀ {l₁ l₂ : List Ordinal.{u}}, l₁.SortedGE → l₂.SortedGE → l₁ < l₂ →
      l₁.foldr (fun a r ↦ ω ^ a + r) 0 < l₂.foldr (fun a r ↦ ω ^ a + r) 0
  | [], b :: _, _, _, _ => (opow_pos b omega0_pos).trans_le le_self_add
  | _ :: _, [], _, _, h => False.elim (List.not_lt_nil _ h)
  | a :: l₁, b :: l₂, h₁, h₂, hlt => by
    rw [List.cons_lt_cons_iff] at hlt
    rcases hlt with hab | ⟨rfl, hll⟩
    · refine (foldr_opow_lt_opow (b := b) fun z hz ↦ ?_).trans_le le_self_add
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hab
      · exact (List.rel_of_pairwise_cons h₁.pairwise hmem).trans_lt hab
    · exact (isNormal_add_right (ω ^ a)).strictMono
        (foldr_opow_strictMono h₁.pairwise.of_cons.sortedGE h₂.pairwise.of_cons.sortedGE hll)

private lemma mem_flatMap_cnf_le_log {o z : Ordinal.{u}}
    (hz : z ∈ (CNF ω o).flatMap fun p ↦ List.replicate p.2.card.toNat p.1) :
    z ≤ log ω o := by
  rw [List.mem_flatMap] at hz
  rcases hz with ⟨p, hp, hmem⟩
  rw [(List.mem_replicate.mp hmem).2]
  exact CNF.fst_le_log hp

/-- Expanding each base-$\omega$ Cantor normal form term `(e, c)` of `o` into `c` copies of `e`
yields a weakly decreasing list of ordinals. -/
private lemma sortedGE_flatMap_cnf (o : Ordinal.{u}) :
    ((CNF ω o).flatMap fun p ↦ List.replicate p.2.card.toNat p.1).SortedGE := by
  refine CNF.rec ω (by rw [CNF.zero_right]; exact List.sortedGE_nil) (fun o ho ih ↦ ?_) o
  rw [CNF.ne_zero ho, List.flatMap_cons, List.sortedGE_iff_pairwise, List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih.pairwise, fun a ha b hb ↦ ?_⟩
  rw [(List.mem_replicate.mp ha).2]
  exact (mem_flatMap_cnf_le_log hb).trans (log_mono_right _ (mod_opow_log_lt_self ω ho).le)

/-- Expands an ordinal `o : Ordinal` into its formal Cantor normal form
`Order.CantorNormalForm Ordinal` by repeating each base-$\omega$ exponent according to its finite
multiplicity. -/
noncomputable def ofOrdinal (o : Ordinal.{u}) : CantorNormalForm Ordinal.{u} :=
  ⟨(CNF ω o).flatMap fun p ↦ List.replicate p.2.card.toNat p.1, by exact sortedGE_flatMap_cnf o⟩

/-- Underlying exponent list of `Order.CantorNormalForm.ofOrdinal`. -/
@[simp, grind =]
theorem toList_ofOrdinal (o : Ordinal.{u}) :
    (ofOrdinal o).toList = (CNF ω o).flatMap fun p ↦ List.replicate p.2.card.toNat p.1 := rfl

/-- Evaluating `ofOrdinal o` recovers the ordinal `o`. -/
@[simp, grind =]
theorem evalOrdinal_ofOrdinal (o : Ordinal.{u}) : evalOrdinal (ofOrdinal o) = o := by
  simp only [evalOrdinal, ofOrdinal]
  refine CNF.rec ω (by simp) (fun o ho ih ↦ ?_) o
  have hlt : o / ω ^ log ω o < ω := div_opow_log_lt o one_lt_omega0
  obtain ⟨n, hn⟩ := lt_omega0.mp hlt
  rw [CNF.ne_zero ho, List.flatMap_cons, foldr_opow_append, foldr_opow_replicate, ih, hn, card_nat,
    Cardinal.toNat_natCast, ← hn, div_add_mod]

/-- Canonical order isomorphism $\omega^{\mathrm{Ordinal}} \simeq_o \mathrm{Ordinal}$ evaluating
each formal Cantor normal form list $[e_0, \dots, e_{n-1}]$ as $\omega^{e_0} + \dots +
\omega^{e_{n-1}}$. -/
noncomputable def ordinalOrderIso : CantorNormalForm Ordinal.{u} ≃o Ordinal.{u} :=
  StrictMono.orderIsoOfRightInverse evalOrdinal
    (by exact fun a b h ↦ foldr_opow_strictMono a.sortedGE b.sortedGE h) ofOrdinal
    evalOrdinal_ofOrdinal

@[simp, grind =]
theorem ordinalOrderIso_apply (c : CantorNormalForm Ordinal.{u}) :
    ordinalOrderIso c = evalOrdinal c := rfl

@[simp, grind =]
theorem ordinalOrderIso_symm_apply (o : Ordinal.{u}) :
    ordinalOrderIso.symm o = ofOrdinal o := rfl

/-- Expanding `evalOrdinal c` recovers the formal Cantor normal form `c`. -/
@[simp, grind =]
theorem ofOrdinal_evalOrdinal (c : CantorNormalForm Ordinal.{u}) :
    ofOrdinal (evalOrdinal c) = c :=
  ordinalOrderIso.symm_apply_apply c

/-- Evaluating a formal Cantor normal form with exponents strictly below $\varepsilon_0$ produces
an ordinal strictly below $\varepsilon_0$. -/
lemma evalOrdinal_map_lt_epsilon_zero
    (c : CantorNormalForm (Set.Iio (epsilon.{u} 0))) :
    evalOrdinal (map (OrderEmbedding.subtype (· ∈ Set.Iio (epsilon.{u} 0))) c) ∈
      Set.Iio (epsilon.{u} 0) := by
  rw [Set.mem_Iio]
  conv_rhs => rw [← omega0_opow_epsilon 0]
  rw [evalOrdinal_def, toList_map]
  refine foldr_opow_lt_opow fun z hz ↦ ?_
  rcases List.mem_map.mp hz with ⟨s, _, rfl⟩
  exact s.2

/-- Every exponent occurring in `ofOrdinal o` for $o < \varepsilon_0$ belongs to
`Set.Iio (Ordinal.epsilon 0)`. -/
lemma mem_toList_ofOrdinal_mem_Iio_epsilon_zero {o : Ordinal.{u}} (ho : o ∈ Set.Iio (epsilon.{u} 0))
    {z : Ordinal.{u}} (hz : z ∈ (ofOrdinal o).toList) : z ∈ Set.Iio (epsilon.{u} 0) := by
  have hle : ω ^ z ≤ o := by
    rw [← evalOrdinal_ofOrdinal o]
    exact opow_le_evalOrdinal_of_mem_toList hz
  have hlt : ω ^ z < ω ^ epsilon.{u} 0 := by
    rw [omega0_opow_epsilon 0]
    exact hle.trans_lt ho
  exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp hlt

/-- Lifting a weakly decreasing list of ordinals below $a$ into `Set.Iio a` preserves
`List.SortedGE`. -/
private lemma sortedGE_pmap_subtype_Iio {a : Ordinal.{u}} {l : List Ordinal.{u}}
    (hl : l.SortedGE) (hmem : ∀ z ∈ l, z ∈ Set.Iio a) :
    (l.pmap Subtype.mk hmem).SortedGE := by
  induction l with
  | nil => exact List.sortedGE_nil
  | cons x xs ih =>
    rw [List.pmap, List.sortedGE_iff_pairwise, List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_,
      (ih hl.pairwise.of_cons.sortedGE fun z hz ↦ hmem z (List.mem_cons_of_mem x hz)).pairwise⟩
    rcases List.mem_pmap.mp hy with ⟨z, hz, rfl⟩
    exact Subtype.mk_le_mk.mpr (List.rel_of_pairwise_cons hl.pairwise hz)

/-- Expands an ordinal $x \in \mathrm{Iio}(\varepsilon_0)$ into its formal Cantor normal form
over `Set.Iio (Ordinal.epsilon 0)` without invoking choice. -/
noncomputable def ofIioEpsilonZero (x : Set.Iio (epsilon.{u} 0)) :
    CantorNormalForm (Set.Iio (epsilon.{u} 0)) :=
  ⟨(ofOrdinal x.1).toList.pmap Subtype.mk
    (fun _ hz ↦ mem_toList_ofOrdinal_mem_Iio_epsilon_zero x.2 hz),
    by
      exact sortedGE_pmap_subtype_Iio (ofOrdinal x.1).sortedGE
        (fun _ hz ↦ mem_toList_ofOrdinal_mem_Iio_epsilon_zero x.2 hz)⟩

@[simp, grind =]
theorem map_subtype_ofIioEpsilonZero (x : Set.Iio (epsilon.{u} 0)) :
    map (OrderEmbedding.subtype (· ∈ Set.Iio (epsilon.{u} 0))) (ofIioEpsilonZero x) =
      ofOrdinal x.1 := by
  ext : 1
  rw [toList_map]
  change List.map Subtype.val
    (List.pmap Subtype.mk (ofOrdinal x.1).toList
      (fun _ hz ↦ mem_toList_ofOrdinal_mem_Iio_epsilon_zero x.2 hz)) = (ofOrdinal x.1).toList
  rw [List.map_pmap]
  exact List.pmap_eq_self.mpr fun _ _ ↦ rfl

/-- Canonical order isomorphism $\omega^{\mathrm{Iio}(\varepsilon_0)} \simeq_o
\mathrm{Iio}(\varepsilon_0)$ witnessing $\varepsilon_0 = \omega^{\varepsilon_0}$ at the level of
formal Cantor normal forms. -/
noncomputable def epsilonZeroOrderIso :
    CantorNormalForm (Set.Iio (epsilon.{u} 0)) ≃o Set.Iio (epsilon.{u} 0) :=
  StrictMono.orderIsoOfRightInverse
    (fun c ↦ ⟨ordinalOrderIso (map (OrderEmbedding.subtype (· ∈ Set.Iio (epsilon.{u} 0))) c),
      evalOrdinal_map_lt_epsilon_zero c⟩)
    (fun _ _ h ↦ Subtype.mk_lt_mk.mpr (ordinalOrderIso.strictMono ((map _).strictMono h)))
    ofIioEpsilonZero
    (fun x ↦ Subtype.ext (by simp))

@[simp, grind =]
theorem coe_epsilonZeroOrderIso (c : CantorNormalForm (Set.Iio (epsilon.{u} 0))) :
    (epsilonZeroOrderIso c : Ordinal.{u}) =
      evalOrdinal (map (OrderEmbedding.subtype (· ∈ Set.Iio (epsilon.{u} 0))) c) := rfl

@[simp, grind =]
theorem epsilonZeroOrderIso_symm_apply (x : Set.Iio (epsilon.{u} 0)) :
    epsilonZeroOrderIso.symm x = ofIioEpsilonZero x := rfl

/-- Small-universe order isomorphism $\omega^{\mathrm{ToType}(\varepsilon_0)} \simeq_o
\mathrm{ToType}(\varepsilon_0)$ in `Type u` transported from `epsilonZeroOrderIso` along
`Ordinal.ToType.mk`. -/
noncomputable def epsilonZeroToTypeOrderIso :
    CantorNormalForm (epsilon.{u} 0).ToType ≃o (epsilon.{u} 0).ToType :=
  ((mapIso ToType.mk.symm).trans epsilonZeroOrderIso).trans ToType.mk

/-- Unfolding identity for `Order.CantorNormalForm.epsilonZeroToTypeOrderIso`. -/
lemma epsilonZeroToTypeOrderIso_def :
    epsilonZeroToTypeOrderIso.{u} =
      ((mapIso ToType.mk.symm).trans epsilonZeroOrderIso).trans ToType.mk := rfl

@[simp, grind =]
theorem epsilonZeroToTypeOrderIso_apply (c : CantorNormalForm (epsilon.{u} 0).ToType) :
    epsilonZeroToTypeOrderIso c = ToType.mk (epsilonZeroOrderIso (mapIso ToType.mk.symm c)) := rfl

@[simp, grind =]
theorem epsilonZeroToTypeOrderIso_symm_apply (x : (epsilon.{u} 0).ToType) :
    epsilonZeroToTypeOrderIso.symm x =
      mapIso ToType.mk (ofIioEpsilonZero (ToType.mk.symm x)) := rfl

end CantorNormalForm

end Order

end CantorNormalFormAndGirardHirst
