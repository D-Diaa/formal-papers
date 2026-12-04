module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Eulerian
public import Mathlib.Data.List.Sort
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Composition Tableaux and Quasisymmetric Schur Functions

This module develops composition tableaux, quasisymmetric Kostka numbers, and the quasisymmetric
Schur functions introduced by Haglund, Luoto, Mason, and van Willigenburg (*J. Combin. Theory Ser.
A* 118 (2011), 463–490) inside the graded dual space `NSym.QSym R` over arbitrary semirings and
commutative rings, culminating in upper unitriangularity relative to descending part-sort
lexicographic order and the basis `NSym.basisQuasiSchur`.

## Main declarations

- **Diagram bounds and zero-padded fillings**:
  `NSym.maxPart`, `NSym.maxPart_def`, `NSym.maxPart_nil`, `NSym.maxPart_cons`,
  `NSym.mem_le_maxPart`, `NSym.getElem_le_maxPart`, `NSym.CompCell`, `NSym.card_compCell`,
  `NSym.paddedEntry`, `NSym.paddedEntry_def`, `NSym.paddedEntry_of_lt`,
  `NSym.paddedEntry_of_length_le`, `NSym.paddedEntry_of_part_le`,
  `NSym.paddedEntry_of_maxPart_le`, `NSym.paddedEntry_zero_of_not_lt`,
  `NSym.paddedEntry_ne_zero_iff`, `NSym.paddedEntry_pos_iff`.
- **Composition tableaux and column injectivity**:
  `NSym.CompTableau`, `NSym.CompTableau.compWeight_eq`, `NSym.CompTableau.col_injective`.
- **Quasisymmetric Kostka numbers and quasi-Schur functions**:
  `NSym.quasiKostka`, `NSym.quasiKostka_eq_zero_of_compWeight_ne`, `NSym.quasiKostka_nil_nil`,
  `NSym.quasiSchur`, `NSym.coeffM_quasiSchur`, `NSym.coeffM_quasiSchur_eq_zero_of_weight_ne`,
  `NSym.quasiSchur_mem_qsymWeightSubmodule`, `NSym.quasiSchur_nil`.
- **Dominance, rigidity, upper unitriangularity, and quasi-Schur basis**:
  `NSym.sortDescList`, `NSym.CompSortLexGt`, `NSym.compSortKey`,
  `NSym.CompTableau.sum_take_sortDescList_le`, `NSym.CompTableau.sortDescList_le_lex`,
  `NSym.CompTableau.eq_of_perm`, `NSym.quasiKostka_self`, `NSym.quasiKostka_eq_zero_of_perm_ne`,
  `NSym.quasiKostka_eq_zero_of_compSortLexGt`, `NSym.quasiSchurTransitionMatrix`,
  `NSym.blockTriangular_quasiSchurTransitionMatrix`, `NSym.det_quasiSchurTransitionMatrix`,
  `NSym.monomialQSym_eq_sum_quasiSchur`, `NSym.linearIndependent_quasiSchur`,
  `NSym.span_quasiSchur`, `NSym.basisQuasiSchur`.
- **Hook and column evaluations and explicit examples**:
  `NSym.quasiKostka_replicate_one`, `NSym.quasiSchur_replicate_one`,
  `NSym.quasiKostka_two_cons_replicate_one`, `NSym.quasiSchur_two_cons_replicate_one`,
  `NSym.quasiKostka_two_one_one_one_one`, `NSym.quasiSchur_two_one_ne_monomialQSym`.
-/

public section

namespace NSym

open Finset

/-! ### Diagram Bounds, Cells, and Zero-Padded Rectangular Fillings -/

/-- The maximum part $\max(\alpha)$ of a strong composition
$\alpha \in \mathrm{List}\,\mathbb{N}_+$, equal to $0$ on the empty composition. -/
@[expose] def maxPart (α : List ℕ+) : ℕ := (α.map PNat.val).foldr max 0

/-- Definitional expansion of `NSym.maxPart`. -/
theorem maxPart_def (α : List ℕ+) : maxPart α = (α.map PNat.val).foldr max 0 := rfl

@[simp, grind =] theorem maxPart_nil : maxPart [] = 0 := rfl

@[simp, grind =] theorem maxPart_cons (a : ℕ+) (α : List ℕ+) :
    maxPart (a :: α) = max (a : ℕ) (maxPart α) := rfl

/-- Every part of a strong composition $\alpha$ is bounded above by `maxPart α`. -/
theorem mem_le_maxPart {α : List ℕ+} {a : ℕ+} (ha : a ∈ α) : (a : ℕ) ≤ maxPart α := by
  induction α with
  | nil => cases ha
  | cons b β ih =>
    rcases List.mem_cons.mp ha with rfl | hβ
    · exact le_max_left _ _
    · exact (ih hβ).trans (le_max_right _ _)

/-- Every indexed part $\alpha_i$ of $\alpha$ is bounded above by `maxPart α`. -/
theorem getElem_le_maxPart (α : List ℕ+) (i : ℕ) (hi : i < α.length) :
    (α[i]).val ≤ maxPart α :=
  mem_le_maxPart (List.getElem_mem hi)

/-- A cell $(i, k)$ of the composition diagram of $\alpha \in \mathrm{List}\,\mathbb{N}_+$,
consisting of a row index $i \in \{0, \dots, \ell(\alpha) - 1\}$ and a column index
$k \in \{0, \dots, \alpha_i - 1\}$. -/
abbrev CompCell (α : List ℕ+) : Type := Σ i : Fin α.length, Fin (α[i.val]).val

private lemma compCell_ext {α : List ℕ+} {c₁ c₂ : CompCell α}
    (h1 : c₁.1 = c₂.1) (h2 : c₁.2.val = c₂.2.val) : c₁ = c₂ := by
  rcases c₁ with ⟨i₁, k₁⟩; rcases c₂ with ⟨i₂, k₂⟩; dsimp at h1 h2; subst h1
  exact congrArg (Sigma.mk _) (Fin.ext h2)

private lemma sum_fin_getElem_pnat (α : List ℕ+) :
    (∑ i : Fin α.length, (α[i.val]).val) = compWeight α := by
  rw [← List.sum_ofFn, compWeight_def]
  exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ ↦ by simp)

/-- The number of cells in the diagram of a strong composition $\alpha$ equals its weight
$|\alpha|$. -/
theorem card_compCell (α : List ℕ+) : Fintype.card (CompCell α) = compWeight α := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_fin_getElem_pnat α

/-- The $0$-padded rectangular table associated to a cell labelling
$f : \mathrm{CompCell}\,\alpha \to \mathrm{Fin}\,m$, returning $f(i, k) + 1 \in \{1, \dots, m\}$ on
cells $(i, k)$ inside the diagram of $\alpha$ and $0$ outside $\alpha$. -/
@[expose] def paddedEntry {α : List ℕ+} {m : ℕ} (f : CompCell α → Fin m) (i k : ℕ) : ℕ :=
  if hi : i < α.length then
    if hk : k < (α[i]).val then (f ⟨⟨i, hi⟩, ⟨k, hk⟩⟩).val + 1 else 0
  else 0

/-- Definitional expansion of `NSym.paddedEntry`. -/
theorem paddedEntry_def {α : List ℕ+} {m : ℕ} (f : CompCell α → Fin m) (i k : ℕ) :
    paddedEntry f i k = if hi : i < α.length then
      if hk : k < (α[i]).val then (f ⟨⟨i, hi⟩, ⟨k, hk⟩⟩).val + 1 else 0 else 0 := rfl

@[simp, grind =] theorem paddedEntry_of_lt {α : List ℕ+} {m : ℕ}
    (f : CompCell α → Fin m) {i k : ℕ} (hi : i < α.length) (hk : k < (α[i]).val) :
    paddedEntry f i k = (f ⟨⟨i, hi⟩, ⟨k, hk⟩⟩).val + 1 := by simp [paddedEntry, hi, hk]

@[simp, grind =] theorem paddedEntry_of_length_le {α : List ℕ+} {m : ℕ}
    (f : CompCell α → Fin m) {i k : ℕ} (hi : α.length ≤ i) : paddedEntry f i k = 0 := by
  simp [paddedEntry, Nat.not_lt.mpr hi]

@[simp, grind =] theorem paddedEntry_of_part_le {α : List ℕ+} {m : ℕ}
    (f : CompCell α → Fin m) {i k : ℕ} (hi : i < α.length) (hk : (α[i]).val ≤ k) :
    paddedEntry f i k = 0 := by simp [paddedEntry, hi, Nat.not_lt.mpr hk]

/-- Outside the $\ell(\alpha) \times \max(\alpha)$ bounding rectangle, `paddedEntry` vanishes. -/
theorem paddedEntry_of_maxPart_le {α : List ℕ+} {m : ℕ}
    (f : CompCell α → Fin m) (i : ℕ) {k : ℕ} (hk : maxPart α ≤ k) :
    paddedEntry f i k = 0 := by
  by_cases hi : i < α.length
  · exact paddedEntry_of_part_le f hi ((getElem_le_maxPart α i hi).trans hk)
  · exact paddedEntry_of_length_le f (Nat.le_of_not_lt hi)

/-- `paddedEntry f i k` is nonzero if and only if $(i, k)$ is an active cell of $\alpha$. -/
theorem paddedEntry_ne_zero_iff {α : List ℕ+} {m : ℕ} (f : CompCell α → Fin m) {i k : ℕ} :
    paddedEntry f i k ≠ 0 ↔ ∃ hi : i < α.length, k < (α[i]).val := by
  by_cases hi : i < α.length
  · by_cases hk : k < (α[i]).val <;> simp [hi, hk, Nat.le_of_not_lt]
  · simp [hi, Nat.le_of_not_lt hi]

/-- `paddedEntry f i k` vanishes whenever $(i, k)$ does not lie in the diagram of $\alpha$. -/
theorem paddedEntry_zero_of_not_lt {α : List ℕ+} {m : ℕ} (f : CompCell α → Fin m) {i k : ℕ}
    (h : ¬ ∃ hi : i < α.length, k < (α[i]).val) : paddedEntry f i k = 0 :=
  not_ne_iff.mp ((paddedEntry_ne_zero_iff f).not.mpr h)

/-- `paddedEntry f i k` is strictly positive if and only if $(i, k)$ lies in the diagram of
$\alpha$. -/
theorem paddedEntry_pos_iff {α : List ℕ+} {m : ℕ} (f : CompCell α → Fin m) {i k : ℕ} :
    0 < paddedEntry f i k ↔ ∃ hi : i < α.length, k < (α[i]).val :=
  Nat.pos_iff_ne_zero.trans (paddedEntry_ne_zero_iff f)

/-! ### HLMvW Composition Tableaux -/

/-- A composition tableau of shape $\alpha$ and weight (content) $\beta$ in the sense of
Haglund–Luoto–Mason–van Willigenburg: a filling of the composition diagram of $\alpha$ with
labels $r \in \{0, \dots, \ell(\beta) - 1\}$ (representing $r + 1$) that decreases weakly left
to right along each row, increases strictly down column $0$, satisfies the triple inequality
across every pair of rows $i < j$ and column $k \ge 1$, and uses each label $r$ exactly $\beta_r$
times. -/
@[ext] structure CompTableau (α β : List ℕ+) where
  /-- Underlying cell filling assigning labels in `Fin β.length`. -/
  toFun : CompCell α → Fin β.length
  /-- Entries decrease weakly from left to right in each row. -/
  row_antitone : ∀ (i : Fin α.length) (k₁ k₂ : Fin (α[i.val]).val),
    k₁ ≤ k₂ → toFun ⟨i, k₂⟩ ≤ toFun ⟨i, k₁⟩
  /-- Entries in column $0$ strictly increase from top to bottom. -/
  colZero_strictMono : ∀ (i₁ i₂ : Fin α.length), i₁ < i₂ →
    toFun ⟨i₁, ⟨0, (α[i₁.val]).pos⟩⟩ < toFun ⟨i₂, ⟨0, (α[i₂.val]).pos⟩⟩
  /-- Triple condition on $0$-padded entries for rows $i < j$ and column $k \ge 1$. -/
  triple_gt : ∀ (i j : Fin α.length), i < j → ∀ k : ℕ, 1 ≤ k → k < maxPart α →
    paddedEntry toFun j k ≠ 0 → paddedEntry toFun j k ≥ paddedEntry toFun i k →
    paddedEntry toFun j k > paddedEntry toFun i (k - 1)
  /-- Each label $r$ appears exactly $\beta_r$ times. -/
  weight_eq : ∀ r : Fin β.length,
    (Finset.univ.filter fun c : CompCell α ↦ toFun c = r).card = (β[r.val]).val

namespace CompTableau

instance instCoeFun (α β : List ℕ+) :
    CoeFun (CompTableau α β) (fun _ ↦ CompCell α → Fin β.length) where
  coe := CompTableau.toFun

@[simp] theorem coe_mk {α β : List ℕ+} (f : CompCell α → Fin β.length)
    (h1 h2 h3 h4) :
    ((⟨f, h1, h2, h3, h4⟩ : CompTableau α β) : CompCell α → Fin β.length) = f := rfl

/-- Pointwise extensionality for composition tableaux. -/
theorem ext_apply {α β : List ℕ+} {T₁ T₂ : CompTableau α β} (h : ∀ c, T₁ c = T₂ c) :
    T₁ = T₂ :=
  CompTableau.ext (funext h)

instance instDecidableEq (α β : List ℕ+) : DecidableEq (CompTableau α β) := fun T₁ T₂ ↦
  decidable_of_iff (∀ c : CompCell α, T₁ c = T₂ c)
    ⟨ext_apply, fun h c ↦ congrArg (fun T : CompTableau α β ↦ T c) h⟩

noncomputable instance instFintype (α β : List ℕ+) : Fintype (CompTableau α β) := by
  classical
  let P (f : CompCell α → Fin β.length) : Prop :=
    (∀ (i : Fin α.length) (k₁ k₂ : Fin (α[i.val]).val), k₁ ≤ k₂ → f ⟨i, k₂⟩ ≤ f ⟨i, k₁⟩) ∧
    (∀ (i₁ i₂ : Fin α.length), i₁ < i₂ →
      f ⟨i₁, ⟨0, (α[i₁.val]).pos⟩⟩ < f ⟨i₂, ⟨0, (α[i₂.val]).pos⟩⟩) ∧
    (∀ (i j : Fin α.length), i < j → ∀ k : ℕ, 1 ≤ k → k < maxPart α →
      paddedEntry f j k ≠ 0 → paddedEntry f j k ≥ paddedEntry f i k →
      paddedEntry f j k > paddedEntry f i (k - 1)) ∧
    (∀ r : Fin β.length,
      (Finset.univ.filter fun c : CompCell α ↦ f c = r).card = (β[r.val]).val)
  exact Fintype.ofEquiv {f : CompCell α → Fin β.length // P f}
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun T ↦ ⟨T, T.row_antitone, T.colZero_strictMono, T.triple_gt, T.weight_eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Existence of a composition tableau of shape $\alpha$ and weight $\beta$ implies
$|\alpha| = |\beta|$. -/
theorem compWeight_eq {α β : List ℕ+} (T : CompTableau α β) : compWeight α = compWeight β := by
  rw [← card_compCell α, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := ⇑T) (t := (Finset.univ : Finset (Fin β.length)))
    fun _ _ ↦ Finset.mem_univ _]
  simp_rw [T.weight_eq]
  exact sum_fin_getElem_pnat β

private lemma paddedEntry_triple_gt {α β : List ℕ+} (T : CompTableau α β)
    {i j : Fin α.length} (hij : i < j) {k : ℕ} (hk1 : 1 ≤ k)
    (hne : paddedEntry (⇑T) j.val k ≠ 0)
    (hge : paddedEntry (⇑T) j.val k ≥ paddedEntry (⇑T) i.val k) :
    paddedEntry (⇑T) j.val k > paddedEntry (⇑T) i.val (k - 1) := by
  by_cases hlt : k < maxPart α
  · exact T.triple_gt i j hij k hk1 hlt hne hge
  · exact absurd (paddedEntry_of_maxPart_le (⇑T) j.val (Nat.le_of_not_lt hlt)) hne

private lemma col_ne_of_lt {α β : List ℕ+} (T : CompTableau α β)
    {i₁ i₂ : Fin α.length} (hi : i₁ < i₂) {k : ℕ}
    (hk₁ : k < (α[i₁.val]).val) (hk₂ : k < (α[i₂.val]).val) :
    T ⟨i₁, ⟨k, hk₁⟩⟩ ≠ T ⟨i₂, ⟨k, hk₂⟩⟩ := by
  cases k with
  | zero => exact ne_of_lt (T.colZero_strictMono i₁ i₂ hi)
  | succ k' =>
    intro heq
    have hp1 : paddedEntry (⇑T) i₁.val (k' + 1) = paddedEntry (⇑T) i₂.val (k' + 1) := by
      rw [paddedEntry_of_lt (⇑T) i₁.isLt hk₁, paddedEntry_of_lt (⇑T) i₂.isLt hk₂, heq]
    have hne : paddedEntry (⇑T) i₂.val (k' + 1) ≠ 0 := by
      rw [paddedEntry_of_lt (⇑T) i₂.isLt hk₂]; exact Nat.succ_ne_zero _
    have htriple : paddedEntry (⇑T) i₂.val (k' + 1) > paddedEntry (⇑T) i₁.val k' :=
      paddedEntry_triple_gt T hi (Nat.succ_pos k') hne hp1.le
    have hk'1 : k' < (α[i₁.val]).val := Nat.lt_of_succ_lt hk₁
    have hrow : T ⟨i₁, ⟨k' + 1, hk₁⟩⟩ ≤ T ⟨i₁, ⟨k', hk'1⟩⟩ :=
      T.row_antitone i₁ ⟨k', hk'1⟩ ⟨k' + 1, hk₁⟩ (Nat.le_succ k')
    have hrow_pad : paddedEntry (⇑T) i₁.val (k' + 1) ≤ paddedEntry (⇑T) i₁.val k' := by
      rw [paddedEntry_of_lt (⇑T) i₁.isLt hk₁, paddedEntry_of_lt (⇑T) i₁.isLt hk'1]
      exact Nat.succ_le_succ hrow
    omega

/-- Every column $k$ of a composition tableau has pairwise distinct entries. -/
theorem col_injective {α β : List ℕ+} (T : CompTableau α β) (k : ℕ) :
    Function.Injective fun i : {i : Fin α.length // k < (α[i.val]).val} ↦
      T ⟨i.1, ⟨k, i.2⟩⟩ := by
  rintro ⟨i₁, hk₁⟩ ⟨i₂, hk₂⟩ heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (col_ne_of_lt T hlt hk₁ hk₂)
  · rfl
  · exact absurd heq.symm (col_ne_of_lt T hgt hk₂ hk₁)

end CompTableau

/-! ### Quasisymmetric Kostka Numbers and Quasi-Schur Functions -/

/-- The quasisymmetric Kostka number $K_{\alpha, \beta}$, counting composition tableaux of shape
$\alpha$ and weight $\beta$. -/
noncomputable def quasiKostka (α β : List ℕ+) : ℕ := Fintype.card (CompTableau α β)

/-- Definitional expansion of `NSym.quasiKostka`. -/
theorem quasiKostka_def (α β : List ℕ+) : quasiKostka α β = Fintype.card (CompTableau α β) := by
  unfold quasiKostka; rfl

/-- If $|\alpha| \neq |\beta|$, there are no composition tableaux of shape $\alpha$ and weight
$\beta$, so $K_{\alpha, \beta} = 0$. -/
theorem quasiKostka_eq_zero_of_compWeight_ne {α β : List ℕ+} (hne : compWeight α ≠ compWeight β) :
    quasiKostka α β = 0 := by
  rw [quasiKostka_def, Fintype.card_eq_zero_iff]
  exact ⟨fun T ↦ hne T.compWeight_eq⟩

/-- For the empty composition, $K_{\emptyset, \emptyset} = 1$. -/
theorem quasiKostka_nil_nil : quasiKostka [] [] = 1 := by
  rw [quasiKostka_def]
  let _ : Unique (CompTableau [] []) :=
    { default := ⟨fun c ↦ Fin.elim0 c.1, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun r ↦ Fin.elim0 r⟩
      uniq := fun T ↦ CompTableau.ext_apply fun c ↦ Fin.elim0 c.1 }
  exact Fintype.card_unique

section QuasiSchurDef

variable {R : Type*} [Semiring R]

/-- The quasisymmetric Schur function $\mathcal{S}_\alpha \in \mathrm{QSym}(R)$ indexed by a
strong composition $\alpha \in \mathrm{List}\,\mathbb{N}_+$, defined by the monomial expansion
$\mathcal{S}_\alpha = \sum_{|\beta| = |\alpha|} K_{\alpha, \beta} M_\beta$. -/
noncomputable def quasiSchur (α : List ℕ+) : QSym R :=
  ∑ β ∈ compsOfWeight (compWeight α), (quasiKostka α β : R) • monomialQSym β

/-- Definitional expansion of `NSym.quasiSchur` in the monomial basis. -/
theorem quasiSchur_def (α : List ℕ+) :
    (quasiSchur α : QSym R) =
      ∑ β ∈ compsOfWeight (compWeight α), (quasiKostka α β : R) • monomialQSym β := by
  unfold quasiSchur; rfl

/-- Extracting the $M_\beta$-coefficient of $\mathcal{S}_\alpha$ recovers the quasisymmetric
Kostka number $K_{\alpha, \beta}$. -/
@[simp] theorem coeffM_quasiSchur (α β : List ℕ+) :
    coeffM β (quasiSchur α : QSym R) = (quasiKostka α β : R) := by
  rw [quasiSchur_def, map_sum]
  simp only [map_smul, smul_eq_mul, coeffM_monomialQSym, mul_ite, mul_one, mul_zero]
  by_cases hw : compWeight β = compWeight α
  · rw [Finset.sum_eq_single β]
    · simp
    · intro γ _ hne; exact ite_eq_right hne
    · exact fun h ↦ absurd (mem_compsOfWeight_iff.mpr hw) h
  · rw [quasiKostka_eq_zero_of_compWeight_ne (Ne.symm hw), Nat.cast_zero]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    split_ifs with hEq
    · subst hEq; exact absurd (mem_compsOfWeight_iff.mp hγ) hw
    · rfl

/-- Weight-homogeneity of $\mathcal{S}_\alpha$: if $|\beta| \neq |\alpha|$, then
$[M_\beta](\mathcal{S}_\alpha) = 0$. -/
theorem coeffM_quasiSchur_eq_zero_of_weight_ne {α β : List ℕ+} (hne : compWeight β ≠ compWeight α) :
    coeffM β (quasiSchur α : QSym R) = 0 := by
  rw [coeffM_quasiSchur, quasiKostka_eq_zero_of_compWeight_ne (Ne.symm hne), Nat.cast_zero]

/-- On the empty composition, $\mathcal{S}_{\emptyset} = M_{\emptyset}$. -/
@[simp] theorem quasiSchur_nil : (quasiSchur [] : QSym R) = monomialQSym [] := by
  apply ext_coeffM; intro β
  rw [coeffM_quasiSchur, coeffM_monomialQSym]
  by_cases hβ : β = []
  · subst hβ; simp [quasiKostka_nil_nil]
  · have hw : compWeight β ≠ compWeight [] := by simp [hβ]
    rw [quasiKostka_eq_zero_of_compWeight_ne (Ne.symm hw), Nat.cast_zero,
      ite_eq_right (Ne.symm hβ)]

end QuasiSchurDef

/-- Every quasisymmetric Schur function $\mathcal{S}_\alpha$ lies in the weight-$|\alpha|$
homogeneous submodule of `QSym R`. -/
theorem quasiSchur_mem_qsymWeightSubmodule {R : Type*} [CommRing R] (α : List ℕ+) :
    (quasiSchur α : QSym R) ∈ qsymWeightSubmodule R (compWeight α) :=
  fun _ hne ↦ coeffM_quasiSchur_eq_zero_of_weight_ne hne

/-! ### Descending Sort Lex Order, Dominance, Rigidity, and `basisQuasiSchur` -/

/-- The partition obtained by sorting the parts of a strong composition $\alpha$ into weakly
decreasing order. -/
def sortDescList (α : List ℕ+) : List ℕ :=
  (α.map PNat.val).mergeSort (· ≥ ·)

/-- Definitional expansion of `NSym.sortDescList`. -/
theorem sortDescList_def (α : List ℕ+) :
    sortDescList α = (α.map PNat.val).mergeSort (· ≥ ·) := by
  unfold sortDescList; rfl

/-- `sortDescList α` is a permutation of the parts `α.map PNat.val`. -/
theorem sortDescList_perm (α : List ℕ+) : (sortDescList α).Perm (α.map PNat.val) := by
  rw [sortDescList_def]; exact List.mergeSort_perm _ _

/-- `sortDescList α` is sorted in weakly decreasing order. -/
theorem sortDescList_sortedGE (α : List ℕ+) : (sortDescList α).SortedGE := by
  rw [sortDescList_def]; exact List.sortedGE_mergeSort

/-- Two strong compositions have the same `sortDescList` if and only if they are permutations of
each other. -/
theorem sortDescList_eq_iff_perm {α β : List ℕ+} :
    sortDescList α = sortDescList β ↔ α.Perm β := by
  constructor
  · intro heq
    have hmap : (α.map PNat.val).Perm (β.map PNat.val) :=
      (sortDescList_perm α).symm.trans (heq ▸ sortDescList_perm β)
    exact List.perm_iff_count.mpr fun a ↦
      (List.count_map_of_injective α PNat.val (fun _ _ h ↦ PNat.eq h) a).symm.trans
        ((hmap.count_eq a.val).trans
          (List.count_map_of_injective β PNat.val (fun _ _ h ↦ PNat.eq h) a))
  · intro hperm
    exact List.Perm.eq_of_sortedGE (sortDescList_sortedGE α) (sortDescList_sortedGE β)
      ((sortDescList_perm α).trans ((hperm.map PNat.val).trans (sortDescList_perm β).symm))

/-- Length of `sortDescList α` equals $\ell(\alpha)$. -/
@[simp] theorem length_sortDescList (α : List ℕ+) : (sortDescList α).length = α.length := by
  rw [(sortDescList_perm α).length_eq, List.length_map]

/-- Sum of `sortDescList α` equals the composition weight $|\alpha|$. -/
@[simp] theorem sum_sortDescList (α : List ℕ+) : (sortDescList α).sum = compWeight α := by
  rw [(sortDescList_perm α).sum_eq, compWeight_def]

/-- Every entry of `sortDescList α` is strictly positive. -/
theorem pos_of_mem_sortDescList {α : List ℕ+} {x : ℕ} (hx : x ∈ sortDescList α) : 0 < x := by
  rw [(sortDescList_perm α).mem_iff] at hx
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.pos

/-- Strict comparison on strong compositions: $\alpha \succ \beta$ when $\mathrm{sort}(\alpha)$ is
lexicographically greater than $\mathrm{sort}(\beta)$, or $\mathrm{sort}(\alpha) =
\mathrm{sort}(\beta)$ and $\alpha$ is lexicographically greater than $\beta$. -/
def CompSortLexGt (α β : List ℕ+) : Prop :=
  List.Lex (· < ·) (sortDescList β) (sortDescList α) ∨
    (sortDescList α = sortDescList β ∧ List.Lex (· < ·) β α)

/-- Definitional expansion of `NSym.CompSortLexGt`. -/
theorem compSortLexGt_iff (α β : List ℕ+) :
    CompSortLexGt α β ↔
      List.Lex (· < ·) (sortDescList β) (sortDescList α) ∨
        (sortDescList α = sortDescList β ∧ List.Lex (· < ·) β α) := by
  unfold CompSortLexGt; rfl

private lemma countP_eq_card_fin {α : Type*} (L : List α) (q : α → Bool) :
    L.countP q = (Finset.univ.filter fun i : Fin L.length ↦ q L[i.val] = true).card := by
  rw [Finset.card_filter]
  induction L with
  | nil => simp
  | cons a t ih =>
    have hsplit : (∑ i : Fin (a :: t).length, if q (a :: t)[i.val] = true then 1 else 0) =
        (if q a = true then 1 else 0) +
          ∑ i : Fin t.length, if q t[i.val] = true then 1 else 0 :=
      Fin.sum_univ_succ
        (fun i : Fin (t.length + 1) ↦ if q (a :: t)[i.val] = true then 1 else 0)
    rw [List.countP_cons, hsplit, ih]
    by_cases h : q a = true <;> simp [h, add_comm]

private lemma sum_range_min_countP_sortedGE (M : ℕ) :
    ∀ (L : List ℕ), L.SortedGE → (∀ x ∈ L, x ≤ M) → ∀ t : ℕ,
      ∑ k ∈ Finset.range M, min (L.countP fun x ↦ decide (k < x)) t = (L.take t).sum
  | [], _, _, _ => by simp
  | a :: L', hsort, hle, 0 => by simp
  | a :: L', hsort, hle, t + 1 => by
    have haM : a ≤ M := hle a List.mem_cons_self
    have hcons := List.sortedGE_cons.mp hsort
    have ih := sum_range_min_countP_sortedGE M L' hcons.2
      (fun x hx ↦ hle x (List.mem_cons_of_mem a hx)) t
    have hterm : ∀ k ∈ Finset.range M,
        min ((a :: L').countP fun x ↦ decide (k < x)) (t + 1) =
          (if k < a then 1 else 0) + min (L'.countP fun x ↦ decide (k < x)) t := by
      intro k _; rw [List.countP_cons]
      by_cases hka : k < a
      · simp only [decide_eq_true_eq, hka, ↓reduceIte]; omega
      · have hzero : L'.countP (fun x ↦ decide (k < x)) = 0 :=
          List.countP_eq_zero.mpr fun x hx ↦ by
            have hxa : x ≤ a := hcons.1 x hx
            simp only [decide_eq_true_eq]; omega
        simp only [decide_eq_true_eq, hka, ↓reduceIte, hzero]; omega
    have hind : (∑ k ∈ Finset.range M, if k < a then 1 else 0) = a := by
      rw [← Finset.card_filter]
      have heq : (Finset.range M).filter (fun k ↦ k < a) = Finset.range a := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h haM, h⟩⟩
      rw [heq, Finset.card_range]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih, hind, List.take_succ_cons,
      List.sum_cons]

private lemma exists_finset_card_le_sum_eq_take_sortDescList (β : List ℕ+) (t : ℕ) :
    ∃ S : Finset (Fin β.length), S.card ≤ t ∧
      ∑ r ∈ S, (β[r.val]).val = ((sortDescList β).take t).sum := by
  let rfn : Fin β.length → ℕ := fun r ↦ (β[r.val]).val
  let Lidx : List (Fin β.length) :=
    (List.finRange β.length).mergeSort (fun i j ↦ decide (rfn j ≤ rfn i))
  have hperm_idx : Lidx.Perm (List.finRange β.length) := List.mergeSort_perm _ _
  have hnodup : Lidx.Nodup := hperm_idx.nodup_iff.mpr (List.nodup_finRange β.length)
  have hmap_sort : (Lidx.map rfn).SortedGE :=
    List.sortedGE_iff_pairwise.mpr <| List.pairwise_map.mpr
      (List.pairwise_mergeSort' (fun i j : Fin β.length ↦ rfn j ≤ rfn i) _)
  have hmap_perm : (Lidx.map rfn).Perm (β.map PNat.val) := by
    have h2 : (List.finRange β.length).map rfn = β.map PNat.val :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [rfn]
    exact h2 ▸ hperm_idx.map rfn
  have hmap_eq : Lidx.map rfn = sortDescList β :=
    List.Perm.eq_of_sortedGE hmap_sort (sortDescList_sortedGE β)
      (hmap_perm.trans (sortDescList_perm β).symm)
  refine ⟨(Lidx.take t).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup.take]; exact List.length_take_le t Lidx
  · rw [List.sum_toFinset _ hnodup.take, ← hmap_eq, List.map_take]

namespace CompTableau

/-- **Dominance from column distinctness**: if a composition tableau of shape $\alpha$ and weight
$\beta$ exists, then the decreasing rearrangement of $\alpha$ dominates that of $\beta$ in every
prefix sum. -/
theorem sum_take_sortDescList_le {α β : List ℕ+} (T : CompTableau α β) (t : ℕ) :
    ((sortDescList β).take t).sum ≤ ((sortDescList α).take t).sum := by
  obtain ⟨S, hScard, hSsum⟩ := exists_finset_card_le_sum_eq_take_sortDescList β t
  rw [← hSsum]
  let A : Finset (CompCell α) := Finset.univ.filter fun c : CompCell α ↦ T c ∈ S
  have hA_card : A.card = ∑ r ∈ S, (β[r.val]).val := by
    have hmaps : ∀ c ∈ A, T c ∈ S := fun _ hc ↦ (Finset.mem_filter.mp hc).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hfilt : A.filter (fun c ↦ T c = r) = Finset.univ.filter (fun c ↦ T c = r) := by
      ext c; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hr, h⟩⟩
    rw [hfilt, T.weight_eq r]
  have hA_col : A.card = ∑ k ∈ Finset.range (maxPart α),
      (A.filter fun c : CompCell α ↦ c.2.val = k).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun c : CompCell α ↦ c.2.val)
      (t := Finset.range (maxPart α)) fun c _ ↦
        Finset.mem_range.mpr (lt_of_lt_of_le c.2.isLt (getElem_le_maxPart α c.1.val c.1.isLt))
  have hcol_le : ∀ k ∈ Finset.range (maxPart α),
      (A.filter fun c : CompCell α ↦ c.2.val = k).card ≤
        min ((sortDescList α).countP fun x ↦ decide (k < x)) t := by
    intro k _; refine le_min ?_ ?_
    · have hcount : (sortDescList α).countP (fun x ↦ decide (k < x)) =
          (Finset.univ.filter fun i : Fin α.length ↦ k < (α[i.val]).val).card := by
        rw [(sortDescList_perm α).countP_eq, List.countP_map, countP_eq_card_fin]
        exact congrArg Finset.card (Finset.ext fun i ↦ by simp)
      rw [hcount]
      refine Finset.card_le_card_of_injOn Sigma.fst
        (fun c hc ↦ by simpa using (Finset.mem_filter.mp hc).2 ▸ c.2.isLt)
        (fun c₁ hc₁ c₂ hc₂ hfst ↦ compCell_ext hfst
          ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm))
    · refine (Finset.card_le_card_of_injOn (⇑T)
        (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2)
        (fun c₁ hc₁ c₂ hc₂ hTeq ↦ ?_)).trans hScard
      have hc₁k := (Finset.mem_filter.mp hc₁).2
      have hc₂k := (Finset.mem_filter.mp hc₂).2
      have hk₁ : k < (α[c₁.1.val]).val := hc₁k ▸ c₁.2.isLt
      have hk₂ : k < (α[c₂.1.val]).val := hc₂k ▸ c₂.2.isLt
      have hcell₁ : (⟨c₁.1, ⟨k, hk₁⟩⟩ : CompCell α) = c₁ := compCell_ext rfl hc₁k.symm
      have hcell₂ : (⟨c₂.1, ⟨k, hk₂⟩⟩ : CompCell α) = c₂ := compCell_ext rfl hc₂k.symm
      have hinj := T.col_injective k (a₁ := ⟨c₁.1, hk₁⟩) (a₂ := ⟨c₂.1, hk₂⟩)
        (by simpa [hcell₁, hcell₂] using hTeq)
      exact compCell_ext (congrArg Subtype.val hinj) (hc₁k.trans hc₂k.symm)
  have hsum_desc := sum_range_min_countP_sortedGE (maxPart α) (sortDescList α)
    (sortDescList_sortedGE α) (fun x hx ↦ by
      rcases List.mem_map.mp ((sortDescList_perm α).mem_iff.mp hx) with ⟨a, ha, rfl⟩
      exact mem_le_maxPart ha) t
  rw [← hA_card, hA_col, ← hsum_desc]
  exact Finset.sum_le_sum hcol_le

private lemma exists_sum_take_lt_of_lex_lt :
    ∀ {u v : List ℕ}, List.Lex (· < ·) u v → (∀ x ∈ u, 0 < x) → (∀ x ∈ v, 0 < x) →
      u.sum = v.sum → ∃ t : ℕ, (u.take t).sum < (v.take t).sum
  | [], [], hlex, _, _, _ => by cases hlex
  | [], b :: _, _, _, hv, hsum => by
    have hb : 0 < b := hv b List.mem_cons_self
    simp only [List.sum_nil, List.sum_cons] at hsum; omega
  | _ :: _, [], hlex, _, _, _ => by cases hlex
  | a :: u', _ :: v', hlex, hu, hv, hsum => by
    cases hlex with
    | rel hab => exact ⟨1, by simpa using hab⟩
    | cons htail =>
      have hu' : ∀ x ∈ u', 0 < x := fun x hx ↦ hu x (List.mem_cons_of_mem a hx)
      have hv' : ∀ x ∈ v', 0 < x := fun x hx ↦ hv x (List.mem_cons_of_mem a hx)
      have hsum' : u'.sum = v'.sum := by simp only [List.sum_cons] at hsum; omega
      obtain ⟨t, ht⟩ := exists_sum_take_lt_of_lex_lt htail hu' hv' hsum'
      exact ⟨t + 1, by simpa [List.take_succ_cons, List.sum_cons] using Nat.add_lt_add_left ht a⟩

/-- If a composition tableau of shape $\alpha$ and weight $\beta$ exists, then
$\mathrm{sort}(\alpha)$ cannot be lexicographically strictly smaller than $\mathrm{sort}(\beta)$. -/
theorem sortDescList_le_lex {α β : List ℕ+} (T : CompTableau α β) :
    ¬ List.Lex (· < ·) (sortDescList α) (sortDescList β) := by
  intro hlex
  have hsum : (sortDescList α).sum = (sortDescList β).sum := by
    rw [sum_sortDescList, sum_sortDescList, T.compWeight_eq]
  obtain ⟨t, ht⟩ := exists_sum_take_lt_of_lex_lt hlex
    (fun _ hx ↦ pos_of_mem_sortDescList hx) (fun _ hx ↦ pos_of_mem_sortDescList hx) hsum
  exact absurd ht (not_lt_of_ge (T.sum_take_sortDescList_le t))

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) (i : Fin n) :
    f i = i := by
  have hle : ∀ (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have hk' : k < n := Nat.lt_of_succ_lt hk
      have hlt : (f ⟨k, hk'⟩).val < (f ⟨k + 1, hk⟩).val :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have := ih hk'; omega
  have hge : ∀ d (j : Fin n), n - 1 - j.val = d → (f j).val ≤ j.val := by
    intro d; induction d with
    | zero => intro j hj; have := j.isLt; have := (f j).isLt; omega
    | succ d ih =>
      intro j hj
      have hj_lt : j.val + 1 < n := by have := j.isLt; omega
      have hval : (f j).val < (f ⟨j.val + 1, hj_lt⟩).val :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
      have := ih ⟨j.val + 1, hj_lt⟩ (by change n - 1 - (j.val + 1) = d; omega)
      change (f ⟨j.val + 1, hj_lt⟩).val ≤ j.val + 1 at this; omega
  exact Fin.ext (le_antisymm (hge (n - 1 - i.val) i rfl) (hle i.val i.isLt))

private lemma length_le {α β : List ℕ+} (T : CompTableau α β) : α.length ≤ β.length := by
  simpa using Fintype.card_le_of_injective
    (fun i : Fin α.length ↦ T ⟨i, ⟨0, (α[i.val]).pos⟩⟩) fun i₁ i₂ h ↦ by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact absurd h (ne_of_lt (T.colZero_strictMono i₁ i₂ hlt))
      · rfl
      · exact absurd h.symm (ne_of_lt (T.colZero_strictMono i₂ i₁ hgt))

private lemma colZero_val_eq_of_length_eq {α β : List ℕ+} (T : CompTableau α β)
    (hlen : α.length = β.length) (i : Fin α.length) :
    (T ⟨i, ⟨0, (α[i.val]).pos⟩⟩).val = i.val := by
  let f0 : Fin α.length → Fin α.length :=
    fun j ↦ Fin.cast hlen.symm (T ⟨j, ⟨0, (α[j.val]).pos⟩⟩)
  have hf0 : StrictMono f0 := fun i₁ i₂ hi ↦ T.colZero_strictMono i₁ i₂ hi
  simpa [f0] using congrArg Fin.val (strictMono_fin_eq_id hf0 i)

private lemma rigidity_aux {α β : List ℕ+} (T : CompTableau α β) (hperm : α.Perm β) :
    ∀ d s : ℕ, maxPart α + 1 - s = d → 1 ≤ s →
      ∀ r : Fin α.length,
        (s ≤ (α[r.val]).val ↔ s ≤ (β[r.val]'(hperm.length_eq ▸ r.isLt)).val) ∧
        (s ≤ (α[r.val]).val →
          (α[r.val]).val = (β[r.val]'(hperm.length_eq ▸ r.isLt)).val ∧
          ∀ (k : ℕ) (hk : k < (α[r.val]).val), (T ⟨r, ⟨k, hk⟩⟩).val = r.val) := by
  intro d; induction d with
  | zero =>
    intro s hs _ r; have hrβ : r.val < β.length := hperm.length_eq ▸ r.isLt
    have hα_lt : (α[r.val]).val < s := by have := getElem_le_maxPart α r.val r.isLt; omega
    have hβ_lt : (β[r.val]'hrβ).val < s := by
      have := mem_le_maxPart (hperm.mem_iff.mpr (List.getElem_mem hrβ)); omega
    exact ⟨⟨fun h ↦ absurd h (not_le_of_gt hα_lt), fun h ↦ absurd h (not_le_of_gt hβ_lt)⟩,
      fun h ↦ absurd h (not_le_of_gt hα_lt)⟩
  | succ d ih =>
    intro s hs hs1 r
    have ih_succ := ih (s + 1) (by omega) (by omega)
    have hcol0 := colZero_val_eq_of_length_eq T hperm.length_eq
    have hbeta_eq_s : ∀ i : Fin α.length, (β[i.val]'(hperm.length_eq ▸ i.isLt)).val = s →
        (α[i.val]).val = s ∧
          ∀ (k : ℕ) (hk : k < (α[i.val]).val), (T ⟨i, ⟨k, hk⟩⟩).val = i.val := by
      intro i hβs
      let i' : Fin β.length := ⟨i.val, hperm.length_eq ▸ i.isLt⟩
      let Ci : Finset (CompCell α) := Finset.univ.filter fun c : CompCell α ↦ T c = i'
      have hCi_card : Ci.card = s := by rw [T.weight_eq i', hβs]
      have hCi_col_lt : ∀ c ∈ Ci, c.2.val < s := by
        intro c hc; by_contra hnot
        have hsc : s + 1 ≤ (α[c.1.val]).val := by have := c.2.isLt; omega
        have hci : c.1 = i := Fin.ext (((ih_succ c.1).2 hsc |>.2 c.2.val c.2.isLt).symm.trans
          (congrArg Fin.val (Finset.mem_filter.mp hc).2))
        have hsc' : s + 1 ≤ (α[i.val]).val := by cases hci; exact hsc
        have hβi := ((ih_succ i).2 hsc').1; rw [hβs] at hβi; omega
      have hcol_has_i : ∀ k < s, ∃ (j : Fin α.length) (hk : k < (α[j.val]).val),
          (T ⟨j, ⟨k, hk⟩⟩).val = i.val := by
        by_contra hmiss; push Not at hmiss; rcases hmiss with ⟨k₀, hk₀, hnone⟩
        have hcard_le : Ci.card ≤ ((Finset.range s).erase k₀).card :=
          Finset.card_le_card_of_injOn (fun c : CompCell α ↦ c.2.val)
            (fun c hc ↦ Finset.mem_erase.mpr ⟨fun hck ↦ by
              have hce : (⟨c.1, ⟨k₀, hck ▸ c.2.isLt⟩⟩ : CompCell α) = c :=
                compCell_ext rfl hck.symm
              exact hnone c.1 (hck ▸ c.2.isLt)
                (by rw [hce]; exact congrArg Fin.val (Finset.mem_filter.mp hc).2),
              Finset.mem_range.mpr (hCi_col_lt c hc)⟩)
            fun c₁ hc₁ c₂ hc₂ hcol ↦ by
              have hcol' : c₁.2.val = c₂.2.val := hcol
              have hk₂ : c₁.2.val < (α[c₂.1.val]).val := hcol' ▸ c₂.2.isLt
              have hc₂' : (⟨c₂.1, ⟨c₁.2.val, hk₂⟩⟩ : CompCell α) = c₂ := compCell_ext rfl hcol'
              have hT12 : T ⟨c₁.1, ⟨c₁.2.val, c₁.2.isLt⟩⟩ = T ⟨c₂.1, ⟨c₁.2.val, hk₂⟩⟩ := by
                rw [hc₂']
                exact (Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm
              exact compCell_ext (congrArg Subtype.val
                (T.col_injective c₁.2.val (a₁ := ⟨c₁.1, c₁.2.isLt⟩) (a₂ := ⟨c₂.1, hk₂⟩) hT12))
                hcol'
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk₀), Finset.card_range, hCi_card]
          at hcard_le; omega
      have hall_i : ∀ k < s, ∃ hk : k < (α[i.val]).val, (T ⟨i, ⟨k, hk⟩⟩).val = i.val := by
        by_contra hbad; push Not at hbad
        let B := (Finset.range s).filter fun k ↦
          ¬ ∃ hk : k < (α[i.val]).val, (T ⟨i, ⟨k, hk⟩⟩).val = i.val
        have hBne : B.Nonempty := by
          rcases hbad with ⟨k, hk, hnk⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, fun ⟨h1, h2⟩ ↦ hnk h1 h2⟩⟩
        let k := B.min' hBne; have hk_mem := Finset.min'_mem B hBne
        have hks : k < s := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
        have hk_not := (Finset.mem_filter.mp hk_mem).2
        have hk_pos : 1 ≤ k := by
          by_contra hk0; have hk0' : B.min' hBne = 0 := by omega
          rw [hk0'] at hk_not; exact hk_not ⟨(α[i.val]).pos, hcol0 i⟩
        obtain ⟨hkprev, hTprev⟩ : ∃ hk : k - 1 < (α[i.val]).val,
            (T ⟨i, ⟨k - 1, hk⟩⟩).val = i.val := by
          by_contra hcontra
          have := Finset.min'_le B (k - 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcontra⟩); omega
        obtain ⟨j, hjk, hTj⟩ := hcol_has_i k hks
        have hji : j ≠ i := fun heq ↦ by subst heq; exact hk_not ⟨hjk, hTj⟩
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hrow : (T ⟨j, ⟨k, hjk⟩⟩).val ≤ (T ⟨j, ⟨0, (α[j.val]).pos⟩⟩).val :=
            T.row_antitone j ⟨0, (α[j.val]).pos⟩ ⟨k, hjk⟩ (Nat.zero_le k)
          rw [hTj, hcol0 j] at hrow; have : j.val < i.val := hlt; omega
        · have hpj : paddedEntry (⇑T) j.val k = i.val + 1 := by
            rw [paddedEntry_of_lt (⇑T) j.isLt hjk, hTj]
          have hpi_le : paddedEntry (⇑T) i.val k ≤ i.val + 1 := by
            by_cases hki : k < (α[i.val]).val
            · rw [paddedEntry_of_lt (⇑T) i.isLt hki]
              have hrow : (T ⟨⟨i.val, i.isLt⟩, ⟨k, hki⟩⟩).val ≤
                  (T ⟨⟨i.val, i.isLt⟩, ⟨k - 1, hkprev⟩⟩).val :=
                T.row_antitone ⟨i.val, i.isLt⟩ ⟨k - 1, hkprev⟩ ⟨k, hki⟩ (Nat.sub_le k 1)
              have hTprev' : (T ⟨⟨i.val, i.isLt⟩, ⟨k - 1, hkprev⟩⟩).val = i.val := hTprev
              omega
            · rw [paddedEntry_of_part_le (⇑T) i.isLt (Nat.le_of_not_lt hki)]; exact Nat.zero_le _
          have hpi_prev : paddedEntry (⇑T) i.val (k - 1) = i.val + 1 := by
            rw [paddedEntry_of_lt (⇑T) i.isLt hkprev, hTprev]
          have htriple := paddedEntry_triple_gt T hgt hk_pos
            (by rw [hpj]; exact Nat.succ_ne_zero _) (by omega)
          omega
      have hs_le_α : s ≤ (α[i.val]).val := by
        obtain ⟨hk, _⟩ := hall_i (s - 1) (Nat.sub_lt hs1 Nat.zero_lt_one); omega
      have hα_eq_s : (α[i.val]).val = s := by
        by_contra hne; have hβi := ((ih_succ i).2 (by omega)).1; omega
      exact ⟨hα_eq_s, fun k hk ↦ (hall_i k (hα_eq_s ▸ hk)).2⟩
    let As : Finset (Fin α.length) := Finset.univ.filter fun j : Fin α.length ↦ (α[j.val]).val = s
    let Bs : Finset (Fin α.length) :=
      Finset.univ.filter fun j : Fin α.length ↦ (β[j.val]'(hperm.length_eq ▸ j.isLt)).val = s
    have hcard_As : As.card = α.countP fun x : ℕ+ ↦ decide (x.val = s) := by
      rw [countP_eq_card_fin]; exact congrArg Finset.card (Finset.ext fun j ↦ by simp [As])
    have hcard_Bs : Bs.card = β.countP fun x : ℕ+ ↦ decide (x.val = s) := by
      rw [countP_eq_card_fin]
      refine Finset.card_bij (fun j _ ↦ (⟨j.val, hperm.length_eq ▸ j.isLt⟩ : Fin β.length))
        (fun j hj ↦ by simpa [Bs] using Finset.mem_filter.mp hj)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin β.length → ℕ) h))
        (fun j' hj' ↦ ⟨⟨j'.val, hperm.length_eq.symm ▸ j'.isLt⟩,
          by simpa [Bs] using Finset.mem_filter.mp hj', Fin.ext rfl⟩)
    have hAs_eq_Bs : Bs = As := Finset.eq_of_subset_of_card_le
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, (hbeta_eq_s j (Finset.mem_filter.mp hj).2).1⟩)
      (by rw [hcard_As, hcard_Bs, hperm.countP_eq])
    have hα_iff_β : s ≤ (α[r.val]).val ↔ s ≤ (β[r.val]'(hperm.length_eq ▸ r.isLt)).val := by
      have hsucc := (ih_succ r).1
      have hr_eq : (α[r.val]).val = s ↔ (β[r.val]'(hperm.length_eq ▸ r.isLt)).val = s := by
        simpa [As, Bs] using (Finset.ext_iff.mp hAs_eq_Bs r).symm
      omega
    refine ⟨hα_iff_β, fun hrs ↦ ?_⟩
    by_cases hgt : s + 1 ≤ (α[r.val]).val
    · exact (ih_succ r).2 hgt
    · have hβ_eq : (β[r.val]'(hperm.length_eq ▸ r.isLt)).val = s :=
        (Finset.mem_filter.mp ((Finset.ext_iff.mp hAs_eq_Bs r).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩))).2
      rw [hβ_eq]; exact hbeta_eq_s r hβ_eq

/-- **Same-shape-multiset rigidity**: if $T \in \mathrm{CT}(\alpha, \beta)$ and $\alpha$ is a
permutation of $\beta$, then $\alpha = \beta$ and $T$ fills every cell $(i, k)$ with $i$. -/
theorem eq_of_perm {α β : List ℕ+} (T : CompTableau α β) (hperm : α.Perm β) :
    α = β ∧ ∀ c : CompCell α, (T c).val = c.1.val := by
  have hrig := rigidity_aux T hperm (maxPart α) 1 (by omega) le_rfl
  refine ⟨List.ext_getElem hperm.length_eq fun i hi₁ _ ↦
    PNat.eq ((hrig ⟨i, hi₁⟩).2 (α[i]).pos).1, fun c ↦
    ((hrig c.1).2 (α[c.1.val]).pos).2 c.2.val c.2.isLt⟩

private def idTableau (α : List ℕ+) : CompTableau α α where
  toFun c := c.1
  row_antitone _ _ _ _ := le_rfl
  colZero_strictMono _ _ h := h
  triple_gt i j hij k _ _ hne _ := by
    rcases (paddedEntry_ne_zero_iff (fun c : CompCell α ↦ c.1)).mp hne with ⟨hj, hk⟩
    rw [paddedEntry_of_lt (fun c : CompCell α ↦ c.1) hj hk]
    by_cases hkm : k - 1 < (α[i.val]).val
    · rw [paddedEntry_of_lt (fun c : CompCell α ↦ c.1) i.isLt hkm]; exact Nat.succ_lt_succ hij
    · rw [paddedEntry_of_part_le (fun c : CompCell α ↦ c.1) i.isLt (Nat.le_of_not_lt hkm)]
      exact Nat.succ_pos _
  weight_eq r := by
    have hcard : (Finset.univ.filter fun c : CompCell α ↦ c.1 = r).card =
        Fintype.card (Fin (α[r.val]).val) := by
      refine Finset.card_bij (fun c hc ↦ ⟨c.2.val, (Finset.mem_filter.mp hc).2 ▸ c.2.isLt⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun c₁ hc₁ c₂ hc₂ heq ↦ compCell_ext
          ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm)
          (congrArg Fin.val heq))
        (fun k _ ↦ ⟨⟨r, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    simpa [Fintype.card_fin] using hcard

end CompTableau

/-- On the diagonal, $K_{\alpha, \alpha} = 1$ for every strong composition $\alpha$. -/
@[simp] theorem quasiKostka_self (α : List ℕ+) : quasiKostka α α = 1 := by
  rw [quasiKostka_def]
  let _ : Unique (CompTableau α α) :=
    { default := CompTableau.idTableau α
      uniq := fun T ↦ CompTableau.ext_apply fun c ↦ Fin.ext <|
        (CompTableau.eq_of_perm T (List.Perm.refl α)).2 c }
  exact Fintype.card_unique

/-- If $\beta$ is a nontrivial permutation of $\alpha$, then $K_{\alpha, \beta} = 0$. -/
theorem quasiKostka_eq_zero_of_perm_ne {α β : List ℕ+} (hperm : α.Perm β) (hne : α ≠ β) :
    quasiKostka α β = 0 := by
  rw [quasiKostka_def, Fintype.card_eq_zero_iff]
  exact ⟨fun T ↦ hne (CompTableau.eq_of_perm T hperm).1⟩

/-- **Upper unitriangularity vanishing**: if $\beta \succ \alpha$ in `CompSortLexGt`, then
$K_{\alpha, \beta} = 0$. -/
theorem quasiKostka_eq_zero_of_compSortLexGt {α β : List ℕ+} (h : CompSortLexGt β α) :
    quasiKostka α β = 0 := by
  rw [compSortLexGt_iff] at h
  rcases h with hlex | ⟨hsort, hlex_αβ⟩
  · rw [quasiKostka_def, Fintype.card_eq_zero_iff]
    exact ⟨fun T ↦ T.sortDescList_le_lex hlex⟩
  · have hperm : α.Perm β := sortDescList_eq_iff_perm.mp hsort.symm
    have hne : α ≠ β := fun heq ↦ by subst heq; exact asymm hlex_αβ hlex_αβ
    exact quasiKostka_eq_zero_of_perm_ne hperm hne

/-- The total linear key embedding strong compositions into `(List ℕ ×ₗ List ℕ+)ᵒᵈ` such that
`compSortKey β < compSortKey α ↔ CompSortLexGt β α`. -/
def compSortKey (α : List ℕ+) : (List ℕ ×ₗ List ℕ+)ᵒᵈ :=
  OrderDual.toDual (toLex (sortDescList α, α))

/-- Definitional expansion of `NSym.compSortKey`. -/
theorem compSortKey_def (α : List ℕ+) :
    compSortKey α = OrderDual.toDual (toLex (sortDescList α, α)) := by
  unfold compSortKey; rfl

/-- `compSortKey` is injective on strong compositions. -/
theorem compSortKey_injective : Function.Injective compSortKey := by
  intro α β h
  rw [compSortKey_def, compSortKey_def] at h
  exact congrArg Prod.snd (congrArg ofLex (OrderDual.ofDual.injective h))

/-- `compSortKey` realizes `CompSortLexGt` as a strict linear order. -/
theorem compSortKey_lt_iff {α β : List ℕ+} :
    compSortKey α < compSortKey β ↔ CompSortLexGt α β := by
  rw [compSortKey_def, compSortKey_def, OrderDual.toDual_lt_toDual, Prod.Lex.toLex_lt_toLex,
    compSortLexGt_iff]
  have h1 : (sortDescList β < sortDescList α) ↔
      List.Lex (· < ·) (sortDescList β) (sortDescList α) := List.lt_iff_lex_lt _ _
  have h2 : (β < α) ↔ List.Lex (· < ·) β α := List.lt_iff_lex_lt _ _
  rw [h1, h2, eq_comm (a := sortDescList β)]

section QuasiSchurBasis

variable {R : Type*} [CommRing R]

variable (R) in
/-- The weight-$n$ quasi-Schur-to-monomial transition matrix
$Q^{(n)}_{\alpha, \beta} = K_{\alpha, \beta}$ indexed by strong compositions of weight $n$. -/
noncomputable def quasiSchurTransitionMatrix (n : ℕ) :
    Matrix {α : List ℕ+ // α ∈ compsOfWeight n} {α : List ℕ+ // α ∈ compsOfWeight n} R :=
  Matrix.of fun α β ↦ (quasiKostka α.1 β.1 : R)

/-- Definitional entry formula for `NSym.quasiSchurTransitionMatrix`. -/
theorem quasiSchurTransitionMatrix_apply (n : ℕ)
    (α β : {γ : List ℕ+ // γ ∈ compsOfWeight n}) :
    quasiSchurTransitionMatrix R n α β = (quasiKostka α.1 β.1 : R) := by
  unfold quasiSchurTransitionMatrix; rfl

/-- On the diagonal, every entry of `NSym.quasiSchurTransitionMatrix R n` equals $1$. -/
@[simp] theorem quasiSchurTransitionMatrix_apply_self (n : ℕ)
    (α : {γ : List ℕ+ // γ ∈ compsOfWeight n}) :
    quasiSchurTransitionMatrix R n α α = 1 := by
  rw [quasiSchurTransitionMatrix_apply, quasiKostka_self, Nat.cast_one]

/-- Under the linear order induced by `compSortKey`, `NSym.quasiSchurTransitionMatrix R n` is
upper triangular. -/
theorem blockTriangular_quasiSchurTransitionMatrix (n : ℕ) :
    (quasiSchurTransitionMatrix R n).BlockTriangular fun α ↦ compSortKey α.1 := by
  intro α β hlt
  rw [quasiSchurTransitionMatrix_apply,
    quasiKostka_eq_zero_of_compSortLexGt (compSortKey_lt_iff.mp hlt), Nat.cast_zero]

/-- Determinant of the weight-$n$ quasi-Schur transition matrix is identically $1$ over every
commutative ring $R$. -/
@[simp] theorem det_quasiSchurTransitionMatrix (n : ℕ) :
    (quasiSchurTransitionMatrix R n).det = 1 := by
  have hbt := blockTriangular_quasiSchurTransitionMatrix (R := R) n
  rw [hbt.det, Finset.prod_image fun _ _ _ _ hxy ↦ Subtype.ext (compSortKey_injective hxy)]
  refine Finset.prod_eq_one fun α _ ↦ ?_
  let _ : Unique {γ : {δ : List ℕ+ // δ ∈ compsOfWeight n} //
      compSortKey γ.1 = compSortKey α.1} :=
    ⟨⟨⟨α, rfl⟩⟩, fun γ ↦ Subtype.ext (Subtype.ext (compSortKey_injective γ.2))⟩
  rw [Matrix.det_unique]
  exact quasiSchurTransitionMatrix_apply_self n α

/-- Over every commutative ring $R$, the determinant of `NSym.quasiSchurTransitionMatrix R n` is
a unit. -/
theorem isUnit_det_quasiSchurTransitionMatrix (n : ℕ) :
    IsUnit (quasiSchurTransitionMatrix R n).det := by
  rw [det_quasiSchurTransitionMatrix]; exact isUnit_one

private lemma inv_mul_quasiSchurTransitionMatrix (n : ℕ) :
    (quasiSchurTransitionMatrix R n)⁻¹ * quasiSchurTransitionMatrix R n = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_quasiSchurTransitionMatrix (R := R) n)

private lemma quasiSchurTransitionMatrix_mul_inv (n : ℕ) :
    quasiSchurTransitionMatrix R n * (quasiSchurTransitionMatrix R n)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_quasiSchurTransitionMatrix (R := R) n)

/-- **Monomial-to-quasi-Schur expansion**: every monomial quasisymmetric function $M_\alpha$ is
an $R$-linear combination of quasi-Schur functions $\mathcal{S}_\beta$ of weight $|\alpha|$ via
the inverse of `NSym.quasiSchurTransitionMatrix`. -/
theorem monomialQSym_eq_sum_quasiSchur (α : List ℕ+) :
    (monomialQSym α : QSym R) =
      ∑ β : {γ : List ℕ+ // γ ∈ compsOfWeight (compWeight α)},
        (quasiSchurTransitionMatrix R (compWeight α))⁻¹
          ⟨α, mem_compsOfWeight_iff.mpr rfl⟩ β • (quasiSchur β.1 : QSym R) := by
  let n := compWeight α
  let α' : {γ : List ℕ+ // γ ∈ compsOfWeight n} := ⟨α, mem_compsOfWeight_iff.mpr rfl⟩
  have hS : ∀ β : {γ : List ℕ+ // γ ∈ compsOfWeight n},
      (quasiSchur β.1 : QSym R) =
        ∑ γ : {δ : List ℕ+ // δ ∈ compsOfWeight n},
          quasiSchurTransitionMatrix R n β γ • (monomialQSym γ.1 : QSym R) := by
    intro β
    rw [quasiSchur_def, mem_compsOfWeight_iff.mp β.2, ← Finset.sum_attach (compsOfWeight n)
      (fun γ ↦ (quasiKostka β.1 γ : R) • (monomialQSym γ : QSym R))]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [quasiSchurTransitionMatrix_apply]
  have hRHS :
      ∑ β : {γ : List ℕ+ // γ ∈ compsOfWeight n},
        (quasiSchurTransitionMatrix R n)⁻¹ α' β • (quasiSchur β.1 : QSym R) =
      ∑ γ : {δ : List ℕ+ // δ ∈ compsOfWeight n},
        ((quasiSchurTransitionMatrix R n)⁻¹ * quasiSchurTransitionMatrix R n) α' γ •
          (monomialQSym γ.1 : QSym R) := by
    simp_rw [hS, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
  change (monomialQSym α : QSym R) =
    ∑ β : {γ : List ℕ+ // γ ∈ compsOfWeight n},
      (quasiSchurTransitionMatrix R n)⁻¹ α' β • (quasiSchur β.1 : QSym R)
  rw [hRHS, inv_mul_quasiSchurTransitionMatrix (R := R) n]
  symm
  rw [Finset.sum_eq_single α']
  · simp [α']
  · intro γ _ hne; rw [Matrix.one_apply_ne hne.symm, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ α') h

/-- The quasi-Schur functions $\{\mathcal{S}_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$
are $R$-linearly independent in `QSym R`. -/
theorem linearIndependent_quasiSchur : LinearIndependent R (quasiSchur (R := R)) := by
  rw [linearIndependent_iff]; intro c hc; ext α
  let n := compWeight α
  let v : {γ : List ℕ+ // γ ∈ compsOfWeight n} → R := fun γ ↦ c γ.1
  have hvec : Matrix.vecMul v (quasiSchurTransitionMatrix R n) = 0 := by
    ext γ; rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hcoeff : coeffM γ.1 (Finsupp.linearCombination R (quasiSchur (R := R)) c) = 0 := by
      rw [hc, map_zero]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hcoeff
    simp_rw [map_smul, smul_eq_mul, coeffM_quasiSchur] at hcoeff
    rw [← hcoeff]
    have h1 : ∑ β ∈ c.support, c β * (quasiKostka β γ.1 : R) =
        ∑ β ∈ c.support ∪ compsOfWeight n, c β * (quasiKostka β γ.1 : R) :=
      Finset.sum_subset Finset.subset_union_left fun β _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
    have h2 : ∑ β ∈ compsOfWeight n, c β * (quasiKostka β γ.1 : R) =
        ∑ β ∈ c.support ∪ compsOfWeight n, c β * (quasiKostka β γ.1 : R) :=
      Finset.sum_subset Finset.subset_union_right fun β _ hnot ↦ by
        have hne : compWeight β ≠ compWeight γ.1 := by
          rw [mem_compsOfWeight_iff.mp γ.2]; exact fun hw ↦ hnot (mem_compsOfWeight_iff.mpr hw)
        rw [quasiKostka_eq_zero_of_compWeight_ne hne, Nat.cast_zero, mul_zero]
    rw [h1, ← h2, ← Finset.sum_attach (compsOfWeight n)
      (fun β ↦ c β * (quasiKostka β γ.1 : R))]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [quasiSchurTransitionMatrix_apply]
  have hmul := congrArg (fun w ↦ Matrix.vecMul w (quasiSchurTransitionMatrix R n)⁻¹) hvec
  rw [Matrix.vecMul_vecMul, quasiSchurTransitionMatrix_mul_inv (R := R) n, Matrix.vecMul_one,
    Matrix.zero_vecMul] at hmul
  exact congrFun hmul ⟨α, mem_compsOfWeight_iff.mpr rfl⟩

/-- The quasi-Schur functions $\{\mathcal{S}_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$
span `QSym R` as an $R$-module. -/
theorem span_quasiSchur : Submodule.span R (Set.range (quasiSchur (R := R))) = ⊤ := by
  rw [eq_top_iff, ← span_monomialQSym (R := R), Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  rw [SetLike.mem_coe, monomialQSym_eq_sum_quasiSchur]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β.1, rfl⟩)

variable (R) in
/-- The quasisymmetric Schur $R$-module basis
$\{\mathcal{S}_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$ of `QSym R`. -/
noncomputable def basisQuasiSchur : Module.Basis (List ℕ+) R (QSym R) :=
  Module.Basis.mk (linearIndependent_quasiSchur (R := R))
    (le_of_eq (span_quasiSchur (R := R)).symm)

@[simp] theorem basisQuasiSchur_apply (α : List ℕ+) :
    basisQuasiSchur R α = quasiSchur α := by
  unfold basisQuasiSchur; rw [Module.Basis.coe_mk]

end QuasiSchurBasis

/-! ### Explicit Hook and Column Evaluations and Examples -/

private lemma compWeight_replicate_one (n : ℕ) : compWeight (List.replicate n (1 : ℕ+)) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, compWeight_cons, ih]; exact Nat.add_comm 1 n

private lemma eq_replicate_one_of_compWeight_eq_length {β : List ℕ+}
    (h : compWeight β = β.length) : β = List.replicate β.length (1 : ℕ+) := by
  induction β with
  | nil => simp
  | cons a t ih =>
    rw [compWeight_cons, List.length_cons] at h
    have ha1 : 1 ≤ (a : ℕ) := a.pos
    have htle : t.length ≤ compWeight t := length_le_compWeight t
    have ha : a = 1 := PNat.eq (show (a : ℕ) = 1 by omega)
    conv_lhs => rw [ha, ih (by omega)]
    rw [List.length_cons, List.replicate_succ]

/-- On a single column $(1^n)$, the only composition tableau has shape and weight $(1^n)$:
$K_{(1^n), \beta} = \delta_{\beta, (1^n)}$. -/
theorem quasiKostka_replicate_one (n : ℕ) (β : List ℕ+) :
    quasiKostka (List.replicate n (1 : ℕ+)) β = if β = List.replicate n 1 then 1 else 0 := by
  by_cases hβ : β = List.replicate n 1
  · subst hβ; simp
  · rw [ite_eq_right hβ, quasiKostka_def, Fintype.card_eq_zero_iff]
    refine ⟨fun T ↦ hβ ?_⟩
    have hw : compWeight β = n := by rw [← T.compWeight_eq, compWeight_replicate_one]
    have hle1 : β.length ≤ n := hw ▸ length_le_compWeight β
    have hle2 : n ≤ β.length := by simpa using CompTableau.length_le T
    have hlen : β.length = n := le_antisymm hle1 hle2
    rw [← hlen] at hw ⊢; exact eq_replicate_one_of_compWeight_eq_length hw

/-- For a single column, $\mathcal{S}_{(1^n)} = M_{(1^n)}$. -/
theorem quasiSchur_replicate_one {R : Type*} [Semiring R] (n : ℕ) :
    (quasiSchur (List.replicate n (1 : ℕ+)) : QSym R) = monomialQSym (List.replicate n 1) := by
  apply ext_coeffM; intro β
  rw [coeffM_quasiSchur, coeffM_monomialQSym, quasiKostka_replicate_one]
  by_cases h1 : β = List.replicate n 1
  · subst h1; simp
  · simp [h1, Ne.symm h1]

private lemma hookTwo_cell_cases {m : ℕ} (c : CompCell ((2 : ℕ+) :: List.replicate m 1)) :
    (c.1.val = 0 ∧ c.2.val = 0) ∨ (c.1.val = 0 ∧ c.2.val = 1) ∨
      (0 < c.1.val ∧ c.2.val = 0) := by
  by_cases hc0 : c.1.val = 0
  · have hlt := c.2.isLt; have hα0 : (((2 : ℕ+) :: List.replicate m 1)[c.1.val]).val = 2 := by
      simp [hc0]
    rcases (by omega : c.2.val = 0 ∨ c.2.val = 1) with hc2 | hc2
    · exact Or.inl ⟨hc0, hc2⟩
    · exact Or.inr (Or.inl ⟨hc0, hc2⟩)
  · rcases Nat.exists_eq_succ_of_ne_zero hc0 with ⟨j', hj'⟩
    have hlt := c.2.isLt; have hαj : (((2 : ℕ+) :: List.replicate m 1)[c.1.val]).val = 1 := by
      simp [hj']
    exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero hc0, by omega⟩)

private def hookTwoTableau (m : ℕ) :
    CompTableau ((2 : ℕ+) :: List.replicate m 1) (List.replicate (m + 2) 1) where
  toFun c :=
    if c.1.val = 0 then if c.2.val = 1 then ⟨0, Nat.zero_lt_succ _⟩ else ⟨1, by simp⟩
    else ⟨c.1.val + 1, by
      have := c.1.isLt; simp only [List.length_cons, List.length_replicate] at this ⊢; omega⟩
  row_antitone i k₁ k₂ hk := by
    by_cases hi0 : i.val = 0
    · have hα0 : (((2 : ℕ+) :: List.replicate m 1)[i.val]).val = 2 := by simp [hi0]
      have hk₁ := k₁.isLt; have hk₂ := k₂.isLt; simp only [hi0, ↓reduceIte]
      rcases (by omega : k₁.val = 0 ∨ k₁.val = 1) with h1 | h1 <;>
        rcases (by omega : k₂.val = 0 ∨ k₂.val = 1) with h2 | h2 <;> simp [h1, h2]
      have : k₁.val ≤ k₂.val := hk; omega
    · simp [hi0]
  colZero_strictMono i₁ i₂ h := by
    have hlt : i₁.val < i₂.val := h
    by_cases hi₁ : i₁.val = 0
    · simp only [hi₁, ↓reduceIte, show i₂.val ≠ 0 by omega]; exact Fin.mk_lt_mk.mpr (by omega)
    · simp only [hi₁, ↓reduceIte, show i₂.val ≠ 0 by omega]
      exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hlt 1)
  triple_gt i j hij k _ _ hne _ := by
    exfalso; rcases (paddedEntry_ne_zero_iff _).mp hne with ⟨_, hkj⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by have : i.val < j.val := hij; omega : j.val ≠ 0)
      with ⟨j', hj'⟩
    have hαj : (((2 : ℕ+) :: List.replicate m 1)[j.val]).val = 1 := by simp [hj']
    omega
  weight_eq r := by
    have hrval : ((List.replicate (m + 2) (1 : ℕ+))[r.val]).val = 1 := by simp
    rw [hrval, Finset.card_eq_one]
    by_cases hr0 : r.val = 0
    · refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, ⟨1, by simp⟩⟩,
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.ext (by simp [hr0])⟩, fun c hc ↦ ?_⟩⟩
      have hce := congrArg Fin.val (Finset.mem_filter.mp hc).2
      rcases hookTwo_cell_cases c with ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩
      · simp [hc0, hc2, hr0] at hce
      · exact compCell_ext (Fin.ext hc0) hc2
      · simp [Nat.ne_of_gt hc0, hr0] at hce
    · by_cases hr1 : r.val = 1
      · refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, by simp⟩⟩,
          Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.ext (by simp [hr1])⟩, fun c hc ↦ ?_⟩⟩
        have hce := congrArg Fin.val (Finset.mem_filter.mp hc).2
        rcases hookTwo_cell_cases c with ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩
        · exact compCell_ext (Fin.ext hc0) hc2
        · simp [hc0, hc2, hr1] at hce
        · simp [Nat.ne_of_gt hc0, hr1] at hce
      · have hrsub : r.val - 1 < ((2 : ℕ+) :: List.replicate m 1).length := by
          have := r.isLt; simp only [List.length_cons, List.length_replicate] at this ⊢; omega
        have hc0 : 0 < (((2 : ℕ+) :: List.replicate m 1)[r.val - 1]).val := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : r.val - 1 ≠ 0) with ⟨j', hj'⟩
          simp [hj']
        refine ⟨⟨⟨r.val - 1, hrsub⟩, ⟨0, hc0⟩⟩,
          Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.ext (by simp [show r.val - 1 ≠ 0 by omega]; omega)⟩,
            fun c hc ↦ ?_⟩⟩
        have hce := congrArg Fin.val (Finset.mem_filter.mp hc).2
        rcases hookTwo_cell_cases c with ⟨hc0', hc2⟩ | ⟨hc0', hc2⟩ | ⟨hc0', hc2⟩
        · simp [hc0', hc2] at hce; omega
        · simp [hc0', hc2] at hce; omega
        · have : c.1.val + 1 = r.val := by simpa [Nat.ne_of_gt hc0'] using hce
          exact compCell_ext (Fin.ext (by dsimp; omega)) hc2

private lemma hookTwo_unique (m : ℕ)
    (T : CompTableau ((2 : ℕ+) :: List.replicate m 1) (List.replicate (m + 2) 1)) :
    T = hookTwoTableau m := by
  let α : List ℕ+ := (2 : ℕ+) :: List.replicate m 1
  let β : List ℕ+ := List.replicate (m + 2) 1
  have hαlen : α.length = m + 1 := by simp [α]
  have hβlen : β.length = m + 2 := List.length_replicate
  have hinj : Function.Injective (⇑T) := ((Fintype.bijective_iff_surjective_and_card (⇑T)).mpr
    ⟨fun r ↦ by
      have hc : (Finset.univ.filter fun c ↦ T c = r).card = 1 := by rw [T.weight_eq r]; simp
      obtain ⟨c, hcf⟩ := Finset.card_pos.mp (hc ▸ Nat.zero_lt_one)
      exact ⟨c, (Finset.mem_filter.mp hcf).2⟩,
      by rw [card_compCell, Fintype.card_fin, hβlen, compWeight_cons, compWeight_replicate_one]
         change 2 + m = m + 2; omega⟩).1
  let c01 : CompCell α := ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨1, by simp [α]⟩⟩
  let c00 : CompCell α := ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, (α[0]).pos⟩⟩
  have h01_lt_00 : (T c01).val < (T c00).val := lt_of_le_of_ne
    (T.row_antitone ⟨0, Nat.zero_lt_succ _⟩ ⟨0, (α[0]).pos⟩ c01.2 (Nat.zero_le 1))
    (fun heq ↦ by
      have h2 := congrArg (fun c : CompCell α ↦ c.2.val) (hinj (Fin.ext heq))
      simp [c01, c00] at h2)
  let row : Fin (m + 1) → Fin α.length := Fin.cast hαlen.symm
  let col0 (i : Fin α.length) : Fin β.length := T ⟨i, ⟨0, (α[i.val]).pos⟩⟩
  have hmono : StrictMono fun i : Fin (m + 1) ↦ col0 (row i) :=
    fun i₁ i₂ hi ↦ T.colZero_strictMono (row i₁) (row i₂) (Fin.mk_lt_mk.mpr hi)
  have hpos : ∀ i : Fin (m + 1), 1 ≤ (col0 (row i)).val := fun i ↦ by
    have hle : (col0 (row 0)).val ≤ (col0 (row i)).val := hmono.monotone (Fin.zero_le i)
    have h00 : T c00 = col0 (row 0) := congrArg T (compCell_ext (Fin.ext rfl) rfl)
    omega
  let f : Fin (m + 1) → Fin (m + 1) := fun i ↦
    ⟨(col0 (row i)).val - 1, by
      have hlt : (col0 (row i)).val < m + 2 := by rw [← hβlen]; exact (col0 (row i)).isLt
      have h1 := hpos i; omega⟩
  have hf_mono : StrictMono f := fun i₁ i₂ hi ↦ by
    have hltv : (col0 (row i₁)).val < (col0 (row i₂)).val := hmono hi
    have h1 := hpos i₁; exact Fin.mk_lt_mk.mpr (by omega)
  have hcol_val : ∀ i : Fin α.length, (col0 i).val = i.val + 1 := fun i ↦ by
    let i' : Fin (m + 1) := Fin.cast hαlen i
    have hfid := congrArg Fin.val (CompTableau.strictMono_fin_eq_id hf_mono i')
    have heq : (col0 (row i')).val = (col0 i).val :=
      congrArg (fun c ↦ (T c).val) (compCell_ext (Fin.ext rfl) rfl)
    have h1 := hpos i'; change (col0 (row i')).val - 1 = i.val at hfid; omega
  have h01_val : (T c01).val = 0 := by
    have h00_val : (T c00).val = 1 := hcol_val ⟨0, Nat.zero_lt_succ _⟩; omega
  apply CompTableau.ext_apply; intro c
  rcases hookTwo_cell_cases c with ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩
  · have hceq : c = c00 := compCell_ext (Fin.ext hc0) hc2
    rw [hceq]; refine Fin.ext ((hcol_val ⟨0, Nat.zero_lt_succ _⟩).trans ?_)
    dsimp [c00, hookTwoTableau]; simp
  · have hceq : c = c01 := compCell_ext (Fin.ext hc0) hc2
    rw [hceq]; refine Fin.ext (h01_val.trans ?_); dsimp [c01, hookTwoTableau]
  · have hceq : c = ⟨c.1, ⟨0, (α[c.1.val]).pos⟩⟩ := compCell_ext rfl hc2
    rw [hceq]; refine Fin.ext ((hcol_val c.1).trans ?_)
    dsimp [hookTwoTableau]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hc0)]

/-- Hook-column evaluation for $K_{(2, 1^m), \beta}$: the only nonvanishing coefficients are
$K_{(2, 1^m), (2, 1^m)} = 1$ and $K_{(2, 1^m), (1^{m+2})} = 1$. -/
theorem quasiKostka_two_cons_replicate_one (m : ℕ) (β : List ℕ+) :
    quasiKostka ((2 : ℕ+) :: List.replicate m 1) β =
      if β = (2 : ℕ+) :: List.replicate m 1 ∨ β = List.replicate (m + 2) 1 then 1 else 0 := by
  let α : List ℕ+ := (2 : ℕ+) :: List.replicate m 1
  by_cases h1 : β = α
  · subst h1; simp [α]
  · by_cases h2 : β = List.replicate (m + 2) 1
    · subst h2; rw [ite_eq_left (Or.inr rfl), quasiKostka_def]
      let _ : Unique (CompTableau α (List.replicate (m + 2) 1)) :=
        { default := hookTwoTableau m, uniq := hookTwo_unique m }
      exact Fintype.card_unique
    · rw [ite_eq_right (fun h ↦ h.elim h1 h2), quasiKostka_def, Fintype.card_eq_zero_iff]
      refine ⟨fun T ↦ ?_⟩
      have hw : compWeight β = m + 2 := by
        rw [← T.compWeight_eq, compWeight_cons, compWeight_replicate_one]
        change 2 + m = m + 2; omega
      have hle1 : m + 1 ≤ β.length := by simpa [α] using CompTableau.length_le T
      have hle2 : β.length ≤ m + 2 := hw ▸ length_le_compWeight β
      have hlen : β.length = m + 1 := by
        rcases Nat.lt_or_eq_of_le hle2 with _ | heq
        · omega
        · exfalso; apply h2; rw [← heq] at hw ⊢
          exact eq_replicate_one_of_compWeight_eq_length hw
      have hαlen : α.length = m + 1 := by simp [α]
      have hcol0 := CompTableau.colZero_val_eq_of_length_eq T (hαlen.trans hlen.symm)
      let c00 : CompCell α := ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, (α[0]).pos⟩⟩
      let c01 : CompCell α := ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨1, by simp [α]⟩⟩
      have h00_val : (T c00).val = 0 := hcol0 ⟨0, Nat.zero_lt_succ _⟩
      have h01_val : (T c01).val = 0 := by
        have hle : (T c01).val ≤ (T c00).val :=
          T.row_antitone ⟨0, Nat.zero_lt_succ _⟩ ⟨0, (α[0]).pos⟩ c01.2 (Nat.zero_le 1)
        omega
      apply h1; refine List.ext_getElem (by simp [α, hlen]) fun r hr₁ _ ↦ PNat.eq ?_
      rw [← T.weight_eq ⟨r, hr₁⟩]
      cases r with
      | zero =>
        have hfilt : (Finset.univ.filter fun c : CompCell α ↦ T c = ⟨0, hr₁⟩) = {c00, c01} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun hTc ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ Fin.ext h00_val)
            (fun h ↦ h ▸ Fin.ext h01_val)⟩
          have hTc_val : (T c).val = 0 := congrArg Fin.val hTc
          rcases hookTwo_cell_cases c with ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩
          · exact Or.inl (compCell_ext (Fin.ext hc0) hc2)
          · exact Or.inr (compCell_ext (Fin.ext hc0) hc2)
          · exfalso; have hceq : c = ⟨c.1, ⟨0, (α[c.1.val]).pos⟩⟩ := compCell_ext rfl hc2
            have := hcol0 c.1; rw [← hceq, hTc_val] at this; omega
        rw [hfilt, Finset.card_pair fun h ↦ by
          have := congrArg (fun c : CompCell α ↦ c.2.val) h; simp [c00, c01] at this]
        simp [α]
      | succ r' =>
        have hr'_lt : r' + 1 < α.length := by simpa [α, hlen] using hr₁
        let cr : CompCell α := ⟨⟨r' + 1, hr'_lt⟩, ⟨0, (α[r' + 1]).pos⟩⟩
        have hfilt : (Finset.univ.filter fun c : CompCell α ↦ T c = ⟨r' + 1, hr₁⟩) = {cr} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hTc ↦ ?_, fun h ↦ h ▸ Fin.ext (hcol0 ⟨r' + 1, hr'_lt⟩)⟩
          have hTc_val : (T c).val = r' + 1 := congrArg Fin.val hTc
          rcases hookTwo_cell_cases c with ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩
          · exfalso; have hceq : c = c00 := compCell_ext (Fin.ext hc0) hc2
            rw [hceq, h00_val] at hTc_val; omega
          · exfalso; have hceq : c = c01 := compCell_ext (Fin.ext hc0) hc2
            rw [hceq, h01_val] at hTc_val; omega
          · have hceq : c = ⟨c.1, ⟨0, (α[c.1.val]).pos⟩⟩ := compCell_ext rfl hc2
            have hcv : c.1.val = r' + 1 := by
              have := hcol0 c.1; rw [← hceq, hTc_val] at this; exact this.symm
            exact compCell_ext (Fin.ext hcv) hc2
        rw [hfilt, Finset.card_singleton]; simp [α]

/-- Explicit monomial expansion of $\mathcal{S}_{(2, 1^m)} = M_{(2, 1^m)} + M_{(1^{m+2})}$. -/
theorem quasiSchur_two_cons_replicate_one {R : Type*} [Semiring R] (m : ℕ) :
    (quasiSchur ((2 : ℕ+) :: List.replicate m 1) : QSym R) =
      monomialQSym ((2 : ℕ+) :: List.replicate m 1) +
        monomialQSym (List.replicate (m + 2) 1) := by
  apply ext_coeffM; intro β
  rw [coeffM_quasiSchur, map_add, coeffM_monomialQSym, coeffM_monomialQSym,
    quasiKostka_two_cons_replicate_one]
  have hne : ((2 : ℕ+) :: List.replicate m 1) ≠ List.replicate (m + 2) 1 := by
    intro h; have hhead := congrArg PNat.val (List.cons.inj h).1; norm_num at hhead
  by_cases h1 : β = (2 : ℕ+) :: List.replicate m 1
  · subst h1; simp [hne, hne.symm]
  · by_cases h2 : β = List.replicate (m + 2) 1
    · subst h2; simp [hne, hne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Concrete Kostka witness: $K_{(2, 1), (1, 1, 1)} = 1$. -/
theorem quasiKostka_two_one_one_one_one : quasiKostka [(2 : ℕ+), 1] [(1 : ℕ+), 1, 1] = 1 := by
  simpa using quasiKostka_two_cons_replicate_one 1 [(1 : ℕ+), 1, 1]

/-- Non-vacuity witness: over any nontrivial semiring $R$, the quasi-Schur function
$\mathcal{S}_{(2, 1)}$ differs from the monomial function $M_{(2, 1)}$. -/
theorem quasiSchur_two_one_ne_monomialQSym {R : Type*} [Semiring R] [Nontrivial R] :
    (quasiSchur [(2 : ℕ+), 1] : QSym R) ≠ monomialQSym [(2 : ℕ+), 1] := by
  intro heq
  have hcoeff := congrArg (coeffM [(1 : ℕ+), 1, 1]) heq
  have hqs : (quasiSchur [(2 : ℕ+), 1] : QSym R) =
      monomialQSym [(2 : ℕ+), 1] + monomialQSym [(1 : ℕ+), 1, 1] := by
    simpa using quasiSchur_two_cons_replicate_one (R := R) 1
  simp only [hqs, map_add, coeffM_monomialQSym] at hcoeff
  have hne : ([(2 : ℕ+), 1] : List ℕ+) ≠ [(1 : ℕ+), 1, 1] := by decide
  simp [hne] at hcoeff

end NSym
