module

public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy

/-!
# Box Complementation of Young Diagrams and Schur Contragredient Duality

Given a rectangular box $(n^m)$ of height $m$ and width $n$ (`YoungDiagram.rectangle m n`), the
**box complement** of a Young diagram $\mu$ inside $(n^m)$ is the Young diagram $\mu^c$ obtained
by removing the $180^\circ$-rotated copy of $\mu$ from $(n^m)$:
\[
  (i, j) \in \mu^c \iff i < m \;\land\; j < n \;\land\; (m - 1 - i, n - 1 - j) \notin \mu.
\]
On shapes fitting inside $(n^m)$ ($\mu \subseteq (n^m)$, equivalently $\mu'_0 \le m$ and
$\mu_0 \le n$), box complementation is an order-reversing involution reversing row and column
lengths ($(\mu^c)_i = n - \mu_{m - 1 - i}$, $(\mu^c)'_j = m - \mu'_{n - 1 - j}$) and intertwining
with transposition ($(\mu^c)' = (\mu')^c$ inside $(m^n)$).

At the level of bounded semistandard Young tableaux in the alphabet $\{0, \dots, m - 1\}$
(`TauCeti.BoundedSSYT m μ`), replacing each column by its sorted complement inside
$\{0, \dots, m - 1\}$ and reversing the left-to-right column order defines an explicit involutive
bijection `TauCeti.BoundedSSYT.boxComplementEquiv` from `BoundedSSYT m μ` to
`BoundedSSYT m (μ.boxComplement m n)` satisfying $\mathrm{wt}(T^c)_a + \mathrm{wt}(T)_a = n$ for
every letter $a \in \{0, \dots, m - 1\}$. Summing monomials over this bijection yields **Schur
contragredient duality**
\[
  s_{\mu^c}(x_0, \dots, x_{m-1})
  = (x_0 \cdots x_{m-1})^n \, s_\mu(x_0^{-1}, \dots, x_{m-1}^{-1})
\]
in cleared-denominator, inverse-pair, unit, semifield, polynomial-cofactor, and Kostka-coefficient
forms over every commutative semiring `R`.

## Main declarations

* `YoungDiagram.rectangle_transpose`, `YoungDiagram.colLen_rectangle_eq_ite`,
  `YoungDiagram.le_rectangle_iff`, `YoungDiagram.rectangle_zero_left`,
  `YoungDiagram.rectangle_zero_right`.
* `YoungDiagram.boxComplement`, `YoungDiagram.cells_boxComplement`,
  `YoungDiagram.mem_boxComplement`, `YoungDiagram.boxComplement_le_rectangle`,
  `YoungDiagram.rowLen_boxComplement`, `YoungDiagram.colLen_boxComplement`,
  `YoungDiagram.boxComplement_boxComplement`, `YoungDiagram.boxComplement_bot`,
  `YoungDiagram.boxComplement_rectangle`, `YoungDiagram.boxComplement_transpose`,
  `YoungDiagram.card_boxComplement`, `YoungDiagram.boxComplement_antitone`,
  `YoungDiagram.boxComplementEquiv`.
* `TauCeti.BoundedSSYT.colEntries`, `TauCeti.BoundedSSYT.boxComplementEquiv`,
  `TauCeti.BoundedSSYT.weight_boxComplementEquiv_add`,
  `TauCeti.BoundedSSYT.content_boxComplementEquiv_add`,
  `TauCeti.BoundedSSYT.card_boundedSSYT_boxComplement`.
* `TauCeti.aeval_diagramSchurPoly`,
  `TauCeti.aeval_diagramSchurPoly_boxComplement_of_mul_eq`,
  `TauCeti.aeval_diagramSchurPoly_boxComplement_of_mul_eq_one`,
  `TauCeti.aeval_diagramSchurPoly_boxComplement_units`,
  `TauCeti.eval_diagramSchurPoly_boxComplement_of_mul_eq_one`,
  `TauCeti.eval_diagramSchurPoly_boxComplement_units`,
  `TauCeti.aeval_diagramSchurPoly_boxComplement_inv`,
  `TauCeti.prod_X_pow_mul_bind₁_diagramSchurPoly`,
  `TauCeti.coeff_diagramSchurPoly_boxComplement`,
  `TauCeti.diagramSchurPoly_rectangle`,
  `TauCeti.exists_boxComplement_schur_duality_witness`.
-/

public section

namespace YoungDiagram

/-! ### Additional properties of rectangular Young diagrams -/

/-- Transposing the $m \times n$ rectangle yields the $n \times m$ rectangle. -/
@[simp, grind =] theorem rectangle_transpose (m n : ℕ) :
    (rectangle m n).transpose = rectangle n m := by
  ext ⟨i, j⟩; simp [and_comm]

/-- Column lengths of `rectangle m n` written directly as a conditional: `m` for `j < n` and `0`
for `n ≤ j`. -/
theorem colLen_rectangle_eq_ite (m n j : ℕ) :
    (rectangle m n).colLen j = if j < n then m else 0 := by
  rw [colLen_rectangle, detColProfile_def]

/-- A rectangle of height `0` is the empty Young diagram. -/
@[simp, grind =] theorem rectangle_zero_left (n : ℕ) : rectangle 0 n = ⊥ := by ext ⟨i, j⟩; simp

/-- A rectangle of width `0` is the empty Young diagram. -/
@[simp, grind =] theorem rectangle_zero_right (m : ℕ) : rectangle m 0 = ⊥ := by ext ⟨i, j⟩; simp

/-- A Young diagram fits inside `rectangle m n` if and only if it has at most `m` rows and at most
`n` columns. -/
theorem le_rectangle_iff {μ : YoungDiagram} {m n : ℕ} :
    μ ≤ rectangle m n ↔ μ.colLen 0 ≤ m ∧ μ.rowLen 0 ≤ n := by
  refine ⟨fun h ↦ ⟨(colLen_le_of_le h 0).trans (colLen_zero_rectangle_le m n), ?_⟩, ?_⟩
  · have hrow := rowLen_le_of_le h 0; rw [rowLen_rectangle] at hrow; split_ifs at hrow <;> omega
  · rintro ⟨hcol, hrow⟩ ⟨i, j⟩ hc
    exact mem_rectangle_iff.mpr
      ⟨(lt_colLen_zero_of_mem hc).trans_le hcol,
        ((mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i i.zero_le)).trans_le hrow⟩

/-! ### Box complementation of Young diagrams -/

/-- The **box complement** of a Young diagram `μ` inside the $m \times n$ rectangle `rectangle m n`,
consisting of all cells `(i, j)` with `i < m`, `j < n`, and `(m - 1 - i, n - 1 - j) ∉ μ`. -/
def boxComplement (m n : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range m ×ˢ Finset.range n).filter fun c ↦ (m - 1 - c.1, n - 1 - c.2) ∉ μ
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem
    simp only [Prod.le_def] at hle
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
    exact ⟨⟨lt_of_le_of_lt hle.1 hmem.1.1, lt_of_le_of_lt hle.2 hmem.1.2⟩,
      fun h ↦ hmem.2 (μ.up_left_mem (by omega) (by omega) h)⟩

/-- Explicit cell-set formula for `YoungDiagram.boxComplement`. -/
theorem cells_boxComplement (m n : ℕ) (μ : YoungDiagram) :
    (μ.boxComplement m n).cells =
      (Finset.range m ×ˢ Finset.range n).filter fun c ↦ (m - 1 - c.1, n - 1 - c.2) ∉ μ := (rfl)

/-- Membership in the box complement `μ.boxComplement m n`. -/
@[simp, grind =] theorem mem_boxComplement {m n : ℕ} {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ μ.boxComplement m n ↔ i < m ∧ j < n ∧ (m - 1 - i, n - 1 - j) ∉ μ := by
  simp [← mem_cells, cells_boxComplement, and_assoc]

/-- Every box complement inside the $m \times n$ box is contained in `rectangle m n`. -/
theorem boxComplement_le_rectangle (m n : ℕ) (μ : YoungDiagram) :
    μ.boxComplement m n ≤ rectangle m n := fun ⟨_, _⟩ h ↦
  let ⟨hi, hj, _⟩ := mem_boxComplement.mp h; mem_rectangle_iff.mpr ⟨hi, hj⟩

/-- Row lengths of `μ.boxComplement m n`: `n - μ.rowLen (m - 1 - i)` for `i < m`, and `0` for
`m ≤ i`. -/
theorem rowLen_boxComplement (m n : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (μ.boxComplement m n).rowLen i = if i < m then n - μ.rowLen (m - 1 - i) else 0 := by
  split_ifs with hi
  · refine le_antisymm ?_ (le_rowLen_of_forall_mem fun j hj ↦ ?_)
    · by_contra hgt
      have hmem : (i, n - μ.rowLen (m - 1 - i)) ∈ μ.boxComplement m n :=
        mem_iff_lt_rowLen.mpr (by omega)
      rw [mem_boxComplement, mem_iff_lt_rowLen] at hmem; omega
    · rw [mem_boxComplement, mem_iff_lt_rowLen]; omega
  · exact Nat.eq_zero_of_not_pos fun hpos ↦
      hi (mem_boxComplement.mp (mem_iff_lt_rowLen.mpr hpos)).1

/-- For `i < m`, row `i` of `μ.boxComplement m n` has length `n - μ.rowLen (m - 1 - i)`. -/
@[simp, grind =]
theorem rowLen_boxComplement_of_lt {m n : ℕ} {μ : YoungDiagram} {i : ℕ} (hi : i < m) :
    (μ.boxComplement m n).rowLen i = n - μ.rowLen (m - 1 - i) := by
  rw [rowLen_boxComplement, ite_eq_left hi]

/-- Rows at index `i ≥ m` of `μ.boxComplement m n` are empty. -/
@[simp, grind =]
theorem rowLen_boxComplement_of_le {m n : ℕ} {μ : YoungDiagram} {i : ℕ} (hi : m ≤ i) :
    (μ.boxComplement m n).rowLen i = 0 := by
  rw [rowLen_boxComplement, ite_eq_right (not_lt.mpr hi)]

/-- Transposition intertwines box complementation in `m × n` and `n × m`. -/
@[simp, grind =]
theorem boxComplement_transpose (m n : ℕ) (μ : YoungDiagram) :
    (μ.boxComplement m n).transpose = μ.transpose.boxComplement n m := by
  ext ⟨i, j⟩; simp only [mem_cells, mem_transpose, Prod.swap_prod_mk, mem_boxComplement]; tauto

/-- Column lengths of `μ.boxComplement m n`: `m - μ.colLen (n - 1 - j)` for `j < n`, and `0` for
`n ≤ j`. -/
theorem colLen_boxComplement (m n : ℕ) (μ : YoungDiagram) (j : ℕ) :
    (μ.boxComplement m n).colLen j = if j < n then m - μ.colLen (n - 1 - j) else 0 := by
  rw [← rowLen_transpose, boxComplement_transpose, rowLen_boxComplement]
  simp only [rowLen_transpose]

/-- For `j < n`, column `j` of `μ.boxComplement m n` has length `m - μ.colLen (n - 1 - j)`. -/
@[simp, grind =]
theorem colLen_boxComplement_of_lt {m n : ℕ} {μ : YoungDiagram} {j : ℕ} (hj : j < n) :
    (μ.boxComplement m n).colLen j = m - μ.colLen (n - 1 - j) := by
  rw [colLen_boxComplement, ite_eq_left hj]

/-- Columns at index `j ≥ n` of `μ.boxComplement m n` are empty. -/
@[simp, grind =]
theorem colLen_boxComplement_of_le {m n : ℕ} {μ : YoungDiagram} {j : ℕ} (hj : n ≤ j) :
    (μ.boxComplement m n).colLen j = 0 := by
  rw [colLen_boxComplement, ite_eq_right (not_lt.mpr hj)]

/-- Taking the box complement twice intersects `μ` with `rectangle m n`. -/
theorem boxComplement_boxComplement_eq_inf (m n : ℕ) (μ : YoungDiagram) :
    (μ.boxComplement m n).boxComplement m n = μ ⊓ rectangle m n := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_boxComplement, mem_inf, mem_rectangle_iff]
  refine ⟨fun ⟨hi, hj, hnot⟩ ↦ ⟨?_, hi, hj⟩, fun ⟨hmem, hi, hj⟩ ↦ ⟨hi, hj, fun ⟨_, _, h⟩ ↦ h ?_⟩⟩
  · by_contra hmem
    have h1 : m - 1 - (m - 1 - i) = i := by omega
    have h2 : n - 1 - (n - 1 - j) = j := by omega
    exact hnot ⟨by omega, by omega, by rwa [h1, h2]⟩
  · have h1 : m - 1 - (m - 1 - i) = i := by omega
    have h2 : n - 1 - (n - 1 - j) = j := by omega
    rwa [h1, h2]

/-- On diagrams fitting inside `rectangle m n`, box complementation is an involution. -/
theorem boxComplement_boxComplement {m n : ℕ} {μ : YoungDiagram} (h : μ ≤ rectangle m n) :
    (μ.boxComplement m n).boxComplement m n = μ := by
  rw [boxComplement_boxComplement_eq_inf, inf_eq_left.mpr h]

/-- The box complement of the empty diagram `⊥` in `(n^m)` is `rectangle m n`. -/
@[simp, grind =]
theorem boxComplement_bot (m n : ℕ) : (⊥ : YoungDiagram).boxComplement m n = rectangle m n := by
  ext ⟨i, j⟩; simp

/-- The box complement of `rectangle m n` in itself is `⊥`. -/
@[simp, grind =]
theorem boxComplement_rectangle (m n : ℕ) : (rectangle m n).boxComplement m n = ⊥ := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_boxComplement, mem_rectangle_iff, notMem_bot, iff_false]
  rintro ⟨hi, hj, hnot⟩; exact hnot ⟨by omega, by omega⟩

/-- Box complementation reverses containment of Young diagrams. -/
theorem boxComplement_antitone (m n : ℕ) : Antitone (boxComplement m n) := fun _ _ hle ⟨_, _⟩ h ↦ by
  rw [mem_boxComplement] at h ⊢; exact ⟨h.1, h.2.1, fun hmem ↦ h.2.2 (hle hmem)⟩

/-- When `μ ≤ rectangle m n`, the cells of `μ` and `μ.boxComplement m n` partition the $m n$ cells
of the rectangle. -/
theorem card_boxComplement {m n : ℕ} {μ : YoungDiagram} (h : μ ≤ rectangle m n) :
    (μ.boxComplement m n).card + μ.card = m * n := by
  have hrot : ((Finset.range m ×ˢ Finset.range n).filter
      fun c ↦ (m - 1 - c.1, n - 1 - c.2) ∈ μ).card = μ.card := by
    refine Finset.card_bij (fun c _ ↦ (m - 1 - c.1, n - 1 - c.2))
      (fun c hc ↦ (mem_cells _).mpr (Finset.mem_filter.mp hc).2) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      have h₁ := Finset.mem_product.mp (Finset.mem_filter.mp hc₁).1
      have h₂ := Finset.mem_product.mp (Finset.mem_filter.mp hc₂).1
      simp only [Finset.mem_range] at h₁ h₂; simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro c hc
      have hrect := mem_rectangle_iff.mp (h ((mem_cells _).mp hc))
      refine ⟨(m - 1 - c.1, n - 1 - c.2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, ?_⟩, Prod.ext (by omega) (by omega)⟩
      have h1 : m - 1 - (m - 1 - c.1) = c.1 := by omega
      have h2 : n - 1 - (n - 1 - c.2) = c.2 := by omega
      simpa only [h1, h2] using (mem_cells _).mp hc
  rw [YoungDiagram.card, cells_boxComplement, ← hrot, add_comm,
    Finset.card_filter_add_card_filter_not]
  simp

/-- Box complementation as an order-reversing involution on the subdiagrams of `rectangle m n`. -/
def boxComplementEquiv (m n : ℕ) :
    {μ : YoungDiagram // μ ≤ rectangle m n} ≃ {μ : YoungDiagram // μ ≤ rectangle m n} where
  toFun μ := ⟨μ.1.boxComplement m n, boxComplement_le_rectangle m n μ.1⟩
  invFun μ := ⟨μ.1.boxComplement m n, boxComplement_le_rectangle m n μ.1⟩
  left_inv μ := Subtype.ext (boxComplement_boxComplement μ.2)
  right_inv μ := Subtype.ext (boxComplement_boxComplement μ.2)

@[simp] theorem boxComplementEquiv_apply (m n : ℕ) (μ : {μ : YoungDiagram // μ ≤ rectangle m n}) :
    (boxComplementEquiv m n μ).1 = μ.1.boxComplement m n := (rfl)

@[simp] theorem boxComplementEquiv_symm (m n : ℕ) :
    (boxComplementEquiv m n).symm = boxComplementEquiv m n := (rfl)

/-- `boxComplementEquiv m n` reverses the containment partial order on subdiagrams of
`rectangle m n`. -/
theorem boxComplementEquiv_le_iff (m n : ℕ) (μ ν : {μ : YoungDiagram // μ ≤ rectangle m n}) :
    boxComplementEquiv m n μ ≤ boxComplementEquiv m n ν ↔ ν ≤ μ :=
  ⟨fun h ↦ by
    change ν.1 ≤ μ.1
    rw [← boxComplement_boxComplement μ.2, ← boxComplement_boxComplement ν.2]
    exact boxComplement_antitone m n h,
   fun h ↦ boxComplement_antitone m n h⟩

end YoungDiagram

namespace TauCeti

open Finset MvPolynomial

/-! ### Column-complement bijection on bounded semistandard Young tableaux -/

section GaleOrder

private theorem card_filter_le_eq_orderEmbOfFin {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k)
    (x : Fin m) :
    (s.filter (· ≤ x)).card =
      (Finset.univ.filter fun r : Fin k ↦ s.orderEmbOfFin hs r ≤ x).card :=
  Finset.card_bij (fun y _ ↦ (s.orderIsoOfFin hs).symm ⟨y, by grind⟩)
    (fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hy' := Finset.mem_filter.mp hy
      have heq : s.orderEmbOfFin hs ((s.orderIsoOfFin hs).symm ⟨y, hy'.1⟩) = y := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [heq]; exact hy'.2)
    (fun _ _ _ _ h ↦ by
      simpa only [OrderIso.apply_symm_apply, Subtype.mk.injEq] using
        congrArg (s.orderIsoOfFin hs) h)
    (fun r hr ↦ by
      refine ⟨s.orderEmbOfFin hs r, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem s hs r,
        (Finset.mem_filter.mp hr).2⟩, ?_⟩
      apply (s.orderIsoOfFin hs).injective; ext; simp [Finset.coe_orderIsoOfFin_apply])

private theorem card_filter_le_of_orderEmbOfFin_le {m p q : ℕ} {s t : Finset (Fin m)}
    (hs : s.card = p) (ht : t.card = q) (hqp : q ≤ p)
    (hle : ∀ r : Fin q, s.orderEmbOfFin hs ⟨r.1, r.2.trans_le hqp⟩ ≤ t.orderEmbOfFin ht r)
    (x : Fin m) : (t.filter (· ≤ x)).card ≤ (s.filter (· ≤ x)).card := by
  rw [card_filter_le_eq_orderEmbOfFin t ht x, card_filter_le_eq_orderEmbOfFin s hs x]
  refine Finset.card_le_card_of_injOn (fun r : Fin q ↦ (⟨r.1, r.2.trans_le hqp⟩ : Fin p))
    (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact (hle r).trans hr

private theorem orderEmbOfFin_le_of_card_filter_le {m p q : ℕ} {s t : Finset (Fin m)}
    (hs : s.card = p) (ht : t.card = q) (hqp : q ≤ p)
    (hcard : ∀ x : Fin m, (t.filter (· ≤ x)).card ≤ (s.filter (· ≤ x)).card) (r : Fin q) :
    s.orderEmbOfFin hs ⟨r.1, r.2.trans_le hqp⟩ ≤ t.orderEmbOfFin ht r := by
  set x := t.orderEmbOfFin ht r
  have h1 : r.1 + 1 ≤ (t.filter (· ≤ x)).card := by
    rw [card_filter_le_eq_orderEmbOfFin t ht x, ← Finset.card_range (r.1 + 1)]
    refine Finset.card_le_card_of_injOn
      (fun a ↦ if ha : a < q then ⟨a, ha⟩ else r) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
    · have har : a ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp only [har.trans_lt r.2, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact (t.orderEmbOfFin ht).monotone (Fin.mk_le_mk.mpr har)
    · have h₁ : a₁ < q := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)).trans_lt r.2
      have h₂ : a₂ < q := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)).trans_lt r.2
      simpa only [h₁, h₂, ↓reduceDIte, Fin.mk.injEq] using h
  by_contra hlt; push Not at hlt
  have h2 : (s.filter (· ≤ x)).card ≤ r.1 := by
    rw [card_filter_le_eq_orderEmbOfFin s hs x, ← Finset.card_range r.1]
    refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    have hlt' : s.orderEmbOfFin hs j < s.orderEmbOfFin hs ⟨r.1, r.2.trans_le hqp⟩ :=
      lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hlt
    exact Finset.mem_coe.mpr
      (Finset.mem_range.mpr ((s.orderEmbOfFin hs).strictMono.lt_iff_lt.mp hlt'))
  have := hcard x; omega

private theorem card_filter_le_compl_iff {m : ℕ} (s t : Finset (Fin m)) (x : Fin m) :
    (sᶜ.filter (· ≤ x)).card ≤ (tᶜ.filter (· ≤ x)).card ↔
      (t.filter (· ≤ x)).card ≤ (s.filter (· ≤ x)).card := by
  have hsum : ∀ u : Finset (Fin m),
      (uᶜ.filter (· ≤ x)).card + (u.filter (· ≤ x)).card =
        (Finset.univ.filter fun y : Fin m ↦ y ≤ x).card := fun u ↦ by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp hy₁).1) (Finset.mem_filter.mp hy₂).1)]
    congr 1; ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    tauto
  have hs := hsum s; have ht := hsum t; omega

private theorem orderEmbOfFin_compl_le {m p q : ℕ} {s t : Finset (Fin m)}
    (hs : s.card = p) (ht : t.card = q) (hqp : q ≤ p)
    (hle : ∀ r : Fin q, s.orderEmbOfFin hs ⟨r.1, r.2.trans_le hqp⟩ ≤ t.orderEmbOfFin ht r)
    (hs' : sᶜ.card = m - p) (ht' : tᶜ.card = m - q) (r : Fin (m - p)) :
    tᶜ.orderEmbOfFin ht' ⟨r.1, r.2.trans_le (Nat.sub_le_sub_left hqp m)⟩ ≤
      sᶜ.orderEmbOfFin hs' r :=
  orderEmbOfFin_le_of_card_filter_le ht' hs' (Nat.sub_le_sub_left hqp m)
    (fun x ↦ (card_filter_le_compl_iff s t x).mpr
      (card_filter_le_of_orderEmbOfFin_le hs ht hqp hle x)) r

end GaleOrder

namespace BoundedSSYT

variable {m n : ℕ} {μ : YoungDiagram}

/-- The finite set of letters in `Fin m` occurring in column `j` of a bounded semistandard Young
tableau `T`. -/
def colEntries (T : BoundedSSYT m μ) (j : ℕ) : Finset (Fin m) :=
  Finset.univ.image fun i : Fin (μ.colLen j) ↦
    ⟨T.1 i.1 j, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr i.2)⟩

/-- Membership of a letter `a : Fin m` in `T.colEntries j`. -/
theorem mem_colEntries (T : BoundedSSYT m μ) (j : ℕ) (a : Fin m) :
    a ∈ T.colEntries j ↔ ∃ i < μ.colLen j, T.1 i j = a.1 := by
  simp only [colEntries, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hia⟩ ↦ ⟨⟨i, hi⟩, hia⟩⟩

private theorem strictMono_colFn (T : BoundedSSYT m μ) (j : ℕ) :
    StrictMono (fun i : Fin (μ.colLen j) ↦
      (⟨T.1 i.1 j, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr i.2)⟩ : Fin m)) :=
  fun _ i₂ hlt ↦ T.1.col_strict hlt (YoungDiagram.mem_iff_lt_colLen.mpr i₂.2)

/-- Column `j` of `T` has `μ.colLen j` distinct letters in `Fin m`. -/
@[simp]
theorem card_colEntries (T : BoundedSSYT m μ) (j : ℕ) :
    (T.colEntries j).card = μ.colLen j := by
  rw [colEntries, Finset.card_image_of_injective _ (strictMono_colFn T j).injective,
    Finset.card_univ, Fintype.card_fin]

/-- Sorting `T.colEntries j` in increasing order recovers the entries down column `j` of `T`. -/
theorem orderEmbOfFin_colEntries (T : BoundedSSYT m μ) (j : ℕ) (i : Fin (μ.colLen j)) :
    (T.colEntries j).orderEmbOfFin (T.card_colEntries j) i =
      ⟨T.1 i.1 j, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr i.2)⟩ := by
  have heq := Finset.orderEmbOfFin_unique (T.card_colEntries j)
    (f := fun k : Fin (μ.colLen j) ↦
      (⟨T.1 k.1 j, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr k.2)⟩ : Fin m))
    (fun k ↦ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    (strictMono_colFn T j)
  exact (congrFun heq i).symm

/-- Two bounded semistandard Young tableaux of the same shape with identical column letter-sets are
equal. -/
theorem ext_of_colEntries_eq {T₁ T₂ : BoundedSSYT m μ}
    (h : ∀ j, T₁.colEntries j = T₂.colEntries j) : T₁ = T₂ := by
  refine Subtype.ext (_root_.SemistandardYoungTableau.ext fun i j ↦ ?_)
  by_cases hij : (i, j) ∈ μ
  · have hi : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
    have h₁ : T₁.1 i j = ((T₁.colEntries j).orderEmbOfFin (T₁.card_colEntries j) ⟨i, hi⟩).1 :=
      (congrArg Fin.val (orderEmbOfFin_colEntries T₁ j ⟨i, hi⟩)).symm
    have h₂ : T₂.1 i j = ((T₂.colEntries j).orderEmbOfFin (T₂.card_colEntries j) ⟨i, hi⟩).1 :=
      (congrArg Fin.val (orderEmbOfFin_colEntries T₂ j ⟨i, hi⟩)).symm
    rw [h₁, h₂]; congr 1; simp only [h j]
  · rw [T₁.1.zeros hij, T₂.1.zeros hij]

private theorem card_compl_colEntries_eq (T : BoundedSSYT m μ) {j : ℕ} (hj : j < n) :
    (T.colEntries (n - 1 - j))ᶜ.card = (μ.boxComplement m n).colLen j := by
  rw [Finset.card_compl, Fintype.card_fin, card_colEntries,
    YoungDiagram.colLen_boxComplement_of_lt hj]

private def boxComplementFun (T : BoundedSSYT m μ) : BoundedSSYT m (μ.boxComplement m n) :=
  ⟨{ entry i j :=
      if hij : (i, j) ∈ μ.boxComplement m n then
        ((T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin
          (card_compl_colEntries_eq T (YoungDiagram.mem_boxComplement.mp hij).2.1)
          ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hij⟩).1
      else 0
     row_weak' := by
       intro i j₁ j₂ hj hcell
       have hcell₁ : (i, j₁) ∈ μ.boxComplement m n :=
         (μ.boxComplement m n).up_left_mem le_rfl hj.le hcell
       have hj₂n : j₂ < n := (YoungDiagram.mem_boxComplement.mp hcell).2.1
       have hj₁n : j₁ < n := hj.trans hj₂n
       simp only [hcell₁, hcell, ↓reduceDIte]
       set k₁ := n - 1 - j₂; set k₂ := n - 1 - j₁
       have hk : k₁ < k₂ := by omega
       have hcol : μ.colLen k₂ ≤ μ.colLen k₁ := μ.colLen_anti k₁ k₂ hk.le
       have hle : ∀ r : Fin (μ.colLen k₂),
           (T.colEntries k₁).orderEmbOfFin (T.card_colEntries k₁) ⟨r.1, r.2.trans_le hcol⟩ ≤
             (T.colEntries k₂).orderEmbOfFin (T.card_colEntries k₂) r := fun r ↦ by
         rw [orderEmbOfFin_colEntries, orderEmbOfFin_colEntries]
         exact T.1.row_weak hk (YoungDiagram.mem_iff_lt_colLen.mpr r.2)
       have hi₂ : i < m - μ.colLen k₁ := by
         have := YoungDiagram.mem_iff_lt_colLen.mp hcell
         rwa [YoungDiagram.colLen_boxComplement_of_lt hj₂n] at this
       have hs' : (T.colEntries k₁)ᶜ.card = m - μ.colLen k₁ := by
         rw [Finset.card_compl, Fintype.card_fin, card_colEntries]
       have ht' : (T.colEntries k₂)ᶜ.card = m - μ.colLen k₂ := by
         rw [Finset.card_compl, Fintype.card_fin, card_colEntries]
       have hleft :
           (T.colEntries k₂)ᶜ.orderEmbOfFin (card_compl_colEntries_eq T hj₁n)
             ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hcell₁⟩ =
           (T.colEntries k₂)ᶜ.orderEmbOfFin ht'
             ⟨i, hi₂.trans_le (Nat.sub_le_sub_left hcol m)⟩ :=
         Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
       have hright :
           (T.colEntries k₁)ᶜ.orderEmbOfFin (card_compl_colEntries_eq T hj₂n)
             ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hcell⟩ =
           (T.colEntries k₁)ᶜ.orderEmbOfFin hs' ⟨i, hi₂⟩ :=
         Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
       rw [hleft, hright]
       exact orderEmbOfFin_compl_le (T.card_colEntries k₁) (T.card_colEntries k₂)
         hcol hle hs' ht' ⟨i, hi₂⟩
     col_strict' := by
       intro i₁ i₂ j hi hcell
       have hcell₁ : (i₁, j) ∈ μ.boxComplement m n :=
         (μ.boxComplement m n).up_left_mem hi.le le_rfl hcell
       simp only [hcell₁, hcell, ↓reduceDIte]
       exact ((T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin
         (card_compl_colEntries_eq T (YoungDiagram.mem_boxComplement.mp hcell).2.1)).strictMono
         (Fin.mk_lt_mk.mpr hi)
     zeros' := fun hnot ↦ dite_eq_right hnot },
   fun i j hij ↦ by
     change (if h : (i, j) ∈ μ.boxComplement m n then _ else 0) < m
     rw [dite_eq_left hij]; exact Fin.isLt _⟩

private theorem boxComplementFun_apply (T : BoundedSSYT m μ) {i j : ℕ}
    (hij : (i, j) ∈ μ.boxComplement m n) :
    (boxComplementFun (n := n) T).1 i j =
      ((T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin
        (card_compl_colEntries_eq T (YoungDiagram.mem_boxComplement.mp hij).2.1)
        ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hij⟩).1 := by
  change (if h : (i, j) ∈ μ.boxComplement m n then _ else 0) = _
  rw [dite_eq_left hij]

private theorem colEntries_boxComplementFun (T : BoundedSSYT m μ) {j : ℕ} (hj : j < n) :
    (boxComplementFun (n := n) T).colEntries j = (T.colEntries (n - 1 - j))ᶜ := by
  ext a
  simp only [colEntries, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : (i.1, j) ∈ μ.boxComplement m n := YoungDiagram.mem_iff_lt_colLen.mpr i.2
    have hval :
        a = (T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin (card_compl_colEntries_eq T hj) i := by
      ext
      have := congrArg Fin.val hi
      simpa only [boxComplementFun_apply T hmem] using this.symm
    rw [hval]; exact Finset.orderEmbOfFin_mem _ _ _
  · intro ha
    have himg : a ∈ Finset.image ((T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin
        (card_compl_colEntries_eq T hj)) Finset.univ := by
      rwa [Finset.image_orderEmbOfFin_univ]
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨i, Fin.ext (boxComplementFun_apply T (YoungDiagram.mem_iff_lt_colLen.mpr i.2))⟩

private def castShape {μ ν : YoungDiagram} (h : μ = ν) (T : BoundedSSYT m μ) : BoundedSSYT m ν :=
  h ▸ T

private theorem colEntries_castShape {μ ν : YoungDiagram} (h : μ = ν) (T : BoundedSSYT m μ)
    (j : ℕ) : (castShape h T).colEntries j = T.colEntries j := by
  subst h; rfl

private theorem weight_castShape {μ ν : YoungDiagram} (h : μ = ν) (T : BoundedSSYT m μ)
    (i : Fin m) : (castShape h T).weight i = T.weight i := by
  subst h; rfl

private theorem boxComplementFun_involutive (h : μ ≤ YoungDiagram.rectangle m n)
    (T : BoundedSSYT m μ) :
    castShape (YoungDiagram.boxComplement_boxComplement h)
      (boxComplementFun (n := n) (boxComplementFun (n := n) T)) = T := by
  refine ext_of_colEntries_eq fun j ↦ ?_
  rw [colEntries_castShape]
  by_cases hj : j < n
  · rw [colEntries_boxComplementFun _ hj, colEntries_boxComplementFun _ (by omega), compl_compl]
    have hidx : n - 1 - (n - 1 - j) = j := by omega
    rw [hidx]
  · have hμ0 : μ.colLen j = 0 := by
      have hle := YoungDiagram.colLen_le_of_le h j
      rw [YoungDiagram.colLen_rectangle_eq_ite, ite_eq_right hj] at hle; omega
    rw [Finset.card_eq_zero.mp ((card_colEntries _ j).trans
        (by rw [YoungDiagram.boxComplement_boxComplement h, hμ0])),
      Finset.card_eq_zero.mp ((card_colEntries _ j).trans hμ0)]

/-- **Stanley's column-complement bijection** on bounded semistandard Young tableaux: for any shape
`μ ≤ rectangle m n`, complementing each column inside `Fin m` and reversing column order defines an
equivalence `BoundedSSYT m μ ≃ BoundedSSYT m (μ.boxComplement m n)`. -/
def boxComplementEquiv (h : μ ≤ YoungDiagram.rectangle m n) :
    BoundedSSYT m μ ≃ BoundedSSYT m (μ.boxComplement m n) where
  toFun := boxComplementFun (n := n)
  invFun T := castShape (YoungDiagram.boxComplement_boxComplement h) (boxComplementFun (n := n) T)
  left_inv T := boxComplementFun_involutive h T
  right_inv T := by
    refine ext_of_colEntries_eq fun j ↦ ?_
    by_cases hj : j < n
    · rw [colEntries_boxComplementFun _ hj, colEntries_castShape,
        colEntries_boxComplementFun _ (by omega), compl_compl]
      have hidx : n - 1 - (n - 1 - j) = j := by omega
      rw [hidx]
    · have h0 : (μ.boxComplement m n).colLen j = 0 :=
        YoungDiagram.colLen_boxComplement_of_le (not_lt.mp hj)
      rw [Finset.card_eq_zero.mp ((card_colEntries _ j).trans h0),
        Finset.card_eq_zero.mp ((card_colEntries _ j).trans h0)]

/-- Column letter-sets of `boxComplementEquiv h T` for `j < n`. -/
@[simp]
theorem colEntries_boxComplementEquiv (h : μ ≤ YoungDiagram.rectangle m n) (T : BoundedSSYT m μ)
    {j : ℕ} (hj : j < n) :
    (boxComplementEquiv h T).colEntries j = (T.colEntries (n - 1 - j))ᶜ :=
  colEntries_boxComplementFun T hj

/-- Column letter-sets of `(boxComplementEquiv h).symm T` for `j < n`. -/
@[simp]
theorem colEntries_boxComplementEquiv_symm (h : μ ≤ YoungDiagram.rectangle m n)
    (T : BoundedSSYT m (μ.boxComplement m n)) {j : ℕ} (hj : j < n) :
    ((boxComplementEquiv h).symm T).colEntries j = (T.colEntries (n - 1 - j))ᶜ := by
  change (castShape _ (boxComplementFun (n := n) T)).colEntries j = _
  rw [colEntries_castShape, colEntries_boxComplementFun T hj]

/-- In a bounded tableau of shape `μ ≤ rectangle m n`, the multiplicity of a letter `a : Fin m` is
the number of columns `j < n` containing `a`. -/
theorem weight_eq_card_filter_colEntries (h : μ ≤ YoungDiagram.rectangle m n)
    (T : BoundedSSYT m μ) (a : Fin m) :
    T.weight a = ((Finset.range n).filter fun j ↦ a ∈ T.colEntries j).card := by
  rw [weight_apply, SemistandardYoungTableau.content_apply]
  refine Finset.card_bij (fun c _ ↦ c.2) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hc
    rw [Finset.mem_filter] at hc
    have hmem : (i, j) ∈ μ := (YoungDiagram.mem_cells _).mp hc.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (YoungDiagram.mem_rectangle_iff.mp (h hmem)).2,
        (mem_colEntries T j a).mpr ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hmem, hc.2⟩⟩
  · rintro ⟨i₁, j₁⟩ hc₁ ⟨i₂, j₂⟩ hc₂ (rfl : j₁ = j₂)
    rw [Finset.mem_filter] at hc₁ hc₂
    have heq : T.1 i₁ j₁ = T.1 i₂ j₁ := hc₁.2.trans hc₂.2.symm
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (T.1.col_strict hlt ((YoungDiagram.mem_cells _).mp hc₂.1)))
    · rfl
    · exact absurd heq (ne_of_gt (T.1.col_strict hgt ((YoungDiagram.mem_cells _).mp hc₁.1)))
  · intro j hj
    obtain ⟨i, hi, hia⟩ := (mem_colEntries T j a).mp (Finset.mem_filter.mp hj).2
    exact ⟨(i, j), Finset.mem_filter.mpr
      ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hi), hia⟩, rfl⟩

/-- Every letter `a : Fin m` occurs at most `n` times in a bounded tableau of shape
`μ ≤ rectangle m n`. -/
theorem weight_le_of_le_rectangle (h : μ ≤ YoungDiagram.rectangle m n) (T : BoundedSSYT m μ)
    (a : Fin m) : T.weight a ≤ n := by
  rw [weight_eq_card_filter_colEntries h T a]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- **Weight-complementarity identity**: for every letter `a : Fin m`, the multiplicities of `a` in
`T` and in `boxComplementEquiv h T` sum to `n`. -/
theorem weight_boxComplementEquiv_add (h : μ ≤ YoungDiagram.rectangle m n) (T : BoundedSSYT m μ)
    (a : Fin m) :
    (boxComplementEquiv h T).weight a + T.weight a = n := by
  rw [weight_eq_card_filter_colEntries (YoungDiagram.boxComplement_le_rectangle m n μ)
      (boxComplementEquiv h T) a,
    weight_eq_card_filter_colEntries h T a]
  have hrev : ((Finset.range n).filter fun j ↦ a ∈ (boxComplementEquiv h T).colEntries j).card =
      ((Finset.range n).filter fun k ↦ a ∉ T.colEntries k).card := by
    refine Finset.card_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [colEntries_boxComplementEquiv h T hj.1, Finset.mem_compl] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h₁ : j₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h₂ : j₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨n - 1 - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [colEntries_boxComplementEquiv h T (by omega), Finset.mem_compl]
      have hidx : n - 1 - (n - 1 - k) = k := by omega
      rw [hidx]; exact hk.2
  rw [hrev, add_comm]
  exact (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range n)

/-- Content form of `weight_boxComplementEquiv_add`: for every letter `a : Fin m`, the contents of
`boxComplementEquiv h T` and `T` at `a` sum to `n`. -/
theorem content_boxComplementEquiv_add (h : μ ≤ YoungDiagram.rectangle m n) (T : BoundedSSYT m μ)
    (a : Fin m) :
    (boxComplementEquiv h T).1.content a + T.1.content a = n := by
  simpa only [← weight_apply] using weight_boxComplementEquiv_add h T a

/-- Explicit subtraction formula for the weight of `boxComplementEquiv h T`. -/
theorem weight_boxComplementEquiv (h : μ ≤ YoungDiagram.rectangle m n) (T : BoundedSSYT m μ)
    (a : Fin m) :
    (boxComplementEquiv h T).weight a = n - T.weight a := by
  have := weight_boxComplementEquiv_add h T a; omega

/-- Box complementation preserves the number of bounded semistandard Young tableaux. -/
theorem card_boundedSSYT_boxComplement (h : μ ≤ YoungDiagram.rectangle m n) :
    Nat.card (BoundedSSYT m (μ.boxComplement m n)) = Nat.card (BoundedSSYT m μ) :=
  (Nat.card_congr (boxComplementEquiv h)).symm

end BoundedSSYT

/-! ### Schur contragredient duality -/

section ContragredientDuality

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Evaluating `diagramSchurPoly m R μ` via `MvPolynomial.aeval` sums the tableau monomials
`∏ i, x i ^ T.weight i` over all bounded semistandard Young tableaux `T` of shape `μ`. -/
theorem aeval_diagramSchurPoly {m : ℕ} {μ : YoungDiagram} (x : Fin m → S) :
    aeval x (diagramSchurPoly m R μ) =
      ∑ T : BoundedSSYT m μ, ∏ i : Fin m, x i ^ BoundedSSYT.weight T i := by
  rw [diagramSchurPoly_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [aeval_monomial, map_one, one_mul]
  exact Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _

/-- **Cleared-denominator Schur contragredient duality**: whenever `μ ≤ rectangle m n` and families
`x, y : Fin m → S` satisfy `x i * y i = p` for every `i`,
`(∏ i, x i) ^ n * s_μ(y) = p ^ |μ| * s_{μ^c}(x)`. -/
theorem aeval_diagramSchurPoly_boxComplement_of_mul_eq {m n : ℕ} {μ : YoungDiagram}
    (h : μ ≤ YoungDiagram.rectangle m n) (x y : Fin m → S) (p : S) (hxy : ∀ i, x i * y i = p) :
    (∏ i : Fin m, x i) ^ n * aeval y (diagramSchurPoly m R μ) =
      p ^ μ.card * aeval x (diagramSchurPoly m R (μ.boxComplement m n)) := by
  rw [aeval_diagramSchurPoly, aeval_diagramSchurPoly, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (BoundedSSYT.boxComplementEquiv h) _ _ fun T ↦ ?_
  calc (∏ i : Fin m, x i) ^ n * ∏ i : Fin m, y i ^ T.weight i
      = ∏ i : Fin m, (x i ^ n * y i ^ T.weight i) := by
          rw [← Finset.prod_pow, Finset.prod_mul_distrib]
    _ = ∏ i : Fin m, (x i ^ (BoundedSSYT.boxComplementEquiv h T).weight i * p ^ T.weight i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hn := BoundedSSYT.weight_boxComplementEquiv_add h T i
        calc x i ^ n * y i ^ T.weight i
            = x i ^ ((BoundedSSYT.boxComplementEquiv h T).weight i + T.weight i) *
                y i ^ T.weight i := by rw [hn]
          _ = x i ^ (BoundedSSYT.boxComplementEquiv h T).weight i *
                (x i * y i) ^ T.weight i := by rw [pow_add, mul_assoc, ← mul_pow]
          _ = x i ^ (BoundedSSYT.boxComplementEquiv h T).weight i * p ^ T.weight i := by rw [hxy i]
    _ = p ^ μ.card * ∏ i : Fin m, x i ^ (BoundedSSYT.boxComplementEquiv h T).weight i := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, BoundedSSYT.sum_weight, mul_comm]

/-- **Schur contragredient duality for inverse pairs** over any commutative semiring `S` with
`[Algebra R S]`: whenever `μ ≤ rectangle m n` and `x i * y i = 1` for all `i : Fin m`,
`s_{μ^c}(x) = (∏ i, x i) ^ n * s_μ(y)`. -/
theorem aeval_diagramSchurPoly_boxComplement_of_mul_eq_one {m n : ℕ} {μ : YoungDiagram}
    (h : μ ≤ YoungDiagram.rectangle m n) (x y : Fin m → S) (hxy : ∀ i, x i * y i = 1) :
    aeval x (diagramSchurPoly m R (μ.boxComplement m n)) =
      (∏ i : Fin m, x i) ^ n * aeval y (diagramSchurPoly m R μ) := by
  simpa only [one_pow, one_mul] using
    (aeval_diagramSchurPoly_boxComplement_of_mul_eq (R := R) h x y 1 hxy).symm

/-- **Schur contragredient duality on units**: for any family of units `u : Fin m → Sˣ` and any
`μ ≤ rectangle m n`, `s_{μ^c}(u) = (∏ i, u_i) ^ n * s_μ(u⁻¹)`. -/
theorem aeval_diagramSchurPoly_boxComplement_units {m n : ℕ} {μ : YoungDiagram}
    (h : μ ≤ YoungDiagram.rectangle m n) (u : Fin m → Sˣ) :
    aeval (fun i ↦ (u i : S)) (diagramSchurPoly m R (μ.boxComplement m n)) =
      (∏ i : Fin m, (u i : S)) ^ n *
        aeval (fun i ↦ (((u i)⁻¹ : Sˣ) : S)) (diagramSchurPoly m R μ) :=
  aeval_diagramSchurPoly_boxComplement_of_mul_eq_one h _ _ fun i ↦ Units.mul_inv (u i)

/-- **Schur contragredient duality over a semifield `K`** (in particular, any field):
for `x : Fin m → K` with all coordinates nonzero and `μ ≤ rectangle m n`,
`s_{μ^c}(x) = (∏ i, x_i) ^ n * s_μ(x⁻¹)`. -/
theorem aeval_diagramSchurPoly_boxComplement_inv {K : Type*} [Semifield K] [Algebra R K]
    {m n : ℕ} {μ : YoungDiagram} (h : μ ≤ YoungDiagram.rectangle m n) (x : Fin m → K)
    (hx : ∀ i, x i ≠ 0) :
    aeval x (diagramSchurPoly m R (μ.boxComplement m n)) =
      (∏ i : Fin m, x i) ^ n * aeval (fun i ↦ (x i)⁻¹) (diagramSchurPoly m R μ) :=
  aeval_diagramSchurPoly_boxComplement_of_mul_eq_one h x (fun i ↦ (x i)⁻¹) fun i ↦
    mul_inv_cancel₀ (hx i)

end ContragredientDuality

section EvalAndPolynomial

variable {R : Type*} [CommSemiring R]

/-- `MvPolynomial.eval` form of Schur contragredient duality for inverse pairs in `R`. -/
theorem eval_diagramSchurPoly_boxComplement_of_mul_eq_one {m n : ℕ} {μ : YoungDiagram}
    (h : μ ≤ YoungDiagram.rectangle m n) (x y : Fin m → R) (hxy : ∀ i, x i * y i = 1) :
    eval x (diagramSchurPoly m R (μ.boxComplement m n)) =
      (∏ i : Fin m, x i) ^ n * eval y (diagramSchurPoly m R μ) :=
  aeval_diagramSchurPoly_boxComplement_of_mul_eq_one (R := R) (S := R) h x y hxy

/-- `MvPolynomial.eval` form of Schur contragredient duality on units `u : Fin m → Rˣ`. -/
theorem eval_diagramSchurPoly_boxComplement_units {m n : ℕ} {μ : YoungDiagram}
    (h : μ ≤ YoungDiagram.rectangle m n) (u : Fin m → Rˣ) :
    eval (fun i ↦ (u i : R)) (diagramSchurPoly m R (μ.boxComplement m n)) =
      (∏ i : Fin m, (u i : R)) ^ n *
        eval (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) (diagramSchurPoly m R μ) :=
  eval_diagramSchurPoly_boxComplement_of_mul_eq_one h _ _ fun i ↦ Units.mul_inv (u i)

/-- **Cleared-denominator polynomial form of Schur contragredient duality** inside
`MvPolynomial (Fin m) R`: substituting the elementary cofactors `∏ k ≠ i, X k` into `s_μ` yields
`(∏ i, X i) ^ n * s_μ(∏_{k ≠ 0} X_k, …, ∏_{k ≠ m-1} X_k) = (∏ i, X i) ^ |μ| * s_{μ^c}(X)`. -/
theorem prod_X_pow_mul_bind₁_diagramSchurPoly {m n : ℕ} {μ : YoungDiagram}
    (h : μ ≤ YoungDiagram.rectangle m n) :
    (∏ i : Fin m, (X i : MvPolynomial (Fin m) R)) ^ n *
        bind₁ (fun i : Fin m ↦ ∏ k ∈ Finset.univ.erase i, (X k : MvPolynomial (Fin m) R))
          (diagramSchurPoly m R μ) =
      (∏ i : Fin m, (X i : MvPolynomial (Fin m) R)) ^ μ.card *
        diagramSchurPoly m R (μ.boxComplement m n) := by
  have heq := aeval_diagramSchurPoly_boxComplement_of_mul_eq (R := R) (S := MvPolynomial (Fin m) R)
    h (X : Fin m → MvPolynomial (Fin m) R)
    (fun i ↦ ∏ k ∈ Finset.univ.erase i, (X k : MvPolynomial (Fin m) R))
    (∏ k : Fin m, (X k : MvPolynomial (Fin m) R))
    (fun i ↦ Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i))
  rwa [MvPolynomial.aeval_X_left_apply, MvPolynomial.aeval_eq_bind₁] at heq

/-- **Kostka-coefficient complementarity**: for `μ ≤ rectangle m n` and complementary exponent
vectors `d' i + d i = n`, the coefficient of `x^{d'}` in `s_{μ^c}` equals the coefficient of `x^d`
in `s_μ`. -/
theorem coeff_diagramSchurPoly_boxComplement {m n : ℕ} {μ : YoungDiagram}
    (h : μ ≤ YoungDiagram.rectangle m n) {d d' : Fin m →₀ ℕ} (hd : ∀ i, d' i + d i = n) :
    (diagramSchurPoly m R (μ.boxComplement m n)).coeff d' = (diagramSchurPoly m R μ).coeff d := by
  classical
  rw [diagramSchurPoly_eq_sum, diagramSchurPoly_eq_sum, coeff_sum, coeff_sum]
  simp only [coeff_monomial]
  refine (Fintype.sum_equiv (BoundedSSYT.boxComplementEquiv h) _ _ fun T ↦ ?_).symm
  congr 1; refine propext ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · ext i
    have h1 := BoundedSSYT.weight_boxComplementEquiv_add h T i
    have h2 := hd i; have h3 : T.weight i = d i := DFunLike.congr_fun hT i; omega
  · ext i
    have h1 := BoundedSSYT.weight_boxComplementEquiv_add h T i
    have h2 := hd i
    have h3 : (BoundedSSYT.boxComplementEquiv h T).weight i = d' i := DFunLike.congr_fun hT i
    omega

end EvalAndPolynomial

/-- **Schur polynomial of a rectangular diagram**: in `m` variables, the Schur polynomial of
`rectangle m n` is `(∏ i, X i) ^ n`. -/
theorem diagramSchurPoly_rectangle (m n : ℕ) (R : Type*) [CommSemiring R] :
    diagramSchurPoly m R (YoungDiagram.rectangle m n) =
      (∏ i : Fin m, (X i : MvPolynomial (Fin m) R)) ^ n := by
  have hbot : (⊥ : YoungDiagram) ≤ YoungDiagram.rectangle m n := bot_le
  have huniq : Unique (BoundedSSYT m (YoungDiagram.rectangle m n)) := by
    rw [← YoungDiagram.boxComplement_bot m n]
    exact (BoundedSSYT.boxComplementEquiv hbot).symm.unique
  have hT : ∀ T : BoundedSSYT m (YoungDiagram.rectangle m n), ∀ i : Fin m, T.weight i = n := by
    intro T i
    let T' := BoundedSSYT.castShape (YoungDiagram.boxComplement_bot m n).symm T
    have hadd := BoundedSSYT.weight_boxComplementEquiv_add hbot
      ((BoundedSSYT.boxComplementEquiv hbot).symm T') i
    rw [Equiv.apply_symm_apply] at hadd
    have hzero : ((BoundedSSYT.boxComplementEquiv hbot).symm T').weight i = 0 := by
      rw [BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]; simp
    have hcast : T'.weight i = T.weight i := BoundedSSYT.weight_castShape _ T i
    omega
  rw [diagramSchurPoly_eq_sum, Finset.univ_unique, Finset.sum_singleton]
  symm
  rw [← Finset.prod_pow, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hT default i]

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private def diagTwoOne : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

private def diagOne : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

private theorem colLen_diagTwoOne : diagTwoOne.colLen 0 = 2 := by
  rw [diagTwoOne, ← YoungDiagram.length_rowLens,
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; rfl

private theorem colLen_diagOne : diagOne.colLen 0 = 1 := by
  rw [diagOne, ← YoungDiagram.length_rowLens,
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; rfl

private theorem rowLen_diagTwoOne (i : ℕ) :
    diagTwoOne.rowLen i = if i = 0 then 2 else if i = 1 then 1 else 0 := by
  rcases i with _ | _ | i
  · simpa [diagTwoOne] using
      YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩
  · simpa [diagTwoOne] using
      YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨1, by decide⟩
  · simpa using YoungDiagram.rowLen_eq_zero_of_colLen_le (by rw [colLen_diagTwoOne]; omega)

private theorem rowLen_diagOne (i : ℕ) : diagOne.rowLen i = if i = 0 then 1 else 0 := by
  rcases i with _ | i
  · simpa [diagOne] using YoungDiagram.rowLen_ofRowLens (w := [1]) (hw := by decide) ⟨0, by decide⟩
  · simpa using YoungDiagram.rowLen_eq_zero_of_colLen_le (by rw [colLen_diagOne]; omega)

/-- Concrete `[Nontrivial R]` witness for box complementation and Schur contragredient duality:
exhibits both a self-complementary diagram `(2, 1) ≤ rectangle 3 2` and a non-self-complementary
diagram `(1) ≤ rectangle 2 2` with complement `(2, 1)`, all carrying nonzero Schur polynomials and
satisfying unit contragredient duality. -/
theorem exists_boxComplement_schur_duality_witness (R : Type*) [CommSemiring R] [Nontrivial R] :
    (∃ μ : YoungDiagram, μ ≤ YoungDiagram.rectangle 3 2 ∧
      μ.boxComplement 3 2 = μ ∧ diagramSchurPoly 3 R μ ≠ 0) ∧
    (∃ μ : YoungDiagram, μ ≤ YoungDiagram.rectangle 2 2 ∧
      μ.boxComplement 2 2 ≠ μ ∧ diagramSchurPoly 2 R μ ≠ 0 ∧
      diagramSchurPoly 2 R (μ.boxComplement 2 2) ≠ 0 ∧
      ∀ u : Fin 2 → Rˣ,
        eval (fun i ↦ (u i : R)) (diagramSchurPoly 2 R (μ.boxComplement 2 2)) =
          (∏ i : Fin 2, (u i : R)) ^ 2 *
            eval (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) (diagramSchurPoly 2 R μ)) := by
  have h21_le : diagTwoOne ≤ YoungDiagram.rectangle 3 2 := by
    rw [YoungDiagram.le_rectangle_iff, colLen_diagTwoOne, rowLen_diagTwoOne]
    simp only [↓reduceIte]; omega
  have h21_comp : diagTwoOne.boxComplement 3 2 = diagTwoOne := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [YoungDiagram.rowLen_boxComplement, rowLen_diagTwoOne, rowLen_diagTwoOne]
    split_ifs <;> omega
  have h1_le : diagOne ≤ YoungDiagram.rectangle 2 2 := by
    rw [YoungDiagram.le_rectangle_iff, colLen_diagOne, rowLen_diagOne]
    simp only [↓reduceIte]; omega
  have h1_comp : diagOne.boxComplement 2 2 = diagTwoOne := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [YoungDiagram.rowLen_boxComplement, rowLen_diagOne, rowLen_diagTwoOne]
    split_ifs <;> omega
  refine ⟨⟨diagTwoOne, h21_le, h21_comp,
      diagramSchurPoly_ne_zero (by rw [colLen_diagTwoOne]; omega)⟩,
    ⟨diagOne, h1_le, ?_, diagramSchurPoly_ne_zero (by rw [colLen_diagOne]; omega), ?_,
      fun u ↦ eval_diagramSchurPoly_boxComplement_units h1_le u⟩⟩
  · rw [h1_comp]; intro heq
    have := congrArg (fun ν : YoungDiagram ↦ ν.colLen 0) heq
    rw [colLen_diagTwoOne, colLen_diagOne] at this; omega
  · rw [h1_comp]; exact diagramSchurPoly_ne_zero (by rw [colLen_diagTwoOne])

end Witnesses

end TauCeti
