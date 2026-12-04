module

public import PaperLib.Combinatorics.Enumerative.NonNestingRook.Basic
public import PaperLib.Combinatorics.OrderPolytope.Ehrhart

/-!
# Width-Two Posets, Skew Shapes, and the Alexandersson–Jal Correspondence

This module formalizes the bijective correspondence between bounded skew Young diagrams and
partial orders on the disjoint union of two chains, together with the Alexandersson–Jal theorem
identifying the $P$-Eulerian polynomial and order-polytope $h^*$-polynomial of a width-two poset
with the non-nesting rook polynomial of the corresponding skew shape:

1. **Bounded skew shapes and two-chain posets**: `PaperLib.Combinatorics.SkewShapeBox`,
   `PaperLib.Combinatorics.IsSkewTwoChainOrder`, `PaperLib.Combinatorics.skewPosetLE`,
   `PaperLib.Combinatorics.skewTwoChainPartialOrder`, `PaperLib.Combinatorics.SkewPoset`, the
   canonical bijection `PaperLib.Combinatorics.skewShapeBoxEquivTwoChainOrder`, and exact
   poset-width bounds `PaperLib.Combinatorics.posetWidth_skewPoset_le_two` and
   `PaperLib.Combinatorics.posetWidth_skewPoset_eq_two_of_nonempty`.
2. **Canonical natural labeling**: the linear extension `PaperLib.Combinatorics.skewLexOrder`
   breaking incomparabilities in favor of the left chain, and the induced canonical natural
   labeling `PaperLib.Combinatorics.skewCanonicalLabeling`.
3. **Alexandersson–Jal bijection and polynomial identities**: the descent-to-rook-cardinality
   bijection `PaperLib.Combinatorics.skewJordanHolderEquivNonNestingRook` between linear extensions
   in $\mathcal{L}(P, \omega_0)$ and non-nesting rook placements on $\lambda / \mu$, yielding
   $W_{P, \omega_0}(t) = W_P(t) = h^*(\mathcal{O}(P); t) = M_{\lambda / \mu}(t)$ over both
   $\mathbb{N}[X]$ and $\mathbb{R}[X]$.
4. **Concrete witnesses**: positive and negative witnesses for
   `PaperLib.Combinatorics.IsSkewTwoChainOrder` and exact evaluations on `YoungDiagram.staircase 1`
   and `staircase 2 / staircase 1`.

## Main declarations

- `PaperLib.Combinatorics.nonNestingRookPolyNat`,
  `PaperLib.Combinatorics.nonNestingRookPoly_eq_map_natCast`,
  `PaperLib.Combinatorics.coeff_nonNestingRookPolyNat`.
- `PaperLib.Combinatorics.SkewShapeBox`, `PaperLib.Combinatorics.SkewShapeBox.cells`,
  `PaperLib.Combinatorics.SkewShapeBox.lt_of_mem_outer`,
  `PaperLib.Combinatorics.IsSkewTwoChainOrder`, `PaperLib.Combinatorics.skewPosetLE`,
  `PaperLib.Combinatorics.skewTwoChainPartialOrder`, `PaperLib.Combinatorics.SkewPoset`,
  `PaperLib.Combinatorics.skewPosetEquivSum`, `PaperLib.Combinatorics.card_skewPoset`,
  `PaperLib.Combinatorics.skewShapeBoxEquivTwoChainOrder`,
  `PaperLib.Combinatorics.posetWidth_skewPoset_le_two`,
  `PaperLib.Combinatorics.posetWidth_skewPoset_eq_two_of_mem`,
  `PaperLib.Combinatorics.posetWidth_skewPoset_eq_two_of_nonempty`.
- `PaperLib.Combinatorics.skewLexOrder`, `PaperLib.Combinatorics.skewCanonicalLabeling`,
  `PaperLib.Combinatorics.skewCanonicalLabeling_lt_iff`,
  `PaperLib.Combinatorics.isNaturalLabeling_skewCanonicalLabeling`.
- `PaperLib.Combinatorics.skewJordanHolderEquivNonNestingRook`,
  `PaperLib.Combinatorics.descentCount_eq_card_skewJordanHolderEquivNonNestingRook`,
  `PaperLib.Combinatorics.posetEulerianPolyNat_skewPoset_eq_nonNestingRookPolyNat`,
  `PaperLib.Combinatorics.posetEulerianPoly_skewPoset_eq_nonNestingRookPoly`,
  `PaperLib.Combinatorics.canonicalPosetEulerianPolyNat_skewPoset_eq_nonNestingRookPolyNat`,
  `PaperLib.Combinatorics.canonicalPosetEulerianPoly_skewPoset_eq_nonNestingRookPoly`,
  `PaperLib.Combinatorics.orderPolytopeHStarPoly_skewPoset_eq_nonNestingRookPoly`.

## References

- R. P. Stanley, *Two poset polytopes*, Discrete & Computational Geometry **1** (1986), no. 1,
  9–23, DOI `10.1007/bf02187680`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 2011,
  DOI `10.1017/cbo9781139058520`.
- T. K. Petersen, *Eulerian Numbers*, Springer, New York, 2015,
  DOI `10.1007/978-1-4939-3091-3`.
- W. Y. C. Chen, E. Y. P. Deng, R. R. X. Du, R. P. Stanley, and C. H. Yan, *Crossings and
  nestings of matchings and partitions*, Trans. Amer. Math. Soc. **359** (2007), no. 4, 1555–1575,
  DOI `10.1090/s0002-9947-06-04210-3`.
-/

public section

open scoped Polynomial

namespace PaperLib

namespace Combinatorics

/-! ### Section 1: Natural-coefficient non-nesting rook polynomials -/

/-- The natural-coefficient non-nesting rook polynomial
$M_B(t) = \sum_{\rho \in \mathrm{NN}(B)} t^{|\rho|} \in \mathbb{N}[X]$. -/
@[expose] noncomputable def nonNestingRookPolyNat (B : Finset (ℕ × ℕ)) : ℕ[X] :=
  ∑ ρ ∈ nonNestingRookPlacements B, Polynomial.X ^ ρ.card

/-- Definitional unfolding of `PaperLib.Combinatorics.nonNestingRookPolyNat`. -/
theorem nonNestingRookPolyNat_def (B : Finset (ℕ × ℕ)) :
    nonNestingRookPolyNat B = ∑ ρ ∈ nonNestingRookPlacements B, Polynomial.X ^ ρ.card := rfl

/-- The real non-nesting rook polynomial is the image of
`PaperLib.Combinatorics.nonNestingRookPolyNat` under `Nat.castRingHom ℝ`. -/
theorem nonNestingRookPoly_eq_map_natCast (B : Finset (ℕ × ℕ)) :
    nonNestingRookPoly B = (nonNestingRookPolyNat B).map (Nat.castRingHom ℝ) := by
  rw [nonNestingRookPoly_def, nonNestingRookPolyNat_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun ρ _ ↦ by simp

@[simp]
theorem coeff_nonNestingRookPolyNat (B : Finset (ℕ × ℕ)) (k : ℕ) :
    (nonNestingRookPolyNat B).coeff k = nonNestingRookNumber B k := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff k) (nonNestingRookPoly_eq_map_natCast B)
  rw [coeff_nonNestingRookPoly, Polynomial.coeff_map] at h
  exact Nat.cast_injective (R := ℝ) h.symm

/-! ### Section 2: Bounded skew shapes and two-chain partial orders -/

private lemma lt_of_mem_youngDiagram_of_bounds {lam : YoungDiagram} {r c : ℕ}
    (hrow : lam.colLen 0 ≤ r) (hcol : lam.rowLen 0 ≤ c) {p : ℕ × ℕ} (hp : p ∈ lam) :
    p.1 < r ∧ p.2 < c :=
  ⟨(lam.lt_colLen_zero_of_mem hp).trans_le hrow,
    (YoungDiagram.mem_iff_lt_rowLen.mp
      (lam.up_left_mem (Nat.zero_le p.1) le_rfl hp)).trans_le hcol⟩

/-- A skew Young diagram $\lambda / \mu$ bounded inside an `r × c` bounding box, given by
`inner ≤ outer` with `outer.colLen 0 ≤ r` and `outer.rowLen 0 ≤ c`. -/
@[ext]
structure SkewShapeBox (r c : ℕ) where
  /-- Outer Young diagram $\lambda$. -/
  outer : YoungDiagram
  /-- Inner Young diagram $\mu \le \lambda$. -/
  inner : YoungDiagram
  /-- Inclusion $\mu \le \lambda$. -/
  inner_le_outer : inner ≤ outer
  /-- Row-count bound $\ell(\lambda) \le r$. -/
  outer_colLen_le : outer.colLen 0 ≤ r
  /-- Column-count bound $\lambda_0 \le c$. -/
  outer_rowLen_le : outer.rowLen 0 ≤ c

namespace SkewShapeBox

/-- The finite skew board $\lambda / \mu$ associated to `s : SkewShapeBox r c`. -/
@[expose] def cells {r c : ℕ} (s : SkewShapeBox r c) : Finset (ℕ × ℕ) :=
  YoungDiagram.skewCells s.inner s.outer

/-- Definitional unfolding of `PaperLib.Combinatorics.SkewShapeBox.cells`. -/
theorem cells_def {r c : ℕ} (s : SkewShapeBox r c) :
    s.cells = YoungDiagram.skewCells s.inner s.outer := rfl

@[simp, grind =]
theorem mem_cells {r c : ℕ} {s : SkewShapeBox r c} {p : ℕ × ℕ} :
    p ∈ s.cells ↔ p ∈ s.outer ∧ p ∉ s.inner :=
  YoungDiagram.mem_skewCells

/-- Every cell of `s.outer` lies inside `[0, r) × [0, c)`. -/
theorem lt_of_mem_outer {r c : ℕ} (s : SkewShapeBox r c) {p : ℕ × ℕ} (hp : p ∈ s.outer) :
    p.1 < r ∧ p.2 < c :=
  lt_of_mem_youngDiagram_of_bounds s.outer_colLen_le s.outer_rowLen_le hp

/-- Every cell of `s.cells` lies inside `[0, r) × [0, c)`. -/
theorem lt_of_mem_cells {r c : ℕ} (s : SkewShapeBox r c) {p : ℕ × ℕ} (hp : p ∈ s.cells) :
    p.1 < r ∧ p.2 < c :=
  s.lt_of_mem_outer (mem_cells.mp hp).1

end SkewShapeBox

/-- A partial order `p` on `Fin r ⊕ Fin c` is a **two-chain order** if its restrictions to the
left summand `Fin r` and right summand `Fin c` coincide with the canonical linear orders. -/
@[expose] def IsSkewTwoChainOrder (r c : ℕ) (p : PartialOrder (Fin r ⊕ Fin c)) : Prop :=
  (∀ a₁ a₂ : Fin r, p.le (Sum.inl a₁) (Sum.inl a₂) ↔ a₁ ≤ a₂) ∧
    (∀ b₁ b₂ : Fin c, p.le (Sum.inr b₁) (Sum.inr b₂) ↔ b₁ ≤ b₂)

/-- Definitional unfolding of `PaperLib.Combinatorics.IsSkewTwoChainOrder`. -/
theorem isSkewTwoChainOrder_def (r c : ℕ) (p : PartialOrder (Fin r ⊕ Fin c)) :
    IsSkewTwoChainOrder r c p ↔
      (∀ a₁ a₂ : Fin r, p.le (Sum.inl a₁) (Sum.inl a₂) ↔ a₁ ≤ a₂) ∧
        (∀ b₁ b₂ : Fin c, p.le (Sum.inr b₁) (Sum.inr b₂) ↔ b₁ ≤ b₂) := Iff.rfl

@[grind =]
theorem isSkewTwoChainOrder_iff {r c : ℕ} {p : PartialOrder (Fin r ⊕ Fin c)} :
    IsSkewTwoChainOrder r c p ↔
      (∀ a₁ a₂ : Fin r, p.le (Sum.inl a₁) (Sum.inl a₂) ↔ a₁ ≤ a₂) ∧
        (∀ b₁ b₂ : Fin c, p.le (Sum.inr b₁) (Sum.inr b₂) ↔ b₁ ≤ b₂) := Iff.rfl

/-- The two-chain relation on `Fin r ⊕ Fin c` associated to a pair of Young diagrams `(lam, mu)`:
`Sum.inl a` represents row `r - 1 - a.val` (from bottom to top) and `Sum.inr b` represents column
`b.val` (from left to right). -/
@[expose] def skewPosetLE (r c : ℕ) (lam mu : YoungDiagram) :
    Fin r ⊕ Fin c → Fin r ⊕ Fin c → Prop
  | Sum.inl a₁, Sum.inl a₂ => a₁ ≤ a₂
  | Sum.inr b₁, Sum.inr b₂ => b₁ ≤ b₂
  | Sum.inr b, Sum.inl a => (r - 1 - a.val, b.val) ∈ mu
  | Sum.inl a, Sum.inr b => (r - 1 - a.val, b.val) ∉ lam

@[simp, grind =]
theorem skewPosetLE_inl_inl (r c : ℕ) (lam mu : YoungDiagram) (a₁ a₂ : Fin r) :
    skewPosetLE r c lam mu (Sum.inl a₁) (Sum.inl a₂) ↔ a₁ ≤ a₂ := Iff.rfl

@[simp, grind =]
theorem skewPosetLE_inr_inr (r c : ℕ) (lam mu : YoungDiagram) (b₁ b₂ : Fin c) :
    skewPosetLE r c lam mu (Sum.inr b₁) (Sum.inr b₂) ↔ b₁ ≤ b₂ := Iff.rfl

@[simp, grind =]
theorem skewPosetLE_inr_inl (r c : ℕ) (lam mu : YoungDiagram) (b : Fin c) (a : Fin r) :
    skewPosetLE r c lam mu (Sum.inr b) (Sum.inl a) ↔ (r - 1 - a.val, b.val) ∈ mu := Iff.rfl

@[simp, grind =]
theorem skewPosetLE_inl_inr (r c : ℕ) (lam mu : YoungDiagram) (a : Fin r) (b : Fin c) :
    skewPosetLE r c lam mu (Sum.inl a) (Sum.inr b) ↔ (r - 1 - a.val, b.val) ∉ lam := Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.skewPosetLE`. -/
instance instDecidableRelSkewPosetLE (r c : ℕ) (lam mu : YoungDiagram) :
    DecidableRel (skewPosetLE r c lam mu)
  | Sum.inl a₁, Sum.inl a₂ => inferInstanceAs (Decidable (a₁ ≤ a₂))
  | Sum.inr b₁, Sum.inr b₂ => inferInstanceAs (Decidable (b₁ ≤ b₂))
  | Sum.inr b, Sum.inl a => inferInstanceAs (Decidable ((r - 1 - a.val, b.val) ∈ mu))
  | Sum.inl a, Sum.inr b => inferInstanceAs (Decidable ((r - 1 - a.val, b.val) ∉ lam))

/-- The two-chain partial order on `Fin r ⊕ Fin c` determined by `mu ≤ lam`. -/
@[expose, instance_reducible]
def skewTwoChainPartialOrder (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) :
    PartialOrder (Fin r ⊕ Fin c) where
  le := skewPosetLE r c lam mu
  lt x y := skewPosetLE r c lam mu x y ∧ ¬ skewPosetLE r c lam mu y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := by cases x <;> exact le_rfl
  le_trans x y z hxy hyz := by
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;> rcases z with a₃ | b₃
    · exact le_trans hxy hyz
    · have ha : a₁.val ≤ a₂.val := hxy
      exact fun hmem ↦ hyz (lam.up_left_mem (by omega) le_rfl hmem)
    · by_contra hlt
      have ha : a₃.val ≤ a₁.val := le_of_not_ge hlt
      exact hxy (lam.up_left_mem (by omega) le_rfl (h hyz))
    · exact fun hmem ↦ hxy (lam.up_left_mem le_rfl hyz hmem)
    · have ha : a₂.val ≤ a₃.val := hyz
      exact mu.up_left_mem (by omega) le_rfl hxy
    · by_contra hlt
      exact hyz (lam.up_left_mem le_rfl (le_of_not_ge hlt) (h hxy))
    · exact mu.up_left_mem le_rfl hxy hyz
    · exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
    · exact congrArg Sum.inl (le_antisymm hxy hyx)
    · exact absurd (h hyx) hxy
    · exact absurd (h hxy) hyx
    · exact congrArg Sum.inr (le_antisymm hxy hyx)

/-- `PaperLib.Combinatorics.skewTwoChainPartialOrder` restricts to the canonical chains on
`Fin r` and `Fin c`. -/
theorem isSkewTwoChainOrder_skewTwoChainPartialOrder (r c : ℕ) (lam mu : YoungDiagram)
    (h : mu ≤ lam) :
    IsSkewTwoChainOrder r c (skewTwoChainPartialOrder r c lam mu h) :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- The width-at-most-two poset $P(\lambda / \mu)$ on `Fin r ⊕ Fin c` associated to a skew pair
`mu ≤ lam`. -/
@[ext]
structure SkewPoset (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) where
  /-- Underlying element of the disjoint union of the row chain `Fin r` and column chain `Fin c`. -/
  val : Fin r ⊕ Fin c

/-- Underlying bijection between `SkewPoset r c lam mu h` and `Fin r ⊕ Fin c`. -/
@[expose] def skewPosetEquivSum (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) :
    SkewPoset r c lam mu h ≃ Fin r ⊕ Fin c where
  toFun := SkewPoset.val
  invFun := SkewPoset.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem skewPosetEquivSum_apply (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam)
    (x : SkewPoset r c lam mu h) :
    skewPosetEquivSum r c lam mu h x = x.val := rfl

@[simp, grind =]
theorem skewPosetEquivSum_symm_apply (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam)
    (u : Fin r ⊕ Fin c) :
    (skewPosetEquivSum r c lam mu h).symm u = ⟨u⟩ := rfl

/-- Decidable equality on `PaperLib.Combinatorics.SkewPoset`. -/
instance instDecidableEqSkewPoset (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) :
    DecidableEq (SkewPoset r c lam mu h) :=
  (skewPosetEquivSum r c lam mu h).decidableEq

/-- `Fintype` structure on `PaperLib.Combinatorics.SkewPoset`. -/
instance instFintypeSkewPoset (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) :
    Fintype (SkewPoset r c lam mu h) :=
  Fintype.ofEquiv (Fin r ⊕ Fin c) (skewPosetEquivSum r c lam mu h).symm

/-- The cardinality of `SkewPoset r c lam mu h` is `r + c`. -/
@[simp, grind =]
theorem card_skewPoset (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) :
    Fintype.card (SkewPoset r c lam mu h) = r + c := by
  rw [Fintype.card_congr (skewPosetEquivSum r c lam mu h), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

/-- Canonical partial order on `PaperLib.Combinatorics.SkewPoset`. -/
instance instPartialOrderSkewPoset (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) :
    PartialOrder (SkewPoset r c lam mu h) where
  le x y := skewPosetLE r c lam mu x.val y.val
  lt x y := skewPosetLE r c lam mu x.val y.val ∧ ¬ skewPosetLE r c lam mu y.val x.val
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := (skewTwoChainPartialOrder r c lam mu h).le_refl x.val
  le_trans x y z := (skewTwoChainPartialOrder r c lam mu h).le_trans x.val y.val z.val
  le_antisymm x y hxy hyx :=
    SkewPoset.ext ((skewTwoChainPartialOrder r c lam mu h).le_antisymm x.val y.val hxy hyx)

/-- Decidable `≤` on `PaperLib.Combinatorics.SkewPoset`. -/
instance instDecidableLESkewPoset (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) :
    DecidableLE (SkewPoset r c lam mu h) :=
  fun x y ↦ instDecidableRelSkewPosetLE r c lam mu x.val y.val

/-- Characterization of `≤` on `PaperLib.Combinatorics.SkewPoset` via
`PaperLib.Combinatorics.skewPosetLE`. -/
theorem skewPoset_le_iff {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    {x y : SkewPoset r c lam mu h} :
    x ≤ y ↔ skewPosetLE r c lam mu x.val y.val := Iff.rfl

@[simp, grind =]
theorem skewPoset_inl_le_inl {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam} (a₁ a₂ : Fin r) :
    (⟨Sum.inl a₁⟩ : SkewPoset r c lam mu h) ≤ ⟨Sum.inl a₂⟩ ↔ a₁ ≤ a₂ := Iff.rfl

@[simp, grind =]
theorem skewPoset_inr_le_inr {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam} (b₁ b₂ : Fin c) :
    (⟨Sum.inr b₁⟩ : SkewPoset r c lam mu h) ≤ ⟨Sum.inr b₂⟩ ↔ b₁ ≤ b₂ := Iff.rfl

@[simp, grind =]
theorem skewPoset_inr_le_inl {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    (b : Fin c) (a : Fin r) :
    (⟨Sum.inr b⟩ : SkewPoset r c lam mu h) ≤ ⟨Sum.inl a⟩ ↔ (r - 1 - a.val, b.val) ∈ mu := Iff.rfl

@[simp, grind =]
theorem skewPoset_inl_le_inr {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    (a : Fin r) (b : Fin c) :
    (⟨Sum.inl a⟩ : SkewPoset r c lam mu h) ≤ ⟨Sum.inr b⟩ ↔ (r - 1 - a.val, b.val) ∉ lam := Iff.rfl

@[simp, grind =]
theorem skewPoset_inl_lt_inl {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam} (a₁ a₂ : Fin r) :
    (⟨Sum.inl a₁⟩ : SkewPoset r c lam mu h) < ⟨Sum.inl a₂⟩ ↔ a₁ < a₂ :=
  lt_iff_le_not_ge.symm

@[simp, grind =]
theorem skewPoset_inr_lt_inr {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam} (b₁ b₂ : Fin c) :
    (⟨Sum.inr b₁⟩ : SkewPoset r c lam mu h) < ⟨Sum.inr b₂⟩ ↔ b₁ < b₂ :=
  lt_iff_le_not_ge.symm

/-- Two elements from opposite chains of `SkewPoset r c lam mu h` are incomparable if and only if
the corresponding cell `(r - 1 - a.val, b.val)` belongs to the skew board
`YoungDiagram.skewCells mu lam`. -/
theorem skewPoset_incomparable_iff {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    (a : Fin r) (b : Fin c) :
    (¬ (⟨Sum.inl a⟩ : SkewPoset r c lam mu h) ≤ ⟨Sum.inr b⟩ ∧
      ¬ (⟨Sum.inr b⟩ : SkewPoset r c lam mu h) ≤ ⟨Sum.inl a⟩) ↔
      (r - 1 - a.val, b.val) ∈ YoungDiagram.skewCells mu lam := by
  simp [YoungDiagram.mem_skewCells]

private noncomputable def innerOfTwoChainOrder {r c : ℕ}
    (p : PartialOrder (Fin r ⊕ Fin c)) (hp : IsSkewTwoChainOrder r c p) : YoungDiagram := by
  classical
  exact
    { cells := (Finset.range r ×ˢ Finset.range c).filter fun q ↦
        ∃ hq : q.1 < r ∧ q.2 < c,
          p.le (Sum.inr ⟨q.2, hq.2⟩) (Sum.inl ⟨r - 1 - q.1, by omega⟩)
      isLowerSet := by
        rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hcell
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hcell ⊢
        obtain ⟨⟨hi₂, hj₂⟩, _, hle⟩ := hcell
        have hi₁ : i₁ < r := lt_of_le_of_lt hi hi₂
        have hj₁ : j₁ < c := lt_of_le_of_lt hj hj₂
        refine ⟨⟨hi₁, hj₁⟩, ⟨hi₁, hj₁⟩, ?_⟩
        exact p.le_trans _ _ _ (p.le_trans _ _ _ ((hp.2 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩).mpr hj) hle)
          ((hp.1 ⟨r - 1 - i₂, by omega⟩ ⟨r - 1 - i₁, by omega⟩).mpr
            (Fin.mk_le_mk.mpr (by omega))) }

private lemma mem_innerOfTwoChainOrder {r c : ℕ}
    (p : PartialOrder (Fin r ⊕ Fin c)) (hp : IsSkewTwoChainOrder r c p) (q : ℕ × ℕ) :
    q ∈ innerOfTwoChainOrder p hp ↔
      ∃ hq : q.1 < r ∧ q.2 < c,
        p.le (Sum.inr ⟨q.2, hq.2⟩) (Sum.inl ⟨r - 1 - q.1, by omega⟩) := by
  classical
  change q ∈ (innerOfTwoChainOrder p hp).cells ↔ _
  simp only [innerOfTwoChainOrder, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hq, hle⟩ ↦ ⟨hq, hq, hle⟩⟩

private noncomputable def outerOfTwoChainOrder {r c : ℕ}
    (p : PartialOrder (Fin r ⊕ Fin c)) (hp : IsSkewTwoChainOrder r c p) : YoungDiagram := by
  classical
  exact
    { cells := (Finset.range r ×ˢ Finset.range c).filter fun q ↦
        ∃ hq : q.1 < r ∧ q.2 < c,
          ¬ p.le (Sum.inl ⟨r - 1 - q.1, by omega⟩) (Sum.inr ⟨q.2, hq.2⟩)
      isLowerSet := by
        rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hcell
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hcell ⊢
        obtain ⟨⟨hi₂, hj₂⟩, _, hnle⟩ := hcell
        have hi₁ : i₁ < r := lt_of_le_of_lt hi hi₂
        have hj₁ : j₁ < c := lt_of_le_of_lt hj hj₂
        refine ⟨⟨hi₁, hj₁⟩, ⟨hi₁, hj₁⟩, fun hle ↦ hnle ?_⟩
        exact p.le_trans _ _ _
          (p.le_trans _ _ _
            ((hp.1 ⟨r - 1 - i₂, by omega⟩ ⟨r - 1 - i₁, by omega⟩).mpr
              (Fin.mk_le_mk.mpr (by omega))) hle)
          ((hp.2 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩).mpr hj) }

private lemma mem_outerOfTwoChainOrder {r c : ℕ}
    (p : PartialOrder (Fin r ⊕ Fin c)) (hp : IsSkewTwoChainOrder r c p) (q : ℕ × ℕ) :
    q ∈ outerOfTwoChainOrder p hp ↔
      ∃ hq : q.1 < r ∧ q.2 < c,
        ¬ p.le (Sum.inl ⟨r - 1 - q.1, by omega⟩) (Sum.inr ⟨q.2, hq.2⟩) := by
  classical
  change q ∈ (outerOfTwoChainOrder p hp).cells ↔ _
  simp only [outerOfTwoChainOrder, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hq, hle⟩ ↦ ⟨hq, hq, hle⟩⟩

private noncomputable def skewShapeBoxOfTwoChainOrder {r c : ℕ}
    (p : PartialOrder (Fin r ⊕ Fin c)) (hp : IsSkewTwoChainOrder r c p) : SkewShapeBox r c where
  outer := outerOfTwoChainOrder p hp
  inner := innerOfTwoChainOrder p hp
  inner_le_outer q hq := by
    obtain ⟨hb, hle⟩ := (mem_innerOfTwoChainOrder p hp q).mp hq
    exact (mem_outerOfTwoChainOrder p hp q).mpr
      ⟨hb, fun hge ↦ Sum.inl_ne_inr (p.le_antisymm _ _ hge hle)⟩
  outer_colLen_le := by
    by_contra hlt
    have hmem : (r, 0) ∈ outerOfTwoChainOrder p hp :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hlt)
    exact lt_irrefl r ((mem_outerOfTwoChainOrder p hp (r, 0)).mp hmem).1.1
  outer_rowLen_le := by
    by_contra hlt
    have hmem : (0, c) ∈ outerOfTwoChainOrder p hp :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hlt)
    exact lt_irrefl c ((mem_outerOfTwoChainOrder p hp (0, c)).mp hmem).1.2

/-- Bijective correspondence between skew Young diagrams bounded inside `r × c` and partial orders
on `Fin r ⊕ Fin c` extending the canonical linear orders on the two chains `Fin r` and `Fin c`. -/
noncomputable def skewShapeBoxEquivTwoChainOrder (r c : ℕ) :
    SkewShapeBox r c ≃ { p : PartialOrder (Fin r ⊕ Fin c) // IsSkewTwoChainOrder r c p } where
  toFun s :=
    ⟨skewTwoChainPartialOrder r c s.outer s.inner s.inner_le_outer,
      isSkewTwoChainOrder_skewTwoChainPartialOrder r c s.outer s.inner s.inner_le_outer⟩
  invFun p := skewShapeBoxOfTwoChainOrder p.1 p.2
  left_inv s := by
    ext ⟨i, j⟩
    · simp only [skewShapeBoxOfTwoChainOrder, YoungDiagram.mem_cells, mem_outerOfTwoChainOrder]
      refine ⟨fun ⟨⟨hi, _⟩, hnot⟩ ↦ ?_, fun hmem ↦ ?_⟩
      · change ¬ ((r - 1 - (r - 1 - i), j) ∉ s.outer) at hnot
        rwa [show r - 1 - (r - 1 - i) = i by omega, not_not] at hnot
      · have ⟨hi, hj⟩ := s.lt_of_mem_outer hmem
        refine ⟨⟨hi, hj⟩, ?_⟩
        change ¬ ((r - 1 - (r - 1 - i), j) ∉ s.outer)
        rwa [show r - 1 - (r - 1 - i) = i by omega, not_not]
    · simp only [skewShapeBoxOfTwoChainOrder, YoungDiagram.mem_cells, mem_innerOfTwoChainOrder]
      refine ⟨fun ⟨⟨hi, _⟩, hle⟩ ↦ ?_, fun hmem ↦ ?_⟩
      · change (r - 1 - (r - 1 - i), j) ∈ s.inner at hle
        rwa [show r - 1 - (r - 1 - i) = i by omega] at hle
      · have ⟨hi, hj⟩ := s.lt_of_mem_outer (s.inner_le_outer hmem)
        refine ⟨⟨hi, hj⟩, ?_⟩
        change (r - 1 - (r - 1 - i), j) ∈ s.inner
        rwa [show r - 1 - (r - 1 - i) = i by omega]
  right_inv p := by
    rcases p with ⟨p, hp⟩
    refine Subtype.ext (PartialOrder.ext fun x y ↦ ?_)
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
    · exact (hp.1 a₁ a₂).symm
    · change (r - 1 - a₁.val, b₂.val) ∉ outerOfTwoChainOrder p hp ↔ p.le (Sum.inl a₁) (Sum.inr b₂)
      rw [mem_outerOfTwoChainOrder p hp]
      have ha : (⟨r - 1 - (r - 1 - a₁.val), by omega⟩ : Fin r) = a₁ := Fin.ext (by dsimp; omega)
      exact ⟨fun hnot ↦ by_contra fun h ↦ hnot ⟨⟨by omega, b₂.isLt⟩, by rwa [ha]⟩,
        fun h ⟨_, hnot⟩ ↦ hnot (by rwa [ha])⟩
    · change (r - 1 - a₂.val, b₁.val) ∈ innerOfTwoChainOrder p hp ↔ p.le (Sum.inr b₁) (Sum.inl a₂)
      rw [mem_innerOfTwoChainOrder p hp]
      have ha : (⟨r - 1 - (r - 1 - a₂.val), by omega⟩ : Fin r) = a₂ := Fin.ext (by dsimp; omega)
      exact ⟨fun ⟨_, hle⟩ ↦ by rwa [ha] at hle, fun hle ↦ ⟨⟨by omega, b₁.isLt⟩, by rwa [ha]⟩⟩
    · exact (hp.2 b₁ b₂).symm

@[simp]
theorem skewShapeBoxEquivTwoChainOrder_apply_val (r c : ℕ) (s : SkewShapeBox r c) :
    (skewShapeBoxEquivTwoChainOrder r c s).1 =
      skewTwoChainPartialOrder r c s.outer s.inner s.inner_le_outer := by
  unfold skewShapeBoxEquivTwoChainOrder; rfl

/-- Membership characterization for the outer diagram recovered from a two-chain partial order. -/
theorem skewShapeBoxEquivTwoChainOrder_symm_mem_outer {r c : ℕ}
    (p : { p : PartialOrder (Fin r ⊕ Fin c) // IsSkewTwoChainOrder r c p }) (q : ℕ × ℕ) :
    q ∈ ((skewShapeBoxEquivTwoChainOrder r c).symm p).outer ↔
      ∃ hq : q.1 < r ∧ q.2 < c,
        ¬ p.1.le (Sum.inl ⟨r - 1 - q.1, by omega⟩) (Sum.inr ⟨q.2, hq.2⟩) :=
  mem_outerOfTwoChainOrder p.1 p.2 q

/-- Membership characterization for the inner diagram recovered from a two-chain partial order. -/
theorem skewShapeBoxEquivTwoChainOrder_symm_mem_inner {r c : ℕ}
    (p : { p : PartialOrder (Fin r ⊕ Fin c) // IsSkewTwoChainOrder r c p }) (q : ℕ × ℕ) :
    q ∈ ((skewShapeBoxEquivTwoChainOrder r c).symm p).inner ↔
      ∃ hq : q.1 < r ∧ q.2 < c,
        p.1.le (Sum.inr ⟨q.2, hq.2⟩) (Sum.inl ⟨r - 1 - q.1, by omega⟩) :=
  mem_innerOfTwoChainOrder p.1 p.2 q

/-- Every `SkewPoset r c lam mu h` is covered by two chains and therefore has width at most `2`. -/
theorem posetWidth_skewPoset_le_two (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) :
    Order.posetWidth (SkewPoset r c lam mu h) ≤ 2 := by
  let C₁ : Set (SkewPoset r c lam mu h) := {x | ∃ a : Fin r, x.val = Sum.inl a}
  let C₂ : Set (SkewPoset r c lam mu h) := {x | ∃ b : Fin c, x.val = Sum.inr b}
  have hC₁ : IsChain (· ≤ ·) C₁ := by
    rintro ⟨u⟩ ⟨a₁, rfl⟩ ⟨v⟩ ⟨a₂, rfl⟩ _; exact le_total a₁ a₂
  have hC₂ : IsChain (· ≤ ·) C₂ := by
    rintro ⟨u⟩ ⟨b₁, rfl⟩ ⟨v⟩ ⟨b₂, rfl⟩ _; exact le_total b₁ b₂
  refine Order.posetWidth_le_two_of_union_two_chains hC₁ hC₂ ?_
  ext ⟨u⟩; cases u <;> simp [C₁, C₂]

/-- If the skew board `YoungDiagram.skewCells mu lam` contains a cell inside `[0, r) × [0, c)`,
then `SkewPoset r c lam mu h` has width exactly `2`. -/
theorem posetWidth_skewPoset_eq_two_of_mem {r c : ℕ} {lam mu : YoungDiagram} (h : mu ≤ lam)
    {p : ℕ × ℕ} (hp : p ∈ YoungDiagram.skewCells mu lam) (hr : p.1 < r) (hc : p.2 < c) :
    Order.posetWidth (SkewPoset r c lam mu h) = 2 := by
  refine le_antisymm (posetWidth_skewPoset_le_two r c lam mu h) ?_
  let a : Fin r := ⟨r - 1 - p.1, by omega⟩
  let b : Fin c := ⟨p.2, hc⟩
  let x : SkewPoset r c lam mu h := ⟨Sum.inl a⟩
  let y : SkewPoset r c lam mu h := ⟨Sum.inr b⟩
  have hxy : x ≠ y := fun heq ↦ Sum.inl_ne_inr (congrArg SkewPoset.val heq)
  have hinc : ¬ x ≤ y ∧ ¬ y ≤ x := by
    rw [skewPoset_incomparable_iff a b, show r - 1 - a.val = p.1 by dsimp [a]; omega]
    exact hp
  have hanti : IsAntichain (· ≤ ·) (({x, y} : Finset (SkewPoset r c lam mu h)) :
      Set (SkewPoset r c lam mu h)) := by
    intro u hu v hv hne hle
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hne rfl
    · exact hinc.1 hle
    · exact hinc.2 hle
    · exact hne rfl
  exact (Finset.card_pair hxy) ▸ Order.card_le_posetWidth_of_isAntichain hanti

/-- If `lam` fits inside `r × c` and `YoungDiagram.skewCells mu lam` is nonempty, then
`SkewPoset r c lam mu h` has width exactly `2`. -/
theorem posetWidth_skewPoset_eq_two_of_nonempty {r c : ℕ} {lam mu : YoungDiagram} (h : mu ≤ lam)
    (hrow : lam.colLen 0 ≤ r) (hcol : lam.rowLen 0 ≤ c)
    (hne : (YoungDiagram.skewCells mu lam).Nonempty) :
    Order.posetWidth (SkewPoset r c lam mu h) = 2 := by
  obtain ⟨p, hp⟩ := hne
  have hbd := lt_of_mem_youngDiagram_of_bounds hrow hcol (YoungDiagram.mem_skewCells.mp hp).1
  exact posetWidth_skewPoset_eq_two_of_mem h hp hbd.1 hbd.2

/-! ### Section 3: Canonical linear extension and natural labeling -/

/-- The canonical linear order on `SkewPoset r c mu mu le_rfl`, breaking all incomparabilities
of `SkewPoset r c lam mu h` in favor of `Sum.inl < Sum.inr`. -/
@[expose, instance_reducible]
def skewLexOrder (r c : ℕ) (mu : YoungDiagram) : LinearOrder (SkewPoset r c mu mu le_rfl) :=
  { instPartialOrderSkewPoset r c mu mu le_rfl with
    le_total := fun x y ↦ by
      rcases x with ⟨a₁ | b₁⟩ <;> rcases y with ⟨a₂ | b₂⟩
      · exact le_total a₁ a₂
      · exact (em ((r - 1 - a₁.val, b₂.val) ∈ mu)).symm
      · exact em ((r - 1 - a₂.val, b₁.val) ∈ mu)
      · exact le_total b₁ b₂
    toDecidableLE := instDecidableLESkewPoset r c mu mu le_rfl }

private lemma skewLexOrder_lt_iff {r c : ℕ} {mu : YoungDiagram}
    {x y : SkewPoset r c mu mu le_rfl} :
    (skewLexOrder r c mu).lt x y ↔
      match x.val, y.val with
      | Sum.inl a₁, Sum.inl a₂ => a₁ < a₂
      | Sum.inr b₁, Sum.inr b₂ => b₁ < b₂
      | Sum.inr b, Sum.inl a => (r - 1 - a.val, b.val) ∈ mu
      | Sum.inl a, Sum.inr b => (r - 1 - a.val, b.val) ∉ mu := by
  rcases x with ⟨a₁ | b₁⟩ <;> rcases y with ⟨a₂ | b₂⟩
  · exact lt_iff_le_not_ge.symm
  · exact and_self_iff
  · change ((r - 1 - a₂.val, b₁.val) ∈ mu ∧ ¬ (r - 1 - a₂.val, b₁.val) ∉ mu) ↔ _
    simp
  · exact lt_iff_le_not_ge.symm

private lemma skewLexOrder_lt_of_skewPoset_lt {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    {x y : SkewPoset r c lam mu h} (hxy : x < y) :
    (skewLexOrder r c mu).lt ⟨x.val⟩ ⟨y.val⟩ := by
  rw [skewLexOrder_lt_iff]
  rcases x with ⟨a₁ | b₁⟩ <;> rcases y with ⟨a₂ | b₂⟩
  · exact (skewPoset_inl_lt_inl a₁ a₂).mp hxy
  · exact fun hmem ↦ hxy.1 (h hmem)
  · exact hxy.1
  · exact (skewPoset_inr_lt_inr b₁ b₂).mp hxy

private noncomputable def skewLexOrderIsoFin (r c : ℕ) (mu : YoungDiagram) :
    SkewPoset r c mu mu le_rfl ≃ Fin (r + c) :=
  let _ : LinearOrder (SkewPoset r c mu mu le_rfl) := skewLexOrder r c mu
  (Fintype.orderIsoFinOfCardEq (SkewPoset r c mu mu le_rfl)
    (card_skewPoset r c mu mu le_rfl)).symm.toEquiv

private lemma skewLexOrderIsoFin_lt_iff {r c : ℕ} {mu : YoungDiagram}
    {x y : SkewPoset r c mu mu le_rfl} :
    skewLexOrderIsoFin r c mu x < skewLexOrderIsoFin r c mu y ↔
      (skewLexOrder r c mu).lt x y := by
  let _ : LinearOrder (SkewPoset r c mu mu le_rfl) := skewLexOrder r c mu
  exact (Fintype.orderIsoFinOfCardEq (SkewPoset r c mu mu le_rfl)
    (card_skewPoset r c mu mu le_rfl)).symm.lt_iff_lt

/-- The canonical natural labeling $\omega_0 : P(\lambda / \mu) \simeq \mathrm{Fin}(r + c)$
induced by `PaperLib.Combinatorics.skewLexOrder`. -/
noncomputable def skewCanonicalLabeling (r c : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam) :
    SkewPoset r c lam mu h ≃ Fin (r + c) :=
  ((skewPosetEquivSum r c lam mu h).trans (skewPosetEquivSum r c mu mu le_rfl).symm).trans
    (skewLexOrderIsoFin r c mu)

/-- Strict-order characterization of `PaperLib.Combinatorics.skewCanonicalLabeling` via
`PaperLib.Combinatorics.skewLexOrder`. -/
theorem skewCanonicalLabeling_lt_iff {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    {x y : SkewPoset r c lam mu h} :
    skewCanonicalLabeling r c lam mu h x < skewCanonicalLabeling r c lam mu h y ↔
      (skewLexOrder r c mu).lt ⟨x.val⟩ ⟨y.val⟩ :=
  skewLexOrderIsoFin_lt_iff

/-- `PaperLib.Combinatorics.skewCanonicalLabeling` is a natural labeling of
`SkewPoset r c lam mu h`. -/
theorem isNaturalLabeling_skewCanonicalLabeling (r c : ℕ) (lam mu : YoungDiagram)
    (h : mu ≤ lam) :
    Order.IsNaturalLabeling (skewCanonicalLabeling r c lam mu h) :=
  fun _ _ hxy ↦ skewCanonicalLabeling_lt_iff.mpr (skewLexOrder_lt_of_skewPoset_lt hxy)

/-! ### Section 4: Alexandersson–Jal bijection and polynomial identities -/

private def IsSkewRowBound (r : ℕ) (lam mu : YoungDiagram) (x : Fin r → ℕ) : Prop :=
  Antitone x ∧ ∀ i : Fin r, mu.rowLen i.val ≤ x i ∧ x i ≤ lam.rowLen i.val

private def rowLowerThreshold (r : ℕ) (mu : YoungDiagram) (x : Fin r → ℕ) (i : Fin r) : ℕ :=
  max (mu.rowLen i.val) (if h : i.val + 1 < r then x ⟨i.val + 1, h⟩ else 0)

private def jumpRows (r : ℕ) (mu : YoungDiagram) (x : Fin r → ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ rowLowerThreshold r mu x i < x i

private def rooksOfRowBound (r : ℕ) (mu : YoungDiagram) (x : Fin r → ℕ) : Finset (ℕ × ℕ) :=
  (jumpRows r mu x).image fun i ↦ (i.val, x i - 1)

private lemma card_filter_lt_eq_val {α : Type*} [Fintype α] {n : ℕ} (τ : α ≃ Fin n) (u : α) :
    (Finset.univ.filter fun v : α ↦ τ v < τ u).card = (τ u).val := by
  classical
  have hmap : (Finset.univ.filter fun v : α ↦ τ v < τ u).image τ =
      Finset.univ.filter fun k : Fin n ↦ k < τ u := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv, hvk⟩ ↦ hvk ▸ hv, fun hk ↦ ⟨τ.symm k, by simpa using hk, by simp⟩⟩
  rw [← Finset.card_image_of_injective _ τ.injective, hmap]
  have hval : ((Finset.univ.filter fun k : Fin n ↦ k < τ u).image Fin.val) =
      Finset.range (τ u).val := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ hk, fun hm ↦ ⟨⟨m, lt_trans hm (τ u).isLt⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range]

private lemma card_filter_fin_lt {n : ℕ} (a : Fin n) :
    (Finset.univ.filter fun a' : Fin n ↦ a' < a).card = a.val := by
  have himg : ((Finset.univ.filter fun a' : Fin n ↦ a' < a).image Fin.val) =
      Finset.range a.val := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Fin.lt_def]
    exact ⟨fun ⟨_, h, hm⟩ ↦ hm ▸ h, fun hm ↦ ⟨⟨m, lt_trans hm a.isLt⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma card_filter_fin_le {n : ℕ} (a : Fin n) :
    (Finset.univ.filter fun a' : Fin n ↦ a' ≤ a).card = a.val + 1 := by
  have himg : ((Finset.univ.filter fun a' : Fin n ↦ a' ≤ a).image Fin.val) =
      Finset.range (a.val + 1) := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Fin.le_def]
    exact ⟨fun ⟨a', ha', h⟩ ↦ by omega, fun hm ↦ ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma card_filter_fin_le_of_monotone {r : ℕ} {f : Fin r → ℕ} (hf : Monotone f)
    {b : ℕ} {a : Fin r} :
    (b < f a → (Finset.univ.filter fun a' : Fin r ↦ f a' ≤ b).card ≤ a.val) ∧
      (f a ≤ b → a.val + 1 ≤ (Finset.univ.filter fun a' : Fin r ↦ f a' ≤ b).card) := by
  refine ⟨fun hlt ↦ (Finset.card_le_card fun a' ha' ↦ ?_).trans (card_filter_fin_lt a).le,
    fun hle ↦ (card_filter_fin_le a) ▸ Finset.card_le_card fun a' ha' ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
    by_contra hge
    have h1 : f a ≤ f a' := hf (le_of_not_gt hge)
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
    exact (hf ha').trans hle

private lemma card_filter_lt_of_naturalLabeling_inl {r c : ℕ} {lam mu : YoungDiagram}
    {h : mu ≤ lam} {τ : SkewPoset r c lam mu h ≃ Fin (r + c)}
    (hτ : Order.IsNaturalLabeling τ) (a : Fin r) :
    (τ ⟨Sum.inl a⟩).val =
      a.val + (Finset.univ.filter fun b : Fin c ↦ τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl a⟩).card := by
  rw [← card_filter_lt_eq_val τ ⟨Sum.inl a⟩]
  have hpart :
      (Finset.univ.filter fun v : SkewPoset r c lam mu h ↦ τ v < τ ⟨Sum.inl a⟩) =
        ((Finset.univ.filter fun a' : Fin r ↦ a' < a).image fun a' ↦ ⟨Sum.inl a'⟩) ∪
          ((Finset.univ.filter fun b : Fin c ↦ τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl a⟩).image
            fun b ↦ ⟨Sum.inr b⟩) := by
    ext ⟨u⟩; rcases u with a' | b
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        SkewPoset.mk.injEq, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
        exists_eq_right]
      exact ⟨fun hlt ↦ by_contra fun hge ↦
          not_lt_of_ge (hτ.monotone ((skewPoset_inl_le_inl a a').mpr (le_of_not_gt hge))) hlt,
        fun hlt ↦ hτ ((skewPoset_inl_lt_inl a' a).mpr hlt)⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        SkewPoset.mk.injEq, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq,
        exists_eq_right]
  have hdisj :
      Disjoint ((Finset.univ.filter fun a' : Fin r ↦ a' < a).image fun a' : Fin r ↦
          (⟨Sum.inl a'⟩ : SkewPoset r c lam mu h))
        ((Finset.univ.filter fun b : Fin c ↦ τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl a⟩).image fun b : Fin c ↦
          (⟨Sum.inr b⟩ : SkewPoset r c lam mu h)) := by
    rw [Finset.disjoint_left]
    intro _ hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨_, _, heq⟩
    exact Sum.inr_ne_inl (congrArg SkewPoset.val heq)
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ heq ↦ Sum.inl.inj (congrArg SkewPoset.val heq)),
    Finset.card_image_of_injective _ (fun _ _ heq ↦ Sum.inr.inj (congrArg SkewPoset.val heq)),
    card_filter_fin_lt]

private lemma rowBound_of_naturalLabeling_lt_iff {r c : ℕ} {lam mu : YoungDiagram}
    {h : mu ≤ lam} {τ : SkewPoset r c lam mu h ≃ Fin (r + c)}
    (hτ : Order.IsNaturalLabeling τ) (a : Fin r) (b : Fin c) :
    τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl a⟩ ↔
      b.val < (Finset.univ.filter fun b' : Fin c ↦ τ ⟨Sum.inr b'⟩ < τ ⟨Sum.inl a⟩).card := by
  set S : Finset (Fin c) := Finset.univ.filter fun b' : Fin c ↦ τ ⟨Sum.inr b'⟩ < τ ⟨Sum.inl a⟩
  have hdown : ∀ b₁ b₂ : Fin c, b₁ ≤ b₂ → b₂ ∈ S → b₁ ∈ S := fun b₁ b₂ hle hb₂ ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb₂ ⊢
    exact lt_of_le_of_lt (hτ.monotone ((skewPoset_inr_le_inr b₁ b₂).mpr hle)) hb₂
  refine ⟨fun hb ↦ ?_, fun hlt ↦ by_contra fun hnot ↦ ?_⟩
  · have hle := (card_filter_fin_le b) ▸ Finset.card_le_card
      (s := Finset.univ.filter fun b' : Fin c ↦ b' ≤ b) (t := S) fun b' hb' ↦
        hdown b' b (Finset.mem_filter.mp hb').2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
    omega
  · have hsub : S ⊆ Finset.univ.filter fun b' : Fin c ↦ b' < b := fun b' hb' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      exact hnot (Finset.mem_filter.mp (hdown b b' (le_of_not_gt hge) hb')).2
    have hle := (Finset.card_le_card hsub).trans (card_filter_fin_lt b).le
    omega

private lemma isSkewRowBound_of_naturalLabeling {r c : ℕ} {lam mu : YoungDiagram}
    {h : mu ≤ lam} (hcol : lam.rowLen 0 ≤ c)
    {τ : SkewPoset r c lam mu h ≃ Fin (r + c)} (hτ : Order.IsNaturalLabeling τ) :
    IsSkewRowBound r lam mu fun i : Fin r ↦
      (τ ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).val - (r - 1 - i.val) := by
  have hcnt : ∀ i : Fin r,
      (τ ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).val - (r - 1 - i.val) =
        (Finset.univ.filter fun b : Fin c ↦
          τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).card := fun i ↦ by
    have hval := card_filter_lt_of_naturalLabeling_inl hτ ⟨r - 1 - i.val, by omega⟩
    dsimp only at hval; omega
  refine ⟨fun i₁ i₂ hi ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · dsimp only; rw [hcnt i₁, hcnt i₂]
    refine Finset.card_le_card fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_of_lt_of_le hb (hτ.monotone ((skewPoset_inl_le_inl _ _).mpr
      (Fin.mk_le_mk.mpr (by have : i₁.val ≤ i₂.val := hi; omega))))
  · dsimp only; rw [hcnt i]
    by_contra hlt
    set k := (Finset.univ.filter fun b : Fin c ↦
      τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).card
    have hmem : (i.val, k) ∈ mu := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hlt)
    have hkc : k < c := (YoungDiagram.mem_iff_lt_rowLen.mp
      (lam.up_left_mem (Nat.zero_le i.val) le_rfl (h hmem))).trans_le hcol
    let b : Fin c := ⟨k, hkc⟩
    have hlt_poset : (⟨Sum.inr b⟩ : SkewPoset r c lam mu h) <
        ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩ := by
      have hsub : r - 1 - (r - 1 - i.val) = i.val := by omega
      rw [lt_iff_le_not_ge, skewPoset_inr_le_inl, skewPoset_inl_le_inr, not_not]
      exact ⟨by simpa only [hsub] using hmem, by simpa only [hsub] using h hmem⟩
    exact lt_irrefl k
      ((rowBound_of_naturalLabeling_lt_iff hτ ⟨r - 1 - i.val, by omega⟩ b).mp (hτ hlt_poset))
  · dsimp only; rw [hcnt i]
    by_contra hlt
    set k := (Finset.univ.filter fun b : Fin c ↦
      τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).card
    have hk_le : lam.rowLen i.val < k := Nat.lt_of_not_ge hlt
    have hk_c : k ≤ c := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin c)
    let b : Fin c := ⟨lam.rowLen i.val, lt_of_lt_of_le hk_le hk_c⟩
    have hlt_tau : τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩ :=
      (rowBound_of_naturalLabeling_lt_iff hτ ⟨r - 1 - i.val, by omega⟩ b).mpr hk_le
    have hle_poset : (⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩ : SkewPoset r c lam mu h) ≤
        ⟨Sum.inr b⟩ := by
      rw [skewPoset_inl_le_inr, show r - 1 - (r - 1 - i.val) = i.val by omega,
        YoungDiagram.mem_iff_lt_rowLen]
      exact lt_irrefl _
    exact not_lt_of_ge (hτ.monotone hle_poset) hlt_tau

private def naturalLabelingFunOfRowBound {r c : ℕ} {lam mu : YoungDiagram} (h : mu ≤ lam)
    (hcol : lam.rowLen 0 ≤ c) {x : Fin r → ℕ} (hx : IsSkewRowBound r lam mu x) :
    SkewPoset r c lam mu h → Fin (r + c)
  | ⟨Sum.inl a⟩ =>
    ⟨a.val + x ⟨r - 1 - a.val, by omega⟩, by
      have hle : x ⟨r - 1 - a.val, by omega⟩ ≤ lam.rowLen (r - 1 - a.val) :=
        (hx.2 ⟨r - 1 - a.val, by omega⟩).2
      have hle0 : lam.rowLen (r - 1 - a.val) ≤ lam.rowLen 0 :=
        lam.rowLen_anti 0 (r - 1 - a.val) (Nat.zero_le _)
      omega⟩
  | ⟨Sum.inr b⟩ =>
    ⟨b.val + (Finset.univ.filter fun a : Fin r ↦ x ⟨r - 1 - a.val, by omega⟩ ≤ b.val).card, by
      have hcard : (Finset.univ.filter fun a : Fin r ↦
          x ⟨r - 1 - a.val, by omega⟩ ≤ b.val).card ≤ r :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin r)
      omega⟩

private lemma naturalLabelingFunOfRowBound_lt_iff {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    {hcol : lam.rowLen 0 ≤ c} {x : Fin r → ℕ} (hx : IsSkewRowBound r lam mu x) :
    let g := naturalLabelingFunOfRowBound h hcol hx
    (∀ a₁ a₂ : Fin r, g ⟨Sum.inl a₁⟩ < g ⟨Sum.inl a₂⟩ ↔ a₁ < a₂) ∧
      (∀ b₁ b₂ : Fin c, g ⟨Sum.inr b₁⟩ < g ⟨Sum.inr b₂⟩ ↔ b₁ < b₂) ∧
      (∀ (a : Fin r) (b : Fin c),
        g ⟨Sum.inr b⟩ < g ⟨Sum.inl a⟩ ↔ b.val < x ⟨r - 1 - a.val, by omega⟩) ∧
      (∀ (a : Fin r) (b : Fin c),
        g ⟨Sum.inl a⟩ < g ⟨Sum.inr b⟩ ↔ x ⟨r - 1 - a.val, by omega⟩ ≤ b.val) := by
  let f : Fin r → ℕ := fun a ↦ x ⟨r - 1 - a.val, by omega⟩
  have hf : Monotone f := fun a₁ a₂ hle ↦
    hx.1 (Fin.mk_le_mk.mpr (by have : a₁.val ≤ a₂.val := hle; omega))
  refine ⟨fun a₁ a₂ ↦ ⟨fun hlt ↦ by_contra fun hge ↦ ?_, fun hlt ↦ ?_⟩,
    fun b₁ b₂ ↦ ⟨fun hlt ↦ by_contra fun hge ↦ ?_, fun hlt ↦ ?_⟩,
    fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have h1 : f a₂ ≤ f a₁ := hf (le_of_not_gt hge)
    have h2 : a₁.val + f a₁ < a₂.val + f a₂ := hlt; omega
  · have h1 : f a₁ ≤ f a₂ := hf hlt.le
    change a₁.val + f a₁ < a₂.val + f a₂; omega
  · have hcard := Finset.card_le_card (s := Finset.univ.filter fun a : Fin r ↦ f a ≤ b₂.val)
      (t := Finset.univ.filter fun a : Fin r ↦ f a ≤ b₁.val) fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.trans (le_of_not_gt hge)
    have h2 : b₁.val + (Finset.univ.filter fun a : Fin r ↦ f a ≤ b₁.val).card <
        b₂.val + (Finset.univ.filter fun a : Fin r ↦ f a ≤ b₂.val).card := hlt; omega
  · have hcard := Finset.card_le_card (s := Finset.univ.filter fun a : Fin r ↦ f a ≤ b₁.val)
      (t := Finset.univ.filter fun a : Fin r ↦ f a ≤ b₂.val) fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.trans hlt.le
    change b₁.val + (Finset.univ.filter fun a : Fin r ↦ f a ≤ b₁.val).card <
      b₂.val + (Finset.univ.filter fun a : Fin r ↦ f a ≤ b₂.val).card; omega
  · have hpair := card_filter_fin_le_of_monotone hf (b := b.val) (a := a)
    exact ⟨fun hlt ↦ by_contra fun hge ↦ by
        have h1 := hpair.2 (le_of_not_gt hge)
        have h2 : b.val + (Finset.univ.filter fun a' : Fin r ↦ f a' ≤ b.val).card <
            a.val + f a := hlt; omega,
      fun hlt ↦ by
        have h1 := hpair.1 hlt
        change b.val + (Finset.univ.filter fun a' : Fin r ↦ f a' ≤ b.val).card < a.val + f a
        omega⟩
  · have hpair := card_filter_fin_le_of_monotone hf (b := b.val) (a := a)
    exact ⟨fun hlt ↦ by_contra fun hgt ↦ by
        have h1 := hpair.1 (lt_of_not_ge hgt)
        have h2 : a.val + f a <
            b.val + (Finset.univ.filter fun a' : Fin r ↦ f a' ≤ b.val).card := hlt; omega,
      fun hle ↦ by
        have h1 := hpair.2 hle
        change a.val + f a < b.val + (Finset.univ.filter fun a' : Fin r ↦ f a' ≤ b.val).card
        omega⟩

private noncomputable def naturalLabelingOfRowBound {r c : ℕ} {lam mu : YoungDiagram}
    (h : mu ≤ lam) (hcol : lam.rowLen 0 ≤ c) {x : Fin r → ℕ} (hx : IsSkewRowBound r lam mu x) :
    SkewPoset r c lam mu h ≃ Fin (r + c) := by
  have hlt := naturalLabelingFunOfRowBound_lt_iff (h := h) (hcol := hcol) hx
  have hinj : Function.Injective (naturalLabelingFunOfRowBound h hcol hx) := by
    intro ⟨u⟩ ⟨v⟩ heq
    rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
    · rcases lt_trichotomy a₁ a₂ with h1 | rfl | h2
      · exact absurd ((hlt.1 a₁ a₂).mpr h1) (by rw [heq]; exact lt_irrefl _)
      · rfl
      · exact absurd ((hlt.1 a₂ a₁).mpr h2) (by rw [heq]; exact lt_irrefl _)
    · rcases lt_or_ge b₂.val (x ⟨r - 1 - a₁.val, by omega⟩) with h1 | h2
      · exact absurd ((hlt.2.2.1 a₁ b₂).mpr h1) (by rw [heq]; exact lt_irrefl _)
      · exact absurd ((hlt.2.2.2 a₁ b₂).mpr h2) (by rw [heq]; exact lt_irrefl _)
    · rcases lt_or_ge b₁.val (x ⟨r - 1 - a₂.val, by omega⟩) with h1 | h2
      · exact absurd ((hlt.2.2.1 a₂ b₁).mpr h1) (by rw [heq]; exact lt_irrefl _)
      · exact absurd ((hlt.2.2.2 a₂ b₁).mpr h2) (by rw [heq]; exact lt_irrefl _)
    · rcases lt_trichotomy b₁ b₂ with h1 | rfl | h2
      · exact absurd ((hlt.2.1 b₁ b₂).mpr h1) (by rw [heq]; exact lt_irrefl _)
      · rfl
      · exact absurd ((hlt.2.1 b₂ b₁).mpr h2) (by rw [heq]; exact lt_irrefl _)
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)

private lemma naturalLabelingOfRowBound_apply {r c : ℕ} {lam mu : YoungDiagram}
    (h : mu ≤ lam) (hcol : lam.rowLen 0 ≤ c) {x : Fin r → ℕ} (hx : IsSkewRowBound r lam mu x)
    (u : SkewPoset r c lam mu h) :
    naturalLabelingOfRowBound h hcol hx u = naturalLabelingFunOfRowBound h hcol hx u := rfl

private lemma isNaturalLabeling_naturalLabelingOfRowBound {r c : ℕ} {lam mu : YoungDiagram}
    (h : mu ≤ lam) (hcol : lam.rowLen 0 ≤ c) {x : Fin r → ℕ} (hx : IsSkewRowBound r lam mu x) :
    Order.IsNaturalLabeling (naturalLabelingOfRowBound h hcol hx) := by
  have hlt := naturalLabelingFunOfRowBound_lt_iff (h := h) (hcol := hcol) hx
  rintro ⟨a₁ | b₁⟩ ⟨a₂ | b₂⟩ hxy
  · exact (hlt.1 a₁ a₂).mpr ((skewPoset_inl_lt_inl a₁ a₂).mp hxy)
  · apply (hlt.2.2.2 a₁ b₂).mpr
    have hnot : (r - 1 - a₁.val, b₂.val) ∉ lam := (skewPoset_inl_le_inr a₁ b₂).mp hxy.le
    exact (hx.2 ⟨r - 1 - a₁.val, by omega⟩).2.trans
      (le_of_not_gt (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot))
  · apply (hlt.2.2.1 a₂ b₁).mpr
    have hmem : (r - 1 - a₂.val, b₁.val) ∈ mu := (skewPoset_inr_le_inl b₁ a₂).mp hxy.le
    exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hmem)
      (hx.2 ⟨r - 1 - a₂.val, by omega⟩).1
  · exact (hlt.2.1 b₁ b₂).mpr ((skewPoset_inr_lt_inr b₁ b₂).mp hxy)

private lemma equiv_fin_eq_of_lt_iff {α : Type*} {n : ℕ}
    {τ₁ τ₂ : α ≃ Fin n} (hiff : ∀ u v, τ₁ u < τ₁ v ↔ τ₂ u < τ₂ v) : τ₁ = τ₂ := by
  have : Fintype α := Fintype.ofEquiv (Fin n) τ₁.symm
  ext u
  rw [← card_filter_lt_eq_val τ₁ u, ← card_filter_lt_eq_val τ₂ u]
  exact congrArg Finset.card (Finset.filter_congr fun v _ ↦ hiff v u)

private noncomputable def jordanHolderEquivRowBound (r c : ℕ) (lam mu : YoungDiagram)
    (h : mu ≤ lam) (hcol : lam.rowLen 0 ≤ c) :
    {σ // σ ∈ Order.jordanHolderSet (SkewPoset r c lam mu h)
        (skewCanonicalLabeling r c lam mu h)} ≃
      {x : Fin r → ℕ // IsSkewRowBound r lam mu x} where
  toFun σ :=
    let τ := (skewCanonicalLabeling r c lam mu h).trans σ.1.symm
    ⟨fun i ↦ (τ ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).val - (r - 1 - i.val),
      isSkewRowBound_of_naturalLabeling hcol
        (Order.mem_jordanHolderSet_iff_isNaturalLabeling.mp σ.2)⟩
  invFun x :=
    let τ := naturalLabelingOfRowBound h hcol x.2
    ⟨τ.symm.trans (skewCanonicalLabeling r c lam mu h), by
      rw [Order.mem_jordanHolderSet_iff_isNaturalLabeling]
      have heq : (skewCanonicalLabeling r c lam mu h).trans
          (τ.symm.trans (skewCanonicalLabeling r c lam mu h)).symm = τ := by ext u; simp
      rw [heq]
      exact isNaturalLabeling_naturalLabelingOfRowBound h hcol x.2⟩
  left_inv σ := Subtype.ext <| by
    let ω₀ := skewCanonicalLabeling r c lam mu h
    let τ := ω₀.trans σ.1.symm
    have hτ : Order.IsNaturalLabeling τ := Order.mem_jordanHolderSet_iff_isNaturalLabeling.mp σ.2
    let x : Fin r → ℕ := fun i ↦ (τ ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).val - (r - 1 - i.val)
    have hx : IsSkewRowBound r lam mu x := isSkewRowBound_of_naturalLabeling hcol hτ
    let τ' := naturalLabelingOfRowBound h hcol hx
    have hlt' := naturalLabelingFunOfRowBound_lt_iff (h := h) (hcol := hcol) hx
    have hx_card : ∀ a : Fin r, x ⟨r - 1 - a.val, by omega⟩ =
        (Finset.univ.filter fun b : Fin c ↦ τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl a⟩).card := fun a ↦ by
      have hcnt := card_filter_lt_of_naturalLabeling_inl hτ a
      have ha : (⟨r - 1 - (r - 1 - a.val), by omega⟩ : Fin r) = a := Fin.ext (by dsimp; omega)
      dsimp only [x]; rw [ha, hcnt]; omega
    have hτ_eq : τ' = τ := equiv_fin_eq_of_lt_iff fun ⟨u⟩ ⟨v⟩ ↦ by
      simp only [τ', naturalLabelingOfRowBound_apply]
      rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
      · rw [hlt'.1 a₁ a₂]
        exact ⟨fun hlt ↦ hτ ((skewPoset_inl_lt_inl a₁ a₂).mpr hlt), fun hlt ↦ by_contra fun hge ↦
          not_lt_of_ge (hτ.monotone ((skewPoset_inl_le_inl a₂ a₁).mpr (le_of_not_gt hge))) hlt⟩
      · rw [hlt'.2.2.2 a₁ b₂, hx_card a₁, ← not_lt, ← rowBound_of_naturalLabeling_lt_iff hτ a₁ b₂]
        have hne : τ ⟨Sum.inl a₁⟩ ≠ τ ⟨Sum.inr b₂⟩ :=
          fun heq ↦ Sum.inl_ne_inr (congrArg SkewPoset.val (τ.injective heq))
        exact ⟨fun hnot ↦ lt_of_le_of_ne (le_of_not_gt hnot) hne, fun hlt ↦ not_lt_of_gt hlt⟩
      · rw [hlt'.2.2.1 a₂ b₁, hx_card a₂, ← rowBound_of_naturalLabeling_lt_iff hτ a₂ b₁]
      · rw [hlt'.2.1 b₁ b₂]
        exact ⟨fun hlt ↦ hτ ((skewPoset_inr_lt_inr b₁ b₂).mpr hlt), fun hlt ↦ by_contra fun hge ↦
          not_lt_of_ge (hτ.monotone ((skewPoset_inr_le_inr b₂ b₁).mpr (le_of_not_gt hge))) hlt⟩
    change τ'.symm.trans ω₀ = σ.1
    rw [hτ_eq]; ext k; simp [τ]
  right_inv x := Subtype.ext <| funext fun i ↦ by
    let ω₀ := skewCanonicalLabeling r c lam mu h
    let τ := naturalLabelingOfRowBound h hcol x.2
    have hcomp : ω₀.trans (τ.symm.trans ω₀).symm = τ := by ext u; simp
    change ((ω₀.trans (τ.symm.trans ω₀).symm) ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).val -
      (r - 1 - i.val) = x.1 i
    rw [hcomp]
    change (r - 1 - i.val) + x.1 ⟨r - 1 - (r - 1 - i.val), by omega⟩ - (r - 1 - i.val) = x.1 i
    have hi : (⟨r - 1 - (r - 1 - i.val), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
    rw [hi, Nat.add_sub_cancel_left]

private lemma isDescentAt_skew_iff {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    {σ : Equiv.Perm (Fin (r + c))}
    (hσ : σ ∈ Order.jordanHolderSet (SkewPoset r c lam mu h)
      (skewCanonicalLabeling r c lam mu h)) (k : Fin (r + c)) :
    σ.IsDescentAt k ↔
      ∃ (hk : k.val + 1 < r + c) (b : Fin c) (a : Fin r),
        ((skewCanonicalLabeling r c lam mu h).trans σ.symm).symm k = ⟨Sum.inr b⟩ ∧
        ((skewCanonicalLabeling r c lam mu h).trans σ.symm).symm ⟨k.val + 1, hk⟩ = ⟨Sum.inl a⟩ ∧
        (r - 1 - a.val, b.val) ∉ mu := by
  set ω₀ := skewCanonicalLabeling r c lam mu h
  set τ := ω₀.trans σ.symm
  have hτ : Order.IsNaturalLabeling τ := Order.mem_jordanHolderSet_iff_isNaturalLabeling.mp hσ
  have hω_eq : ∀ m : Fin (r + c), σ m = ω₀ (τ.symm m) := fun m ↦ by simp [τ]
  rw [Equiv.Perm.isDescentAt_iff]
  constructor
  · rintro ⟨hk, hlt⟩
    rw [hω_eq ⟨k.val + 1, hk⟩, hω_eq k, skewCanonicalLabeling_lt_iff, skewLexOrder_lt_iff] at hlt
    have hτlt : τ (τ.symm k) < τ (τ.symm ⟨k.val + 1, hk⟩) := by
      simpa using Fin.lt_def.mpr (Nat.lt_succ_self k.val)
    rcases hu : τ.symm k with ⟨a₁ | b₁⟩ <;> rcases hv : τ.symm ⟨k.val + 1, hk⟩ with ⟨a₂ | b₂⟩
    · rw [hu, hv] at hlt hτlt
      exact absurd hτlt (not_lt_of_ge (hτ.monotone ((skewPoset_inl_le_inl a₂ a₁).mpr hlt.le)))
    · rw [hu, hv] at hlt hτlt
      exact absurd hτlt (not_lt_of_ge (hτ.monotone ((skewPoset_inr_le_inl b₂ a₁).mpr hlt)))
    · rw [hu, hv] at hlt
      exact ⟨hk, b₁, a₂, rfl, hv, hlt⟩
    · rw [hu, hv] at hlt hτlt
      exact absurd hτlt (not_lt_of_ge (hτ.monotone ((skewPoset_inr_le_inr b₂ b₁).mpr hlt.le)))
  · rintro ⟨hk, b, a, hu, hv, hnot⟩
    refine ⟨hk, ?_⟩
    rw [hω_eq ⟨k.val + 1, hk⟩, hω_eq k, skewCanonicalLabeling_lt_iff, skewLexOrder_lt_iff, hu, hv]
    exact hnot

private lemma descent_mem_jumpRows {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    {hcol : lam.rowLen 0 ≤ c} {x : Fin r → ℕ} (hx : IsSkewRowBound r lam mu x)
    {k : Fin (r + c)} {hk1 : k.val + 1 < r + c} {b : Fin c} {a : Fin r}
    (hu : (naturalLabelingOfRowBound h hcol hx).symm k = ⟨Sum.inr b⟩)
    (hv : (naturalLabelingOfRowBound h hcol hx).symm ⟨k.val + 1, hk1⟩ = ⟨Sum.inl a⟩)
    (hnot : (r - 1 - a.val, b.val) ∉ mu) :
    (⟨r - 1 - a.val, by omega⟩ : Fin r) ∈ jumpRows r mu x := by
  let τ := naturalLabelingOfRowBound h hcol hx
  have hτ : Order.IsNaturalLabeling τ := isNaturalLabeling_naturalLabelingOfRowBound h hcol hx
  have hlt := naturalLabelingFunOfRowBound_lt_iff (h := h) (hcol := hcol) hx
  set i : Fin r := ⟨r - 1 - a.val, by omega⟩
  have hkb : τ ⟨Sum.inr b⟩ = k := by rw [← hu, Equiv.apply_symm_apply]
  have hka : τ ⟨Sum.inl a⟩ = ⟨k.val + 1, hk1⟩ := by rw [← hv, Equiv.apply_symm_apply]
  have hb_lt : b.val < x i := (hlt.2.2.1 a b).mp (by
    change τ ⟨Sum.inr b⟩ < τ ⟨Sum.inl a⟩; rw [hkb, hka]; exact Nat.lt_succ_self k.val)
  have hb_eq : b.val + 1 = x i := by
    by_contra hne
    have hb1_c : b.val + 1 < c :=
      lt_of_lt_of_le (by omega) ((hx.2 i).2.trans
        ((lam.rowLen_anti 0 i.val (Nat.zero_le _)).trans hcol))
    let b' : Fin c := ⟨b.val + 1, hb1_c⟩
    have h1 : τ ⟨Sum.inr b⟩ < τ ⟨Sum.inr b'⟩ :=
      hτ ((skewPoset_inr_lt_inr b b').mpr (Nat.lt_succ_self b.val))
    have h2 : τ ⟨Sum.inr b'⟩ < τ ⟨Sum.inl a⟩ :=
      (hlt.2.2.1 a b').mpr (by change b.val + 1 < x i; omega)
    rw [hkb] at h1; rw [hka] at h2
    have h1' : k.val < (τ ⟨Sum.inr b'⟩).val := h1
    have h2' : (τ ⟨Sum.inr b'⟩).val < k.val + 1 := h2
    omega
  simp only [jumpRows, Finset.mem_filter, Finset.mem_univ, true_and, rowLowerThreshold, max_lt_iff]
  refine ⟨?_, ?_⟩
  · have hmu_le : mu.rowLen (r - 1 - a.val) ≤ b.val :=
      le_of_not_gt (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot)
    change mu.rowLen (r - 1 - a.val) < x i
    omega
  · split_ifs with hi1
    · have hi1' : r - 1 - a.val + 1 < r := hi1
      let a' : Fin r := ⟨a.val - 1, by omega⟩
      have hτa' : τ ⟨Sum.inl a'⟩ < τ ⟨Sum.inl a⟩ :=
        hτ ((skewPoset_inl_lt_inl a' a).mpr (by change a.val - 1 < a.val; omega))
      rw [hka] at hτa'
      have hlt_ab : τ ⟨Sum.inl a'⟩ < τ ⟨Sum.inr b⟩ := lt_of_le_of_ne
        (by rw [hkb]; exact Nat.lt_succ_iff.mp hτa')
        (fun heq ↦ Sum.inl_ne_inr (congrArg SkewPoset.val (τ.injective heq)))
      have hle_x : x ⟨r - 1 - a'.val, by omega⟩ ≤ b.val := (hlt.2.2.2 a' b).mp hlt_ab
      have hi_eq : (⟨r - 1 - a'.val, by omega⟩ : Fin r) = ⟨i.val + 1, hi1⟩ :=
        Fin.ext (by change r - 1 - (a.val - 1) = r - 1 - a.val + 1; omega)
      rw [hi_eq] at hle_x
      change x ⟨i.val + 1, hi1⟩ < x i; omega
    · change 0 < x i; omega

private lemma jumpRow_gives_descent {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    {hcol : lam.rowLen 0 ≤ c} {x : Fin r → ℕ} (hx : IsSkewRowBound r lam mu x)
    {i : Fin r} (hi : i ∈ jumpRows r mu x) :
    let τ := naturalLabelingOfRowBound h hcol hx
    let a : Fin r := ⟨r - 1 - i.val, by omega⟩
    ∃ (hk1 : (τ ⟨Sum.inl a⟩).val - 1 + 1 < r + c) (b : Fin c),
      0 < (τ ⟨Sum.inl a⟩).val ∧
      τ.symm ⟨(τ ⟨Sum.inl a⟩).val - 1, by have := (τ ⟨Sum.inl a⟩).isLt; omega⟩ = ⟨Sum.inr b⟩ ∧
      τ.symm ⟨(τ ⟨Sum.inl a⟩).val - 1 + 1, hk1⟩ = ⟨Sum.inl a⟩ ∧
      (r - 1 - a.val, b.val) ∉ mu := by
  let τ := naturalLabelingOfRowBound h hcol hx
  let a : Fin r := ⟨r - 1 - i.val, by omega⟩
  simp only [jumpRows, Finset.mem_filter, Finset.mem_univ, true_and, rowLowerThreshold,
    max_lt_iff] at hi
  obtain ⟨hmu_lt, hnext_lt⟩ := hi
  have hbc : x i - 1 < c := by
    have := (hx.2 i).2.trans ((lam.rowLen_anti 0 i.val (Nat.zero_le _)).trans hcol); omega
  let b : Fin c := ⟨x i - 1, hbc⟩
  have hi_sub : (⟨r - 1 - a.val, by omega⟩ : Fin r) = i := Fin.ext (by dsimp [a]; omega)
  have hτa_val : (τ ⟨Sum.inl a⟩).val = a.val + x i := by
    change a.val + x ⟨r - 1 - a.val, by omega⟩ = _; rw [hi_sub]
  have hfilt : (Finset.univ.filter fun a' : Fin r ↦
      x ⟨r - 1 - a'.val, by omega⟩ ≤ b.val) = Finset.univ.filter fun a' : Fin r ↦ a' < a := by
    ext a'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hle ↦ by_contra fun hge ↦ ?_, fun hlt_a ↦ ?_⟩
    · have hge' : a.val ≤ a'.val := le_of_not_gt hge
      have hanti : x i ≤ x ⟨r - 1 - a'.val, by omega⟩ :=
        hx.1 (Fin.mk_le_mk.mpr (by dsimp [a] at hge'; omega))
      dsimp [b] at hle; omega
    · have ha' : a'.val < a.val := hlt_a
      have hi1 : i.val + 1 < r := by dsimp [a] at ha'; omega
      have hstep : x ⟨i.val + 1, hi1⟩ < x i := by simpa [hi1] using hnext_lt
      have hanti : x ⟨r - 1 - a'.val, by omega⟩ ≤ x ⟨i.val + 1, hi1⟩ :=
        hx.1 (Fin.mk_le_mk.mpr (by dsimp [a] at ha'; omega))
      dsimp [b]; omega
  have hτb_val : (τ ⟨Sum.inr b⟩).val = a.val + x i - 1 := by
    change b.val + (Finset.univ.filter fun a' : Fin r ↦
      x ⟨r - 1 - a'.val, by omega⟩ ≤ b.val).card = _
    rw [hfilt, card_filter_fin_lt]; dsimp [b]; omega
  have hτa_pos : 0 < (τ ⟨Sum.inl a⟩).val := by omega
  have hk1 : (τ ⟨Sum.inl a⟩).val - 1 + 1 < r + c := by
    have := (τ ⟨Sum.inl a⟩).isLt; omega
  refine ⟨hk1, b, hτa_pos, ?_, ?_, ?_⟩
  · have hk_eq : (⟨(τ ⟨Sum.inl a⟩).val - 1, by have := (τ ⟨Sum.inl a⟩).isLt; omega⟩ :
        Fin (r + c)) = τ ⟨Sum.inr b⟩ :=
      Fin.ext (by change (τ ⟨Sum.inl a⟩).val - 1 = (τ ⟨Sum.inr b⟩).val; omega)
    rw [hk_eq, Equiv.symm_apply_apply]
  · have hk1_eq : (⟨(τ ⟨Sum.inl a⟩).val - 1 + 1, hk1⟩ : Fin (r + c)) = τ ⟨Sum.inl a⟩ :=
      Fin.ext (by change (τ ⟨Sum.inl a⟩).val - 1 + 1 = (τ ⟨Sum.inl a⟩).val; omega)
    rw [hk1_eq, Equiv.symm_apply_apply]
  · rw [show r - 1 - a.val = i.val by dsimp [a]; omega, YoungDiagram.mem_iff_lt_rowLen]
    dsimp [b]; omega

private lemma descentCount_eq_card_jumpRows {r c : ℕ} {lam mu : YoungDiagram} {h : mu ≤ lam}
    {hcol : lam.rowLen 0 ≤ c}
    (σ : {σ // σ ∈ Order.jordanHolderSet (SkewPoset r c lam mu h)
      (skewCanonicalLabeling r c lam mu h)}) :
    σ.1.descentCount =
      (jumpRows r mu (jordanHolderEquivRowBound r c lam mu h hcol σ).1).card := by
  let ω₀ := skewCanonicalLabeling r c lam mu h
  let τ := ω₀.trans σ.1.symm
  let x := (jordanHolderEquivRowBound r c lam mu h hcol σ).1
  have hx : IsSkewRowBound r lam mu x := (jordanHolderEquivRowBound r c lam mu h hcol σ).2
  have hτ_eq : τ = naturalLabelingOfRowBound h hcol hx := by
    have hleft : (naturalLabelingOfRowBound h hcol hx).symm.trans ω₀ = σ.1 :=
      congrArg Subtype.val ((jordanHolderEquivRowBound r c lam mu h hcol).left_inv σ)
    refine Equiv.ext fun u ↦ ?_
    have hu : σ.1 (naturalLabelingOfRowBound h hcol hx u) = ω₀ u := by
      have := congrArg
        (fun e : Equiv.Perm (Fin (r + c)) ↦ e (naturalLabelingOfRowBound h hcol hx u)) hleft
      simpa using this.symm
    have hinv := congrArg σ.1.symm hu
    simpa [τ] using hinv.symm
  symm
  rw [Equiv.Perm.descentCount_def]
  refine Finset.card_bij
    (fun i _ ↦ ⟨(naturalLabelingOfRowBound h hcol hx ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).val - 1,
      by have := (naturalLabelingOfRowBound h hcol hx
          ⟨Sum.inl ⟨r - 1 - i.val, by omega⟩⟩).isLt; omega⟩)
    ?_ ?_ ?_
  · intro i hi
    obtain ⟨hk1, b, _, hu, hv, hnot⟩ := jumpRow_gives_descent hx hi
    rw [Equiv.Perm.mem_descentSet_iff, isDescentAt_skew_iff σ.2]
    refine ⟨hk1, b, ⟨r - 1 - i.val, by omega⟩, ?_, ?_, hnot⟩
    · change τ.symm _ = _; rw [hτ_eq]; exact hu
    · change τ.symm _ = _; rw [hτ_eq]; exact hv
  · intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨_, _, hpos₁, _, _, _⟩ := jumpRow_gives_descent hx hi₁
    obtain ⟨_, _, hpos₂, _, _, _⟩ := jumpRow_gives_descent hx hi₂
    have hval : (naturalLabelingOfRowBound h hcol hx
        ⟨Sum.inl ⟨r - 1 - i₁.val, by omega⟩⟩).val =
        (naturalLabelingOfRowBound h hcol hx ⟨Sum.inl ⟨r - 1 - i₂.val, by omega⟩⟩).val := by
      have hsub := congrArg Fin.val heq; dsimp only at hsub; omega
    have hinj := Sum.inl.inj (congrArg SkewPoset.val
      ((naturalLabelingOfRowBound h hcol hx).injective (Fin.ext hval)))
    have hval' := congrArg Fin.val hinj; dsimp only at hval'
    exact Fin.ext (by omega)
  · intro k hk
    obtain ⟨hk1, b, a, hu, hv, hnot⟩ :=
      (isDescentAt_skew_iff σ.2 k).mp ((Equiv.Perm.mem_descentSet_iff σ.1 k).mp hk)
    have hu' : (naturalLabelingOfRowBound h hcol hx).symm k = ⟨Sum.inr b⟩ := by
      rw [← hτ_eq]; exact hu
    have hv' : (naturalLabelingOfRowBound h hcol hx).symm ⟨k.val + 1, hk1⟩ = ⟨Sum.inl a⟩ := by
      rw [← hτ_eq]; exact hv
    refine ⟨⟨r - 1 - a.val, by omega⟩, descent_mem_jumpRows hx hu' hv' hnot, Fin.ext ?_⟩
    have ha : (⟨r - 1 - (r - 1 - a.val), by omega⟩ : Fin r) = a := Fin.ext (by dsimp; omega)
    have hka : naturalLabelingOfRowBound h hcol hx ⟨Sum.inl a⟩ = ⟨k.val + 1, hk1⟩ := by
      rw [← hv', Equiv.apply_symm_apply]
    dsimp only; rw [ha, hka]; simp

private lemma rooksOfRowBound_mem_nonNesting {r : ℕ} {lam mu : YoungDiagram}
    {x : Fin r → ℕ} (hx : IsSkewRowBound r lam mu x) :
    rooksOfRowBound r mu x ∈ nonNestingRookPlacements (YoungDiagram.skewCells mu lam) := by
  rw [mem_nonNestingRookPlacements, isNonNestingRookPlacement_iff_strictAnti_col]
  refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hrow ↦ ?_, fun p₁ hp₁ p₂ hp₂ hlt ↦ ?_⟩
  · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    simp only [jumpRows, Finset.mem_filter, Finset.mem_univ, true_and, rowLowerThreshold,
      max_lt_iff] at hi
    rw [YoungDiagram.mem_skewCells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    have hle := (hx.2 i).2; omega
  · rcases Finset.mem_image.mp hp₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨i₂, _, rfl⟩
    rw [Fin.ext hrow]
  · rcases Finset.mem_image.mp hp₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨i₂, hi₂, rfl⟩
    simp only [jumpRows, Finset.mem_filter, Finset.mem_univ, true_and, rowLowerThreshold,
      max_lt_iff] at hi₁ hi₂
    have hi1_lt : i₁.val + 1 < r := by omega
    have hstep : x ⟨i₁.val + 1, hi1_lt⟩ < x i₁ := by simpa [hi1_lt] using hi₁.2
    have hanti : x i₂ ≤ x ⟨i₁.val + 1, hi1_lt⟩ := hx.1 (Fin.mk_le_mk.mpr (by omega))
    dsimp only; omega

private lemma card_rooksOfRowBound (r : ℕ) (mu : YoungDiagram) (x : Fin r → ℕ) :
    (rooksOfRowBound r mu x).card = (jumpRows r mu x).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Prod.mk.inj h).1

private def rowBoundOfRooks (r : ℕ) (mu : YoungDiagram) (ρ : Finset (ℕ × ℕ)) (i : Fin r) : ℕ :=
  max (mu.rowLen i.val) ((ρ.filter fun p ↦ i.val ≤ p.1).sup fun p ↦ p.2 + 1)

private lemma isSkewRowBound_rowBoundOfRooks {r : ℕ} {lam mu : YoungDiagram} (h : mu ≤ lam)
    {ρ : Finset (ℕ × ℕ)} (hρ : ρ ∈ nonNestingRookPlacements (YoungDiagram.skewCells mu lam)) :
    IsSkewRowBound r lam mu (rowBoundOfRooks r mu ρ) := by
  have hsub := (mem_nonNestingRookPlacements.mp hρ).1.1
  refine ⟨fun i₁ i₂ hi ↦ max_le_max (mu.rowLen_anti i₁.val i₂.val hi)
      (Finset.sup_mono fun p hp ↦ by
        simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, le_trans hi hp.2⟩),
    fun i ↦ ⟨le_max_left _ _, max_le ?_ (Finset.sup_le fun p hp ↦ ?_)⟩⟩
  · by_contra hgt
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp
      (h (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hgt))))
  · simp only [Finset.mem_filter] at hp
    have hlt : p.2 < lam.rowLen p.1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_skewCells.mp (hsub hp.1)).1
    have hanti : lam.rowLen p.1 ≤ lam.rowLen i.val := lam.rowLen_anti i.val p.1 hp.2
    omega

private lemma rowBoundOfRooks_eq_max_rowLowerThreshold {r : ℕ} {lam mu : YoungDiagram}
    (hrow : lam.colLen 0 ≤ r) {ρ : Finset (ℕ × ℕ)}
    (hρ : ρ ∈ nonNestingRookPlacements (YoungDiagram.skewCells mu lam)) (i : Fin r) :
    rowBoundOfRooks r mu ρ i =
      max (rowLowerThreshold r mu (rowBoundOfRooks r mu ρ) i)
        ((ρ.filter fun p ↦ p.1 = i.val).sup fun p ↦ p.2 + 1) := by
  have hsub := (mem_nonNestingRookPlacements.mp hρ).1.1
  have hsplit : (ρ.filter fun p ↦ i.val ≤ p.1) =
      (ρ.filter fun p ↦ p.1 = i.val) ∪ (ρ.filter fun p ↦ i.val + 1 ≤ p.1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hp, hle⟩ ↦ (eq_or_lt_of_le hle).elim (fun e ↦ Or.inl ⟨hp, e.symm⟩)
        (fun hlt ↦ Or.inr ⟨hp, hlt⟩),
      fun h ↦ h.elim (fun ⟨hp, e⟩ ↦ ⟨hp, e ▸ le_rfl⟩) (fun ⟨hp, hle⟩ ↦ ⟨hp, Nat.le_of_succ_le hle⟩)⟩
  rw [rowBoundOfRooks, hsplit, Finset.sup_union, rowLowerThreshold]
  split_ifs with hi1
  · rw [rowBoundOfRooks]; dsimp only
    have hmu : mu.rowLen (i.val + 1) ≤ mu.rowLen i.val :=
      mu.rowLen_anti i.val (i.val + 1) (Nat.le_succ i.val)
    omega
  · have hempty : (ρ.filter fun p ↦ i.val + 1 ≤ p.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have hp1 : p.1 < r :=
        (lam.lt_colLen_zero_of_mem (YoungDiagram.mem_skewCells.mp (hsub hp)).1).trans_le hrow
      omega
    rw [hempty, Finset.sup_empty]
    change max (mu.rowLen i.val) (max ((ρ.filter fun p ↦ p.1 = i.val).sup fun p ↦ p.2 + 1) 0) =
      max (max (mu.rowLen i.val) 0) ((ρ.filter fun p ↦ p.1 = i.val).sup fun p ↦ p.2 + 1)
    omega

private def rowBoundEquivNonNestingRook (r : ℕ) (lam mu : YoungDiagram) (h : mu ≤ lam)
    (hrow : lam.colLen 0 ≤ r) :
    {x : Fin r → ℕ // IsSkewRowBound r lam mu x} ≃
      {ρ // ρ ∈ nonNestingRookPlacements (YoungDiagram.skewCells mu lam)} where
  toFun x := ⟨rooksOfRowBound r mu x.1, rooksOfRowBound_mem_nonNesting x.2⟩
  invFun ρ := ⟨rowBoundOfRooks r mu ρ.1, isSkewRowBound_rowBoundOfRooks h ρ.2⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by
    have haux : ∀ d, ∀ i : Fin r, r - 1 - i.val = d →
        rowBoundOfRooks r mu (rooksOfRowBound r mu x.1) i = x.1 i := fun d ↦ by
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i hi
        have hthresh : rowLowerThreshold r mu (rowBoundOfRooks r mu (rooksOfRowBound r mu x.1)) i =
            rowLowerThreshold r mu x.1 i := by
          rw [rowLowerThreshold, rowLowerThreshold]
          by_cases hi1 : i.val + 1 < r
          · rw [dite_eq_left hi1, dite_eq_left hi1,
              ih (r - 1 - (i.val + 1)) (by omega) ⟨i.val + 1, hi1⟩ rfl]
          · rw [dite_eq_right hi1, dite_eq_right hi1]
        rw [rowBoundOfRooks_eq_max_rowLowerThreshold hrow (rooksOfRowBound_mem_nonNesting x.2) i,
          hthresh]
        by_cases hjump : i ∈ jumpRows r mu x.1
        · have hlt : rowLowerThreshold r mu x.1 i < x.1 i := (Finset.mem_filter.mp hjump).2
          have hfilt : ((rooksOfRowBound r mu x.1).filter fun p ↦ p.1 = i.val) =
              {(i.val, x.1 i - 1)} := by
            ext ⟨a, b⟩
            simp only [rooksOfRowBound, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton,
              Prod.mk.injEq]
            exact ⟨fun ⟨⟨i', _, ha, hb⟩, ha'⟩ ↦ ⟨ha', (Fin.ext (ha.trans ha')) ▸ hb.symm⟩,
              fun ⟨ha, hb⟩ ↦ by subst ha; subst hb; exact ⟨⟨i, hjump, rfl, rfl⟩, rfl⟩⟩
          rw [hfilt, Finset.sup_singleton]; dsimp only; omega
        · have hnot_lt : ¬ rowLowerThreshold r mu x.1 i < x.1 i := by
            simpa [jumpRows] using hjump
          have hle_thresh : rowLowerThreshold r mu x.1 i ≤ x.1 i := by
            rw [rowLowerThreshold]
            split_ifs with hi1
            · exact max_le (x.2.2 i).1 (x.2.1 (Fin.mk_le_mk.mpr (Nat.le_succ i.val)))
            · exact max_le (x.2.2 i).1 (Nat.zero_le _)
          have hfilt : ((rooksOfRowBound r mu x.1).filter fun p ↦ p.1 = i.val) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp heq
            rcases Finset.mem_image.mp hp with ⟨i', hi', rfl⟩
            exact hjump (Fin.ext heq ▸ hi')
          rw [hfilt, Finset.sup_empty]
          change max (rowLowerThreshold r mu x.1 i) 0 = x.1 i; omega
    exact haux (r - 1 - i.val) i rfl
  right_inv ρ := Subtype.ext <| by
    have hnn := isNonNestingRookPlacement_iff_strictAnti_col.mp
      (mem_nonNestingRookPlacements.mp ρ.2)
    have hcase : ∀ i : Fin r,
        (∀ j : ℕ, (i.val, j) ∈ ρ.1 →
          rowLowerThreshold r mu (rowBoundOfRooks r mu ρ.1) i < j + 1 ∧
            rowBoundOfRooks r mu ρ.1 i = j + 1) ∧
          ((∀ j : ℕ, (i.val, j) ∉ ρ.1) →
            rowBoundOfRooks r mu ρ.1 i =
              rowLowerThreshold r mu (rowBoundOfRooks r mu ρ.1) i) := fun i ↦ by
      refine ⟨fun j hj ↦ ?_, fun hnone ↦ ?_⟩
      · have hfilt : (ρ.1.filter fun p ↦ p.1 = i.val) = {(i.val, j)} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hp, hp1⟩ ↦ hnn.2.1 p hp (i.val, j) hj hp1, fun h ↦ h ▸ ⟨hj, rfl⟩⟩
        have hlt : rowLowerThreshold r mu (rowBoundOfRooks r mu ρ.1) i < j + 1 := by
          rw [rowLowerThreshold, max_lt_iff]
          have hmu_le : mu.rowLen i.val ≤ j :=
            le_of_not_gt (mt YoungDiagram.mem_iff_lt_rowLen.mpr
              (YoungDiagram.mem_skewCells.mp (hnn.1 hj)).2)
          refine ⟨by omega, ?_⟩
          split_ifs with hi1
          · rw [rowBoundOfRooks, max_lt_iff]
            have hmu_next : mu.rowLen (i.val + 1) ≤ mu.rowLen i.val :=
              mu.rowLen_anti i.val (i.val + 1) (Nat.le_succ i.val)
            have hsup : ((ρ.1.filter fun p ↦ i.val + 1 ≤ p.1).sup fun p ↦ p.2 + 1) ≤ j :=
              Finset.sup_le fun p hp ↦ by
                have ⟨hpρ, hp1⟩ := Finset.mem_filter.mp hp
                have hcol_lt := hnn.2.2 (i.val, j) hj p hpρ (by dsimp; omega)
                dsimp only at hcol_lt ⊢; omega
            dsimp only; omega
          · omega
        refine ⟨hlt, ?_⟩
        rw [rowBoundOfRooks_eq_max_rowLowerThreshold hrow ρ.2 i, hfilt, Finset.sup_singleton]
        dsimp only; omega
      · have hfilt : (ρ.1.filter fun p ↦ p.1 = i.val) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro ⟨a, b⟩ hab ha; exact hnone b (ha ▸ hab)
        rw [rowBoundOfRooks_eq_max_rowLowerThreshold hrow ρ.2 i, hfilt, Finset.sup_empty]
        exact Nat.max_zero _
    ext ⟨a, b⟩
    simp only [rooksOfRowBound, jumpRows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    refine ⟨?_, fun hab ↦ ?_⟩
    · rintro ⟨i, hlt, rfl, hb⟩
      have hex : ∃ j, (i.val, j) ∈ ρ.1 := by
        by_contra hno; push Not at hno
        exact lt_irrefl _ (((hcase i).2 hno) ▸ hlt)
      obtain ⟨j, hj⟩ := hex
      have hxj := ((hcase i).1 j hj).2
      have hjb : j = b := by omega
      exact hjb ▸ hj
    · have ha : a < r :=
        (lam.lt_colLen_zero_of_mem (YoungDiagram.mem_skewCells.mp (hnn.1 hab)).1).trans_le hrow
      let i : Fin r := ⟨a, ha⟩
      have ⟨hlt, hxi⟩ := (hcase i).1 b hab
      exact ⟨i, hxi ▸ hlt, rfl, by omega⟩

/-- The Alexandersson–Jal bijection between linear extensions in
$\mathcal{L}(P(\lambda / \mu), \omega_0)$ and non-nesting rook placements on $\lambda / \mu$. -/
noncomputable def skewJordanHolderEquivNonNestingRook (r c : ℕ) (lam mu : YoungDiagram)
    (h : mu ≤ lam) (hrow : lam.colLen 0 ≤ r) (hcol : lam.rowLen 0 ≤ c) :
    {σ // σ ∈ Order.jordanHolderSet (SkewPoset r c lam mu h)
        (skewCanonicalLabeling r c lam mu h)} ≃
      {ρ // ρ ∈ nonNestingRookPlacements (YoungDiagram.skewCells mu lam)} :=
  (jordanHolderEquivRowBound r c lam mu h hcol).trans
    (rowBoundEquivNonNestingRook r lam mu h hrow)

/-- Under `PaperLib.Combinatorics.skewJordanHolderEquivNonNestingRook`, the descent count of a
linear extension equals the rook cardinality of the corresponding non-nesting rook placement. -/
theorem descentCount_eq_card_skewJordanHolderEquivNonNestingRook (r c : ℕ) (lam mu : YoungDiagram)
    (h : mu ≤ lam) (hrow : lam.colLen 0 ≤ r) (hcol : lam.rowLen 0 ≤ c)
    (σ : {σ // σ ∈ Order.jordanHolderSet (SkewPoset r c lam mu h)
      (skewCanonicalLabeling r c lam mu h)}) :
    σ.1.descentCount =
      (skewJordanHolderEquivNonNestingRook r c lam mu h hrow hcol σ).1.card := by
  rw [skewJordanHolderEquivNonNestingRook, Equiv.trans_apply]
  change σ.1.descentCount =
    (rooksOfRowBound r mu (jordanHolderEquivRowBound r c lam mu h hcol σ).1).card
  rw [card_rooksOfRowBound, descentCount_eq_card_jumpRows]

/-- The natural-coefficient $(P, \omega_0)$-Eulerian polynomial of `SkewPoset r c lam mu h` equals
the natural-coefficient non-nesting rook polynomial of `YoungDiagram.skewCells mu lam`. -/
theorem posetEulerianPolyNat_skewPoset_eq_nonNestingRookPolyNat (r c : ℕ) (lam mu : YoungDiagram)
    (h : mu ≤ lam) (hrow : lam.colLen 0 ≤ r) (hcol : lam.rowLen 0 ≤ c) :
    Order.posetEulerianPolyNat (SkewPoset r c lam mu h) (skewCanonicalLabeling r c lam mu h) =
      nonNestingRookPolyNat (YoungDiagram.skewCells mu lam) := by
  rw [Order.posetEulerianPolyNat_def, nonNestingRookPolyNat_def,
    ← Finset.sum_coe_sort (Order.jordanHolderSet (SkewPoset r c lam mu h)
      (skewCanonicalLabeling r c lam mu h)),
    ← Finset.sum_coe_sort (nonNestingRookPlacements (YoungDiagram.skewCells mu lam))]
  exact Fintype.sum_equiv (skewJordanHolderEquivNonNestingRook r c lam mu h hrow hcol)
    (fun σ ↦ (Polynomial.X : ℕ[X]) ^ σ.1.descentCount)
    (fun ρ ↦ (Polynomial.X : ℕ[X]) ^ ρ.1.card)
    fun σ ↦ by rw [descentCount_eq_card_skewJordanHolderEquivNonNestingRook]

/-- The real $(P, \omega_0)$-Eulerian polynomial of `SkewPoset r c lam mu h` equals the
non-nesting rook polynomial of `YoungDiagram.skewCells mu lam`. -/
theorem posetEulerianPoly_skewPoset_eq_nonNestingRookPoly (r c : ℕ) (lam mu : YoungDiagram)
    (h : mu ≤ lam) (hrow : lam.colLen 0 ≤ r) (hcol : lam.rowLen 0 ≤ c) :
    Order.posetEulerianPoly (SkewPoset r c lam mu h) (skewCanonicalLabeling r c lam mu h) =
      nonNestingRookPoly (YoungDiagram.skewCells mu lam) := by
  rw [Order.posetEulerianPoly_eq_map_natCast, nonNestingRookPoly_eq_map_natCast,
    posetEulerianPolyNat_skewPoset_eq_nonNestingRookPolyNat r c lam mu h hrow hcol]

/-- Alexandersson–Jal polynomial identity over $\mathbb{N}[X]$: the canonical $P$-Eulerian
polynomial of `SkewPoset r c lam mu h` equals
`nonNestingRookPolyNat (YoungDiagram.skewCells mu lam)`. -/
theorem canonicalPosetEulerianPolyNat_skewPoset_eq_nonNestingRookPolyNat (r c : ℕ)
    (lam mu : YoungDiagram) (h : mu ≤ lam) (hrow : lam.colLen 0 ≤ r) (hcol : lam.rowLen 0 ≤ c) :
    Order.canonicalPosetEulerianPolyNat (SkewPoset r c lam mu h) =
      nonNestingRookPolyNat (YoungDiagram.skewCells mu lam) := by
  rw [← Order.posetEulerianPolyNat_eq_canonicalPosetEulerianPoly
    (isNaturalLabeling_skewCanonicalLabeling r c lam mu h)]
  exact posetEulerianPolyNat_skewPoset_eq_nonNestingRookPolyNat r c lam mu h hrow hcol

/-- Alexandersson–Jal polynomial identity over $\mathbb{R}[X]$: the canonical $P$-Eulerian
polynomial of `SkewPoset r c lam mu h` equals
`nonNestingRookPoly (YoungDiagram.skewCells mu lam)`. -/
theorem canonicalPosetEulerianPoly_skewPoset_eq_nonNestingRookPoly (r c : ℕ)
    (lam mu : YoungDiagram) (h : mu ≤ lam) (hrow : lam.colLen 0 ≤ r) (hcol : lam.rowLen 0 ≤ c) :
    Order.canonicalPosetEulerianPoly (SkewPoset r c lam mu h) =
      nonNestingRookPoly (YoungDiagram.skewCells mu lam) := by
  rw [← Order.posetEulerianPoly_eq_canonicalPosetEulerianPoly
    (isNaturalLabeling_skewCanonicalLabeling r c lam mu h)]
  exact posetEulerianPoly_skewPoset_eq_nonNestingRookPoly r c lam mu h hrow hcol

/-- Ehrhart $h^*$-polynomial identity for width-two posets: the $h^*$-polynomial of the order
polytope $\mathcal{O}(P(\lambda / \mu))$ equals the non-nesting rook polynomial of
$\lambda / \mu$. -/
theorem orderPolytopeHStarPoly_skewPoset_eq_nonNestingRookPoly (r c : ℕ) (lam mu : YoungDiagram)
    (h : mu ≤ lam) (hrow : lam.colLen 0 ≤ r) (hcol : lam.rowLen 0 ≤ c) :
    Order.orderPolytopeHStarPoly (SkewPoset r c lam mu h) =
      nonNestingRookPoly (YoungDiagram.skewCells mu lam) := by
  rw [Order.orderPolytopeHStarPoly_eq_canonicalPosetEulerianPoly]
  exact canonicalPosetEulerianPoly_skewPoset_eq_nonNestingRookPoly r c lam mu h hrow hcol

/-! ### Section 5: Concrete witnesses and small evaluations -/

/-- Positive witness for `PaperLib.Combinatorics.IsSkewTwoChainOrder` on `Fin 2 ⊕ Fin 1`. -/
theorem exists_isSkewTwoChainOrder_fin_two_sum_fin_one :
    ∃ p : PartialOrder (Fin 2 ⊕ Fin 1), IsSkewTwoChainOrder 2 1 p :=
  ⟨skewTwoChainPartialOrder 2 1 ⊥ ⊥ le_rfl,
    isSkewTwoChainOrder_skewTwoChainPartialOrder 2 1 ⊥ ⊥ le_rfl⟩

/-- Negative witness for `PaperLib.Combinatorics.IsSkewTwoChainOrder` on `Fin 2 ⊕ Fin 1`: the
discrete partial order fails to recover `0 ≤ 1` on `Fin 2`. -/
theorem exists_not_isSkewTwoChainOrder_fin_two_sum_fin_one :
    ∃ p : PartialOrder (Fin 2 ⊕ Fin 1), ¬ IsSkewTwoChainOrder 2 1 p := by
  let p : PartialOrder (Fin 2 ⊕ Fin 1) :=
    { le := Eq
      lt := fun _ _ ↦ False
      lt_iff_le_not_ge := fun _ _ ↦ by simp [eq_comm]
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
      le_antisymm := fun _ _ h₁ _ ↦ h₁ }
  refine ⟨p, fun hp ↦ ?_⟩
  have heq : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 1) = Sum.inl 1 :=
    (hp.1 0 1).mpr (by decide)
  exact absurd (Sum.inl.inj heq) (by decide)

/-- Concrete width witness: the `1 × 1` single-cell skew poset has width `2`. -/
theorem posetWidth_skewPoset_staircase_one :
    Order.posetWidth (SkewPoset 1 1 (YoungDiagram.staircase 1) ⊥ bot_le) = 2 :=
  posetWidth_skewPoset_eq_two_of_nonempty bot_le
    (by simp) (by simp) ⟨(0, 0), by simp⟩

/-- Concrete Eulerian polynomial witness: the `1 × 1` single-cell skew poset has $P$-Eulerian
polynomial $1 + X$. -/
theorem canonicalPosetEulerianPoly_skewPoset_staircase_one :
    Order.canonicalPosetEulerianPoly (SkewPoset 1 1 (YoungDiagram.staircase 1) ⊥ bot_le) =
      1 + Polynomial.X := by
  rw [canonicalPosetEulerianPoly_skewPoset_eq_nonNestingRookPoly 1 1 _ ⊥ bot_le
    (by simp) (by simp), YoungDiagram.skewCells_bot]
  have hcells : (YoungDiagram.staircase 1).cells = {(0, 0)} := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_staircase_iff, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [hcells, nonNestingRookPoly_singleton]

/-- Concrete $h^*$-polynomial witness: the order polytope of the `1 × 1` single-cell skew poset
has $h^*$-polynomial $1 + X$. -/
theorem orderPolytopeHStarPoly_skewPoset_staircase_one :
    Order.orderPolytopeHStarPoly (SkewPoset 1 1 (YoungDiagram.staircase 1) ⊥ bot_le) =
      1 + Polynomial.X := by
  rw [Order.orderPolytopeHStarPoly_eq_canonicalPosetEulerianPoly,
    canonicalPosetEulerianPoly_skewPoset_staircase_one]

/-- Concrete evaluation with nonempty inner shape: the skew board
`staircase 2 / staircase 1 = {(0, 1), (1, 0)}` gives $h^*$-polynomial $(1 + X)^2$. -/
theorem orderPolytopeHStarPoly_skewPoset_staircase_two_sdiff_one :
    Order.orderPolytopeHStarPoly
      (SkewPoset 2 2 (YoungDiagram.staircase 2) (YoungDiagram.staircase 1)
        (fun _ hc ↦ by simp only [YoungDiagram.mem_staircase_iff] at hc ⊢; omega)) =
      (1 + Polynomial.X) ^ 2 := by
  rw [orderPolytopeHStarPoly_skewPoset_eq_nonNestingRookPoly 2 2 _ _ _ (by simp) (by simp)]
  have hcells : YoungDiagram.skewCells (YoungDiagram.staircase 1) (YoungDiagram.staircase 2) =
      {(0, 1)} ∪ {(1, 0)} := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_skewCells, YoungDiagram.mem_staircase_iff, Finset.mem_union,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hcells, nonNestingRookPoly_union_eq_mul (by decide),
    nonNestingRookPoly_singleton, nonNestingRookPoly_singleton, sq]

end Combinatorics

end PaperLib
