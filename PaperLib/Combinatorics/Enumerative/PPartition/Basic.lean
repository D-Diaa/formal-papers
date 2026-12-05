module

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Data.Fintype.Perm

/-!
# $\mathcal{Z}$-Enriched $(P, \gamma)$-Partitions, Fundamental Lemma, and Poset Relation Extension

This module develops the general theory of $\mathcal{Z}$-enriched $(P, \gamma)$-partitions over
partially ordered sets $P$, signed labelings $\mathcal{Z} \subseteq \mathrm{Signed}\, N$, the
multivariate generating power series $K_{P,\gamma}^{\mathcal{Z}}$, the fundamental bijection into
linear extensions, disjoint-union multiplication and shuffle expansions, and poset extension by
adding a single relation:
1. **Signed totally ordered values (`PaperLib.PPartition.Signed`)**: pairs `(val, isPos)` ordered
   by $m^- < m^+ < n^- < n^+$ for $m < n$, with term-mode `LinearOrder` preserving decidability.
2. **$\mathcal{Z}$-enriched $(P, \gamma)$-partitions (`PaperLib.PPartition.IsZPartition`)**:
   definition, sign-case equivalence (`PaperLib.PPartition.isZPartition_iff_isPos`),
   order-isomorphism transport, nearest-neighbor characterization on chains
   (`PaperLib.PPartition.isZPartition_fin_iff`), disjoint-union splitting
   (`PaperLib.PPartition.isZPartition_sum_iff`), and poset labeling equivalence
   (`PaperLib.PPartition.isZPartition_congr_order`).
3. **Generating power series (`PaperLib.PPartition.monWeight`, `PaperLib.PPartition.gf`)**:
   finiteness of monomial fibers (`PaperLib.PPartition.finite_isZPartition_fiber`), coefficient
   evaluation, base change under ring homomorphisms (`PaperLib.PPartition.gf_map`), empty poset
   unit (`PaperLib.PPartition.gf_isEmpty`), order invariance (`PaperLib.PPartition.gf_orderIso`,
   `PaperLib.PPartition.gf_congr_order`), and disjoint-union product
   (`PaperLib.PPartition.gf_sum`).
4. **Fundamental Lemma (`PaperLib.PPartition.ppartFundamentalEquiv`,
   `PaperLib.PPartition.gf_eq_sum_linearExtension`,
   `PaperLib.PPartition.gf_fin_sum_eq_sum_shuffles`)**: canonical weight-preserving bijection
   partitioning $\mathcal{Z}$-enriched $(P, \gamma)$-partitions by linear extensions of $P$ when
   $\gamma$ is injective.
5. **Adding a relation to a poset (`PaperLib.PPartition.addRelLe`,
   `PaperLib.PPartition.addRelOrder`)**: smallest partial order extending $P$ with $u < v$ when
   $v \not\le u$, and characterization of its linear extensions
   (`PaperLib.PPartition.isLinearExtension_addRelOrder_iff`).

## Main definitions

- `PaperLib.PPartition.Signed`, `PaperLib.PPartition.Signed.neg`, `PaperLib.PPartition.Signed.pos`,
  `PaperLib.PPartition.Signed.equivProd`: signed value carrier and lexicographic linear order.
- `PaperLib.PPartition.IsZPartition`: $\mathcal{Z}$-enriched $(P, \gamma)$-partitions.
- `PaperLib.PPartition.monWeight`, `PaperLib.PPartition.gf`: monomial weight and generating power
  series in `MvPowerSeries N R`.
- `PaperLib.PPartition.ppartFundamentalEquiv`, `PaperLib.PPartition.ppartFundamentalFiberEquiv`:
  Fundamental Lemma bijections.
- `PaperLib.PPartition.addRelLe`, `PaperLib.PPartition.addRelOrder`: poset extension by adjoining
  a single relation.

## Main results

- `PaperLib.PPartition.Signed.lt_iff`, `PaperLib.PPartition.Signed.le_iff`,
  `PaperLib.PPartition.Signed.neg_lt_pos`, `PaperLib.PPartition.Signed.pos_lt_neg_iff`,
  `PaperLib.PPartition.Signed.neg_lt_neg_iff`, `PaperLib.PPartition.Signed.pos_lt_pos_iff`.
- `PaperLib.PPartition.isZPartition_iff_isPos`, `PaperLib.PPartition.isZPartition_congr_order`,
  `PaperLib.PPartition.isZPartition_fin_iff`, `PaperLib.PPartition.isZPartition_sum_iff`.
- `PaperLib.PPartition.finite_isZPartition_fiber`, `PaperLib.PPartition.gf_coeff`,
  `PaperLib.PPartition.gf_congr_order`, `PaperLib.PPartition.gf_map`,
  `PaperLib.PPartition.gf_isEmpty`, `PaperLib.PPartition.gf_orderIso`,
  `PaperLib.PPartition.gf_sum`.
- `PaperLib.PPartition.monWeight_ppartFundamentalEquiv`,
  `PaperLib.PPartition.gf_eq_sum_linearExtension`,
  `PaperLib.PPartition.gf_fin_sum_eq_sum_shuffles`.
- `PaperLib.PPartition.addRelOrder_le_iff`, `PaperLib.PPartition.addRelOrder_lt_iff`,
  `PaperLib.PPartition.le_addRelOrder_of_le`, `PaperLib.PPartition.lt_addRelOrder_of_lt`,
  `PaperLib.PPartition.addRelOrder_lt_self`, `PaperLib.PPartition.addRelOrder_le_smallest`,
  `PaperLib.PPartition.isLinearExtension_addRelOrder_iff`.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1 (1997) & Vol. 2 (1999), Cambridge University
  Press.
- J. R. Stembridge, *Enriched P-Partitions*, Trans. Amer. Math. Soc. 349 (1997), 763–788.
- T. K. Petersen, *Enriched P-partitions and peak algebras*, Adv. Math. 209 (2007), 561–610.
-/

public section

namespace PaperLib.PPartition

/-! ### 1. Signed values and their linear order -/

section Signed

/-- A signed value over `N`, consisting of an underlying value `val : N` and a sign flag `isPos`
(`false` for negative $n^-$, `true` for positive $n^+$). -/
@[ext]
structure Signed (N : Type*) where
  /-- The underlying value in `N`. -/
  val : N
  /-- Sign flag: `false` for negative ($n^-$), `true` for positive ($n^+$). -/
  isPos : Bool
  deriving DecidableEq

namespace Signed

/-- The negatively signed element $n^-$ associated to $n \in N$. -/
@[expose] def neg {N : Type*} (n : N) : Signed N := ⟨n, false⟩

/-- The positively signed element $n^+$ associated to $n \in N$. -/
@[expose] def pos {N : Type*} (n : N) : Signed N := ⟨n, true⟩

@[simp] lemma neg_val {N : Type*} (n : N) : (neg n).val = n := rfl

@[simp] lemma pos_val {N : Type*} (n : N) : (pos n).val = n := rfl

@[simp] lemma neg_isPos {N : Type*} (n : N) : (neg n).isPos = false := rfl

@[simp] lemma pos_isPos {N : Type*} (n : N) : (pos n).isPos = true := rfl

@[simp] lemma neg_inj {N : Type*} {m n : N} : neg m = neg n ↔ m = n := by simp [Signed.ext_iff]

@[simp] lemma pos_inj {N : Type*} {m n : N} : pos m = pos n ↔ m = n := by simp [Signed.ext_iff]

@[simp] lemma neg_ne_pos {N : Type*} (m n : N) : neg m ≠ pos n := fun h ↦ by cases h

@[simp] lemma pos_ne_neg {N : Type*} (m n : N) : pos m ≠ neg n := fun h ↦ by cases h

/-- Canonical bijection between `Signed N` and `N × Bool`. -/
@[expose] def equivProd (N : Type*) : Signed N ≃ N × Bool where
  toFun a := (a.val, a.isPos)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equivProd_apply {N : Type*} (a : Signed N) :
    equivProd N a = (a.val, a.isPos) := rfl

@[simp] lemma equivProd_symm_apply {N : Type*} (p : N × Bool) :
    (equivProd N).symm p = ⟨p.1, p.2⟩ := rfl

lemma eq_neg_or_pos {N : Type*} (a : Signed N) : a = neg a.val ∨ a = pos a.val := by
  cases hb : a.isPos
  · exact Or.inl (Signed.ext rfl hb)
  · exact Or.inr (Signed.ext rfl hb)

/-- Strict lexicographic comparison on `Signed N`: $n^- < n^+$ and $m^{\pm} < n^{\pm}$ for
$m < n$. -/
instance instLT {N : Type*} [LT N] : LT (Signed N) where
  lt a b := a.val < b.val ∨ (a.val = b.val ∧ a.isPos = false ∧ b.isPos = true)

/-- Weak lexicographic comparison on `Signed N`. -/
instance instLE {N : Type*} [LT N] : LE (Signed N) where
  le a b := a.val < b.val ∨ (a.val = b.val ∧ (a.isPos = false ∨ b.isPos = true))

/-- Characterization of `<` on `Signed N`. -/
@[grind =]
lemma lt_iff {N : Type*} [LT N] {a b : Signed N} :
    a < b ↔ a.val < b.val ∨ (a.val = b.val ∧ a.isPos = false ∧ b.isPos = true) :=
  Iff.rfl

/-- Characterization of `≤` on `Signed N`. -/
@[grind =]
lemma le_iff {N : Type*} [LT N] {a b : Signed N} :
    a ≤ b ↔ a.val < b.val ∨ (a.val = b.val ∧ (a.isPos = false ∨ b.isPos = true)) :=
  Iff.rfl

/-- Decidable `≤` on `Signed N` induced from a linear order on `N`. -/
instance instDecidableLE {N : Type*} [LinearOrder N] : DecidableLE (Signed N) := fun a b ↦
  inferInstanceAs <|
    Decidable (a.val < b.val ∨ (a.val = b.val ∧ (a.isPos = false ∨ b.isPos = true)))

/-- Decidable `<` on `Signed N` induced from a linear order on `N`. -/
instance instDecidableLT {N : Type*} [LinearOrder N] : DecidableLT (Signed N) := fun a b ↦
  inferInstanceAs <|
    Decidable (a.val < b.val ∨ (a.val = b.val ∧ a.isPos = false ∧ b.isPos = true))

/-- Lexicographic linear order on `Signed N` induced by a linear order on `N`, satisfying
$m^- < m^+ < n^- < n^+$ whenever $m < n$. -/
instance instLinearOrder {N : Type*} [LinearOrder N] : LinearOrder (Signed N) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl a := Or.inr ⟨rfl, (Bool.eq_false_or_eq_true a.isPos).symm⟩
  le_trans a b c hab hbc :=
    Or.elim hab
      (fun h1 ↦ Or.elim hbc
        (fun h2 ↦ Or.inl (h1.trans h2))
        (fun h2 ↦ Or.inl (h2.1 ▸ h1)))
      (fun h1 ↦ Or.elim hbc
        (fun h2 ↦ Or.inl (h1.1.symm ▸ h2))
        (fun h2 ↦ Or.inr ⟨h1.1.trans h2.1,
          Or.elim h1.2 Or.inl fun hb ↦
            Or.elim h2.2 (fun hb' ↦ False.elim (Bool.false_ne_true (hb'.symm.trans hb))) Or.inr⟩))
  le_antisymm a b hab hba :=
    Or.elim hab
      (fun h1 ↦ Or.elim hba
        (fun h2 ↦ False.elim (lt_asymm h1 h2))
        (fun h2 ↦ False.elim (h1.ne h2.1.symm)))
      (fun h1 ↦ Or.elim hba
        (fun h2 ↦ False.elim (h2.ne h1.1.symm))
        (fun h2 ↦ Signed.ext h1.1
          (Or.elim h1.2
            (fun ha ↦ Or.elim h2.2
              (fun hb ↦ ha.trans hb.symm)
              (fun ha' ↦ False.elim (Bool.false_ne_true (ha.symm.trans ha'))))
            (fun hb ↦ Or.elim h2.2
              (fun hb' ↦ False.elim (Bool.false_ne_true (hb'.symm.trans hb)))
              (fun ha ↦ ha.trans hb.symm)))))
  lt_iff_le_not_ge a b :=
    ⟨fun h ↦ Or.elim h
        (fun hlt ↦ ⟨Or.inl hlt, fun hba ↦ Or.elim hba
          (fun h2 ↦ lt_asymm hlt h2)
          (fun h2 ↦ hlt.ne h2.1.symm)⟩)
        (fun ⟨heq, ha, hb⟩ ↦ ⟨Or.inr ⟨heq, Or.inl ha⟩, fun hba ↦ Or.elim hba
          (fun h2 ↦ h2.ne heq.symm)
          (fun h2 ↦ Or.elim h2.2
            (fun hb' ↦ Bool.false_ne_true (hb'.symm.trans hb))
            (fun ha' ↦ Bool.false_ne_true (ha.symm.trans ha')))⟩),
     fun ⟨hab, hnba⟩ ↦ Or.elim hab Or.inl fun ⟨heq, _⟩ ↦
       Or.inr ⟨heq,
         Bool.eq_false_of_ne_true (fun ha ↦ hnba (Or.inr ⟨heq.symm, Or.inr ha⟩)),
         Bool.eq_true_of_ne_false (fun hb ↦ hnba (Or.inr ⟨heq.symm, Or.inl hb⟩))⟩⟩
  le_total a b :=
    (lt_trichotomy a.val b.val).elim
      (fun hlt ↦ Or.inl (Or.inl hlt))
      (fun h ↦ h.elim
        (fun heq ↦ (Bool.eq_false_or_eq_true a.isPos).elim
          (fun ha ↦ Or.inr (Or.inr ⟨heq.symm, Or.inr ha⟩))
          (fun ha ↦ Or.inl (Or.inr ⟨heq, Or.inl ha⟩)))
        (fun hgt ↦ Or.inr (Or.inl hgt)))
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance
  toDecidableEq := inferInstance

/-- For every $n \in N$, $n^- < n^+$. -/
@[simp]
lemma neg_lt_pos {N : Type*} [LT N] (n : N) : neg n < pos n :=
  Or.inr ⟨rfl, rfl, rfl⟩

/-- Characterization of $m^+ < n^-$: equivalent to $m < n$. -/
@[simp, grind =] lemma pos_lt_neg_iff {N : Type*} [LT N] {m n : N} : pos m < neg n ↔ m < n := by
  simp [lt_iff]

/-- Characterization of $m^- < n^-$: equivalent to $m < n$. -/
@[simp, grind =] lemma neg_lt_neg_iff {N : Type*} [LT N] {m n : N} : neg m < neg n ↔ m < n := by
  simp [lt_iff]

/-- Characterization of $m^+ < n^+$: equivalent to $m < n$. -/
@[simp, grind =] lemma pos_lt_pos_iff {N : Type*} [LT N] {m n : N} : pos m < pos n ↔ m < n := by
  simp [lt_iff]

/-- Characterization of $m^- < n^+$ in a partial order: equivalent to $m \le n$. -/
lemma neg_lt_pos_iff {N : Type*} [PartialOrder N] {m n : N} : neg m < pos n ↔ m ≤ n := by
  simp [lt_iff, le_iff_lt_or_eq]

/-- Characterization of $m^- \le n^+$ in a partial order: equivalent to $m \le n$. -/
lemma neg_le_pos_iff {N : Type*} [PartialOrder N] {m n : N} : neg m ≤ pos n ↔ m ≤ n := by
  simp [le_iff, le_iff_lt_or_eq]

/-- Characterization of $m^+ \le n^-$: equivalent to $m < n$. -/
lemma pos_le_neg_iff {N : Type*} [LT N] {m n : N} : pos m ≤ neg n ↔ m < n := by
  simp [le_iff]

/-- Characterization of $m^- \le n^-$ in a partial order: equivalent to $m \le n$. -/
lemma neg_le_neg_iff {N : Type*} [PartialOrder N] {m n : N} : neg m ≤ neg n ↔ m ≤ n := by
  simp [le_iff, le_iff_lt_or_eq]

/-- Characterization of $m^+ \le n^+$ in a partial order: equivalent to $m \le n$. -/
lemma pos_le_pos_iff {N : Type*} [PartialOrder N] {m n : N} : pos m ≤ pos n ↔ m ≤ n := by
  simp [le_iff, le_iff_lt_or_eq]

lemma val_le_of_le {N : Type*} [Preorder N] {a b : Signed N} (h : a ≤ b) : a.val ≤ b.val := by
  rw [le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

lemma lt_of_val_lt {N : Type*} [LT N] {a b : Signed N} (h : a.val < b.val) : a < b :=
  Or.inl h

end Signed

end Signed

/-! ### 2. $\mathcal{Z}$-enriched $(P, \gamma)$-partitions -/

section ZPartition

/-- A map $f : P \to Z$ from a poset $P$ to a subset $Z \subseteq \mathrm{Signed}\, N$ is a
$\mathcal{Z}$-enriched $(P, \gamma)$-partition with respect to a labeling $\gamma : P \to A$ if for
every $x < y$ in $P$, $f(x) \le f(y)$, $f(x) = f(y) = n^+$ implies $\gamma(x) < \gamma(y)$, and
$f(x) = f(y) = n^-$ implies $\gamma(y) < \gamma(x)$. -/
@[expose] def IsZPartition {P A N : Type*} [PartialOrder P] [LT A] [LT N]
    (Z : Set (Signed N)) (γ : P → A) (f : P → Z) : Prop :=
  ∀ ⦃x y : P⦄, x < y →
    (f x).1 ≤ (f y).1 ∧
    (∀ n, (f x).1 = Signed.pos n → (f y).1 = Signed.pos n → γ x < γ y) ∧
    (∀ n, (f x).1 = Signed.neg n → (f y).1 = Signed.neg n → γ y < γ x)

/-- Definitional characterization of `PaperLib.PPartition.IsZPartition`. -/
theorem isZPartition_def {P A N : Type*} [PartialOrder P] [LT A] [LT N]
    (Z : Set (Signed N)) (γ : P → A) (f : P → Z) :
    IsZPartition Z γ f ↔
      ∀ ⦃x y : P⦄, x < y →
        (f x).1 ≤ (f y).1 ∧
        (∀ n, (f x).1 = Signed.pos n → (f y).1 = Signed.pos n → γ x < γ y) ∧
        (∀ n, (f x).1 = Signed.neg n → (f y).1 = Signed.neg n → γ y < γ x) :=
  Iff.rfl

/-- Characterization of `PaperLib.PPartition.IsZPartition`. -/
lemma isZPartition_iff {P A N : Type*} [PartialOrder P] [LT A] [LT N]
    {Z : Set (Signed N)} {γ : P → A} {f : P → Z} :
    IsZPartition Z γ f ↔
      ∀ ⦃x y : P⦄, x < y →
        (f x).1 ≤ (f y).1 ∧
        (∀ n, (f x).1 = Signed.pos n → (f y).1 = Signed.pos n → γ x < γ y) ∧
        (∀ n, (f x).1 = Signed.neg n → (f y).1 = Signed.neg n → γ y < γ x) :=
  Iff.rfl

/-- Alternative formulation of `PaperLib.PPartition.IsZPartition`: for $x < y$, $f(x) \le f(y)$,
and on equality $f(x) = f(y)$, $\gamma(x) < \gamma(y)$ if $f(x)$ is positive and
$\gamma(y) < \gamma(x)$ otherwise. -/
theorem isZPartition_iff_isPos {P A N : Type*} [PartialOrder P] [LT A] [LT N]
    {Z : Set (Signed N)} {γ : P → A} {f : P → Z} :
    IsZPartition Z γ f ↔
      ∀ ⦃x y : P⦄, x < y →
        (f x).1 ≤ (f y).1 ∧
        ((f x).1 = (f y).1 → if (f x).1.isPos then γ x < γ y else γ y < γ x) := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf x y hxy ↦ ?_⟩
  · obtain ⟨hle, hpos, hneg⟩ := hf hxy
    refine ⟨hle, fun heq ↦ ?_⟩
    cases hfx : (f x).1.isPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hx : (f x).1 = Signed.neg (f x).1.val := Signed.ext rfl hfx
      have hy : (f y).1 = Signed.neg (f x).1.val := heq.symm.trans hx
      exact hneg (f x).1.val hx hy
    · simp only [↓reduceIte]
      have hx : (f x).1 = Signed.pos (f x).1.val := Signed.ext rfl hfx
      have hy : (f y).1 = Signed.pos (f x).1.val := heq.symm.trans hx
      exact hpos (f x).1.val hx hy
  · obtain ⟨hle, heq⟩ := hf hxy
    refine ⟨hle, fun n hx hy ↦ ?_, fun n hx hy ↦ ?_⟩
    · have h := heq (hx.trans hy.symm)
      rw [hx, Signed.pos_isPos, ite_eq_left rfl] at h
      exact h
    · have h := heq (hx.trans hy.symm)
      rw [hx, Signed.neg_isPos, ite_eq_right Bool.false_ne_true] at h
      exact h

lemma IsZPartition.le_of_le {P A N : Type*} [PartialOrder P] [LT A] [LinearOrder N]
    {Z : Set (Signed N)} {γ : P → A} {f : P → Z} (hf : IsZPartition Z γ f)
    {x y : P} (hxy : x ≤ y) : (f x).1 ≤ (f y).1 := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hf hlt).1

/-- **Poset labeling equivalence**: if two labelings $\gamma_1 : P \to A_1$ and
$\gamma_2 : P \to A_2$ induce the same weak order on $P$, then they define the exact same
$\mathcal{Z}$-enriched $P$-partitions. -/
theorem isZPartition_congr_order {P A₁ A₂ N : Type*} [PartialOrder P] [Preorder A₁] [Preorder A₂]
    [LT N] {Z : Set (Signed N)} {γ₁ : P → A₁} {γ₂ : P → A₂}
    (hγ : ∀ x y : P, γ₁ x ≤ γ₁ y ↔ γ₂ x ≤ γ₂ y) (f : P → Z) :
    IsZPartition Z γ₁ f ↔ IsZPartition Z γ₂ f := by
  have hlt : ∀ x y : P, γ₁ x < γ₁ y ↔ γ₂ x < γ₂ y := fun x y ↦ by
    simp only [lt_iff_le_not_ge, hγ]
  simp only [isZPartition_iff, hlt]

/-- Transport of `PaperLib.PPartition.IsZPartition` along an order isomorphism `e : Q ≃o P`. -/
theorem isZPartition_comp_orderIso_iff {P Q A N : Type*} [PartialOrder P] [PartialOrder Q]
    [LT A] [LT N] {Z : Set (Signed N)} {γ : P → A} (e : Q ≃o P) (f : P → Z) :
    IsZPartition Z (γ ∘ e) (f ∘ e) ↔ IsZPartition Z γ f := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h (e.lt_iff_lt.mpr hxy)⟩
  simpa using h (e.symm.lt_iff_lt.mpr hxy)

/-- On the finite chain `Fin n`, `PaperLib.PPartition.IsZPartition` holds if and only if the
condition holds on all adjacent pairs $i < i + 1$. -/
theorem isZPartition_fin_iff {n : ℕ} {A N : Type*} [Preorder A] [LinearOrder N]
    {Z : Set (Signed N)} {γ : Fin n → A} (f : Fin n → Z) :
    IsZPartition Z γ f ↔
      ∀ i : Fin n, (hi : (i : ℕ) + 1 < n) →
        (f i).1 ≤ (f ⟨(i : ℕ) + 1, hi⟩).1 ∧
        (∀ k, (f i).1 = Signed.pos k → (f ⟨(i : ℕ) + 1, hi⟩).1 = Signed.pos k →
          γ i < γ ⟨(i : ℕ) + 1, hi⟩) ∧
        (∀ k, (f i).1 = Signed.neg k → (f ⟨(i : ℕ) + 1, hi⟩).1 = Signed.neg k →
          γ ⟨(i : ℕ) + 1, hi⟩ < γ i) := by
  refine ⟨fun hf i hi ↦ hf (Fin.lt_def.mpr (Nat.lt_succ_self i.1)), fun hadj x y hxy ↦ ?_⟩
  rw [Fin.lt_def] at hxy
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hxy
  induction d generalizing y with
  | zero =>
    have hy : y = ⟨(x : ℕ) + 1, by omega⟩ := Fin.ext (by omega)
    rw [hy]
    exact hadj x _
  | succ d ih =>
    have hm_lt : (x : ℕ) + 1 + d < n := by omega
    let m : Fin n := ⟨(x : ℕ) + 1 + d, hm_lt⟩
    have hm_gt : (x : ℕ) < (m : ℕ) := by dsimp [m]; omega
    obtain ⟨hle1, hpos1, hneg1⟩ := ih m hm_gt (by dsimp [m]; omega)
    have hm_succ : (m : ℕ) + 1 < n := by dsimp [m]; omega
    have hy_eq : y = ⟨(m : ℕ) + 1, hm_succ⟩ := Fin.ext (by dsimp [m]; omega)
    obtain ⟨hle2, hpos2, hneg2⟩ := hadj m hm_succ
    rw [← hy_eq] at hle2 hpos2 hneg2
    refine ⟨hle1.trans hle2, fun k hx hy ↦ ?_, fun k hx hy ↦ ?_⟩
    · have hm_eq : (f m).1 = Signed.pos k := le_antisymm (hy ▸ hle2) (hx ▸ hle1)
      exact (hpos1 k hx hm_eq).trans (hpos2 k hm_eq hy)
    · have hm_eq : (f m).1 = Signed.neg k := le_antisymm (hy ▸ hle2) (hx ▸ hle1)
      exact (hneg2 k hm_eq hy).trans (hneg1 k hx hm_eq)

/-- On a disjoint union poset `P ⊕ Q`, `PaperLib.PPartition.IsZPartition` holds if and only if both
restrictions to `P` and `Q` are `IsZPartition`s. -/
theorem isZPartition_sum_iff {P Q A N : Type*} [PartialOrder P] [PartialOrder Q] [LT A] [LT N]
    {Z : Set (Signed N)} {γ : P ⊕ Q → A} (f : P ⊕ Q → Z) :
    IsZPartition Z γ f ↔
      IsZPartition Z (γ ∘ Sum.inl) (f ∘ Sum.inl) ∧
      IsZPartition Z (γ ∘ Sum.inr) (f ∘ Sum.inr) := by
  refine ⟨fun hf ↦ ⟨fun _ _ h ↦ hf (Sum.inl_lt_inl_iff.mpr h),
      fun _ _ h ↦ hf (Sum.inr_lt_inr_iff.mpr h)⟩, ?_⟩
  rintro ⟨hP, hQ⟩ (p₁ | q₁) (p₂ | q₂) hxy
  · exact hP (Sum.inl_lt_inl_iff.mp hxy)
  · exact False.elim (Sum.not_inl_lt_inr hxy)
  · exact False.elim (Sum.not_inr_lt_inl hxy)
  · exact hQ (Sum.inr_lt_inr_iff.mp hxy)

end ZPartition

/-! ### 3. Monomial weights, fiber finiteness, and generating power series -/

section GeneratingSeries

/-- The monomial weight of a map $f : P \to \mathrm{Signed}\, N$ on a finite type $P$, defined as
the finitely supported function $\sum_{p \in P} \mathbf{1}_{(f(p)).\mathrm{val}} :
N \to_0 \mathbb{N}$. -/
@[expose] noncomputable def monWeight {P N : Type*} [Fintype P] (f : P → Signed N) :
    N →₀ ℕ :=
  ∑ p : P, Finsupp.single (f p).val 1

/-- Definitional formula for `PaperLib.PPartition.monWeight`. -/
theorem monWeight_def {P N : Type*} [Fintype P] (f : P → Signed N) :
    monWeight f = ∑ p : P, Finsupp.single (f p).val 1 :=
  rfl

private lemma finset_sum_single_apply {P N : Type*} [DecidableEq N] (s : Finset P)
    (f : P → Signed N) (n : N) :
    (∑ p ∈ s, Finsupp.single (f p).val (1 : ℕ)) n =
      (s.filter fun p ↦ (f p).val = n).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.filter_insert]
    by_cases h : (f a).val = n
    · simp only [h, ↓reduceIte, Finsupp.single_eq_same, Finset.card_insert_of_notMem
        (fun hmem ↦ ha (Finset.mem_filter.mp hmem).1)]
      omega
    · simp only [h, ↓reduceIte, Finsupp.single_eq_of_ne (Ne.symm h), zero_add]

@[simp, grind =]
lemma monWeight_apply {P N : Type*} [Fintype P] [DecidableEq N] (f : P → Signed N)
    (n : N) :
    monWeight f n = (Finset.univ.filter fun p : P ↦ (f p).val = n).card :=
  finset_sum_single_apply Finset.univ f n

lemma mem_support_monWeight {P N : Type*} [Fintype P] (f : P → Signed N) (p : P) :
    (f p).val ∈ (monWeight f).support := by
  classical
  rw [Finsupp.mem_support_iff, monWeight_apply, ne_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  push Not
  exact ⟨p, Finset.mem_univ p, rfl⟩

@[simp]
lemma monWeight_comp_equiv {P Q N : Type*} [Fintype P] [Fintype Q] (e : Q ≃ P)
    (f : P → Signed N) :
    monWeight (f ∘ e) = monWeight f := by
  simp only [monWeight_def]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

@[simp]
lemma monWeight_sum {P Q N : Type*} [Fintype P] [Fintype Q] (f : P ⊕ Q → Signed N) :
    monWeight f = monWeight (f ∘ Sum.inl) + monWeight (f ∘ Sum.inr) := by
  simp only [monWeight_def, Fintype.sum_sum_type, Function.comp_apply]

/-- For every finite poset $P$, target subset $Z \subseteq \mathrm{Signed}\, N$, labeling $\gamma$,
and exponent vector $d : N \to_0 \mathbb{N}$, the fiber of $\mathcal{Z}$-enriched
$(P, \gamma)$-partitions of monomial weight $d$ is finite. -/
theorem finite_isZPartition_fiber {P A N : Type*} [PartialOrder P] [Fintype P]
    [LT A] [LT N] (Z : Set (Signed N)) (γ : P → A) (d : N →₀ ℕ) :
    Finite {f : P → Z // IsZPartition Z γ f ∧ monWeight (fun p ↦ (f p).1) = d} := by
  have : Finite {z : Signed N // z.val ∈ d.support} :=
    Finite.of_injective (β := d.support × Bool)
      (fun z ↦ (⟨z.1.val, z.2⟩, z.1.isPos)) fun a b h ↦ by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        exact Subtype.ext (Signed.ext (congr_arg Subtype.val h1) h2)
  refine Finite.of_injective (β := P → {z : Signed N // z.val ∈ d.support})
    (fun f p ↦ ⟨(f.1 p).1, by
      have hmem := mem_support_monWeight (fun q ↦ (f.1 q).1) p
      rwa [f.2.2] at hmem⟩) ?_
  intro f₁ f₂ h
  refine Subtype.ext (funext fun p ↦ Subtype.ext ?_)
  exact congr_arg (Subtype.val : {z : Signed N // z.val ∈ d.support} → Signed N) (congr_fun h p)

/-- The multivariate generating formal power series $K_{P,\gamma}^{\mathcal{Z}} \in R\llbracket
x_n : n \in N \rrbracket$ of $\mathcal{Z}$-enriched $(P, \gamma)$-partitions, whose $x^d$
coefficient counts $P$-partitions of weight $d$. -/
@[expose] noncomputable def gf (R : Type*) {P A N : Type*} [Semiring R] [PartialOrder P]
    [Fintype P] [LT A] [LT N] (Z : Set (Signed N)) (γ : P → A) : MvPowerSeries N R :=
  fun d ↦ (Nat.card {f : P → Z // IsZPartition Z γ f ∧ monWeight (fun p ↦ (f p).1) = d} : R)

/-- Definitional characterization of `PaperLib.PPartition.gf`. -/
theorem gf_def (R : Type*) {P A N : Type*} [Semiring R] [PartialOrder P] [Fintype P]
    [LT A] [LT N] (Z : Set (Signed N)) (γ : P → A) (d : N →₀ ℕ) :
    MvPowerSeries.coeff d (gf R Z γ) =
      (Nat.card {f : P → Z // IsZPartition Z γ f ∧ monWeight (fun p ↦ (f p).1) = d} : R) :=
  rfl

/-- Coefficient evaluation lemma for `PaperLib.PPartition.gf`. -/
@[simp, grind =]
lemma gf_coeff (R : Type*) {P A N : Type*} [Semiring R] [PartialOrder P] [Fintype P]
    [LT A] [LT N] (Z : Set (Signed N)) (γ : P → A) (d : N →₀ ℕ) :
    MvPowerSeries.coeff d (gf R Z γ) =
      (Nat.card {f : P → Z // IsZPartition Z γ f ∧ monWeight (fun p ↦ (f p).1) = d} : R) :=
  rfl

/-- Poset labeling equivalence at the generating-series level (`lem:ppart-ord-eq`). -/
theorem gf_congr_order (R : Type*) {P A₁ A₂ N : Type*} [Semiring R] [PartialOrder P] [Fintype P]
    [Preorder A₁] [Preorder A₂] [LT N] (Z : Set (Signed N)) {γ₁ : P → A₁} {γ₂ : P → A₂}
    (hγ : ∀ x y : P, γ₁ x ≤ γ₁ y ↔ γ₂ x ≤ γ₂ y) :
    gf R Z γ₁ = gf R Z γ₂ := by
  ext d
  simp only [gf_coeff]
  refine congr_arg Nat.cast (Nat.card_congr ?_)
  exact Equiv.subtypeEquivRight fun f ↦ by rw [isZPartition_congr_order hγ]

/-- Base-change functoriality of `PaperLib.PPartition.gf` along a semiring homomorphism
$\varphi : R \to+* S$. -/
@[simp]
theorem gf_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {P A N : Type*} [PartialOrder P] [Fintype P] [LT A] [LT N]
    (Z : Set (Signed N)) (γ : P → A) :
    MvPowerSeries.map φ (gf R Z γ) = gf S Z γ := by
  ext d
  simp only [MvPowerSeries.coeff_map, gf_coeff, map_natCast]

/-- On an empty poset $P$, the generating power series `PaperLib.PPartition.gf` equals $1$. -/
@[simp]
theorem gf_isEmpty (R : Type*) {P A N : Type*} [Semiring R] [PartialOrder P] [Fintype P]
    [IsEmpty P] [LT A] [LT N] (Z : Set (Signed N)) (γ : P → A) :
    gf R Z γ = 1 := by
  classical
  ext d
  rw [gf_coeff, MvPowerSeries.coeff_one]
  by_cases hd : d = 0
  · subst hd
    have : Unique {f : P → Z // IsZPartition Z γ f ∧ monWeight (fun p ↦ (f p).1) = 0} :=
      { default := ⟨isEmptyElim, fun x ↦ isEmptyElim x, by simp [monWeight_def]⟩
        uniq := fun f ↦ Subtype.ext (funext fun x ↦ isEmptyElim x) }
    rw [Nat.card_unique, Nat.cast_one, ite_eq_left rfl]
  · have : IsEmpty {f : P → Z // IsZPartition Z γ f ∧ monWeight (fun p ↦ (f p).1) = d} :=
      ⟨fun f ↦ hd (by simpa [monWeight_def] using f.2.2.symm)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero, ite_eq_right hd]

/-- Functorial invariance of `PaperLib.PPartition.gf` under an order isomorphism `e : Q ≃o P`. -/
theorem gf_orderIso (R : Type*) {P Q A N : Type*} [Semiring R] [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] [LT A] [LT N] (Z : Set (Signed N)) (γ : P → A) (e : Q ≃o P) :
    gf R Z (γ ∘ e) = gf R Z γ := by
  ext d
  simp only [gf_coeff]
  refine congr_arg Nat.cast (Nat.card_congr ?_)
  exact
    { toFun := fun f ↦ ⟨f.1 ∘ e.symm,
        (isZPartition_comp_orderIso_iff e (f.1 ∘ e.symm)).mp (by
          have hcomp : (f.1 ∘ e.symm) ∘ e = f.1 := by funext q; simp
          rw [hcomp]; exact f.2.1),
        (monWeight_comp_equiv e.symm.toEquiv (fun q ↦ (f.1 q).1)).trans f.2.2⟩
      invFun := fun f ↦ ⟨f.1 ∘ e,
        ⟨(isZPartition_comp_orderIso_iff e f.1).mpr f.2.1,
         (monWeight_comp_equiv e.toEquiv (fun p ↦ (f.1 p).1)).trans f.2.2⟩⟩
      left_inv := fun f ↦ Subtype.ext (funext fun q ↦ by simp)
      right_inv := fun f ↦ Subtype.ext (funext fun p ↦ by simp) }

/-- Product formula for the disjoint union of two posets `P ⊕ Q`:
$K_{P \oplus Q, \gamma}^{\mathcal{Z}} = K_{P, \gamma \circ \mathrm{inl}}^{\mathcal{Z}} \cdot
K_{Q, \gamma \circ \mathrm{inr}}^{\mathcal{Z}}$. -/
theorem gf_sum (R : Type*) {P Q A N : Type*} [Semiring R] [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] [LT A] [LT N] (Z : Set (Signed N)) (γ : P ⊕ Q → A) :
    gf R Z γ = gf R Z (γ ∘ Sum.inl) * gf R Z (γ ∘ Sum.inr) := by
  classical
  ext d
  rw [gf_coeff, MvPowerSeries.coeff_mul]
  let fiber := fun (d₁ d₂ : N →₀ ℕ) ↦
    {f₁ : P → Z // IsZPartition Z (γ ∘ Sum.inl) f₁ ∧ monWeight (fun p ↦ (f₁ p).1) = d₁} ×
    {f₂ : Q → Z // IsZPartition Z (γ ∘ Sum.inr) f₂ ∧ monWeight (fun q ↦ (f₂ q).1) = d₂}
  have e : {f : P ⊕ Q → Z // IsZPartition Z γ f ∧ monWeight (fun x ↦ (f x).1) = d} ≃
      Σ pq : Finset.antidiagonal d, fiber pq.1.1 pq.1.2 :=
    { toFun := fun f ↦
        ⟨⟨(monWeight (fun p ↦ (f.1 (Sum.inl p)).1),
           monWeight (fun q ↦ (f.1 (Sum.inr q)).1)),
          Finset.mem_antidiagonal.mpr (by
            have hw := monWeight_sum (fun x ↦ (f.1 x).1)
            simpa only [Function.comp_def, ← f.2.2] using hw.symm)⟩,
         ⟨f.1 ∘ Sum.inl, (isZPartition_sum_iff f.1).mp f.2.1 |>.1, rfl⟩,
         ⟨f.1 ∘ Sum.inr, (isZPartition_sum_iff f.1).mp f.2.1 |>.2, rfl⟩⟩
      invFun := fun ⟨⟨⟨d₁, d₂⟩, hd⟩, f₁, f₂⟩ ↦
        ⟨Sum.elim f₁.1 f₂.1,
         (isZPartition_sum_iff (Sum.elim f₁.1 f₂.1)).mpr ⟨f₁.2.1, f₂.2.1⟩,
         by
           have hw := monWeight_sum (fun x ↦ (Sum.elim f₁.1 f₂.1 x).1)
           simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hw
           rw [hw, f₁.2.2, f₂.2.2, Finset.mem_antidiagonal.mp hd]⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by cases x <;> rfl)
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ ↦ rfl }
  have : ∀ pq : Finset.antidiagonal d, Finite (fiber pq.1.1 pq.1.2) := fun pq ↦ by
    dsimp only [fiber]
    have h1 := finite_isZPartition_fiber Z (γ ∘ Sum.inl) pq.1.1
    have h2 := finite_isZPartition_fiber Z (γ ∘ Sum.inr) pq.1.2
    exact inferInstance
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum,
    Finset.sum_coe_sort (Finset.antidiagonal d) (fun p ↦ (Nat.card (fiber p.1 p.2) : R))]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [Nat.card_prod, Nat.cast_mul, gf_coeff, gf_coeff]

end GeneratingSeries

/-! ### 4. The Fundamental Lemma of $\mathcal{Z}$-enriched $P$-partitions -/

section FundamentalLemma

private def ppartKey {P A N : Type*} (γ : P → A) {Z : Set (Signed N)} (f : P → Z) (x : P) :
    Signed N ×ₗ (A ⊕ₗ Aᵒᵈ) :=
  toLex ((f x).1, if (f x).1.isPos then toLex (Sum.inl (γ x))
    else toLex (Sum.inr (OrderDual.toDual (γ x))))

private lemma ppartKey_injective {P A N : Type*} {γ : P → A} (hγ : Function.Injective γ)
    {Z : Set (Signed N)} (f : P → Z) : Function.Injective (ppartKey γ f) := by
  intro x y hxy
  have hfst : (f x).1 = (f y).1 := congr_arg (fun k ↦ (ofLex k).1) hxy
  have hsnd : (ofLex (ppartKey γ f x)).2 = (ofLex (ppartKey γ f y)).2 :=
    congr_arg (fun k ↦ (ofLex k).2) hxy
  dsimp [ppartKey] at hsnd
  cases hpos : (f x).1.isPos
  · have hpos' : (f y).1.isPos = false := hfst ▸ hpos
    simp only [hpos, hpos', Bool.false_eq_true, ↓reduceIte] at hsnd
    exact hγ (OrderDual.toDual.injective (Sum.inr.inj (ofLex.injective hsnd)))
  · have hpos' : (f y).1.isPos = true := hfst ▸ hpos
    simp only [hpos, hpos', ↓reduceIte] at hsnd
    exact hγ (Sum.inl.inj (ofLex.injective hsnd))

private lemma ppartKey_lt_of_lt {P A N : Type*} [PartialOrder P] [LinearOrder A] [LinearOrder N]
    {Z : Set (Signed N)} {γ : P → A} {f : P → Z} (hf : IsZPartition Z γ f)
    {x y : P} (hxy : x < y) : ppartKey γ f x < ppartKey γ f y := by
  obtain ⟨hle, hpos, hneg⟩ := hf hxy
  rcases hle.eq_or_lt with heq | hlt
  · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq, ?_⟩)
    cases hx : (f x).1.isPos
    · have hy : (f y).1.isPos = false := heq ▸ hx
      dsimp [ppartKey]
      simp only [hy, Bool.false_eq_true, ↓reduceIte, Sum.Lex.inr_lt_inr_iff,
        OrderDual.toDual_lt_toDual]
      exact hneg (f x).1.val (Signed.ext rfl hx) (heq.symm.trans (Signed.ext rfl hx))
    · have hy : (f y).1.isPos = true := heq ▸ hx
      dsimp [ppartKey]
      simp only [hy, ↓reduceIte, Sum.Lex.inl_lt_inl_iff]
      exact hpos (f x).1.val (Signed.ext rfl hx) (heq.symm.trans (Signed.ext rfl hx))
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)

private lemma isZPartition_of_strictMono_ppartKey {P A N : Type*} [LinearOrder A] [LinearOrder N]
    {Z : Set (Signed N)} {γ : P → A} {n : ℕ} (e : Fin n ≃ P) (f : P → Z)
    (hmono : ∀ ⦃i j : Fin n⦄, i < j → ppartKey γ f (e i) < ppartKey γ f (e j)) :
    IsZPartition Z (γ ∘ e) (f ∘ e) := by
  intro i j hij
  have hlt := Prod.Lex.toLex_lt_toLex.mp (hmono hij)
  refine ⟨?_, fun k hi hj ↦ ?_, fun k hi hj ↦ ?_⟩
  · rcases hlt with hval | ⟨heq, _⟩
    · exact hval.le
    · exact heq.le
  · dsimp only [Function.comp_apply] at hi hj
    rcases hlt with hval | ⟨_, h2⟩
    · rw [hi, hj] at hval
      exact False.elim (lt_irrefl _ hval)
    · dsimp [ppartKey] at h2
      rw [hi, hj] at h2
      simpa [Signed.pos_isPos] using h2
  · dsimp only [Function.comp_apply] at hi hj
    rcases hlt with hval | ⟨_, h2⟩
    · rw [hi, hj] at hval
      exact False.elim (lt_irrefl _ hval)
    · dsimp [ppartKey] at h2
      rw [hi, hj] at h2
      simpa [Signed.neg_isPos] using h2

private lemma sigma_equiv_subtype_ext {P A N : Type*} [PartialOrder P] [LT A] [LT N]
    {Z : Set (Signed N)} {γ : P → A} {n : ℕ}
    {e₁ e₂ : {e : Fin n ≃ P // e.IsLinearExtension}} (he : e₁.1 = e₂.1)
    {g₁ : {g : Fin n → Z // IsZPartition Z (γ ∘ e₁.1) g}}
    {g₂ : {g : Fin n → Z // IsZPartition Z (γ ∘ e₂.1) g}} (hg : g₁.1 = g₂.1) :
    (⟨e₁, g₁⟩ : Σ e : {e : Fin n ≃ P // e.IsLinearExtension},
      {g : Fin n → Z // IsZPartition Z (γ ∘ e.1) g}) = ⟨e₂, g₂⟩ := by
  rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩; dsimp at he; subst he
  rcases g₁ with ⟨g₁, hg₁⟩; rcases g₂ with ⟨g₂, hg₂⟩; dsimp at hg; subst hg; rfl

private lemma sigma_equiv_fiber_ext {P A N : Type*} [PartialOrder P]
    [LT A] [LT N] {Z : Set (Signed N)} {γ : P → A} {d : N →₀ ℕ} {n : ℕ}
    {e₁ e₂ : {e : Fin n ≃ P // e.IsLinearExtension}} (he : e₁.1 = e₂.1)
    {g₁ : {g : Fin n → Z // IsZPartition Z (γ ∘ e₁.1) g ∧ monWeight (fun i ↦ (g i).1) = d}}
    {g₂ : {g : Fin n → Z // IsZPartition Z (γ ∘ e₂.1) g ∧ monWeight (fun i ↦ (g i).1) = d}}
    (hg : g₁.1 = g₂.1) :
    (⟨e₁, g₁⟩ : Σ e : {e : Fin n ≃ P // e.IsLinearExtension},
      {g : Fin n → Z // IsZPartition Z (γ ∘ e.1) g ∧ monWeight (fun i ↦ (g i).1) = d}) =
      ⟨e₂, g₂⟩ := by
  rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩; dsimp at he; subst he
  rcases g₁ with ⟨g₁, hg₁⟩; rcases g₂ with ⟨g₂, hg₂⟩; dsimp at hg; subst hg; rfl

/-- **Fundamental Lemma of $\mathcal{Z}$-enriched $P$-partitions (`prop:ppart-fundamental`)**:
when $\gamma : P \to A$ is injective, $\mathcal{Z}$-enriched $(P, \gamma)$-partitions stand in
canonical bijection with pairs $(e, g)$ where $e : \mathrm{Fin}\,|P| \simeq P$ is a linear extension
of $P$ and $g$ is a $\mathcal{Z}$-enriched $(\mathrm{Fin}\,|P|, \gamma \circ e)$-partition. -/
noncomputable def ppartFundamentalEquiv {P A N : Type*} [PartialOrder P] [Fintype P]
    [LinearOrder A] [LinearOrder N] (Z : Set (Signed N)) {γ : P → A}
    (hγ : Function.Injective γ) :
    {f : P → Z // IsZPartition Z γ f} ≃
      Σ e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension},
        {g : Fin (Fintype.card P) → Z // IsZPartition Z (γ ∘ e.1) g} where
  toFun f :=
    let ord := LinearOrder.lift' (ppartKey γ f.1) (ppartKey_injective hγ f.1)
    let iso := @Fintype.orderIsoFinOfCardEq P ord _ (Fintype.card P) rfl
    have he : iso.toEquiv.IsLinearExtension := by
      intro i j hij
      rcases hij.eq_or_lt with heq | hlt
      · exact (iso.toEquiv.injective heq).le
      · have hk : ppartKey γ f.1 (iso.toEquiv i) < ppartKey γ f.1 (iso.toEquiv j) :=
          ppartKey_lt_of_lt f.2 hlt
        exact (@OrderIso.le_iff_le _ _ _ ord.toLE iso i j).mp hk.le
    have hg : IsZPartition Z (γ ∘ iso.toEquiv) (f.1 ∘ iso.toEquiv) :=
      isZPartition_of_strictMono_ppartKey iso.toEquiv f.1 fun _ _ hij ↦
        (@OrderIso.lt_iff_lt _ _ _ ord.toPreorder iso _ _).mpr hij
    ⟨⟨iso.toEquiv, he⟩, ⟨f.1 ∘ iso.toEquiv, hg⟩⟩
  invFun eg :=
    ⟨eg.2.1 ∘ eg.1.1.symm, fun x y hxy ↦ by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        eg.2.2 (eg.1.2.symm_lt_of_lt hxy)⟩
  left_inv f := Subtype.ext (funext fun x ↦ by simp)
  right_inv eg := by
    rcases eg with ⟨⟨e, he⟩, ⟨g, hg⟩⟩
    let f : P → Z := g ∘ e.symm
    let ord := LinearOrder.lift' (ppartKey γ f) (ppartKey_injective hγ f)
    let iso := @Fintype.orderIsoFinOfCardEq P ord _ (Fintype.card P) rfl
    have hstrict : ∀ ⦃i j : Fin (Fintype.card P)⦄, i < j →
        ppartKey γ f (e i) < ppartKey γ f (e j) := by
      intro i j hij
      have hfg : ∀ k, f (e k) = g k := fun k ↦ by simp [f]
      obtain ⟨hle, hpos, hneg⟩ := hg hij
      rcases hle.eq_or_lt with heq | hlt
      · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simpa [hfg] using heq, ?_⟩)
        cases hgi : (g i).1.isPos
        · have hgj : (g j).1.isPos = false := heq ▸ hgi
          have hfi : (f (e i)).1.isPos = false := by simpa [hfg] using hgi
          have hfj : (f (e j)).1.isPos = false := by simpa [hfg] using hgj
          dsimp [ppartKey]
          simp only [hfi, hfj, Bool.false_eq_true, ↓reduceIte, Sum.Lex.inr_lt_inr_iff,
            OrderDual.toDual_lt_toDual]
          exact hneg (g i).1.val (Signed.ext rfl hgi) (heq.symm.trans (Signed.ext rfl hgi))
        · have hgj : (g j).1.isPos = true := heq ▸ hgi
          have hfi : (f (e i)).1.isPos = true := by simpa [hfg] using hgi
          have hfj : (f (e j)).1.isPos = true := by simpa [hfg] using hgj
          dsimp [ppartKey]
          simp only [hfi, hfj, ↓reduceIte, Sum.Lex.inl_lt_inl_iff]
          exact hpos (g i).1.val (Signed.ext rfl hgi) (heq.symm.trans (Signed.ext rfl hgi))
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by simpa [hfg] using hlt))
    have he_iso : @Equiv.IsLinearExtension (Fin (Fintype.card P)) P _ ord.toLE e := by
      intro i j hij
      by_contra hji
      exact absurd (hstrict (lt_of_not_ge hji)) (not_lt_of_ge hij)
    have he_eq : iso.toEquiv = e :=
      ((@Equiv.isLinearExtension_iff_eq_orderIsoFinOfCardEq P ord _ e).mp he_iso).symm
    exact sigma_equiv_subtype_ext he_eq (by
      funext i
      dsimp [f]
      change g (e.symm (iso.toEquiv i)) = g i
      rw [he_eq]
      simp)

@[simp]
lemma ppartFundamentalEquiv_apply_snd {P A N : Type*} [PartialOrder P] [Fintype P]
    [LinearOrder A] [LinearOrder N] (Z : Set (Signed N)) {γ : P → A}
    (hγ : Function.Injective γ) (f : {f : P → Z // IsZPartition Z γ f})
    (i : Fin (Fintype.card P)) :
    (ppartFundamentalEquiv Z hγ f).2.1 i = f.1 ((ppartFundamentalEquiv Z hγ f).1.1 i) := by
  dsimp [ppartFundamentalEquiv]

/-- `PaperLib.PPartition.ppartFundamentalEquiv` preserves monomial weights. -/
theorem monWeight_ppartFundamentalEquiv {P A N : Type*} [PartialOrder P] [Fintype P]
    [LinearOrder A] [LinearOrder N] (Z : Set (Signed N)) {γ : P → A}
    (hγ : Function.Injective γ) (f : {f : P → Z // IsZPartition Z γ f}) :
    monWeight (fun i ↦ ((ppartFundamentalEquiv Z hγ f).2.1 i).1) =
      monWeight (fun p ↦ (f.1 p).1) := by
  simp only [ppartFundamentalEquiv_apply_snd]
  exact monWeight_comp_equiv (ppartFundamentalEquiv Z hγ f).1.1 (fun p ↦ (f.1 p).1)

/-- Fiber-level equivalence for the Fundamental Lemma at a fixed exponent vector $d$. -/
noncomputable def ppartFundamentalFiberEquiv {P A N : Type*} [PartialOrder P] [Fintype P]
    [LinearOrder A] [LinearOrder N] (Z : Set (Signed N)) {γ : P → A}
    (hγ : Function.Injective γ) (d : N →₀ ℕ) :
    {f : P → Z // IsZPartition Z γ f ∧ monWeight (fun p ↦ (f p).1) = d} ≃
      Σ e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension},
        {g : Fin (Fintype.card P) → Z //
          IsZPartition Z (γ ∘ e.1) g ∧ monWeight (fun i ↦ (g i).1) = d} where
  toFun f :=
    let res := ppartFundamentalEquiv Z hγ ⟨f.1, f.2.1⟩
    ⟨res.1, ⟨res.2.1, res.2.2,
      (monWeight_ppartFundamentalEquiv Z hγ ⟨f.1, f.2.1⟩).trans f.2.2⟩⟩
  invFun eg :=
    let res := (ppartFundamentalEquiv Z hγ).symm ⟨eg.1, ⟨eg.2.1, eg.2.2.1⟩⟩
    ⟨res.1, res.2, by
      have hw := monWeight_ppartFundamentalEquiv Z hγ res
      rw [(ppartFundamentalEquiv Z hγ).apply_symm_apply] at hw
      exact hw.symm.trans eg.2.2.2⟩
  left_inv f := by
    rcases f with ⟨f, hf, hwf⟩
    refine Subtype.ext ?_
    change ((ppartFundamentalEquiv Z hγ).symm ((ppartFundamentalEquiv Z hγ) ⟨f, hf⟩)).1 = f
    exact congr_arg Subtype.val ((ppartFundamentalEquiv Z hγ).symm_apply_apply ⟨f, hf⟩)
  right_inv eg := by
    rcases eg with ⟨e, ⟨g, hg, hwg⟩⟩
    have hr := (ppartFundamentalEquiv Z hγ).apply_symm_apply ⟨e, ⟨g, hg⟩⟩
    exact sigma_equiv_fiber_ext (congr_arg (fun s ↦ s.1.1) hr)
      (by
        change ((ppartFundamentalEquiv Z hγ)
          ((ppartFundamentalEquiv Z hγ).symm ⟨e, ⟨g, hg⟩⟩)).2.1 = g
        have h1 : ∀ {x y : Σ e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension},
            {g : Fin (Fintype.card P) → Z // IsZPartition Z (γ ∘ e.1) g}},
            x = y → ∀ i, x.2.1 i = y.2.1 i := by
          intro x y hxy i; cases hxy; rfl
        exact funext (h1 hr))

/-- Generating-series identity for the Fundamental Lemma (`prop:ppart-fundamental`):
when $\gamma$ is injective, $K_{P,\gamma}^{\mathcal{Z}} = \sum_{e} K_{\mathrm{Fin}\,|P|, \gamma
\circ e}^{\mathcal{Z}}$, summed over all linear extensions $e$ of $P$. -/
theorem gf_eq_sum_linearExtension (R : Type*) {P A N : Type*} [Semiring R] [PartialOrder P]
    [Fintype P] [Fintype {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}]
    [LinearOrder A] [LinearOrder N] (Z : Set (Signed N)) {γ : P → A}
    (hγ : Function.Injective γ) :
    gf R Z γ =
      ∑ e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}, gf R Z (γ ∘ e.1) := by
  classical
  ext d
  rw [gf_coeff, map_sum]
  have : ∀ e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension},
      Finite {g : Fin (Fintype.card P) → Z //
        IsZPartition Z (γ ∘ e.1) g ∧ monWeight (fun i ↦ (g i).1) = d} :=
    fun e ↦ finite_isZPartition_fiber Z (γ ∘ e.1) d
  rw [Nat.card_congr (ppartFundamentalFiberEquiv Z hγ d), Nat.card_sigma]
  simp only [Nat.cast_sum, gf_coeff]

/-- Shuffle expansion for the product of two chain generating series:
$K_{\mathrm{Fin}\,n, \gamma \circ \mathrm{inl}}^{\mathcal{Z}} \cdot
K_{\mathrm{Fin}\,m, \gamma \circ \mathrm{inr}}^{\mathcal{Z}} = \sum_{e}
K_{\mathrm{Fin}\,(n + m), \gamma \circ e}^{\mathcal{Z}}$, summed over all $(n, m)$-shuffles
$e : \mathrm{Fin}\,(n + m) \simeq \mathrm{Fin}\,n \oplus \mathrm{Fin}\,m$. -/
theorem gf_fin_sum_eq_sum_shuffles (R : Type*) {n m : ℕ} {A N : Type*} [Semiring R]
    [LinearOrder A] [LinearOrder N]
    [Fintype {e : Fin (n + m) ≃ Fin n ⊕ Fin m // e.IsLinearExtension}]
    (Z : Set (Signed N)) {γ : Fin n ⊕ Fin m → A}
    (hγ : Function.Injective γ) :
    gf R Z (γ ∘ Sum.inl) * gf R Z (γ ∘ Sum.inr) =
      ∑ e : {e : Fin (n + m) ≃ Fin n ⊕ Fin m // e.IsLinearExtension}, gf R Z (γ ∘ e.1) := by
  classical
  rw [← gf_sum R Z γ, gf_eq_sum_linearExtension R Z hγ]
  have hcard : Fintype.card (Fin n ⊕ Fin m) = n + m := by simp
  let finIso : Fin (Fintype.card (Fin n ⊕ Fin m)) ≃o Fin (n + m) :=
    ⟨finCongr hcard, Iff.rfl⟩
  let shuffleEquiv :
      {e : Fin (Fintype.card (Fin n ⊕ Fin m)) ≃ Fin n ⊕ Fin m // e.IsLinearExtension} ≃
        {e : Fin (n + m) ≃ Fin n ⊕ Fin m // e.IsLinearExtension} :=
    { toFun := fun e ↦ ⟨finIso.toEquiv.symm.trans e.1, fun i j hij ↦
        finIso.symm.le_iff_le.mp (e.2 hij)⟩
      invFun := fun e ↦ ⟨finIso.toEquiv.trans e.1, fun i j hij ↦
        finIso.le_iff_le.mp (e.2 hij)⟩
      left_inv := fun e ↦ Subtype.ext (Equiv.ext fun i ↦ by simp [finIso])
      right_inv := fun e ↦ Subtype.ext (Equiv.ext fun i ↦ by simp [finIso]) }
  refine Fintype.sum_equiv shuffleEquiv _ _ fun e ↦ ?_
  exact (gf_orderIso R Z (γ ∘ e.1) finIso.symm).symm

end FundamentalLemma

/-! ### 5. Adding a single relation to a partial order -/

section AddRelOrder

/-- The binary relation on $P$ obtained by adjoining $u \le v$ to $\le$ and taking transitive
closure: $x \le_{P'} y \iff x \le y \lor (x \le u \land v \le y)$. -/
@[expose] def addRelLe {P : Type*} [LE P] (u v x y : P) : Prop :=
  x ≤ y ∨ (x ≤ u ∧ v ≤ y)

/-- Definitional characterization of `PaperLib.PPartition.addRelLe`. -/
theorem addRelLe_def {P : Type*} [LE P] (u v x y : P) :
    addRelLe u v x y ↔ x ≤ y ∨ (x ≤ u ∧ v ≤ y) :=
  Iff.rfl

/-- Given a partial order $P$ and elements $u, v \in P$ with $v \not\le u$, the partial order on $P$
generated by adjoining $u < v$ (`lem:poset-add-rel`). -/
@[expose, instance_reducible]
def addRelOrder {P : Type*} [PartialOrder P] (u v : P) (huv : ¬ v ≤ u) : PartialOrder P where
  le := addRelLe u v
  lt x y := x < y ∨ (x ≤ u ∧ v ≤ y)
  le_refl x := Or.inl le_rfl
  le_trans x y z hxy hyz := by
    rcases hxy with hxy | ⟨hxu, hvy⟩ <;> rcases hyz with hyz | ⟨hyu, hvz⟩
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr ⟨hxy.trans hyu, hvz⟩
    · exact Or.inr ⟨hxu, hvy.trans hyz⟩
    · exact Or.inr ⟨hxu, hvz⟩
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | ⟨hxu, hvy⟩ <;> rcases hyx with hyx | ⟨hyu, hvx⟩
    · exact le_antisymm hxy hyx
    · exact False.elim (huv ((hvx.trans hxy).trans hyu))
    · exact False.elim (huv ((hvy.trans hyx).trans hxu))
    · exact False.elim (huv (hvy.trans hyu))
  lt_iff_le_not_ge x y := by
    constructor
    · rintro (hlt | ⟨hxu, hvy⟩)
      · refine ⟨Or.inl hlt.le, ?_⟩
        rintro (hyx | ⟨hyu, hvx⟩)
        · exact hlt.not_ge hyx
        · exact huv (hvx.trans (hlt.le.trans hyu))
      · refine ⟨Or.inr ⟨hxu, hvy⟩, ?_⟩
        rintro (hyx | ⟨hyu, _⟩)
        · exact huv ((hvy.trans hyx).trans hxu)
        · exact huv (hvy.trans hyu)
    · rintro ⟨hxy, hnyx⟩
      rcases hxy with hxy | ⟨hxu, hvy⟩
      · exact Or.inl (lt_of_le_not_ge hxy fun hyx ↦ hnyx (Or.inl hyx))
      · exact Or.inr ⟨hxu, hvy⟩

/-- Characterization of `≤` in `PaperLib.PPartition.addRelOrder`. -/
@[simp]
lemma addRelOrder_le_iff {P : Type*} [PartialOrder P] {u v : P} (huv : ¬ v ≤ u) (x y : P) :
    (addRelOrder u v huv).le x y ↔ x ≤ y ∨ (x ≤ u ∧ v ≤ y) :=
  Iff.rfl

/-- Characterization of `<` in `PaperLib.PPartition.addRelOrder`. -/
@[simp]
lemma addRelOrder_lt_iff {P : Type*} [PartialOrder P] {u v : P} (huv : ¬ v ≤ u) (x y : P) :
    (addRelOrder u v huv).lt x y ↔ x < y ∨ (x ≤ u ∧ v ≤ y) :=
  Iff.rfl

/-- `PaperLib.PPartition.addRelOrder u v huv` extends the weak order of $P$. -/
theorem le_addRelOrder_of_le {P : Type*} [PartialOrder P] {u v : P} (huv : ¬ v ≤ u)
    {x y : P} (hxy : x ≤ y) : (addRelOrder u v huv).le x y :=
  Or.inl hxy

/-- `PaperLib.PPartition.addRelOrder u v huv` extends the strict order of $P$. -/
theorem lt_addRelOrder_of_lt {P : Type*} [PartialOrder P] {u v : P} (huv : ¬ v ≤ u)
    {x y : P} (hxy : x < y) : (addRelOrder u v huv).lt x y :=
  Or.inl hxy

/-- In `PaperLib.PPartition.addRelOrder u v huv`, the adjoined strict inequality $u < v$ holds. -/
theorem addRelOrder_lt_self {P : Type*} [PartialOrder P] (u v : P) (huv : ¬ v ≤ u) :
    (addRelOrder u v huv).lt u v :=
  Or.inr ⟨le_rfl, le_rfl⟩

/-- Smallest-extension property (`lem:poset-add-rel`): any transitive relation on $P$ extending
$\le$ in which $u \le v$ contains the weak order `PaperLib.PPartition.addRelOrder u v huv`. -/
theorem addRelOrder_le_smallest {P : Type*} [PartialOrder P] {u v : P} (huv : ¬ v ≤ u)
    (r : P → P → Prop) (hr_trans : ∀ ⦃x y z : P⦄, r x y → r y z → r x z)
    (hext : ∀ ⦃x y : P⦄, x ≤ y → r x y) (huv_r : r u v)
    {x y : P} (hxy : (addRelOrder u v huv).le x y) : r x y := by
  rcases hxy with hxy | ⟨hxu, hvy⟩
  · exact hext hxy
  · exact hr_trans (hext hxu) (hr_trans huv_r (hext hvy))

/-- Characterization of linear extensions of `PaperLib.PPartition.addRelOrder u v huv`:
$e : \alpha \simeq P$ is a linear extension of `addRelOrder u v huv` if and only if $e$ is a
linear extension of $P$ and $e^{-1}(u) < e^{-1}(v)$ in $\alpha$. -/
theorem isLinearExtension_addRelOrder_iff {α P : Type*} [PartialOrder α] [PartialOrder P]
    {u v : P} (huv : ¬ v ≤ u) (e : α ≃ P) :
    @Equiv.IsLinearExtension α P _ (addRelOrder u v huv).toLE e ↔
      e.IsLinearExtension ∧ e.symm u < e.symm v := by
  refine ⟨fun he' ↦ ⟨fun i j hij ↦ he' (le_addRelOrder_of_le huv hij), ?_⟩,
      fun ⟨he, hlt⟩ i j hij ↦ ?_⟩
  · have huv_le : (addRelOrder u v huv).le (e (e.symm u)) (e (e.symm v)) := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Or.inr ⟨le_rfl, le_rfl⟩
    refine lt_of_le_of_ne (he' huv_le) fun heq ↦ huv ?_
    have heq' : u = v := by simpa using congr_arg e heq
    exact heq' ▸ le_rfl
  · rcases (addRelOrder_le_iff huv _ _).mp hij with hle | ⟨hxu, hvy⟩
    · exact he hle
    · have h1 := ((he.symm_le_of_le hxu).trans_lt hlt).le.trans (he.symm_le_of_le hvy)
      simpa only [Equiv.symm_apply_apply] using h1

end AddRelOrder

end PaperLib.PPartition
