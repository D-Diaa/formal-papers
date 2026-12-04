module

public import PaperLib.CategoryTheory.OmegaCategory.Defs
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.WithBot

/-!
# Street Single-Sorted $\omega^+$-Categories, $\omega$-Categories, and Strict $n$-Categories

This module develops the infinite-dimensional layer of Street's single-sorted hierarchy of strict
higher categories on top of `CategoryTheory.StreetOneCat` and `CategoryTheory.IsStreetTwoCat`,
together with canonical promotions from finite dimensions, the total-arrow bridge from Mathlib
categories, and the non-cellular lattice $\mathbb{N} \cup \{\infty\}$:
1. **Single-Sorted $\omega^+$-Categories**:
   Axiomatized single-sorted $\omega^+$-category structures `CategoryTheory.StreetOmegaPlusCat`
   (`level : ℕ → StreetOneCat C` with pairwise `IsStreetTwoCat` compatibility for $m < n$),
   levelwise operations (`src`, `tgt`, `comp`), unit and associativity laws, and cross-level
   globularity, boundary functoriality, and middle-four interchange laws.
2. **Cellular Stabilization, $\omega$-Categories, and Strict $n$-Categories**:
   $n$-cells (`StreetOmegaPlusCat.IsNCell`), finite-dimensional cells (`StreetOmegaPlusCat.IsCell`),
   upward monotonicity (`isNCell_mono`), closure under arbitrary $k$-sources, $k$-targets, and
   $k$-compositions, the strict $\omega$-category mixin `CategoryTheory.IsOmegaCat`, the strict
   $n$-category mixin `CategoryTheory.IsStrictNCat`, and discrete-level characterizations
   (`isStrictNCat_iff_level_self_eq_discrete`, `isStrictNCat_iff_level_eq_discrete`,
   `isStrictNCat_zero_iff_eq_discrete`).
3. **Finite-Level Promotions and the Mathlib Arrow Bridge**:
   Discrete $\omega^+$-categories (`StreetOmegaPlusCat.discrete`), canonical promotions
   `StreetOmegaPlusCat.ofOneCat` and `StreetOmegaPlusCat.ofTwoCat`, structural reconstruction
   (`eq_ofOneCat_of_isStrictNCat_one`, `eq_ofTwoCat_of_isStrictNCat_two`), and the total-arrow
   strict $1$-category `StreetOmegaPlusCat.ofArrow C` on `CategoryTheory.Arrow C`.
4. **Extended Natural-Number Lattice and Non-Vacuity Witnesses**:
   The canonical non-cellular $\omega^+$-category `StreetOmegaPlusCat.withTopNat` on `WithTop ℕ`,
   exact cellular characterizations, and nontrivial positive and negative witnesses for
   `IsOmegaCat` and `IsStrictNCat`.

## Main declarations

- `CategoryTheory.StreetOmegaPlusCat`, `CategoryTheory.StreetOmegaPlusCat.src`,
  `CategoryTheory.StreetOmegaPlusCat.tgt`, `CategoryTheory.StreetOmegaPlusCat.comp`
- `CategoryTheory.StreetOmegaPlusCat.IsNCell`, `CategoryTheory.StreetOmegaPlusCat.IsCell`,
  `CategoryTheory.StreetOmegaPlusCat.isNCell_mono`,
  `CategoryTheory.StreetOmegaPlusCat.isNCell_comp`, `CategoryTheory.StreetOmegaPlusCat.isCell_comp`
- `CategoryTheory.IsOmegaCat`, `CategoryTheory.IsStrictNCat`,
  `CategoryTheory.IsStrictNCat.isOmegaCat`, `CategoryTheory.IsStrictNCat.mono`,
  `CategoryTheory.isStrictNCat_iff_level_self_eq_discrete`,
  `CategoryTheory.isStrictNCat_iff_level_eq_discrete`,
  `CategoryTheory.isStrictNCat_zero_iff_eq_discrete`
- `CategoryTheory.StreetOmegaPlusCat.discrete`, `CategoryTheory.StreetOmegaPlusCat.ofOneCat`,
  `CategoryTheory.StreetOmegaPlusCat.ofTwoCat`, `CategoryTheory.StreetOmegaPlusCat.ofArrow`,
  `CategoryTheory.StreetOmegaPlusCat.withTopNat`
-/

@[expose] public section

section StreetOmegaPlusCategory

namespace CategoryTheory

/-- A single-sorted strict $\omega^+$-category structure on a carrier type `C` in Street's sense,
consisting of a countably indexed family `level : ℕ → StreetOneCat C` of single-sorted
$1$-category structures $(s_n, t_n, *_n)$ such that for every pair $m < n$, `(level m, level n)`
is a single-sorted strict $2$-category (`CategoryTheory.IsStreetTwoCat`). -/
structure StreetOmegaPlusCat (C : Type*) where
  /-- The $n$-th single-sorted $1$-category structure $(s_n, t_n, *_n)$ on `C`. -/
  level : ℕ → StreetOneCat C
  /-- Pairwise $2$-category compatibility: for all $m < n$, `(level m, level n)` forms a
  single-sorted strict $2$-category. -/
  twoCat : ∀ ⦃m n : ℕ⦄, m < n → IsStreetTwoCat (level m) (level n)

namespace StreetOmegaPlusCat

variable {C : Type*}

/-- Level-$n$ projection of `StreetOmegaPlusCat.mk`. -/
@[simp]
lemma mk_level (lv : ℕ → StreetOneCat C)
    (h : ∀ ⦃m n : ℕ⦄, m < n → IsStreetTwoCat (lv m) (lv n)) (n : ℕ) :
    (StreetOmegaPlusCat.mk lv h).level n = lv n := rfl

/-- Two single-sorted $\omega^+$-category structures on `C` are equal if and only if they agree at
every $1$-categorical level $n \in \mathbb{N}$. -/
@[ext]
lemma ext {D₁ D₂ : StreetOmegaPlusCat C} (h : ∀ n : ℕ, D₁.level n = D₂.level n) : D₁ = D₂ := by
  rcases D₁ with ⟨l₁, _⟩; rcases D₂ with ⟨l₂, _⟩
  congr; exact funext h

/-- The $n$-source map $s_n : C \to C$ of a single-sorted $\omega^+$-category. -/
def src (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) : C := (D.level n).src x

/-- Unfolding equation for `StreetOmegaPlusCat.src`. -/
lemma src_def (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) : D.src n x = (D.level n).src x := rfl

/-- Rewriting `(D.level n).src` into `D.src n`. -/
@[simp, grind =] lemma level_src (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    (D.level n).src x = D.src n x := rfl

/-- Level-$n$ source map of `StreetOmegaPlusCat.mk`. -/
@[simp, grind =] lemma mk_src (lv : ℕ → StreetOneCat C)
    (h : ∀ ⦃m n : ℕ⦄, m < n → IsStreetTwoCat (lv m) (lv n)) (n : ℕ) (x : C) :
    (StreetOmegaPlusCat.mk lv h).src n x = (lv n).src x := rfl

/-- The $n$-target map $t_n : C \to C$ of a single-sorted $\omega^+$-category. -/
def tgt (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) : C := (D.level n).tgt x

/-- Unfolding equation for `StreetOmegaPlusCat.tgt`. -/
lemma tgt_def (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) : D.tgt n x = (D.level n).tgt x := rfl

/-- Rewriting `(D.level n).tgt` into `D.tgt n`. -/
@[simp, grind =] lemma level_tgt (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    (D.level n).tgt x = D.tgt n x := rfl

/-- Level-$n$ target map of `StreetOmegaPlusCat.mk`. -/
@[simp, grind =] lemma mk_tgt (lv : ℕ → StreetOneCat C)
    (h : ∀ ⦃m n : ℕ⦄, m < n → IsStreetTwoCat (lv m) (lv n)) (n : ℕ) (x : C) :
    (StreetOmegaPlusCat.mk lv h).tgt n x = (lv n).tgt x := rfl

/-- The partial $n$-composition $a *_n b$ in a single-sorted $\omega^+$-category, defined whenever
$s_n(a) = t_n(b)$. -/
def comp (D : StreetOmegaPlusCat C) (n : ℕ) (a b : C) (h : D.src n a = D.tgt n b) : C :=
  (D.level n).comp a b h

/-- Unfolding equation for `StreetOmegaPlusCat.comp`. -/
lemma comp_def (D : StreetOmegaPlusCat C) (n : ℕ) (a b : C) (h : D.src n a = D.tgt n b) :
    D.comp n a b h = (D.level n).comp a b h := rfl

/-- Rewriting `(D.level n).comp` into `D.comp n`. -/
@[simp, grind =] lemma level_comp (D : StreetOmegaPlusCat C) (n : ℕ) (a b : C)
    (h : (D.level n).src a = (D.level n).tgt b) : (D.level n).comp a b h = D.comp n a b h := rfl

/-- Level-$n$ partial composition of `StreetOmegaPlusCat.mk`. -/
@[simp, grind =] lemma mk_comp (lv : ℕ → StreetOneCat C)
    (h : ∀ ⦃m n : ℕ⦄, m < n → IsStreetTwoCat (lv m) (lv n)) (n : ℕ) (a b : C)
    (hab : (StreetOmegaPlusCat.mk lv h).src n a = (StreetOmegaPlusCat.mk lv h).tgt n b) :
    (StreetOmegaPlusCat.mk lv h).comp n a b hab = (lv n).comp a b hab := rfl

/-- Partial $n$-composition is proof-irrelevant in the witness `D.src n a = D.tgt n b`. -/
lemma comp_congr {D : StreetOmegaPlusCat C} {n : ℕ} {a b : C}
    (h₁ h₂ : D.src n a = D.tgt n b) : D.comp n a b h₁ = D.comp n a b h₂ := rfl

/-- Congruence of partial $n$-composition across equal cells. -/
lemma comp_congr_cells {D : StreetOmegaPlusCat C} {n : ℕ} {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : D.src n a₁ = D.tgt n b₁)
    (h₂ : D.src n a₂ = D.tgt n b₂) : D.comp n a₁ b₁ h₁ = D.comp n a₂ b₂ h₂ := by
  subst ha hb; rfl

/-- Idempotence of $n$-source: $s_n(s_n(x)) = s_n(x)$. -/
@[simp, grind =] lemma src_src (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    D.src n (D.src n x) = D.src n x := (D.level n).src_src x

/-- Target of an $n$-source: $t_n(s_n(x)) = s_n(x)$. -/
@[simp, grind =] lemma tgt_src (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    D.tgt n (D.src n x) = D.src n x := (D.level n).tgt_src x

/-- Idempotence of $n$-target: $t_n(t_n(x)) = t_n(x)$. -/
@[simp, grind =] lemma tgt_tgt (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    D.tgt n (D.tgt n x) = D.tgt n x := (D.level n).tgt_tgt x

/-- Source of an $n$-target: $s_n(t_n(x)) = t_n(x)$. -/
@[simp, grind =] lemma src_tgt (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    D.src n (D.tgt n x) = D.tgt n x := (D.level n).src_tgt x

/-- $n$-source of an $n$-composite: $s_n(a *_n b) = s_n(b)$. -/
@[simp, grind =] lemma src_comp (D : StreetOmegaPlusCat C) (n : ℕ) {a b : C}
    (h : D.src n a = D.tgt n b) : D.src n (D.comp n a b h) = D.src n b := (D.level n).src_comp h

/-- $n$-target of an $n$-composite: $t_n(a *_n b) = t_n(a)$. -/
@[simp, grind =] lemma tgt_comp_eq (D : StreetOmegaPlusCat C) (n : ℕ) {a b : C}
    (h : D.src n a = D.tgt n b) : D.tgt n (D.comp n a b h) = D.tgt n a := (D.level n).tgt_comp_eq h

/-- Fixed points of $s_n$ and fixed points of $t_n$ coincide at every level $n \in \mathbb{N}$. -/
lemma src_eq_self_iff_tgt_eq_self (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    D.src n x = x ↔ D.tgt n x = x := (D.level n).src_eq_self_iff_tgt_eq_self x

/-- Right unit law at level $n$ along $t_n$-fixed cells: $t_n(v) = v \implies a *_n v = a$. -/
lemma comp_right_id (D : StreetOmegaPlusCat C) (n : ℕ) {a v : C} (hv : D.tgt n v = v)
    (h : D.src n a = D.tgt n v) : D.comp n a v h = a := (D.level n).comp_right_id hv h

/-- Left unit law at level $n$ along $s_n$-fixed cells: $s_n(u) = u \implies u *_n a = a$. -/
lemma comp_left_id (D : StreetOmegaPlusCat C) (n : ℕ) {u a : C} (hu : D.src n u = u)
    (h : D.src n u = D.tgt n a) : D.comp n u a h = a := (D.level n).comp_left_id hu h

/-- Proof-irrelevant associativity of $n$-composition: $a *_n (b *_n c) = (a *_n b) *_n c$. -/
lemma comp_assoc' (D : StreetOmegaPlusCat C) (n : ℕ) {a b c : C}
    (hab : D.src n a = D.tgt n b) (hbc : D.src n b = D.tgt n c)
    (ha_bc : D.src n a = D.tgt n (D.comp n b c hbc))
    (hab_c : D.src n (D.comp n a b hab) = D.tgt n c) :
    D.comp n a (D.comp n b c hbc) ha_bc = D.comp n (D.comp n a b hab) c hab_c :=
  (D.level n).comp_assoc' hab hbc ha_bc hab_c

/-- Associativity of $n$-composition $a *_n (b *_n c) = (a *_n b) *_n c$ with canonically derived
outer composability witnesses. -/
lemma comp_assoc (D : StreetOmegaPlusCat C) (n : ℕ) {a b c : C}
    (hab : D.src n a = D.tgt n b) (hbc : D.src n b = D.tgt n c) :
    D.comp n a (D.comp n b c hbc) (hab.trans (D.tgt_comp_eq n hbc).symm) =
      D.comp n (D.comp n a b hab) c ((D.src_comp n hab).trans hbc) :=
  (D.level n).comp_assoc hab hbc

/-- Right boundary unit identity $a *_n s_n(a) = a$. -/
lemma comp_src (D : StreetOmegaPlusCat C) (n : ℕ) (a : C) :
    D.comp n a (D.src n a) (D.tgt_src n a).symm = a := (D.level n).comp_src a

/-- Left boundary unit identity $t_n(a) *_n a = a$. -/
lemma tgt_comp (D : StreetOmegaPlusCat C) (n : ℕ) (a : C) :
    D.comp n (D.tgt n a) a (D.src_tgt n a) = a := (D.level n).tgt_comp a

/-- Globularity identity $s_m(s_n(a)) = s_m(a)$ for $m < n$. -/
lemma src_low_src_high (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) (a : C) :
    D.src m (D.src n a) = D.src m a := (D.twoCat hmn).src_low_src_high a

/-- Cross-level boundary identity $s_n(s_m(a)) = s_m(a)$ for $m < n$. -/
lemma src_high_src_low (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) (a : C) :
    D.src n (D.src m a) = D.src m a := (D.twoCat hmn).src_high_src_low a

/-- Globularity identity $t_m(t_n(a)) = t_m(a)$ for $m < n$. -/
lemma tgt_low_tgt_high (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) (a : C) :
    D.tgt m (D.tgt n a) = D.tgt m a := (D.twoCat hmn).tgt_low_tgt_high a

/-- Cross-level boundary identity $t_n(t_m(a)) = t_m(a)$ for $m < n$. -/
lemma tgt_high_tgt_low (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) (a : C) :
    D.tgt n (D.tgt m a) = D.tgt m a := (D.twoCat hmn).tgt_high_tgt_low a

/-- Globularity identity $s_m(t_n(a)) = s_m(a)$ for $m < n$. -/
lemma src_low_tgt_high (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) (a : C) :
    D.src m (D.tgt n a) = D.src m a := (D.twoCat hmn).src_low_tgt_high a

/-- Cross-level boundary identity $t_n(s_m(a)) = s_m(a)$ for $m < n$. -/
lemma tgt_high_src_low (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) (a : C) :
    D.tgt n (D.src m a) = D.src m a := (D.twoCat hmn).tgt_high_src_low a

/-- Globularity identity $t_m(s_n(a)) = t_m(a)$ for $m < n$. -/
lemma tgt_low_src_high (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) (a : C) :
    D.tgt m (D.src n a) = D.tgt m a := (D.twoCat hmn).tgt_low_src_high a

/-- Cross-level boundary identity $s_n(t_m(a)) = t_m(a)$ for $m < n$. -/
lemma src_high_tgt_low (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) (a : C) :
    D.src n (D.tgt m a) = D.tgt m a := (D.twoCat hmn).src_high_tgt_low a

/-- Functoriality of $s_n$ over $*_m$ ($s_n(a *_m b) = s_n(a) *_m s_n(b)$) for $m < n$. -/
lemma src_high_comp_low (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) {a b : C}
    (hab : D.src m a = D.tgt m b) (h' : D.src m (D.src n a) = D.tgt m (D.src n b)) :
    D.src n (D.comp m a b hab) = D.comp m (D.src n a) (D.src n b) h' :=
  (D.twoCat hmn).src_high_comp_low hab h'

/-- Functoriality of $t_n$ over $*_m$ ($t_n(a *_m b) = t_n(a) *_m t_n(b)$) for $m < n$. -/
lemma tgt_high_comp_low (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) {a b : C}
    (hab : D.src m a = D.tgt m b) (h' : D.src m (D.tgt n a) = D.tgt m (D.tgt n b)) :
    D.tgt n (D.comp m a b hab) = D.comp m (D.tgt n a) (D.tgt n b) h' :=
  (D.twoCat hmn).tgt_high_comp_low hab h'

/-- Derived lower-source preservation $s_m(a *_n b) = s_m(a)$ under higher composition ($m < n$). -/
lemma src_low_comp_high (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) {a b : C}
    (hab : D.src n a = D.tgt n b) : D.src m (D.comp n a b hab) = D.src m a :=
  (D.twoCat hmn).src_low_comp_high hab

/-- Derived lower-target preservation $t_m(a *_n b) = t_m(a)$ under higher composition ($m < n$). -/
lemma tgt_low_comp_high (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) {a b : C}
    (hab : D.src n a = D.tgt n b) : D.tgt m (D.comp n a b hab) = D.tgt m a :=
  (D.twoCat hmn).tgt_low_comp_high hab

/-- Middle-four interchange law $(a *_n b) *_m (c *_n d) = (a *_m c) *_n (b *_m d)$ for $m < n$
and arbitrary outer composability witnesses. -/
lemma interchange (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) {a b c d : C}
    (hab : D.src n a = D.tgt n b) (hcd : D.src n c = D.tgt n d)
    (hac : D.src m a = D.tgt m c) (hbd : D.src m b = D.tgt m d)
    (h_outer₀ : D.src m (D.comp n a b hab) = D.tgt m (D.comp n c d hcd))
    (h_outer₁ : D.src n (D.comp m a c hac) = D.tgt n (D.comp m b d hbd)) :
    D.comp m (D.comp n a b hab) (D.comp n c d hcd) h_outer₀ =
      D.comp n (D.comp m a c hac) (D.comp m b d hbd) h_outer₁ :=
  (D.twoCat hmn).interchange hab hcd hac hbd h_outer₀ h_outer₁

/-- For $m < n$, the fourth interchange composability condition $s_m(b) = t_m(d)$ follows from
$s_n(a) = t_n(b)$, $s_n(c) = t_n(d)$, and $s_m(a) = t_m(c)$. -/
lemma src_low_eq_tgt_low_of_composable (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n)
    {a b c d : C} (hab : D.src n a = D.tgt n b) (hcd : D.src n c = D.tgt n d)
    (hac : D.src m a = D.tgt m c) : D.src m b = D.tgt m d :=
  (D.twoCat hmn).src_low_eq_tgt_low_of_composable hab hcd hac

/-- Three-hypothesis middle-four interchange law $(a *_n b) *_m (c *_n d) = (a *_m c) *_n (b *_m d)$
for $m < n$. -/
lemma interchange_of_three (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m < n) {a b c d : C}
    (hab : D.src n a = D.tgt n b) (hcd : D.src n c = D.tgt n d) (hac : D.src m a = D.tgt m c)
    (h_outer₀ : D.src m (D.comp n a b hab) = D.tgt m (D.comp n c d hcd))
    (h_outer₁ : D.src n (D.comp m a c hac) =
      D.tgt n (D.comp m b d (D.src_low_eq_tgt_low_of_composable hmn hab hcd hac))) :
    D.comp m (D.comp n a b hab) (D.comp n c d hcd) h_outer₀ =
      D.comp n (D.comp m a c hac)
        (D.comp m b d (D.src_low_eq_tgt_low_of_composable hmn hab hcd hac)) h_outer₁ :=
  (D.twoCat hmn).interchange_of_three hab hcd hac h_outer₀ h_outer₁

end StreetOmegaPlusCat

end CategoryTheory

end StreetOmegaPlusCategory

section CellularityAndStrictNCategories

namespace CategoryTheory

namespace StreetOmegaPlusCat

variable {C : Type*}

/-- An element $x \in C$ is an $n$-cell of `D` if it is fixed by the $n$-th source map
(`D.src n x = x`). -/
def IsNCell (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) : Prop := D.src n x = x

/-- Characterization of $n$-cells of `D` as fixed points of `D.src n`. -/
@[simp, grind =] lemma isNCell_iff (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    D.IsNCell n x ↔ D.src n x = x := Iff.rfl

/-- An element of `C` is an $n$-cell of `D` if and only if it is a $0$-cell of `D.level n`. -/
lemma isNCell_iff_isZeroCell (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    D.IsNCell n x ↔ (D.level n).IsZeroCell x :=
  (StreetOneCat.isZeroCell_iff (D.level n) x).symm

/-- An element is an $n$-cell of `D` if and only if it is fixed by the $n$-target map $t_n$. -/
lemma isNCell_iff_tgt_eq_self (D : StreetOmegaPlusCat C) (n : ℕ) (x : C) :
    D.IsNCell n x ↔ D.tgt n x = x := (D.level n).src_eq_self_iff_tgt_eq_self x

/-- An element $x \in C$ is a finite-dimensional cell of `D` if $s_n(x) = x$ for some
$n \in \mathbb{N}$. -/
def IsCell (D : StreetOmegaPlusCat C) (x : C) : Prop := ∃ n : ℕ, D.IsNCell n x

/-- Characterization of finite-dimensional cells as elements fixed by `D.src n` for some `n`. -/
@[grind =] lemma isCell_iff (D : StreetOmegaPlusCat C) (x : C) :
    D.IsCell x ↔ ∃ n : ℕ, D.IsNCell n x := Iff.rfl

/-- Every $n$-cell is a finite-dimensional cell. -/
lemma IsNCell.isCell {D : StreetOmegaPlusCat C} {n : ℕ} {x : C} (hx : D.IsNCell n x) :
    D.IsCell x := ⟨n, hx⟩

/-- Upward monotonicity of $n$-cells: if $m \le n$, every $m$-cell is an $n$-cell. -/
lemma isNCell_mono (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m ≤ n) {x : C}
    (hx : D.IsNCell m x) : D.IsNCell n x := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact hx
  · rw [isNCell_iff_isZeroCell] at hx ⊢
    exact (D.twoCat hlt).isZeroCell_high_of_low hx

/-- If $x$ is an $m$-cell and $m \le n$, then $s_n(x) = x$. -/
lemma src_eq_self_of_isNCell (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m ≤ n) {x : C}
    (hx : D.IsNCell m x) : D.src n x = x := D.isNCell_mono hmn hx

/-- If $x$ is an $m$-cell and $m \le n$, then $t_n(x) = x$. -/
lemma tgt_eq_self_of_isNCell (D : StreetOmegaPlusCat C) {m n : ℕ} (hmn : m ≤ n) {x : C}
    (hx : D.IsNCell m x) : D.tgt n x = x :=
  (D.isNCell_iff_tgt_eq_self n x).mp (D.isNCell_mono hmn hx)

/-- Composing on the right at level $n$ with an $n$-cell returns the left operand. -/
lemma comp_eq_of_isNCell (D : StreetOmegaPlusCat C) {n : ℕ} {u v : C}
    (hv : D.IsNCell n v) (h : D.src n u = D.tgt n v) : D.comp n u v h = u :=
  (D.level n).comp_eq_of_isZeroCell ((D.isNCell_iff_isZeroCell n v).mp hv) h

/-- Composing on the left at level $n$ with an $n$-cell returns the right operand. -/
lemma left_comp_eq_of_isNCell (D : StreetOmegaPlusCat C) {n : ℕ} {u v : C}
    (hu : D.IsNCell n u) (h : D.src n u = D.tgt n v) : D.comp n u v h = v :=
  (D.level n).left_comp_eq_of_isZeroCell ((D.isNCell_iff_isZeroCell n u).mp hu) h

/-- Any two $n$-composable $n$-cells are equal. -/
lemma eq_of_isNCell_composable (D : StreetOmegaPlusCat C) {n : ℕ} {u v : C}
    (hu : D.IsNCell n u) (hv : D.IsNCell n v) (h : D.src n u = D.tgt n v) : u = v :=
  (D.level n).eq_of_isZeroCell_composable
    ((D.isNCell_iff_isZeroCell n u).mp hu) ((D.isNCell_iff_isZeroCell n v).mp hv) h

/-- Every $k$-source $s_k(x)$ is a $k$-cell. -/
lemma isNCell_src_self (D : StreetOmegaPlusCat C) (k : ℕ) (x : C) :
    D.IsNCell k (D.src k x) := D.src_src k x

/-- Every $k$-target $t_k(x)$ is a $k$-cell. -/
lemma isNCell_tgt_self (D : StreetOmegaPlusCat C) (k : ℕ) (x : C) :
    D.IsNCell k (D.tgt k x) := D.src_tgt k x

/-- Closure of $n$-cells under arbitrary $k$-source maps $s_k$. -/
lemma isNCell_src (D : StreetOmegaPlusCat C) {n : ℕ} (k : ℕ) {x : C} (hx : D.IsNCell n x) :
    D.IsNCell n (D.src k x) := by
  rcases le_or_gt k n with hkn | hnk
  · exact D.isNCell_mono hkn (D.isNCell_src_self k x)
  · rw [D.src_eq_self_of_isNCell (Nat.le_of_lt hnk) hx]; exact hx

/-- Closure of $n$-cells under arbitrary $k$-target maps $t_k$. -/
lemma isNCell_tgt (D : StreetOmegaPlusCat C) {n : ℕ} (k : ℕ) {x : C} (hx : D.IsNCell n x) :
    D.IsNCell n (D.tgt k x) := by
  rcases le_or_gt k n with hkn | hnk
  · exact D.isNCell_mono hkn (D.isNCell_tgt_self k x)
  · rw [D.tgt_eq_self_of_isNCell (Nat.le_of_lt hnk) hx]; exact hx

/-- Closure of $n$-cells under arbitrary $k$-compositions $*_k$. -/
lemma isNCell_comp (D : StreetOmegaPlusCat C) {n : ℕ} (k : ℕ) {a b : C}
    (ha : D.IsNCell n a) (hb : D.IsNCell n b) (h : D.src k a = D.tgt k b) :
    D.IsNCell n (D.comp k a b h) := by
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · rw [isNCell_iff_isZeroCell] at ha hb ⊢
    exact (D.twoCat hkn).isZeroCell_high_comp_low ha hb h
  · rw [D.comp_eq_of_isNCell hb h]; exact ha
  · rw [D.comp_eq_of_isNCell (D.isNCell_mono (Nat.le_of_lt hnk) hb) h]; exact ha

/-- Every $k$-source $s_k(x)$ is a finite-dimensional cell. -/
lemma isCell_src (D : StreetOmegaPlusCat C) (k : ℕ) (x : C) : D.IsCell (D.src k x) :=
  ⟨k, D.isNCell_src_self k x⟩

/-- Every $k$-target $t_k(x)$ is a finite-dimensional cell. -/
lemma isCell_tgt (D : StreetOmegaPlusCat C) (k : ℕ) (x : C) : D.IsCell (D.tgt k x) :=
  ⟨k, D.isNCell_tgt_self k x⟩

/-- Closure of finite-dimensional cells (`IsCell`) under arbitrary $k$-compositions $*_k$. -/
lemma isCell_comp (D : StreetOmegaPlusCat C) (k : ℕ) {a b : C}
    (ha : D.IsCell a) (hb : D.IsCell b) (h : D.src k a = D.tgt k b) :
    D.IsCell (D.comp k a b h) := by
  rcases ha with ⟨m, hm⟩; rcases hb with ⟨n, hn⟩
  exact ⟨max m n, D.isNCell_comp k (D.isNCell_mono (le_max_left m n) hm)
    (D.isNCell_mono (le_max_right m n) hn) h⟩

end StreetOmegaPlusCat

/-- Mixin typeclass asserting that a single-sorted $\omega^+$-category `D : StreetOmegaPlusCat C`
is a single-sorted strict $\omega$-category, i.e., every element of `C` has finite dimension
(`∀ x : C, D.IsCell x`). -/
class IsOmegaCat {C : Type*} (D : StreetOmegaPlusCat C) : Prop where
  /-- Every element of `C` is a finite-dimensional cell of `D`. -/
  isCell : ∀ x : C, D.IsCell x

/-- Characterization of `IsOmegaCat` in terms of `StreetOmegaPlusCat.IsCell`. -/
@[grind =] lemma isOmegaCat_iff {C : Type*} (D : StreetOmegaPlusCat C) :
    IsOmegaCat D ↔ ∀ x : C, D.IsCell x := ⟨fun h ↦ h.isCell, fun h ↦ ⟨h⟩⟩

/-- Mixin typeclass asserting that a single-sorted $\omega^+$-category `D : StreetOmegaPlusCat C`
is a single-sorted strict $n$-category, i.e., every element of `C` is an $n$-cell
(`∀ x : C, D.IsNCell n x`). -/
class IsStrictNCat {C : Type*} (n : ℕ) (D : StreetOmegaPlusCat C) : Prop where
  /-- Every element of `C` is an $n$-cell of `D`. -/
  isNCell : ∀ x : C, D.IsNCell n x

/-- Characterization of `IsStrictNCat n` in terms of `StreetOmegaPlusCat.IsNCell n`. -/
@[grind =] lemma isStrictNCat_iff {C : Type*} (n : ℕ) (D : StreetOmegaPlusCat C) :
    IsStrictNCat n D ↔ ∀ x : C, D.IsNCell n x := ⟨fun h ↦ h.isNCell, fun h ↦ ⟨h⟩⟩

/-- Every single-sorted strict $n$-category is a single-sorted strict $\omega$-category. -/
lemma IsStrictNCat.isOmegaCat {C : Type*} {n : ℕ} {D : StreetOmegaPlusCat C}
    (hD : IsStrictNCat n D) : IsOmegaCat D := ⟨fun x ↦ ⟨n, hD.isNCell x⟩⟩

/-- Upward monotonicity of `IsStrictNCat`: every strict $m$-category is a strict $n$-category for
$m \le n$. -/
lemma IsStrictNCat.mono {C : Type*} {m n : ℕ} (hmn : m ≤ n) {D : StreetOmegaPlusCat C}
    (hD : IsStrictNCat m D) : IsStrictNCat n D :=
  ⟨fun x ↦ D.isNCell_mono hmn (hD.isNCell x)⟩

/-- In a strict $n$-category `D`, $s_m(x) = x$ holds for every $m \ge n$ and $x \in C$. -/
lemma IsStrictNCat.src_eq_self {C : Type*} {n : ℕ} (D : StreetOmegaPlusCat C)
    [hD : IsStrictNCat n D] {m : ℕ} (hnm : n ≤ m) (x : C) : D.src m x = x :=
  D.src_eq_self_of_isNCell hnm (hD.isNCell x)

/-- In a strict $n$-category `D`, $t_m(x) = x$ holds for every $m \ge n$ and $x \in C$. -/
lemma IsStrictNCat.tgt_eq_self {C : Type*} {n : ℕ} (D : StreetOmegaPlusCat C)
    [hD : IsStrictNCat n D] {m : ℕ} (hnm : n ≤ m) (x : C) : D.tgt m x = x :=
  D.tgt_eq_self_of_isNCell hnm (hD.isNCell x)

/-- In a strict $n$-category `D`, partial composition at any level $m \ge n$ returns the left
operand. -/
lemma IsStrictNCat.comp_eq_left {C : Type*} {n : ℕ} (D : StreetOmegaPlusCat C)
    [hD : IsStrictNCat n D] {m : ℕ} (hnm : n ≤ m) {a b : C} (h : D.src m a = D.tgt m b) :
    D.comp m a b h = a :=
  D.comp_eq_of_isNCell (D.isNCell_mono hnm (hD.isNCell b)) h

end CategoryTheory

end CellularityAndStrictNCategories

section PromotionsAndArrowBridge

namespace CategoryTheory

namespace StreetOmegaPlusCat

variable {C : Type*}

/-- Discrete single-sorted $\omega^+$-category on `C`, where every level is
`StreetOneCat.discrete C`. -/
def discrete (C : Type*) : StreetOmegaPlusCat C where
  level _ := StreetOneCat.discrete C
  twoCat {_ _} _ := isStreetTwoCat_discrete_right (StreetOneCat.discrete C)

/-- Unfolding equation for `StreetOmegaPlusCat.discrete`. -/
lemma discrete_def (C : Type*) :
    discrete C =
      { level := fun _ ↦ StreetOneCat.discrete C
        twoCat := fun {_ _} _ ↦ isStreetTwoCat_discrete_right (StreetOneCat.discrete C) } := rfl

/-- Level-$n$ $1$-category structure of `StreetOmegaPlusCat.discrete C`. -/
@[simp, grind =]
lemma discrete_level (n : ℕ) : (discrete C).level n = StreetOneCat.discrete C := rfl

/-- Level-$n$ source map of `StreetOmegaPlusCat.discrete C`. -/
@[simp, grind =] lemma discrete_src (n : ℕ) (x : C) : (discrete C).src n x = x := rfl

/-- Level-$n$ target map of `StreetOmegaPlusCat.discrete C`. -/
@[simp, grind =] lemma discrete_tgt (n : ℕ) (x : C) : (discrete C).tgt n x = x := rfl

/-- Level-$n$ partial composition of `StreetOmegaPlusCat.discrete C`. -/
@[simp, grind =] lemma discrete_comp (n : ℕ) (a b : C)
    (h : (discrete C).src n a = (discrete C).tgt n b) : (discrete C).comp n a b h = a := rfl

/-- Every element of a discrete $\omega^+$-category is an $n$-cell for every $n \in \mathbb{N}$. -/
lemma isNCell_discrete (n : ℕ) (x : C) : (discrete C).IsNCell n x := rfl

/-- Every element of a discrete $\omega^+$-category is a finite-dimensional cell. -/
lemma isCell_discrete (x : C) : (discrete C).IsCell x := ⟨0, rfl⟩

/-- Promote a single-sorted $1$-category `D : StreetOneCat C` to a single-sorted
$\omega^+$-category with level $0$ given by `D` and all higher levels $n + 1$ discrete. -/
def ofOneCat (D : StreetOneCat C) : StreetOmegaPlusCat C where
  level
    | 0 => D
    | _ + 1 => StreetOneCat.discrete C
  twoCat {m n} hmn := by
    match m, n with
    | 0, 0 => exact absurd hmn (Nat.lt_irrefl 0)
    | 0, _ + 1 => exact isStreetTwoCat_discrete_right D
    | _ + 1, 0 => exact absurd hmn (Nat.not_lt_zero _)
    | _ + 1, _ + 1 => exact isStreetTwoCat_discrete_right (StreetOneCat.discrete C)

/-- Unfolding equation for `StreetOmegaPlusCat.ofOneCat`. -/
lemma ofOneCat_def (D : StreetOneCat C) :
    ofOneCat D =
      { level := fun | 0 => D | _ + 1 => StreetOneCat.discrete C
        twoCat := (ofOneCat D).twoCat } := rfl

/-- Level $0$ of `StreetOmegaPlusCat.ofOneCat D`. -/
@[simp, grind =] lemma ofOneCat_level_zero (D : StreetOneCat C) : (ofOneCat D).level 0 = D := rfl

/-- Level `n + 1` of `StreetOmegaPlusCat.ofOneCat D`. -/
@[simp, grind =] lemma ofOneCat_level_succ (D : StreetOneCat C) (n : ℕ) :
    (ofOneCat D).level (n + 1) = StreetOneCat.discrete C := rfl

/-- Level-$0$ source map of `StreetOmegaPlusCat.ofOneCat D`. -/
@[simp, grind =] lemma ofOneCat_src_zero (D : StreetOneCat C) (x : C) :
    (ofOneCat D).src 0 x = D.src x := rfl

/-- Level-$0$ target map of `StreetOmegaPlusCat.ofOneCat D`. -/
@[simp, grind =] lemma ofOneCat_tgt_zero (D : StreetOneCat C) (x : C) :
    (ofOneCat D).tgt 0 x = D.tgt x := rfl

/-- Level-$0$ partial composition of `StreetOmegaPlusCat.ofOneCat D`. -/
@[simp, grind =] lemma ofOneCat_comp_zero (D : StreetOneCat C) (a b : C)
    (h : (ofOneCat D).src 0 a = (ofOneCat D).tgt 0 b) :
    (ofOneCat D).comp 0 a b h = D.comp a b h := rfl

/-- Source map of `StreetOmegaPlusCat.ofOneCat D` at level `n + 1`. -/
@[simp, grind =] lemma ofOneCat_src_succ (D : StreetOneCat C) (n : ℕ) (x : C) :
    (ofOneCat D).src (n + 1) x = x := rfl

/-- Target map of `StreetOmegaPlusCat.ofOneCat D` at level `n + 1`. -/
@[simp, grind =] lemma ofOneCat_tgt_succ (D : StreetOneCat C) (n : ℕ) (x : C) :
    (ofOneCat D).tgt (n + 1) x = x := rfl

/-- Partial composition of `StreetOmegaPlusCat.ofOneCat D` at level `n + 1`. -/
@[simp, grind =] lemma ofOneCat_comp_succ (D : StreetOneCat C) (n : ℕ) (a b : C)
    (h : (ofOneCat D).src (n + 1) a = (ofOneCat D).tgt (n + 1) b) :
    (ofOneCat D).comp (n + 1) a b h = a := rfl

/-- The $0$-cells of `ofOneCat D` are precisely the $0$-cells of `D`. -/
lemma isNCell_zero_ofOneCat_iff (D : StreetOneCat C) (x : C) :
    (ofOneCat D).IsNCell 0 x ↔ D.IsZeroCell x := (StreetOneCat.isZeroCell_iff D x).symm

/-- Every element of `C` is an $(n + 1)$-cell of `ofOneCat D`. -/
lemma isNCell_succ_ofOneCat (D : StreetOneCat C) (n : ℕ) (x : C) :
    (ofOneCat D).IsNCell (n + 1) x := rfl

/-- Promoting a single-sorted $1$-category via `StreetOmegaPlusCat.ofOneCat` is injective. -/
lemma ofOneCat_injective : Function.Injective (ofOneCat (C := C)) :=
  fun _ _ h ↦ congrArg (fun E ↦ E.level 0) h

section OfTwoCat

variable {D₀ D₁ : StreetOneCat C}

/-- Promote two compatible single-sorted $1$-category structures `(D₀, D₁)` satisfying
`IsStreetTwoCat D₀ D₁` to a single-sorted $\omega^+$-category with level $0$ equal to `D₀`,
level $1$ equal to `D₁`, and all levels $n + 2$ discrete. -/
def ofTwoCat (h : IsStreetTwoCat D₀ D₁) : StreetOmegaPlusCat C where
  level
    | 0 => D₀
    | 1 => D₁
    | _ + 2 => StreetOneCat.discrete C
  twoCat {m n} hmn := by
    match m, n with
    | 0, 0 => exact absurd hmn (Nat.lt_irrefl 0)
    | 0, 1 => exact h
    | 0, _ + 2 => exact isStreetTwoCat_discrete_right D₀
    | 1, 0 => exact absurd hmn (Nat.not_lt_zero 1)
    | 1, 1 => exact absurd hmn (Nat.lt_irrefl 1)
    | 1, _ + 2 => exact isStreetTwoCat_discrete_right D₁
    | _ + 2, 0 => exact absurd hmn (Nat.not_lt_zero _)
    | _ + 2, 1 => exact absurd hmn (Nat.not_lt_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
    | _ + 2, _ + 2 => exact isStreetTwoCat_discrete_right (StreetOneCat.discrete C)

/-- Unfolding equation for `StreetOmegaPlusCat.ofTwoCat`. -/
lemma ofTwoCat_def (h : IsStreetTwoCat D₀ D₁) :
    ofTwoCat h =
      { level := fun | 0 => D₀ | 1 => D₁ | _ + 2 => StreetOneCat.discrete C
        twoCat := (ofTwoCat h).twoCat } := rfl

/-- Level $0$ of `StreetOmegaPlusCat.ofTwoCat h`. -/
@[simp, grind =] lemma ofTwoCat_level_zero (h : IsStreetTwoCat D₀ D₁) : (ofTwoCat h).level 0 = D₀ :=
  rfl

/-- Level $1$ of `StreetOmegaPlusCat.ofTwoCat h`. -/
@[simp, grind =] lemma ofTwoCat_level_one (h : IsStreetTwoCat D₀ D₁) : (ofTwoCat h).level 1 = D₁ :=
  rfl

/-- Level `n + 2` of `StreetOmegaPlusCat.ofTwoCat h`. -/
@[simp, grind =] lemma ofTwoCat_level_add_two (h : IsStreetTwoCat D₀ D₁) (n : ℕ) :
    (ofTwoCat h).level (n + 2) = StreetOneCat.discrete C := rfl

/-- Level-$0$ source map of `StreetOmegaPlusCat.ofTwoCat h`. -/
@[simp, grind =] lemma ofTwoCat_src_zero (h : IsStreetTwoCat D₀ D₁) (x : C) :
    (ofTwoCat h).src 0 x = D₀.src x := rfl

/-- Level-$0$ target map of `StreetOmegaPlusCat.ofTwoCat h`. -/
@[simp, grind =] lemma ofTwoCat_tgt_zero (h : IsStreetTwoCat D₀ D₁) (x : C) :
    (ofTwoCat h).tgt 0 x = D₀.tgt x := rfl

/-- Level-$0$ partial composition of `StreetOmegaPlusCat.ofTwoCat h`. -/
@[simp, grind =] lemma ofTwoCat_comp_zero (h : IsStreetTwoCat D₀ D₁) (a b : C)
    (hab : (ofTwoCat h).src 0 a = (ofTwoCat h).tgt 0 b) :
    (ofTwoCat h).comp 0 a b hab = D₀.comp a b hab := rfl

/-- Level-$1$ source map of `StreetOmegaPlusCat.ofTwoCat h`. -/
@[simp, grind =] lemma ofTwoCat_src_one (h : IsStreetTwoCat D₀ D₁) (x : C) :
    (ofTwoCat h).src 1 x = D₁.src x := rfl

/-- Level-$1$ target map of `StreetOmegaPlusCat.ofTwoCat h`. -/
@[simp, grind =] lemma ofTwoCat_tgt_one (h : IsStreetTwoCat D₀ D₁) (x : C) :
    (ofTwoCat h).tgt 1 x = D₁.tgt x := rfl

/-- Level-$1$ partial composition of `StreetOmegaPlusCat.ofTwoCat h`. -/
@[simp, grind =] lemma ofTwoCat_comp_one (h : IsStreetTwoCat D₀ D₁) (a b : C)
    (hab : (ofTwoCat h).src 1 a = (ofTwoCat h).tgt 1 b) :
    (ofTwoCat h).comp 1 a b hab = D₁.comp a b hab := rfl

/-- Source map of `StreetOmegaPlusCat.ofTwoCat h` at level `n + 2`. -/
@[simp, grind =] lemma ofTwoCat_src_add_two (h : IsStreetTwoCat D₀ D₁) (n : ℕ) (x : C) :
    (ofTwoCat h).src (n + 2) x = x := rfl

/-- Target map of `StreetOmegaPlusCat.ofTwoCat h` at level `n + 2`. -/
@[simp, grind =] lemma ofTwoCat_tgt_add_two (h : IsStreetTwoCat D₀ D₁) (n : ℕ) (x : C) :
    (ofTwoCat h).tgt (n + 2) x = x := rfl

/-- Partial composition of `StreetOmegaPlusCat.ofTwoCat h` at level `n + 2`. -/
@[simp, grind =] lemma ofTwoCat_comp_add_two (h : IsStreetTwoCat D₀ D₁) (n : ℕ) (a b : C)
    (hab : (ofTwoCat h).src (n + 2) a = (ofTwoCat h).tgt (n + 2) b) :
    (ofTwoCat h).comp (n + 2) a b hab = a := rfl

/-- The $0$-cells of `ofTwoCat h` are precisely the $0$-cells of `D₀`. -/
lemma isNCell_zero_ofTwoCat_iff (h : IsStreetTwoCat D₀ D₁) (x : C) :
    (ofTwoCat h).IsNCell 0 x ↔ D₀.IsZeroCell x := (StreetOneCat.isZeroCell_iff D₀ x).symm

/-- The $1$-cells of `ofTwoCat h` are precisely the $0$-cells of `D₁`. -/
lemma isNCell_one_ofTwoCat_iff (h : IsStreetTwoCat D₀ D₁) (x : C) :
    (ofTwoCat h).IsNCell 1 x ↔ D₁.IsZeroCell x := (StreetOneCat.isZeroCell_iff D₁ x).symm

/-- Every element of `C` is an $(n + 2)$-cell of `ofTwoCat h`. -/
lemma isNCell_add_two_ofTwoCat (h : IsStreetTwoCat D₀ D₁) (n : ℕ) (x : C) :
    (ofTwoCat h).IsNCell (n + 2) x := rfl

/-- Promoting any compatible pair `(D₀, D₁)` via `StreetOmegaPlusCat.ofTwoCat` yields a strict
$2$-category. -/
instance instIsStrictNCatTwoOfTwoCat (h : IsStreetTwoCat D₀ D₁) :
    IsStrictNCat 2 (ofTwoCat h) := ⟨fun _ ↦ rfl⟩

/-- Promoting any compatible pair `(D₀, D₁)` via `StreetOmegaPlusCat.ofTwoCat` yields a cellular
strict $\omega$-category. -/
instance instIsOmegaCatOfTwoCat (h : IsStreetTwoCat D₀ D₁) : IsOmegaCat (ofTwoCat h) :=
  (instIsStrictNCatTwoOfTwoCat h).isOmegaCat

end OfTwoCat

/-- `StreetOmegaPlusCat.discrete C` is a strict $0$-category. -/
instance instIsStrictNCatZeroDiscrete (C : Type*) : IsStrictNCat 0 (discrete C) := ⟨fun _ ↦ rfl⟩

/-- `StreetOmegaPlusCat.discrete C` is a cellular strict $\omega$-category. -/
instance instIsOmegaCatDiscrete (C : Type*) : IsOmegaCat (discrete C) :=
  (instIsStrictNCatZeroDiscrete C).isOmegaCat

/-- Promoting any single-sorted $1$-category via `StreetOmegaPlusCat.ofOneCat` yields a strict
$1$-category. -/
instance instIsStrictNCatOneOfOneCat (D : StreetOneCat C) :
    IsStrictNCat 1 (ofOneCat D) := ⟨fun _ ↦ rfl⟩

/-- Promoting any single-sorted $1$-category via `StreetOmegaPlusCat.ofOneCat` yields a cellular
strict $\omega$-category. -/
instance instIsOmegaCatOfOneCat (D : StreetOneCat C) : IsOmegaCat (ofOneCat D) :=
  (instIsStrictNCatOneOfOneCat D).isOmegaCat

end StreetOmegaPlusCat

/-- Discrete-level-$n$ characterization of `IsStrictNCat`: a single-sorted $\omega^+$-category `D`
is a strict $n$-category if and only if its $n$-th $1$-category level `D.level n` is discrete. -/
lemma isStrictNCat_iff_level_self_eq_discrete {C : Type*} (n : ℕ) (D : StreetOmegaPlusCat C) :
    IsStrictNCat n D ↔ D.level n = StreetOneCat.discrete C := by
  rw [isStrictNCat_iff]
  refine ⟨fun hn ↦ StreetOneCat.ext (fun x ↦ hn x)
      (fun x ↦ (D.isNCell_iff_tgt_eq_self n x).mp (hn x))
      (fun a b h₁ _ ↦ D.comp_eq_of_isNCell (hn b) h₁), fun hdisc x ↦ ?_⟩
  rw [StreetOmegaPlusCat.isNCell_iff, StreetOmegaPlusCat.src_def, hdisc, StreetOneCat.discrete_src]

/-- Discrete-tail characterization of `IsStrictNCat`: an $\omega^+$-category `D` is a strict
$n$-category if and only if all $1$-category levels `D.level m` for $m \ge n$ are discrete. -/
lemma isStrictNCat_iff_level_eq_discrete {C : Type*} (n : ℕ) (D : StreetOmegaPlusCat C) :
    IsStrictNCat n D ↔ ∀ m : ℕ, n ≤ m → D.level m = StreetOneCat.discrete C :=
  ⟨fun hn m hnm ↦ (isStrictNCat_iff_level_self_eq_discrete m D).mp (hn.mono hnm),
   fun h ↦ (isStrictNCat_iff_level_self_eq_discrete n D).mpr (h n le_rfl)⟩

/-- A single-sorted $\omega^+$-category is a strict $0$-category if and only if it is discrete. -/
lemma isStrictNCat_zero_iff_eq_discrete {C : Type*} (D : StreetOmegaPlusCat C) :
    IsStrictNCat 0 D ↔ D = StreetOmegaPlusCat.discrete C := by
  rw [isStrictNCat_iff_level_eq_discrete, StreetOmegaPlusCat.ext_iff]
  exact ⟨fun h m ↦ h m (Nat.zero_le m), fun h m _ ↦ h m⟩

/-- Every single-sorted strict $1$-category `D` is canonically equal to
`StreetOmegaPlusCat.ofOneCat (D.level 0)`. -/
lemma eq_ofOneCat_of_isStrictNCat_one {C : Type*} (D : StreetOmegaPlusCat C)
    [hD : IsStrictNCat 1 D] : D = StreetOmegaPlusCat.ofOneCat (D.level 0) := by
  refine StreetOmegaPlusCat.ext fun m ↦ ?_
  cases m with
  | zero => rfl
  | succ k =>
    simpa only [StreetOmegaPlusCat.ofOneCat_level_succ] using
      (isStrictNCat_iff_level_eq_discrete 1 D).mp hD (k + 1) (Nat.succ_pos k)

/-- Every single-sorted strict $2$-category `D` is canonically equal to
`StreetOmegaPlusCat.ofTwoCat (D.twoCat Nat.zero_lt_one)`. -/
lemma eq_ofTwoCat_of_isStrictNCat_two {C : Type*} (D : StreetOmegaPlusCat C)
    [hD : IsStrictNCat 2 D] : D = StreetOmegaPlusCat.ofTwoCat (D.twoCat Nat.zero_lt_one) := by
  refine StreetOmegaPlusCat.ext fun m ↦ ?_
  match m with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    simpa only [StreetOmegaPlusCat.ofTwoCat_level_add_two] using
      (isStrictNCat_iff_level_eq_discrete 2 D).mp hD (k + 2) (Nat.le_add_left 2 k)

namespace StreetOmegaPlusCat

/-- Canonical single-sorted $\omega^+$-category (and strict $1$-category) on the total morphism
type `Arrow C` of any Mathlib category `C`, with level $0$ given by `StreetOneCat.ofArrow C` and
all higher levels discrete. -/
def ofArrow (C : Type*) [Category C] : StreetOmegaPlusCat (Arrow C) :=
  ofOneCat (StreetOneCat.ofArrow C)

/-- Unfolding equation for `StreetOmegaPlusCat.ofArrow`. -/
lemma ofArrow_def (C : Type*) [Category C] : ofArrow C = ofOneCat (StreetOneCat.ofArrow C) := rfl

/-- Level $0$ of `StreetOmegaPlusCat.ofArrow C`. -/
@[simp, grind =] lemma ofArrow_level_zero (C : Type*) [Category C] :
    (ofArrow C).level 0 = StreetOneCat.ofArrow C := rfl

/-- Level `n + 1` of `StreetOmegaPlusCat.ofArrow C`. -/
@[simp, grind =] lemma ofArrow_level_succ (C : Type*) [Category C] (n : ℕ) :
    (ofArrow C).level (n + 1) = StreetOneCat.discrete (Arrow C) := rfl

section ArrowEval

variable {C : Type*} [Category C]

/-- Level-$0$ source map of `StreetOmegaPlusCat.ofArrow C`. -/
@[simp, grind =] lemma ofArrow_src_zero (f : Arrow C) :
    (ofArrow C).src 0 f = Arrow.mk (𝟙 f.left) := rfl

/-- Level-$0$ target map of `StreetOmegaPlusCat.ofArrow C`. -/
@[simp, grind =] lemma ofArrow_tgt_zero (f : Arrow C) :
    (ofArrow C).tgt 0 f = Arrow.mk (𝟙 f.right) := rfl

/-- Level-$0$ partial composition of `StreetOmegaPlusCat.ofArrow C`. -/
@[simp, grind =] lemma ofArrow_comp_zero (a b : Arrow C)
    (h : (ofArrow C).src 0 a = (ofArrow C).tgt 0 b) :
    (ofArrow C).comp 0 a b h =
      Arrow.mk (b.hom ≫ eqToHom (congrArg Arrow.left h).symm ≫ a.hom) := rfl

/-- Source map of `StreetOmegaPlusCat.ofArrow C` at level `n + 1`. -/
@[simp, grind =] lemma ofArrow_src_succ (n : ℕ) (f : Arrow C) : (ofArrow C).src (n + 1) f = f := rfl

/-- Target map of `StreetOmegaPlusCat.ofArrow C` at level `n + 1`. -/
@[simp, grind =] lemma ofArrow_tgt_succ (n : ℕ) (f : Arrow C) : (ofArrow C).tgt (n + 1) f = f := rfl

/-- Partial composition of `StreetOmegaPlusCat.ofArrow C` at level `n + 1`. -/
@[simp, grind =] lemma ofArrow_comp_succ (n : ℕ) (a b : Arrow C)
    (h : (ofArrow C).src (n + 1) a = (ofArrow C).tgt (n + 1) b) :
    (ofArrow C).comp (n + 1) a b h = a := rfl

/-- An arrow in `Arrow C` is a $0$-cell of `StreetOmegaPlusCat.ofArrow C` if and only if its
domain and codomain coincide and its morphism is `eqToHom`. -/
lemma isNCell_zero_ofArrow_iff (f : Arrow C) :
    (ofArrow C).IsNCell 0 f ↔ ∃ h : f.left = f.right, f.hom = eqToHom h :=
  StreetOneCat.isZeroCell_ofArrow_iff f

/-- Every arrow in `Arrow C` is an $(n + 1)$-cell of `StreetOmegaPlusCat.ofArrow C`. -/
lemma isNCell_succ_ofArrow (n : ℕ) (f : Arrow C) : (ofArrow C).IsNCell (n + 1) f := rfl

end ArrowEval

/-- `StreetOmegaPlusCat.ofArrow C` is a strict $1$-category for every Mathlib category `C`. -/
instance instIsStrictNCatOneOfArrow (C : Type*) [Category C] :
    IsStrictNCat 1 (ofArrow C) := ⟨fun _ ↦ rfl⟩

/-- `StreetOmegaPlusCat.ofArrow C` is a cellular strict $\omega$-category for every Mathlib
category `C`. -/
instance instIsOmegaCatOfArrow (C : Type*) [Category C] : IsOmegaCat (ofArrow C) :=
  (instIsStrictNCatOneOfArrow C).isOmegaCat

end StreetOmegaPlusCat

end CategoryTheory

end PromotionsAndArrowBridge

section WithTopNatAndWitnesses

namespace CategoryTheory

namespace StreetOmegaPlusCat

/-- Level-$n$ single-sorted $1$-category structure on the extended natural-number lattice
`WithTop ℕ`, with source and target `(n : WithTop ℕ) ⊓ x` and partial composition `a ⊔ b`. -/
def withTopNatLevel (n : ℕ) : StreetOneCat (WithTop ℕ) where
  src x := (n : WithTop ℕ) ⊓ x
  tgt x := (n : WithTop ℕ) ⊓ x
  comp a b _ := a ⊔ b
  src_src a := by rw [← inf_assoc, inf_idem]
  tgt_src a := by rw [← inf_assoc, inf_idem]
  tgt_tgt a := by rw [← inf_assoc, inf_idem]
  src_tgt a := by rw [← inf_assoc, inf_idem]
  src_comp h := by rw [inf_sup_left, h, sup_idem]
  tgt_comp_eq h := by rw [inf_sup_left, ← h, sup_idem]
  comp_right_id hv h := sup_eq_left.mpr (by rw [← hv, ← h]; exact inf_le_right)
  comp_left_id hu h := sup_eq_right.mpr (by rw [← hu, h]; exact inf_le_right)
  comp_assoc' {a b c} _ _ _ _ := (sup_assoc a b c).symm

/-- Unfolding equation for `StreetOmegaPlusCat.withTopNatLevel`. -/
lemma withTopNatLevel_def (n : ℕ) :
    withTopNatLevel n =
      { src := fun x ↦ (n : WithTop ℕ) ⊓ x, tgt := fun x ↦ (n : WithTop ℕ) ⊓ x,
        comp := fun a b _ ↦ a ⊔ b, src_src := (withTopNatLevel n).src_src,
        tgt_src := (withTopNatLevel n).tgt_src, tgt_tgt := (withTopNatLevel n).tgt_tgt,
        src_tgt := (withTopNatLevel n).src_tgt, src_comp := (withTopNatLevel n).src_comp,
        tgt_comp_eq := (withTopNatLevel n).tgt_comp_eq,
        comp_right_id := (withTopNatLevel n).comp_right_id,
        comp_left_id := (withTopNatLevel n).comp_left_id,
        comp_assoc' := (withTopNatLevel n).comp_assoc' } := rfl

/-- Source map of `StreetOmegaPlusCat.withTopNatLevel n`. -/
@[simp, grind =] lemma withTopNatLevel_src (n : ℕ) (x : WithTop ℕ) :
    (withTopNatLevel n).src x = (n : WithTop ℕ) ⊓ x := rfl

/-- Target map of `StreetOmegaPlusCat.withTopNatLevel n`. -/
@[simp, grind =] lemma withTopNatLevel_tgt (n : ℕ) (x : WithTop ℕ) :
    (withTopNatLevel n).tgt x = (n : WithTop ℕ) ⊓ x := rfl

/-- Partial composition in `StreetOmegaPlusCat.withTopNatLevel n`. -/
@[simp, grind =] lemma withTopNatLevel_comp (n : ℕ) (a b : WithTop ℕ)
    (h : (withTopNatLevel n).src a = (withTopNatLevel n).tgt b) :
    (withTopNatLevel n).comp a b h = a ⊔ b := rfl

/-- An element `x : WithTop ℕ` is a $0$-cell of `withTopNatLevel n` if and only if `x ≤ n`. -/
lemma isZeroCell_withTopNatLevel_iff (n : ℕ) (x : WithTop ℕ) :
    (withTopNatLevel n).IsZeroCell x ↔ x ≤ (n : WithTop ℕ) := by
  rw [StreetOneCat.isZeroCell_iff, withTopNatLevel_src, inf_eq_right]

/-- For every pair $m < n$, `(withTopNatLevel m, withTopNatLevel n)` forms a single-sorted strict
$2$-category on `WithTop ℕ`. -/
lemma isStreetTwoCat_withTopNatLevel {m n : ℕ} (hmn : m < n) :
    IsStreetTwoCat (withTopNatLevel m) (withTopNatLevel n) := by
  have hle : (m : WithTop ℕ) ≤ (n : WithTop ℕ) := WithTop.coe_le_coe.mpr (Nat.le_of_lt hmn)
  have hmn_inf : ∀ x : WithTop ℕ,
      (m : WithTop ℕ) ⊓ ((n : WithTop ℕ) ⊓ x) = (m : WithTop ℕ) ⊓ x := fun x ↦ by
    rw [← inf_assoc, inf_eq_left.mpr hle]
  have hnm_inf : ∀ x : WithTop ℕ,
      (n : WithTop ℕ) ⊓ ((m : WithTop ℕ) ⊓ x) = (m : WithTop ℕ) ⊓ x := fun x ↦ by
    rw [← inf_assoc, inf_eq_right.mpr hle]
  rw [isStreetTwoCat_iff]
  refine ⟨fun x hx ↦ (isZeroCell_withTopNatLevel_iff n x).mpr
      (((isZeroCell_withTopNatLevel_iff m x).mp hx).trans hle),
    hmn_inf, hnm_inf, hmn_inf, hnm_inf, hmn_inf, hnm_inf, hmn_inf, hnm_inf,
    fun a b h ↦ ⟨?_, inf_sup_left (n : WithTop ℕ) a b⟩,
    fun a b h ↦ ⟨?_, inf_sup_left (n : WithTop ℕ) a b⟩,
    fun a b c d hab hcd hac _ ↦ ⟨?_, ?_, sup_sup_sup_comm a b c d⟩⟩
  · simp only [withTopNatLevel_src, withTopNatLevel_tgt] at h ⊢; rw [hmn_inf, hmn_inf, h]
  · simp only [withTopNatLevel_src, withTopNatLevel_tgt] at h ⊢; rw [hmn_inf, hmn_inf, h]
  · simp only [withTopNatLevel_comp, withTopNatLevel_src, withTopNatLevel_tgt]
    simp only [withTopNatLevel_src, withTopNatLevel_tgt] at hab hcd hac
    rw [inf_sup_left, inf_sup_left, ← hmn_inf b, ← hab, hmn_inf a,
      ← hmn_inf d, ← hcd, hmn_inf c, sup_idem, sup_idem, hac]
  · simp only [withTopNatLevel_comp, withTopNatLevel_src, withTopNatLevel_tgt]
    simp only [withTopNatLevel_src, withTopNatLevel_tgt] at hab hcd
    rw [inf_sup_left, inf_sup_left, hab, hcd]

/-- Canonical non-cellular single-sorted $\omega^+$-category on the extended natural-number
lattice `WithTop ℕ` ($\mathbb{N} \cup \{\infty\}$), with level-$n$ operations
$s_n(x) = t_n(x) = \min(n, x)$ and $a *_n b = \max(a, b)$. -/
def withTopNat : StreetOmegaPlusCat (WithTop ℕ) where
  level := withTopNatLevel
  twoCat {_ _} hmn := isStreetTwoCat_withTopNatLevel hmn

/-- Unfolding equation for `StreetOmegaPlusCat.withTopNat`. -/
lemma withTopNat_def :
    withTopNat =
      { level := withTopNatLevel
        twoCat := fun {_ _} hmn ↦ isStreetTwoCat_withTopNatLevel hmn } := rfl

/-- Level-$n$ $1$-category structure of `StreetOmegaPlusCat.withTopNat`. -/
@[simp, grind =] lemma withTopNat_level (n : ℕ) : withTopNat.level n = withTopNatLevel n := rfl

/-- Level-$n$ source map of `StreetOmegaPlusCat.withTopNat`. -/
@[simp, grind =] lemma withTopNat_src (n : ℕ) (x : WithTop ℕ) :
    withTopNat.src n x = (n : WithTop ℕ) ⊓ x := rfl

/-- Level-$n$ target map of `StreetOmegaPlusCat.withTopNat`. -/
@[simp, grind =] lemma withTopNat_tgt (n : ℕ) (x : WithTop ℕ) :
    withTopNat.tgt n x = (n : WithTop ℕ) ⊓ x := rfl

/-- Level-$n$ partial composition of `StreetOmegaPlusCat.withTopNat`. -/
@[simp, grind =] lemma withTopNat_comp (n : ℕ) (a b : WithTop ℕ)
    (h : withTopNat.src n a = withTopNat.tgt n b) : withTopNat.comp n a b h = a ⊔ b := rfl

/-- An element `x : WithTop ℕ` is an $n$-cell of `StreetOmegaPlusCat.withTopNat` if and only if
`x ≤ n`. -/
lemma isNCell_withTopNat_iff (n : ℕ) (x : WithTop ℕ) :
    withTopNat.IsNCell n x ↔ x ≤ (n : WithTop ℕ) := by
  rw [isNCell_iff, withTopNat_src, inf_eq_right]

/-- Every finite natural number `(n : WithTop ℕ)` is an $n$-cell of
`StreetOmegaPlusCat.withTopNat`. -/
lemma isNCell_withTopNat_coe_self (n : ℕ) : withTopNat.IsNCell n (n : WithTop ℕ) :=
  (isNCell_withTopNat_iff n (n : WithTop ℕ)).mpr le_rfl

/-- Every finite natural number `(n : WithTop ℕ)` is a finite-dimensional cell of
`StreetOmegaPlusCat.withTopNat`. -/
lemma isCell_withTopNat_coe (n : ℕ) : withTopNat.IsCell (n : WithTop ℕ) :=
  ⟨n, isNCell_withTopNat_coe_self n⟩

/-- The top element `⊤ : WithTop ℕ` is not a finite-dimensional cell of
`StreetOmegaPlusCat.withTopNat`. -/
lemma not_isCell_withTopNat_top : ¬ withTopNat.IsCell ⊤ := by
  rintro ⟨n, hn⟩
  rw [isNCell_withTopNat_iff, top_le_iff] at hn
  exact WithTop.coe_ne_top hn

/-- An element `x : WithTop ℕ` is a finite-dimensional cell of `StreetOmegaPlusCat.withTopNat` if
and only if `x ≠ ⊤`. -/
lemma isCell_withTopNat_iff (x : WithTop ℕ) : withTopNat.IsCell x ↔ x ≠ ⊤ := by
  cases x with
  | top =>
    simp only [ne_eq, not_true_eq_false, iff_false]
    exact not_isCell_withTopNat_top
  | coe n =>
    simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, iff_true]
    exact isCell_withTopNat_coe n

/-- `StreetOmegaPlusCat.withTopNat` is not a cellular strict $\omega$-category. -/
lemma not_isOmegaCat_withTopNat : ¬ IsOmegaCat withTopNat := by
  rw [isOmegaCat_iff]
  intro h
  exact not_isCell_withTopNat_top (h ⊤)

/-- Concrete non-identity arrow `0 ⟶ 1` in the preorder category `ℕ`. -/
def natArrow01 : Arrow ℕ := Arrow.mk (homOfLE (Nat.zero_le 1))

/-- Unfolding equation for `StreetOmegaPlusCat.natArrow01`. -/
lemma natArrow01_def : natArrow01 = Arrow.mk (homOfLE (Nat.zero_le 1)) := rfl

/-- Domain of `StreetOmegaPlusCat.natArrow01`. -/
@[simp, grind =] lemma natArrow01_left : natArrow01.left = 0 := rfl

/-- Codomain of `StreetOmegaPlusCat.natArrow01`. -/
@[simp, grind =] lemma natArrow01_right : natArrow01.right = 1 := rfl

/-- The identity arrow on `0 : ℕ` is distinct from `natArrow01`. -/
lemma natArrow_id_ne : Arrow.mk (𝟙 (0 : ℕ)) ≠ natArrow01 :=
  fun h ↦ absurd (congrArg Arrow.right h) Nat.zero_ne_one

/-- `Arrow ℕ` is nontrivial, witnessed by `Arrow.mk (𝟙 (0 : ℕ))` and `natArrow01`. -/
lemma nontrivial_arrow_nat : Nontrivial (Arrow ℕ) :=
  ⟨⟨Arrow.mk (𝟙 (0 : ℕ)), natArrow01, natArrow_id_ne⟩⟩

end StreetOmegaPlusCat

/-- Non-vacuity witness for `IsOmegaCat` and `IsStrictNCat` instantiated via the concrete Mathlib
arrow bridge `StreetOmegaPlusCat.ofArrow ℕ`: it is a strict $1$-category and cellular
$\omega$-category on a nontrivial carrier that is not a strict $0$-category. -/
lemma exists_nontrivial_isOmegaCat :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOmegaPlusCat C) (_ : IsStrictNCat 1 D)
      (_ : IsOmegaCat D), ¬ IsStrictNCat 0 D := by
  refine ⟨Arrow ℕ, StreetOmegaPlusCat.nontrivial_arrow_nat,
    StreetOmegaPlusCat.ofArrow ℕ, inferInstance, inferInstance, ?_⟩
  rw [isStrictNCat_iff]
  intro h
  exact StreetOmegaPlusCat.natArrow_id_ne (h StreetOmegaPlusCat.natArrow01)

/-- Non-tautology witness for `IsOmegaCat`: `StreetOmegaPlusCat.withTopNat` is a single-sorted
$\omega^+$-category on a nontrivial carrier that is not a cellular $\omega$-category. -/
lemma exists_nontrivial_not_isOmegaCat :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOmegaPlusCat C), ¬ IsOmegaCat D :=
  ⟨WithTop ℕ, inferInstance, StreetOmegaPlusCat.withTopNat,
    StreetOmegaPlusCat.not_isOmegaCat_withTopNat⟩

/-- Non-tautology witness for `IsStrictNCat`: for every $n \in \mathbb{N}$, there exists a
single-sorted $\omega^+$-category on a nontrivial carrier that is not a strict $n$-category. -/
lemma exists_nontrivial_not_isStrictNCat (n : ℕ) :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOmegaPlusCat C), ¬ IsStrictNCat n D :=
  ⟨WithTop ℕ, inferInstance, StreetOmegaPlusCat.withTopNat,
    fun h ↦ StreetOmegaPlusCat.not_isOmegaCat_withTopNat h.isOmegaCat⟩

end CategoryTheory

end WithTopNatAndWitnesses
