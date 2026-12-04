module

public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Weighted $(b, c)$-Inverses in Semigroups and Rings

This module develops Drazin's $(v, w)$-weighted $(b, c)$-inverses in magmas, semigroups, monoids,
and unital semirings:

1. **Magma definitions and chosen witness**: the predicate `IsWeightedBCInverse` characterizing an
   element $y \in R$ satisfying $y = b s w y$, $y = y v t c$, $y v a w b = b$, and
   $c v a w y = c$, the existence predicate `HasWeightedBCInverse`, and the classically chosen
   witness `weightedBCInverse` ($a_{b, c}^{v, w}$, defaulting to $0$).
2. **Semigroup and monoid theory**: outer-inverse absorption ($y v a w y = y$), unconditional
   uniqueness (`IsWeightedBCInverse.unique`), mutual-divisibility characterization
   (`isWeightedBCInverse_iff_exists_mul_eq`), explicit formula $y = b q = p c$ and existence
   criterion (`isWeightedBCInverse_mul_of_eq_mul`, `hasWeightedBCInverse_iff_exists_eq_mul`),
   monoid unit-weight specialization (`isWeightedBCInverse_one_one_iff`), and functoriality along
   multiplicative homomorphisms and equivalences.
3. **Semiring principal-ideal theory and concrete witnesses**: elementwise principal right- and
   left-ideal characterization (`isWeightedBCInverse_iff_mul_eq_and_span_eq`), ideal-membership
   existence criterion (`hasWeightedBCInverse_iff_mem_span`), three-way `List.TFAE` equivalence
   (`hasWeightedBCInverse_tfae`), unconditional ring-isomorphism commutation
   (`RingEquiv.map_weightedBCInverse`), and concrete non-degeneracy and non-existence witnesses on
   $\mathbb{Z} \times \mathbb{Z}$ and $\mathbb{Z}$.

## Main declarations

* `IsWeightedBCInverse`, `isWeightedBCInverse_iff`: predicate for a $(v, w)$-weighted
  $(b, c)$-inverse of $a$ in a multiplicative magma.
* `HasWeightedBCInverse`, `hasWeightedBCInverse_iff`, `weightedBCInverse`,
  `weightedBCInverse_def`, `HasWeightedBCInverse.isWeightedBCInverse_weightedBCInverse`,
  `weightedBCInverse_eq_zero_of_not_hasWeightedBCInverse`: existence predicate and chosen witness
  $a_{b, c}^{v, w}$ defaulting to $0$.
* `IsWeightedBCInverse.mul_self`, `IsWeightedBCInverse.unique`,
  `IsWeightedBCInverse.eq_weightedBCInverse`, `HasWeightedBCInverse.existsUnique`: outer-inverse
  absorption and uniqueness in semigroups.
* `isWeightedBCInverse_iff_exists_mul_eq`, `mul_eq_mul_of_eq_mul_weighted`,
  `isWeightedBCInverse_mul_of_eq_mul`, `isWeightedBCInverse_mul_left_of_eq_mul`,
  `hasWeightedBCInverse_iff_exists_eq_mul`, `isWeightedBCInverse_one_one_iff`: mutual-divisibility
  characterization, explicit constructions $p c = b q$, semigroup existence criterion, and
  unit-weight specialization.
* `IsWeightedBCInverse.map`, `HasWeightedBCInverse.map`,
  `HasWeightedBCInverse.map_weightedBCInverse`, `MulEquiv.isWeightedBCInverse_iff`,
  `MulEquiv.hasWeightedBCInverse_iff`: homomorphism and multiplicative-equivalence invariance.
* `isWeightedBCInverse_iff_mul_eq_and_span_eq`, `hasWeightedBCInverse_iff_mem_span`,
  `hasWeightedBCInverse_tfae`, `isWeightedBCInverse_zero_zero`, `weightedBCInverse_zero_zero`,
  `RingEquiv.isWeightedBCInverse_iff`, `RingEquiv.hasWeightedBCInverse_iff`,
  `RingEquiv.map_weightedBCInverse`: principal one-sided ideal characterizations, three-way
  `List.TFAE` theorem, and ring-isomorphism invariance over semirings.
* `isWeightedBCInverse_int_prod`, `hasWeightedBCInverse_int_prod`, `weightedBCInverse_int_prod`,
  `not_hasWeightedBCInverse_int_one_two`, `not_hasWeightedBCInverse_int_two_two`,
  `not_isWeightedBCInverse_int_two_two`: positive and negative witnesses on
  $\mathbb{Z} \times \mathbb{Z}$ and $\mathbb{Z}$.
-/

@[expose] public section

/-! ### Magma definitions and chosen witness -/

section WeightedBCInverseMul

variable {R : Type*} [Mul R]

/-- An element $y \in R$ is a *$(v, w)$-weighted $(b, c)$-inverse* of $a \in R$ if there exist
$s, t \in R$ such that $y = ((b s) w) y$, $y = ((y v) t) c$, $(((y v) a) w) b = b$, and
$(((c v) a) w) y = c$. -/
def IsWeightedBCInverse (a v w b c y : R) : Prop :=
  (∃ s : R, y = b * s * w * y) ∧ (∃ t : R, y = y * v * t * c) ∧
    y * v * a * w * b = b ∧ c * v * a * w * y = c

/-- Definitional unfolding of `IsWeightedBCInverse`. -/
@[grind =]
lemma isWeightedBCInverse_iff {a v w b c y : R} :
    IsWeightedBCInverse a v w b c y ↔
      (∃ s : R, y = b * s * w * y) ∧ (∃ t : R, y = y * v * t * c) ∧
        y * v * a * w * b = b ∧ c * v * a * w * y = c :=
  Iff.rfl

/-- Left factorization witness $y = b s w y$ for `IsWeightedBCInverse`. -/
lemma IsWeightedBCInverse.exists_eq_mul_left {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : ∃ s : R, y = b * s * w * y :=
  h.1

/-- Right factorization witness $y = y v t c$ for `IsWeightedBCInverse`. -/
lemma IsWeightedBCInverse.exists_eq_mul_right {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : ∃ t : R, y = y * v * t * c :=
  h.2.1

/-- Right absorption identity $y v a w b = b$ for `IsWeightedBCInverse`. -/
lemma IsWeightedBCInverse.mul_right_eq {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : y * v * a * w * b = b :=
  h.2.2.1

/-- Left absorption identity $c v a w y = c$ for `IsWeightedBCInverse`. -/
lemma IsWeightedBCInverse.mul_left_eq {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : c * v * a * w * y = c :=
  h.2.2.2

/-- An element $a \in R$ *admits a $(v, w)$-weighted $(b, c)$-inverse* if there exists $y \in R$
satisfying `IsWeightedBCInverse a v w b c y`. -/
def HasWeightedBCInverse (a v w b c : R) : Prop :=
  ∃ y : R, IsWeightedBCInverse a v w b c y

/-- Definitional unfolding of `HasWeightedBCInverse`. -/
@[grind =]
lemma hasWeightedBCInverse_iff {a v w b c : R} :
    HasWeightedBCInverse a v w b c ↔ ∃ y : R, IsWeightedBCInverse a v w b c y :=
  Iff.rfl

/-- Any witness for `IsWeightedBCInverse` establishes `HasWeightedBCInverse`. -/
lemma IsWeightedBCInverse.hasWeightedBCInverse {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : HasWeightedBCInverse a v w b c :=
  ⟨y, h⟩

/-- Every multiplicative homomorphism preserves `IsWeightedBCInverse`. -/
lemma IsWeightedBCInverse.map {S F : Type*} [Mul S] [FunLike F R S] [MulHomClass F R S]
    (f : F) {a v w b c y : R} (h : IsWeightedBCInverse a v w b c y) :
    IsWeightedBCInverse (f a) (f v) (f w) (f b) (f c) (f y) := by
  rcases h with ⟨⟨s, hs⟩, ⟨t, ht⟩, hb, hc⟩
  refine ⟨⟨f s, ?_⟩, ⟨f t, ?_⟩, ?_, ?_⟩
  · simpa only [map_mul] using congrArg f hs
  · simpa only [map_mul] using congrArg f ht
  · simpa only [map_mul] using congrArg f hb
  · simpa only [map_mul] using congrArg f hc

/-- Every multiplicative homomorphism preserves `HasWeightedBCInverse`. -/
lemma HasWeightedBCInverse.map {S F : Type*} [Mul S] [FunLike F R S] [MulHomClass F R S]
    (f : F) {a v w b c : R} (h : HasWeightedBCInverse a v w b c) :
    HasWeightedBCInverse (f a) (f v) (f w) (f b) (f c) := by
  rcases h with ⟨y, hy⟩
  exact ⟨f y, hy.map f⟩

/-- Multiplicative equivalences preserve and reflect `IsWeightedBCInverse`. -/
lemma MulEquiv.isWeightedBCInverse_iff {S : Type*} [Mul S] (e : R ≃* S) {a v w b c y : R} :
    IsWeightedBCInverse (e a) (e v) (e w) (e b) (e c) (e y) ↔ IsWeightedBCInverse a v w b c y :=
  ⟨fun h ↦ by simpa only [MulEquiv.symm_apply_apply] using h.map e.symm, fun h ↦ h.map e⟩

/-- Multiplicative equivalences preserve and reflect `HasWeightedBCInverse`. -/
lemma MulEquiv.hasWeightedBCInverse_iff {S : Type*} [Mul S] (e : R ≃* S) {a v w b c : R} :
    HasWeightedBCInverse (e a) (e v) (e w) (e b) (e c) ↔ HasWeightedBCInverse a v w b c :=
  ⟨fun h ↦ by simpa only [MulEquiv.symm_apply_apply] using h.map e.symm, fun h ↦ h.map e⟩

end WeightedBCInverseMul

section WeightedBCInverseMulZero

variable {R : Type*} [Mul R] [Zero R]

/-- The classically chosen *$(v, w)$-weighted $(b, c)$-inverse* $a_{b, c}^{v, w}$ of $a \in R$ when
one exists, and $0$ otherwise. -/
noncomputable def weightedBCInverse (a v w b c : R) : R := by
  classical exact if h : HasWeightedBCInverse a v w b c then Classical.choose h else 0

/-- Definitional unfolding of `weightedBCInverse`. -/
lemma weightedBCInverse_def (a v w b c : R) :
    weightedBCInverse a v w b c =
      (by classical exact if h : HasWeightedBCInverse a v w b c then Classical.choose h else 0) :=
  rfl

/-- When $a$ admits a $(v, w)$-weighted $(b, c)$-inverse, `weightedBCInverse a v w b c` satisfies
`IsWeightedBCInverse`. -/
lemma HasWeightedBCInverse.isWeightedBCInverse_weightedBCInverse {a v w b c : R}
    (h : HasWeightedBCInverse a v w b c) :
    IsWeightedBCInverse a v w b c (weightedBCInverse a v w b c) := by
  simp only [weightedBCInverse, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- When $a$ admits no $(v, w)$-weighted $(b, c)$-inverse, `weightedBCInverse a v w b c` equals
$0$. -/
lemma weightedBCInverse_eq_zero_of_not_hasWeightedBCInverse {a v w b c : R}
    (h : ¬ HasWeightedBCInverse a v w b c) : weightedBCInverse a v w b c = 0 := by
  simp only [weightedBCInverse, h, ↓reduceDIte]

end WeightedBCInverseMulZero

/-! ### Semigroup and monoid theory -/

section WeightedBCInverseSemigroup

variable {R : Type*} [Semigroup R]

/-- In a semigroup $R$, every $(v, w)$-weighted $(b, c)$-inverse $y$ of $a$ satisfies the weighted
outer-inverse identity $y v a w y = y$. -/
lemma IsWeightedBCInverse.mul_self {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : y * v * a * w * y = y := by
  rcases h.exists_eq_mul_left with ⟨s, hs⟩
  calc
    y * v * a * w * y = y * v * a * w * (b * s * w * y) := congrArg (y * v * a * w * ·) hs
    _ = (y * v * a * w * b) * s * w * y := by simp only [mul_assoc]
    _ = b * s * w * y := by rw [h.mul_right_eq]
    _ = y := hs.symm

/-- Uniqueness of the $(v, w)$-weighted $(b, c)$-inverse in any semigroup $R$: if $y_1$ and $y_2$
are both $(v, w)$-weighted $(b, c)$-inverses of $a$, then $y_1 = y_2$. -/
theorem IsWeightedBCInverse.unique {a v w b c y₁ y₂ : R}
    (h₁ : IsWeightedBCInverse a v w b c y₁) (h₂ : IsWeightedBCInverse a v w b c y₂) :
    y₁ = y₂ := by
  rcases h₁.exists_eq_mul_right with ⟨t₁, ht₁⟩
  rcases h₂.exists_eq_mul_left with ⟨s₂, hs₂⟩
  have hy₁ : y₁ = y₁ * v * a * w * y₂ := by
    calc
      y₁ = y₁ * v * t₁ * c := ht₁
      _ = y₁ * v * t₁ * (c * v * a * w * y₂) := congrArg (y₁ * v * t₁ * ·) h₂.mul_left_eq.symm
      _ = (y₁ * v * t₁ * c) * v * a * w * y₂ := by simp only [mul_assoc]
      _ = y₁ * v * a * w * y₂ := by rw [← ht₁]
  have hy₂ : y₂ = y₁ * v * a * w * y₂ := by
    calc
      y₂ = b * s₂ * w * y₂ := hs₂
      _ = (y₁ * v * a * w * b) * s₂ * w * y₂ :=
        congrArg (fun z ↦ z * s₂ * w * y₂) h₁.mul_right_eq.symm
      _ = y₁ * v * a * w * (b * s₂ * w * y₂) := by simp only [mul_assoc]
      _ = y₁ * v * a * w * y₂ := by rw [← hs₂]
  exact hy₁.trans hy₂.symm

/-- When $a$ admits a $(v, w)$-weighted $(b, c)$-inverse in a semigroup $R$, the witness is
unique. -/
lemma HasWeightedBCInverse.existsUnique {a v w b c : R}
    (h : HasWeightedBCInverse a v w b c) : ∃! y : R, IsWeightedBCInverse a v w b c y :=
  let ⟨y, hy⟩ := h
  ⟨y, hy, fun _ hy' ↦ hy'.unique hy⟩

/-- Elementwise characterization of `IsWeightedBCInverse` in a semigroup $R$: $y$ is the
$(v, w)$-weighted $(b, c)$-inverse of $a$ if and only if $y v a w y = y$, $y v$ and $b$ are right
multiples of each other, and $w y$ and $c$ are left multiples of each other. -/
theorem isWeightedBCInverse_iff_exists_mul_eq {a v w b c y : R} :
    IsWeightedBCInverse a v w b c y ↔
      y * v * a * w * y = y ∧
        (∃ r₁ : R, y * v = b * r₁) ∧ (∃ r₂ : R, b = y * v * r₂) ∧
        (∃ l₁ : R, w * y = l₁ * c) ∧ (∃ l₂ : R, c = l₂ * (w * y)) := by
  constructor
  · intro h
    rcases h.exists_eq_mul_left with ⟨s, hs⟩
    rcases h.exists_eq_mul_right with ⟨t, ht⟩
    refine ⟨h.mul_self, ⟨s * w * y * v, ?_⟩, ⟨a * w * b, ?_⟩, ⟨w * y * v * t, ?_⟩,
      ⟨c * v * a, ?_⟩⟩
    · calc
        y * v = (b * s * w * y) * v := congrArg (· * v) hs
        _ = b * (s * w * y * v) := by simp only [mul_assoc]
    · calc
        b = y * v * a * w * b := h.mul_right_eq.symm
        _ = y * v * (a * w * b) := by simp only [mul_assoc]
    · calc
        w * y = w * (y * v * t * c) := congrArg (w * ·) ht
        _ = (w * y * v * t) * c := by simp only [mul_assoc]
    · exact h.mul_left_eq.symm.trans (mul_assoc (c * v * a) w y)
  · rintro ⟨hy, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩
    refine ⟨⟨r₁ * a, ?_⟩, ⟨a * l₁, ?_⟩, ?_, ?_⟩
    · calc
        y = (y * v) * a * w * y := hy.symm
        _ = (b * r₁) * a * w * y := by rw [hr₁]
        _ = b * (r₁ * a) * w * y := by simp only [mul_assoc]
    · calc
        y = y * v * a * (w * y) := by simpa only [mul_assoc] using hy.symm
        _ = y * v * a * (l₁ * c) := by rw [hl₁]
        _ = y * v * (a * l₁) * c := by simp only [mul_assoc]
    · calc
        y * v * a * w * b = y * v * a * w * (y * v * r₂) := by rw [hr₂]
        _ = (y * v * a * w * y) * v * r₂ := by simp only [mul_assoc]
        _ = y * v * r₂ := by rw [hy]
        _ = b := hr₂.symm
    · calc
        c * v * a * w * y = (l₂ * (w * y)) * v * a * w * y := by rw [hl₂]
        _ = l₂ * (w * (y * v * a * w * y)) := by simp only [mul_assoc]
        _ = l₂ * (w * y) := by rw [hy]
        _ = c := hl₂.symm

/-- In a semigroup $R$, if $c = c v a w b q$ and $b = p c v a w b$, then $p c = b q$. -/
theorem mul_eq_mul_of_eq_mul_weighted {a v w b c p q : R}
    (hq : c = c * v * a * w * b * q) (hp : b = p * c * v * a * w * b) : p * c = b * q := by
  calc p * c = p * (c * v * a * w * b * q) := congrArg (p * ·) hq
    _ = (p * c * v * a * w * b) * q := by simp only [mul_assoc]
    _ = b * q := congrArg (· * q) hp.symm

/-- Explicit $(v, w)$-weighted $(b, c)$-inverse formula in a semigroup $R$: if
$c = c v a w b q$ and $b = p c v a w b$, then $b q$ (which equals $p c$) is the $(v, w)$-weighted
$(b, c)$-inverse of $a$. -/
theorem isWeightedBCInverse_mul_of_eq_mul {a v w b c p q : R}
    (hq : c = c * v * a * w * b * q) (hp : b = p * c * v * a * w * b) :
    IsWeightedBCInverse a v w b c (b * q) := by
  have hpq : p * c = b * q := mul_eq_mul_of_eq_mul_weighted hq hp
  have hb : (b * q) * v * a * w * b = b := by
    calc
      (b * q) * v * a * w * b = (p * c) * v * a * w * b := by rw [hpq]
      _ = p * c * v * a * w * b := by simp only [mul_assoc]
      _ = b := hp.symm
  have hc : c * v * a * w * (b * q) = c := by
    calc
      c * v * a * w * (b * q) = c * v * a * w * b * q := by simp only [mul_assoc]
      _ = c := hq.symm
  have hy : (b * q) * v * a * w * (b * q) = b * q := by
    calc
      (b * q) * v * a * w * (b * q) = ((b * q) * v * a * w * b) * q := by simp only [mul_assoc]
      _ = b * q := by rw [hb]
  refine ⟨⟨q * v * a, ?_⟩, ⟨a * w * p, ?_⟩, hb, hc⟩
  · calc
      b * q = (b * q) * v * a * w * (b * q) := hy.symm
      _ = b * (q * v * a) * w * (b * q) := by simp only [mul_assoc]
  · calc
      b * q = (b * q) * v * a * w * (p * c) := by rw [hpq]; exact hy.symm
      _ = (b * q) * v * (a * w * p) * c := by simp only [mul_assoc]

/-- Left explicit $(v, w)$-weighted $(b, c)$-inverse formula $y = p c$ in a semigroup $R$. -/
theorem isWeightedBCInverse_mul_left_of_eq_mul {a v w b c p q : R}
    (hq : c = c * v * a * w * b * q) (hp : b = p * c * v * a * w * b) :
    IsWeightedBCInverse a v w b c (p * c) := by
  rw [mul_eq_mul_of_eq_mul_weighted hq hp]; exact isWeightedBCInverse_mul_of_eq_mul hq hp

/-- Semigroup existence criterion for the $(v, w)$-weighted $(b, c)$-inverse: $a$ admits a
$(v, w)$-weighted $(b, c)$-inverse if and only if there exist $q, p \in R$ with
$c = c v a w b q$ and $b = p c v a w b$. -/
theorem hasWeightedBCInverse_iff_exists_eq_mul {a v w b c : R} :
    HasWeightedBCInverse a v w b c ↔
      (∃ q : R, c = c * v * a * w * b * q) ∧ (∃ p : R, b = p * c * v * a * w * b) := by
  constructor
  · rintro ⟨y, h⟩
    rcases h.exists_eq_mul_left with ⟨s, hs⟩
    rcases h.exists_eq_mul_right with ⟨t, ht⟩
    refine ⟨⟨s * w * y, ?_⟩, ⟨y * v * t, ?_⟩⟩
    · calc
        c = c * v * a * w * y := h.mul_left_eq.symm
        _ = c * v * a * w * (b * s * w * y) := by rw [← hs]
        _ = c * v * a * w * b * (s * w * y) := by simp only [mul_assoc]
    · calc
        b = y * v * a * w * b := h.mul_right_eq.symm
        _ = (y * v * t * c) * v * a * w * b := by rw [← ht]
        _ = (y * v * t) * c * v * a * w * b := by simp only [mul_assoc]
  · rintro ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
    exact ⟨b * q, isWeightedBCInverse_mul_of_eq_mul hq hp⟩

end WeightedBCInverseSemigroup

section WeightedBCInverseSemigroupZero

variable {R : Type*} [Semigroup R] [Zero R]

/-- In a semigroup equipped with $0$, any $(v, w)$-weighted $(b, c)$-inverse $y$ of $a$ equals
`weightedBCInverse a v w b c`. -/
lemma IsWeightedBCInverse.eq_weightedBCInverse {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : y = weightedBCInverse a v w b c :=
  h.unique h.hasWeightedBCInverse.isWeightedBCInverse_weightedBCInverse

/-- When $a$ admits a $(v, w)$-weighted $(b, c)$-inverse in a semigroup equipped with $0$, every
multiplicative homomorphism into a semigroup equipped with $0$ maps `weightedBCInverse a v w b c`
to `weightedBCInverse (f a) (f v) (f w) (f b) (f c)`. -/
lemma HasWeightedBCInverse.map_weightedBCInverse {S F : Type*} [Semigroup S] [Zero S]
    [FunLike F R S] [MulHomClass F R S] (f : F) {a v w b c : R}
    (h : HasWeightedBCInverse a v w b c) :
    f (weightedBCInverse a v w b c) = weightedBCInverse (f a) (f v) (f w) (f b) (f c) :=
  (h.isWeightedBCInverse_weightedBCInverse.map f).eq_weightedBCInverse

end WeightedBCInverseSemigroupZero

section WeightedBCInverseMonoid

variable {R : Type*} [Monoid R]

/-- Specialization of `IsWeightedBCInverse` at unit weights $v = 1, w = 1$ in a monoid $R$,
recovering Drazin's unweighted $(b, c)$-inverse equations. -/
lemma isWeightedBCInverse_one_one_iff {a b c y : R} :
    IsWeightedBCInverse a 1 1 b c y ↔
      (∃ s : R, y = b * s * y) ∧ (∃ t : R, y = y * t * c) ∧ y * a * b = b ∧ c * a * y = c := by
  simp only [isWeightedBCInverse_iff, mul_one]

end WeightedBCInverseMonoid

/-! ### Principal-ideal characterizations in semirings -/

section WeightedBCInverseSemiring

variable {R : Type*} [Semiring R]

/-- Elementwise principal right- and left-ideal characterization of `IsWeightedBCInverse` in a
semiring $R$: $y$ is the $(v, w)$-weighted $(b, c)$-inverse of $a$ if and only if
$y v a w y = y$, $y v R = b R$, and $R w y = R c$. -/
theorem isWeightedBCInverse_iff_mul_eq_and_span_eq {a v w b c y : R} :
    IsWeightedBCInverse a v w b c y ↔
      y * v * a * w * y = y ∧
        Submodule.span Rᵐᵒᵖ ({y * v} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R) ∧
        Submodule.span R ({w * y} : Set R) = Submodule.span R ({c} : Set R) := by
  rw [isWeightedBCInverse_iff_exists_mul_eq]
  simp only [le_antisymm_iff, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton,
    MulOpposite.exists, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩
    exact ⟨⟨⟨r₁, hr₁.symm⟩, ⟨r₂, hr₂.symm⟩⟩, ⟨⟨l₁, hl₁.symm⟩, ⟨l₂, hl₂.symm⟩⟩⟩
  · rintro ⟨⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩, ⟨⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩⟩
    exact ⟨⟨r₁, hr₁.symm⟩, ⟨r₂, hr₂.symm⟩, ⟨l₁, hl₁.symm⟩, ⟨l₂, hl₂.symm⟩⟩

/-- Principal-ideal existence criterion for the $(v, w)$-weighted $(b, c)$-inverse in a semiring
$R$: $a$ admits a $(v, w)$-weighted $(b, c)$-inverse if and only if $c \in c v a w b R$ and
$b \in R c v a w b$. -/
theorem hasWeightedBCInverse_iff_mem_span {a v w b c : R} :
    HasWeightedBCInverse a v w b c ↔
      c ∈ Submodule.span Rᵐᵒᵖ ({c * v * a * w * b} : Set R) ∧
        b ∈ Submodule.span R ({c * v * a * w * b} : Set R) := by
  rw [hasWeightedBCInverse_iff_exists_eq_mul]
  simp only [Submodule.mem_span_singleton, MulOpposite.exists, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  constructor
  · rintro ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
    refine ⟨⟨q, hq.symm⟩, ⟨p, ?_⟩⟩
    calc
      p * (c * v * a * w * b) = p * c * v * a * w * b := by simp only [mul_assoc]
      _ = b := hp.symm
  · rintro ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
    refine ⟨⟨q, hq.symm⟩, ⟨p, ?_⟩⟩
    calc
      b = p * (c * v * a * w * b) := hp.symm
      _ = p * c * v * a * w * b := by simp only [mul_assoc]

/-- Three-way `List.TFAE` characterization of existence of the $(v, w)$-weighted $(b, c)$-inverse
in a semiring $R$. -/
theorem hasWeightedBCInverse_tfae (a v w b c : R) :
    [ HasWeightedBCInverse a v w b c,
      c ∈ Submodule.span Rᵐᵒᵖ ({c * v * a * w * b} : Set R) ∧
        b ∈ Submodule.span R ({c * v * a * w * b} : Set R),
      ∃ y : R, y * v * a * w * y = y ∧
        Submodule.span Rᵐᵒᵖ ({y * v} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R) ∧
        Submodule.span R ({w * y} : Set R) = Submodule.span R ({c} : Set R) ].TFAE := by
  tfae_have 1 ↔ 2 := hasWeightedBCInverse_iff_mem_span
  tfae_have 1 ↔ 3 := by
    simp only [hasWeightedBCInverse_iff, isWeightedBCInverse_iff_mul_eq_and_span_eq]
  tfae_finish

/-- In any semiring $R$, $0$ is the $(v, w)$-weighted $(0, 0)$-inverse of $a$. -/
lemma isWeightedBCInverse_zero_zero (a v w : R) :
    IsWeightedBCInverse a v w 0 0 0 :=
  ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by simp, by simp⟩

/-- The $(v, w)$-weighted $(0, 0)$-inverse of $a$ in a semiring $R$ equals $0$. -/
@[simp, grind =]
lemma weightedBCInverse_zero_zero (a v w : R) :
    weightedBCInverse a v w 0 0 = 0 :=
  (isWeightedBCInverse_zero_zero a v w).eq_weightedBCInverse.symm

/-- Ring isomorphisms between semirings preserve and reflect `IsWeightedBCInverse`. -/
lemma RingEquiv.isWeightedBCInverse_iff {S : Type*} [Semiring S] (e : R ≃+* S) {a v w b c y : R} :
    IsWeightedBCInverse (e a) (e v) (e w) (e b) (e c) (e y) ↔
      IsWeightedBCInverse a v w b c y :=
  e.toMulEquiv.isWeightedBCInverse_iff

/-- Ring isomorphisms between semirings preserve and reflect `HasWeightedBCInverse`. -/
lemma RingEquiv.hasWeightedBCInverse_iff {S : Type*} [Semiring S] (e : R ≃+* S) {a v w b c : R} :
    HasWeightedBCInverse (e a) (e v) (e w) (e b) (e c) ↔ HasWeightedBCInverse a v w b c :=
  e.toMulEquiv.hasWeightedBCInverse_iff

/-- Ring isomorphisms between semirings commute with `weightedBCInverse` unconditionally. -/
lemma RingEquiv.map_weightedBCInverse {S : Type*} [Semiring S] (e : R ≃+* S) (a v w b c : R) :
    e (weightedBCInverse a v w b c) = weightedBCInverse (e a) (e v) (e w) (e b) (e c) := by
  by_cases h : HasWeightedBCInverse a v w b c
  · exact h.map_weightedBCInverse e
  · have he : ¬ HasWeightedBCInverse (e a) (e v) (e w) (e b) (e c) := by
      rwa [e.hasWeightedBCInverse_iff]
    rw [weightedBCInverse_eq_zero_of_not_hasWeightedBCInverse h,
      weightedBCInverse_eq_zero_of_not_hasWeightedBCInverse he, map_zero]

end WeightedBCInverseSemiring

/-! ### Concrete positive and negative witnesses -/

section WeightedBCInverseWitnesses

/-- Non-degenerate positive witness in the nontrivial ring $\mathbb{Z} \times \mathbb{Z}$:
$(1, 0)$ is the $((1, 3), (1, 5))$-weighted $((1, 0), (1, 0))$-inverse of the non-unit $(1, 2)$. -/
lemma isWeightedBCInverse_int_prod :
    IsWeightedBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) (1, 0) :=
  ⟨⟨(1, 0), rfl⟩, ⟨(1, 0), rfl⟩, rfl, rfl⟩

/-- Existence witness for `HasWeightedBCInverse` in $\mathbb{Z} \times \mathbb{Z}$. -/
lemma hasWeightedBCInverse_int_prod :
    HasWeightedBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) :=
  isWeightedBCInverse_int_prod.hasWeightedBCInverse

/-- Explicit evaluation of `weightedBCInverse` on the $\mathbb{Z} \times \mathbb{Z}$ witness. -/
lemma weightedBCInverse_int_prod :
    weightedBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) = (1, 0) :=
  isWeightedBCInverse_int_prod.eq_weightedBCInverse.symm

/-- Non-existence witness in $\mathbb{Z}$: $1$ admits no $(1, 1)$-weighted $(1, 2)$-inverse. -/
lemma not_hasWeightedBCInverse_int_one_two : ¬ HasWeightedBCInverse (1 : ℤ) 1 1 1 2 := by
  rw [hasWeightedBCInverse_iff_exists_eq_mul]
  rintro ⟨_, p, hp⟩
  omega

/-- Non-existence witness in $\mathbb{Z}$: $1$ admits no $(1, 1)$-weighted $(2, 2)$-inverse. -/
lemma not_hasWeightedBCInverse_int_two_two : ¬ HasWeightedBCInverse (1 : ℤ) 1 1 2 2 := by
  rw [hasWeightedBCInverse_iff_exists_eq_mul]
  rintro ⟨⟨q, hq⟩, _⟩
  omega

/-- Non-tautology witness in $\mathbb{Z}$: $1$ is not a $(1, 1)$-weighted $(2, 2)$-inverse of
$1$. -/
lemma not_isWeightedBCInverse_int_two_two : ¬ IsWeightedBCInverse (1 : ℤ) 1 1 2 2 1 :=
  fun h ↦ not_hasWeightedBCInverse_int_two_two h.hasWeightedBCInverse

end WeightedBCInverseWitnesses
