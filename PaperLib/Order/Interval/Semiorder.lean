module

public import PaperLib.Order.Extension.PreferenceContour
public import PaperLib.Order.Interval.Biorder
public import Mathlib.Order.Comparable

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Interval Orders, Semiorders, and Scott–Suppes Representations

This module develops isolated points of binary relations over Mathlib's `IncompRel`, interval
orders (built on `Order.IsBiorder`), semiorders, additive threshold relations in linearly ordered
commutative monoids, sequential regularity of strict relations, regular semiorders, and real-valued
Scott–Suppes representations, together with concrete separation witnesses distinguishing interval
orders from semiorders, regular semiorders from transitive preorders, and general semiorders from
regular Scott–Suppes representable semiorders.

## Main declarations

- `Order.IsRelIsolated`, `Order.isolatedPoints`: isolated points of a binary relation $R$ with
  respect to Mathlib's symmetric incomparability relation `IncompRel`.
- `Order.IsIntervalOrderRel`: reflexive binary relations satisfying the Ferrers biorder condition
  `Order.IsBiorder`, with totality, strict-order structure of `Order.StrictPart`, characterization
  of strict-weak-order strict parts via transitivity of $R$, converse and `InvImage` closure, and
  construction from ordered interval endpoints $l(x) \le r(x)$.
- `Order.IsSemiorder`, `Order.thresholdRel`: interval orders satisfying semitransitivity, closed
  under `flip`, `InvImage`, and total preorders (`Order.IsPreferenceRel`), and realized by additive
  threshold relations $u(x) \le u(y) + \delta$ ($\delta \ge 0$).
- `Order.IsSeqRegularStrict`, `Order.IsRegularSemiorder`, `Order.IsScottSuppesRep`: sequential
  regularity of strict relations, regular semiorders, and unit-threshold Scott–Suppes
  representations $R(x, y) \iff u(x) \le u(y) + 1$ into $\mathbb{R}$.
- `Order.exists_isIntervalOrderRel_not_isSemiorder_fin4`,
  `Order.exists_isRegularSemiorder_not_isTrans_int`,
  `Order.exists_isSemiorder_not_isRegularSemiorder`: concrete separation witnesses on `Fin 4`,
  `ℤ`, and `Option ℕ`.
-/

public section

namespace Order

section IncompAndIsolated

variable {X : Type*}

/-- For any reflexive binary relation $R$, the incomparability relation `IncompRel R` is
irreflexive. -/
lemma incompRel_irrefl (R : X → X → Prop) [Std.Refl R] (x : X) :
    ¬ IncompRel R x x :=
  fun h ↦ h.ne rfl

/-- For any binary relation $R$ and $x, y \in X$, either $R(x, y)$, $R(y, x)$, or $x$ and $y$ are
incomparable under $R$. -/
lemma rel_or_rel_or_incompRel (R : X → X → Prop) (x y : X) :
    R x y ∨ R y x ∨ IncompRel R x y := by
  by_cases hxy : R x y
  · exact Or.inl hxy
  · by_cases hyx : R y x
    · exact Or.inr (Or.inl hyx)
    · exact Or.inr (Or.inr ⟨hxy, hyx⟩)

/-- Four-way partition of pairs $(x, y)$ under any binary relation $R$ into strict preference in
either direction, symmetric indifference, or incomparability. -/
lemma strictPart_or_strictPart_or_antisymmRel_or_incompRel (R : X → X → Prop) (x y : X) :
    StrictPart R x y ∨ StrictPart R y x ∨ AntisymmRel R x y ∨ IncompRel R x y := by
  by_cases hxy : R x y <;> by_cases hyx : R y x
  · exact Or.inr (Or.inr (Or.inl ⟨hxy, hyx⟩))
  · exact Or.inl ⟨hxy, hyx⟩
  · exact Or.inr (Or.inl ⟨hyx, hxy⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hxy, hyx⟩))

/-- Negation of `IncompRel R x y` holds if and only if $R(x, y)$ or $R(y, x)$. -/
lemma not_incompRel_iff {R : X → X → Prop} {x y : X} :
    ¬ IncompRel R x y ↔ R x y ∨ R y x := by
  by_cases hxy : R x y
  · exact ⟨fun _ ↦ Or.inl hxy, fun _ h ↦ h.1 hxy⟩
  · by_cases hyx : R y x
    · exact ⟨fun _ ↦ Or.inr hyx, fun _ h ↦ h.2 hyx⟩
    · exact ⟨fun h ↦ False.elim (h ⟨hxy, hyx⟩),
        fun h _ ↦ h.elim hxy hyx⟩

/-- Propositional equality `IncompRel R x y = False` when $R$ is total. -/
lemma incompRel_eq_false_of_total (R : X → X → Prop) [Std.Total R] (x y : X) :
    IncompRel R x y = False :=
  propext ⟨not_incompRel_of_total x y, False.elim⟩

/-- An element $x \in X$ is an isolated point of a binary relation $R$ if it is incomparable under
$R$ with every $y \neq x$. -/
def IsRelIsolated (R : X → X → Prop) (x : X) : Prop :=
  ∀ ⦃y : X⦄, y ≠ x → IncompRel R x y

/-- Definitional equality expanding `Order.IsRelIsolated`. -/
lemma isRelIsolated_def (R : X → X → Prop) (x : X) :
    IsRelIsolated R x = (∀ ⦃y : X⦄, y ≠ x → IncompRel R x y) := by
  rfl

/-- Characterization of `Order.IsRelIsolated` via pairwise incomparability with all $y \neq x$. -/
@[simp, grind =]
lemma isRelIsolated_iff {R : X → X → Prop} {x : X} :
    IsRelIsolated R x ↔ ∀ ⦃y : X⦄, y ≠ x → IncompRel R x y :=
  Iff.rfl

/-- Being an isolated point is invariant under passing to the converse relation `flip R`. -/
@[grind =]
lemma isRelIsolated_flip_iff {R : X → X → Prop} {x : X} :
    IsRelIsolated (flip R) x ↔ IsRelIsolated R x :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ incompRel_swap_apply R

/-- The set of all isolated points of a binary relation $R$ on $X$. -/
def isolatedPoints (R : X → X → Prop) : Set X :=
  {x | IsRelIsolated R x}

/-- Definitional equality expanding `Order.isolatedPoints`. -/
lemma isolatedPoints_def (R : X → X → Prop) :
    isolatedPoints R = {x | IsRelIsolated R x} := by
  rfl

/-- Membership characterization for `Order.isolatedPoints`. -/
@[simp, grind =]
lemma mem_isolatedPoints_iff {R : X → X → Prop} {x : X} :
    x ∈ isolatedPoints R ↔ IsRelIsolated R x :=
  Iff.rfl

/-- The set of isolated points of `flip R` equals that of $R$. -/
@[simp, grind =]
lemma isolatedPoints_flip (R : X → X → Prop) :
    isolatedPoints (flip R) = isolatedPoints R := by
  ext x
  exact isRelIsolated_flip_iff

end IncompAndIsolated

section IntervalOrder

variable {X Y : Type*}

/-- A binary relation $R$ on $X$ is an interval order if it is reflexive and satisfies the Ferrers
biorder condition `Order.IsBiorder R`, i.e. $\forall x, y, z, w,\, R(x, z) \to R(y, w) \to
R(x, w) \vee R(y, z)$. -/
def IsIntervalOrderRel (R : X → X → Prop) : Prop :=
  Std.Refl R ∧ IsBiorder R

/-- Definitional equality expanding `Order.IsIntervalOrderRel`. -/
lemma isIntervalOrderRel_def (R : X → X → Prop) :
    IsIntervalOrderRel R = (Std.Refl R ∧ IsBiorder R) := by
  rfl

/-- Characterization of `Order.IsIntervalOrderRel` as `Std.Refl R ∧ Order.IsBiorder R`. -/
lemma isIntervalOrderRel_iff_stdRefl_and_isBiorder {R : X → X → Prop} :
    IsIntervalOrderRel R ↔ Std.Refl R ∧ IsBiorder R :=
  Iff.rfl

/-- Pointwise characterization of `Order.IsIntervalOrderRel` as reflexivity and the Ferrers
condition. -/
@[simp, grind =]
lemma isIntervalOrderRel_iff {R : X → X → Prop} :
    IsIntervalOrderRel R ↔
      (∀ x : X, R x x) ∧ ∀ ⦃x y z w : X⦄, R x z → R y w → R x w ∨ R y z :=
  ⟨fun ⟨hr, hb⟩ ↦ ⟨hr.refl, isBiorder_iff.mp hb⟩, fun ⟨hr, hb⟩ ↦ ⟨⟨hr⟩, isBiorder_iff.mpr hb⟩⟩

/-- Extraction of a `Std.Refl` proof from an interval order $R$. -/
lemma IsIntervalOrderRel.stdRefl {R : X → X → Prop} (hR : IsIntervalOrderRel R) : Std.Refl R :=
  hR.1

/-- Reflexivity of an interval order $R$. -/
lemma IsIntervalOrderRel.refl {R : X → X → Prop} (hR : IsIntervalOrderRel R) (x : X) :
    R x x :=
  hR.1.refl x

/-- Extraction of an `Order.IsBiorder` proof from an interval order $R$. -/
lemma IsIntervalOrderRel.isBiorder {R : X → X → Prop} (hR : IsIntervalOrderRel R) :
    IsBiorder R :=
  hR.2

/-- The Ferrers condition for an interval order $R$. -/
lemma IsIntervalOrderRel.ferrers {R : X → X → Prop} (hR : IsIntervalOrderRel R) {x y z w : X}
    (hxz : R x z) (hyw : R y w) : R x w ∨ R y z :=
  hR.2.ferrers hxz hyw

/-- Every interval order $R$ is total, proved by applying the Ferrers condition to $R(x, x)$ and
$R(y, y)$. -/
lemma IsIntervalOrderRel.total {R : X → X → Prop} (hR : IsIntervalOrderRel R) (x y : X) :
    R x y ∨ R y x :=
  hR.ferrers (hR.refl x) (hR.refl y)

/-- Extraction of a `Std.Total` proof from an interval order $R$. -/
lemma IsIntervalOrderRel.stdTotal {R : X → X → Prop} (hR : IsIntervalOrderRel R) : Std.Total R :=
  ⟨hR.total⟩

/-- For an interval order $R$, the strict part holds at $(x, y)$ if and only if $\neg R(y, x)$. -/
lemma IsIntervalOrderRel.strictPart_iff_not {R : X → X → Prop} (hR : IsIntervalOrderRel R)
    {x y : X} : StrictPart R x y ↔ ¬ R y x :=
  have := hR.stdTotal
  strictPart_iff_not_swap

/-- For an interval order $R$, the strict part fails at $(x, y)$ if and only if $R(y, x)$ holds. -/
lemma IsIntervalOrderRel.not_strictPart_iff {R : X → X → Prop} (hR : IsIntervalOrderRel R)
    {x y : X} : ¬ StrictPart R x y ↔ R y x := by
  rw [hR.strictPart_iff_not, not_not]

/-- Transitivity of `Order.StrictPart R` when $R$ is an interval order. -/
lemma IsIntervalOrderRel.strictPart_trans {R : X → X → Prop} (hR : IsIntervalOrderRel R)
    {x y z : X} (hxy : StrictPart R x y) (hyz : StrictPart R y z) : StrictPart R x z := by
  rw [hR.strictPart_iff_not] at hxy hyz ⊢
  exact fun hzx ↦ (hR.ferrers hzx (hR.refl y)).elim hyz hxy

/-- Extraction of an `IsTrans` proof for `Order.StrictPart R` when $R$ is an interval order. -/
lemma IsIntervalOrderRel.isTrans_strictPart {R : X → X → Prop} (hR : IsIntervalOrderRel R) :
    IsTrans X (StrictPart R) :=
  ⟨fun _ _ _ ↦ hR.strictPart_trans⟩

/-- For any interval order $R$, its strict part `Order.StrictPart R` is a strict order
(irreflexive and transitive). -/
lemma IsIntervalOrderRel.isStrictOrder_strictPart {R : X → X → Prop}
    (hR : IsIntervalOrderRel R) : IsStrictOrder X (StrictPart R) :=
  have := hR.isTrans_strictPart
  {}

/-- For an interval order $R$, its strict part is a strict weak order (`IsStrictWeakOrder`) if and
only if $R$ itself is transitive (`IsTrans`). -/
lemma IsIntervalOrderRel.isStrictWeakOrder_strictPart_iff_isTrans {R : X → X → Prop}
    (hR : IsIntervalOrderRel R) :
    IsStrictWeakOrder X (StrictPart R) ↔ IsTrans X R := by
  refine ⟨fun hSWO ↦ ⟨fun x y z hxy hyz ↦ ?_⟩, fun htr ↦ ?_⟩
  · by_contra hnxz
    have hzx : StrictPart R z x := hR.strictPart_iff_not.mpr hnxz
    have hnyx : ¬ StrictPart R y x := hR.not_strictPart_iff.mpr hxy
    have hnzy : ¬ StrictPart R z y := hR.not_strictPart_iff.mpr hyz
    have hnxy : ¬ StrictPart R x y := fun hxy' ↦ hnzy (hR.strictPart_trans hzx hxy')
    have hnyz : ¬ StrictPart R y z := fun hyz' ↦ hnyx (hR.strictPart_trans hyz' hzx)
    exact (hSWO.incomp_trans x y z ⟨hnxy, hnyx⟩ ⟨hnyz, hnzy⟩).2 hzx
  · have := hR.stdTotal
    exact inferInstance

/-- Being an interval order is invariant under `flip`. -/
@[grind =]
lemma isIntervalOrderRel_flip_iff {R : X → X → Prop} :
    IsIntervalOrderRel (flip R) ↔ IsIntervalOrderRel R :=
  ⟨fun ⟨hrefl, hbio⟩ ↦ ⟨⟨hrefl.refl⟩, isBiorder_flip_iff.mp hbio⟩,
    fun ⟨hrefl, hbio⟩ ↦ ⟨⟨hrefl.refl⟩, isBiorder_flip_iff.mpr hbio⟩⟩

/-- Pulling back an interval order $R$ along any map $f : Y \to X$ yields an interval order on
$Y$. -/
lemma IsIntervalOrderRel.invImage {R : X → X → Prop} (hR : IsIntervalOrderRel R) (f : Y → X) :
    IsIntervalOrderRel (InvImage R f) :=
  ⟨⟨fun y ↦ hR.refl (f y)⟩, hR.isBiorder.comap f f⟩

/-- Every preference relation (complete and transitive binary relation) is an interval order. -/
lemma IsPreferenceRel.isIntervalOrderRel {R : X → X → Prop} (hR : IsPreferenceRel R) :
    IsIntervalOrderRel R :=
  ⟨⟨hR.refl⟩, isBiorder_iff.mpr fun {_ y z _} hxz hyw ↦
    (hR.complete z y).elim (fun hzy ↦ Or.inl (hR.trans hxz (hR.trans hzy hyw))) Or.inr⟩

/-- Given ordered endpoint maps $l(x) \le r(x)$ into a linear order $\alpha$, the comparison
relation $l(x) \le r(y)$ is an interval order on $X$. -/
lemma isIntervalOrderRel_of_interval {α : Type*} [LinearOrder α] (l r : X → α)
    (hlr : ∀ x : X, l x ≤ r x) :
    IsIntervalOrderRel (fun x y : X ↦ l x ≤ r y) :=
  ⟨⟨hlr⟩, (isBiorder_le (α := α)).comap l r⟩

end IntervalOrder

section Semiorder

variable {X Y : Type*}

/-- A binary relation $R$ on $X$ is a semiorder if it is an interval order and satisfies
semitransitivity $\forall x, y, z, w,\, R(x, y) \to R(y, z) \to R(x, w) \vee R(w, z)$. -/
def IsSemiorder (R : X → X → Prop) : Prop :=
  IsIntervalOrderRel R ∧ ∀ ⦃x y z w : X⦄, R x y → R y z → R x w ∨ R w z

/-- Definitional equality expanding `Order.IsSemiorder`. -/
lemma isSemiorder_def (R : X → X → Prop) :
    IsSemiorder R = (IsIntervalOrderRel R ∧ ∀ ⦃x y z w : X⦄, R x y → R y z → R x w ∨ R w z) := by
  rfl

/-- Characterization of `Order.IsSemiorder` as `Order.IsIntervalOrderRel` together with
semitransitivity. -/
@[simp, grind =]
lemma isSemiorder_iff {R : X → X → Prop} :
    IsSemiorder R ↔ IsIntervalOrderRel R ∧ ∀ ⦃x y z w : X⦄, R x y → R y z → R x w ∨ R w z :=
  Iff.rfl

/-- Every semiorder is an interval order. -/
lemma IsSemiorder.isIntervalOrderRel {R : X → X → Prop} (hR : IsSemiorder R) :
    IsIntervalOrderRel R :=
  hR.1

/-- Reflexivity of a semiorder $R$. -/
lemma IsSemiorder.refl {R : X → X → Prop} (hR : IsSemiorder R) (x : X) :
    R x x :=
  hR.isIntervalOrderRel.refl x

/-- The Ferrers condition for a semiorder $R$. -/
lemma IsSemiorder.ferrers {R : X → X → Prop} (hR : IsSemiorder R) {x y z w : X}
    (hxz : R x z) (hyw : R y w) : R x w ∨ R y z :=
  hR.isIntervalOrderRel.ferrers hxz hyw

/-- Semitransitivity of a semiorder $R$. -/
lemma IsSemiorder.semitrans {R : X → X → Prop} (hR : IsSemiorder R) {x y z : X}
    (hxy : R x y) (hyz : R y z) (w : X) : R x w ∨ R w z :=
  hR.2 hxy hyz

/-- Totality of a semiorder $R$. -/
lemma IsSemiorder.total {R : X → X → Prop} (hR : IsSemiorder R) (x y : X) :
    R x y ∨ R y x :=
  hR.isIntervalOrderRel.total x y

/-- Extraction of a `Std.Refl` proof from a semiorder $R$. -/
lemma IsSemiorder.stdRefl {R : X → X → Prop} (hR : IsSemiorder R) : Std.Refl R :=
  hR.isIntervalOrderRel.stdRefl

/-- Extraction of a `Std.Total` proof from a semiorder $R$. -/
lemma IsSemiorder.stdTotal {R : X → X → Prop} (hR : IsSemiorder R) : Std.Total R :=
  hR.isIntervalOrderRel.stdTotal

/-- For a semiorder $R$, `StrictPart R x y` holds if and only if $\neg R(y, x)$. -/
lemma IsSemiorder.strictPart_iff_not {R : X → X → Prop} (hR : IsSemiorder R) {x y : X} :
    StrictPart R x y ↔ ¬ R y x :=
  hR.isIntervalOrderRel.strictPart_iff_not

/-- Transitivity of `Order.StrictPart R` when $R$ is a semiorder. -/
lemma IsSemiorder.strictPart_trans {R : X → X → Prop} (hR : IsSemiorder R) {x y z : X}
    (hxy : StrictPart R x y) (hyz : StrictPart R y z) : StrictPart R x z :=
  hR.isIntervalOrderRel.strictPart_trans hxy hyz

/-- For any semiorder $R$, its strict part `Order.StrictPart R` is a strict order. -/
lemma IsSemiorder.isStrictOrder_strictPart {R : X → X → Prop} (hR : IsSemiorder R) :
    IsStrictOrder X (StrictPart R) :=
  hR.isIntervalOrderRel.isStrictOrder_strictPart

/-- Being a semiorder is invariant under `flip`. -/
@[grind =]
lemma isSemiorder_flip_iff {R : X → X → Prop} :
    IsSemiorder (flip R) ↔ IsSemiorder R :=
  ⟨fun ⟨hio, hst⟩ ↦
      ⟨isIntervalOrderRel_flip_iff.mp hio, fun {_ _ _ _} hxy hyz ↦ (hst hyz hxy).symm⟩,
    fun ⟨hio, hst⟩ ↦
      ⟨isIntervalOrderRel_flip_iff.mpr hio, fun {_ _ _ _} hxy hyz ↦ (hst hyz hxy).symm⟩⟩

/-- Pulling back a semiorder $R$ along any map $f : Y \to X$ yields a semiorder on $Y$. -/
lemma IsSemiorder.invImage {R : X → X → Prop} (hR : IsSemiorder R) (f : Y → X) :
    IsSemiorder (InvImage R f) :=
  ⟨hR.isIntervalOrderRel.invImage f, fun {_ _ _ w} hxy hyz ↦ hR.semitrans hxy hyz (f w)⟩

/-- Every preference relation (total preorder) is a semiorder. -/
lemma IsPreferenceRel.isSemiorder {R : X → X → Prop} (hR : IsPreferenceRel R) :
    IsSemiorder R :=
  ⟨hR.isIntervalOrderRel, fun {x _ _ w} hxy hyz ↦
    (hR.complete x w).elim Or.inl (fun hwx ↦ Or.inr (hR.trans hwx (hR.trans hxy hyz)))⟩

/-- The additive threshold relation
$R_{u, \delta}(x, y) :\Longleftrightarrow u(x) \le u(y) + \delta$ determined by a map
$u : X \to \alpha$ and a threshold $\delta \in \alpha$. -/
def thresholdRel {α : Type*} [Add α] [LE α] (u : X → α) (δ : α) (x y : X) : Prop :=
  u x ≤ u y + δ

/-- Definitional equality expanding `Order.thresholdRel`. -/
lemma thresholdRel_def {α : Type*} [Add α] [LE α] (u : X → α) (δ : α) (x y : X) :
    thresholdRel u δ x y = (u x ≤ u y + δ) := by
  rfl

/-- Characterization of `Order.thresholdRel u δ x y` as $u(x) \le u(y) + \delta$. -/
@[simp, grind =]
lemma thresholdRel_iff {α : Type*} [Add α] [LE α] {u : X → α} {δ : α} {x y : X} :
    thresholdRel u δ x y ↔ u x ≤ u y + δ :=
  Iff.rfl

/-- For any map $u : X \to \alpha$ into a linearly ordered commutative monoid and any nonnegative
threshold $\delta \ge 0$, the additive threshold relation `Order.thresholdRel u δ` is a semiorder on
$X$. -/
lemma isSemiorder_thresholdRel {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (u : X → α) {δ : α} (hδ : 0 ≤ δ) :
    IsSemiorder (thresholdRel u δ) := by
  refine ⟨isIntervalOrderRel_of_interval u (fun x ↦ u x + δ)
      (fun x ↦ le_add_of_nonneg_right hδ),
    fun {x y z w} hxy hyz ↦ ?_⟩
  rcases le_total (u y) (u w) with hyw | hwy
  · exact Or.inl (hxy.trans (add_le_add_left hyw δ))
  · exact Or.inr (hwy.trans hyz)

end Semiorder

section RegularityAndScottSuppes

variable {X : Type*}

/-- Sequential regularity of a strict relation $P$ on $X$: there is no strictly descending sequence
bounded below in $P$ and no strictly ascending sequence bounded above in $P$. -/
def IsSeqRegularStrict (P : X → X → Prop) : Prop :=
  (¬ ∃ (x : X) (s : ℕ → X), (∀ n, P (s (n + 1)) (s n)) ∧ ∀ n, P x (s n)) ∧
    (¬ ∃ (y : X) (s : ℕ → X), (∀ n, P (s n) (s (n + 1))) ∧ ∀ n, P (s n) y)

/-- Definitional equality expanding `Order.IsSeqRegularStrict`. -/
lemma isSeqRegularStrict_def (P : X → X → Prop) :
    IsSeqRegularStrict P =
      ((¬ ∃ (x : X) (s : ℕ → X), (∀ n, P (s (n + 1)) (s n)) ∧ ∀ n, P x (s n)) ∧
        (¬ ∃ (y : X) (s : ℕ → X), (∀ n, P (s n) (s (n + 1))) ∧ ∀ n, P (s n) y)) := by
  rfl

/-- Characterization of `Order.IsSeqRegularStrict` via absence of bounded strictly monotone
sequences in either direction. -/
@[simp, grind =]
lemma isSeqRegularStrict_iff {P : X → X → Prop} :
    IsSeqRegularStrict P ↔
      (¬ ∃ (x : X) (s : ℕ → X), (∀ n, P (s (n + 1)) (s n)) ∧ ∀ n, P x (s n)) ∧
        (¬ ∃ (y : X) (s : ℕ → X), (∀ n, P (s n) (s (n + 1))) ∧ ∀ n, P (s n) y) :=
  Iff.rfl

/-- Sequential regularity is invariant under `flip`. -/
@[grind =]
lemma isSeqRegularStrict_flip_iff {P : X → X → Prop} :
    IsSeqRegularStrict (flip P) ↔ IsSeqRegularStrict P :=
  and_comm

/-- A binary relation $R$ on $X$ is a regular semiorder if $R$ is a semiorder and its strict part
`Order.StrictPart R` is sequentially regular. -/
def IsRegularSemiorder (R : X → X → Prop) : Prop :=
  IsSemiorder R ∧ IsSeqRegularStrict (StrictPart R)

/-- Definitional equality expanding `Order.IsRegularSemiorder`. -/
lemma isRegularSemiorder_def (R : X → X → Prop) :
    IsRegularSemiorder R = (IsSemiorder R ∧ IsSeqRegularStrict (StrictPart R)) := by
  rfl

/-- Characterization of `Order.IsRegularSemiorder` as `Order.IsSemiorder` together with sequential
regularity of `Order.StrictPart R`. -/
@[simp, grind =]
lemma isRegularSemiorder_iff {R : X → X → Prop} :
    IsRegularSemiorder R ↔ IsSemiorder R ∧ IsSeqRegularStrict (StrictPart R) :=
  Iff.rfl

/-- Every regular semiorder is a semiorder. -/
lemma IsRegularSemiorder.isSemiorder {R : X → X → Prop} (hR : IsRegularSemiorder R) :
    IsSemiorder R :=
  hR.1

/-- Sequential regularity of `Order.StrictPart R` for a regular semiorder $R$. -/
lemma IsRegularSemiorder.isSeqRegularStrict {R : X → X → Prop} (hR : IsRegularSemiorder R) :
    IsSeqRegularStrict (StrictPart R) :=
  hR.2

/-- Being a regular semiorder is invariant under `flip`. -/
@[grind =]
lemma isRegularSemiorder_flip_iff {R : X → X → Prop} :
    IsRegularSemiorder (flip R) ↔ IsRegularSemiorder R := by
  rw [isRegularSemiorder_iff, isRegularSemiorder_iff, strictPart_flip,
    isSemiorder_flip_iff, isSeqRegularStrict_flip_iff]

/-- A function $u : X \to \mathbb{R}$ is a Scott–Suppes representation of a binary relation $R$ on
$X$ if $R(x, y) \iff u(x) \le u(y) + 1$ for all $x, y \in X$. -/
def IsScottSuppesRep (R : X → X → Prop) (u : X → ℝ) : Prop :=
  ∀ x y : X, R x y ↔ u x ≤ u y + 1

/-- Definitional equality expanding `Order.IsScottSuppesRep`. -/
lemma isScottSuppesRep_def (R : X → X → Prop) (u : X → ℝ) :
    IsScottSuppesRep R u = ∀ x y : X, R x y ↔ u x ≤ u y + 1 := by
  rfl

/-- Characterization of `Order.IsScottSuppesRep` as $R(x, y) \iff u(x) \le u(y) + 1$ for all
$x, y \in X$. -/
@[simp, grind =]
lemma isScottSuppesRep_iff {R : X → X → Prop} {u : X → ℝ} :
    IsScottSuppesRep R u ↔ ∀ x y : X, R x y ↔ u x ≤ u y + 1 :=
  Iff.rfl

/-- Every Scott–Suppes representable binary relation is a semiorder. -/
lemma IsScottSuppesRep.isSemiorder {R : X → X → Prop} {u : X → ℝ}
    (hu : IsScottSuppesRep R u) : IsSemiorder R := by
  have hReq : R = thresholdRel u (1 : ℝ) := by
    ext x y
    exact hu x y
  rw [hReq]
  exact isSemiorder_thresholdRel u zero_le_one

/-- Under a Scott–Suppes representation $u$, the strict part holds at $(x, y)$ if and only if
$u(x) + 1 < u(y)$. -/
lemma IsScottSuppesRep.strictPart_iff {R : X → X → Prop} {u : X → ℝ}
    (hu : IsScottSuppesRep R u) {x y : X} :
    StrictPart R x y ↔ u x + 1 < u y := by
  rw [hu.isSemiorder.strictPart_iff_not, hu y x, not_le]

/-- Under a Scott–Suppes representation $u$, symmetric indifference holds at $(x, y)$ if and only if
$|u(x) - u(y)| \le 1$. -/
lemma IsScottSuppesRep.antisymmRel_iff {R : X → X → Prop} {u : X → ℝ}
    (hu : IsScottSuppesRep R u) {x y : X} :
    AntisymmRel R x y ↔ |u x - u y| ≤ 1 := by
  rw [AntisymmRel, hu x y, hu y x, abs_le]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Under a Scott–Suppes representation $u : X \to \mathbb{R}$, the strict part of $R$ is
sequentially regular. -/
lemma IsScottSuppesRep.isSeqRegularStrict {R : X → X → Prop} {u : X → ℝ}
    (hu : IsScottSuppesRep R u) : IsSeqRegularStrict (StrictPart R) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, s, hstep, hbound⟩
    have hdesc : ∀ n : ℕ, u (s n) + (n : ℝ) ≤ u (s 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstepn : u (s (n + 1)) + 1 < u (s n) := hu.strictPart_iff.mp (hstep n)
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_ge (u (s 0) - u x)
    have hbn : u x + 1 < u (s n) := hu.strictPart_iff.mp (hbound n)
    have hdn : u (s n) + (n : ℝ) ≤ u (s 0) := hdesc n
    linarith
  · rintro ⟨y, s, hstep, hbound⟩
    have hasc : ∀ n : ℕ, u (s 0) + (n : ℝ) ≤ u (s n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstepn : u (s n) + 1 < u (s (n + 1)) := hu.strictPart_iff.mp (hstep n)
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_ge (u y - u (s 0))
    have hbn : u (s n) + 1 < u y := hu.strictPart_iff.mp (hbound n)
    have han : u (s 0) + (n : ℝ) ≤ u (s n) := hasc n
    linarith

/-- Every Scott–Suppes representable binary relation is a regular semiorder. -/
lemma IsScottSuppesRep.isRegularSemiorder {R : X → X → Prop} {u : X → ℝ}
    (hu : IsScottSuppesRep R u) : IsRegularSemiorder R :=
  ⟨hu.isSemiorder, hu.isSeqRegularStrict⟩

/-- A function $u$ is a Scott–Suppes representation of `flip R` if and only if $-u$ is a
Scott–Suppes representation of $R$. -/
@[grind =]
lemma isScottSuppesRep_flip_iff {R : X → X → Prop} {u : X → ℝ} :
    IsScottSuppesRep (flip R) u ↔ IsScottSuppesRep R (-u) := by
  simp only [isScottSuppesRep_iff, flip, Pi.neg_apply]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [h y x]
    exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
  · rw [h y x]
    exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

end RegularityAndScottSuppes

section ConcreteWitnesses

/-- Concrete separation witness on `Fin 4`: the closed intervals $[0, 0]$, $[1, 1]$, $[2, 2]$, and
$[0, 2]$ in $\mathbb{N}$ induce an interval order on `Fin 4` that is not a semiorder. -/
theorem exists_isIntervalOrderRel_not_isSemiorder_fin4 :
    ∃ R : Fin 4 → Fin 4 → Prop, IsIntervalOrderRel R ∧ ¬ IsSemiorder R := by
  let l : Fin 4 → ℕ := fun x ↦ if x = 3 then 0 else x.val
  let r : Fin 4 → ℕ := fun x ↦ if x = 3 then 2 else x.val
  have hlr : ∀ x : Fin 4, l x ≤ r x := by decide
  refine ⟨fun x y ↦ l x ≤ r y, isIntervalOrderRel_of_interval l r hlr, fun hsemi ↦ ?_⟩
  have h23 : l 2 ≤ r 3 := by decide
  have h30 : l 3 ≤ r 0 := by decide
  rcases hsemi.semitrans h23 h30 1 with h21 | h10
  · exact absurd h21 (by decide)
  · exact absurd h10 (by decide)

/-- Concrete separation witness on `ℤ`: the unit threshold relation $n \le m + 1$ admits the
canonical Scott–Suppes representation $u(n) = n$ and is a regular semiorder, yet is not transitive
and its strict part is not a strict weak order. -/
theorem exists_isRegularSemiorder_not_isTrans_int :
    ∃ R : ℤ → ℤ → Prop,
      IsScottSuppesRep R (fun n : ℤ ↦ (n : ℝ)) ∧
        IsRegularSemiorder R ∧
        ¬ IsTrans ℤ R ∧
        ¬ IsStrictWeakOrder ℤ (StrictPart R) := by
  let R : ℤ → ℤ → Prop := fun n m ↦ n ≤ m + 1
  have hSS : IsScottSuppesRep R (fun n : ℤ ↦ (n : ℝ)) := by
    intro n m
    change n ≤ m + 1 ↔ (n : ℝ) ≤ (m : ℝ) + 1
    exact_mod_cast Iff.rfl
  have hReg : IsRegularSemiorder R := hSS.isRegularSemiorder
  have hNotTrans : ¬ IsTrans ℤ R := by
    intro htr
    have h21 : R 2 1 := by decide
    have h10 : R 1 0 := by decide
    have h20 : R 2 0 := @IsTrans.trans ℤ R htr 2 1 0 h21 h10
    exact absurd h20 (by decide)
  have hNotSWO : ¬ IsStrictWeakOrder ℤ (StrictPart R) := by
    rw [hReg.isSemiorder.isIntervalOrderRel.isStrictWeakOrder_strictPart_iff_isTrans]
    exact hNotTrans
  exact ⟨R, hSS, hReg, hNotTrans, hNotSWO⟩

/-- Helper linear-order relation on `Option ℕ` placing `some 0 < some 1 < ... < none`. -/
private def natWithTopRel : Option ℕ → Option ℕ → Prop
  | some m, some n => m ≤ n
  | some _, none => True
  | none, some _ => False
  | none, none => True

/-- Concrete separation witness on `Option ℕ`: the linear order `some 0 < some 1 < ... < none` is a
semiorder that fails sequential regularity and therefore admits no Scott–Suppes representation. -/
theorem exists_isSemiorder_not_isRegularSemiorder :
    ∃ R : Option ℕ → Option ℕ → Prop,
      IsLinearOrder (Option ℕ) R ∧
        IsSemiorder R ∧
        ¬ IsRegularSemiorder R ∧
        ¬ ∃ u : Option ℕ → ℝ, IsScottSuppesRep R u := by
  have hRefl : Std.Refl natWithTopRel := ⟨fun x ↦ by cases x <;> simp [natWithTopRel]⟩
  have hTrans : IsTrans (Option ℕ) natWithTopRel := by
    refine ⟨fun x y z hxy hyz ↦ ?_⟩
    cases x <;> cases y <;> cases z <;> simp only [natWithTopRel] at hxy hyz ⊢
    exact hxy.trans hyz
  have hAntisymm : Std.Antisymm natWithTopRel := by
    refine ⟨fun x y hxy hyx ↦ ?_⟩
    cases x <;> cases y <;> simp only [natWithTopRel] at hxy hyx
    · rfl
    · exact congrArg some (le_antisymm hxy hyx)
  have hTotal : Std.Total natWithTopRel := by
    refine ⟨fun x y ↦ ?_⟩
    cases x <;> cases y <;> simp only [natWithTopRel, or_true, true_or]
    exact le_total _ _
  have hLin : IsLinearOrder (Option ℕ) natWithTopRel := {}
  have hPref : IsPreferenceRel natWithTopRel :=
    IsPreferenceRel.of_stdTotal_of_isTrans natWithTopRel
  have hSemi : IsSemiorder natWithTopRel := hPref.isSemiorder
  have hNotReg : ¬ IsRegularSemiorder natWithTopRel := by
    intro hReg
    refine hReg.isSeqRegularStrict.2 ⟨none, some, fun n ↦ ?_, fun n ↦ ?_⟩
    · simp [strictPart_iff, natWithTopRel]
    · simp [strictPart_iff, natWithTopRel]
  refine ⟨natWithTopRel, hLin, hSemi, hNotReg, ?_⟩
  rintro ⟨u, hu⟩
  exact hNotReg hu.isRegularSemiorder

end ConcreteWitnesses

end Order
