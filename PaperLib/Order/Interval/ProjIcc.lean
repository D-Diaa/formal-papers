module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Interval.Set.ProjIcc

import Mathlib.Algebra.Order.Group.MinMax
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Interval Projections: Composition, Nonexpansiveness, and Variational Inequalities

Algebraic composition laws, open-interval interior invariance, piecewise and order-theoretic
characterizations, ordered-group contraction and optimality bounds, and ordered-ring variational
inequality and tangent-cone characterizations for the clamping retraction `Set.projIcc`.

## Main declarations

- `Set.max_min_eq_min_max_of_le`: `max a (min b x) = min b (max a x)` when `a ≤ b`.
- `Set.coe_projIcc_eq_min_max`: `(Set.projIcc a b h x : α) = min b (max a x)`.
- `Set.coe_projIci_projIic`: `(Set.projIci a (Set.projIic b x) : α) = Set.projIcc a b h x`.
- `Set.coe_projIic_projIci`: `(Set.projIic b (Set.projIci a x) : α) = Set.projIcc a b h x`.
- `Set.projIcc_comp_coe_projIcc`: clamping to `[a₁, b₁]` and then to a nested `[a₂, b₂]` equals
  clamping directly to `[a₂, b₂]`.
- `Set.projIcc_comp_projIcc`: function-level nested composition of `Set.projIcc`.
- `Set.IccExtend_comp_coe_IccExtend`: nested composition law for `Set.IccExtend`.
- `Set.coe_projIcc_mem_Ioo_iff`: `(Set.projIcc a b h x : α) ∈ Set.Ioo a b ↔ x ∈ Set.Ioo a b`.
- `Set.coe_projIcc_eq_self_of_mem_Ioo`: `(Set.projIcc a b h x : α) = x` when the projection lies
  in `Set.Ioo a b`.
- `Set.lt_of_projIcc_lt`: strict inequality reflection `Set.projIcc a b h x < Set.projIcc a b h y →
  x < y`.
- `Set.coe_projIcc_eq_iff`: order-theoretic characterization of `(Set.projIcc a b h z : α) = p`.
- `Set.coe_projIcc_eq_if`: piecewise conditional form of `(Set.projIcc a b h z : α)`.
- `Set.coe_projIcc_sub_nonneg_of_le`: nonnegativity of projection increments for `x ≤ y`.
- `Set.coe_projIcc_sub_le_sub_of_le`: upper bound `(Set.projIcc a b h y : G) -
  Set.projIcc a b h x ≤ y - x` for `x ≤ y`.
- `Set.abs_coe_projIcc_sub_le`: `1`-Lipschitz nonexpansiveness of `Set.projIcc` in ordered groups.
- `Set.abs_coe_projIcc_sub_coe_projIcc_le_max`: endpoint variation bound for `Set.projIcc`.
- `Set.abs_sub_eq_abs_sub_projIcc_add`: additive distance decomposition through `Set.projIcc`.
- `Set.abs_sub_coe_projIcc_le`: nearest-point optimality of `Set.projIcc` on `Set.Icc a b`.
- `Set.sub_mul_sub_nonpos_of_mem_Icc`: variational inequality for `Set.projIcc` on `Set.Icc a b`.
- `Set.coe_projIcc_eq_iff_forall_mul_sub_nonpos`: variational inequality characterization of
  `Set.projIcc` in `(z - p) * (y - p) ≤ 0` form.
- `Set.coe_projIcc_eq_iff_forall_nonneg_mul_sub`: variational inequality characterization of
  `Set.projIcc` in `0 ≤ (p - z) * (y - p)` form.
- `Set.coe_projIcc_eq_iff_tangentCone`: feasible-direction (tangent-cone) characterization of
  `Set.projIcc` in strictly linearly ordered rings.
- `Set.projIcc_int_nonvacuous`: concrete non-vacuity and non-tautology witness on `ℤ`.
- `Set.projIcc_vi_int_nonvacuous`: concrete `ℤ` witness of interior fixation, strict endpoint
  variational inequality, and failure at exterior or non-projected points.
-/

public section

namespace Set

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- In a linear order, clamping below at `b` and above at `a` commutes with clamping above at `a`
and below at `b` whenever `a ≤ b`. -/
theorem max_min_eq_min_max_of_le {a b : α} (h : a ≤ b) (x : α) :
    max a (min b x) = min b (max a x) := by
  rw [max_min_distrib_left, max_eq_right h]

/-- The underlying value of `Set.projIcc a b h x` equals `min b (max a x)`. -/
theorem coe_projIcc_eq_min_max {a b : α} (h : a ≤ b) (x : α) :
    (projIcc a b h x : α) = min b (max a x) :=
  max_min_eq_min_max_of_le h x

/-- Projecting onto `(-∞, b]` and then onto `[a, ∞)` yields `Set.projIcc a b h x` in `α`. -/
@[simp]
theorem coe_projIci_projIic {a b : α} (h : a ≤ b) (x : α) :
    (projIci a (projIic b x) : α) = projIcc a b h x :=
  rfl

/-- Projecting onto `[a, ∞)` and then onto `(-∞, b]` yields `Set.projIcc a b h x` in `α`. -/
@[simp]
theorem coe_projIic_projIci {a b : α} (h : a ≤ b) (x : α) :
    (projIic b (projIci a x) : α) = projIcc a b h x :=
  (coe_projIcc_eq_min_max h x).symm

/-- Clamping first to `[a₁, b₁]` and then to a nested subinterval `[a₂, b₂] ⊆ [a₁, b₁]` (`a₁ ≤ a₂`
and `b₂ ≤ b₁`) agrees with clamping directly to `[a₂, b₂]`. -/
@[simp]
theorem projIcc_comp_coe_projIcc {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) (x : α) :
    projIcc a₂ b₂ h₂ (projIcc a₁ b₁ h₁ x) = projIcc a₂ b₂ h₂ x := by
  rcases le_total b₂ x with hbx | hxb
  · have hb' : b₂ ≤ (projIcc a₁ b₁ h₁ x : α) :=
      (le_min hb hbx).trans (le_max_right a₁ (min b₁ x))
    rw [projIcc_of_right_le h₂ hb', projIcc_of_right_le h₂ hbx]
  · rcases le_total x a₂ with hxa | hax
    · have ha' : (projIcc a₁ b₁ h₁ x : α) ≤ a₂ :=
        max_le ha ((min_le_right b₁ x).trans hxa)
      rw [projIcc_of_le_left h₂ ha', projIcc_of_le_left h₂ hxa]
    · rw [projIcc_of_mem h₁ ⟨ha.trans hax, hxb.trans hb⟩]

/-- Function-level composition law for nested closed-interval projections onto
`[a₂, b₂] ⊆ [a₁, b₁]`. -/
theorem projIcc_comp_projIcc {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    (fun y : Icc a₁ b₁ ↦ projIcc a₂ b₂ h₂ y) ∘ projIcc a₁ b₁ h₁ = projIcc a₂ b₂ h₂ :=
  funext fun x ↦ projIcc_comp_coe_projIcc h₁ h₂ ha hb x

/-- Extending `f : Icc a₂ b₂ → β` via `Set.IccExtend`, restricting to a larger interval
`Icc a₁ b₁` (`a₁ ≤ a₂`, `b₂ ≤ b₁`), and extending again yields `Set.IccExtend h₂ f`. -/
theorem IccExtend_comp_coe_IccExtend {β : Type*} {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) (f : Icc a₂ b₂ → β) :
    IccExtend h₁ (IccExtend h₂ f ∘ Subtype.val) = IccExtend h₂ f :=
  funext fun x ↦ congrArg f (projIcc_comp_coe_projIcc h₁ h₂ ha hb x)

/-- If the clamped point `(Set.projIcc a b h x : α)` lies in the open interval `Set.Ioo a b`, then
it equals `x`. -/
theorem coe_projIcc_eq_self_of_mem_Ioo {a b : α} (h : a ≤ b) {x : α}
    (hx : (projIcc a b h x : α) ∈ Ioo a b) :
    (projIcc a b h x : α) = x :=
  (eq_of_coe_projIcc_eq rfl hx).symm

/-- The clamped value `(Set.projIcc a b h x : α)` belongs to `Set.Ioo a b` if and only if `x`
belongs to `Set.Ioo a b`. -/
@[simp high]
theorem coe_projIcc_mem_Ioo_iff {a b : α} (h : a ≤ b) {x : α} :
    (projIcc a b h x : α) ∈ Ioo a b ↔ x ∈ Ioo a b :=
  ⟨fun hx ↦ coe_projIcc_eq_self_of_mem_Ioo h hx ▸ hx,
    fun hx ↦ by simpa [projIcc_of_mem h (Ioo_subset_Icc_self hx)] using hx⟩

/-- Strict inequality between clamped projections `Set.projIcc a b h x < Set.projIcc a b h y`
reflects to `x < y` in `α`. -/
theorem lt_of_projIcc_lt {a b : α} (h : a ≤ b) {x y : α}
    (hxy : projIcc a b h x < projIcc a b h y) :
    x < y :=
  lt_of_not_ge fun hyx ↦ (monotone_projIcc h hyx).not_gt hxy

/-- Order-theoretic characterization of `(Set.projIcc a b h z : α) = p`: `p` belongs to
`Set.Icc a b`, `p ≤ z` whenever `a < p`, and `z ≤ p` whenever `p < b`. -/
theorem coe_projIcc_eq_iff {a b : α} (h : a ≤ b) {z p : α} :
    (projIcc a b h z : α) = p ↔ p ∈ Icc a b ∧ (a < p → p ≤ z) ∧ (p < b → z ≤ p) := by
  refine ⟨fun hp ↦ ⟨hp ▸ (projIcc a b h z).2, ?_, ?_⟩, fun ⟨hp, hap, hpb⟩ ↦ ?_⟩
  · intro hap
    rw [← hp, coe_projIcc] at hap ⊢
    rcases le_total (min b z) a with hma | ham
    · rw [max_eq_left hma] at hap
      exact absurd hap (lt_irrefl a)
    · rw [max_eq_right ham]
      exact min_le_right b z
  · intro hpb
    rw [← hp, coe_projIcc_eq_min_max h z] at hpb ⊢
    rcases le_total b (max a z) with hbm | hmb
    · rw [min_eq_left hbm] at hpb
      exact absurd hpb (lt_irrefl b)
    · rw [min_eq_right hmb]
      exact le_max_right a z
  · rcases le_total z a with hza | haz
    · rw [projIcc_of_le_left h hza]
      exact le_antisymm hp.1 (not_lt.1 fun hlt ↦ hlt.not_ge ((hap hlt).trans hza))
    · rcases le_total b z with hbz | hzb
      · rw [projIcc_of_right_le h hbz]
        exact le_antisymm (not_lt.1 fun hlt ↦ hlt.not_ge (hbz.trans (hpb hlt))) hp.2
      · rw [projIcc_of_mem h ⟨haz, hzb⟩]
        change z = p
        exact le_antisymm
          (not_lt.1 fun hlt ↦ hlt.not_ge (hpb (hlt.trans_le hzb)))
          (not_lt.1 fun hlt ↦ hlt.not_ge (hap (haz.trans_lt hlt)))

/-- Piecewise conditional formula for the clamped projection `(Set.projIcc a b h z : α)`. -/
theorem coe_projIcc_eq_if {a b : α} (h : a ≤ b) (z : α) :
    (projIcc a b h z : α) = if z < a then a else if b < z then b else z := by
  split_ifs with hza hbz
  · rw [projIcc_of_le_left h hza.le]
  · rw [projIcc_of_right_le h hbz.le]
  · rw [projIcc_of_mem h ⟨not_lt.1 hza, not_lt.1 hbz⟩]

end LinearOrder

section OrderedAddCommGroup

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- In a linearly ordered additive commutative group, `x ≤ y` implies
`0 ≤ (Set.projIcc a b h y : G) - Set.projIcc a b h x`. -/
theorem coe_projIcc_sub_nonneg_of_le {a b : G} (h : a ≤ b) {x y : G} (hxy : x ≤ y) :
    0 ≤ (projIcc a b h y : G) - projIcc a b h x :=
  sub_nonneg.2 (monotone_projIcc h hxy)

/-- In a linearly ordered additive commutative group, `x ≤ y` implies that the increment of
`Set.projIcc a b h` from `x` to `y` is at most `y - x`. -/
theorem coe_projIcc_sub_le_sub_of_le {a b : G} (h : a ≤ b) {x y : G} (hxy : x ≤ y) :
    (projIcc a b h y : G) - projIcc a b h x ≤ y - x := by
  rw [coe_projIcc, coe_projIcc, sub_le_iff_le_add']
  refine max_le (le_add_of_le_of_nonneg (le_max_left a (min b x)) (sub_nonneg.2 hxy)) ?_
  rcases le_total b x with hbx | hxb
  · have hb_le : b ≤ max a (min b x) := by
      simpa only [min_eq_left hbx] using le_max_right a b
    exact (min_le_left b y).trans (le_add_of_le_of_nonneg hb_le (sub_nonneg.2 hxy))
  · have hx_le : x ≤ max a (min b x) := by
      simpa only [min_eq_right hxb] using le_max_right a x
    exact (min_le_right b y).trans (by
      simpa only [add_sub_cancel] using add_le_add_left hx_le (y - x))

/-- Clamping `Set.projIcc a b h` is `1`-Lipschitz nonexpansive with respect to the order absolute
value in any linearly ordered additive commutative group. -/
theorem abs_coe_projIcc_sub_le {a b : G} (h : a ≤ b) (x y : G) :
    |(projIcc a b h x : G) - projIcc a b h y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (coe_projIcc_sub_nonneg_of_le h hxy),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact coe_projIcc_sub_le_sub_of_le h hxy
  · rw [abs_of_nonneg (coe_projIcc_sub_nonneg_of_le h hyx), abs_of_nonneg (sub_nonneg.2 hyx)]
    exact coe_projIcc_sub_le_sub_of_le h hyx

/-- Varying the interval endpoints from `[a, b]` to `[a', b']` shifts `Set.projIcc` at any point
`x` by at most `max |a - a'| |b - b'|`. -/
theorem abs_coe_projIcc_sub_coe_projIcc_le_max {a b a' b' : G} (h : a ≤ b) (h' : a' ≤ b')
    (x : G) :
    |(projIcc a b h x : G) - projIcc a' b' h' x| ≤ max |a - a'| |b - b'| := by
  rw [coe_projIcc, coe_projIcc]
  refine (abs_max_sub_max_le_max a (min b x) a' (min b' x)).trans (max_le_max le_rfl ?_)
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (b - b'))] using
    abs_min_sub_min_le_max b x b' x

/-- For every `x : G` and every `z ∈ Set.Icc a b`, the distance `|x - z|` decomposes additively
through the clamped point `Set.projIcc a b h x`. -/
theorem abs_sub_eq_abs_sub_projIcc_add {a b : G} (h : a ≤ b) (x : G) {z : G} (hz : z ∈ Icc a b) :
    |x - z| = |x - projIcc a b h x| + |(projIcc a b h x : G) - z| := by
  rcases le_total x a with hxa | hax
  · rw [projIcc_of_le_left h hxa]
    change |x - z| = |x - a| + |a - z|
    rw [abs_sub_comm x z, abs_of_nonneg (sub_nonneg.2 (hxa.trans hz.1)),
      abs_sub_comm x a, abs_of_nonneg (sub_nonneg.2 hxa),
      abs_sub_comm a z, abs_of_nonneg (sub_nonneg.2 hz.1), add_comm, sub_add_sub_cancel]
  · rcases le_total x b with hxb | hbx
    · rw [projIcc_of_mem h ⟨hax, hxb⟩]
      change |x - z| = |x - x| + |x - z|
      rw [sub_self, abs_zero, zero_add]
    · rw [projIcc_of_right_le h hbx]
      change |x - z| = |x - b| + |b - z|
      rw [abs_of_nonneg (sub_nonneg.2 (hz.2.trans hbx)),
        abs_of_nonneg (sub_nonneg.2 hbx),
        abs_of_nonneg (sub_nonneg.2 hz.2), sub_add_sub_cancel]

/-- Nearest-point optimality of clamping: `Set.projIcc a b h x` minimizes `|x - z|` over all
`z ∈ Set.Icc a b`. -/
theorem abs_sub_coe_projIcc_le {a b : G} (h : a ≤ b) (x : G) {z : G} (hz : z ∈ Icc a b) :
    |x - projIcc a b h x| ≤ |x - z| := by
  rw [abs_sub_eq_abs_sub_projIcc_add h x hz]
  exact le_add_of_nonneg_right (abs_nonneg _)

end OrderedAddCommGroup

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Variational inequality for closed-interval clamping in a strictly linearly ordered ring:
for every `y ∈ Set.Icc a b`, `(z - Set.projIcc a b h z) * (y - Set.projIcc a b h z) ≤ 0`. -/
theorem sub_mul_sub_nonpos_of_mem_Icc {a b : R} (h : a ≤ b) (z : R) {y : R} (hy : y ∈ Icc a b) :
    (z - projIcc a b h z) * (y - projIcc a b h z) ≤ 0 := by
  rcases le_total z a with hza | haz
  · rw [projIcc_of_le_left h hza]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hza) (sub_nonneg.2 hy.1)
  · rcases le_total b z with hbz | hzb
    · rw [projIcc_of_right_le h hbz]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hbz) (sub_nonpos.2 hy.2)
    · rw [projIcc_of_mem h ⟨haz, hzb⟩]
      simp only [sub_self, zero_mul, le_rfl]

/-- Variational inequality characterization of `Set.projIcc` in `(z - p) * (y - p) ≤ 0` form
in a strictly linearly ordered ring. -/
theorem coe_projIcc_eq_iff_forall_mul_sub_nonpos {a b : R} (h : a ≤ b) {z p : R} :
    (projIcc a b h z : R) = p ↔ p ∈ Icc a b ∧ ∀ y ∈ Icc a b, (z - p) * (y - p) ≤ 0 := by
  refine ⟨fun hp ↦ ⟨hp ▸ (projIcc a b h z).2, fun y hy ↦ ?_⟩, fun ⟨hp, hvi⟩ ↦ ?_⟩
  · simpa only [hp] using sub_mul_sub_nonpos_of_mem_Icc h z hy
  · refine (coe_projIcc_eq_iff h).2 ⟨hp, fun hap ↦ ?_, fun hpb ↦ ?_⟩
    · exact sub_nonneg.1 <| nonneg_of_mul_nonpos_left
        (hvi a (left_mem_Icc.2 h)) (sub_neg.2 hap)
    · exact sub_nonpos.1 <| nonpos_of_mul_nonpos_left
        (hvi b (right_mem_Icc.2 h)) (sub_pos.2 hpb)

/-- Variational inequality characterization of `Set.projIcc` in `0 ≤ (p - z) * (y - p)` form
in a strictly linearly ordered ring. -/
theorem coe_projIcc_eq_iff_forall_nonneg_mul_sub {a b : R} (h : a ≤ b) {z p : R} :
    (projIcc a b h z : R) = p ↔ p ∈ Icc a b ∧ ∀ y ∈ Icc a b, 0 ≤ (p - z) * (y - p) := by
  simpa only [← neg_sub z p, neg_mul, neg_nonneg] using
    coe_projIcc_eq_iff_forall_mul_sub_nonpos h (z := z) (p := p)

/-- Feasible-direction (tangent-cone) characterization of `Set.projIcc` in a strictly linearly
ordered ring: `(Set.projIcc a b h z : R) = p` iff `p ∈ Set.Icc a b` and `(z - p) * d ≤ 0` for
every direction `d` admitting `t > 0` with `p + t * d ∈ Set.Icc a b`. -/
theorem coe_projIcc_eq_iff_tangentCone {a b : R} (h : a ≤ b) {z p : R} :
    (projIcc a b h z : R) = p ↔
      p ∈ Icc a b ∧ ∀ d : R, (∃ t : R, 0 < t ∧ p + t * d ∈ Icc a b) → (z - p) * d ≤ 0 := by
  rw [coe_projIcc_eq_iff_forall_mul_sub_nonpos h]
  refine and_congr_right fun _ ↦ ⟨fun hvi d ⟨t, ht, hmem⟩ ↦ ?_, fun htan y hy ↦ ?_⟩
  · have hmul : (z - p) * (t * d) ≤ 0 := by
      simpa only [add_sub_cancel_left] using hvi (p + t * d) hmem
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · exact mul_nonpos_of_nonneg_of_nonpos
        (nonneg_of_mul_nonpos_left hmul (mul_neg_of_pos_of_neg ht hd)) hd.le
    · simp only [mul_zero, le_rfl]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (nonpos_of_mul_nonpos_left hmul (mul_pos ht hd)) hd.le
  · exact htan (y - p) ⟨1, zero_lt_one, by simpa only [one_mul, add_sub_cancel] using hy⟩

end OrderedRing

/-- Concrete witness on `ℤ` verifying strict interior preservation, strict order reflection,
strict contraction, and strict nearest-point optimality for `Set.projIcc`. -/
theorem projIcc_int_nonvacuous :
    Nontrivial ℤ ∧
      ∃ (a b : ℤ) (h : a ≤ b) (x y z : ℤ),
        a < b ∧ z ∈ Icc a b ∧
          (projIcc a b h z : ℤ) ∈ Ioo a b ∧
          (projIcc a b h x : ℤ) ∉ Ioo a b ∧
          projIcc a b h x < projIcc a b h y ∧
          |(projIcc a b h x : ℤ) - projIcc a b h y| < |x - y| ∧
          |x - projIcc a b h x| < |x - z| := by
  refine ⟨⟨⟨0, 1, by decide⟩⟩, 0, 4, by decide, -3, 6, 2, by decide, ⟨by decide, by decide⟩, ?_⟩
  have h0 : (projIcc (0 : ℤ) 4 (by decide) (-3) : ℤ) = 0 :=
    congrArg Subtype.val (projIcc_of_le_left (by decide) (by decide))
  have h2 : (projIcc (0 : ℤ) 4 (by decide) 2 : ℤ) = 2 :=
    congrArg Subtype.val (projIcc_of_mem (by decide) ⟨by decide, by decide⟩)
  have h6 : (projIcc (0 : ℤ) 4 (by decide) 6 : ℤ) = 4 :=
    congrArg Subtype.val (projIcc_of_right_le (by decide) (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; exact ⟨by decide, by decide⟩
  · rw [h0, mem_Ioo]; decide
  · change (projIcc (0 : ℤ) 4 (by decide) (-3) : ℤ) < projIcc (0 : ℤ) 4 (by decide) 6
    rw [h0, h6]; decide
  · rw [h0, h6]; decide
  · rw [h0]; decide

/-- Concrete witness on `ℤ` verifying `Nontrivial ℤ`, interior fixation, the strict endpoint
variational inequality `(z - p) * (y - p) < 0` on `Set.Icc a b`, and failure of the variational
inequality both when testing against an exterior point `w ∉ Set.Icc a b` and at a non-projected
candidate `q ∈ Set.Icc a b`. -/
theorem projIcc_vi_int_nonvacuous :
    Nontrivial ℤ ∧
      ∃ (a b : ℤ) (h : a ≤ b) (x z y q w : ℤ),
        a < b ∧
          x ∈ Ioo a b ∧
          (projIcc a b h x : ℤ) = x ∧
          (projIcc a b h z : ℤ) = a ∧
          y ∈ Icc a b ∧
          (z - projIcc a b h z) * (y - projIcc a b h z) < 0 ∧
          w ∉ Icc a b ∧
          ¬ ((z - projIcc a b h z) * (w - projIcc a b h z) ≤ 0) ∧
          q ∈ Icc a b ∧
          q ≠ (projIcc a b h z : ℤ) ∧
          ¬ (∀ u ∈ Icc a b, (z - q) * (u - q) ≤ 0) := by
  refine ⟨⟨⟨0, 1, by decide⟩⟩, 0, 4, by decide, 2, -3, 2, 2, -5, by decide,
    ⟨by decide, by decide⟩, ?_⟩
  have h0 : (projIcc (0 : ℤ) 4 (by decide) (-3) : ℤ) = 0 :=
    congrArg Subtype.val (projIcc_of_le_left (by decide) (by decide))
  have h2 : (projIcc (0 : ℤ) 4 (by decide) 2 : ℤ) = 2 :=
    congrArg Subtype.val (projIcc_of_mem (by decide) ⟨by decide, by decide⟩)
  refine ⟨h2, h0, ⟨by decide, by decide⟩, ?_, ?_, ?_, ⟨by decide, by decide⟩, ?_, ?_⟩
  · rw [h0]; decide
  · rw [mem_Icc]; decide
  · rw [h0]; decide
  · rw [h0]; decide
  · intro hvi
    exact absurd (hvi 0 ⟨by decide, by decide⟩) (by decide)

end Set
