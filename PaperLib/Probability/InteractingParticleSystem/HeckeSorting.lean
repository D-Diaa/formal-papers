module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Zero-Hecke Adjacent Sorting, Silent-Bond Localization, and Word-Reversal Inversion

This module develops the deterministic $0$-Hecke adjacent sorting operators underlying colored
exclusion processes and multi-species particle couplings on the integer lattice $\mathbb{Z}$ under
standard Lean axioms:

1. **Adjacent bond swaps**: `ProbabilityTheory.bondSwap` exchanges the values of a configuration
   $\eta : \mathbb{Z} \to \alpha$ across an oriented nearest-neighbor bond $(x, x + 1)$, preserving
   bijectivity and range, commuting with pointwise post-composition and spatial shifts, and
   commuting across non-overlapping bonds ($|x - y| \ge 2$).
2. **Descending and ascending $0$-Hecke step and word operators**:
   `ProbabilityTheory.heckeDescStep` (colored exclusion jump sorting $\eta(x + 1) < \eta(x)$) and
   `ProbabilityTheory.heckeAscStep` (ascending jump sorting $\tau(x) < \tau(x + 1)$), folded along
   finite bond words $w \in \mathrm{List}\,\mathbb{Z}$ via `ProbabilityTheory.heckeWordDesc` and
   `ProbabilityTheory.heckeWordAsc`. We establish idempotence, far-commutation, bijectivity and
   range preservation, strict-monotone and strict-antitone map equivariance (exchanging descending
   and ascending sorting under negation), and spatial translation equivariance.
3. **Silent-bond half-line and interval localization**: whenever a bond $b$ never fires in $w$, no
   information crosses the cut between $(-\infty, b]$ and $(b, \infty)$. In particular, if
   $b_L \notin w$ and $b_R \notin w$, then on $(b_L, b_R] \cap \mathbb{Z}$ the output of
   `heckeWordDesc w` depends only on initial values inside $(b_L, b_R]$ and coincides with running
   the filtered subword of bonds strictly inside $(b_L, b_R)$.
4. **$0$-Hecke word-reversal inversion on `Equiv.Perm ℤ` and rainbow configurations**:
   lifting ascending sorting to `ProbabilityTheory.heckePermWord` via right $0$-Hecke action
   `ProbabilityTheory.heckePermRight` and commuting it with the private left $0$-Hecke action
   yields `(heckePermWord w)⁻¹ = heckePermWord w.reverse`. Conjugating by lattice negation gives
   the rainbow configuration permutation `ProbabilityTheory.rainbowPermWord` and the inversion
   identity `(rainbowPermWord w).symm (-x) = -(rainbowPermWord w.reverse x)`.

## Main declarations

* `ProbabilityTheory.bondSwap`, `ProbabilityTheory.bondSwap_bondSwap`,
  `ProbabilityTheory.bijective_bondSwap`, `ProbabilityTheory.comp_bondSwap`,
  `ProbabilityTheory.bondSwap_comm_of_abs_sub_ge_two`.
* `ProbabilityTheory.heckeDescStep`, `ProbabilityTheory.heckeAscStep`,
  `ProbabilityTheory.heckeWordDesc`, `ProbabilityTheory.heckeWordAsc`.
* `ProbabilityTheory.heckeDescStep_idem`, `ProbabilityTheory.heckeAscStep_idem`,
  `ProbabilityTheory.heckeDescStep_comm_of_abs_sub_ge_two`,
  `ProbabilityTheory.bijective_heckeWordDesc`, `ProbabilityTheory.range_heckeWordDesc`,
  `ProbabilityTheory.comp_heckeWordDesc_of_strictAnti`,
  `ProbabilityTheory.comp_heckeWordDesc_of_strictMono`,
  `ProbabilityTheory.neg_heckeWordDesc`, `ProbabilityTheory.heckeWordDesc_map_add_apply`.
* `ProbabilityTheory.heckeWordDesc_eq_on_Iic`, `ProbabilityTheory.heckeWordDesc_eq_on_Ioi`,
  `ProbabilityTheory.heckeWordDesc_eq_on_Ioc`,
  `ProbabilityTheory.heckeWordDesc_filter_Ioo_of_mem_Ioc`,
  `ProbabilityTheory.heckeWordAsc_eq_on_Ioc`,
  `ProbabilityTheory.heckeWordAsc_filter_Ioo_of_mem_Ioc`.
* `ProbabilityTheory.heckePermRight`, `ProbabilityTheory.heckePermWord`,
  `ProbabilityTheory.coe_heckePermWord`, `ProbabilityTheory.heckePermWord_inv`,
  `ProbabilityTheory.rainbowConfig`, `ProbabilityTheory.rainbowPermWord`,
  `ProbabilityTheory.coe_rainbowPermWord`, `ProbabilityTheory.rainbowPermWord_symm_neg`.
* `ProbabilityTheory.heckePermWord_pair_noncomm`,
  `ProbabilityTheory.heckeWordDesc_silent_interval_example`.
-/

public section

namespace ProbabilityTheory

/-! ### Adjacent bond swaps on $\mathbb{Z}$ -/

section BondSwap
variable {α β : Type*}

/-- Exchange the values of $\eta : \mathbb{Z} \to \alpha$ across the nearest-neighbor bond
$(x, x + 1)$. -/
def bondSwap (x : ℤ) (η : ℤ → α) : ℤ → α := η ∘ Equiv.swap x (x + 1)

theorem bondSwap_def (x : ℤ) (η : ℤ → α) : bondSwap x η = η ∘ Equiv.swap x (x + 1) := by rfl

theorem bondSwap_apply (x : ℤ) (η : ℤ → α) (z : ℤ) :
    bondSwap x η z = η (Equiv.swap x (x + 1) z) := by rfl

@[simp, grind =] theorem bondSwap_self (x : ℤ) (η : ℤ → α) : bondSwap x η x = η (x + 1) := by
  simp [bondSwap_def]

@[simp, grind =] theorem bondSwap_add_one (x : ℤ) (η : ℤ → α) :
    bondSwap x η (x + 1) = η x := by simp [bondSwap_def]

@[grind =] theorem bondSwap_of_ne {x z : ℤ} (η : ℤ → α) (hzx : z ≠ x) (hzx1 : z ≠ x + 1) :
    bondSwap x η z = η z := by simp [bondSwap_def, Equiv.swap_apply_of_ne_of_ne hzx hzx1]

/-- Applying `bondSwap x` twice returns the original configuration. -/
@[simp, grind =] theorem bondSwap_bondSwap (x : ℤ) (η : ℤ → α) :
    bondSwap x (bondSwap x η) = η := by ext z; simp [bondSwap_def]

theorem involutive_bondSwap (x : ℤ) : Function.Involutive (bondSwap x (α := α)) :=
  bondSwap_bondSwap x

@[simp] theorem bijective_bondSwap_iff (x : ℤ) (η : ℤ → α) :
    Function.Bijective (bondSwap x η) ↔ Function.Bijective η :=
  (Equiv.swap x (x + 1)).bijective_comp η

/-- Adjacent bond swap preserves bijectivity of a configuration $\eta : \mathbb{Z} \to \alpha$. -/
theorem bijective_bondSwap {x : ℤ} {η : ℤ → α} (hη : Function.Bijective η) :
    Function.Bijective (bondSwap x η) := (bijective_bondSwap_iff x η).mpr hη

@[simp, grind =] theorem range_bondSwap (x : ℤ) (η : ℤ → α) :
    Set.range (bondSwap x η) = Set.range η := by
  ext a; constructor
  · rintro ⟨z, rfl⟩; exact ⟨Equiv.swap x (x + 1) z, rfl⟩
  · rintro ⟨z, rfl⟩; exact ⟨Equiv.swap x (x + 1) z, by simp [bondSwap_def]⟩

/-- Post-composition commutes with `bondSwap`. -/
@[simp, grind =] theorem comp_bondSwap (f : α → β) (x : ℤ) (η : ℤ → α) :
    f ∘ bondSwap x η = bondSwap x (f ∘ η) := by rfl

/-- Non-overlapping bonds ($x + 1 < y$) define commuting swap operators. -/
theorem bondSwap_comm {x y : ℤ} (hxy : x + 1 < y) (η : ℤ → α) :
    bondSwap x (bondSwap y η) = bondSwap y (bondSwap x η) := by
  ext z
  rcases eq_or_ne z x with rfl | hzx
  · rw [bondSwap_self, bondSwap_of_ne _ (by omega) (by omega),
      bondSwap_of_ne _ (by omega) (by omega), bondSwap_self]
  · rcases eq_or_ne z (x + 1) with rfl | hzx1
    · rw [bondSwap_add_one, bondSwap_of_ne _ (by omega) (by omega),
        bondSwap_of_ne _ (by omega) (by omega), bondSwap_add_one]
    · rcases eq_or_ne z y with rfl | hzy
      · rw [bondSwap_of_ne _ hzx hzx1, bondSwap_self, bondSwap_self,
          bondSwap_of_ne _ (by omega) (by omega)]
      · rcases eq_or_ne z (y + 1) with rfl | hzy1
        · rw [bondSwap_of_ne _ hzx hzx1, bondSwap_add_one, bondSwap_add_one,
            bondSwap_of_ne _ (by omega) (by omega)]
        · rw [bondSwap_of_ne _ hzx hzx1, bondSwap_of_ne _ hzy hzy1,
            bondSwap_of_ne _ hzy hzy1, bondSwap_of_ne _ hzx hzx1]

/-- Bond swaps at distance $|x - y| \ge 2$ commute. -/
theorem bondSwap_comm_of_abs_sub_ge_two {x y : ℤ} (hxy : 2 ≤ |x - y|) (η : ℤ → α) :
    bondSwap x (bondSwap y η) = bondSwap y (bondSwap x η) := by
  rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
  · exact (bondSwap_comm (by omega) η).symm
  · exact bondSwap_comm (by omega) η

/-- Spatial shift equivariance of `bondSwap`. -/
theorem bondSwap_shift (x c : ℤ) (η : ℤ → α) :
    bondSwap (x + c) (fun z ↦ η (z - c)) = fun z ↦ bondSwap x η (z - c) := by
  ext z
  have h1 : x + c + 1 - c = x + 1 := by omega
  rcases eq_or_ne z (x + c) with rfl | hzx
  · simp [h1]
  · rcases eq_or_ne z (x + c + 1) with rfl | hzx1
    · simp [h1]
    · rw [bondSwap_of_ne _ hzx hzx1, bondSwap_of_ne _ (by omega) (by omega)]

end BondSwap

/-! ### Descending and ascending $0$-Hecke step and word operators -/

section HeckeOperators
variable {α : Type*} [LinearOrder α]

/-- Single-bond descending $0$-Hecke (colored exclusion) sorting operator: swaps across
$(x, x + 1)$ strictly when $\eta(x + 1) < \eta(x)$, placing the smaller label at $x$. -/
def heckeDescStep (x : ℤ) (η : ℤ → α) : ℤ → α :=
  if η (x + 1) < η x then bondSwap x η else η

theorem heckeDescStep_def (x : ℤ) (η : ℤ → α) :
    heckeDescStep x η = if η (x + 1) < η x then bondSwap x η else η := by rfl

theorem heckeDescStep_apply (x : ℤ) (η : ℤ → α) (z : ℤ) :
    heckeDescStep x η z = if η (x + 1) < η x then bondSwap x η z else η z := by
  rw [heckeDescStep_def]; split_ifs <;> rfl

theorem heckeDescStep_of_lt {x : ℤ} {η : ℤ → α} (h : η (x + 1) < η x) :
    heckeDescStep x η = bondSwap x η := by
  rw [heckeDescStep_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

theorem heckeDescStep_of_le {x : ℤ} {η : ℤ → α} (h : η x ≤ η (x + 1)) :
    heckeDescStep x η = η := by
  rw [heckeDescStep_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge h)]

@[simp, grind =] theorem heckeDescStep_self (x : ℤ) (η : ℤ → α) :
    heckeDescStep x η x = min (η x) (η (x + 1)) := by
  rw [heckeDescStep_apply]; split_ifs with h
  · rw [bondSwap_self, min_eq_right (le_of_lt h)]
  · rw [min_eq_left (not_lt.mp h)]

@[simp, grind =] theorem heckeDescStep_add_one (x : ℤ) (η : ℤ → α) :
    heckeDescStep x η (x + 1) = max (η x) (η (x + 1)) := by
  rw [heckeDescStep_apply]; split_ifs with h
  · rw [bondSwap_add_one, max_eq_left (le_of_lt h)]
  · rw [max_eq_right (not_lt.mp h)]

@[grind =] theorem heckeDescStep_of_ne {x z : ℤ} (η : ℤ → α) (hzx : z ≠ x) (hzx1 : z ≠ x + 1) :
    heckeDescStep x η z = η z := by
  rw [heckeDescStep_apply]; split_ifs
  · exact bondSwap_of_ne η hzx hzx1
  · rfl

theorem heckeDescStep_self_le_add_one (x : ℤ) (η : ℤ → α) :
    heckeDescStep x η x ≤ heckeDescStep x η (x + 1) := by simp

/-- Descending $0$-Hecke step idempotence: $T_x^2 = T_x$. -/
@[simp, grind =] theorem heckeDescStep_idem (x : ℤ) (η : ℤ → α) :
    heckeDescStep x (heckeDescStep x η) = heckeDescStep x η :=
  heckeDescStep_of_le (heckeDescStep_self_le_add_one x η)

/-- Single-bond ascending $0$-Hecke sorting operator: swaps across $(x, x + 1)$ strictly when
$\tau(x) < \tau(x + 1)$, placing the larger label at $x$. -/
def heckeAscStep (x : ℤ) (τ : ℤ → α) : ℤ → α :=
  if τ x < τ (x + 1) then bondSwap x τ else τ

theorem heckeAscStep_def (x : ℤ) (τ : ℤ → α) :
    heckeAscStep x τ = if τ x < τ (x + 1) then bondSwap x τ else τ := by rfl

theorem heckeAscStep_apply (x : ℤ) (τ : ℤ → α) (z : ℤ) :
    heckeAscStep x τ z = if τ x < τ (x + 1) then bondSwap x τ z else τ z := by
  rw [heckeAscStep_def]; split_ifs <;> rfl

theorem heckeAscStep_of_lt {x : ℤ} {τ : ℤ → α} (h : τ x < τ (x + 1)) :
    heckeAscStep x τ = bondSwap x τ := by
  rw [heckeAscStep_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

theorem heckeAscStep_of_le {x : ℤ} {τ : ℤ → α} (h : τ (x + 1) ≤ τ x) :
    heckeAscStep x τ = τ := by
  rw [heckeAscStep_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge h)]

@[simp, grind =] theorem heckeAscStep_self (x : ℤ) (τ : ℤ → α) :
    heckeAscStep x τ x = max (τ x) (τ (x + 1)) := by
  rw [heckeAscStep_apply]; split_ifs with h
  · rw [bondSwap_self, max_eq_right (le_of_lt h)]
  · rw [max_eq_left (not_lt.mp h)]

@[simp, grind =] theorem heckeAscStep_add_one (x : ℤ) (τ : ℤ → α) :
    heckeAscStep x τ (x + 1) = min (τ x) (τ (x + 1)) := by
  rw [heckeAscStep_apply]; split_ifs with h
  · rw [bondSwap_add_one, min_eq_left (le_of_lt h)]
  · rw [min_eq_right (not_lt.mp h)]

@[grind =] theorem heckeAscStep_of_ne {x z : ℤ} (τ : ℤ → α) (hzx : z ≠ x) (hzx1 : z ≠ x + 1) :
    heckeAscStep x τ z = τ z := by
  rw [heckeAscStep_apply]; split_ifs
  · exact bondSwap_of_ne τ hzx hzx1
  · rfl

theorem heckeAscStep_add_one_le_self (x : ℤ) (τ : ℤ → α) :
    heckeAscStep x τ (x + 1) ≤ heckeAscStep x τ x := by simp

/-- Ascending $0$-Hecke step idempotence: $\widetilde{T}_x^2 = \widetilde{T}_x$. -/
@[simp, grind =] theorem heckeAscStep_idem (x : ℤ) (τ : ℤ → α) :
    heckeAscStep x (heckeAscStep x τ) = heckeAscStep x τ :=
  heckeAscStep_of_le (heckeAscStep_add_one_le_self x τ)

/-- Descending $0$-Hecke sorting operator along a finite sequence of bonds $w \in
\mathrm{List}\,\mathbb{Z}$, applied left-to-right. -/
def heckeWordDesc (w : List ℤ) (η : ℤ → α) : ℤ → α :=
  w.foldl (fun acc x ↦ heckeDescStep x acc) η

theorem heckeWordDesc_def (w : List ℤ) (η : ℤ → α) :
    heckeWordDesc w η = w.foldl (fun acc x ↦ heckeDescStep x acc) η := by rfl

@[simp, grind =] theorem heckeWordDesc_nil (η : ℤ → α) : heckeWordDesc [] η = η := by rfl

@[simp, grind =] theorem heckeWordDesc_cons (x : ℤ) (w : List ℤ) (η : ℤ → α) :
    heckeWordDesc (x :: w) η = heckeWordDesc w (heckeDescStep x η) := by rfl

@[simp, grind =] theorem heckeWordDesc_append (w₁ w₂ : List ℤ) (η : ℤ → α) :
    heckeWordDesc (w₁ ++ w₂) η = heckeWordDesc w₂ (heckeWordDesc w₁ η) := by
  simp [heckeWordDesc_def]

theorem heckeWordDesc_singleton (x : ℤ) (η : ℤ → α) :
    heckeWordDesc [x] η = heckeDescStep x η := by rfl

theorem heckeWordDesc_concat (w : List ℤ) (x : ℤ) (η : ℤ → α) :
    heckeWordDesc (w ++ [x]) η = heckeDescStep x (heckeWordDesc w η) := by simp

/-- Ascending $0$-Hecke sorting operator along a finite sequence of bonds $w \in
\mathrm{List}\,\mathbb{Z}$, applied left-to-right. -/
def heckeWordAsc (w : List ℤ) (τ : ℤ → α) : ℤ → α :=
  w.foldl (fun acc x ↦ heckeAscStep x acc) τ

theorem heckeWordAsc_def (w : List ℤ) (τ : ℤ → α) :
    heckeWordAsc w τ = w.foldl (fun acc x ↦ heckeAscStep x acc) τ := by rfl

@[simp, grind =] theorem heckeWordAsc_nil (τ : ℤ → α) : heckeWordAsc [] τ = τ := by rfl

@[simp, grind =] theorem heckeWordAsc_cons (x : ℤ) (w : List ℤ) (τ : ℤ → α) :
    heckeWordAsc (x :: w) τ = heckeWordAsc w (heckeAscStep x τ) := by rfl

@[simp, grind =] theorem heckeWordAsc_append (w₁ w₂ : List ℤ) (τ : ℤ → α) :
    heckeWordAsc (w₁ ++ w₂) τ = heckeWordAsc w₂ (heckeWordAsc w₁ τ) := by
  simp [heckeWordAsc_def]

theorem heckeWordAsc_singleton (x : ℤ) (τ : ℤ → α) :
    heckeWordAsc [x] τ = heckeAscStep x τ := by rfl

theorem heckeWordAsc_concat (w : List ℤ) (x : ℤ) (τ : ℤ → α) :
    heckeWordAsc (w ++ [x]) τ = heckeAscStep x (heckeWordAsc w τ) := by simp

/-! ### Commutation, bijectivity, range, order equivariance, and shift equivariance -/

/-- Far-commutation of descending $0$-Hecke steps for $x + 1 < y$. -/
theorem heckeDescStep_comm {x y : ℤ} (hxy : x + 1 < y) (η : ℤ → α) :
    heckeDescStep x (heckeDescStep y η) = heckeDescStep y (heckeDescStep x η) := by
  have hyx : heckeDescStep y η x = η x := heckeDescStep_of_ne η (by omega) (by omega)
  have hyx1 : heckeDescStep y η (x + 1) = η (x + 1) :=
    heckeDescStep_of_ne η (by omega) (by omega)
  have hxy0 : heckeDescStep x η y = η y := heckeDescStep_of_ne η (by omega) (by omega)
  have hxy1 : heckeDescStep x η (y + 1) = η (y + 1) :=
    heckeDescStep_of_ne η (by omega) (by omega)
  rw [heckeDescStep_def, hyx, hyx1, heckeDescStep_def y (heckeDescStep x η), hxy0, hxy1]
  by_cases hx : η (x + 1) < η x <;> by_cases hy : η (y + 1) < η y <;>
    simp [heckeDescStep_def, hx, hy, bondSwap_comm hxy]

/-- Descending $0$-Hecke steps at bond distance $|x - y| \ge 2$ commute. -/
theorem heckeDescStep_comm_of_abs_sub_ge_two {x y : ℤ} (hxy : 2 ≤ |x - y|) (η : ℤ → α) :
    heckeDescStep x (heckeDescStep y η) = heckeDescStep y (heckeDescStep x η) := by
  rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
  · exact (heckeDescStep_comm (by omega) η).symm
  · exact heckeDescStep_comm (by omega) η

@[simp] theorem bijective_heckeDescStep_iff (x : ℤ) (η : ℤ → α) :
    Function.Bijective (heckeDescStep x η) ↔ Function.Bijective η := by
  rw [heckeDescStep_def]; split_ifs <;> simp

/-- Descending $0$-Hecke steps preserve bijectivity. -/
theorem bijective_heckeDescStep {x : ℤ} {η : ℤ → α} (hη : Function.Bijective η) :
    Function.Bijective (heckeDescStep x η) := (bijective_heckeDescStep_iff x η).mpr hη

@[simp] theorem bijective_heckeAscStep_iff (x : ℤ) (τ : ℤ → α) :
    Function.Bijective (heckeAscStep x τ) ↔ Function.Bijective τ := by
  rw [heckeAscStep_def]; split_ifs <;> simp

/-- Ascending $0$-Hecke steps preserve bijectivity. -/
theorem bijective_heckeAscStep {x : ℤ} {τ : ℤ → α} (hτ : Function.Bijective τ) :
    Function.Bijective (heckeAscStep x τ) := (bijective_heckeAscStep_iff x τ).mpr hτ

@[simp] theorem bijective_heckeWordDesc_iff (w : List ℤ) (η : ℤ → α) :
    Function.Bijective (heckeWordDesc w η) ↔ Function.Bijective η := by
  induction w generalizing η with
  | nil => rfl
  | cons x ws ih => simp [ih]

/-- Descending $0$-Hecke sorting along any finite bond word preserves bijectivity. -/
theorem bijective_heckeWordDesc (w : List ℤ) {η : ℤ → α} (hη : Function.Bijective η) :
    Function.Bijective (heckeWordDesc w η) := (bijective_heckeWordDesc_iff w η).mpr hη

@[simp] theorem bijective_heckeWordAsc_iff (w : List ℤ) (τ : ℤ → α) :
    Function.Bijective (heckeWordAsc w τ) ↔ Function.Bijective τ := by
  induction w generalizing τ with
  | nil => rfl
  | cons x ws ih => simp [ih]

/-- Ascending $0$-Hecke sorting along any finite bond word preserves bijectivity. -/
theorem bijective_heckeWordAsc (w : List ℤ) {τ : ℤ → α} (hτ : Function.Bijective τ) :
    Function.Bijective (heckeWordAsc w τ) := (bijective_heckeWordAsc_iff w τ).mpr hτ

@[simp, grind =] theorem range_heckeDescStep (x : ℤ) (η : ℤ → α) :
    Set.range (heckeDescStep x η) = Set.range η := by
  rw [heckeDescStep_def]; split_ifs <;> simp

@[simp, grind =] theorem range_heckeAscStep (x : ℤ) (τ : ℤ → α) :
    Set.range (heckeAscStep x τ) = Set.range τ := by
  rw [heckeAscStep_def]; split_ifs <;> simp

/-- Descending $0$-Hecke sorting along any finite bond word preserves the range of labels. -/
@[simp, grind =] theorem range_heckeWordDesc (w : List ℤ) (η : ℤ → α) :
    Set.range (heckeWordDesc w η) = Set.range η := by
  induction w generalizing η with
  | nil => rfl
  | cons x ws ih => simp [ih]

/-- Ascending $0$-Hecke sorting along any finite bond word preserves the range of labels. -/
@[simp, grind =] theorem range_heckeWordAsc (w : List ℤ) (τ : ℤ → α) :
    Set.range (heckeWordAsc w τ) = Set.range τ := by
  induction w generalizing τ with
  | nil => rfl
  | cons x ws ih => simp [ih]

section OrderEquivariance
variable {β : Type*} [LinearOrder β]

/-- Post-composition with a strictly antitone map intertwines `heckeDescStep` with
`heckeAscStep`. -/
theorem comp_heckeDescStep_of_strictAnti {f : α → β} (hf : StrictAnti f) (x : ℤ) (η : ℤ → α) :
    f ∘ heckeDescStep x η = heckeAscStep x (f ∘ η) := by
  rw [heckeDescStep_def, heckeAscStep_def]; simp only [Function.comp_apply, hf.lt_iff_gt]
  split_ifs <;> simp

/-- Post-composition with a strictly antitone map intertwines `heckeAscStep` with
`heckeDescStep`. -/
theorem comp_heckeAscStep_of_strictAnti {f : α → β} (hf : StrictAnti f) (x : ℤ) (τ : ℤ → α) :
    f ∘ heckeAscStep x τ = heckeDescStep x (f ∘ τ) := by
  rw [heckeAscStep_def, heckeDescStep_def]; simp only [Function.comp_apply, hf.lt_iff_gt]
  split_ifs <;> simp

/-- Post-composition with a strictly antitone map intertwines `heckeWordDesc` with
`heckeWordAsc`. -/
theorem comp_heckeWordDesc_of_strictAnti {f : α → β} (hf : StrictAnti f) (w : List ℤ)
    (η : ℤ → α) : f ∘ heckeWordDesc w η = heckeWordAsc w (f ∘ η) := by
  induction w generalizing η with
  | nil => rfl
  | cons x ws ih =>
    rw [heckeWordDesc_cons, heckeWordAsc_cons, ih, comp_heckeDescStep_of_strictAnti hf]

/-- Post-composition with a strictly antitone map intertwines `heckeWordAsc` with
`heckeWordDesc`. -/
theorem comp_heckeWordAsc_of_strictAnti {f : α → β} (hf : StrictAnti f) (w : List ℤ)
    (τ : ℤ → α) : f ∘ heckeWordAsc w τ = heckeWordDesc w (f ∘ τ) := by
  induction w generalizing τ with
  | nil => rfl
  | cons x ws ih =>
    rw [heckeWordAsc_cons, heckeWordDesc_cons, ih, comp_heckeAscStep_of_strictAnti hf]

/-- Post-composition with a strictly monotone map commutes with `heckeDescStep`. -/
theorem comp_heckeDescStep_of_strictMono {f : α → β} (hf : StrictMono f) (x : ℤ) (η : ℤ → α) :
    f ∘ heckeDescStep x η = heckeDescStep x (f ∘ η) := by
  rw [heckeDescStep_def, heckeDescStep_def]; simp only [Function.comp_apply, hf.lt_iff_lt]
  split_ifs <;> simp

/-- Post-composition with a strictly monotone map commutes with `heckeAscStep`. -/
theorem comp_heckeAscStep_of_strictMono {f : α → β} (hf : StrictMono f) (x : ℤ) (τ : ℤ → α) :
    f ∘ heckeAscStep x τ = heckeAscStep x (f ∘ τ) := by
  rw [heckeAscStep_def, heckeAscStep_def]; simp only [Function.comp_apply, hf.lt_iff_lt]
  split_ifs <;> simp

/-- Post-composition with a strictly monotone map commutes with `heckeWordDesc`. -/
theorem comp_heckeWordDesc_of_strictMono {f : α → β} (hf : StrictMono f) (w : List ℤ)
    (η : ℤ → α) : f ∘ heckeWordDesc w η = heckeWordDesc w (f ∘ η) := by
  induction w generalizing η with
  | nil => rfl
  | cons x ws ih =>
    rw [heckeWordDesc_cons, heckeWordDesc_cons, ih, comp_heckeDescStep_of_strictMono hf]

/-- Post-composition with a strictly monotone map commutes with `heckeWordAsc`. -/
theorem comp_heckeWordAsc_of_strictMono {f : α → β} (hf : StrictMono f) (w : List ℤ)
    (τ : ℤ → α) : f ∘ heckeWordAsc w τ = heckeWordAsc w (f ∘ τ) := by
  induction w generalizing τ with
  | nil => rfl
  | cons x ws ih =>
    rw [heckeWordAsc_cons, heckeWordAsc_cons, ih, comp_heckeAscStep_of_strictMono hf]

end OrderEquivariance

private lemma toDual_comp_heckeAscStep (x : ℤ) (τ : ℤ → α) :
    OrderDual.toDual ∘ heckeAscStep x τ = heckeDescStep x (OrderDual.toDual ∘ τ) :=
  comp_heckeAscStep_of_strictAnti (fun _ _ h ↦ h) x τ

private lemma toDual_comp_heckeWordAsc (w : List ℤ) (τ : ℤ → α) :
    OrderDual.toDual ∘ heckeWordAsc w τ = heckeWordDesc w (OrderDual.toDual ∘ τ) :=
  comp_heckeWordAsc_of_strictAnti (fun _ _ h ↦ h) w τ

/-- Far-commutation of ascending $0$-Hecke steps for $x + 1 < y$. -/
theorem heckeAscStep_comm {x y : ℤ} (hxy : x + 1 < y) (τ : ℤ → α) :
    heckeAscStep x (heckeAscStep y τ) = heckeAscStep y (heckeAscStep x τ) := by
  have h := heckeDescStep_comm hxy (OrderDual.toDual ∘ τ)
  simp only [← toDual_comp_heckeAscStep] at h
  ext z
  exact OrderDual.toDual.injective (congrFun h z)

/-- Ascending $0$-Hecke steps at bond distance $|x - y| \ge 2$ commute. -/
theorem heckeAscStep_comm_of_abs_sub_ge_two {x y : ℤ} (hxy : 2 ≤ |x - y|) (τ : ℤ → α) :
    heckeAscStep x (heckeAscStep y τ) = heckeAscStep y (heckeAscStep x τ) := by
  rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
  · exact (heckeAscStep_comm (by omega) τ).symm
  · exact heckeAscStep_comm (by omega) τ

/-- Spatial shift equivariance of `heckeDescStep`. -/
theorem heckeDescStep_shift (x c : ℤ) (η : ℤ → α) :
    heckeDescStep (x + c) (fun z ↦ η (z - c)) = fun z ↦ heckeDescStep x η (z - c) := by
  have h1 : x + c + 1 - c = x + 1 := by omega
  rw [heckeDescStep_def, heckeDescStep_def]; simp only [h1, add_sub_cancel_right]
  split_ifs
  · exact bondSwap_shift x c η
  · rfl

/-- Spatial shift equivariance of `heckeAscStep`. -/
theorem heckeAscStep_shift (x c : ℤ) (τ : ℤ → α) :
    heckeAscStep (x + c) (fun z ↦ τ (z - c)) = fun z ↦ heckeAscStep x τ (z - c) := by
  have h1 : x + c + 1 - c = x + 1 := by omega
  rw [heckeAscStep_def, heckeAscStep_def]; simp only [h1, add_sub_cancel_right]
  split_ifs
  · exact bondSwap_shift x c τ
  · rfl

/-- Spatial shift equivariance of `heckeWordDesc`. -/
theorem heckeWordDesc_map_add (w : List ℤ) (c : ℤ) (η : ℤ → α) :
    heckeWordDesc (w.map (· + c)) (fun z ↦ η (z - c)) = fun z ↦ heckeWordDesc w η (z - c) := by
  induction w generalizing η with
  | nil => rfl
  | cons x ws ih => simp [heckeDescStep_shift, ih]

/-- Pointwise spatial shift equivariance of `heckeWordDesc`: shifting every bond in $w$ by $c$
and shifting the initial configuration by $c$ shifts the sorted configuration by $c$. -/
theorem heckeWordDesc_map_add_apply (w : List ℤ) (c : ℤ) (η : ℤ → α) (y : ℤ) :
    heckeWordDesc (w.map (· + c)) (fun z ↦ η (z - c)) (y + c) = heckeWordDesc w η y := by
  simp only [heckeWordDesc_map_add, add_sub_cancel_right]

/-- Spatial shift equivariance of `heckeWordAsc`. -/
theorem heckeWordAsc_map_add (w : List ℤ) (c : ℤ) (τ : ℤ → α) :
    heckeWordAsc (w.map (· + c)) (fun z ↦ τ (z - c)) = fun z ↦ heckeWordAsc w τ (z - c) := by
  induction w generalizing τ with
  | nil => rfl
  | cons x ws ih => simp [heckeAscStep_shift, ih]

/-- Pointwise spatial shift equivariance of `heckeWordAsc`. -/
theorem heckeWordAsc_map_add_apply (w : List ℤ) (c : ℤ) (τ : ℤ → α) (y : ℤ) :
    heckeWordAsc (w.map (· + c)) (fun z ↦ τ (z - c)) (y + c) = heckeWordAsc w τ y := by
  simp only [heckeWordAsc_map_add, add_sub_cancel_right]

/-! ### Silent-bond half-line and interval localization -/

private lemma heckeDescStep_eq_on_Iic {x b : ℤ} {η₁ η₂ : ℤ → α} (hxb : x ≠ b)
    (hη : ∀ y ∈ Set.Iic b, η₁ y = η₂ y) {z : ℤ} (hz : z ∈ Set.Iic b) :
    heckeDescStep x η₁ z = heckeDescStep x η₂ z := by
  simp only [Set.mem_Iic] at hz
  by_cases hlt : x < b
  · have hx : x ∈ Set.Iic b := Set.mem_Iic.mpr (by omega)
    have hx1 : x + 1 ∈ Set.Iic b := Set.mem_Iic.mpr (by omega)
    rw [heckeDescStep_apply, heckeDescStep_apply, hη x hx, hη (x + 1) hx1]
    split_ifs
    · by_cases hzx : z = x
      · rw [hzx, bondSwap_self, bondSwap_self, hη (x + 1) hx1]
      · by_cases hzx1 : z = x + 1
        · rw [hzx1, bondSwap_add_one, bondSwap_add_one, hη x hx]
        · rw [bondSwap_of_ne _ hzx hzx1, bondSwap_of_ne _ hzx hzx1, hη z hz]
    · exact hη z hz
  · rw [heckeDescStep_of_ne _ (by omega) (by omega),
      heckeDescStep_of_ne _ (by omega) (by omega), hη z hz]

/-- Left half-line silent-bond locality: if bond $b$ never fires in $w$, then on $(-\infty, b]$
the evolution depends only on initial values in $(-\infty, b]$. -/
theorem heckeWordDesc_eq_on_Iic {w : List ℤ} {b : ℤ} {η₁ η₂ : ℤ → α} (hb : b ∉ w)
    (hη : ∀ y ∈ Set.Iic b, η₁ y = η₂ y) {z : ℤ} (hz : z ∈ Set.Iic b) :
    heckeWordDesc w η₁ z = heckeWordDesc w η₂ z := by
  induction w generalizing η₁ η₂ with
  | nil => exact hη z hz
  | cons x ws ih =>
    rw [List.mem_cons, not_or] at hb
    exact ih (η₁ := heckeDescStep x η₁) (η₂ := heckeDescStep x η₂) hb.2
      (fun y hy ↦ heckeDescStep_eq_on_Iic (Ne.symm hb.1) hη hy)

/-- Left half-line silent-bond word filtering: if $b \notin w$, then on $(-\infty, b]$ only bonds
$x < b$ affect `heckeWordDesc w`. -/
theorem heckeWordDesc_filter_lt_of_mem_Iic {w : List ℤ} {b : ℤ} (hb : b ∉ w) (η : ℤ → α)
    {z : ℤ} (hz : z ∈ Set.Iic b) :
    heckeWordDesc w η z = heckeWordDesc (w.filter fun x ↦ decide (x < b)) η z := by
  induction w generalizing η with
  | nil => rfl
  | cons x ws ih =>
    rw [List.mem_cons, not_or] at hb
    rw [List.filter_cons, heckeWordDesc_cons]
    by_cases hlt : x < b
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte, heckeWordDesc_cons]
      exact ih hb.2 (heckeDescStep x η)
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte]
      rw [← ih hb.2 η]
      refine heckeWordDesc_eq_on_Iic hb.2 (fun y hy ↦ ?_) hz
      have hyb : y ≤ b := hy
      exact heckeDescStep_of_ne η (by omega) (by omega)

private lemma heckeDescStep_eq_on_Ioi {x b : ℤ} {η₁ η₂ : ℤ → α} (hxb : x ≠ b)
    (hη : ∀ y ∈ Set.Ioi b, η₁ y = η₂ y) {z : ℤ} (hz : z ∈ Set.Ioi b) :
    heckeDescStep x η₁ z = heckeDescStep x η₂ z := by
  simp only [Set.mem_Ioi] at hz
  by_cases hgt : b < x
  · have hx : x ∈ Set.Ioi b := Set.mem_Ioi.mpr hgt
    have hx1 : x + 1 ∈ Set.Ioi b := Set.mem_Ioi.mpr (by omega)
    rw [heckeDescStep_apply, heckeDescStep_apply, hη x hx, hη (x + 1) hx1]
    split_ifs
    · by_cases hzx : z = x
      · rw [hzx, bondSwap_self, bondSwap_self, hη (x + 1) hx1]
      · by_cases hzx1 : z = x + 1
        · rw [hzx1, bondSwap_add_one, bondSwap_add_one, hη x hx]
        · rw [bondSwap_of_ne _ hzx hzx1, bondSwap_of_ne _ hzx hzx1, hη z hz]
    · exact hη z hz
  · rw [heckeDescStep_of_ne _ (by omega) (by omega),
      heckeDescStep_of_ne _ (by omega) (by omega), hη z hz]

/-- Right half-line silent-bond locality: if bond $b$ never fires in $w$, then on $(b, \infty)$
the evolution depends only on initial values in $(b, \infty)$. -/
theorem heckeWordDesc_eq_on_Ioi {w : List ℤ} {b : ℤ} {η₁ η₂ : ℤ → α} (hb : b ∉ w)
    (hη : ∀ y ∈ Set.Ioi b, η₁ y = η₂ y) {z : ℤ} (hz : z ∈ Set.Ioi b) :
    heckeWordDesc w η₁ z = heckeWordDesc w η₂ z := by
  induction w generalizing η₁ η₂ with
  | nil => exact hη z hz
  | cons x ws ih =>
    rw [List.mem_cons, not_or] at hb
    exact ih (η₁ := heckeDescStep x η₁) (η₂ := heckeDescStep x η₂) hb.2
      (fun y hy ↦ heckeDescStep_eq_on_Ioi (Ne.symm hb.1) hη hy)

/-- Right half-line silent-bond word filtering: if $b \notin w$, then on $(b, \infty)$ only bonds
$b < x$ affect `heckeWordDesc w`. -/
theorem heckeWordDesc_filter_gt_of_mem_Ioi {w : List ℤ} {b : ℤ} (hb : b ∉ w) (η : ℤ → α)
    {z : ℤ} (hz : z ∈ Set.Ioi b) :
    heckeWordDesc w η z = heckeWordDesc (w.filter fun x ↦ decide (b < x)) η z := by
  induction w generalizing η with
  | nil => rfl
  | cons x ws ih =>
    rw [List.mem_cons, not_or] at hb
    rw [List.filter_cons, heckeWordDesc_cons]
    by_cases hgt : b < x
    · simp only [decide_eq_true_eq, hgt, ↓reduceIte, heckeWordDesc_cons]
      exact ih hb.2 (heckeDescStep x η)
    · simp only [decide_eq_true_eq, hgt, ↓reduceIte]
      rw [← ih hb.2 η]
      refine heckeWordDesc_eq_on_Ioi hb.2 (fun y hy ↦ ?_) hz
      have hyb : b < y := hy
      exact heckeDescStep_of_ne η (by omega) (by omega)

private lemma heckeDescStep_eq_on_Ioc {x bL bR : ℤ} {η₁ η₂ : ℤ → α} (hL : x ≠ bL)
    (hR : x ≠ bR) (hη : ∀ y ∈ Set.Ioc bL bR, η₁ y = η₂ y) {z : ℤ} (hz : z ∈ Set.Ioc bL bR) :
    heckeDescStep x η₁ z = heckeDescStep x η₂ z := by
  obtain ⟨hzL, hzR⟩ := Set.mem_Ioc.mp hz
  by_cases hin : bL < x ∧ x < bR
  · have hx : x ∈ Set.Ioc bL bR := ⟨hin.1, by omega⟩
    have hx1 : x + 1 ∈ Set.Ioc bL bR := ⟨by omega, by omega⟩
    rw [heckeDescStep_apply, heckeDescStep_apply, hη x hx, hη (x + 1) hx1]
    split_ifs
    · by_cases hzx : z = x
      · rw [hzx, bondSwap_self, bondSwap_self, hη (x + 1) hx1]
      · by_cases hzx1 : z = x + 1
        · rw [hzx1, bondSwap_add_one, bondSwap_add_one, hη x hx]
        · rw [bondSwap_of_ne _ hzx hzx1, bondSwap_of_ne _ hzx hzx1, hη z ⟨hzL, hzR⟩]
    · exact hη z ⟨hzL, hzR⟩
  · rw [heckeDescStep_of_ne _ (by omega) (by omega),
      heckeDescStep_of_ne _ (by omega) (by omega), hη z ⟨hzL, hzR⟩]

/-- Silent-bond interval locality in initial conditions for `heckeWordDesc`: if neither $b_L$ nor
$b_R$ appears in $w$, then on $(b_L, b_R] \cap \mathbb{Z}$ the sorted configuration depends only on
initial values in $(b_L, b_R] \cap \mathbb{Z}$. -/
theorem heckeWordDesc_eq_on_Ioc {w : List ℤ} {bL bR : ℤ} {η₁ η₂ : ℤ → α} (hbL : bL ∉ w)
    (hbR : bR ∉ w) (hη : ∀ y ∈ Set.Ioc bL bR, η₁ y = η₂ y) {z : ℤ} (hz : z ∈ Set.Ioc bL bR) :
    heckeWordDesc w η₁ z = heckeWordDesc w η₂ z := by
  induction w generalizing η₁ η₂ with
  | nil => exact hη z hz
  | cons x ws ih =>
    rw [List.mem_cons, not_or] at hbL hbR
    exact ih (η₁ := heckeDescStep x η₁) (η₂ := heckeDescStep x η₂) hbL.2 hbR.2
      (fun y hy ↦ heckeDescStep_eq_on_Ioc (Ne.symm hbL.1) (Ne.symm hbR.1) hη hy)

/-- Silent-bond interval word localization for `heckeWordDesc`: if $b_L \notin w$ and
$b_R \notin w$, then on $(b_L, b_R] \cap \mathbb{Z}$ running $w$ agrees with running the filtered
subword of bonds strictly inside $(b_L, b_R)$. -/
theorem heckeWordDesc_filter_Ioo_of_mem_Ioc {w : List ℤ} {bL bR : ℤ} (hbL : bL ∉ w)
    (hbR : bR ∉ w) (η : ℤ → α) {z : ℤ} (hz : z ∈ Set.Ioc bL bR) :
    heckeWordDesc w η z = heckeWordDesc (w.filter fun x ↦ decide (bL < x ∧ x < bR)) η z := by
  induction w generalizing η with
  | nil => rfl
  | cons x ws ih =>
    rw [List.mem_cons, not_or] at hbL hbR
    rw [List.filter_cons, heckeWordDesc_cons]
    by_cases hin : bL < x ∧ x < bR
    · simp only [decide_eq_true_eq, hin.1, hin.2, and_self, ↓reduceIte, heckeWordDesc_cons]
      exact ih hbL.2 hbR.2 (heckeDescStep x η)
    · simp only [decide_eq_true_eq, hin, ↓reduceIte]
      rw [← ih hbL.2 hbR.2 η]
      refine heckeWordDesc_eq_on_Ioc hbL.2 hbR.2 (fun y hy ↦ ?_) hz
      obtain ⟨hyL, hyR⟩ := Set.mem_Ioc.mp hy
      exact heckeDescStep_of_ne η (by omega) (by omega)

/-- Silent-bond interval locality in initial conditions for `heckeWordAsc`. -/
theorem heckeWordAsc_eq_on_Ioc {w : List ℤ} {bL bR : ℤ} {τ₁ τ₂ : ℤ → α} (hbL : bL ∉ w)
    (hbR : bR ∉ w) (hτ : ∀ y ∈ Set.Ioc bL bR, τ₁ y = τ₂ y) {z : ℤ} (hz : z ∈ Set.Ioc bL bR) :
    heckeWordAsc w τ₁ z = heckeWordAsc w τ₂ z := by
  have h := heckeWordDesc_eq_on_Ioc (η₁ := OrderDual.toDual ∘ τ₁) (η₂ := OrderDual.toDual ∘ τ₂)
    hbL hbR (fun y hy ↦ congrArg OrderDual.toDual (hτ y hy)) hz
  simpa only [← toDual_comp_heckeWordAsc, Function.comp_apply, OrderDual.toDual.injective.eq_iff]
    using h

/-- Silent-bond interval word localization for `heckeWordAsc`. -/
theorem heckeWordAsc_filter_Ioo_of_mem_Ioc {w : List ℤ} {bL bR : ℤ} (hbL : bL ∉ w)
    (hbR : bR ∉ w) (τ : ℤ → α) {z : ℤ} (hz : z ∈ Set.Ioc bL bR) :
    heckeWordAsc w τ z = heckeWordAsc (w.filter fun x ↦ decide (bL < x ∧ x < bR)) τ z := by
  have h := heckeWordDesc_filter_Ioo_of_mem_Ioc hbL hbR (OrderDual.toDual ∘ τ) hz
  simpa only [← toDual_comp_heckeWordAsc, Function.comp_apply, OrderDual.toDual.injective.eq_iff]
    using h

end HeckeOperators

section NegEquivariance
variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

private lemma strictAnti_neg_ord : StrictAnti (fun a : α ↦ -a) := fun _ _ h ↦ neg_lt_neg h

/-- Negating values converts a descending $0$-Hecke step into an ascending step on negated
values. -/
theorem neg_heckeDescStep (x : ℤ) (η : ℤ → α) (z : ℤ) :
    -(heckeDescStep x η z) = heckeAscStep x (fun y ↦ -η y) z :=
  congrFun (comp_heckeDescStep_of_strictAnti strictAnti_neg_ord x η) z

/-- Negating values converts `heckeWordDesc` into `heckeWordAsc` on negated initial values. -/
theorem neg_heckeWordDesc (w : List ℤ) (η : ℤ → α) (z : ℤ) :
    -(heckeWordDesc w η z) = heckeWordAsc w (fun y ↦ -η y) z :=
  congrFun (comp_heckeWordDesc_of_strictAnti strictAnti_neg_ord w η) z

/-- Negating values converts `heckeWordAsc` into `heckeWordDesc` on negated initial values. -/
theorem neg_heckeWordAsc (w : List ℤ) (τ : ℤ → α) (z : ℤ) :
    -(heckeWordAsc w τ z) = heckeWordDesc w (fun y ↦ -τ y) z :=
  congrFun (comp_heckeWordAsc_of_strictAnti strictAnti_neg_ord w τ) z

end NegEquivariance

/-! ### $0$-Hecke word-reversal inversion on `Equiv.Perm ℤ` and rainbow configurations -/

section PermWord

/-- Right $0$-Hecke generator on $\mathrm{Perm}(\mathbb{Z})$: post-composes on positions by
$\mathrm{swap}(x, x + 1)$ strictly when $\pi(x) < \pi(x + 1)$. -/
def heckePermRight (π : Equiv.Perm ℤ) (x : ℤ) : Equiv.Perm ℤ :=
  if π x < π (x + 1) then π * Equiv.swap x (x + 1) else π

theorem heckePermRight_def (π : Equiv.Perm ℤ) (x : ℤ) :
    heckePermRight π x = if π x < π (x + 1) then π * Equiv.swap x (x + 1) else π := by rfl

@[simp, grind =] theorem coe_heckePermRight (π : Equiv.Perm ℤ) (x : ℤ) :
    ⇑(heckePermRight π x) = heckeAscStep x ⇑π := by
  ext z; rw [heckePermRight_def, heckeAscStep_apply]; split_ifs <;> rfl

theorem heckePermRight_apply (π : Equiv.Perm ℤ) (x z : ℤ) :
    heckePermRight π x z = heckeAscStep x π z := congrFun (coe_heckePermRight π x) z

private def heckePermLeft (x : ℤ) (π : Equiv.Perm ℤ) : Equiv.Perm ℤ :=
  if π⁻¹ x < π⁻¹ (x + 1) then Equiv.swap x (x + 1) * π else π

private lemma swap_apply_ite (x z : ℤ) :
    Equiv.swap x (x + 1) z = if z = x then x + 1 else if z = x + 1 then x else z := by
  rcases eq_or_ne z x with rfl | h1
  · simp
  · rcases eq_or_ne z (x + 1) with rfl | h2
    · simp [h1]
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma swap_lt_swap_iff {x c d : ℤ}
    (h1 : ¬ (c = x ∧ d = x + 1)) (h2 : ¬ (c = x + 1 ∧ d = x)) :
    Equiv.swap x (x + 1) c < Equiv.swap x (x + 1) d ↔ c < d := by
  rw [swap_apply_ite x c, swap_apply_ite x d]; split_ifs <;> omega

private lemma heckePermLeft_heckePermRight (x y : ℤ) (π : Equiv.Perm ℤ) :
    heckePermRight (heckePermLeft x π) y = heckePermLeft x (heckePermRight π y) := by
  by_cases h1 : π y = x ∧ π (y + 1) = x + 1
  · obtain ⟨hy, hy1⟩ := h1
    have hinvx : π⁻¹ x = y := by rw [← hy]; exact π.symm_apply_apply y
    have hinvx1 : π⁻¹ (x + 1) = y + 1 := by rw [← hy1]; exact π.symm_apply_apply (y + 1)
    have hl : heckePermLeft x π = Equiv.swap x (x + 1) * π := by
      rw [heckePermLeft, hinvx, hinvx1, ite_eq_left_iff.mpr fun h ↦ by omega]
    have hr : heckePermRight π y = π * Equiv.swap y (y + 1) := by
      rw [heckePermRight_def, hy, hy1, ite_eq_left_iff.mpr fun h ↦ by omega]
    rw [hl, hr]
    have hcondR : ¬ (Equiv.swap x (x + 1) * π) y < (Equiv.swap x (x + 1) * π) (y + 1) := by
      simp [hy, hy1]
    have hcondL : ¬ (π * Equiv.swap y (y + 1))⁻¹ x < (π * Equiv.swap y (y + 1))⁻¹ (x + 1) := by
      rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinvx, hinvx1]
      simp
    rw [heckePermRight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcondR,
      heckePermLeft, ite_eq_right_iff.mpr fun h ↦ absurd h hcondL]
    ext z
    by_cases hzy : z = y
    · simp [hzy, hy, hy1]
    · by_cases hzy1 : z = y + 1
      · simp [hzy1, hy, hy1]
      · have hpz : π z ≠ x := fun h ↦ hzy (π.injective (h.trans hy.symm))
        have hpz1 : π z ≠ x + 1 := fun h ↦ hzy1 (π.injective (h.trans hy1.symm))
        simp [Equiv.swap_apply_of_ne_of_ne hzy hzy1, Equiv.swap_apply_of_ne_of_ne hpz hpz1]
  · by_cases h2 : π y = x + 1 ∧ π (y + 1) = x
    · obtain ⟨hy, hy1⟩ := h2
      have hinvx : π⁻¹ x = y + 1 := by rw [← hy1]; exact π.symm_apply_apply (y + 1)
      have hinvx1 : π⁻¹ (x + 1) = y := by rw [← hy]; exact π.symm_apply_apply y
      have hl : heckePermLeft x π = π := by
        rw [heckePermLeft, hinvx, hinvx1, ite_eq_right_iff.mpr fun h ↦ by omega]
      have hr : heckePermRight π y = π := by
        rw [heckePermRight_def, hy, hy1, ite_eq_right_iff.mpr fun h ↦ by omega]
      rw [hl, hr, hl]
    · have hinv1 : ¬ (π⁻¹ x = y ∧ π⁻¹ (x + 1) = y + 1) := by
        rintro ⟨hx, hx1⟩
        exact h1 ⟨by rw [← hx]; exact π.apply_symm_apply x,
          by rw [← hx1]; exact π.apply_symm_apply (x + 1)⟩
      have hinv2 : ¬ (π⁻¹ x = y + 1 ∧ π⁻¹ (x + 1) = y) := by
        rintro ⟨hx, hx1⟩
        exact h2 ⟨by rw [← hx1]; exact π.apply_symm_apply (x + 1),
          by rw [← hx]; exact π.apply_symm_apply x⟩
      have hswapR : (Equiv.swap x (x + 1) * π) y < (Equiv.swap x (x + 1) * π) (y + 1) ↔
          π y < π (y + 1) := swap_lt_swap_iff h1 h2
      have hswapL : (π * Equiv.swap y (y + 1))⁻¹ x < (π * Equiv.swap y (y + 1))⁻¹ (x + 1) ↔
          π⁻¹ x < π⁻¹ (x + 1) := by
        rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv]
        exact swap_lt_swap_iff hinv1 hinv2
      by_cases hL : π⁻¹ x < π⁻¹ (x + 1) <;> by_cases hR : π y < π (y + 1)
      · have hl : heckePermLeft x π = Equiv.swap x (x + 1) * π := by
          rw [heckePermLeft, ite_eq_left_iff.mpr fun h ↦ absurd hL h]
        have hr : heckePermRight π y = π * Equiv.swap y (y + 1) := by
          rw [heckePermRight_def, ite_eq_left_iff.mpr fun h ↦ absurd hR h]
        rw [hl, hr, heckePermRight_def, ite_eq_left_iff.mpr fun h ↦ absurd (hswapR.mpr hR) h,
          heckePermLeft, ite_eq_left_iff.mpr fun h ↦ absurd (hswapL.mpr hL) h, mul_assoc]
      · have hl : heckePermLeft x π = Equiv.swap x (x + 1) * π := by
          rw [heckePermLeft, ite_eq_left_iff.mpr fun h ↦ absurd hL h]
        have hr : heckePermRight π y = π := by
          rw [heckePermRight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hR]
        rw [hl, hr, heckePermRight_def,
          ite_eq_right_iff.mpr fun h ↦ absurd (hswapR.mp h) hR, hl]
      · have hl : heckePermLeft x π = π := by
          rw [heckePermLeft, ite_eq_right_iff.mpr fun h ↦ absurd h hL]
        have hr : heckePermRight π y = π * Equiv.swap y (y + 1) := by
          rw [heckePermRight_def, ite_eq_left_iff.mpr fun h ↦ absurd hR h]
        rw [hl, hr, heckePermLeft, ite_eq_right_iff.mpr fun h ↦ absurd (hswapL.mp h) hL]
      · have hl : heckePermLeft x π = π := by
          rw [heckePermLeft, ite_eq_right_iff.mpr fun h ↦ absurd h hL]
        have hr : heckePermRight π y = π := by
          rw [heckePermRight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hR]
        rw [hl, hr, hl]

private lemma inv_heckePermRight (π : Equiv.Perm ℤ) (x : ℤ) :
    (heckePermRight π x)⁻¹ = heckePermLeft x π⁻¹ := by
  rw [heckePermRight_def, heckePermLeft]; simp only [inv_inv]; split_ifs <;> simp [mul_inv_rev]

private lemma heckePermLeft_one (x : ℤ) : heckePermLeft x 1 = heckePermRight 1 x := by
  simp [heckePermLeft, heckePermRight_def]

private lemma foldl_heckePermRight_heckePermLeft (w : List ℤ) (x : ℤ) (π : Equiv.Perm ℤ) :
    w.foldl heckePermRight (heckePermLeft x π) = heckePermLeft x (w.foldl heckePermRight π) := by
  induction w generalizing π with
  | nil => rfl
  | cons y ws ih => simp only [List.foldl_cons, heckePermLeft_heckePermRight, ih]

/-- Permutation on $\mathbb{Z}$ generated by right $0$-Hecke sorting along a bond word $w$. -/
def heckePermWord (w : List ℤ) : Equiv.Perm ℤ := w.foldl heckePermRight 1

theorem heckePermWord_def (w : List ℤ) : heckePermWord w = w.foldl heckePermRight 1 := by rfl

@[simp, grind =] theorem heckePermWord_nil : heckePermWord [] = 1 := by rfl

theorem heckePermWord_singleton (x : ℤ) : heckePermWord [x] = Equiv.swap x (x + 1) := by
  simp [heckePermWord_def, heckePermRight_def]

theorem heckePermWord_concat (w : List ℤ) (x : ℤ) :
    heckePermWord (w ++ [x]) = heckePermRight (heckePermWord w) x := by simp [heckePermWord_def]

private lemma coe_foldl_heckePermRight (w : List ℤ) (π : Equiv.Perm ℤ) :
    ⇑(w.foldl heckePermRight π) = heckeWordAsc w ⇑π := by
  induction w generalizing π with
  | nil => rfl
  | cons x ws ih => rw [List.foldl_cons, ih, coe_heckePermRight, heckeWordAsc_cons]

/-- Coercing `heckePermWord w` to a function $\mathbb{Z} \to \mathbb{Z}$ yields ascending
$0$-Hecke sorting starting from the identity configuration. -/
@[simp, grind =] theorem coe_heckePermWord (w : List ℤ) :
    ⇑(heckePermWord w) = heckeWordAsc w id := coe_foldl_heckePermRight w 1

theorem heckePermWord_apply (w : List ℤ) (z : ℤ) :
    heckePermWord w z = heckeWordAsc w id z := congrFun (coe_heckePermWord w) z

/-- $0$-Hecke word-reversal inversion theorem: the inverse permutation of `heckePermWord w` equals
`heckePermWord w.reverse`. -/
@[simp, grind =] theorem heckePermWord_inv (w : List ℤ) :
    (heckePermWord w)⁻¹ = heckePermWord w.reverse := by
  induction w with
  | nil => simp
  | cons x ws ih =>
    have hcons : heckePermWord (x :: ws) = heckePermLeft x (heckePermWord ws) := by
      rw [heckePermWord_def, List.foldl_cons, ← heckePermLeft_one,
        foldl_heckePermRight_heckePermLeft, ← heckePermWord_def]
    rw [hcons, List.reverse_cons, heckePermWord_concat, ← ih, ← inv_inj, inv_inv,
      inv_heckePermRight, inv_inv]

/-- Equivalence-symmetry form of $0$-Hecke word-reversal inversion. -/
theorem heckePermWord_symm (w : List ℤ) :
    (heckePermWord w).symm = heckePermWord w.reverse := heckePermWord_inv w

/-- The rainbow initial configuration $x \mapsto -x$ on $\mathbb{Z}$, assigning strictly
decreasing particle species labels from left to right. -/
def rainbowConfig (x : ℤ) : ℤ := -x

theorem rainbowConfig_def : rainbowConfig = fun x : ℤ ↦ -x := by rfl

@[simp, grind =] theorem rainbowConfig_apply (x : ℤ) : rainbowConfig x = -x := by rfl

/-- Permutation representation of descending $0$-Hecke sorting from the rainbow configuration
$x \mapsto -x$ along a bond word $w$. -/
def rainbowPermWord (w : List ℤ) : Equiv.Perm ℤ := Equiv.neg ℤ * heckePermWord w

theorem rainbowPermWord_def (w : List ℤ) :
    rainbowPermWord w = Equiv.neg ℤ * heckePermWord w := by rfl

theorem rainbowPermWord_apply (w : List ℤ) (z : ℤ) :
    rainbowPermWord w z = -(heckePermWord w z) := by rfl

/-- Coercing `rainbowPermWord w` to $\mathbb{Z} \to \mathbb{Z}$ equals descending $0$-Hecke
sorting applied to $x \mapsto -x$. -/
@[simp, grind =] theorem coe_rainbowPermWord (w : List ℤ) :
    ⇑(rainbowPermWord w) = heckeWordDesc w (fun x : ℤ ↦ -x) := by
  ext z
  have h := neg_heckeWordDesc w (fun x : ℤ ↦ -x) z
  simp only [neg_neg] at h
  have hid : (fun y : ℤ ↦ y) = id := rfl
  rw [rainbowPermWord_apply, heckePermWord_apply, ← hid, ← h, neg_neg]

theorem coe_rainbowPermWord_eq_rainbowConfig (w : List ℤ) :
    ⇑(rainbowPermWord w) = heckeWordDesc w rainbowConfig := by
  rw [coe_rainbowPermWord, rainbowConfig_def]

/-- Rainbow $0$-Hecke word-reversal duality: the final position of particle species $-x$ under $w$
equals the negated final label at site $x$ under the reversed word $w^{\mathrm{rev}}$. -/
@[simp, grind =] theorem rainbowPermWord_symm_neg (w : List ℤ) (x : ℤ) :
    (rainbowPermWord w).symm (-x) = -(rainbowPermWord w.reverse x) := by
  have hinv : (rainbowPermWord w)⁻¹ = heckePermWord w.reverse * (Equiv.neg ℤ)⁻¹ := by
    rw [rainbowPermWord_def, mul_inv_rev, heckePermWord_inv]
  change (rainbowPermWord w)⁻¹ (-x) = -(rainbowPermWord w.reverse x)
  rw [hinv, rainbowPermWord_apply, neg_neg]
  simp

/-! ### Concrete non-commutativity and silent-bond localization witnesses -/

/-- Non-commutativity witness on overlapping adjacent bonds: `heckePermWord [0, 1]` and
`heckePermWord [1, 0]` disagree at $0$ (evaluating to $1$ and $2$, respectively). -/
theorem heckePermWord_pair_noncomm :
    heckePermWord [0, 1] 0 = 1 ∧ heckePermWord [1, 0] 0 = 2 ∧
      heckePermWord [0, 1] ≠ heckePermWord [1, 0] := by
  have h01 : heckePermWord [0, 1] 0 = 1 := by decide
  have h10 : heckePermWord [1, 0] 0 = 2 := by decide
  exact ⟨h01, h10, fun h ↦ by have := congrArg (fun π : Equiv.Perm ℤ ↦ π 0) h; omega⟩

/-- Concrete silent-bond interval localization witness: since bonds $0$ and $3$ do not appear in
$[-2, 1, 4, 2, -1]$, sorting on $(0, 3] \cap \mathbb{Z} = \{1, 2, 3\}$ agrees for every initial
configuration $\eta$ with running the interior subword $[1, 2]$. -/
theorem heckeWordDesc_silent_interval_example {α : Type*} [LinearOrder α] (η : ℤ → α) {z : ℤ}
    (hz : z ∈ Set.Ioc (0 : ℤ) 3) :
    heckeWordDesc [-2, 1, 4, 2, -1] η z = heckeWordDesc [1, 2] η z :=
  heckeWordDesc_filter_Ioo_of_mem_Ioc
    (w := [-2, 1, 4, 2, -1]) (bL := 0) (bR := 3) (by decide) (by decide) η hz

end PermWord

end ProbabilityTheory
