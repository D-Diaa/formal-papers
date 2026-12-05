module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.Dynamics.Circle.Ostrowski

/-!
# Metric Bounds, Concatenation, and Digit Deletion for Continuants

Order-theoretic, concatenation, product, exponential, and single-digit deletion bounds for Euler
continuants `GenContFract.continuant` (`K(l)`) and sequence denominators `GenContFract.cfDen`:

1. **Splitting identities and bridges to `cfDen` / `cfNum`**: exact matrix-entry formulas for
   `K(u ++ v)` and `K(u ++ a :: v)`, noncommutative `cfDen` / `cfNum` bridges to `continuant`
   over reversed prefix lists, homomorphism functoriality, and commutative unreversed forms.
2. **Monotonicity, Khintchine concatenation, product, and exponential bounds**: nonnegativity,
   pointwise monotonicity, one-step growth, `K(u) * K(v) ≤ K(u ++ v) ≤ 2 * (K(u) * K(v))`,
   `l.prod ≤ K(l) ≤ (l.map (· + 1)).prod`, and `2 ^ (l.length / 2) ≤ K(l)`.
3. **Wu's single-digit deletion lemma**: division-free semiring bounds
   `(a + 1) * K(u ++ v) ≤ 2 * K(u ++ a :: v)` and `K(u ++ a :: v) ≤ (a + 1) * K(u ++ v)`,
   `List.eraseIdx` variants, ordered-field division forms, and `ℕ → ℝ` cast specializations.
4. **Sequence bounds for `cfDen` and sharpness witnesses**: monotonicity, strict monotonicity
   (`m ≥ 1`), Fibonacci/exponential bounds, Khintchine concatenation (`0`- and `1`-indexed),
   `Finset.prod` enclosures, Wu deletion, and exact equality/counterexample witnesses.

## Main declarations

- **Splitting & bridges**: `continuant_append`, `continuant_append_eq`, `continuant_insert_eq`,
  `continuant_concat`, `cfDen_eq_continuant_reverse`, `cfDen_eq_continuant`,
  `cfDen_eq_continuant_ofFn`, `cfDen_shift_eq_continuant`, `cfNum_succ_eq_continuant`,
  `map_cfDen`, `map_cfNum`.
- **Khintchine, product & exponential bounds**: `continuant_nonneg`, `continuantMatrix_nonneg`,
  `continuant_mono_pointwise`, `continuant_tail_le_continuant`,
  `continuant_dropLast_le_continuant`, `continuant_mul_continuant_le_append`,
  `continuant_append_le_two_mul`, `prod_le_continuant`, `continuant_le_prod_add_one`,
  `two_pow_half_le_continuant`, `two_pow_div_two_le_continuant`,
  `continuant_concat_le_mul_add_one`.
- **Wu deletion**: `mul_continuant_le_two_mul_insert`, `continuant_insert_le`,
  `mul_continuant_eraseIdx_le`, `continuant_le_mul_continuant_eraseIdx`,
  `continuant_insert_div_bounds`, `continuant_div_eraseIdx_bounds`,
  `continuant_insert_div_bounds_nat_real`, `continuant_div_eraseIdx_bounds_nat_real`.
- **`cfDen` bounds & witnesses**: `cfDen_nonneg`, `cfDen_pos`, `cfDen_mono`,
  `cfDen_strictMono_of_pos`, `cfDen_mono_pointwise`, `cfDen_mul_le`, `cfDen_add_le_two_mul`,
  `prod_le_cfDen`, `cfDen_le_prod_add_one`, `two_pow_div_two_le_cfDen`, `cfDen_succ_le_mul_add_one`,
  `mul_cfDen_delete_le`, `cfDen_le_mul_cfDen_delete`, `cfDen_div_delete_bounds`,
  `khintchine_concat_sharp_witness`, `wu_bounds_sharp_witness`,
  `exists_wu_lower_fail_of_lt_one`, `exists_khintchine_upper_fail_of_zero`,
  `two_pow_half_sharp_witness`, `exists_cfDen_ne_continuant_matrix`.
-/

public section

namespace GenContFract
private lemma list_ofFn_eq_map_range {α : Type*} (b : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin n ↦ b i) = (List.range n).map b := by apply List.ext_getElem <;> simp

private lemma range_map_succ_reverse {α : Type*} (b : ℕ → α) (k : ℕ) :
    ((List.range (k + 1)).map b).reverse = b k :: ((List.range k).map b).reverse := by
  rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
    List.reverse_singleton, List.singleton_append]

private lemma range_map_add {α : Type*} (b : ℕ → α) (m n : ℕ) :
    (List.range (m + n)).map b =
      (List.range m).map b ++ (List.range n).map (fun i ↦ b (m + i)) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

private lemma forall_mem_range_map {α : Type*} {b : ℕ → α} {n : ℕ} {P : α → Prop}
    (h : ∀ j < n, P (b j)) : ∀ x ∈ (List.range n).map b, P x := by
  rintro x hx; rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩; exact h j (List.mem_range.mp hj)

private lemma forall_mem_range_map_reverse {α : Type*} {b : ℕ → α} {n : ℕ} {P : α → Prop}
    (h : ∀ j < n, P (b j)) : ∀ x ∈ ((List.range n).map b).reverse, P x :=
  fun x hx ↦ forall_mem_range_map h x (List.mem_reverse.mp hx)

private lemma split_eraseIdx {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) :
    l = l.take k ++ l[k] :: l.drop (k + 1) ∧ l.eraseIdx k = l.take k ++ l.drop (k + 1) :=
  ⟨by rw [← List.drop_eq_getElem_cons hk, List.take_append_drop],
    List.eraseIdx_eq_take_drop_succ l k⟩

private lemma range_map_delete {α : Type*} (b : ℕ → α) {k n : ℕ} (hk : k < n) :
    (List.range (n - 1)).map (fun j ↦ if j < k then b j else b (j + 1)) =
      ((List.range n).map b).eraseIdx k := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_eraseIdx_of_lt (by simpa using hk)]; simp
  · intro i _ _
    rw [List.getElem_map, List.getElem_range, List.getElem_eraseIdx]; split_ifs <;> simp

private lemma prod_finset_range_eq_list_map {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ i ∈ Finset.range n, f i = ((List.range n).map f).prod := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ih]

/-! ### Splitting Identities and Bridges to `cfDen` and `cfNum` -/

section Semiring
variable {R : Type*} [Semiring R]

/-- For a nonempty list `l`, `continuantMatrix l 0 1 = continuant l.dropLast`. -/
theorem continuantMatrix_zero_one_eq_dropLast {l : List R} (hl : l ≠ []) :
    continuantMatrix l 0 1 = continuant l.dropLast := by
  rcases l.eq_nil_or_concat with rfl | ⟨_, z, rfl⟩
  · exact absurd rfl hl
  · rw [List.concat_eq_append, continuantMatrix_zero_one,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil z [])]; simp

/-- For a nonempty list `l`, `continuantMatrix l 1 0 = continuant l.tail`. -/
theorem continuantMatrix_one_zero_eq_tail {l : List R} (hl : l ≠ []) :
    continuantMatrix l 1 0 = continuant l.tail := by
  cases l with | nil => exact absurd rfl hl | cons a _ => exact continuantMatrix_one_zero a _

/-- General matrix splitting identity for `continuant (u ++ v)` over any semiring `R`. -/
theorem continuant_append (u v : List R) :
    continuant (u ++ v) =
      continuant u * continuant v + continuantMatrix u 0 1 * continuantMatrix v 1 0 := by
  rw [← continuantMatrix_zero_zero, continuantMatrix_append, Matrix.mul_apply, Fin.sum_univ_two,
    continuantMatrix_zero_zero, continuantMatrix_zero_zero]

/-- **Muir's splitting identity**: `K(u ++ v) = K(u) * K(v) + K(u.dropLast) * K(v.tail)` for
nonempty `u, v`. -/
theorem continuant_append_eq {u v : List R} (hu : u ≠ []) (hv : v ≠ []) :
    continuant (u ++ v) =
      continuant u * continuant v + continuant u.dropLast * continuant v.tail := by
  rw [continuant_append, continuantMatrix_zero_one_eq_dropLast hu,
    continuantMatrix_one_zero_eq_tail hv]

/-- Exact single-digit insertion identity over an arbitrary semiring `R`:
`K(u ++ a :: v) = K(u) * a * K(v) + M(u)_{0,1} * K(v) + K(u) * M(v)_{1,0}`. -/
theorem continuant_insert_eq (u v : List R) (a : R) :
    continuant (u ++ a :: v) =
      continuant u * a * continuant v + continuantMatrix u 0 1 * continuant v +
        continuant u * continuantMatrix v 1 0 := by
  rw [← continuantMatrix_zero_zero, continuantMatrix_append, continuantMatrix_cons,
    Matrix.mul_apply, Fin.sum_univ_two, continuantMatrix_zero_zero]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero,
    simpStepMatrix_zero_one, simpStepMatrix_one_zero, simpStepMatrix_one_one,
    continuantMatrix_zero_zero, one_mul, zero_mul, add_zero]
  rw [mul_add, ← mul_assoc, add_right_comm]

/-- Right-end recurrence for nonempty `l`: `K(l ++ [a]) = K(l) * a + K(l.dropLast)`. -/
theorem continuant_concat {l : List R} (hl : l ≠ []) (a : R) :
    continuant (l ++ [a]) = continuant l * a + continuant l.dropLast := by
  rw [continuant_append_eq hl (List.cons_ne_nil a []), continuant_singleton, List.tail_cons,
    continuant_nil, mul_one]

/-- Exact noncommutative bridge: `cfDen b n = continuant ((List.range n).map b).reverse`. -/
theorem cfDen_eq_continuant_reverse (b : ℕ → R) (n : ℕ) :
    cfDen b n = continuant ((List.range n).map b).reverse := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [cfDen_add_two, ih (k + 1) (by omega), ih k (by omega),
        range_map_succ_reverse b (k + 1), range_map_succ_reverse b k, continuant_cons_cons]

/-- `List.ofFn` form of `cfDen_eq_continuant_reverse` over any semiring `R`. -/
theorem cfDen_eq_continuant_ofFn_reverse (b : ℕ → R) (n : ℕ) :
    cfDen b n = continuant (List.ofFn fun i : Fin n ↦ b i).reverse := by
  rw [list_ofFn_eq_map_range, cfDen_eq_continuant_reverse]

/-- Exact noncommutative bridge for `cfNum`:
`cfNum c (n + 1) = continuant ((List.range n).map fun j ↦ c (j + 1)).reverse`. -/
theorem cfNum_succ_eq_continuant_reverse (c : ℕ → R) (n : ℕ) :
    cfNum c (n + 1) = continuant ((List.range n).map fun j ↦ c (j + 1)).reverse := by
  rw [cfNum_succ_eq_cfDen_shift, cfDen_eq_continuant_reverse]

/-- Semiring homomorphisms commute with `cfDen`: `f (cfDen b n) = cfDen (f ∘ b) n`. -/
theorem map_cfDen {R' F : Type*} [Semiring R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) (b : ℕ → R) (n : ℕ) : f (cfDen b n) = cfDen (fun i ↦ f (b i)) n := by
  rw [cfDen_eq_continuant_reverse, cfDen_eq_continuant_reverse, map_continuant,
    ← List.map_reverse, List.map_map, List.map_reverse]; rfl

/-- Semiring homomorphisms commute with `cfNum`: `f (cfNum c n) = cfNum (f ∘ c) n`. -/
theorem map_cfNum {R' F : Type*} [Semiring R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) (c : ℕ → R) : ∀ n : ℕ, f (cfNum c n) = cfNum (fun i ↦ f (c i)) n
  | 0 => by simp
  | n + 1 => by rw [cfNum_succ_eq_cfDen_shift, cfNum_succ_eq_cfDen_shift, map_cfDen]
end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Over any commutative semiring `R`, `cfDen b n = continuant ((List.range n).map b)`. -/
theorem cfDen_eq_continuant (b : ℕ → R) (n : ℕ) :
    cfDen b n = continuant ((List.range n).map b) := by
  rw [cfDen_eq_continuant_reverse, continuant_reverse]

/-- Over any commutative semiring `R`, `cfDen b n = continuant (List.ofFn fun i : Fin n ↦ b i)`. -/
theorem cfDen_eq_continuant_ofFn (b : ℕ → R) (n : ℕ) :
    cfDen b n = continuant (List.ofFn fun i : Fin n ↦ b i) := by
  rw [cfDen_eq_continuant_ofFn_reverse, continuant_reverse]

/-- `1`-indexed shifted bridge:
`cfDen (fun i ↦ a (i + 1)) n = continuant ((List.range n).map fun i ↦ a (i + 1))`. -/
theorem cfDen_shift_eq_continuant (a : ℕ → R) (n : ℕ) :
    cfDen (fun i ↦ a (i + 1)) n = continuant ((List.range n).map fun i ↦ a (i + 1)) :=
  cfDen_eq_continuant (fun i ↦ a (i + 1)) n

/-- Over any commutative semiring `R`,
`cfNum c (n + 1) = continuant ((List.range n).map fun j ↦ c (j + 1))`. -/
theorem cfNum_succ_eq_continuant (c : ℕ → R) (n : ℕ) :
    cfNum c (n + 1) = continuant ((List.range n).map fun j ↦ c (j + 1)) := by
  rw [cfNum_succ_eq_continuant_reverse, continuant_reverse]
end CommSemiring

/-! ### Nonnegativity, Monotonicity, Khintchine Concatenation, and Product Bounds -/

section OrderedSemiring
variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- If every entry of `l` is nonnegative then `0 ≤ continuant l`. -/
theorem continuant_nonneg : ∀ {l : List R}, (∀ b ∈ l, 0 ≤ b) → 0 ≤ continuant l
  | [], _ => by simp
  | [b], hb => by simpa using hb b List.mem_cons_self
  | a :: b :: rest, h => by
    have hbr : ∀ x ∈ b :: rest, 0 ≤ x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    rw [continuant_cons_cons]
    exact add_nonneg (mul_nonneg (h a List.mem_cons_self) (continuant_nonneg hbr))
      (continuant_nonneg fun x hx ↦ hbr x (List.mem_cons_of_mem b hx))

/-- If every entry of `l` is nonnegative then every entry of `continuantMatrix l` is nonnegative. -/
theorem continuantMatrix_nonneg :
    ∀ {l : List R}, (∀ b ∈ l, 0 ≤ b) → ∀ i j : Fin 2, 0 ≤ continuantMatrix l i j
  | [], _, i, j => by fin_cases i <;> fin_cases j <;> simp
  | a :: rest, h, i, j => by
    have ha : 0 ≤ a := h a List.mem_cons_self
    have hr : ∀ x ∈ rest, 0 ≤ x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have ih := continuantMatrix_nonneg hr
    have hc : 0 ≤ continuant rest := continuant_nonneg hr
    rw [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [add_nonneg, mul_nonneg, ha, hc, ih]

/-- **Pointwise monotonicity**: if `0 ≤ l₁` and `List.Forall₂ (· ≤ ·) l₁ l₂`, then
`continuant l₁ ≤ continuant l₂`. -/
theorem continuant_mono_pointwise :
    ∀ {l₁ l₂ : List R}, (∀ b ∈ l₁, 0 ≤ b) → List.Forall₂ (· ≤ ·) l₁ l₂ →
      continuant l₁ ≤ continuant l₂
  | [], [], _, .nil => le_rfl
  | [_], [_], _, .cons hab .nil => by simpa using hab
  | a₁ :: b₁ :: r₁, a₂ :: b₂ :: r₂, h₁, .cons ha (.cons hb hr) => by
    have hbr₁ : ∀ x ∈ b₁ :: r₁, 0 ≤ x := fun x hx ↦ h₁ x (List.mem_cons_of_mem a₁ hx)
    rw [continuant_cons_cons, continuant_cons_cons]; exact add_le_add
      (mul_le_mul ha (continuant_mono_pointwise hbr₁ (.cons hb hr))
        (continuant_nonneg hbr₁) ((h₁ a₁ List.mem_cons_self).trans ha))
      (continuant_mono_pointwise (fun x hx ↦ hbr₁ x (List.mem_cons_of_mem b₁ hx)) hr)

/-- One-step left multiplication lower bound: `a * K(l) ≤ K(a :: l)` for nonnegative `l`. -/
theorem mul_continuant_le_cons (a : R) {l : List R} (hl : ∀ b ∈ l, 0 ≤ b) :
    a * continuant l ≤ continuant (a :: l) := by
  cases l with
  | nil => simp
  | cons b _ =>
    rw [continuant_cons_cons]
    exact le_add_of_nonneg_right (continuant_nonneg fun x hx ↦ hl x (List.mem_cons_of_mem b hx))

/-- One-step right multiplication lower bound: `K(l) * a ≤ K(l ++ [a])` for nonnegative `l`. -/
theorem continuant_mul_le_concat {l : List R} (hl : ∀ b ∈ l, 0 ≤ b) (a : R) :
    continuant l * a ≤ continuant (l ++ [a]) := by
  rcases l.eq_nil_or_concat with rfl | ⟨_, _, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.append_assoc, List.singleton_append, continuant_concat_two]
    exact le_add_of_nonneg_right (continuant_nonneg fun x hx ↦ hl x (by simp [hx]))

/-- Prepending `a ≥ 1` to any nonnegative list `l` does not decrease `continuant`. -/
theorem continuant_le_cons {a : R} {l : List R} (ha : 1 ≤ a) (hl : ∀ b ∈ l, 0 ≤ b) :
    continuant l ≤ continuant (a :: l) :=
  (by simpa using mul_le_mul_of_nonneg_right ha (continuant_nonneg hl) :
    continuant l ≤ a * continuant l).trans (mul_continuant_le_cons a hl)

/-- Appending `a ≥ 1` to any nonnegative list `l` does not decrease `continuant`. -/
theorem continuant_le_concat {a : R} {l : List R} (ha : 1 ≤ a) (hl : ∀ b ∈ l, 0 ≤ b) :
    continuant l ≤ continuant (l ++ [a]) :=
  (by simpa using mul_le_mul_of_nonneg_left ha (continuant_nonneg hl) :
    continuant l ≤ continuant l * a).trans (continuant_mul_le_concat hl a)

/-- Dropping the first element of a list with entries `≥ 1` does not increase `continuant`. -/
theorem continuant_tail_le_continuant {l : List R} (h : ∀ b ∈ l, 1 ≤ b) :
    continuant l.tail ≤ continuant l := by
  cases l with
  | nil => simp
  | cons a _ =>
    exact continuant_le_cons (h a List.mem_cons_self)
      fun x hx ↦ zero_le_one.trans (h x (List.mem_cons_of_mem a hx))

/-- Dropping the last element of a list with entries `≥ 1` does not increase `continuant`. -/
theorem continuant_dropLast_le_continuant {l : List R} (h : ∀ b ∈ l, 1 ≤ b) :
    continuant l.dropLast ≤ continuant l := by
  rcases l.eq_nil_or_concat with rfl | ⟨_, a, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil a []),
      List.dropLast_singleton, List.append_nil]
    exact continuant_le_concat (h a (by simp))
      fun x hx ↦ zero_le_one.trans (h x (by simp [hx]))

/-- If every entry of `l` is at least `1`, then `continuantMatrix l 0 1 ≤ continuant l`. -/
theorem continuantMatrix_zero_one_le {l : List R} (h : ∀ b ∈ l, 1 ≤ b) :
    continuantMatrix l 0 1 ≤ continuant l := by
  by_cases hl : l = []
  · subst hl; simp
  · rw [continuantMatrix_zero_one_eq_dropLast hl]; exact continuant_dropLast_le_continuant h

/-- If every entry of `l` is at least `1`, then `continuantMatrix l 1 0 ≤ continuant l`. -/
theorem continuantMatrix_one_zero_le {l : List R} (h : ∀ b ∈ l, 1 ≤ b) :
    continuantMatrix l 1 0 ≤ continuant l := by
  by_cases hl : l = []
  · subst hl; simp
  · rw [continuantMatrix_one_zero_eq_tail hl]; exact continuant_tail_le_continuant h

/-- **Khintchine concatenation lower bound**: for nonnegative lists `u, v`,
`K(u) * K(v) ≤ K(u ++ v)`. -/
theorem continuant_mul_continuant_le_append {u v : List R}
    (hu : ∀ b ∈ u, 0 ≤ b) (hv : ∀ b ∈ v, 0 ≤ b) :
    continuant u * continuant v ≤ continuant (u ++ v) := by
  rw [continuant_append]; exact le_add_of_nonneg_right
    (mul_nonneg (continuantMatrix_nonneg hu 0 1) (continuantMatrix_nonneg hv 1 0))

/-- **Khintchine concatenation upper bound**: if all entries of `u, v` are at least `1`, then
`K(u ++ v) ≤ 2 * (K(u) * K(v))`. -/
theorem continuant_append_le_two_mul {u v : List R}
    (hu : ∀ b ∈ u, 1 ≤ b) (hv : ∀ b ∈ v, 1 ≤ b) :
    continuant (u ++ v) ≤ 2 * (continuant u * continuant v) := by
  have hBD := mul_le_mul (continuantMatrix_zero_one_le hu) (continuantMatrix_one_zero_le hv)
    (continuantMatrix_nonneg (fun b hb ↦ zero_le_one.trans (hv b hb)) 1 0)
    (continuant_nonneg (fun b hb ↦ zero_le_one.trans (hu b hb)))
  rw [continuant_append, two_mul]; exact add_le_add le_rfl hBD

/-- One-step left multiplication upper bound: `K(a :: l) ≤ (a + 1) * K(l)` when `1 ≤ l`. -/
theorem continuant_cons_le_mul_add_one (a : R) {l : List R} (hl : ∀ b ∈ l, 1 ≤ b) :
    continuant (a :: l) ≤ (a + 1) * continuant l := by
  cases l with
  | nil => simpa using le_add_of_nonneg_right (zero_le_one : (0 : R) ≤ 1)
  | cons _ _ =>
    rw [continuant_cons_cons, add_mul, one_mul]
    exact add_le_add le_rfl (continuant_tail_le_continuant hl)

/-- One-step right multiplication upper bound: `K(l ++ [a]) ≤ K(l) * (a + 1)` when `1 ≤ l`. -/
theorem continuant_concat_le_mul_add_one_right {l : List R} (hl : ∀ b ∈ l, 1 ≤ b) (a : R) :
    continuant (l ++ [a]) ≤ continuant l * (a + 1) := by
  by_cases hne : l = []
  · subst hne; simpa using le_add_of_nonneg_right (zero_le_one : (0 : R) ≤ 1)
  · rw [continuant_concat hne, mul_add, mul_one]
    exact add_le_add le_rfl (continuant_dropLast_le_continuant hl)

/-- **Product lower bound**: if every entry of `l` is nonnegative, then `l.prod ≤ continuant l`. -/
theorem prod_le_continuant : ∀ {l : List R}, (∀ b ∈ l, 0 ≤ b) → l.prod ≤ continuant l
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, h => by
    have hbr : ∀ x ∈ b :: rest, 0 ≤ x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    rw [List.prod_cons, continuant_cons_cons]
    exact (mul_le_mul_of_nonneg_left (prod_le_continuant hbr) (h a List.mem_cons_self)).trans
      (le_add_of_nonneg_right (continuant_nonneg fun x hx ↦ hbr x (List.mem_cons_of_mem b hx)))

private lemma list_prod_nonneg : ∀ {l : List R}, (∀ b ∈ l, 0 ≤ b) → 0 ≤ l.prod
  | [], _ => zero_le_one
  | a :: _, h =>
    mul_nonneg (h a List.mem_cons_self)
      (list_prod_nonneg fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- **Product upper bound**: if every entry of `l` is nonnegative, then
`continuant l ≤ (l.map (· + 1)).prod`. -/
theorem continuant_le_prod_add_one :
    ∀ {l : List R}, (∀ b ∈ l, 0 ≤ b) → continuant l ≤ (l.map (· + 1)).prod
  | [], _ => by simp
  | [_], _ => by simpa using le_add_of_nonneg_right (zero_le_one : (0 : R) ≤ 1)
  | a :: b :: rest, h => by
    have ha : 0 ≤ a := h a List.mem_cons_self
    have hbr : ∀ x ∈ b :: rest, 0 ≤ x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have hr : ∀ x ∈ rest, 0 ≤ x := fun x hx ↦ hbr x (List.mem_cons_of_mem b hx)
    have ih1 := continuant_le_prod_add_one hbr
    simp only [List.map_cons, List.prod_cons] at ih1
    set P := (rest.map (· + 1)).prod
    have hP0 : 0 ≤ P := list_prod_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact add_nonneg (hr x hx) zero_le_one
    have hcoef : a * (b + 1) + 1 ≤ (a + 1) * (b + 1) := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (le_add_of_nonneg_left (hbr b List.mem_cons_self))
    rw [continuant_cons_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    calc a * continuant (b :: rest) + continuant rest
        ≤ a * ((b + 1) * P) + P :=
          add_le_add (mul_le_mul_of_nonneg_left ih1 ha) (continuant_le_prod_add_one hr)
      _ = (a * (b + 1) + 1) * P := by rw [← mul_assoc, add_mul, one_mul]
      _ ≤ ((a + 1) * (b + 1)) * P := mul_le_mul_of_nonneg_right hcoef hP0
      _ = (a + 1) * ((b + 1) * P) := mul_assoc _ _ _

/-- If `0 ≤ b j` for all `j < n`, then `0 ≤ cfDen b n`. -/
theorem cfDen_nonneg {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 0 ≤ b j) : 0 ≤ cfDen b n := by
  rw [cfDen_eq_continuant_reverse]; exact continuant_nonneg (forall_mem_range_map_reverse hb)

/-- Monotonicity of `cfDen b` in the index `m ≤ n` when `1 ≤ b j` for all `j < n`. -/
theorem cfDen_mono {b : ℕ → R} {m n : ℕ} (hb : ∀ j < n, 1 ≤ b j) (hmn : m ≤ n) :
    cfDen b m ≤ cfDen b n := by
  induction n with
  | zero => rw [Nat.le_zero.mp hmn]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · have hk : ∀ j < k, 1 ≤ b j := fun j hj ↦ hb j (by omega)
      refine (ih hk (Nat.lt_succ_iff.mp hlt)).trans ?_
      rw [cfDen_eq_continuant_reverse, cfDen_eq_continuant_reverse, range_map_succ_reverse]
      exact continuant_le_cons (hb k (by omega))
        (forall_mem_range_map_reverse fun j hj ↦ zero_le_one.trans (hk j hj))

/-- Pointwise monotonicity of `cfDen`: if `0 ≤ b₁ j ≤ b₂ j` for all `j < n`, then
`cfDen b₁ n ≤ cfDen b₂ n`. -/
theorem cfDen_mono_pointwise {b₁ b₂ : ℕ → R} {n : ℕ}
    (hb₁ : ∀ j < n, 0 ≤ b₁ j) (hle : ∀ j < n, b₁ j ≤ b₂ j) :
    cfDen b₁ n ≤ cfDen b₂ n := by
  rw [cfDen_eq_continuant_reverse, cfDen_eq_continuant_reverse]
  refine continuant_mono_pointwise (forall_mem_range_map_reverse hb₁) ?_
  rw [List.forall₂_reverse_iff]
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 _ ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  exact hle i (by simpa using h1)

/-- One-step lower bound `b n * cfDen b n ≤ cfDen b (n + 1)` when `0 ≤ b j` for `j < n`. -/
theorem mul_cfDen_le_succ {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 0 ≤ b j) :
    b n * cfDen b n ≤ cfDen b (n + 1) := by
  rw [cfDen_eq_continuant_reverse, cfDen_eq_continuant_reverse, range_map_succ_reverse]
  exact mul_continuant_le_cons (b n) (forall_mem_range_map_reverse hb)

/-- One-step upper bound `cfDen b (n + 1) ≤ (b n + 1) * cfDen b n` when `1 ≤ b j` for `j < n`. -/
theorem cfDen_succ_le_mul_add_one {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 1 ≤ b j) :
    cfDen b (n + 1) ≤ (b n + 1) * cfDen b n := by
  rw [cfDen_eq_continuant_reverse, cfDen_eq_continuant_reverse, range_map_succ_reverse]
  exact continuant_cons_le_mul_add_one (b n) (forall_mem_range_map_reverse hb)
end OrderedSemiring

section StrictOrderedSemiring
variable {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- Appending `a ≥ 1` to any nonempty list `l` with entries `≥ 1` strictly increases `K(l)`. -/
theorem continuant_lt_concat {a : R} {l : List R} (ha : 1 ≤ a) (hl : l ≠ [])
    (hb : ∀ b ∈ l, 1 ≤ b) : continuant l < continuant (l ++ [a]) := by
  rw [continuant_concat hl]
  have hmul : continuant l ≤ continuant l * a := by
    simpa using mul_le_mul_of_nonneg_left ha (continuant_pos hb).le
  have hdl : 0 < continuant l.dropLast :=
    continuant_pos fun x hx ↦ hb x (List.dropLast_subset l hx)
  exact lt_of_le_of_lt hmul (lt_add_of_pos_right _ hdl)

private lemma two_pow_half_le_fib : ∀ n : ℕ, 2 ^ (n / 2) ≤ Nat.fib (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · decide
    · decide
    · have hk := ih k (by omega)
      have hmono : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
      have hfib : Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) := by
        rw [show k + 3 = (k + 1) + 2 from rfl, Nat.fib_add_two, add_comm]
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ', hfib]; omega

/-- Sharp exponential lower bound: `2 ^ (l.length / 2) ≤ continuant l` when `1 ≤ b` for all
`b ∈ l`. -/
theorem two_pow_half_le_continuant {l : List R} (h : ∀ b ∈ l, 1 ≤ b) :
    (2 : R) ^ (l.length / 2) ≤ continuant l := by
  have hnat : ((2 ^ (l.length / 2) : ℕ) : R) ≤ (Nat.fib (l.length + 1) : R) :=
    Nat.cast_le.mpr (two_pow_half_le_fib l.length)
  simpa using hnat.trans (fib_succ_le_continuant h)

/-- Classical Khintchine exponential lower bound: `2 ^ ((l.length - 1) / 2) ≤ continuant l` when
`1 ≤ b` for all `b ∈ l`. -/
theorem two_pow_div_two_le_continuant {l : List R} (h : ∀ b ∈ l, 1 ≤ b) :
    (2 : R) ^ ((l.length - 1) / 2) ≤ continuant l := by
  have hle : (l.length - 1) / 2 ≤ l.length / 2 := Nat.div_le_div_right (Nat.sub_le l.length 1)
  have hpow : (2 : R) ^ ((l.length - 1) / 2) ≤ (2 : R) ^ (l.length / 2) := by
    simpa using (Nat.cast_le (α := R)).mpr (Nat.pow_le_pow_right Nat.zero_lt_two hle)
  exact hpow.trans (two_pow_half_le_continuant h)

/-- Fibonacci lower bound: if `1 ≤ b j` for `j < n`, then `(Nat.fib (n + 1) : R) ≤ cfDen b n`. -/
theorem fib_succ_le_cfDen {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 1 ≤ b j) :
    (Nat.fib (n + 1) : R) ≤ cfDen b n := by
  rw [cfDen_eq_continuant_reverse]
  simpa using fib_succ_le_continuant (forall_mem_range_map_reverse hb)

/-- Over any strictly ordered semiring `R`, if `1 ≤ b j` for `j < n`, then `1 ≤ cfDen b n`. -/
theorem one_le_cfDen_of_one_le {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 1 ≤ b j) : 1 ≤ cfDen b n := by
  rw [cfDen_eq_continuant_reverse]; exact one_le_continuant (forall_mem_range_map_reverse hb)

/-- Positivity of `cfDen`: if `1 ≤ b j` for `j < n`, then `0 < cfDen b n`. -/
theorem cfDen_pos {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 1 ≤ b j) : 0 < cfDen b n :=
  zero_lt_one.trans_le (one_le_cfDen_of_one_le hb)

/-- Strict monotonicity of `cfDen b` on indices `1 ≤ m < n` when `1 ≤ b j` for all `j < n`. -/
theorem cfDen_strictMono_of_pos {b : ℕ → R} {m n : ℕ}
    (hb : ∀ j < n, 1 ≤ b j) (hm : 1 ≤ m) (hmn : m < n) : cfDen b m < cfDen b n := by
  have h1 : cfDen b m < cfDen b (m + 1) := by
    rw [cfDen_eq_continuant_reverse, cfDen_eq_continuant_reverse, range_map_succ_reverse]
    have hne : ((List.range m).map b).reverse ≠ [] := by
      simp only [ne_eq, List.reverse_eq_nil_iff, List.map_eq_nil_iff, List.range_eq_nil]; omega
    exact continuant_lt_cons (hb m hmn) hne
      (forall_mem_range_map_reverse fun j hj ↦ hb j (by omega))
  exact h1.trans_le (cfDen_mono hb hmn)

/-- Sharp exponential lower bound for `cfDen`: `(2 : R) ^ (n / 2) ≤ cfDen b n`. -/
theorem two_pow_half_le_cfDen {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 1 ≤ b j) :
    (2 : R) ^ (n / 2) ≤ cfDen b n := by
  rw [cfDen_eq_continuant_reverse]
  simpa using two_pow_half_le_continuant (forall_mem_range_map_reverse hb)

/-- Classical Khintchine exponential lower bound: `(2 : R) ^ ((n - 1) / 2) ≤ cfDen b n`. -/
theorem two_pow_div_two_le_cfDen {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 1 ≤ b j) :
    (2 : R) ^ ((n - 1) / 2) ≤ cfDen b n := by
  rw [cfDen_eq_continuant_reverse]
  simpa using two_pow_div_two_le_continuant (forall_mem_range_map_reverse hb)
end StrictOrderedSemiring

section OrderedCommSemiring
variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Commutative right multiplication lower bound: `a * K(l) ≤ K(l ++ [a])` for nonnegative `l`. -/
theorem mul_continuant_le_concat {l : List R} (hl : ∀ b ∈ l, 0 ≤ b) (a : R) :
    a * continuant l ≤ continuant (l ++ [a]) := by
  rw [mul_comm]; exact continuant_mul_le_concat hl a

/-- Commutative right multiplication upper bound: `K(l ++ [a]) ≤ (a + 1) * K(l)` when `1 ≤ l`. -/
theorem continuant_concat_le_mul_add_one {l : List R} (hl : ∀ b ∈ l, 1 ≤ b) (a : R) :
    continuant (l ++ [a]) ≤ (a + 1) * continuant l := by
  rw [mul_comm]; exact continuant_concat_le_mul_add_one_right hl a

/-- **Khintchine concatenation lower bound for `cfDen`**:
`cfDen b m * cfDen (fun i ↦ b (m + i)) n ≤ cfDen b (m + n)`. -/
theorem cfDen_mul_le {b : ℕ → R} {m n : ℕ} (hb : ∀ j < m + n, 0 ≤ b j) :
    cfDen b m * cfDen (fun i ↦ b (m + i)) n ≤ cfDen b (m + n) := by
  rw [cfDen_eq_continuant, cfDen_eq_continuant, cfDen_eq_continuant, range_map_add]
  exact continuant_mul_continuant_le_append
    (forall_mem_range_map fun j hj ↦ hb j (by omega))
    (forall_mem_range_map fun i hi ↦ hb (m + i) (by omega))

/-- **Khintchine concatenation upper bound for `cfDen`**:
`cfDen b (m + n) ≤ 2 * (cfDen b m * cfDen (fun i ↦ b (m + i)) n)`. -/
theorem cfDen_add_le_two_mul {b : ℕ → R} {m n : ℕ} (hb : ∀ j < m + n, 1 ≤ b j) :
    cfDen b (m + n) ≤ 2 * (cfDen b m * cfDen (fun i ↦ b (m + i)) n) := by
  rw [cfDen_eq_continuant, cfDen_eq_continuant, cfDen_eq_continuant, range_map_add]
  exact continuant_append_le_two_mul
    (forall_mem_range_map fun j hj ↦ hb j (by omega))
    (forall_mem_range_map fun i hi ↦ hb (m + i) (by omega))

/-- `1`-indexed shifted form of Khintchine's lower bound for `cfDen`. -/
theorem cfDen_shift_mul_le {a : ℕ → R} {m n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m + n → 0 ≤ a j) :
    cfDen (fun i ↦ a (i + 1)) m * cfDen (fun i ↦ a (m + i + 1)) n ≤
      cfDen (fun i ↦ a (i + 1)) (m + n) := by
  simpa only [Nat.add_assoc] using cfDen_mul_le (b := fun i ↦ a (i + 1)) (m := m) (n := n)
    fun j hj ↦ ha (j + 1) (by omega) (by omega)

/-- `1`-indexed shifted form of Khintchine's upper bound for `cfDen`. -/
theorem cfDen_shift_add_le_two_mul {a : ℕ → R} {m n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m + n → 1 ≤ a j) :
    cfDen (fun i ↦ a (i + 1)) (m + n) ≤
      2 * (cfDen (fun i ↦ a (i + 1)) m * cfDen (fun i ↦ a (m + i + 1)) n) := by
  simpa only [Nat.add_assoc] using cfDen_add_le_two_mul (b := fun i ↦ a (i + 1)) (m := m) (n := n)
    fun j hj ↦ ha (j + 1) (by omega) (by omega)

/-- Product lower bound for `cfDen`: `∏ i ∈ Finset.range n, b i ≤ cfDen b n`. -/
theorem prod_le_cfDen {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 0 ≤ b j) :
    ∏ i ∈ Finset.range n, b i ≤ cfDen b n := by
  rw [cfDen_eq_continuant, prod_finset_range_eq_list_map]
  exact prod_le_continuant (forall_mem_range_map hb)

/-- Product upper bound for `cfDen`: `cfDen b n ≤ ∏ i ∈ Finset.range n, (b i + 1)`. -/
theorem cfDen_le_prod_add_one {b : ℕ → R} {n : ℕ} (hb : ∀ j < n, 0 ≤ b j) :
    cfDen b n ≤ ∏ i ∈ Finset.range n, (b i + 1) := by
  rw [cfDen_eq_continuant, prod_finset_range_eq_list_map]
  have h := continuant_le_prod_add_one (forall_mem_range_map hb)
  rwa [List.map_map] at h
end OrderedCommSemiring

/-! ### Wu's Single-Digit Deletion and Insertion Bounds -/

section WuSemiring
variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  [ExistsAddOfLE R] [AddLeftReflectLE R]

/-- **Wu's single-digit insertion lower bound** (division-free): over any ordered commutative
semiring `R` with additive differences (`ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℝ≥0`), if `1 ≤ a` and `1 ≤ u, v`,
then `(a + 1) * K(u ++ v) ≤ 2 * K(u ++ a :: v)`. -/
theorem mul_continuant_le_two_mul_insert {u v : List R} {a : R}
    (ha : 1 ≤ a) (hu : ∀ x ∈ u, 1 ≤ x) (hv : ∀ x ∈ v, 1 ≤ x) :
    (a + 1) * continuant (u ++ v) ≤ 2 * continuant (u ++ a :: v) := by
  obtain ⟨t, ht0, rfl⟩ := exists_nonneg_add_of_le ha
  have hu0 : ∀ x ∈ u, 0 ≤ x := fun x hx ↦ zero_le_one.trans (hu x hx)
  have hv0 : ∀ x ∈ v, 0 ≤ x := fun x hx ↦ zero_le_one.trans (hv x hx)
  set A := continuant u; set B := continuantMatrix u 0 1
  set C := continuant v; set D := continuantMatrix v 1 0
  have hA0 : 0 ≤ A := continuant_nonneg hu0
  have hB0 : 0 ≤ B := continuantMatrix_nonneg hu0 0 1
  have hD0 : 0 ≤ D := continuantMatrix_nonneg hv0 1 0
  have hDC : D ≤ C := continuantMatrix_one_zero_le hv
  have h20 : (0 : R) ≤ 2 := by rw [← one_add_one_eq_two]; exact add_nonneg zero_le_one zero_le_one
  have h1 : t * (B * D) ≤ t * (A * C) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (continuantMatrix_zero_one_le hu) hDC hD0 hA0) ht0
  have h2 : 2 * (B * D) ≤ 2 * (B * C) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDC hB0) h20
  rw [continuant_insert_eq, continuant_append]
  calc (1 + t + 1) * (A * C + B * D)
      = (2 * (A * C) + t * (A * C) + t * (B * D)) + 2 * (B * D) := by ring
    _ ≤ (2 * (A * C) + t * (A * C) + t * (A * C)) + 2 * (B * C) :=
        add_le_add (add_le_add le_rfl h1) h2
    _ ≤ (2 * (A * C) + t * (A * C) + t * (A * C) + 2 * (B * C)) + 2 * (A * D) :=
        le_add_of_nonneg_right (mul_nonneg h20 (mul_nonneg hA0 hD0))
    _ = 2 * (A * (1 + t) * C + B * C + A * D) := by ring

/-- **Wu's single-digit insertion upper bound**: if `0 ≤ a` and `1 ≤ u, v`, then
`K(u ++ a :: v) ≤ (a + 1) * K(u ++ v)`. -/
theorem continuant_insert_le {u v : List R} {a : R}
    (ha : 0 ≤ a) (hu : ∀ x ∈ u, 1 ≤ x) (hv : ∀ x ∈ v, 1 ≤ x) :
    continuant (u ++ a :: v) ≤ (a + 1) * continuant (u ++ v) := by
  have hu0 : ∀ x ∈ u, 0 ≤ x := fun x hx ↦ zero_le_one.trans (hu x hx)
  have hv0 : ∀ x ∈ v, 0 ≤ x := fun x hx ↦ zero_le_one.trans (hv x hx)
  set A := continuant u; set B := continuantMatrix u 0 1
  set C := continuant v; set D := continuantMatrix v 1 0
  obtain ⟨x, hx0, hA⟩ := exists_nonneg_add_of_le (continuantMatrix_zero_one_le hu)
  obtain ⟨y, hy0, hC⟩ := exists_nonneg_add_of_le (continuantMatrix_one_zero_le hv)
  have hcross : B * C + A * D ≤ A * C + B * D := by
    change B + x = A at hA; change D + y = C at hC
    rw [show A * C + B * D = B * C + A * D + x * y by rw [← hA, ← hC]; ring]
    exact le_add_of_nonneg_right (mul_nonneg hx0 hy0)
  have haBD : 0 ≤ a * (B * D) :=
    mul_nonneg ha (mul_nonneg (continuantMatrix_nonneg hu0 0 1) (continuantMatrix_nonneg hv0 1 0))
  rw [continuant_insert_eq, continuant_append]
  calc A * a * C + B * C + A * D
      = a * (A * C) + (B * C + A * D) := by ring
    _ ≤ a * (A * C) + (A * C + B * D) := add_le_add le_rfl hcross
    _ ≤ a * (A * C) + (A * C + B * D) + a * (B * D) := le_add_of_nonneg_right haBD
    _ = (a + 1) * (A * C + B * D) := by ring

/-- Indexed `List.eraseIdx` form of Wu's lower bound: `(l[k] + 1) * K(l.eraseIdx k) ≤ 2 * K(l)`. -/
theorem mul_continuant_eraseIdx_le {l : List R} (hl : ∀ x ∈ l, 1 ≤ x)
    {k : ℕ} (hk : k < l.length) :
    (l[k] + 1) * continuant (l.eraseIdx k) ≤ 2 * continuant l := by
  obtain ⟨hsplit, herase⟩ := split_eraseIdx l hk
  have h := mul_continuant_le_two_mul_insert (u := l.take k) (v := l.drop (k + 1))
    (hl l[k] (List.getElem_mem hk))
    (fun x hx ↦ hl x (List.mem_of_mem_take hx)) (fun x hx ↦ hl x (List.mem_of_mem_drop hx))
  rwa [← hsplit, ← herase] at h

/-- Indexed `List.eraseIdx` form of Wu's upper bound: `K(l) ≤ (l[k] + 1) * K(l.eraseIdx k)`. -/
theorem continuant_le_mul_continuant_eraseIdx {l : List R} (hl : ∀ x ∈ l, 1 ≤ x)
    {k : ℕ} (hk : k < l.length) :
    continuant l ≤ (l[k] + 1) * continuant (l.eraseIdx k) := by
  obtain ⟨hsplit, herase⟩ := split_eraseIdx l hk
  have h := continuant_insert_le (u := l.take k) (v := l.drop (k + 1))
    (zero_le_one.trans (hl l[k] (List.getElem_mem hk)))
    (fun x hx ↦ hl x (List.mem_of_mem_take hx)) (fun x hx ↦ hl x (List.mem_of_mem_drop hx))
  rwa [← hsplit, ← herase] at h

/-- **Wu's single-digit deletion lower bound for `cfDen`** (division-free). -/
theorem mul_cfDen_delete_le {b : ℕ → R} {k n : ℕ} (hb : ∀ j < n, 1 ≤ b j) (hk : k < n) :
    (b k + 1) * cfDen (fun j ↦ if j < k then b j else b (j + 1)) (n - 1) ≤ 2 * cfDen b n := by
  rw [cfDen_eq_continuant, cfDen_eq_continuant, range_map_delete b hk]
  have h := mul_continuant_eraseIdx_le (forall_mem_range_map hb) (k := k) (by simpa using hk)
  simpa only [List.getElem_map, List.getElem_range] using h

/-- **Wu's single-digit deletion upper bound for `cfDen`**. -/
theorem cfDen_le_mul_cfDen_delete {b : ℕ → R} {k n : ℕ} (hb : ∀ j < n, 1 ≤ b j) (hk : k < n) :
    cfDen b n ≤ (b k + 1) * cfDen (fun j ↦ if j < k then b j else b (j + 1)) (n - 1) := by
  rw [cfDen_eq_continuant, cfDen_eq_continuant, range_map_delete b hk]
  have h := continuant_le_mul_continuant_eraseIdx (forall_mem_range_map hb) (k := k)
    (by simpa using hk)
  simpa only [List.getElem_map, List.getElem_range] using h
end WuSemiring

section WuField
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Wu's single-digit deletion lemma** (insertion ratio form) over any ordered field `K`:
`(a + 1) / 2 ≤ K(u ++ a :: v) / K(u ++ v) ≤ a + 1` (with `0 < K(u ++ v)`). -/
theorem continuant_insert_div_bounds {u v : List K} {a : K}
    (ha : 1 ≤ a) (hu : ∀ x ∈ u, 1 ≤ x) (hv : ∀ x ∈ v, 1 ≤ x) :
    (a + 1) / 2 ≤ continuant (u ++ a :: v) / continuant (u ++ v) ∧
      continuant (u ++ a :: v) / continuant (u ++ v) ≤ a + 1 := by
  have hpos : 0 < continuant (u ++ v) :=
    continuant_pos fun x hx ↦ (List.mem_append.mp hx).elim (hu x) (hv x)
  refine ⟨?_, (div_le_iff₀ hpos).mpr (continuant_insert_le (zero_le_one.trans ha) hu hv)⟩
  have hmul := mul_continuant_le_two_mul_insert ha hu hv
  rw [div_le_div_iff₀ (by norm_num : (0 : K) < 2) hpos]; linarith

/-- **Wu's single-digit deletion lemma** (`List.eraseIdx` ratio form) over any ordered field `K`:
`(l[k] + 1) / 2 ≤ K(l) / K(l.eraseIdx k) ≤ l[k] + 1` for `k < l.length`. -/
theorem continuant_div_eraseIdx_bounds {l : List K} (hl : ∀ x ∈ l, 1 ≤ x)
    {k : ℕ} (hk : k < l.length) :
    (l[k] + 1) / 2 ≤ continuant l / continuant (l.eraseIdx k) ∧
      continuant l / continuant (l.eraseIdx k) ≤ l[k] + 1 := by
  obtain ⟨hsplit, herase⟩ := split_eraseIdx l hk
  have h := continuant_insert_div_bounds (u := l.take k) (v := l.drop (k + 1))
    (hl l[k] (List.getElem_mem hk))
    (fun x hx ↦ hl x (List.mem_of_mem_take hx)) (fun x hx ↦ hl x (List.mem_of_mem_drop hx))
  rwa [← hsplit, ← herase] at h

/-- Division form of Wu's single-digit deletion lemma for `cfDen` over an ordered field `K`. -/
theorem cfDen_div_delete_bounds {b : ℕ → K} {k n : ℕ} (hb : ∀ j < n, 1 ≤ b j) (hk : k < n) :
    (b k + 1) / 2 ≤ cfDen b n / cfDen (fun j ↦ if j < k then b j else b (j + 1)) (n - 1) ∧
      cfDen b n / cfDen (fun j ↦ if j < k then b j else b (j + 1)) (n - 1) ≤ b k + 1 := by
  rw [cfDen_eq_continuant, cfDen_eq_continuant, range_map_delete b hk]
  have h := continuant_div_eraseIdx_bounds (forall_mem_range_map hb) (k := k) (by simpa using hk)
  simpa only [List.getElem_map, List.getElem_range] using h
end WuField

section WuNatReal
/-- Real ratio form of Wu's insertion lemma for natural-number continuants:
`((a : ℝ) + 1) / 2 ≤ ((K(u ++ a :: v) : ℕ) : ℝ) / ((K(u ++ v) : ℕ) : ℝ) ≤ a + 1`. -/
theorem continuant_insert_div_bounds_nat_real {u v : List ℕ} {a : ℕ}
    (ha : 1 ≤ a) (hu : ∀ x ∈ u, 1 ≤ x) (hv : ∀ x ∈ v, 1 ≤ x) :
    ((a : ℝ) + 1) / 2 ≤ ((continuant (u ++ a :: v) : ℕ) : ℝ) / ((continuant (u ++ v) : ℕ) : ℝ) ∧
      ((continuant (u ++ a :: v) : ℕ) : ℝ) / ((continuant (u ++ v) : ℕ) : ℝ) ≤ (a : ℝ) + 1 := by
  have hmap (w : List ℕ) : ((continuant w : ℕ) : ℝ) = continuant (w.map (Nat.castRingHom ℝ)) :=
    map_continuant (Nat.castRingHom ℝ) w
  rw [hmap (u ++ a :: v), hmap (u ++ v), List.map_append, List.map_cons, List.map_append]
  have h := continuant_insert_div_bounds (K := ℝ)
    (u := u.map (Nat.castRingHom ℝ)) (v := v.map (Nat.castRingHom ℝ)) (a := (a : ℝ))
    (Nat.one_le_cast.mpr ha)
    (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨n, hn, rfl⟩; exact Nat.one_le_cast.mpr (hu n hn))
    (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨n, hn, rfl⟩; exact Nat.one_le_cast.mpr (hv n hn))
  simpa using h

/-- Real ratio form of Wu's deletion lemma (`List.eraseIdx`) for natural-number continuants:
`((l[k] : ℝ) + 1) / 2 ≤ ((K(l) : ℕ) : ℝ) / ((K(l.eraseIdx k) : ℕ) : ℝ) ≤ l[k] + 1`. -/
theorem continuant_div_eraseIdx_bounds_nat_real {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x)
    {k : ℕ} (hk : k < l.length) :
    ((l[k] : ℝ) + 1) / 2 ≤ ((continuant l : ℕ) : ℝ) / ((continuant (l.eraseIdx k) : ℕ) : ℝ) ∧
      ((continuant l : ℕ) : ℝ) / ((continuant (l.eraseIdx k) : ℕ) : ℝ) ≤ (l[k] : ℝ) + 1 := by
  obtain ⟨hsplit, herase⟩ := split_eraseIdx l hk
  have h := continuant_insert_div_bounds_nat_real (u := l.take k) (v := l.drop (k + 1))
    (hl l[k] (List.getElem_mem hk))
    (fun x hx ↦ hl x (List.mem_of_mem_take hx)) (fun x hx ↦ hl x (List.mem_of_mem_drop hx))
  rwa [← hsplit, ← herase] at h
end WuNatReal

/-! ### Sharpness, Non-Vacuity, and Counterexample Witnesses -/

section Witnesses

/-- Concrete sharpness witness for Khintchine's concatenation bounds on `ℕ`:
`u = [1], v = [1]` attains factor `2` and `u = [], v = [3]` attains equality on the lower bound. -/
theorem khintchine_concat_sharp_witness :
    continuant (([1] : List ℕ) ++ [1]) = 2 * (continuant ([1] : List ℕ) * continuant [1]) ∧
      continuant (([] : List ℕ) ++ [3]) = continuant ([] : List ℕ) * continuant [3] :=
  ⟨by norm_num, by norm_num⟩

/-- Concrete sharpness witness for Wu's single-digit deletion bounds on `ℝ` and `ℕ`:
`(1 + 1) / 2 = K([1]) / K([])`, `K([a, 1]) = (a + 1) * K([1])`, and active instantiation of the
`ℕ` semiring bounds on `[2, 3, 4]`. -/
theorem wu_bounds_sharp_witness :
    ((1 : ℝ) + 1) / 2 = continuant ([1] : List ℝ) / continuant ([] : List ℝ) ∧
      continuant ([5, 1] : List ℝ) / continuant ([1] : List ℝ) = (5 : ℝ) + 1 ∧
      (∀ a : ℕ, continuant ([a, 1] : List ℕ) = (a + 1) * continuant ([1] : List ℕ)) ∧
      ((3 + 1) * continuant (([2] : List ℕ) ++ [4]) ≤
          2 * continuant (([2] : List ℕ) ++ 3 :: [4]) ∧
        continuant (([2] : List ℕ) ++ 3 :: [4]) ≤
          (3 + 1) * continuant (([2] : List ℕ) ++ [4])) :=
  ⟨by norm_num, by norm_num, fun a ↦ by simp,
    mul_continuant_le_two_mul_insert (by omega) (by simp) (by simp),
    continuant_insert_le (Nat.zero_le 3) (by simp) (by simp)⟩

/-- **Sharpness of `1 ≤ a` in Wu's lower bound**: dropping `1 ≤ a` breaks the lower bound on `ℝ`. -/
theorem exists_wu_lower_fail_of_lt_one :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      continuant ([] ++ a :: []) / continuant (([] : List ℝ) ++ []) < (a + 1) / 2 :=
  ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩

/-- **Sharpness of `1 ≤` in Khintchine's upper bound**: zero entries break
`K(u ++ v) ≤ 2 * (K(u) * K(v))` on `ℕ` (witnessed by `u = [0]`, `v = [0]`). -/
theorem exists_khintchine_upper_fail_of_zero :
    ∃ u v : List ℕ, 2 * (continuant u * continuant v) < continuant (u ++ v) :=
  ⟨[0], [0], by norm_num⟩

/-- Concrete sharpness witness for `2 ^ (n / 2) ≤ continuant l` at `n = 2` (`l = [1, 1]`)
together with a concrete `cfDen` evaluation on `[1, 2, 3, 4]` using `cfDen_eq_continuant`. -/
theorem two_pow_half_sharp_witness :
    (2 : ℕ) ^ (([1, 1] : List ℕ).length / 2) = continuant ([1, 1] : List ℕ) ∧
      cfDen (fun i : ℕ ↦ i + 1) 4 = 43 :=
  ⟨by norm_num, by rw [cfDen_eq_continuant]; norm_num [List.range_succ]⟩

private def upperShiftMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | _, _ => 0

private def lowerShiftMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 1, 0 => 1 | _, _ => 0

/-- **Sharpness of commutativity in `cfDen_eq_continuant`**: on `Matrix (Fin 2) (Fin 2) ℤ`,
there exists a sequence `b` with `cfDen b 2 ≠ continuant ((List.range 2).map b)`. -/
theorem exists_cfDen_ne_continuant_matrix :
    ∃ b : ℕ → Matrix (Fin 2) (Fin 2) ℤ, cfDen b 2 ≠ continuant ((List.range 2).map b) := by
  let b : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun | 0 => upperShiftMat | _ => lowerShiftMat
  refine ⟨b, fun h ↦ ?_⟩
  have h00 := congrArg (fun M ↦ M 0 0) h
  simp [b, List.range_succ, upperShiftMat, lowerShiftMat, Matrix.mul_apply, Fin.sum_univ_two] at h00
end Witnesses
end GenContFract
