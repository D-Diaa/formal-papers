module

public import PaperLib.Computability.Primrec.Arithmetic
public import Mathlib.Computability.Primrec.List

/-!
# The Grzegorczyk Hierarchy, Growth Bounds, Strict Separation, and Exhaustion

Multivariate Grzegorczyk subrecursive classes `Nat.GrzegorczykRec k` (`ℰ_k^{(m)}`) across all
levels `k : ℕ` and arities `m : ℕ` on `List.Vector ℕ m`, bounded primitive recursion, low-level
closure under truncated subtraction, branching, and bounded zero-minimization, sharp growth bounds
at every level, the full strict unary hierarchy `ℰ_k^{(1)} ⊂ ℰ_{k + 1}^{(1)}` across all `k : ℕ`,
and exhaustion of `Nat.Primrec'` and `Primrec` (`⋃ k, ℰ_k = 𝒫ℛ`).

## Main declarations

- `List.Vector.supNorm`, `List.Vector.supNorm_def`, `List.Vector.supNorm_nil`,
  `List.Vector.supNorm_cons`, `List.Vector.supNorm_zero_eq_zero`, `List.Vector.supNorm_singleton`,
  `List.Vector.get_le_supNorm`, `List.Vector.head_le_supNorm`, `List.Vector.supNorm_tail_le`,
  `List.Vector.supNorm_ofFn_le_iff`, `List.Vector.supNorm_ofFn_lt`.
- `Nat.grzegorczykTower`, `Nat.grzegorczykTower_def`, `Nat.grzegorczykTower_zero`,
  `Nat.grzegorczykTower_succ`, `Nat.grzegorczykGen`, `Nat.grzegorczykGen_def`,
  `Nat.grzegorczykGen_zero`, `Nat.grzegorczykGen_one`, `Nat.grzegorczykGen_two`,
  `Nat.grzegorczykGen_add_three`, `Nat.GrzegorczykRec`, `Nat.GrzegorczykRec₁`,
  `Nat.grzegorczykRec₁_def`, `Nat.grzegorczykRec₁_iff`, `Nat.GrzegorczykRec₂`,
  `Nat.grzegorczykRec₂_def`, `Nat.grzegorczykRec₂_iff`.
- `Nat.strictMono_grzegorczykTower`, `Nat.monotone_grzegorczykTower`,
  `Nat.sq_add_two_le_grzegorczykTower`, `Nat.two_mul_add_two_lt_grzegorczykTower`,
  `Nat.lt_grzegorczykTower_self`, `Nat.strictMono_iterate_grzegorczykTower`,
  `Nat.monotone_iterate_grzegorczykTower`, `Nat.strictMono_iterate_grzegorczykTower_left`,
  `Nat.le_iterate_grzegorczykTower_self`, `Nat.two_mul_iterate_lt_iterate_grzegorczykTower_succ`,
  `Nat.sq_iterate_lt_iterate_grzegorczykTower_succ`,
  `Nat.two_pow_succ_le_iterate_grzegorczykTower`, `Nat.grzegorczykTower_lt_succ`,
  `Nat.grzegorczykTower_le_succ`, `Nat.monotone_grzegorczykTower_left`,
  `Nat.primrec_grzegorczykTower`, `Nat.primrec₂_grzegorczykGen`,
  `Nat.GrzegorczykRec.to_primrec'`, `Nat.GrzegorczykRec.primrec`,
  `Nat.GrzegorczykRec₁.primrec`, `Nat.GrzegorczykRec₂.primrec`.
- `Nat.GrzegorczykRec.of_eq`, `Nat.GrzegorczykRec.const`, `Nat.GrzegorczykRec.head`,
  `Nat.GrzegorczykRec.tail`, `Nat.GrzegorczykRec.Vec`, `Nat.GrzegorczykRec.vec_def`,
  `Nat.GrzegorczykRec.vec_iff`, `Nat.GrzegorczykRec.nil`, `Nat.GrzegorczykRec.cons`,
  `Nat.GrzegorczykRec.idv`, `Nat.GrzegorczykRec.comp'`, `Nat.GrzegorczykRec.comp₁`,
  `Nat.GrzegorczykRec.comp₂`, `Nat.GrzegorczykRec₁.comp₁`, `Nat.GrzegorczykRec₂.comp₂`,
  `Nat.GrzegorczykRec.of_boundedPrec`, `Nat.GrzegorczykRec₁.of_boundedPrec`,
  `Nat.GrzegorczykRec₂.of_boundedPrec_step`, `Nat.GrzegorczykRec.boundedPrec'`,
  `Nat.GrzegorczykRec.pred`, `Nat.GrzegorczykRec.sub`,
  `Nat.GrzegorczykRec.mono_succ`, `Nat.GrzegorczykRec.mono`, `Nat.GrzegorczykRec₁.mono_succ`,
  `Nat.GrzegorczykRec₁.mono`, `Nat.GrzegorczykRec₂.mono`, `Nat.GrzegorczykRec.max`,
  `Nat.GrzegorczykRec.condZero`, `Nat.GrzegorczykRec.if_lt`, `Nat.GrzegorczykRec.min`,
  `Nat.GrzegorczykRec.boundedMinZero`, `Nat.GrzegorczykRec.supNorm`,
  `Nat.GrzegorczykRec.add`, `Nat.GrzegorczykRec.mul`,
  `Nat.GrzegorczykRec.exists_le_supNorm_add`, `Nat.GrzegorczykRec.exists_le_mul_supNorm_add`,
  `Nat.GrzegorczykRec.exists_le_supNorm_add_two_pow`,
  `Nat.GrzegorczykRec.exists_lt_iterate_grzegorczykTower`,
  `Nat.GrzegorczykRec₁.exists_le_add`, `Nat.GrzegorczykRec₁.exists_le_linear`,
  `Nat.GrzegorczykRec₁.exists_le_pow`, `Nat.GrzegorczykRec₁.exists_lt_iterate_grzegorczykTower`,
  `Nat.grzegorczykRec₁_double`, `Nat.not_grzegorczykRec₁_zero_double`,
  `Nat.grzegorczykRec₁_sq_succ`, `Nat.not_grzegorczykRec₁_one_sq_succ`,
  `Nat.grzegorczykRec₁_three_tower_one`, `Nat.grzegorczykRec₁_two_pow`,
  `Nat.not_grzegorczykRec₁_two_two_pow`, `Nat.not_grzegorczykRec₁_two_tower_one`,
  `Nat.grzegorczykRec₁_tower`, `Nat.not_grzegorczykRec₁_tower`, `Nat.ssubset_grzegorczykRec₁`,
  `Nat.exists_grzegorczykRec_iff_primrec'`, `Nat.iUnion_grzegorczykRec_eq_primrec'`,
  `Nat.exists_grzegorczykRec₁_iff_primrec`, `Nat.iUnion_grzegorczykRec₁_eq_primrec`,
  `Nat.exists_grzegorczykRec`, `Nat.exists_not_grzegorczykRec`, `Nat.exists_grzegorczykRec₁`,
  `Nat.exists_not_grzegorczykRec₁`, `Nat.exists_grzegorczykRec₂`,
  `Nat.exists_not_grzegorczykRec₂`, `Nat.GrzegorczykRec.exists_vec`,
  `Nat.GrzegorczykRec.exists_not_vec`.
-/

@[expose] public section

namespace List.Vector

private lemma foldr_max_le_iff {l : List ℕ} {b : ℕ} : l.foldr max 0 ≤ b ↔ ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- The infinity (maximum) norm `‖v‖_∞` of `v : List.Vector ℕ m` (`0` on the empty vector). -/
def supNorm {m : ℕ} (v : List.Vector ℕ m) : ℕ := v.toList.foldr max 0

/-- Definitional unfolding of `List.Vector.supNorm`. -/
theorem supNorm_def {m : ℕ} (v : List.Vector ℕ m) : v.supNorm = v.toList.foldr max 0 := (rfl)

/-- The infinity norm of the empty vector is `0`. -/
@[simp, grind =]
theorem supNorm_nil : (nil : List.Vector ℕ 0).supNorm = 0 := (rfl)

/-- Prepending `x` to `v` updates the infinity norm by taking `max x v.supNorm`. -/
@[simp, grind =]
theorem supNorm_cons {m : ℕ} (x : ℕ) (v : List.Vector ℕ m) :
    (x ::ᵥ v).supNorm = max x v.supNorm := by simp [supNorm, toList_cons]

/-- Every `0`-ary natural-number vector has infinity norm `0`. -/
theorem supNorm_zero_eq_zero (v : List.Vector ℕ 0) : v.supNorm = 0 := by rw [v.eq_nil, supNorm_nil]

/-- The infinity norm of a singleton vector equals its head entry. -/
@[simp, grind =]
theorem supNorm_singleton (v : List.Vector ℕ 1) : v.supNorm = v.head := by
  rw [supNorm, toList_singleton]; simp

/-- Every coordinate of a vector is bounded by its infinity norm. -/
@[simp]
theorem get_le_supNorm {m : ℕ} (v : List.Vector ℕ m) (i : Fin m) :
    v.get i ≤ v.supNorm := by
  rw [supNorm, get_eq_get_toList]
  exact foldr_max_le_iff.1 le_rfl _ (List.get_mem v.toList _)

/-- The head entry of a nonempty vector is bounded by its infinity norm. -/
theorem head_le_supNorm {m : ℕ} (v : List.Vector ℕ (m + 1)) : v.head ≤ v.supNorm := by
  simpa only [get_zero] using get_le_supNorm v 0

/-- Taking the tail of a nonempty vector does not increase its infinity norm. -/
theorem supNorm_tail_le {m : ℕ} (v : List.Vector ℕ (m + 1)) : v.tail.supNorm ≤ v.supNorm := by
  conv_rhs => rw [← cons_head_tail v]
  exact le_max_right v.head v.tail.supNorm

/-- The infinity norm of `List.Vector.ofFn g` is at most `b` iff every coordinate is at most `b`. -/
@[simp, grind =]
theorem supNorm_ofFn_le_iff {m : ℕ} (g : Fin m → ℕ) (b : ℕ) :
    (ofFn g).supNorm ≤ b ↔ ∀ i, g i ≤ b := by
  rw [supNorm, toList_ofFn, foldr_max_le_iff]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

/-- If `0 < b` and every coordinate of `g` is strictly below `b`, then `(ofFn g).supNorm < b`. -/
theorem supNorm_ofFn_lt {m : ℕ} {g : Fin m → ℕ} {b : ℕ} (hb : 0 < b) (hg : ∀ i, g i < b) :
    (ofFn g).supNorm < b := by
  have hle := (supNorm_ofFn_le_iff g (b - 1)).2 fun i ↦ Nat.le_sub_one_of_lt (hg i); omega

end List.Vector

namespace Nat

private lemma exists_forall_of_monotone {n : ℕ} {P : Fin n → ℕ → Prop}
    (hmono : ∀ i {a b : ℕ}, a ≤ b → P i a → P i b) (hP : ∀ i, ∃ c, P i c) :
    ∃ C, ∀ i, P i C := by
  choose c hc using hP
  exact ⟨(List.Vector.ofFn c).supNorm, fun i ↦
    hmono i (by simpa using (List.Vector.ofFn c).get_le_supNorm i) (hc i)⟩

/-! ### Grzegorczyk Generators, Multivariate Subrecursive Classes, and Towers -/

/-- Auxiliary superquadratic Grzegorczyk tower `E_0(x) = (x + 1)^2 + 2`,
`E_{r + 1}(x) = E_r^{[x + 1]}(2)`. -/
def grzegorczykTower : ℕ → ℕ → ℕ
  | 0, x => (x + 1) ^ 2 + 2
  | r + 1, x => (grzegorczykTower r)^[x + 1] 2

/-- Definitional unfolding of `Nat.grzegorczykTower`. -/
theorem grzegorczykTower_def (r x : ℕ) :
    grzegorczykTower r x =
      match r with | 0 => (x + 1) ^ 2 + 2 | r + 1 => (grzegorczykTower r)^[x + 1] 2 := by
  cases r <;> rfl

/-- Level `0` of the auxiliary Grzegorczyk tower evaluates to `(x + 1) ^ 2 + 2`. -/
@[simp, grind =]
theorem grzegorczykTower_zero (x : ℕ) :
    grzegorczykTower 0 x = (x + 1) ^ 2 + 2 := (rfl)

/-- Level `r + 1` of the auxiliary Grzegorczyk tower iterates level `r` `x + 1` times from `2`. -/
@[simp, grind =]
theorem grzegorczykTower_succ (r x : ℕ) :
    grzegorczykTower (r + 1) x = (grzegorczykTower r)^[x + 1] 2 := (rfl)

/-- Binary Grzegorczyk bounding generators `G_k : ℕ → ℕ → ℕ`. -/
def grzegorczykGen : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => max x y + 1
  | 1, x, y => x + y
  | 2, x, y => (x + 1) * (y + 1)
  | r + 3, x, y => grzegorczykTower (r + 1) (max x y)

/-- Definitional unfolding of `Nat.grzegorczykGen`. -/
theorem grzegorczykGen_def (k x y : ℕ) :
    grzegorczykGen k x y =
      match k with
      | 0 => max x y + 1 | 1 => x + y | 2 => (x + 1) * (y + 1)
      | r + 3 => grzegorczykTower (r + 1) (max x y) := by rcases k with _ | _ | _ | r <;> rfl

/-- The level-`0` Grzegorczyk generator is `max x y + 1`. -/
@[simp, grind =]
theorem grzegorczykGen_zero (x y : ℕ) : grzegorczykGen 0 x y = max x y + 1 := (rfl)

/-- The level-`1` Grzegorczyk generator is addition `x + y`. -/
@[simp, grind =]
theorem grzegorczykGen_one (x y : ℕ) : grzegorczykGen 1 x y = x + y := (rfl)

/-- The level-`2` Grzegorczyk generator is `(x + 1) * (y + 1)`. -/
@[simp, grind =]
theorem grzegorczykGen_two (x y : ℕ) :
    grzegorczykGen 2 x y = (x + 1) * (y + 1) := (rfl)

/-- For `r : ℕ`, the level-`(r + 3)` Grzegorczyk generator is
`grzegorczykTower (r + 1) (max x y)`. -/
@[simp, grind =]
theorem grzegorczykGen_add_three (r x y : ℕ) :
    grzegorczykGen (r + 3) x y = grzegorczykTower (r + 1) (max x y) := (rfl)

/-- Multivariate `k`-th Grzegorczyk hierarchy class `ℰ_k^{(m)}` on `List.Vector ℕ m`. -/
inductive GrzegorczykRec (k : ℕ) : ∀ {m : ℕ}, (List.Vector ℕ m → ℕ) → Prop
  /-- The `0`-ary constant zero function belongs to `ℰ_k^{(0)}`. -/
  | zero : @GrzegorczykRec k 0 fun _ ↦ 0
  /-- The unary successor function belongs to `ℰ_k^{(1)}`. -/
  | succ : @GrzegorczykRec k 1 fun v ↦ v.head + 1
  /-- Every `m`-ary coordinate projection belongs to `ℰ_k^{(m)}`. -/
  | get {m : ℕ} (i : Fin m) : @GrzegorczykRec k m fun v ↦ v.get i
  /-- The `k`-th binary Grzegorczyk generator belongs to `ℰ_k^{(2)}`. -/
  | gen : @GrzegorczykRec k 2 fun v ↦ grzegorczykGen k v.head v.tail.head
  /-- Multivariate substitution closure of `ℰ_k`. -/
  | comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ) :
      GrzegorczykRec k f → (∀ i, GrzegorczykRec k (g i)) →
        GrzegorczykRec k fun v ↦ f (List.Vector.ofFn fun i ↦ g i v)
  /-- Bounded primitive recursion closure of `ℰ_k`. -/
  | boundedPrec {m : ℕ} {f : List.Vector ℕ m → ℕ} {g : List.Vector ℕ (m + 2) → ℕ}
      {B : List.Vector ℕ (m + 1) → ℕ} :
      @GrzegorczykRec k m f → @GrzegorczykRec k (m + 2) g → @GrzegorczykRec k (m + 1) B →
        (∀ v : List.Vector ℕ (m + 1),
          (v.head.rec (f v.tail) fun y IH ↦ g (y ::ᵥ IH ::ᵥ v.tail)) ≤ B v) →
        @GrzegorczykRec k (m + 1) fun v ↦
          v.head.rec (f v.tail) fun y IH ↦ g (y ::ᵥ IH ::ᵥ v.tail)

/-- Unary specialization `ℰ_k^{(1)}` of the `k`-th Grzegorczyk hierarchy level. -/
def GrzegorczykRec₁ (k : ℕ) (f : ℕ → ℕ) : Prop := @GrzegorczykRec k 1 fun v ↦ f v.head

/-- Definitional unfolding of `Nat.GrzegorczykRec₁`. -/
theorem grzegorczykRec₁_def (k : ℕ) (f : ℕ → ℕ) :
    GrzegorczykRec₁ k f = @GrzegorczykRec k 1 fun v ↦ f v.head := (rfl)

/-- Unfolding characterization of `Nat.GrzegorczykRec₁` in terms of `Nat.GrzegorczykRec`. -/
@[simp, grind =]
theorem grzegorczykRec₁_iff {k : ℕ} {f : ℕ → ℕ} :
    GrzegorczykRec₁ k f ↔ @GrzegorczykRec k 1 fun v ↦ f v.head := Iff.rfl

/-- Binary specialization `ℰ_k^{(2)}` of the `k`-th Grzegorczyk hierarchy level. -/
def GrzegorczykRec₂ (k : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  @GrzegorczykRec k 2 fun v ↦ f v.head v.tail.head

/-- Definitional unfolding of `Nat.GrzegorczykRec₂`. -/
theorem grzegorczykRec₂_def (k : ℕ) (f : ℕ → ℕ → ℕ) :
    GrzegorczykRec₂ k f = @GrzegorczykRec k 2 fun v ↦ f v.head v.tail.head := (rfl)

/-- Unfolding characterization of `Nat.GrzegorczykRec₂` in terms of `Nat.GrzegorczykRec`. -/
@[simp, grind =]
theorem grzegorczykRec₂_iff {k : ℕ} {f : ℕ → ℕ → ℕ} :
    GrzegorczykRec₂ k f ↔ @GrzegorczykRec k 2 fun v ↦ f v.head v.tail.head := Iff.rfl

/-! ### Generator Monotonicity, Growth Estimates, and Primitive Recursiveness -/

private lemma quadratic_gt_double_add_two (x : ℕ) : 2 * x + 2 < (x + 1) ^ 2 + 2 := by
  have : (x + 1) ^ 2 + 2 = x ^ 2 + (2 * x + 3) := by ring
  omega

private lemma tower_lt_succ_of_props {r : ℕ} (hsm : StrictMono (grzegorczykTower r))
    (hsq : ∀ x, (x + 1) ^ 2 + 2 ≤ grzegorczykTower r x) (x : ℕ) :
    grzegorczykTower r x < grzegorczykTower (r + 1) x := by
  induction x with
  | zero =>
    simpa only [grzegorczykTower_succ, zero_add, Function.iterate_one] using hsm (by omega : 0 < 2)
  | succ x ihx =>
    have hxlt : x + 1 < grzegorczykTower (r + 1) x := by
      have := quadratic_gt_double_add_two x; have := hsq x; omega
    simpa only [grzegorczykTower_succ, Function.iterate_succ_apply'] using hsm hxlt

private theorem grzegorczykTower_core (r : ℕ) :
    StrictMono (grzegorczykTower r) ∧ ∀ x, (x + 1) ^ 2 + 2 ≤ grzegorczykTower r x := by
  induction r with
  | zero =>
    refine ⟨fun x y hxy ↦ ?_, fun _ ↦ le_rfl⟩
    simp only [grzegorczykTower_zero]
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_left (by omega : x + 1 < y + 1) (by omega)) 2
  | succ r ih =>
    obtain ⟨hsm, hsq⟩ := ih
    have hiter_c : ∀ z, StrictMono fun c ↦ (grzegorczykTower r)^[c] z := fun z ↦
      strictMono_nat_of_lt_succ fun c ↦ by
        rw [Function.iterate_succ_apply']
        have := quadratic_gt_double_add_two ((grzegorczykTower r)^[c] z)
        have := hsq ((grzegorczykTower r)^[c] z); omega
    have hsm' : StrictMono (grzegorczykTower (r + 1)) := fun x y hxy ↦ by
      simpa only [grzegorczykTower_succ] using hiter_c 2 (Nat.add_lt_add_right hxy 1)
    exact ⟨hsm', fun x ↦ (hsq x).trans (tower_lt_succ_of_props hsm hsq x).le⟩

/-- Every auxiliary tower function `grzegorczykTower r` is strictly increasing. -/
theorem strictMono_grzegorczykTower (r : ℕ) : StrictMono (grzegorczykTower r) :=
  (grzegorczykTower_core r).1

/-- Every auxiliary tower function `grzegorczykTower r` is monotone. -/
theorem monotone_grzegorczykTower (r : ℕ) : Monotone (grzegorczykTower r) :=
  (strictMono_grzegorczykTower r).monotone

/-- Every `grzegorczykTower r` dominates `(x + 1)^2 + 2`. -/
theorem sq_add_two_le_grzegorczykTower (r x : ℕ) :
    (x + 1) ^ 2 + 2 ≤ grzegorczykTower r x := (grzegorczykTower_core r).2 x

/-- Every `grzegorczykTower r` strictly dominates `2 * x + 2`. -/
theorem two_mul_add_two_lt_grzegorczykTower (r x : ℕ) : 2 * x + 2 < grzegorczykTower r x :=
  (quadratic_gt_double_add_two x).trans_le (sq_add_two_le_grzegorczykTower r x)

/-- Every `grzegorczykTower r` is strictly inflationary (`x < E_r(x)`). -/
theorem lt_grzegorczykTower_self (r x : ℕ) : x < grzegorczykTower r x := by
  have := two_mul_add_two_lt_grzegorczykTower r x; omega

/-- Every iterate `(grzegorczykTower r)^[c]` is strictly increasing in its argument. -/
theorem strictMono_iterate_grzegorczykTower (r c : ℕ) : StrictMono ((grzegorczykTower r)^[c]) :=
  (strictMono_grzegorczykTower r).iterate c

/-- Every iterate `(grzegorczykTower r)^[c]` is monotone in its argument. -/
theorem monotone_iterate_grzegorczykTower (r c : ℕ) : Monotone ((grzegorczykTower r)^[c]) :=
  (strictMono_iterate_grzegorczykTower r c).monotone

/-- For fixed `r` and `x`, `c ↦ (grzegorczykTower r)^[c] x` is strictly increasing. -/
theorem strictMono_iterate_grzegorczykTower_left (r x : ℕ) :
    StrictMono fun c ↦ (grzegorczykTower r)^[c] x :=
  strictMono_nat_of_lt_succ fun c ↦ by
    rw [Function.iterate_succ_apply']; exact lt_grzegorczykTower_self r _

/-- Iterating `grzegorczykTower r` never decreases the input. -/
theorem le_iterate_grzegorczykTower_self (r c x : ℕ) : x ≤ (grzegorczykTower r)^[c] x := by
  simpa only [Function.iterate_zero_apply] using
    (strictMono_iterate_grzegorczykTower_left r x).monotone (Nat.zero_le c)

/-- Each iteration of `grzegorczykTower r` strictly exceeds twice the previous iterate. -/
theorem two_mul_iterate_lt_iterate_grzegorczykTower_succ (r c x : ℕ) :
    2 * (grzegorczykTower r)^[c] x < (grzegorczykTower r)^[c + 1] x := by
  rw [Function.iterate_succ_apply']
  have := two_mul_add_two_lt_grzegorczykTower r ((grzegorczykTower r)^[c] x); omega

/-- Each iteration of `grzegorczykTower r` strictly exceeds `(y + 1)^2` for `y = E_r^{[c]}(x)`. -/
theorem sq_iterate_lt_iterate_grzegorczykTower_succ (r c x : ℕ) :
    ((grzegorczykTower r)^[c] x + 1) ^ 2 < (grzegorczykTower r)^[c + 1] x := by
  rw [Function.iterate_succ_apply']
  have := sq_add_two_le_grzegorczykTower r ((grzegorczykTower r)^[c] x); omega

/-- Iterating `grzegorczykTower r` from `2` grows at least as fast as `2 ^ (c + 1)`. -/
theorem two_pow_succ_le_iterate_grzegorczykTower (r c : ℕ) :
    2 ^ (c + 1) ≤ (grzegorczykTower r)^[c] 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    have := two_mul_iterate_lt_iterate_grzegorczykTower_succ r c 2
    have : 2 ^ (c + 2) = 2 * 2 ^ (c + 1) := by ring
    omega

/-- Pointwise strict growth `E_r(x) < E_{r + 1}(x)` across tower levels. -/
theorem grzegorczykTower_lt_succ (r x : ℕ) : grzegorczykTower r x < grzegorczykTower (r + 1) x :=
  tower_lt_succ_of_props (strictMono_grzegorczykTower r) (sq_add_two_le_grzegorczykTower r) x

/-- Pointwise monotonicity `E_r(x) ≤ E_{r + 1}(x)` across tower levels. -/
theorem grzegorczykTower_le_succ (r x : ℕ) : grzegorczykTower r x ≤ grzegorczykTower (r + 1) x :=
  (grzegorczykTower_lt_succ r x).le

/-- For fixed `x`, `r ↦ grzegorczykTower r x` is monotone. -/
theorem monotone_grzegorczykTower_left (x : ℕ) : Monotone fun r ↦ grzegorczykTower r x :=
  monotone_nat_of_le_succ fun r ↦ grzegorczykTower_le_succ r x

/-- Every auxiliary tower function `grzegorczykTower r` is unary primitive recursive. -/
theorem primrec_grzegorczykTower (r : ℕ) : _root_.Primrec (grzegorczykTower r) := by
  induction r with
  | zero =>
    refine (_root_.Primrec.nat_add.comp (_root_.Primrec.nat_mul.comp _root_.Primrec.succ
      _root_.Primrec.succ) (_root_.Primrec.const 2)).of_eq fun x ↦ ?_
    simp only [grzegorczykTower_zero, succ_eq_add_one]; ring
  | succ r ih =>
    exact (_root_.Primrec.nat_iterate _root_.Primrec.succ (_root_.Primrec.const 2)
      (ih.comp _root_.Primrec.snd).to₂).of_eq fun _ ↦ rfl

/-- Every binary Grzegorczyk generator `grzegorczykGen k` is binary primitive recursive. -/
theorem primrec₂_grzegorczykGen (k : ℕ) : Primrec₂ (grzegorczykGen k) := by
  rcases k with _ | _ | _ | r
  · exact (_root_.Primrec.succ.comp₂ _root_.Primrec.nat_max).of_eq fun _ _ ↦ rfl
  · exact _root_.Primrec.nat_add.of_eq fun _ _ ↦ rfl
  · exact (_root_.Primrec.nat_mul.comp (_root_.Primrec.succ.comp _root_.Primrec.fst)
      (_root_.Primrec.succ.comp _root_.Primrec.snd)).to₂.of_eq fun _ _ ↦ rfl
  · exact ((primrec_grzegorczykTower (r + 1)).comp₂ _root_.Primrec.nat_max).of_eq fun _ _ ↦ rfl

/-- Every function in `GrzegorczykRec k` belongs to `Nat.Primrec'`. -/
theorem GrzegorczykRec.to_primrec' {k m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : GrzegorczykRec k f) :
    Nat.Primrec' f := by
  induction hf with
  | zero => exact .zero | succ => exact .succ | get i => exact .get i
  | gen => exact Nat.Primrec'.prim_iff₂.2 (primrec₂_grzegorczykGen k)
  | comp g _ _ ihf ihg => exact .comp g ihf ihg
  | boundedPrec _ _ _ _ ihf ihg _ => exact .prec ihf ihg

/-- Every function in `GrzegorczykRec k` is primitive recursive (`Primrec`). -/
theorem GrzegorczykRec.primrec {k m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : GrzegorczykRec k f) :
    _root_.Primrec f := hf.to_primrec'.to_prim

/-- Every function in `GrzegorczykRec₁ k` is unary primitive recursive (`Primrec`). -/
theorem GrzegorczykRec₁.primrec {k : ℕ} {f : ℕ → ℕ} (hf : GrzegorczykRec₁ k f) :
    _root_.Primrec f := Nat.Primrec'.prim_iff₁.1 hf.to_primrec'

/-- Every function in `GrzegorczykRec₂ k` is binary primitive recursive (`Primrec₂`). -/
theorem GrzegorczykRec₂.primrec {k : ℕ} {f : ℕ → ℕ → ℕ} (hf : GrzegorczykRec₂ k f) :
    Primrec₂ f := Nat.Primrec'.prim_iff₂.1 hf.to_primrec'

/-! ### Low-Level Closure, Inclusion Chain, Growth Bounds, and Strict Hierarchy -/

namespace GrzegorczykRec

/-- Extensionality for `GrzegorczykRec k` under pointwise equality. -/
theorem of_eq {k m : ℕ} {f g : List.Vector ℕ m → ℕ} (hf : GrzegorczykRec k f)
    (H : ∀ v, f v = g v) : GrzegorczykRec k g := (funext H : f = g) ▸ hf

/-- Every `m`-ary constant function belongs to `GrzegorczykRec k`. -/
theorem const {k m : ℕ} : ∀ c : ℕ, @GrzegorczykRec k m fun _ ↦ c
  | 0 => zero.comp Fin.elim0 fun i ↦ i.elim0
  | c + 1 => succ.comp _ fun _ ↦ const c

/-- The head projection on `List.Vector ℕ (m + 1)` belongs to `GrzegorczykRec k`. -/
theorem head {k m : ℕ} : @GrzegorczykRec k (m + 1) List.Vector.head :=
  (get 0).of_eq fun v ↦ by simp [List.Vector.get_zero]

/-- Precomposing a function in `GrzegorczykRec k` with `List.Vector.tail` preserves membership. -/
theorem tail {k m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : GrzegorczykRec k f) :
    @GrzegorczykRec k (m + 1) fun v ↦ f v.tail :=
  (hf.comp _ fun i ↦ get i.succ).of_eq fun v ↦ by
    rw [← List.Vector.ofFn_get v.tail]; congr; funext i; simp

/-- Vector-valued functions whose coordinate projections all belong to `GrzegorczykRec k`. -/
def Vec (k : ℕ) {n m : ℕ} (f : List.Vector ℕ n → List.Vector ℕ m) : Prop :=
  ∀ i, GrzegorczykRec k fun v ↦ (f v).get i

/-- Definitional unfolding of `Nat.GrzegorczykRec.Vec`. -/
theorem vec_def (k : ℕ) {n m : ℕ} (f : List.Vector ℕ n → List.Vector ℕ m) :
    Vec k f = ∀ i, GrzegorczykRec k fun v ↦ (f v).get i := (rfl)

/-- Unfolding characterization of `Nat.GrzegorczykRec.Vec` by coordinate projections. -/
@[simp, grind =]
theorem vec_iff {k n m : ℕ} {f : List.Vector ℕ n → List.Vector ℕ m} :
    Vec k f ↔ ∀ i, GrzegorczykRec k fun v ↦ (f v).get i := Iff.rfl

/-- The constant empty vector map belongs to `Vec k`. -/
protected theorem nil {k n : ℕ} : @Vec k n 0 fun _ ↦ List.Vector.nil := fun i ↦ i.elim0

/-- Prepending a scalar `GrzegorczykRec k` component to a `Vec k` map preserves `Vec k`. -/
protected theorem cons {k n m : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ n → List.Vector ℕ m} (hf : GrzegorczykRec k f) (hg : Vec k g) :
    Vec k fun v ↦ f v ::ᵥ g v := fun i ↦ Fin.cases (by simp [hf]) (fun j ↦ by simp [hg j]) i

/-- The identity vector map belongs to `Vec k`. -/
theorem idv {k n : ℕ} : @Vec k n n id := fun i ↦ get i

/-- Composition of a `GrzegorczykRec k` scalar map with a `Vec k` vector map. -/
theorem comp' {k n m : ℕ} {f : List.Vector ℕ m → ℕ} {g : List.Vector ℕ n → List.Vector ℕ m}
    (hf : GrzegorczykRec k f) (hg : Vec k g) : GrzegorczykRec k fun v ↦ f (g v) :=
  (hf.comp _ hg).of_eq fun v ↦ by simp

/-- Composition of a unary `GrzegorczykRec k` function with an `n`-ary `GrzegorczykRec k` map. -/
theorem comp₁ {k n : ℕ} (f : ℕ → ℕ) (hf : @GrzegorczykRec k 1 fun v ↦ f v.head)
    {g : List.Vector ℕ n → ℕ} (hg : GrzegorczykRec k g) : GrzegorczykRec k fun v ↦ f (g v) :=
  hf.comp _ fun _ ↦ hg

/-- Composition of a binary `GrzegorczykRec k` function with two `n`-ary `GrzegorczykRec k` maps. -/
theorem comp₂ {k n : ℕ} (f : ℕ → ℕ → ℕ) (hf : @GrzegorczykRec k 2 fun v ↦ f v.head v.tail.head)
    {g h : List.Vector ℕ n → ℕ} (hg : GrzegorczykRec k g) (hh : GrzegorczykRec k h) :
    GrzegorczykRec k fun v ↦ f (g v) (h v) := by
  simpa using hf.comp' (hg.cons (hh.cons GrzegorczykRec.nil))

end GrzegorczykRec

/-- Composition of a `GrzegorczykRec₁ k` function with an `n`-ary `GrzegorczykRec k` map. -/
theorem GrzegorczykRec₁.comp₁ {k n : ℕ} {f : ℕ → ℕ} (hf : GrzegorczykRec₁ k f)
    {g : List.Vector ℕ n → ℕ} (hg : GrzegorczykRec k g) : GrzegorczykRec k fun v ↦ f (g v) :=
  GrzegorczykRec.comp₁ f hf hg

/-- Composition of a `GrzegorczykRec₂ k` function with two `n`-ary `GrzegorczykRec k` maps. -/
theorem GrzegorczykRec₂.comp₂ {k n : ℕ} {f : ℕ → ℕ → ℕ} (hf : GrzegorczykRec₂ k f)
    {g h : List.Vector ℕ n → ℕ} (hg : GrzegorczykRec k g) (hh : GrzegorczykRec k h) :
    GrzegorczykRec k fun v ↦ f (g v) (h v) := GrzegorczykRec.comp₂ f hf hg hh

/-- Bounded primitive recursion criterion for `GrzegorczykRec k` via `0` and `y + 1` equations. -/
theorem GrzegorczykRec.of_boundedPrec {k m : ℕ} {h : List.Vector ℕ (m + 1) → ℕ}
    {base : List.Vector ℕ m → ℕ} {step : List.Vector ℕ (m + 2) → ℕ}
    {B : List.Vector ℕ (m + 1) → ℕ}
    (hbase : GrzegorczykRec k base) (hstep : GrzegorczykRec k step) (hB : GrzegorczykRec k B)
    (hzero : ∀ t, h (0 ::ᵥ t) = base t)
    (hsucc : ∀ y t, h ((y + 1) ::ᵥ t) = step (y ::ᵥ h (y ::ᵥ t) ::ᵥ t))
    (hle : ∀ v, h v ≤ B v) : GrzegorczykRec k h := by
  have heq : ∀ (n : ℕ) (t : List.Vector ℕ m),
      (n.rec (base t) fun y IH ↦ step (y ::ᵥ IH ::ᵥ t)) = h (n ::ᵥ t) := fun n t ↦ by
    induction n with | zero => exact (hzero t).symm | succ y ih => dsimp only; rw [ih, ← hsucc y t]
  exact (boundedPrec hbase hstep hB fun v ↦ by rw [heq, List.Vector.cons_head_tail]; exact hle v)
    |>.of_eq fun v ↦ by rw [heq, List.Vector.cons_head_tail]

/-- Unary bounded primitive recursion criterion for `GrzegorczykRec₁ k`. -/
theorem GrzegorczykRec₁.of_boundedPrec {k : ℕ} {h : ℕ → ℕ} {c0 : ℕ} {step : ℕ → ℕ → ℕ}
    {B : ℕ → ℕ} (hstep : GrzegorczykRec₂ k step) (hB : GrzegorczykRec₁ k B)
    (hzero : h 0 = c0) (hsucc : ∀ y, h (y + 1) = step y (h y)) (hle : ∀ y, h y ≤ B y) :
    GrzegorczykRec₁ k h :=
  GrzegorczykRec.of_boundedPrec (GrzegorczykRec.const c0) hstep hB
    (fun _ ↦ by simp [hzero]) (fun y _ ↦ by simp [hsucc y]) (fun v ↦ hle v.head)

/-- Binary bounded primitive recursion criterion for `GrzegorczykRec₂ k` when the successor step
`h (y + 1) x = step (h y x) x` depends on the accumulator and parameter `x`. -/
theorem GrzegorczykRec₂.of_boundedPrec_step {k : ℕ} {h : ℕ → ℕ → ℕ} {base : ℕ → ℕ}
    {step B : ℕ → ℕ → ℕ} (hbase : GrzegorczykRec₁ k base) (hstep : GrzegorczykRec₂ k step)
    (hB : GrzegorczykRec₂ k B) (hzero : ∀ x, h 0 x = base x)
    (hsucc : ∀ y x, h (y + 1) x = step (h y x) x) (hle : ∀ y x, h y x ≤ B y x) :
    GrzegorczykRec₂ k h :=
  GrzegorczykRec.of_boundedPrec hbase
    (hstep.comp₂ (GrzegorczykRec.tail GrzegorczykRec.head)
      (GrzegorczykRec.tail (GrzegorczykRec.tail GrzegorczykRec.head))) hB
    (fun t ↦ by simp [hzero]) (fun y t ↦ by simp [hsucc]) (fun v ↦ hle v.head v.tail.head)

namespace GrzegorczykRec

private lemma id₁ {k : ℕ} : GrzegorczykRec₁ k id := head

private lemma fst₂ {k : ℕ} : GrzegorczykRec₂ k fun x _ ↦ x := head

private lemma snd₂ {k : ℕ} : GrzegorczykRec₂ k fun _ y ↦ y := tail head

/-- Bounded primitive recursion along an arbitrary `GrzegorczykRec k` recursion counter `c v`. -/
theorem boundedPrec' {k n : ℕ} {c base : List.Vector ℕ n → ℕ}
    {step : List.Vector ℕ (n + 2) → ℕ} {B : List.Vector ℕ (n + 1) → ℕ}
    (hc : GrzegorczykRec k c) (hbase : GrzegorczykRec k base) (hstep : GrzegorczykRec k step)
    (hB : GrzegorczykRec k B)
    (hle : ∀ v : List.Vector ℕ (n + 1),
      (v.head.rec (base v.tail) fun y IH ↦ step (y ::ᵥ IH ::ᵥ v.tail)) ≤ B v) :
    @GrzegorczykRec k n fun v ↦ (c v).rec (base v) fun y IH ↦ step (y ::ᵥ IH ::ᵥ v) := by
  simpa using (boundedPrec hbase hstep hB hle).comp' (hc.cons idv)

/-- Predecessor `Nat.pred` belongs to `GrzegorczykRec₁ k` at every level `k`. -/
theorem pred {k : ℕ} : GrzegorczykRec₁ k Nat.pred :=
  GrzegorczykRec₁.of_boundedPrec fst₂ id₁ rfl (fun _ ↦ rfl) Nat.pred_le

/-- Truncated subtraction `(· - ·)` belongs to `GrzegorczykRec₂ k` at every level `k`. -/
theorem sub {k : ℕ} : GrzegorczykRec₂ k (· - ·) := by
  have hrev : GrzegorczykRec₂ k fun y x ↦ x - y :=
    GrzegorczykRec₂.of_boundedPrec_step (step := fun IH _ ↦ IH.pred) id₁ (pred.comp₁ head) snd₂
      (fun _ ↦ by simp) (fun y x ↦ by simp [pred_eq_sub_one, Nat.sub_add_eq])
      (fun _ _ ↦ Nat.sub_le _ _)
  exact hrev.comp₂ (tail head) head

private lemma add_mul_of_bound {k : ℕ} {B : ℕ → ℕ → ℕ} (hB : GrzegorczykRec₂ k B)
    (hadd : ∀ x y, x + y ≤ B y x) (hmul : ∀ x y, y * x ≤ B y x) :
    GrzegorczykRec₂ k (· + ·) ∧ GrzegorczykRec₂ k (· * ·) := by
  have hadd_rev : GrzegorczykRec₂ k fun y x ↦ x + y :=
    GrzegorczykRec₂.of_boundedPrec_step (step := fun IH _ ↦ IH + 1) id₁ (succ.comp₁ _ head) hB
      (fun _ ↦ by simp) (fun _ _ ↦ rfl) (fun y x ↦ hadd x y)
  have hadd' : GrzegorczykRec₂ k (· + ·) := hadd_rev.comp₂ (tail head) head
  exact ⟨hadd', GrzegorczykRec₂.of_boundedPrec_step (base := fun _ ↦ 0) (const 0) hadd' hB
    (fun _ ↦ by simp) Nat.succ_mul (fun y x ↦ hmul x y)⟩

private lemma add_mul_level_two : GrzegorczykRec₂ 2 (· + ·) ∧ GrzegorczykRec₂ 2 (· * ·) :=
  add_mul_of_bound gen
    (fun x y ↦ by
      rw [grzegorczykGen_two]; have : (y + 1) * (x + 1) = y * x + (x + y + 1) := by ring
      omega)
    (fun x y ↦ by
      rw [grzegorczykGen_two]; have : (y + 1) * (x + 1) = y * x + y + x + 1 := by ring
      omega)

private lemma add_mul_level_add_three (r : ℕ) :
    GrzegorczykRec₂ (r + 3) (· + ·) ∧ GrzegorczykRec₂ (r + 3) (· * ·) :=
  add_mul_of_bound gen
    (fun x y ↦ by
      rw [grzegorczykGen_add_three]; set M := Max.max y x
      have := sq_add_two_le_grzegorczykTower (r + 1) M
      have : y ≤ M := le_max_left _ _; have : x ≤ M := le_max_right _ _
      have : (M + 1) ^ 2 = M ^ 2 + 2 * M + 1 := by ring
      omega)
    (fun x y ↦ by
      rw [grzegorczykGen_add_three]; set M := Max.max y x
      have := sq_add_two_le_grzegorczykTower (r + 1) M
      have : y * x ≤ M * M := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
      have : (M + 1) ^ 2 = M * M + 2 * M + 1 := by ring
      omega)

private lemma tower_le_level_add_three (r : ℕ) :
    ∀ j ≤ r + 1, GrzegorczykRec₁ (r + 3) (grzegorczykTower j) := by
  intro j hj; induction j with
  | zero =>
    obtain ⟨hadd, hmul⟩ := add_mul_level_add_three r
    refine (hadd.comp₂ (hmul.comp₂ succ succ) (const 2)).of_eq fun v ↦ ?_
    rw [grzegorczykTower_zero]; ring
  | succ j ih =>
    have ihj : GrzegorczykRec₁ (r + 3) (grzegorczykTower j) := ih (by omega)
    exact GrzegorczykRec₁.of_boundedPrec (step := fun _ IH ↦ grzegorczykTower j IH)
      (B := fun y ↦ grzegorczykGen (r + 3) y y)
      (ihj.comp₁ (tail head)) (gen.comp₂ (grzegorczykGen (r + 3)) head head) rfl
      (fun y ↦ by simp only [grzegorczykTower_succ, Function.iterate_succ_apply'])
      fun y ↦ by
        simpa only [grzegorczykGen_add_three, max_self] using monotone_grzegorczykTower_left y hj

private lemma gen_in_succ (k : ℕ) : GrzegorczykRec₂ (k + 1) (grzegorczykGen k) := by
  rcases k with _ | _ | _ | s
  · refine (succ.comp₁ Nat.succ (gen.comp₂ (grzegorczykGen 1) head
      (sub.comp₂ (tail head) head))).of_eq fun v ↦ ?_
    change (v.head + (v.tail.head - v.head)) + 1 = Max.max v.head v.tail.head + 1; omega
  · exact add_mul_level_two.1
  · exact ((add_mul_level_add_three 0).2.comp₂ (succ.comp₁ Nat.succ head)
      (succ.comp₁ Nat.succ (tail head))).of_eq fun _ ↦ rfl
  · have hmax : GrzegorczykRec₂ (s + 4) Nat.max :=
      ((add_mul_level_add_three (s + 1)).1.comp₂ head (sub.comp₂ (tail head) head)).of_eq
        fun v ↦ by change v.head + (v.tail.head - v.head) = Max.max v.head v.tail.head; omega
    exact ((tower_le_level_add_three (s + 1) (s + 1) (by omega)).comp₁ hmax).of_eq fun _ ↦ rfl

/-- Inclusion of consecutive Grzegorczyk levels `ℰ_k^{(m)} ⊆ ℰ_{k + 1}^{(m)}`. -/
theorem mono_succ {k m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : GrzegorczykRec k f) :
    GrzegorczykRec (k + 1) f := by
  induction hf with
  | zero => exact zero | succ => exact succ | get i => exact get i | gen => exact gen_in_succ k
  | comp g _ _ ihf ihg => exact comp g ihf ihg
  | boundedPrec _ _ _ hle ihf ihg ihB => exact boundedPrec ihf ihg ihB hle

/-- Monotonicity of `GrzegorczykRec k` in the level `k`. -/
theorem mono {k₁ k₂ m : ℕ} (hk : k₁ ≤ k₂) {f : List.Vector ℕ m → ℕ} (hf : GrzegorczykRec k₁ f) :
    GrzegorczykRec k₂ f := by
  induction hk with | refl => exact hf | @step _ _ ih => exact ih.mono_succ

/-- Binary maximum belongs to `GrzegorczykRec₂ k` at every level `k`. -/
theorem max {k : ℕ} : GrzegorczykRec₂ k Nat.max :=
  ((pred.comp₁ gen).of_eq fun v ↦ by simp [grzegorczykGen_zero]).mono (Nat.zero_le k)

/-- Zero-conditional branching `if z v = 0 then a v else b v` belongs to `GrzegorczykRec k`. -/
theorem condZero {k n : ℕ} {z a b : List.Vector ℕ n → ℕ} (hz : GrzegorczykRec k z)
    (ha : GrzegorczykRec k a) (hb : GrzegorczykRec k b) :
    GrzegorczykRec k fun v ↦ if z v = 0 then a v else b v := by
  refine (boundedPrec' hz ha (tail (tail hb)) (max.comp₂ (tail ha) (tail hb)) fun u ↦ ?_).of_eq
    fun v ↦ ?_
  · cases u.head <;> simp
  · cases z v <;> simp

/-- Strict inequality branching `if a v < b v then x v else y v` belongs to `GrzegorczykRec k`. -/
theorem if_lt {k n : ℕ} {a b x y : List.Vector ℕ n → ℕ} (ha : GrzegorczykRec k a)
    (hb : GrzegorczykRec k b) (hx : GrzegorczykRec k x) (hy : GrzegorczykRec k y) :
    GrzegorczykRec k fun v ↦ if a v < b v then x v else y v :=
  (condZero (sub.comp₂ hb ha) hy hx).of_eq fun v ↦ by split_ifs <;> omega

/-- Binary minimum belongs to `GrzegorczykRec₂ k` at every level `k`. -/
theorem min {k : ℕ} : GrzegorczykRec₂ k Nat.min :=
  (if_lt head (tail head) head (tail head)).of_eq fun v ↦ by
    dsimp only [Nat.min_def]; split_ifs <;> omega

/-- Total bounded zero-minimization belongs to `GrzegorczykRec k` at every level `k`. -/
theorem boundedMinZero {k m : ℕ} {f : List.Vector ℕ (m + 1) → ℕ} (hf : GrzegorczykRec k f) :
    @GrzegorczykRec k (m + 1) fun v ↦ Nat.boundedMinZero v.head fun y ↦ f (y ::ᵥ v.tail) := by
  have hf_step : @GrzegorczykRec k (m + 2) fun u ↦ f (u.head ::ᵥ u.tail.tail) :=
    hf.comp' (head.cons fun i ↦ tail (tail (get i)))
  exact of_boundedPrec (const 0)
    (if_lt (tail head) head (tail head) (condZero hf_step head (succ.comp₁ Nat.succ head))) head
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun v ↦ Nat.boundedMinZero_le v.head _)

/-- The vector infinity norm `List.Vector.supNorm` belongs to `GrzegorczykRec k`. -/
theorem supNorm {k m : ℕ} : @GrzegorczykRec k m List.Vector.supNorm := by
  induction m with
  | zero => exact (const 0).of_eq fun v ↦ (List.Vector.supNorm_zero_eq_zero v).symm
  | succ m ih =>
    exact (max.comp₂ head (tail ih)).of_eq fun v ↦ by
      conv_rhs => rw [← List.Vector.cons_head_tail v, List.Vector.supNorm_cons]

/-- Addition belongs to `GrzegorczykRec₂ k` for every `1 ≤ k`. -/
theorem add {k : ℕ} (hk : 1 ≤ k) : GrzegorczykRec₂ k (· + ·) := gen.mono hk

/-- Multiplication belongs to `GrzegorczykRec₂ k` for every `2 ≤ k`. -/
theorem mul {k : ℕ} (hk : 2 ≤ k) : GrzegorczykRec₂ k (· * ·) := add_mul_level_two.2.mono hk

end GrzegorczykRec

/-- Consecutive unary Grzegorczyk inclusion `GrzegorczykRec₁ k f → GrzegorczykRec₁ (k + 1) f`. -/
theorem GrzegorczykRec₁.mono_succ {k : ℕ} {f : ℕ → ℕ} (hf : GrzegorczykRec₁ k f) :
    GrzegorczykRec₁ (k + 1) f := GrzegorczykRec.mono_succ hf

/-- Monotonicity of `GrzegorczykRec₁ k` in `k`. -/
theorem GrzegorczykRec₁.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : ℕ → ℕ} (hf : GrzegorczykRec₁ k₁ f) :
    GrzegorczykRec₁ k₂ f := GrzegorczykRec.mono hk hf

/-- Monotonicity of `GrzegorczykRec₂ k` in `k`. -/
theorem GrzegorczykRec₂.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : ℕ → ℕ → ℕ}
    (hf : GrzegorczykRec₂ k₁ f) : GrzegorczykRec₂ k₂ f := GrzegorczykRec.mono hk hf

/-! ### Sharp Level-by-Level Growth Bounds -/

/-- Sublinear additive growth bound for `ℰ_0`: `f v ≤ v.supNorm + c`. -/
theorem GrzegorczykRec.exists_le_supNorm_add {m : ℕ} {f : List.Vector ℕ m → ℕ}
    (hf : GrzegorczykRec 0 f) : ∃ c, ∀ v, f v ≤ v.supNorm + c := by
  induction hf with
  | zero => exact ⟨0, fun _ ↦ Nat.zero_le _⟩
  | succ => exact ⟨1, fun v ↦ by simp⟩
  | get i => exact ⟨0, fun v ↦ by simp⟩
  | gen =>
    exact ⟨1, fun v ↦ by
      have := v.head_le_supNorm; have := v.tail.head_le_supNorm.trans v.supNorm_tail_le
      simp only [grzegorczykGen_zero]; omega⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨C, hC⟩ := exists_forall_of_monotone (fun i _ _ hab h v ↦ (h v).trans (by omega)) ihg
    exact ⟨C + cf, fun v ↦ (hcf _).trans <| by
      have := (List.Vector.supNorm_ofFn_le_iff _ (v.supNorm + C)).2 fun i ↦ hC i v; omega⟩
  | boundedPrec _ _ _ hle _ _ ihB =>
    obtain ⟨cB, hcB⟩ := ihB; exact ⟨cB, fun v ↦ (hle v).trans (hcB v)⟩

/-- Linear growth bound for `ℰ_1`: `f v ≤ c * v.supNorm + c`. -/
theorem GrzegorczykRec.exists_le_mul_supNorm_add {m : ℕ} {f : List.Vector ℕ m → ℕ}
    (hf : GrzegorczykRec 1 f) : ∃ c, ∀ v, f v ≤ c * v.supNorm + c := by
  induction hf with
  | zero => exact ⟨0, fun _ ↦ Nat.zero_le _⟩
  | succ => exact ⟨1, fun v ↦ by simp⟩
  | get i => exact ⟨1, fun v ↦ by dsimp only; have := v.get_le_supNorm i; omega⟩
  | gen =>
    exact ⟨2, fun v ↦ by
      have := v.head_le_supNorm; have := v.tail.head_le_supNorm.trans v.supNorm_tail_le
      simp only [grzegorczykGen_one]; omega⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨C, hC⟩ := exists_forall_of_monotone
      (fun i _ _ hab h v ↦ (h v).trans (Nat.add_le_add (Nat.mul_le_mul_right _ hab) hab)) ihg
    refine ⟨cf * C + cf, fun v ↦ ?_⟩
    have hw := (List.Vector.supNorm_ofFn_le_iff _ (C * v.supNorm + C)).2 fun i ↦ hC i v
    exact (hcf _).trans <| (Nat.add_le_add_right (Nat.mul_le_mul_left cf hw) cf).trans <|
      (show cf * (C * v.supNorm + C) + cf = cf * C * v.supNorm + (cf * C + cf) by ring).trans_le
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)
  | boundedPrec _ _ _ hle _ _ ihB =>
    obtain ⟨cB, hcB⟩ := ihB; exact ⟨cB, fun v ↦ (hle v).trans (hcB v)⟩

/-- Polynomial growth bound for `ℰ_2`: `f v ≤ (v.supNorm + 2) ^ c`. -/
theorem GrzegorczykRec.exists_le_supNorm_add_two_pow {m : ℕ} {f : List.Vector ℕ m → ℕ}
    (hf : GrzegorczykRec 2 f) : ∃ c, ∀ v, f v ≤ (v.supNorm + 2) ^ c := by
  induction hf with
  | zero => exact ⟨0, fun _ ↦ by simp⟩
  | succ => exact ⟨1, fun v ↦ by simp⟩
  | get i => exact ⟨1, fun v ↦ by dsimp only; have := v.get_le_supNorm i; simp; omega⟩
  | gen =>
    exact ⟨2, fun v ↦ by
      have := v.head_le_supNorm; have := v.tail.head_le_supNorm.trans v.supNorm_tail_le
      simp only [grzegorczykGen_two, sq]; exact Nat.mul_le_mul (by omega) (by omega)⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨C, hC⟩ := exists_forall_of_monotone
      (fun i _ _ hab h v ↦ (h v).trans (Nat.pow_le_pow_right (by omega) hab)) ihg
    refine ⟨(C + 2) * cf, fun v ↦ ?_⟩
    let A := v.supNorm + 2
    have hw := (List.Vector.supNorm_ofFn_le_iff _ (A ^ C)).2 fun i ↦ hC i v
    have hstep : A ^ C + 2 ≤ A ^ (C + 2) := by
      have := Nat.one_le_pow C A (by omega); have hA : 2 ≤ A := by omega
      have h4 : 4 ≤ A ^ 2 := by simpa [sq] using Nat.mul_le_mul hA hA
      exact (by omega : A ^ C + 2 ≤ A ^ C * 4).trans
        ((Nat.mul_le_mul_left _ h4).trans_eq (Nat.pow_add A C 2).symm)
    exact (hcf _).trans <| (Nat.pow_le_pow_left ((Nat.add_le_add_right hw 2).trans hstep)
      cf).trans_eq (Nat.pow_mul A (C + 2) cf).symm
  | boundedPrec _ _ _ hle _ _ ihB =>
    obtain ⟨cB, hcB⟩ := ihB; exact ⟨cB, fun v ↦ (hle v).trans (hcB v)⟩

/-- Iterated tower growth bound for `ℰ_{r + 3}`:
`f v < (grzegorczykTower (r + 1))^[c] v.supNorm`. -/
theorem GrzegorczykRec.exists_lt_iterate_grzegorczykTower {r m : ℕ} {f : List.Vector ℕ m → ℕ}
    (hf : GrzegorczykRec (r + 3) f) :
    ∃ c, ∀ v, f v < (grzegorczykTower (r + 1))^[c] v.supNorm := by
  induction hf with
  | zero =>
    exact ⟨1, fun v ↦ by
      simp only [Function.iterate_one]
      have := two_mul_add_two_lt_grzegorczykTower (r + 1) v.supNorm; omega⟩
  | succ =>
    exact ⟨1, fun v ↦ by
      simp only [Function.iterate_one, List.Vector.supNorm_singleton]
      have := two_mul_add_two_lt_grzegorczykTower (r + 1) v.head; omega⟩
  | get i =>
    exact ⟨1, fun v ↦ by
      simp only [Function.iterate_one]
      exact (v.get_le_supNorm i).trans_lt (lt_grzegorczykTower_self (r + 1) v.supNorm)⟩
  | gen =>
    exact ⟨2, fun v ↦ (monotone_grzegorczykTower (r + 1)
      (max_le v.head_le_supNorm (v.tail.head_le_supNorm.trans v.supNorm_tail_le))).trans_lt
      (strictMono_iterate_grzegorczykTower_left (r + 1) v.supNorm (by omega : 1 < 2))⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨C₀, hC₀⟩ := exists_forall_of_monotone (fun i _ _ hab h v ↦ (h v).trans_le
      ((strictMono_iterate_grzegorczykTower_left (r + 1) v.supNorm).monotone hab)) ihg
    let C := C₀ + 1
    refine ⟨cf + C, fun v ↦ ?_⟩
    have hpos : 0 < (grzegorczykTower (r + 1))^[C] v.supNorm := by
      have h0 : 0 < (grzegorczykTower (r + 1))^[1] v.supNorm := by
        simp only [Function.iterate_one]; have := lt_grzegorczykTower_self (r + 1) v.supNorm; omega
      exact h0.trans_le ((strictMono_iterate_grzegorczykTower_left (r + 1) _).monotone (by omega))
    have hw := List.Vector.supNorm_ofFn_lt hpos fun i ↦ (hC₀ i v).trans_le
      ((strictMono_iterate_grzegorczykTower_left (r + 1) _).monotone (Nat.le_succ C₀))
    exact (hcf _).trans <| (strictMono_iterate_grzegorczykTower (r + 1) cf hw).trans_eq
      (Function.iterate_add_apply _ cf C _).symm
  | boundedPrec _ _ _ hle _ _ ihB =>
    obtain ⟨cB, hcB⟩ := ihB; exact ⟨cB, fun v ↦ (hle v).trans_lt (hcB v)⟩

/-- Unary specialization of the `ℰ_0` additive bound. -/
theorem GrzegorczykRec₁.exists_le_add {f : ℕ → ℕ} (hf : GrzegorczykRec₁ 0 f) :
    ∃ c, ∀ x, f x ≤ x + c :=
  let ⟨c, hc⟩ := GrzegorczykRec.exists_le_supNorm_add hf
  ⟨c, fun x ↦ by simpa using hc (x ::ᵥ List.Vector.nil)⟩

/-- Unary specialization of the `ℰ_1` linear bound. -/
theorem GrzegorczykRec₁.exists_le_linear {f : ℕ → ℕ} (hf : GrzegorczykRec₁ 1 f) :
    ∃ c, ∀ x, f x ≤ c * x + c :=
  let ⟨c, hc⟩ := GrzegorczykRec.exists_le_mul_supNorm_add hf
  ⟨c, fun x ↦ by simpa using hc (x ::ᵥ List.Vector.nil)⟩

/-- Unary specialization of the `ℰ_2` polynomial bound. -/
theorem GrzegorczykRec₁.exists_le_pow {f : ℕ → ℕ} (hf : GrzegorczykRec₁ 2 f) :
    ∃ c, ∀ x, f x ≤ (x + 2) ^ c :=
  let ⟨c, hc⟩ := GrzegorczykRec.exists_le_supNorm_add_two_pow hf
  ⟨c, fun x ↦ by simpa using hc (x ::ᵥ List.Vector.nil)⟩

/-- Unary specialization of the `ℰ_{r + 3}` iterated tower bound. -/
theorem GrzegorczykRec₁.exists_lt_iterate_grzegorczykTower {r : ℕ} {f : ℕ → ℕ}
    (hf : GrzegorczykRec₁ (r + 3) f) :
    ∃ c, ∀ x, f x < (grzegorczykTower (r + 1))^[c] x :=
  let ⟨c, hc⟩ := GrzegorczykRec.exists_lt_iterate_grzegorczykTower hf
  ⟨c, fun x ↦ by simpa using hc (x ::ᵥ List.Vector.nil)⟩

/-! ### Full Strict Grzegorczyk Hierarchy and Exhaustion of `Primrec` -/

/-- Doubling `x ↦ 2 * x` belongs to `GrzegorczykRec₁ 1`. -/
theorem grzegorczykRec₁_double : GrzegorczykRec₁ 1 fun x ↦ 2 * x :=
  (GrzegorczykRec.gen.comp₂ _ GrzegorczykRec.head GrzegorczykRec.head).of_eq fun v ↦ by
    simp [two_mul]

/-- Doubling `x ↦ 2 * x` does not belong to `GrzegorczykRec₁ 0`. -/
theorem not_grzegorczykRec₁_zero_double : ¬ GrzegorczykRec₁ 0 fun x ↦ 2 * x := by
  intro h; obtain ⟨c, hc⟩ := h.exists_le_add; have := hc (c + 1); omega

/-- Shifted squaring `x ↦ (x + 1)^2` belongs to `GrzegorczykRec₁ 2`. -/
theorem grzegorczykRec₁_sq_succ : GrzegorczykRec₁ 2 fun x ↦ (x + 1) ^ 2 :=
  (GrzegorczykRec.gen.comp₂ _ GrzegorczykRec.head GrzegorczykRec.head).of_eq fun v ↦ by simp [sq]

/-- Shifted squaring `x ↦ (x + 1)^2` does not belong to `GrzegorczykRec₁ 1`. -/
theorem not_grzegorczykRec₁_one_sq_succ : ¬ GrzegorczykRec₁ 1 fun x ↦ (x + 1) ^ 2 := by
  intro h; obtain ⟨c, hc⟩ := h.exists_le_linear
  have := hc c; have : (c + 1) ^ 2 = c * c + 2 * c + 1 := by ring
  omega

/-- `grzegorczykTower 1` belongs to `GrzegorczykRec₁ 3`. -/
theorem grzegorczykRec₁_three_tower_one : GrzegorczykRec₁ 3 (grzegorczykTower 1) :=
  (GrzegorczykRec.gen.comp₂ _ GrzegorczykRec.head GrzegorczykRec.head).of_eq fun v ↦ by simp

/-- Base-`2` exponentiation `x ↦ 2 ^ x` belongs to `GrzegorczykRec₁ 3`. -/
theorem grzegorczykRec₁_two_pow : GrzegorczykRec₁ 3 fun x ↦ 2 ^ x :=
  GrzegorczykRec₁.of_boundedPrec (step := fun _ IH ↦ 2 * IH)
    ((GrzegorczykRec.mul (k := 3) (by omega)).comp₂ (GrzegorczykRec.const 2)
      (GrzegorczykRec.tail GrzegorczykRec.head))
    grzegorczykRec₁_three_tower_one rfl (fun y ↦ by rw [Nat.pow_succ]; ring) fun y ↦
      (Nat.pow_le_pow_right (by omega) (by omega : y ≤ y + 2)).trans
        (two_pow_succ_le_iterate_grzegorczykTower 0 (y + 1))

private lemma add_two_pow_lt_two_pow_exp (c : ℕ) :
    (2 ^ (c + 4) + 2) ^ c < 2 ^ (2 ^ (c + 4)) := by
  have hlin : ∀ n : ℕ, (n + 5) * n < 2 ^ (n + 4) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have := n.lt_two_pow_self; have := Nat.one_le_pow n 2 (by omega)
      have : 2 ^ (n + 4) = 16 * 2 ^ n := by ring
      have : 2 ^ (n + 1 + 4) = 2 * 2 ^ (n + 4) := by ring
      have : (n + 1 + 5) * (n + 1) = (n + 5) * n + 2 * n + 6 := by ring
      omega
  have hbase : 2 ^ (c + 4) + 2 ≤ 2 ^ (c + 5) := by
    have := Nat.one_le_pow c 2 (by omega)
    have : 2 ^ (c + 4) = 16 * 2 ^ c := by ring
    have : 2 ^ (c + 5) = 2 * 2 ^ (c + 4) := by ring
    omega
  exact (Nat.pow_le_pow_left hbase c).trans_lt <|
    (Nat.pow_mul 2 (c + 5) c).symm ▸ Nat.pow_lt_pow_right (by omega) (hlin c)

/-- Base-`2` exponentiation `x ↦ 2 ^ x` does not belong to `GrzegorczykRec₁ 2`. -/
theorem not_grzegorczykRec₁_two_two_pow : ¬ GrzegorczykRec₁ 2 fun x ↦ 2 ^ x := fun h ↦
  let ⟨c, hc⟩ := h.exists_le_pow
  (not_lt_of_ge (hc (2 ^ (c + 4)))) (add_two_pow_lt_two_pow_exp c)

/-- `grzegorczykTower 1` does not belong to `GrzegorczykRec₁ 2`. -/
theorem not_grzegorczykRec₁_two_tower_one : ¬ GrzegorczykRec₁ 2 (grzegorczykTower 1) := fun h ↦ by
  obtain ⟨c, hc⟩ := h.exists_le_pow
  let x := 2 ^ (c + 4)
  exact (not_lt_of_ge (hc x)) ((add_two_pow_lt_two_pow_exp c).trans_le
    ((Nat.pow_le_pow_right (by omega) (by omega : x ≤ x + 2)).trans
      (two_pow_succ_le_iterate_grzegorczykTower 0 (x + 1))))

/-- For every `r : ℕ`, `grzegorczykTower (r + 2)` belongs to `GrzegorczykRec₁ (r + 4)`. -/
theorem grzegorczykRec₁_tower (r : ℕ) : GrzegorczykRec₁ (r + 4) (grzegorczykTower (r + 2)) :=
  (GrzegorczykRec.gen.comp₂ _ GrzegorczykRec.head GrzegorczykRec.head).of_eq fun v ↦ by
    simp [show r + 4 = (r + 1) + 3 by omega]

/-- For every `r : ℕ`, `grzegorczykTower (r + 2)` does not belong to `GrzegorczykRec₁ (r + 3)`. -/
theorem not_grzegorczykRec₁_tower (r : ℕ) :
    ¬ GrzegorczykRec₁ (r + 3) (grzegorczykTower (r + 2)) := by
  intro h; obtain ⟨c, hc⟩ := h.exists_lt_iterate_grzegorczykTower
  have h2c : 2 * c < (grzegorczykTower (r + 1))^[c + 1] 2 := by
    have := c.lt_two_pow_self; have : 2 ^ (c + 2) = 4 * 2 ^ c := by ring
    have := two_pow_succ_le_iterate_grzegorczykTower (r + 1) (c + 1); omega
  have hgt : (grzegorczykTower (r + 1))^[c] (2 * c) < grzegorczykTower (r + 2) (2 * c) :=
    (strictMono_iterate_grzegorczykTower (r + 1) c h2c).trans_eq <| by
      rw [← Function.iterate_add_apply, show c + (c + 1) = 2 * c + 1 by omega]; rfl
  exact (lt_asymm (hc (2 * c)) hgt).elim

/-- Full strict unary Grzegorczyk hierarchy: for **every** `k : ℕ`,
`{f | GrzegorczykRec₁ k f} ⊂ {f | GrzegorczykRec₁ (k + 1) f}`. -/
theorem ssubset_grzegorczykRec₁ (k : ℕ) :
    {f : ℕ → ℕ | GrzegorczykRec₁ k f} ⊂ {f : ℕ → ℕ | GrzegorczykRec₁ (k + 1) f} := by
  rw [ssubset_iff_subset_not_subset]
  refine ⟨fun _ hf ↦ hf.mono_succ, fun hsub ↦ ?_⟩
  rcases k with _ | _ | _ | r
  · exact not_grzegorczykRec₁_zero_double (@hsub (fun x ↦ 2 * x) grzegorczykRec₁_double)
  · exact not_grzegorczykRec₁_one_sq_succ (@hsub (fun x ↦ (x + 1) ^ 2) grzegorczykRec₁_sq_succ)
  · exact not_grzegorczykRec₁_two_two_pow (@hsub (fun x ↦ 2 ^ x) grzegorczykRec₁_two_pow)
  · exact not_grzegorczykRec₁_tower r (@hsub (grzegorczykTower (r + 2)) (grzegorczykRec₁_tower r))

private theorem exists_grzegorczykRec_of_primrec' {m : ℕ} {f : List.Vector ℕ m → ℕ}
    (hf : Nat.Primrec' f) : ∃ k, GrzegorczykRec k f := by
  induction hf with
  | zero => exact ⟨0, .zero⟩ | succ => exact ⟨0, .succ⟩ | get i => exact ⟨0, .get i⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨kf, hkf⟩ := ihf
    obtain ⟨C, hC⟩ := exists_forall_of_monotone (fun _ _ _ hab h ↦ h.mono hab) ihg
    exact ⟨max kf C, .comp g (hkf.mono (le_max_left _ _)) fun i ↦ (hC i).mono (le_max_right _ _)⟩
  | @prec n f g _ _ ihf ihg =>
    obtain ⟨k₁, hkf⟩ := ihf; obtain ⟨k₂, hkg⟩ := ihg
    let s := max k₁ k₂
    have hf3 : GrzegorczykRec (s + 3) f := hkf.mono ((le_max_left k₁ k₂).trans (by omega))
    have hg3 : GrzegorczykRec (s + 3) g := hkg.mono ((le_max_right k₁ k₂).trans (by omega))
    obtain ⟨cf, hcf⟩ := hf3.exists_lt_iterate_grzegorczykTower
    obtain ⟨cg, hcg⟩ := hg3.exists_lt_iterate_grzegorczykTower
    let c := max cf cg + 1
    have hrec_lt : ∀ (y : ℕ) (x : List.Vector ℕ n),
        (y.rec (f x) fun j IH ↦ g (j ::ᵥ IH ::ᵥ x)) <
          (grzegorczykTower (s + 1))^[c * (y + 1)] (max y x.supNorm) := fun y x ↦ by
      induction y with
      | zero =>
        simp only [zero_add, mul_one, zero_le, max_eq_right]
        exact (hcf x).trans_le ((strictMono_iterate_grzegorczykTower_left (s + 1) _).monotone
          (by omega))
      | succ y ihy =>
        let IH : ℕ := y.rec (f x) fun j IH ↦ g (j ::ᵥ IH ::ᵥ x)
        have hM : max y x.supNorm < (grzegorczykTower (s + 1))^[c * (y + 1)] (max y x.supNorm) :=
          (lt_grzegorczykTower_self (s + 1) (max y x.supNorm)).trans_le
            ((strictMono_iterate_grzegorczykTower_left (s + 1) _).monotone
              (Nat.mul_pos (by omega : 0 < c) (by omega : 0 < y + 1)))
        have hsup : (y ::ᵥ IH ::ᵥ x).supNorm <
            (grzegorczykTower (s + 1))^[c * (y + 1)] (max y x.supNorm) := by
          simp only [List.Vector.supNorm_cons, max_lt_iff]
          exact ⟨(le_max_left _ _).trans_lt hM, ihy, (le_max_right _ _).trans_lt hM⟩
        have hstep : (grzegorczykTower (s + 1))^[c] (y ::ᵥ IH ::ᵥ x).supNorm <
            (grzegorczykTower (s + 1))^[c * (y + 2)] (max y x.supNorm) := by
          simpa only [← Function.iterate_add_apply, show c + c * (y + 1) = c * (y + 2) by ring]
            using strictMono_iterate_grzegorczykTower (s + 1) c hsup
        exact ((hcg _).trans_le ((strictMono_iterate_grzegorczykTower_left (s + 1) _).monotone
          (by omega : cg ≤ c))).trans (hstep.trans_le
          (monotone_iterate_grzegorczykTower (s + 1) _ (max_le_max_right _ (Nat.le_succ y))))
    have hself_le : ∀ z : ℕ, z ≤ (grzegorczykTower (s + 1))^[z] 2 := fun z ↦ by
      induction z with
      | zero => simp
      | succ z ihz =>
        rw [Function.iterate_succ_apply']
        have := lt_grzegorczykTower_self (s + 1) ((grzegorczykTower (s + 1))^[z] 2); omega
    let U : List.Vector ℕ (n + 1) → ℕ := fun v ↦ c * (v.head + 1) + v.supNorm
    have hU : GrzegorczykRec (s + 4) U :=
      (GrzegorczykRec.add (k := s + 4) (by omega)).comp₂
        ((GrzegorczykRec.mul (k := s + 4) (by omega)).comp₂ (GrzegorczykRec.const c)
          (GrzegorczykRec.succ.comp₁ _ GrzegorczykRec.head)) GrzegorczykRec.supNorm
    refine ⟨s + 4, GrzegorczykRec.boundedPrec hf3.mono_succ hg3.mono_succ
      ((grzegorczykRec₁_tower s).comp₁ hU) fun v ↦ ?_⟩
    have hv_sup : max v.head v.tail.supNorm = v.supNorm := by
      conv_rhs => rw [← List.Vector.cons_head_tail v, List.Vector.supNorm_cons]
    exact (hv_sup ▸ (hrec_lt v.head v.tail).le).trans <|
      (monotone_iterate_grzegorczykTower (s + 1) _ (hself_le v.supNorm)).trans <| by
        rw [← Function.iterate_add_apply]
        exact (strictMono_iterate_grzegorczykTower_left (s + 1) 2).monotone (Nat.le_succ _)

/-- Exhaustion of `Nat.Primrec'`: `(∃ k, GrzegorczykRec k f) ↔ Nat.Primrec' f`. -/
theorem exists_grzegorczykRec_iff_primrec' {m : ℕ} {f : List.Vector ℕ m → ℕ} :
    (∃ k, GrzegorczykRec k f) ↔ Nat.Primrec' f :=
  ⟨fun ⟨_, hk⟩ ↦ hk.to_primrec', exists_grzegorczykRec_of_primrec'⟩

/-- Set-theoretic union form of multivariate Grzegorczyk exhaustion. -/
theorem iUnion_grzegorczykRec_eq_primrec' (m : ℕ) :
    (⋃ k : ℕ, {f : List.Vector ℕ m → ℕ | GrzegorczykRec k f}) = {f | Nat.Primrec' f} := by
  ext f; simp [exists_grzegorczykRec_iff_primrec']

/-- Unary exhaustion: `(∃ k, GrzegorczykRec₁ k f) ↔ Primrec f`. -/
theorem exists_grzegorczykRec₁_iff_primrec {f : ℕ → ℕ} :
    (∃ k, GrzegorczykRec₁ k f) ↔ _root_.Primrec f := by
  rw [← Nat.Primrec'.prim_iff₁, ← exists_grzegorczykRec_iff_primrec']; simp

/-- Set-theoretic union form of unary Grzegorczyk exhaustion. -/
theorem iUnion_grzegorczykRec₁_eq_primrec :
    (⋃ k : ℕ, {f : ℕ → ℕ | GrzegorczykRec₁ k f}) = {f | _root_.Primrec f} := by
  ext f; simp [exists_grzegorczykRec_iff_primrec', Nat.Primrec'.prim_iff₁]

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Non-vacuity witness: at every level `k` and arity `m`, there exists a function in
`GrzegorczykRec k`. -/
theorem exists_grzegorczykRec (k m : ℕ) : ∃ f : List.Vector ℕ m → ℕ, GrzegorczykRec k f :=
  ⟨List.Vector.supNorm, GrzegorczykRec.supNorm⟩

/-- Non-tautology witness: at every level `k` and positive arity `m + 1`, there exists a function in
`GrzegorczykRec (k + 1)` that does not belong to `GrzegorczykRec k`. -/
theorem exists_not_grzegorczykRec (k m : ℕ) :
    ∃ f : List.Vector ℕ (m + 1) → ℕ, GrzegorczykRec (k + 1) f ∧ ¬ GrzegorczykRec k f := by
  obtain ⟨f, hf₁, hf₀⟩ := Set.exists_of_ssubset (ssubset_grzegorczykRec₁ k)
  refine ⟨fun v ↦ f v.head, hf₁.comp₁ GrzegorczykRec.head, fun h ↦ hf₀ ?_⟩
  have hpad : GrzegorczykRec.Vec k fun u : List.Vector ℕ 1 ↦
      u.head ::ᵥ List.Vector.ofFn (fun _ : Fin m ↦ 0) :=
    GrzegorczykRec.head.cons fun _ ↦ (GrzegorczykRec.const 0).of_eq fun _ ↦ by simp
  exact (h.comp' hpad).of_eq fun u ↦ by simp

/-- Non-vacuity witness: at every level `k`, there exists a unary function in
`GrzegorczykRec₁ k`. -/
theorem exists_grzegorczykRec₁ (k : ℕ) : ∃ f : ℕ → ℕ, GrzegorczykRec₁ k f :=
  ⟨Nat.succ, GrzegorczykRec.succ⟩

/-- Non-tautology witness: at every level `k`, there exists a unary function in
`GrzegorczykRec₁ (k + 1)` that does not belong to `GrzegorczykRec₁ k`. -/
theorem exists_not_grzegorczykRec₁ (k : ℕ) :
    ∃ f : ℕ → ℕ, GrzegorczykRec₁ (k + 1) f ∧ ¬ GrzegorczykRec₁ k f :=
  Set.exists_of_ssubset (ssubset_grzegorczykRec₁ k)

/-- Non-vacuity witness: at every level `k`, there exists a binary function in
`GrzegorczykRec₂ k`. -/
theorem exists_grzegorczykRec₂ (k : ℕ) : ∃ f : ℕ → ℕ → ℕ, GrzegorczykRec₂ k f :=
  ⟨Nat.max, GrzegorczykRec.max⟩

/-- Non-tautology witness: at every level `k`, there exists a binary function in
`GrzegorczykRec₂ (k + 1)` that does not belong to `GrzegorczykRec₂ k`. -/
theorem exists_not_grzegorczykRec₂ (k : ℕ) :
    ∃ f : ℕ → ℕ → ℕ, GrzegorczykRec₂ (k + 1) f ∧ ¬ GrzegorczykRec₂ k f := by
  obtain ⟨f, hf₁, hf₀⟩ := exists_not_grzegorczykRec₁ k
  refine ⟨fun x _ ↦ f x, hf₁.comp₁ GrzegorczykRec.head, fun h ↦ hf₀ ?_⟩
  exact (h.comp₂ GrzegorczykRec.head (GrzegorczykRec.const 0)).of_eq fun _ ↦ rfl

/-- Non-vacuity witness: at every level `k` and arities `n, m`, there exists a vector map in
`GrzegorczykRec.Vec k`. -/
theorem GrzegorczykRec.exists_vec (k n m : ℕ) :
    ∃ f : List.Vector ℕ n → List.Vector ℕ m, GrzegorczykRec.Vec k f :=
  ⟨fun _ ↦ List.Vector.ofFn fun _ ↦ 0, fun _ ↦ (GrzegorczykRec.const 0).of_eq fun _ ↦ by simp⟩

/-- Non-tautology witness: at every level `k` and positive arities `n + 1, m + 1`, there exists a
vector map failing `GrzegorczykRec.Vec k`. -/
theorem GrzegorczykRec.exists_not_vec (k n m : ℕ) :
    ∃ f : List.Vector ℕ (n + 1) → List.Vector ℕ (m + 1), ¬ GrzegorczykRec.Vec k f := by
  obtain ⟨g, -, hg⟩ := exists_not_grzegorczykRec k n
  refine ⟨fun v ↦ List.Vector.ofFn fun _ ↦ g v, fun h ↦ hg ?_⟩
  exact (h 0).of_eq fun v ↦ by simp

end Nat
