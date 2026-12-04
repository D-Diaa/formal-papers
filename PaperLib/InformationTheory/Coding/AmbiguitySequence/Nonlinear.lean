module

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Global Differential Uniformity, PNFs, and APNFs

Global differential uniformity, perfect nonlinear functions (PNFs), and almost perfect
nonlinear functions (APNFs) over finite abelian groups:

1. **Differential uniformity**: `diffSetCard`, fiber-sum identity `sum_diffSetCard_eq_card`,
   and global nonlinearity measure `nonlinearityMeasure`, with the bound `|A| ≤ P_f · |B|`.
2. **Perfect and almost perfect nonlinear functions**: `IsPerfectNonlinear` (`P_f = |A| / |B|`),
   the uniform-fiber characterization `isPerfectNonlinear_iff_forall_diffSetCard_mul`, the
   equal-cardinality injective-difference equivalence `isPerfectNonlinear_self_iff_injective`,
   and `IsAlmostPerfectNonlinear` (`|A| = |B|` and `P_f ≤ 2`).
3. **Unconditional witness**: the quadratic bent map `(x, y) ↦ x * y` on
   `ZMod 2 × ZMod 2 → ZMod 2` achieving `P_f = 2 = |A| / |B|`.

## Main definitions

* `PaperLib.InformationTheory.diffSetCard`: solution count of `f (x + a) - f x = b`.
* `PaperLib.InformationTheory.nonlinearityMeasure`: global differential uniformity `P_f`.
* `PaperLib.InformationTheory.IsPerfectNonlinear`: perfect nonlinear function (PNF) predicate.
* `PaperLib.InformationTheory.IsAlmostPerfectNonlinear`:
  almost perfect nonlinear function (APNF) predicate.

## Main results

* `PaperLib.InformationTheory.sum_diffSetCard_eq_card`: fiber-sum identity over `B`.
* `PaperLib.InformationTheory.diffSetCard_le_nonlinearityMeasure`,
  `PaperLib.InformationTheory.card_le_nonlinearityMeasure_mul_card`,
  `PaperLib.InformationTheory.nonlinearityMeasure_pos`: bounds on `P_f` and `|A| ≤ P_f · |B|`.
* `PaperLib.InformationTheory.isPerfectNonlinear_iff_forall_diffSetCard_mul`,
  `PaperLib.InformationTheory.isPerfectNonlinear_self_iff_injective`: PNF characterizations.
* `PaperLib.InformationTheory.IsPerfectNonlinear.isAlmostPerfectNonlinear`:
  every equal-cardinality PNF is APNF.
* `PaperLib.InformationTheory.nonlinearityMeasure_mul_zmod_two_prod`,
  `PaperLib.InformationTheory.isPerfectNonlinear_mul_zmod_two_prod`:
  quadratic bent PNF witness on `ZMod 2 × ZMod 2 → ZMod 2`.

## References

* R. S. Coulter and R. W. Matthews, *Planar Functions and Planes of Lenz-Barlotti Class II*,
  Designs, Codes and Cryptography, 1997, doi:10.1023/a:1008292303803.
* T. Beth and C. Ding, *On Almost Perfect Nonlinear Permutations*, Springer, 2007,
  doi:10.1007/3-540-48285-7_7.
* H. Dobbertin, *Almost perfect nonlinear power functions on GF(2^n): the Welch case*,
  IEEE Transactions on Information Theory, 1999, doi:10.1109/18.761283.
-/

public section

namespace PaperLib.InformationTheory

/-! ### Global differential uniformity, PNFs, and APNFs -/

section DiffSetCard

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [DecidableEq B]

/-- The number of solutions `x : A` to the difference equation `f (x + a) - f x = b`. -/
@[expose] def diffSetCard (f : A → B) (a : A) (b : B) : ℕ :=
  (Finset.univ.filter fun x : A ↦ f (x + a) - f x = b).card

/-- Definitional expansion of `PaperLib.InformationTheory.diffSetCard`. -/
lemma diffSetCard_def (f : A → B) (a : A) (b : B) :
    diffSetCard f a b = (Finset.univ.filter fun x : A ↦ f (x + a) - f x = b).card := rfl

/-- Membership characterization for `0 < diffSetCard f a b`. -/
lemma diffSetCard_pos_iff {f : A → B} {a : A} {b : B} :
    0 < diffSetCard f a b ↔ ∃ x : A, f (x + a) - f x = b := by
  rw [diffSetCard, Finset.card_pos]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩⟩

/-- For a fixed shift `a`, `diffSetCard f a b ≤ 1` if and only if the difference `b` is attained
at most once. -/
lemma diffSetCard_le_one_iff {f : A → B} {a : A} {b : B} :
    diffSetCard f a b ≤ 1 ↔
      ∀ x₁ x₂ : A, f (x₁ + a) - f x₁ = b → f (x₂ + a) - f x₂ = b → x₁ = x₂ := by
  rw [diffSetCard, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h x₁ x₂ h₁ h₂ ↦ h x₁ h₁ x₂ h₂, fun h x₁ h₁ x₂ h₂ ↦ h x₁ x₂ h₁ h₂⟩

/-- `diffSetCard f a b = 1` if and only if there is a unique `x : A` solving
`f (x + a) - f x = b`. -/
lemma diffSetCard_eq_one_iff {f : A → B} {a : A} {b : B} :
    diffSetCard f a b = 1 ↔ ∃! x : A, f (x + a) - f x = b := by
  rw [diffSetCard, Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hmem : x ∈ Finset.univ.filter fun z : A ↦ f (z + a) - f z = b :=
      hx ▸ Finset.mem_singleton_self x
    refine ⟨x, (Finset.mem_filter.mp hmem).2, fun y hy ↦ ?_⟩
    exact Finset.mem_singleton.mp (hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, Finset.ext fun y ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ hx⟩

/-- Every difference fiber has cardinality at most `Fintype.card A`. -/
lemma diffSetCard_le_card (f : A → B) (a : A) (b : B) :
    diffSetCard f a b ≤ Fintype.card A := by
  simpa [diffSetCard] using Finset.card_filter_le (Finset.univ : Finset A) _

/-- Negating both shift and target preserves `diffSetCard`. -/
lemma diffSetCard_neg (f : A → B) (a : A) (b : B) :
    diffSetCard f (-a) (-b) = diffSetCard f a b := by
  rw [diffSetCard_def, diffSetCard_def]
  refine Finset.card_bij (fun x _ ↦ x - a) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [sub_add_cancel, sub_eq_add_neg x a, ← neg_sub, hx, neg_neg]
  · intro x₁ _ x₂ _ h
    exact sub_left_inj.mp h
  · intro y hy
    refine ⟨y + a, ?_, add_sub_cancel_right y a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [add_neg_cancel_right, ← neg_sub, hy]

/-- At zero shift, `diffSetCard f 0 b` equals `Fintype.card A` for `b = 0` and `0` otherwise. -/
@[simp]
lemma diffSetCard_zero (f : A → B) (b : B) :
    diffSetCard f 0 b = if b = 0 then Fintype.card A else 0 := by
  split_ifs with hb
  · subst hb
    simp [diffSetCard]
  · simp [diffSetCard, Ne.symm hb]

/-- Summing `diffSetCard f a b` over all `b : B` yields `Fintype.card A`. -/
theorem sum_diffSetCard_eq_card [Fintype B] (f : A → B) (a : A) :
    ∑ b : B, diffSetCard f a b = Fintype.card A := by
  simpa [diffSetCard] using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset A) (Finset.univ : Finset B) (fun x ↦ f (x + a) - f x)

end DiffSetCard

section GlobalNonlinearity

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A]
  [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The global nonlinearity measure `P_f = max_{a ≠ 0} max_b |{x ∈ A : f (x + a) - f x = b}|`. -/
@[expose] def nonlinearityMeasure (f : A → B) : ℕ :=
  (Finset.univ.erase (0 : A)).sup fun a ↦ Finset.univ.sup fun b ↦ diffSetCard f a b

/-- Definitional expansion of `PaperLib.InformationTheory.nonlinearityMeasure`. -/
lemma nonlinearityMeasure_def (f : A → B) :
    nonlinearityMeasure f =
      (Finset.univ.erase (0 : A)).sup fun a ↦ Finset.univ.sup fun b ↦ diffSetCard f a b := rfl

/-- Every nonzero shift `a` and output `b` has difference count bounded by
`nonlinearityMeasure f`. -/
theorem diffSetCard_le_nonlinearityMeasure {f : A → B} {a : A} (ha : a ≠ 0) (b : B) :
    diffSetCard f a b ≤ nonlinearityMeasure f := by
  have ha' : a ∈ Finset.univ.erase (0 : A) := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
  calc
    diffSetCard f a b ≤ Finset.univ.sup fun b' ↦ diffSetCard f a b' :=
      Finset.le_sup (f := fun b' ↦ diffSetCard f a b') (Finset.mem_univ b)
    _ ≤ nonlinearityMeasure f :=
      Finset.le_sup (f := fun a' ↦ Finset.univ.sup fun b' ↦ diffSetCard f a' b') ha'

/-- Characterization of `nonlinearityMeasure f ≤ k`. -/
lemma nonlinearityMeasure_le_iff {f : A → B} {k : ℕ} :
    nonlinearityMeasure f ≤ k ↔ ∀ a : A, a ≠ 0 → ∀ b : B, diffSetCard f a b ≤ k := by
  simp [nonlinearityMeasure, Finset.sup_le_iff]

/-- The nonlinearity measure never exceeds `Fintype.card A`. -/
lemma nonlinearityMeasure_le_card (f : A → B) : nonlinearityMeasure f ≤ Fintype.card A :=
  nonlinearityMeasure_le_iff.mpr fun a _ b ↦ diffSetCard_le_card f a b

/-- For a nontrivial domain `A`, `|A| ≤ nonlinearityMeasure f * |B|`. -/
theorem card_le_nonlinearityMeasure_mul_card (hA : Nontrivial A) (f : A → B) :
    Fintype.card A ≤ nonlinearityMeasure f * Fintype.card B := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  calc
    Fintype.card A = ∑ b : B, diffSetCard f a b := (sum_diffSetCard_eq_card f a).symm
    _ ≤ ∑ _b : B, nonlinearityMeasure f :=
      Finset.sum_le_sum fun b _ ↦ diffSetCard_le_nonlinearityMeasure ha b
    _ = nonlinearityMeasure f * Fintype.card B := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- For a nontrivial domain `A`, `nonlinearityMeasure f` is strictly positive. -/
lemma nonlinearityMeasure_pos (hA : Nontrivial A) (f : A → B) : 0 < nonlinearityMeasure f := by
  by_contra h
  have hle := card_le_nonlinearityMeasure_mul_card hA f
  rw [show nonlinearityMeasure f = 0 from by omega, zero_mul] at hle
  exact Nat.not_lt.mpr hle Fintype.card_pos

/-- A function `f : A → B` between finite abelian groups with nontrivial domain `A` is a
perfect nonlinear function (PNF) when `nonlinearityMeasure f = |A| / |B|`. -/
@[expose] def IsPerfectNonlinear (f : A → B) : Prop :=
  Nontrivial A ∧ (nonlinearityMeasure f : ℝ) = (Fintype.card A : ℝ) / (Fintype.card B : ℝ)

/-- Definitional expansion of `PaperLib.InformationTheory.IsPerfectNonlinear`. -/
lemma isPerfectNonlinear_def (f : A → B) :
    IsPerfectNonlinear f =
      (Nontrivial A ∧ (nonlinearityMeasure f : ℝ) = (Fintype.card A : ℝ) / (Fintype.card B : ℝ)) :=
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsPerfectNonlinear`. -/
@[grind =]
lemma isPerfectNonlinear_iff {f : A → B} :
    IsPerfectNonlinear f ↔
      Nontrivial A ∧ (nonlinearityMeasure f : ℝ) = (Fintype.card A : ℝ) / (Fintype.card B : ℝ) :=
  Iff.rfl

/-- `f : A → B` is perfect nonlinear if and only if `A` is nontrivial and every difference fiber
for `a ≠ 0` has exact size `|A| / |B|`. -/
theorem isPerfectNonlinear_iff_forall_diffSetCard_mul {f : A → B} :
    IsPerfectNonlinear f ↔
      Nontrivial A ∧
        ∀ a : A, a ≠ 0 → ∀ b : B, diffSetCard f a b * Fintype.card B = Fintype.card A := by
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rintro ⟨hA, hreal⟩
    refine ⟨hA, fun a ha b ↦ ?_⟩
    have hmul : nonlinearityMeasure f * Fintype.card B = Fintype.card A := by
      exact_mod_cast (eq_div_iff hBpos.ne').mp hreal
    have hsum : ∑ b' : B, diffSetCard f a b' = ∑ _b' : B, nonlinearityMeasure f := by
      rw [sum_diffSetCard_eq_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hmul]
    have heq := (Finset.sum_eq_sum_iff_of_le fun b' _ ↦
      diffSetCard_le_nonlinearityMeasure ha b').mp hsum b (Finset.mem_univ b)
    rw [heq, hmul]
  · rintro ⟨hA, hforall⟩
    refine ⟨hA, ?_⟩
    obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
    let c := diffSetCard f a₀ (0 : B)
    have hconst : ∀ a : A, a ≠ 0 → ∀ b : B, diffSetCard f a b = c := fun a ha b ↦
      Nat.mul_right_cancel Fintype.card_pos (by rw [hforall a ha b, hforall a₀ ha₀ 0])
    have hM_eq : nonlinearityMeasure f = c := le_antisymm
      (nonlinearityMeasure_le_iff.mpr fun a ha b ↦ (hconst a ha b).le)
      (diffSetCard_le_nonlinearityMeasure ha₀ 0)
    have hmul : nonlinearityMeasure f * Fintype.card B = Fintype.card A := by
      rw [hM_eq]; exact hforall a₀ ha₀ 0
    exact (eq_div_iff hBpos.ne').mpr (by exact_mod_cast hmul)

/-- When `|A| = |B|` and `A` is nontrivial, `f : A → B` is perfect nonlinear if and only if
every nonzero difference map `x ↦ f (x + a) - f x` is injective. -/
theorem isPerfectNonlinear_self_iff_injective {f : A → B} (hcard : Fintype.card A = Fintype.card B)
    (hA : Nontrivial A) :
    IsPerfectNonlinear f ↔
      ∀ a : A, a ≠ 0 → Function.Injective (fun x : A ↦ f (x + a) - f x) := by
  rw [isPerfectNonlinear_iff_forall_diffSetCard_mul]
  have hBpos : 0 < Fintype.card B := Fintype.card_pos
  constructor
  · rintro ⟨_, hmul⟩ a ha x₁ x₂ hx
    have hm := hmul a ha (f (x₁ + a) - f x₁)
    rw [hcard] at hm
    have h1 : diffSetCard f a (f (x₁ + a) - f x₁) = 1 :=
      Nat.eq_of_mul_eq_mul_right hBpos (by simpa using hm)
    exact (diffSetCard_le_one_iff.mp h1.le) x₁ x₂ rfl hx.symm
  · intro hinj
    refine ⟨hA, fun a ha b ↦ ?_⟩
    have hbij : Function.Bijective (fun x : A ↦ f (x + a) - f x) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj a ha, hcard⟩
    obtain ⟨x, hx⟩ := hbij.surjective b
    have h1 : diffSetCard f a b = 1 :=
      diffSetCard_eq_one_iff.mpr ⟨x, hx, fun y hy ↦ hbij.injective (hy.trans hx.symm)⟩
    rw [h1, one_mul, hcard]

/-- A function `f : A → B` between finite abelian groups of the same cardinality with nontrivial
domain `A` is almost perfect nonlinear (APN) when `nonlinearityMeasure f ≤ 2`. -/
@[expose] def IsAlmostPerfectNonlinear (f : A → B) : Prop :=
  Nontrivial A ∧ Fintype.card A = Fintype.card B ∧ nonlinearityMeasure f ≤ 2

/-- Definitional expansion of `PaperLib.InformationTheory.IsAlmostPerfectNonlinear`. -/
lemma isAlmostPerfectNonlinear_def (f : A → B) :
    IsAlmostPerfectNonlinear f =
      (Nontrivial A ∧ Fintype.card A = Fintype.card B ∧ nonlinearityMeasure f ≤ 2) := rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsAlmostPerfectNonlinear`. -/
@[grind =]
lemma isAlmostPerfectNonlinear_iff {f : A → B} :
    IsAlmostPerfectNonlinear f ↔
      Nontrivial A ∧ Fintype.card A = Fintype.card B ∧ nonlinearityMeasure f ≤ 2 :=
  Iff.rfl

/-- Every perfect nonlinear function between groups of equal cardinality is almost perfect
nonlinear. -/
theorem IsPerfectNonlinear.isAlmostPerfectNonlinear {f : A → B}
    (hcard : Fintype.card A = Fintype.card B) (hf : IsPerfectNonlinear f) :
    IsAlmostPerfectNonlinear f := by
  rcases isPerfectNonlinear_iff_forall_diffSetCard_mul.mp hf with ⟨hA, hmul⟩
  refine ⟨hA, hcard, nonlinearityMeasure_le_iff.mpr fun a ha b ↦ ?_⟩
  have h1 := hmul a ha b
  rw [hcard] at h1
  have hcard1 : diffSetCard f a b = 1 :=
    Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := B)) (by simpa using h1)
  omega

end GlobalNonlinearity

/-! ### Unconditional bent witness -/

section Witnesses

/-- The quadratic bent function `(x, y) ↦ x * y` on `ZMod 2 × ZMod 2 → ZMod 2` has global
nonlinearity measure `2`. -/
theorem nonlinearityMeasure_mul_zmod_two_prod :
    nonlinearityMeasure (fun p : ZMod 2 × ZMod 2 ↦ p.1 * p.2) = 2 := by
  let g : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ p.1 * p.2
  refine le_antisymm ?_ ?_
  · refine nonlinearityMeasure_le_iff.mpr fun ⟨a₁, a₂⟩ ha b ↦ ?_
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b
    · exfalso; exact ha rfl
    · exfalso; exact ha rfl
    all_goals decide
  · have h2 : diffSetCard g (1, 0) 0 = 2 := by
      rw [diffSetCard_def, show (Finset.univ.filter fun x : ZMod 2 × ZMod 2 ↦
          g (x + (1, 0)) - g x = 0) = {(0, 0), (1, 0)} from by
        ext ⟨x₁, x₂⟩; fin_cases x₁ <;> fin_cases x₂ <;> decide]
      decide
    calc
      2 = diffSetCard g (1, 0) 0 := h2.symm
      _ ≤ nonlinearityMeasure g :=
        diffSetCard_le_nonlinearityMeasure (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 0)) 0

/-- The quadratic bent function `(x, y) ↦ x * y` on `ZMod 2 × ZMod 2 → ZMod 2` is a global PNF. -/
theorem isPerfectNonlinear_mul_zmod_two_prod :
    IsPerfectNonlinear (fun p : ZMod 2 × ZMod 2 ↦ p.1 * p.2) := by
  rw [isPerfectNonlinear_iff, nonlinearityMeasure_mul_zmod_two_prod]
  refine ⟨⟨⟨(0, 0), (1, 0), by decide⟩⟩, ?_⟩
  norm_num [Fintype.card_prod, ZMod.card]

end Witnesses

end PaperLib.InformationTheory
