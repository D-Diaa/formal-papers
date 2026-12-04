module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Markov Operators, Doob `h`-Transforms, and Abstract Kuzmin–Lipschitz Equidistribution

This module develops set-restricted real Markov operators (`MeasureTheory.IsMarkovOperatorOn`),
Doob `h`-transforms (`MeasureTheory.doobTransform`), and the abstract Kuzmin–Lipschitz geometric
equidistribution theorem on pseudo-metric measure spaces:

- Pointwise Markov operators on a domain `s : Set α` satisfying additivity, real scalar
  homogeneity, monotonicity on `s`, and unit preservation, together with locality (`Set.EqOn`
  invariance), constant/subtraction/order/interval-sandwich bounds, absolute-value sublinearity,
  composition closure, and iterate closure.
- Doob `h`-conjugacy `(P u)(x) = L(u · h)(x) / h(x)` characterizing when `doobTransform L h` is a
  Markov operator via positive eigenfunctions `L h = h` on `s` and relating `n`-fold iterates of
  `doobTransform L h` and `L`.
- Abstract Kuzmin–Lipschitz geometric equidistribution: when an operator contracts the Lipschitz
  seminorm on a bounded measurable set `s` by a factor `θ` while preserving weighted integrals
  against a probability density `ρ` on `s`, its iterates converge geometrically (and uniformly on
  `s` when `θ < 1`) to the `ρ`-weighted integral.

## Main declarations

- `MeasureTheory.IsMarkovOperatorOn`: predicate that `P : (α → ℝ) → (α → ℝ)` is additive,
  `ℝ`-homogeneous, monotone on `s`, and preserves `1` on `s`.
- `MeasureTheory.doobTransform`: Doob `h`-transform `u ↦ fun x ↦ L (fun y ↦ u y * h y) x / h x`.
- `MeasureTheory.IsMarkovOperatorOn.mem_Icc_of_mem_Icc`, `MeasureTheory.IsMarkovOperatorOn.comp`,
  `MeasureTheory.IsMarkovOperatorOn.iterate`: Kuzmin interval sandwich bound and semigroup closure.
- `MeasureTheory.isMarkovOperatorOn_doobTransform_iff`,
  `MeasureTheory.iterate_doobTransform_mul`, `MeasureTheory.iterate_doobTransform_apply`,
  `MeasureTheory.iterate_eq_iterate_doobTransform_mul`: Doob Markov criterion and iterate
  conjugacy.
- `MeasureTheory.lipschitzOnWith_iterate_of_contract`,
  `MeasureTheory.abs_sub_setIntegral_le_of_lipschitzOnWith`,
  `MeasureTheory.setIntegral_iterate_mul_eq_of_lipschitz_contract`,
  `MeasureTheory.abs_iterate_sub_setIntegral_le`,
  `MeasureTheory.abs_iterate_sub_setIntegral_le_of_lipschitz_contract`,
  `MeasureTheory.tendstoUniformlyOn_iterate_of_lipschitz_contract`,
  `MeasureTheory.tendsto_iterate_of_lipschitz_contract`: abstract Kuzmin–Lipschitz geometric
  equidistribution and uniform/pointwise convergence.
-/

public section

namespace MeasureTheory

section MarkovOperatorDefs

variable {α : Type*}

/-- A real-valued operator `P : (α → ℝ) → (α → ℝ)` is a Markov operator on `s : Set α` if on `s`
it is additive, homogeneous with respect to real scalars, monotone with respect to pointwise order
on `s`, and preserves the constant unit function `1`. -/
def IsMarkovOperatorOn (s : Set α) (P : (α → ℝ) → (α → ℝ)) : Prop :=
  (∀ f g : α → ℝ, ∀ x ∈ s, P (f + g) x = P f x + P g x) ∧
    (∀ (c : ℝ) (f : α → ℝ), ∀ x ∈ s, P (c • f) x = c * P f x) ∧
    (∀ ⦃f g : α → ℝ⦄, (∀ y ∈ s, f y ≤ g y) → ∀ x ∈ s, P f x ≤ P g x) ∧
    (∀ x ∈ s, P 1 x = 1)

/-- Definitional equality unfolding `MeasureTheory.IsMarkovOperatorOn`. -/
lemma isMarkovOperatorOn_def (s : Set α) (P : (α → ℝ) → (α → ℝ)) :
    IsMarkovOperatorOn s P =
      ((∀ f g : α → ℝ, ∀ x ∈ s, P (f + g) x = P f x + P g x) ∧
        (∀ (c : ℝ) (f : α → ℝ), ∀ x ∈ s, P (c • f) x = c * P f x) ∧
        (∀ ⦃f g : α → ℝ⦄, (∀ y ∈ s, f y ≤ g y) → ∀ x ∈ s, P f x ≤ P g x) ∧
        (∀ x ∈ s, P 1 x = 1)) := by
  rfl

/-- Logical characterization of `MeasureTheory.IsMarkovOperatorOn` by additivity, scalar
homogeneity, monotonicity on `s`, and unit preservation on `s`. -/
@[simp, grind =]
lemma isMarkovOperatorOn_iff (s : Set α) (P : (α → ℝ) → (α → ℝ)) :
    IsMarkovOperatorOn s P ↔
      (∀ f g : α → ℝ, ∀ x ∈ s, P (f + g) x = P f x + P g x) ∧
        (∀ (c : ℝ) (f : α → ℝ), ∀ x ∈ s, P (c • f) x = c * P f x) ∧
        (∀ ⦃f g : α → ℝ⦄, (∀ y ∈ s, f y ≤ g y) → ∀ x ∈ s, P f x ≤ P g x) ∧
        (∀ x ∈ s, P 1 x = 1) := by
  rfl

/-- Pointwise additivity of a Markov operator on `s`. -/
lemma IsMarkovOperatorOn.map_add_on {s : Set α} {P : (α → ℝ) → (α → ℝ)}
    (hP : IsMarkovOperatorOn s P) (f g : α → ℝ) {x : α} (hx : x ∈ s) :
    P (f + g) x = P f x + P g x := by
  exact hP.1 f g x hx

/-- Pointwise real scalar homogeneity of a Markov operator on `s`. -/
lemma IsMarkovOperatorOn.map_smul_on {s : Set α} {P : (α → ℝ) → (α → ℝ)}
    (hP : IsMarkovOperatorOn s P) (c : ℝ) (f : α → ℝ) {x : α} (hx : x ∈ s) :
    P (c • f) x = c * P f x := by
  exact hP.2.1 c f x hx

/-- Monotonicity of a Markov operator on `s` from pointwise dominance on `s`. -/
lemma IsMarkovOperatorOn.mono_on {s : Set α} {P : (α → ℝ) → (α → ℝ)}
    (hP : IsMarkovOperatorOn s P) {f g : α → ℝ} (hfg : ∀ y ∈ s, f y ≤ g y) {x : α} (hx : x ∈ s) :
    P f x ≤ P g x := by
  exact hP.2.2.1 hfg x hx

/-- Preservation of `1 : α → ℝ` on `s` by a Markov operator. -/
lemma IsMarkovOperatorOn.map_one_on {s : Set α} {P : (α → ℝ) → (α → ℝ)}
    (hP : IsMarkovOperatorOn s P) {x : α} (hx : x ∈ s) :
    P 1 x = 1 := by
  exact hP.2.2.2 x hx

/-- Preservation of `fun _ ↦ 1` on `s` by a Markov operator. -/
lemma IsMarkovOperatorOn.map_fun_one_on {s : Set α} {P : (α → ℝ) → (α → ℝ)}
    (hP : IsMarkovOperatorOn s P) {x : α} (hx : x ∈ s) :
    P (fun _ ↦ 1) x = 1 :=
  hP.map_one_on hx

/-- The identity operator on `α → ℝ` is a Markov operator on every set `s : Set α`. -/
lemma isMarkovOperatorOn_id (s : Set α) : IsMarkovOperatorOn s id := by
  exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ hfg x hx ↦ hfg x hx, fun _ _ ↦ rfl⟩

/-- Pointwise negation `f ↦ -f` is not a Markov operator on any nonempty set `s`. -/
lemma not_isMarkovOperatorOn_neg {s : Set α} (hs : s.Nonempty) :
    ¬ IsMarkovOperatorOn s (fun f x ↦ -f x) := by
  intro hP
  obtain ⟨x, hx⟩ := hs
  have h1 : -(1 : ℝ) = 1 := hP.map_fun_one_on hx
  linarith

/-- Doubling `f ↦ 2 * f` is not a Markov operator on any nonempty set `s`. -/
lemma not_isMarkovOperatorOn_two_smul {s : Set α} (hs : s.Nonempty) :
    ¬ IsMarkovOperatorOn s (fun f x ↦ 2 * f x) := by
  intro hP
  obtain ⟨x, hx⟩ := hs
  have h1 : (2 : ℝ) * 1 = 1 := hP.map_fun_one_on hx
  linarith

/-- On any nontrivial type `α`, there exists a non-identity Markov operator on `Set.univ`. -/
lemma exists_isMarkovOperatorOn_ne_id [Nontrivial α] :
    ∃ P : (α → ℝ) → (α → ℝ), P ≠ id ∧ IsMarkovOperatorOn Set.univ P := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨fun f _ ↦ f a, fun hPid ↦ ?_,
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    fun _ _ hfg _ _ ↦ hfg a (Set.mem_univ a), fun _ _ ↦ rfl⟩
  have hval : (if a = a then (1 : ℝ) else 0) = (if b = a then (1 : ℝ) else 0) :=
    congr_fun (congr_fun hPid (fun y ↦ if y = a then (1 : ℝ) else 0)) b
  simp only [↓reduceIte, hab.symm] at hval
  exact one_ne_zero hval

/-- On any nontrivial type `α`, there exists a Markov operator on `Set.univ`. -/
lemma exists_isMarkovOperatorOn [Nontrivial α] :
    ∃ P : (α → ℝ) → (α → ℝ), IsMarkovOperatorOn Set.univ P :=
  (exists_isMarkovOperatorOn_ne_id (α := α)).imp fun _ h ↦ h.2

/-- On any nontrivial type `α`, there exists an operator `P : (α → ℝ) → (α → ℝ)` that is not a
Markov operator on `Set.univ`. -/
lemma exists_not_isMarkovOperatorOn [Nontrivial α] :
    ∃ P : (α → ℝ) → (α → ℝ), ¬ IsMarkovOperatorOn Set.univ P :=
  ⟨fun f x ↦ -f x, not_isMarkovOperatorOn_neg Set.univ_nonempty⟩

/-- The Doob `h`-transform of an operator `L : (α → ℝ) → (α → ℝ)` with respect to a weight
function `h : α → ℝ`, sending `u` to `x ↦ L (fun y ↦ u y * h y) x / h x`. -/
noncomputable def doobTransform (L : (α → ℝ) → (α → ℝ)) (h : α → ℝ) (u : α → ℝ) (x : α) : ℝ :=
  L (fun y ↦ u y * h y) x / h x

/-- Definitional equality unfolding `MeasureTheory.doobTransform`. -/
lemma doobTransform_def (L : (α → ℝ) → (α → ℝ)) (h : α → ℝ) :
    doobTransform L h = fun u x ↦ L (fun y ↦ u y * h y) x / h x := by
  rfl

/-- Pointwise evaluation formula for `MeasureTheory.doobTransform`. -/
@[simp, grind =]
lemma doobTransform_apply (L : (α → ℝ) → (α → ℝ)) (h u : α → ℝ) (x : α) :
    doobTransform L h u x = L (fun y ↦ u y * h y) x / h x := by
  rfl

/-- Clearing the denominator in `MeasureTheory.doobTransform` at points where `h x ≠ 0`. -/
lemma doobTransform_mul_self {L : (α → ℝ) → (α → ℝ)} {h : α → ℝ} (u : α → ℝ) {x : α}
    (hx : h x ≠ 0) :
    doobTransform L h u x * h x = L (fun y ↦ u y * h y) x := by
  rw [doobTransform_apply]
  exact div_mul_cancel₀ (L (fun y ↦ u y * h y) x) hx

end MarkovOperatorDefs

section MarkovOperatorProperties

variable {α : Type*} {s : Set α} {P Q : (α → ℝ) → (α → ℝ)}

/-- A Markov operator on `s` depends at points of `s` only on the values of its input on `s`. -/
lemma IsMarkovOperatorOn.eqOn_of_eqOn (hP : IsMarkovOperatorOn s P) {f g : α → ℝ}
    (hfg : Set.EqOn f g s) :
    Set.EqOn (P f) (P g) s :=
  fun _ hx ↦
    le_antisymm
      (hP.mono_on (fun _ hy ↦ (hfg hy).le) hx)
      (hP.mono_on (fun _ hy ↦ (hfg hy).symm.le) hx)

/-- A Markov operator on `s` maps `0 : α → ℝ` to `0` on `s`. -/
lemma IsMarkovOperatorOn.map_zero_on (hP : IsMarkovOperatorOn s P) {x : α} (hx : x ∈ s) :
    P 0 x = 0 := by
  rw [← zero_smul ℝ (0 : α → ℝ), hP.map_smul_on 0 0 hx, zero_mul]

/-- A Markov operator on `s` maps `fun _ ↦ 0` to `0` on `s`. -/
lemma IsMarkovOperatorOn.map_fun_zero_on (hP : IsMarkovOperatorOn s P) {x : α} (hx : x ∈ s) :
    P (fun _ ↦ 0) x = 0 :=
  hP.map_zero_on hx

/-- A Markov operator on `s` preserves every constant function `fun _ ↦ c` on `s`. -/
lemma IsMarkovOperatorOn.map_const_on (hP : IsMarkovOperatorOn s P) (c : ℝ) {x : α} (hx : x ∈ s) :
    P (fun _ ↦ c) x = c := by
  have hc : (fun _ : α ↦ c) = c • (1 : α → ℝ) := funext fun _ ↦ (mul_one c).symm
  rw [hc, hP.map_smul_on c 1 hx, hP.map_one_on hx, mul_one]

/-- Pointwise negation compatibility of a Markov operator on `s`. -/
lemma IsMarkovOperatorOn.map_neg_on (hP : IsMarkovOperatorOn s P) (f : α → ℝ) {x : α}
    (hx : x ∈ s) :
    P (-f) x = -P f x := by
  have hneg : (-f : α → ℝ) = (-1 : ℝ) • f := funext fun y ↦ (neg_one_mul (f y)).symm
  rw [hneg, hP.map_smul_on (-1) f hx, neg_one_mul]

/-- Pointwise subtraction compatibility of a Markov operator on `s`. -/
lemma IsMarkovOperatorOn.map_sub_on (hP : IsMarkovOperatorOn s P) (f g : α → ℝ) {x : α}
    (hx : x ∈ s) :
    P (f - g) x = P f x - P g x := by
  rw [sub_eq_add_neg, hP.map_add_on f (-g) hx, hP.map_neg_on g hx, ← sub_eq_add_neg]

/-- Nonnegativity preservation of a Markov operator on `s`. -/
lemma IsMarkovOperatorOn.nonneg_on (hP : IsMarkovOperatorOn s P) {f : α → ℝ}
    (hf : ∀ y ∈ s, 0 ≤ f y) {x : α} (hx : x ∈ s) :
    0 ≤ P f x := by
  rw [← hP.map_zero_on hx]
  exact hP.mono_on hf hx

/-- Lower constant preservation of a Markov operator on `s`. -/
lemma IsMarkovOperatorOn.const_le_of_const_le_on (hP : IsMarkovOperatorOn s P) {f : α → ℝ} {m : ℝ}
    (hm : ∀ y ∈ s, m ≤ f y) {x : α} (hx : x ∈ s) :
    m ≤ P f x := by
  rw [← hP.map_const_on m hx]
  exact hP.mono_on hm hx

/-- Upper constant preservation of a Markov operator on `s`. -/
lemma IsMarkovOperatorOn.le_of_le_const_on (hP : IsMarkovOperatorOn s P) {f : α → ℝ} {M : ℝ}
    (hM : ∀ y ∈ s, f y ≤ M) {x : α} (hx : x ∈ s) :
    P f x ≤ M := by
  rw [← hP.map_const_on M hx]
  exact hP.mono_on hM hx

/-- Kuzmin interval sandwich bound: if `f` takes values in `Set.Icc m M` on `s`, then `P f` also
takes values in `Set.Icc m M` on `s`. -/
lemma IsMarkovOperatorOn.mem_Icc_of_mem_Icc (hP : IsMarkovOperatorOn s P) {f : α → ℝ} {m M : ℝ}
    (hf : ∀ y ∈ s, f y ∈ Set.Icc m M) {x : α} (hx : x ∈ s) :
    P f x ∈ Set.Icc m M :=
  ⟨hP.const_le_of_const_le_on (fun y hy ↦ (hf y hy).1) hx,
    hP.le_of_le_const_on (fun y hy ↦ (hf y hy).2) hx⟩

/-- Pointwise modulus sublinearity `|P f x| ≤ P (|f|) x` for a Markov operator on `s`. -/
lemma IsMarkovOperatorOn.abs_le_on (hP : IsMarkovOperatorOn s P) (f : α → ℝ) {x : α} (hx : x ∈ s) :
    |P f x| ≤ P (fun y ↦ |f y|) x := by
  refine abs_le.mpr ⟨?_, hP.mono_on (fun y _ ↦ le_abs_self (f y)) hx⟩
  rw [← hP.map_neg_on (fun y ↦ |f y|) hx]
  exact hP.mono_on (fun y _ ↦ neg_abs_le (f y)) hx

/-- Supremum norm contraction on `s`: if `|f y| ≤ B` for all `y ∈ s`, then `|P f x| ≤ B` for all
`x ∈ s`. -/
lemma IsMarkovOperatorOn.abs_le_const_on (hP : IsMarkovOperatorOn s P) {f : α → ℝ} {B : ℝ}
    (hf : ∀ y ∈ s, |f y| ≤ B) {x : α} (hx : x ∈ s) :
    |P f x| ≤ B :=
  (hP.abs_le_on f hx).trans (hP.le_of_le_const_on hf hx)

/-- Closure of `MeasureTheory.IsMarkovOperatorOn` under operator composition. -/
lemma IsMarkovOperatorOn.comp (hP : IsMarkovOperatorOn s P) (hQ : IsMarkovOperatorOn s Q) :
    IsMarkovOperatorOn s (P ∘ Q) := by
  rw [isMarkovOperatorOn_iff]
  refine ⟨fun f g x hx ↦ ?_, fun c f x hx ↦ ?_, fun f g hfg x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hP.eqOn_of_eqOn (fun y hy ↦ hQ.map_add_on f g hy) hx).trans
      (hP.map_add_on (Q f) (Q g) hx)
  · exact (hP.eqOn_of_eqOn (fun y hy ↦ hQ.map_smul_on c f hy) hx).trans
      (hP.map_smul_on c (Q f) hx)
  · exact hP.mono_on (fun y hy ↦ hQ.mono_on hfg hy) hx
  · exact (hP.eqOn_of_eqOn (fun y hy ↦ hQ.map_one_on hy) hx).trans (hP.map_one_on hx)

/-- Closure of `MeasureTheory.IsMarkovOperatorOn` under `n`-fold iteration `P^[n]`. -/
lemma IsMarkovOperatorOn.iterate (hP : IsMarkovOperatorOn s P) (n : ℕ) :
    IsMarkovOperatorOn s (P^[n]) := by
  induction n with
  | zero => exact isMarkovOperatorOn_id s
  | succ n ih => exact ih.comp hP

end MarkovOperatorProperties

section DoobConjugacy

variable {α : Type*} {s : Set α} {L : (α → ℝ) → (α → ℝ)} {h : α → ℝ}

/-- If `L` is additive, `ℝ`-homogeneous, and monotone on `s`, and `h` is strictly positive on `s`,
then `doobTransform L h` is a Markov operator on `s` if and only if `h` is a fixed point of `L` on
`s` (`∀ x ∈ s, L h x = h x`). -/
theorem isMarkovOperatorOn_doobTransform_iff
    (hL_add : ∀ f g : α → ℝ, ∀ x ∈ s, L (f + g) x = L f x + L g x)
    (hL_smul : ∀ (c : ℝ) (f : α → ℝ), ∀ x ∈ s, L (c • f) x = c * L f x)
    (hL_mono : ∀ ⦃f g : α → ℝ⦄, (∀ y ∈ s, f y ≤ g y) → ∀ x ∈ s, L f x ≤ L g x)
    (hh_pos : ∀ x ∈ s, 0 < h x) :
    IsMarkovOperatorOn s (doobTransform L h) ↔ ∀ x ∈ s, L h x = h x := by
  have h1_mul : (fun y ↦ (1 : α → ℝ) y * h y) = h := funext fun y ↦ one_mul (h y)
  constructor
  · intro hM x hx
    have hunit : doobTransform L h 1 x = 1 := hM.map_one_on hx
    have hmul : doobTransform L h 1 x * h x = L (fun y ↦ (1 : α → ℝ) y * h y) x :=
      doobTransform_mul_self 1 (hh_pos x hx).ne'
    rw [hunit, one_mul, h1_mul] at hmul
    exact hmul.symm
  · intro hL_fix
    rw [isMarkovOperatorOn_iff]
    refine ⟨fun f g x hx ↦ ?_, fun c f x hx ↦ ?_, fun f g hfg x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hfg_mul :
          (fun y ↦ (f + g) y * h y) = (fun y ↦ f y * h y) + (fun y ↦ g y * h y) :=
        funext fun y ↦ add_mul (f y) (g y) (h y)
      rw [doobTransform_apply, doobTransform_apply, doobTransform_apply, hfg_mul,
        hL_add _ _ x hx, add_div]
    · have hcf_mul : (fun y ↦ (c • f) y * h y) = c • (fun y ↦ f y * h y) :=
        funext fun y ↦ mul_assoc c (f y) (h y)
      rw [doobTransform_apply, doobTransform_apply, hcf_mul, hL_smul c _ x hx, mul_div_assoc]
    · rw [doobTransform_apply, doobTransform_apply]
      exact div_le_div_of_nonneg_right
        (hL_mono (fun y hy ↦ mul_le_mul_of_nonneg_right (hfg y hy) (hh_pos y hy).le) x hx)
        (hh_pos x hx).le
    · rw [doobTransform_apply, h1_mul, hL_fix x hx, div_self (hh_pos x hx).ne']

private lemma eqOn_iterate_of_eqOn
    (hL_loc : ∀ ⦃f g : α → ℝ⦄, Set.EqOn f g s → Set.EqOn (L f) (L g) s) :
    ∀ (n : ℕ) ⦃f g : α → ℝ⦄, Set.EqOn f g s → Set.EqOn (L^[n] f) (L^[n] g) s
  | 0, _, _, hfg => hfg
  | n + 1, f, g, hfg => by
    simpa only [Function.iterate_succ_apply'] using hL_loc (eqOn_iterate_of_eqOn hL_loc n hfg)

/-- Multiplicative iterate conjugacy for `MeasureTheory.doobTransform`: if `L` is local on `s` and
`h` is nonvanishing on `s`, then `((doobTransform L h)^[n] u) x * h x = (L^[n] (u * h)) x` for all
`x ∈ s`. -/
theorem iterate_doobTransform_mul
    (hL_loc : ∀ ⦃f g : α → ℝ⦄, Set.EqOn f g s → Set.EqOn (L f) (L g) s)
    (hh_ne : ∀ x ∈ s, h x ≠ 0) (n : ℕ) (u : α → ℝ) {x : α} (hx : x ∈ s) :
    ((doobTransform L h)^[n] u) x * h x = (L^[n] (fun y ↦ u y * h y)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      doobTransform_mul_self _ (hh_ne x hx)]
    exact hL_loc (fun y hy ↦ ih hy) hx

/-- Explicit quotient formula for the `n`-th iterate of `MeasureTheory.doobTransform` on `s`. -/
theorem iterate_doobTransform_apply
    (hL_loc : ∀ ⦃f g : α → ℝ⦄, Set.EqOn f g s → Set.EqOn (L f) (L g) s)
    (hh_ne : ∀ x ∈ s, h x ≠ 0) (n : ℕ) (u : α → ℝ) {x : α} (hx : x ∈ s) :
    ((doobTransform L h)^[n] u) x = (L^[n] (fun y ↦ u y * h y)) x / h x := by
  rw [eq_div_iff (hh_ne x hx)]
  exact iterate_doobTransform_mul hL_loc hh_ne n u hx

/-- Expressing the `n`-th iterate `(L^[n] f) x` on `s` via the `n`-th iterate of
`MeasureTheory.doobTransform` applied to `y ↦ f y / h y`. -/
theorem iterate_eq_iterate_doobTransform_mul
    (hL_loc : ∀ ⦃f g : α → ℝ⦄, Set.EqOn f g s → Set.EqOn (L f) (L g) s)
    (hh_ne : ∀ x ∈ s, h x ≠ 0) (n : ℕ) (f : α → ℝ) {x : α} (hx : x ∈ s) :
    (L^[n] f) x = ((doobTransform L h)^[n] (fun y ↦ f y / h y)) x * h x := by
  rw [iterate_doobTransform_mul hL_loc hh_ne n (fun y ↦ f y / h y) hx]
  exact eqOn_iterate_of_eqOn hL_loc n
    (fun y hy ↦ (div_mul_cancel₀ (f y) (hh_ne y hy)).symm) hx

end DoobConjugacy

section KuzminLipschitzEquidistribution

open scoped NNReal

/-- If `P` scales the Lipschitz constant on `s` by `θ : ℝ≥0`, then `P^[n]` scales the Lipschitz
constant on `s` by `θ ^ n`. -/
theorem lipschitzOnWith_iterate_of_contract {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {P : (α → ℝ) → (α → ℝ)} {θ : ℝ≥0}
    (hP : ∀ ⦃K : ℝ≥0⦄ ⦃u : α → ℝ⦄, LipschitzOnWith K u s → LipschitzOnWith (θ * K) (P u) s)
    (n : ℕ) {K : ℝ≥0} {u : α → ℝ} (hu : LipschitzOnWith K u s) :
    LipschitzOnWith (θ ^ n * K) (P^[n] u) s := by
  induction n generalizing K u with
  | zero => simpa only [pow_zero, one_mul, Function.iterate_zero_apply] using hu
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact ih (hP hu)

/-- Oscillation-to-integral bound on a measurable set `s` of diameter at most `D`: if `v` is
`L`-Lipschitz on `s` and `ρ` is a nonnegative density on `s` with `∫ y in s, ρ y ∂μ = 1`, then
`|v x - ∫ y in s, v y * ρ y ∂μ| ≤ L * D` for every `x ∈ s`. -/
theorem abs_sub_setIntegral_le_of_lipschitzOnWith {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {v ρ : α → ℝ}
    {D : ℝ} {L : ℝ≥0} (hv : LipschitzOnWith L v s)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) (hρ_nonneg : ∀ y ∈ s, 0 ≤ ρ y)
    (hρ_int : IntegrableOn ρ s μ) (hρ_one : ∫ y in s, ρ y ∂μ = 1)
    (hv_int : IntegrableOn (fun y ↦ v y * ρ y) s μ) {x : α} (hx : x ∈ s) :
    |v x - ∫ y in s, v y * ρ y ∂μ| ≤ (L : ℝ) * D := by
  have hconst_int : IntegrableOn (fun y ↦ v x * ρ y) s μ := hρ_int.const_mul (v x)
  calc
    |v x - ∫ y in s, v y * ρ y ∂μ|
        = |(∫ y in s, v x * ρ y ∂μ) - ∫ y in s, v y * ρ y ∂μ| := by
          rw [integral_const_mul, hρ_one, mul_one]
    _ = |∫ y in s, (v x * ρ y - v y * ρ y) ∂μ| := by
          rw [← integral_sub hconst_int hv_int]
    _ ≤ ∫ y in s, |v x * ρ y - v y * ρ y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y in s, ((L : ℝ) * D) * ρ y ∂μ := by
          refine setIntegral_mono_on (hconst_int.sub' hv_int).abs
            (hρ_int.const_mul ((L : ℝ) * D)) hs fun y hy ↦ ?_
          have hdist : |v x - v y| ≤ (L : ℝ) * D := by
            rw [← Real.dist_eq]
            exact (hv.dist_le_mul x hx y hy).trans
              (mul_le_mul_of_nonneg_left (hdiam x hx y hy) L.coe_nonneg)
          calc
            |v x * ρ y - v y * ρ y| = |(v x - v y) * ρ y| := by rw [sub_mul]
            _ = |v x - v y| * |ρ y| := abs_mul (v x - v y) (ρ y)
            _ = |v x - v y| * ρ y := by rw [abs_of_nonneg (hρ_nonneg y hy)]
            _ ≤ ((L : ℝ) * D) * ρ y := mul_le_mul_of_nonneg_right hdist (hρ_nonneg y hy)
    _ = (L : ℝ) * D := by rw [integral_const_mul, hρ_one, mul_one]

/-- Invariance of the `ρ`-weighted integral on `s` across all iterates `P^[n] u` of an operator
preserving Lipschitz functions on `s` and their `ρ`-weighted integrals. -/
theorem setIntegral_iterate_mul_eq_of_lipschitz_contract {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {μ : Measure α} {s : Set α} {P : (α → ℝ) → (α → ℝ)} {ρ : α → ℝ}
    {θ : ℝ≥0}
    (hP_lip : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → LipschitzOnWith (θ * K) (P v) s)
    (hP_inv : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → ∫ y in s, P v y * ρ y ∂μ = ∫ y in s, v y * ρ y ∂μ)
    (n : ℕ) {K : ℝ≥0} {u : α → ℝ} (hu : LipschitzOnWith K u s) :
    ∫ y in s, (P^[n] u) y * ρ y ∂μ = ∫ y in s, u y * ρ y ∂μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      hP_inv (lipschitzOnWith_iterate_of_contract hP_lip n hu), ih]

/-- **Single-trajectory Kuzmin–Lipschitz geometric equidistribution bound**: if `P` scales
Lipschitz constants on a measurable set `s` (of diameter at most `D`) by `θ`, and for a given
`K`-Lipschitz `u` on `s` and iterate `n : ℕ` the function `y ↦ (P^[n] u) y * ρ y` is integrable on
`s` with `∫ y in s, (P^[n] u) y * ρ y ∂μ = ∫ y in s, u y * ρ y ∂μ`, then
`|(P^[n] u) x - ∫ y in s, u y * ρ y ∂μ| ≤ θ ^ n * K * D` for every `x ∈ s`. -/
theorem abs_iterate_sub_setIntegral_le {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    {P : (α → ℝ) → (α → ℝ)} {ρ : α → ℝ} {D : ℝ} {θ : ℝ≥0}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) (hρ_nonneg : ∀ y ∈ s, 0 ≤ ρ y)
    (hρ_int : IntegrableOn ρ s μ) (hρ_one : ∫ y in s, ρ y ∂μ = 1)
    (hP_lip : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → LipschitzOnWith (θ * K) (P v) s)
    (n : ℕ) {K : ℝ≥0} {u : α → ℝ} (hu : LipschitzOnWith K u s)
    (hPn_int : IntegrableOn (fun y ↦ (P^[n] u) y * ρ y) s μ)
    (h_inv : ∫ y in s, (P^[n] u) y * ρ y ∂μ = ∫ y in s, u y * ρ y ∂μ) {x : α} (hx : x ∈ s) :
    |(P^[n] u) x - ∫ y in s, u y * ρ y ∂μ| ≤ (θ : ℝ) ^ n * (K : ℝ) * D := by
  have hu_n : LipschitzOnWith (θ ^ n * K) (P^[n] u) s :=
    lipschitzOnWith_iterate_of_contract hP_lip n hu
  rw [← h_inv]
  simpa only [NNReal.coe_mul, NNReal.coe_pow] using
    abs_sub_setIntegral_le_of_lipschitzOnWith hs hu_n hdiam hρ_nonneg hρ_int hρ_one hPn_int hx

/-- **Abstract Kuzmin–Lipschitz geometric equidistribution bound**: if `P` scales Lipschitz
constants on a measurable set `s` (of diameter at most `D`) by `θ` and preserves integrals against
a probability density `ρ` on `s`, then `|(P^[n] u) x - ∫ y in s, u y * ρ y ∂μ| ≤ θ ^ n * K * D`
for every `K`-Lipschitz `u` on `s` and every `x ∈ s`. -/
theorem abs_iterate_sub_setIntegral_le_of_lipschitz_contract {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    {P : (α → ℝ) → (α → ℝ)} {ρ : α → ℝ} {D : ℝ} {θ : ℝ≥0}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) (hρ_nonneg : ∀ y ∈ s, 0 ≤ ρ y)
    (hρ_int : IntegrableOn ρ s μ) (hρ_one : ∫ y in s, ρ y ∂μ = 1)
    (hP_lip : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → LipschitzOnWith (θ * K) (P v) s)
    (hP_inv : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → ∫ y in s, P v y * ρ y ∂μ = ∫ y in s, v y * ρ y ∂μ)
    (hP_int : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → IntegrableOn (fun y ↦ v y * ρ y) s μ)
    (n : ℕ) {K : ℝ≥0} {u : α → ℝ} (hu : LipschitzOnWith K u s) {x : α} (hx : x ∈ s) :
    |(P^[n] u) x - ∫ y in s, u y * ρ y ∂μ| ≤ (θ : ℝ) ^ n * (K : ℝ) * D :=
  abs_iterate_sub_setIntegral_le hs hdiam hρ_nonneg hρ_int hρ_one hP_lip n hu
    (hP_int (lipschitzOnWith_iterate_of_contract hP_lip n hu))
    (setIntegral_iterate_mul_eq_of_lipschitz_contract hP_lip hP_inv n hu) hx

/-- **Uniform Kuzmin–Lipschitz equidistribution**: under strict Lipschitz contraction `(θ : ℝ) < 1`,
the iterates `P^[n] u` converge uniformly on `s` to the constant `∫ y in s, u y * ρ y ∂μ`. -/
theorem tendstoUniformlyOn_iterate_of_lipschitz_contract {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    {P : (α → ℝ) → (α → ℝ)} {ρ : α → ℝ} {D : ℝ} {θ : ℝ≥0}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) (hρ_nonneg : ∀ y ∈ s, 0 ≤ ρ y)
    (hρ_int : IntegrableOn ρ s μ) (hρ_one : ∫ y in s, ρ y ∂μ = 1)
    (hP_lip : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → LipschitzOnWith (θ * K) (P v) s)
    (hP_inv : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → ∫ y in s, P v y * ρ y ∂μ = ∫ y in s, v y * ρ y ∂μ)
    (hP_int : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → IntegrableOn (fun y ↦ v y * ρ y) s μ)
    (hθ : (θ : ℝ) < 1) {K : ℝ≥0} {u : α → ℝ} (hu : LipschitzOnWith K u s) :
    TendstoUniformlyOn (fun n x ↦ (P^[n] u) x) (fun _ ↦ ∫ y in s, u y * ρ y ∂μ)
      Filter.atTop s := by
  rw [Metric.uniformity_basis_dist.tendstoUniformlyOn_iff_of_uniformity]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (θ : ℝ) ^ n * ((K : ℝ) * D))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one θ.coe_nonneg hθ).mul
        (tendsto_const_nhds (x := (K : ℝ) * D))
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn x hx
  have hbound : (θ : ℝ) ^ n * (K : ℝ) * D < ε := by
    rw [Real.dist_0_eq_abs] at hn
    rw [mul_assoc]
    exact (le_abs_self _).trans_lt hn
  rw [dist_comm, Real.dist_eq]
  exact (abs_iterate_sub_setIntegral_le_of_lipschitz_contract hs hdiam hρ_nonneg hρ_int hρ_one
    hP_lip hP_inv hP_int n hu hx).trans_lt hbound

/-- **Pointwise Kuzmin–Lipschitz equidistribution**: under strict Lipschitz contraction
`(θ : ℝ) < 1`, `(P^[n] u) x` converges as `n → ∞` to `∫ y in s, u y * ρ y ∂μ` for every `x ∈ s`. -/
theorem tendsto_iterate_of_lipschitz_contract {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    {P : (α → ℝ) → (α → ℝ)} {ρ : α → ℝ} {D : ℝ} {θ : ℝ≥0}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) (hρ_nonneg : ∀ y ∈ s, 0 ≤ ρ y)
    (hρ_int : IntegrableOn ρ s μ) (hρ_one : ∫ y in s, ρ y ∂μ = 1)
    (hP_lip : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → LipschitzOnWith (θ * K) (P v) s)
    (hP_inv : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → ∫ y in s, P v y * ρ y ∂μ = ∫ y in s, v y * ρ y ∂μ)
    (hP_int : ∀ ⦃K : ℝ≥0⦄ ⦃v : α → ℝ⦄,
      LipschitzOnWith K v s → IntegrableOn (fun y ↦ v y * ρ y) s μ)
    (hθ : (θ : ℝ) < 1) {K : ℝ≥0} {u : α → ℝ} (hu : LipschitzOnWith K u s) {x : α} (hx : x ∈ s) :
    Filter.Tendsto (fun n ↦ (P^[n] u) x) Filter.atTop (nhds (∫ y in s, u y * ρ y ∂μ)) :=
  (tendstoUniformlyOn_iterate_of_lipschitz_contract hs hdiam hρ_nonneg hρ_int hρ_one
    hP_lip hP_inv hP_int hθ hu).tendsto_at hx

end KuzminLipschitzEquidistribution

end MeasureTheory
