module

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Higher-Order Left- and Right-Sided Riemann–Liouville and Caputo Fractional Derivatives

Extends `PaperLib.Analysis.SpecialFunctions.RiemannLiouville` and
`PaperLib.Analysis.SpecialFunctions.CaputoLimit` to arbitrary-order left- and right-sided
Riemann–Liouville and Caputo fractional derivatives on normed and Banach spaces over $\mathbb{R}$:

- arbitrary-order left-sided Riemann–Liouville derivative
  $(D_{a^+}^{n, \nu} f)(x) = \frac{\mathrm{d}^n}{\mathrm{d}x^n}(I_{a^+}^{n - \nu} f)(x)$
  with algebraic, locality, and finite-sum linearity API;
- right-sided Riemann–Liouville integral, integrability predicate with `[Nontrivial]` witnesses,
  arbitrary-order right-sided Riemann–Liouville and Caputo derivatives, and exact reflection
  symmetries via $s \mapsto a + b - s$;
- smooth regularity and iterated derivatives of $(t - a)^\gamma$, arbitrary-order power rules, and
  annihilation of the singular kernel powers $(t - a)^{\nu - m - 1}$ ($m < n$);
- arbitrary-order left- and right-sided Riemann–Liouville–Caputo boundary-defect Taylor identities
  (locally on $[a, b]$ via `iteratedDerivWithin` and globally on $\mathbb{R}$ via `iteratedDeriv`),
  homogeneous boundary coincidence corollaries, and concrete non-zero witnesses on $[-1, 1]$.

## Main declarations

- `MeasureTheory.riemannLiouvilleDerivOrder`, `MeasureTheory.riemannLiouvilleIntegralRight`,
  `MeasureTheory.RiemannLiouvilleIntegrableRight`, `MeasureTheory.riemannLiouvilleDerivRightOrder`,
  `MeasureTheory.caputoDerivRightOrder`
- `MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub`,
  `MeasureTheory.riemannLiouvilleDerivRightOrder_eq_left_comp_sub`,
  `MeasureTheory.caputoDerivRightOrder_eq_left_comp_sub`
- `MeasureTheory.iteratedDeriv_sub_rpow`, `MeasureTheory.riemannLiouvilleDerivOrder_sub_rpow`,
  `MeasureTheory.riemannLiouvilleDerivOrder_sub_rpow_eq_zero`
- `MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum_within`,
  `MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum`,
  `MeasureTheory.riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within`,
  `MeasureTheory.riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum`
-/

public section

open Filter Set
open scoped ContDiff Pointwise Topology

namespace MeasureTheory

/-! ### Arbitrary-Order Left-Sided Riemann–Liouville Fractional Derivative -/

section LeftOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Arbitrary-order left-sided Riemann–Liouville fractional derivative
$(D_{a^+}^{n, \nu} f)(x) = \frac{\mathrm{d}^n}{\mathrm{d}x^n}(I_{a^+}^{n - \nu} f)(x)$. -/
noncomputable def riemannLiouvilleDerivOrder (n : ℕ) (ν a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  iteratedDeriv n (riemannLiouvilleIntegral ((n : ℝ) - ν) a f) x

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleDerivOrder`. -/
lemma riemannLiouvilleDerivOrder_def (n : ℕ) (ν a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivOrder n ν a f x =
      iteratedDeriv n (riemannLiouvilleIntegral ((n : ℝ) - ν) a f) x := by
  rw [riemannLiouvilleDerivOrder]

@[simp, grind =] theorem riemannLiouvilleDerivOrder_zero (ν a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivOrder 0 ν a f x = riemannLiouvilleIntegral (-ν) a f x := by
  simp [riemannLiouvilleDerivOrder_def]

@[simp, grind =] theorem riemannLiouvilleDerivOrder_one (ν a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivOrder 1 ν a f x = riemannLiouvilleDeriv ν a f x := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDeriv_def, Nat.cast_one, iteratedDeriv_one]

/-- Increasing ceiling $n$ and order $\nu$ by $1$ differentiates `riemannLiouvilleDerivOrder`. -/
theorem riemannLiouvilleDerivOrder_succ (n : ℕ) (ν a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivOrder (n + 1) (ν + 1) a f x =
      deriv (riemannLiouvilleDerivOrder n ν a f) x := by
  rw [riemannLiouvilleDerivOrder_def,
    show ((n + 1 : ℕ) : ℝ) - (ν + 1) = (n : ℝ) - ν by push_cast; ring,
    show riemannLiouvilleDerivOrder n ν a f =
      iteratedDeriv n (riemannLiouvilleIntegral ((n : ℝ) - ν) a f) from
      funext (riemannLiouvilleDerivOrder_def n ν a f), iteratedDeriv_succ]

@[simp, grind =] theorem riemannLiouvilleDerivOrder_zero_fun (n : ℕ) (ν a x : ℝ) :
    riemannLiouvilleDerivOrder n ν a (0 : ℝ → E) x = 0 := by
  rw [riemannLiouvilleDerivOrder_def,
    show riemannLiouvilleIntegral ((n : ℝ) - ν) a (0 : ℝ → E) = 0 from
      funext (riemannLiouvilleIntegral_zero _ _)]
  exact iteratedDeriv_const_zero

@[simp, grind =] theorem riemannLiouvilleDerivOrder_neg (n : ℕ) (ν a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivOrder n ν a (-f) x = -riemannLiouvilleDerivOrder n ν a f x := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def,
    show riemannLiouvilleIntegral ((n : ℝ) - ν) a (-f) =
      -riemannLiouvilleIntegral ((n : ℝ) - ν) a f from funext (riemannLiouvilleIntegral_neg _ _ _),
    iteratedDeriv_neg]

@[simp, grind =] theorem riemannLiouvilleDerivOrder_smul (n : ℕ) (ν a c : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivOrder n ν a (c • f) x = c • riemannLiouvilleDerivOrder n ν a f x := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def,
    show riemannLiouvilleIntegral ((n : ℝ) - ν) a (c • f) =
      c • riemannLiouvilleIntegral ((n : ℝ) - ν) a f from
      funext (riemannLiouvilleIntegral_const_smul _ _ _ _), iteratedDeriv_const_smul_field]

/-- Locality of `riemannLiouvilleDerivOrder` on `Set.Ioo a b` for $x \in (a, b)$. -/
theorem riemannLiouvilleDerivOrder_congr {n : ℕ} {ν a b x : ℝ} {f g : ℝ → E}
    (hx : x ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    riemannLiouvilleDerivOrder n ν a f x = riemannLiouvilleDerivOrder n ν a g x := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def]
  refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact riemannLiouvilleIntegral_congr (h.mono (Ioo_subset_Ioo_right hy.2.le))

/-- Additivity of `riemannLiouvilleDerivOrder` under local integrability and $C^n$-regularity. -/
theorem riemannLiouvilleDerivOrder_add {n : ℕ} {ν a x : ℝ} {f g : ℝ → E}
    (hf_int : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable ((n : ℝ) - ν) a f y)
    (hg_int : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable ((n : ℝ) - ν) a g y)
    (hf_cd : ContDiffAt ℝ n (riemannLiouvilleIntegral ((n : ℝ) - ν) a f) x)
    (hg_cd : ContDiffAt ℝ n (riemannLiouvilleIntegral ((n : ℝ) - ν) a g) x) :
    riemannLiouvilleDerivOrder n ν a (f + g) x =
      riemannLiouvilleDerivOrder n ν a f x + riemannLiouvilleDerivOrder n ν a g x := by
  simp only [riemannLiouvilleDerivOrder_def]
  have hev : riemannLiouvilleIntegral ((n : ℝ) - ν) a (f + g) =ᶠ[𝓝 x]
      riemannLiouvilleIntegral ((n : ℝ) - ν) a f + riemannLiouvilleIntegral ((n : ℝ) - ν) a g := by
    filter_upwards [hf_int, hg_int] with y hfy hgy using riemannLiouvilleIntegral_add hfy hgy
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_add hf_cd hg_cd]

/-- Subtractivity of `riemannLiouvilleDerivOrder` under local integrability and
$C^n$-regularity. -/
theorem riemannLiouvilleDerivOrder_sub {n : ℕ} {ν a x : ℝ} {f g : ℝ → E}
    (hf_int : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable ((n : ℝ) - ν) a f y)
    (hg_int : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable ((n : ℝ) - ν) a g y)
    (hf_cd : ContDiffAt ℝ n (riemannLiouvilleIntegral ((n : ℝ) - ν) a f) x)
    (hg_cd : ContDiffAt ℝ n (riemannLiouvilleIntegral ((n : ℝ) - ν) a g) x) :
    riemannLiouvilleDerivOrder n ν a (f - g) x =
      riemannLiouvilleDerivOrder n ν a f x - riemannLiouvilleDerivOrder n ν a g x := by
  simp only [riemannLiouvilleDerivOrder_def]
  have hev : riemannLiouvilleIntegral ((n : ℝ) - ν) a (f - g) =ᶠ[𝓝 x]
      riemannLiouvilleIntegral ((n : ℝ) - ν) a f - riemannLiouvilleIntegral ((n : ℝ) - ν) a g := by
    filter_upwards [hf_int, hg_int] with y hfy hgy using riemannLiouvilleIntegral_sub hfy hgy
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_sub hf_cd hg_cd]

private lemma riemannLiouvilleIntegral_finset_sum_and_int {ι : Type*} (s : Finset ι) {α a x : ℝ}
    {f : ι → ℝ → E} (hint : ∀ i ∈ s, RiemannLiouvilleIntegrable α a (f i) x) :
    RiemannLiouvilleIntegrable α a (fun t ↦ ∑ i ∈ s, f i t) x ∧
      riemannLiouvilleIntegral α a (fun t ↦ ∑ i ∈ s, f i t) x =
        ∑ i ∈ s, riemannLiouvilleIntegral α a (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨riemannLiouvilleIntegrable_zero (E := E) α a x,
      riemannLiouvilleIntegral_zero (E := E) α a x⟩
  | insert i s hi ih =>
    have hi_int := hint i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t from
      funext fun t ↦ by simp [Finset.sum_insert hi]]
    exact ⟨hi_int.add hs_int, by
      rw [riemannLiouvilleIntegral_add hi_int hs_int, hs_eq, Finset.sum_insert hi]⟩

/-- Finite-sum linearity of `riemannLiouvilleDerivOrder` under local integrability and
$C^n$-regularity of each summand's fractional integral at $x$. -/
theorem riemannLiouvilleDerivOrder_sum {ι : Type*} (s : Finset ι) {n : ℕ} {ν a x : ℝ}
    {f : ι → ℝ → E}
    (hint : ∀ i ∈ s, ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable ((n : ℝ) - ν) a (f i) y)
    (hcd : ∀ i ∈ s, ContDiffAt ℝ n (riemannLiouvilleIntegral ((n : ℝ) - ν) a (f i)) x) :
    riemannLiouvilleDerivOrder n ν a (fun t ↦ ∑ i ∈ s, f i t) x =
      ∑ i ∈ s, riemannLiouvilleDerivOrder n ν a (f i) x := by
  rw [riemannLiouvilleDerivOrder_def]
  have hev : riemannLiouvilleIntegral ((n : ℝ) - ν) a (fun t ↦ ∑ i ∈ s, f i t) =ᶠ[𝓝 x]
      fun y ↦ ∑ i ∈ s, riemannLiouvilleIntegral ((n : ℝ) - ν) a (f i) y := by
    filter_upwards [(Filter.eventually_all_finset s).mpr hint] with y hy
    exact (riemannLiouvilleIntegral_finset_sum_and_int s hy).2
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_fun_sum hcd]; rfl

end LeftOrder

/-! ### Right-Sided Riemann–Liouville and Caputo Operators and Reflection Symmetries -/

section RightOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-sided Riemann–Liouville fractional integral
$(I_{b^-}^\alpha f)(x) =
\int_{(x, b)} \frac{(t - x)^{\alpha - 1}}{\Gamma(\alpha)} f(t)\,\mathrm{d}t$. -/
noncomputable def riemannLiouvilleIntegralRight (α b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo x b, ((t - x) ^ (α - 1) / Real.Gamma α) • f t

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleIntegralRight`. -/
lemma riemannLiouvilleIntegralRight_def (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b f x =
      ∫ t in Ioo x b, ((t - x) ^ (α - 1) / Real.Gamma α) • f t := by
  rw [riemannLiouvilleIntegralRight]

/-- Integrability predicate for `MeasureTheory.riemannLiouvilleIntegralRight`. -/
def RiemannLiouvilleIntegrableRight (α b : ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • f t) (Ioo x b)

@[simp, grind =] theorem riemannLiouvilleIntegrableRight_iff {α b : ℝ} {f : ℝ → E} {x : ℝ} :
    RiemannLiouvilleIntegrableRight α b f x ↔
      IntegrableOn (fun t ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • f t) (Ioo x b) := by
  rw [RiemannLiouvilleIntegrableRight]

/-- Arbitrary-order right-sided Riemann–Liouville fractional derivative
$(D_{b^-}^{n, \nu} f)(x) = (-1)^n \frac{\mathrm{d}^n}{\mathrm{d}x^n}(I_{b^-}^{n - \nu} f)(x)$. -/
noncomputable def riemannLiouvilleDerivRightOrder (n : ℕ) (ν b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (-1 : ℝ) ^ n • iteratedDeriv n (riemannLiouvilleIntegralRight ((n : ℝ) - ν) b f) x

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleDerivRightOrder`. -/
lemma riemannLiouvilleDerivRightOrder_def (n : ℕ) (ν b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivRightOrder n ν b f x =
      (-1 : ℝ) ^ n • iteratedDeriv n (riemannLiouvilleIntegralRight ((n : ℝ) - ν) b f) x := by
  rw [riemannLiouvilleDerivRightOrder]

/-- Arbitrary-order right-sided Caputo fractional derivative
$({}^C D_{b^-}^{n, \nu} f)(x) = (-1)^n (I_{b^-}^{n - \nu} f^{(n)})(x)$. -/
noncomputable def caputoDerivRightOrder (n : ℕ) (ν b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (-1 : ℝ) ^ n • riemannLiouvilleIntegralRight ((n : ℝ) - ν) b (iteratedDeriv n f) x

/-- Definitional unfolding of `MeasureTheory.caputoDerivRightOrder`. -/
lemma caputoDerivRightOrder_def (n : ℕ) (ν b : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivRightOrder n ν b f x =
      (-1 : ℝ) ^ n • riemannLiouvilleIntegralRight ((n : ℝ) - ν) b (iteratedDeriv n f) x := by
  rw [caputoDerivRightOrder]

/-- Whenever $b \le x$, every function is vacuously right-sided Riemann–Liouville integrable. -/
theorem riemannLiouvilleIntegrableRight_of_le {α b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    RiemannLiouvilleIntegrableRight α b f x := by
  rw [riemannLiouvilleIntegrableRight_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

@[grind =] theorem riemannLiouvilleIntegralRight_of_le {α b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    riemannLiouvilleIntegralRight α b f x = 0 := by
  rw [riemannLiouvilleIntegralRight_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- Reflection symmetry for right-sided Riemann–Liouville integrability via
$s \mapsto a + b - s$. -/
theorem riemannLiouvilleIntegrableRight_iff_left_comp_sub (α a b : ℝ) (f : ℝ → E) (x : ℝ) :
    RiemannLiouvilleIntegrableRight α b f x ↔
      RiemannLiouvilleIntegrable α a (fun s ↦ f (a + b - s)) (a + b - x) := by
  rcases le_or_gt b x with hle | hlt
  · exact ⟨fun _ ↦ riemannLiouvilleIntegrable_of_le (by linarith) _,
      fun _ ↦ riemannLiouvilleIntegrableRight_of_le hle _⟩
  · rw [riemannLiouvilleIntegrableRight_iff, riemannLiouvilleIntegrable_iff,
      ← intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le,
      ← intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : a ≤ a + b - x),
      show (fun s ↦ (((a + b - x) - s) ^ (α - 1) / Real.Gamma α) • f (a + b - s)) =
        (fun s ↦ (((a + b - s) - x) ^ (α - 1) / Real.Gamma α) • f (a + b - s)) from
        funext fun s ↦ by rw [show a + b - x - s = a + b - s - x by ring]]
    exact ⟨fun h ↦ by simpa only [show a + b - b = a by ring] using (h.comp_sub_left (a + b)).symm,
      fun h ↦ by simpa only [show a + b - (a + b - x) = x by ring, show a + b - a = b by ring,
        sub_sub_cancel] using (h.comp_sub_left (a + b)).symm⟩

/-- Reflection symmetry for `riemannLiouvilleIntegralRight` via $s \mapsto a + b - s$. -/
theorem riemannLiouvilleIntegralRight_eq_left_comp_sub (α a b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b f x =
      riemannLiouvilleIntegral α a (fun s ↦ f (a + b - s)) (a + b - x) := by
  rcases le_or_gt b x with hle | hlt
  · rw [riemannLiouvilleIntegralRight_of_le hle, riemannLiouvilleIntegral_of_le (by linarith)]
  · rw [riemannLiouvilleIntegralRight_def, riemannLiouvilleIntegral_def,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + b - x)]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • f t) (a + b) (a := a) (b := a + b - x)
    rw [show a + b - (a + b - x) = x by ring, show a + b - a = b by ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show a + b - s - x = a + b - x - s by ring]

/-- Reflection symmetry for `riemannLiouvilleDerivRightOrder` via $s \mapsto a + b - s$. -/
theorem riemannLiouvilleDerivRightOrder_eq_left_comp_sub (n : ℕ) (ν a b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivRightOrder n ν b f x =
      riemannLiouvilleDerivOrder n ν a (fun s ↦ f (a + b - s)) (a + b - x) := by
  rw [riemannLiouvilleDerivRightOrder_def, riemannLiouvilleDerivOrder_def,
    show riemannLiouvilleIntegralRight ((n : ℝ) - ν) b f =
      fun y ↦ riemannLiouvilleIntegral ((n : ℝ) - ν) a (fun s ↦ f (a + b - s)) (a + b - y) from
      funext (riemannLiouvilleIntegralRight_eq_left_comp_sub _ a b f),
    iteratedDeriv_comp_const_sub, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- Reflection symmetry for `caputoDerivRightOrder` via $s \mapsto a + b - s$. -/
theorem caputoDerivRightOrder_eq_left_comp_sub (n : ℕ) (ν a b : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivRightOrder n ν b f x =
      caputoDerivOrder n ν a (fun s ↦ f (a + b - s)) (a + b - x) := by
  rw [caputoDerivRightOrder_def, caputoDerivOrder_def, iteratedDeriv_comp_const_sub n f (a + b),
    riemannLiouvilleIntegralRight_eq_left_comp_sub ((n : ℝ) - ν) a b (iteratedDeriv n f) x]
  exact (riemannLiouvilleIntegral_const_smul _ _ _ _ _).symm

/-- `riemannLiouvilleIntegralRight α b f x` depends only on `f` on `Set.Ioo x b`. -/
theorem riemannLiouvilleIntegralRight_congr {α b x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo x b)) :
    riemannLiouvilleIntegralRight α b f x = riemannLiouvilleIntegralRight α b g x := by
  simp only [riemannLiouvilleIntegralRight_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [h ht]

@[simp, grind =] theorem riemannLiouvilleIntegralRight_same (α b : ℝ) (f : ℝ → E) :
    riemannLiouvilleIntegralRight α b f b = 0 := riemannLiouvilleIntegralRight_of_le le_rfl f

@[simp, grind =] theorem riemannLiouvilleIntegralRight_zero (α b x : ℝ) :
    riemannLiouvilleIntegralRight α b (0 : ℝ → E) x = 0 := by
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b 0 x]
  exact riemannLiouvilleIntegral_zero ..

@[simp, grind =] theorem riemannLiouvilleIntegralRight_neg (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b (-f) x = -riemannLiouvilleIntegralRight α b f x := by
  simp only [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b _ x, Pi.neg_apply]
  exact riemannLiouvilleIntegral_neg α 0 (fun s ↦ f (0 + b - s)) (0 + b - x)

@[simp, grind =] theorem riemannLiouvilleIntegralRight_smul (α b c : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b (c • f) x = c • riemannLiouvilleIntegralRight α b f x := by
  simp only [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b _ x, Pi.smul_apply]
  exact riemannLiouvilleIntegral_const_smul α 0 c (fun s ↦ f (0 + b - s)) (0 + b - x)

/-- Additivity of `riemannLiouvilleIntegralRight` on right-integrable functions. -/
theorem riemannLiouvilleIntegralRight_add {α b x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrableRight α b f x)
    (hg : RiemannLiouvilleIntegrableRight α b g x) :
    riemannLiouvilleIntegralRight α b (f + g) x =
      riemannLiouvilleIntegralRight α b f x + riemannLiouvilleIntegralRight α b g x := by
  simp only [riemannLiouvilleIntegralRight_def, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Subtractivity of `riemannLiouvilleIntegralRight` on right-integrable functions. -/
theorem riemannLiouvilleIntegralRight_sub {α b x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrableRight α b f x)
    (hg : RiemannLiouvilleIntegrableRight α b g x) :
    riemannLiouvilleIntegralRight α b (f - g) x =
      riemannLiouvilleIntegralRight α b f x - riemannLiouvilleIntegralRight α b g x := by
  simp only [riemannLiouvilleIntegralRight_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

@[simp, grind =] theorem riemannLiouvilleDerivRightOrder_zero (ν b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivRightOrder 0 ν b f x = riemannLiouvilleIntegralRight (-ν) b f x := by
  simp [riemannLiouvilleDerivRightOrder_def]

@[simp, grind =] theorem riemannLiouvilleDerivRightOrder_zero_fun (n : ℕ) (ν b x : ℝ) :
    riemannLiouvilleDerivRightOrder n ν b (0 : ℝ → E) x = 0 := by
  rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub n ν 0 b 0 x]
  exact riemannLiouvilleDerivOrder_zero_fun ..

@[simp, grind =] theorem riemannLiouvilleDerivRightOrder_neg (n : ℕ) (ν b : ℝ) (f : ℝ → E)
    (x : ℝ) :
    riemannLiouvilleDerivRightOrder n ν b (-f) x = -riemannLiouvilleDerivRightOrder n ν b f x := by
  simp only [riemannLiouvilleDerivRightOrder_eq_left_comp_sub n ν 0 b _ x, Pi.neg_apply]
  exact riemannLiouvilleDerivOrder_neg n ν 0 (fun s ↦ f (0 + b - s)) (0 + b - x)

@[simp, grind =] theorem riemannLiouvilleDerivRightOrder_smul (n : ℕ) (ν b c : ℝ) (f : ℝ → E)
    (x : ℝ) :
    riemannLiouvilleDerivRightOrder n ν b (c • f) x =
      c • riemannLiouvilleDerivRightOrder n ν b f x := by
  simp only [riemannLiouvilleDerivRightOrder_eq_left_comp_sub n ν 0 b _ x, Pi.smul_apply]
  exact riemannLiouvilleDerivOrder_smul n ν 0 c (fun s ↦ f (0 + b - s)) (0 + b - x)

/-- Locality of `riemannLiouvilleDerivRightOrder` on `Set.Ioo a b` for $x \in (a, b)$. -/
theorem riemannLiouvilleDerivRightOrder_congr {n : ℕ} {ν a b x : ℝ} {f g : ℝ → E}
    (hx : x ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    riemannLiouvilleDerivRightOrder n ν b f x = riemannLiouvilleDerivRightOrder n ν b g x := by
  simp only [riemannLiouvilleDerivRightOrder_eq_left_comp_sub n ν a b _ x]
  exact riemannLiouvilleDerivOrder_congr (b := b) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    fun s hs ↦ h ⟨by linarith [hs.2], by linarith [hs.1]⟩

@[grind =] theorem caputoDerivRightOrder_of_le {n : ℕ} {ν b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    caputoDerivRightOrder n ν b f x = 0 := by
  rw [caputoDerivRightOrder_def, riemannLiouvilleIntegralRight_of_le h, smul_zero]

@[simp, grind =] theorem caputoDerivRightOrder_same (n : ℕ) (ν b : ℝ) (f : ℝ → E) :
    caputoDerivRightOrder n ν b f b = 0 := caputoDerivRightOrder_of_le le_rfl f

@[simp, grind =] theorem caputoDerivRightOrder_zero (n : ℕ) (ν b x : ℝ) :
    caputoDerivRightOrder n ν b (0 : ℝ → E) x = 0 := by
  rw [caputoDerivRightOrder_eq_left_comp_sub n ν 0 b 0 x]; exact caputoDerivOrder_zero ..

@[simp, grind =] theorem caputoDerivRightOrder_neg (n : ℕ) (ν b : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivRightOrder n ν b (-f) x = -caputoDerivRightOrder n ν b f x := by
  simp only [caputoDerivRightOrder_eq_left_comp_sub n ν 0 b _ x, Pi.neg_apply]
  exact caputoDerivOrder_neg n ν 0 (fun s ↦ f (0 + b - s)) (0 + b - x)

@[simp, grind =] theorem caputoDerivRightOrder_smul (n : ℕ) (ν b c : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivRightOrder n ν b (c • f) x = c • caputoDerivRightOrder n ν b f x := by
  simp only [caputoDerivRightOrder_eq_left_comp_sub n ν 0 b _ x, Pi.smul_apply]
  exact caputoDerivOrder_const_smul n ν 0 c (fun s ↦ f (0 + b - s)) (0 + b - x)

/-- Locality of `caputoDerivRightOrder` on `Set.Ioo x b`. -/
theorem caputoDerivRightOrder_congr {n : ℕ} {ν b x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo x b)) :
    caputoDerivRightOrder n ν b f x = caputoDerivRightOrder n ν b g x := by
  simp only [caputoDerivRightOrder_def]
  congr 1; exact riemannLiouvilleIntegralRight_congr (h.iteratedDeriv_of_isOpen isOpen_Ioo n)

/-- For $n \ge 1$, `caputoDerivRightOrder` annihilates constant functions. -/
theorem caputoDerivRightOrder_const {n : ℕ} (hn : 1 ≤ n) (ν b : ℝ) (c : E) (x : ℝ) :
    caputoDerivRightOrder n ν b (fun _ ↦ c) x = 0 := by
  rw [caputoDerivRightOrder_eq_left_comp_sub n ν 0 b (fun _ ↦ c) x]
  exact caputoDerivOrder_const hn ν 0 c (0 + b - x)

/-- Positive non-vacuity witness for `RiemannLiouvilleIntegrableRight` when $\alpha > 0$. -/
theorem exists_riemannLiouvilleIntegrableRight [Nontrivial E] {α b x : ℝ} (hα : 0 < α) :
    ∃ f : ℝ → E, f ≠ 0 ∧ RiemannLiouvilleIntegrableRight α b f x := by
  obtain ⟨g, hg_ne, hg_int⟩ := exists_riemannLiouvilleIntegrable (E := E) (a := 0) (x := b - x) hα
  refine ⟨fun t ↦ g (b - t), fun h ↦ hg_ne (funext fun s ↦ by simpa using congrFun h (b - s)), ?_⟩
  rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub α 0 b _ x]
  simpa [zero_add, sub_sub_cancel] using hg_int

/-- Negative non-tautology witness for `RiemannLiouvilleIntegrableRight` when $\alpha > 0$ and
$x < b$. -/
theorem exists_not_riemannLiouvilleIntegrableRight [Nontrivial E] {α b x : ℝ}
    (hα : 0 < α) (hxb : x < b) :
    ∃ f : ℝ → E, ¬ RiemannLiouvilleIntegrableRight α b f x := by
  obtain ⟨g, hg⟩ := exists_not_riemannLiouvilleIntegrable (E := E) (a := 0) (x := b - x) hα
    (sub_pos.mpr hxb)
  refine ⟨fun t ↦ g (b - t), fun h ↦ hg ?_⟩
  rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub α 0 b _ x] at h
  simpa [zero_add, sub_sub_cancel] using h

end RightOrder

/-! ### Shifted-Power Regularity, Power Rules, and Singular-Kernel Annihilation -/

section PowerRules

/-- Smoothness of shifted powers: for $a < x$, $t \mapsto (t - a)^\gamma$ is $C^n$ at $x$. -/
theorem contDiffAt_sub_rpow {n : WithTop ℕ∞} {a x γ : ℝ} (hax : a < x) :
    ContDiffAt ℝ n (fun t : ℝ ↦ (t - a) ^ γ) x :=
  (contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne (sub_pos.mpr hax).ne'

/-- Exact iterated derivative of a shifted power for $a < x$:
$\frac{\mathrm{d}^n}{\mathrm{d}x^n}(x - a)^\gamma =
\left(\prod_{k = 0}^{n - 1} (\gamma - k)\right)(x - a)^{\gamma - n}$. -/
theorem iteratedDeriv_sub_rpow (n : ℕ) {a x : ℝ} (γ : ℝ) (hax : a < x) :
    iteratedDeriv n (fun t : ℝ ↦ (t - a) ^ γ) x =
      (∏ k ∈ Finset.range n, (γ - (k : ℝ))) * (x - a) ^ (γ - (n : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun t : ℝ ↦ (t - a) ^ γ) =ᶠ[𝓝 x]
        fun y ↦ (∏ k ∈ Finset.range n, (γ - (k : ℝ))) * (y - a) ^ (γ - (n : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hax] with y hy using ih (mem_Ioi.mp hy)
    have hmul := (((hasDerivAt_id' x).sub_const a).rpow_const
      (p := γ - (n : ℝ)) (Or.inl (sub_pos.mpr hax).ne')).const_mul
      (∏ k ∈ Finset.range n, (γ - (k : ℝ)))
    rw [(hmul.congr_of_eventuallyEq hev).deriv, Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
      show γ - ((n : ℝ) + 1) = γ - (n : ℝ) - 1 by ring]; ring

private lemma rpow_le_max_of_le {u c d p : ℝ} (hc : 0 < c) (hcu : c ≤ u) (hud : u ≤ d) :
    u ^ p ≤ max (c ^ p) (d ^ p) :=
  (le_total 0 p).elim
    (fun hp ↦ (Real.rpow_le_rpow (hc.le.trans hcu) hud hp).trans (le_max_right ..))
    (fun hp ↦ (Real.rpow_le_rpow_of_nonpos hc hcu hp).trans (le_max_left ..))

/-- For $\alpha > 0$ and $\beta > -1$, $t \mapsto (t - a)^\beta$ is Riemann–Liouville integrable
of order $\alpha$ at every $x \in \mathbb{R}$. -/
theorem riemannLiouvilleIntegrable_sub_rpow {α β : ℝ} (hα : 0 < α) (hβ : -1 < β) (a x : ℝ) :
    RiemannLiouvilleIntegrable α a (fun t : ℝ ↦ (t - a) ^ β) x := by
  rcases le_or_gt x a with hle | hlt
  · exact riemannLiouvilleIntegrable_of_le hle _
  · rw [riemannLiouvilleIntegrable_iff]
    let L : ℝ := x - a; have hL : 0 < L := sub_pos.mpr hlt
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    let C₁ : ℝ := max ((L / 2) ^ (α - 1)) (L ^ (α - 1)); let C₂ : ℝ := max ((L / 2) ^ β) (L ^ β)
    have h1 : IntegrableOn (fun t : ℝ ↦ (t - a) ^ β) (Ioo a x) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp (by
        simpa [L, sub_self, sub_add_cancel] using
          (intervalIntegral.intervalIntegrable_rpow' hβ (a := 0) (b := L)).comp_sub_right a)
    have h2 : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1)) (Ioo a x) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp (by
        simpa [L, sub_self, sub_sub_cancel] using
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
            (a := 0) (b := L)).comp_sub_left x).symm)
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • (t - a) ^ β)
        (volume.restrict (Ioo a x)) :=
      (((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo a x)).sub continuousOn_id)
        fun t ht ↦ Or.inl (sub_ne_zero.mpr ht.2.ne')).div_const _).smul
        (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
          fun t ht ↦ Or.inl (sub_ne_zero.mpr ht.1.ne'))).aestronglyMeasurable measurableSet_Ioo
    refine ((h1.const_mul (C₁ / Real.Gamma α)).add (h2.const_mul (C₂ / Real.Gamma α))).mono'
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hta : 0 < t - a := sub_pos.mpr ht.1; have hxt : 0 < x - t := sub_pos.mpr ht.2
    have hC₁ : 0 ≤ C₁ := (Real.rpow_pos_of_pos hL _).le.trans (le_max_right _ _)
    have hC₂ : 0 ≤ C₂ := (Real.rpow_pos_of_pos hL _).le.trans (le_max_right _ _)
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), Pi.add_apply]
    rcases le_total (t - a) (L / 2) with hmid | hmid
    · have hb : (x - t) ^ (α - 1) ≤ C₁ :=
        rpow_le_max_of_le (half_pos hL) (by dsimp [L]; linarith) (by dsimp [L]; linarith)
      have : (x - t) ^ (α - 1) / Real.Gamma α * (t - a) ^ β ≤
          C₁ / Real.Gamma α * (t - a) ^ β := by gcongr
      linarith [show 0 ≤ C₂ / Real.Gamma α * (x - t) ^ (α - 1) by positivity]
    · have hb : (t - a) ^ β ≤ C₂ :=
        rpow_le_max_of_le (half_pos hL) hmid (by dsimp [L]; linarith [ht.2])
      have : (x - t) ^ (α - 1) / Real.Gamma α * (t - a) ^ β ≤
          C₂ / Real.Gamma α * (x - t) ^ (α - 1) := by
        calc _ ≤ (x - t) ^ (α - 1) / Real.Gamma α * C₂ := by gcongr
          _ = C₂ / Real.Gamma α * (x - t) ^ (α - 1) := by ring
      linarith [show 0 ≤ C₁ / Real.Gamma α * (t - a) ^ β by positivity]

/-- Smoothness of `riemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ β)` at $x > a$ for
$\alpha > 0$ and $\beta > -1$. -/
theorem contDiffAt_riemannLiouvilleIntegral_sub_rpow {m : WithTop ℕ∞} {α β a x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hax : a < x) :
    ContDiffAt ℝ m (riemannLiouvilleIntegral α a (fun t : ℝ ↦ (t - a) ^ β)) x := by
  have hev : riemannLiouvilleIntegral α a (fun t : ℝ ↦ (t - a) ^ β) =ᶠ[𝓝 x]
      fun y ↦ Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (y - a) ^ (α + β) := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    exact riemannLiouvilleIntegral_sub_rpow hα hβ (mem_Ioi.mp hy)
  exact (contDiffAt_const.mul (contDiffAt_sub_rpow (n := m) hax)).congr_of_eventuallyEq hev

private lemma riemannLiouvilleDerivOrder_sub_rpow_eq_prod {n : ℕ} {ν β a x : ℝ}
    (hax : a < x) (hβ : -1 < β) (hν : ν < (n : ℝ)) :
    riemannLiouvilleDerivOrder n ν a (fun t : ℝ ↦ (t - a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma ((n : ℝ) - ν + β + 1) *
        ((∏ k ∈ Finset.range n, ((n : ℝ) - ν + β - (k : ℝ))) * (x - a) ^ (β - ν)) := by
  rw [riemannLiouvilleDerivOrder_def]
  have hev : riemannLiouvilleIntegral ((n : ℝ) - ν) a (fun t : ℝ ↦ (t - a) ^ β) =ᶠ[𝓝 x]
      fun y ↦ Real.Gamma (β + 1) / Real.Gamma ((n : ℝ) - ν + β + 1) *
        (y - a) ^ ((n : ℝ) - ν + β) := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    exact riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hν) hβ (mem_Ioi.mp hy)
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, iteratedDeriv_sub_rpow n _ hax,
    show (n : ℝ) - ν + β - (n : ℝ) = β - ν by ring]

private lemma gamma_add_nat_eq_prod_mul_gamma (n : ℕ) {z : ℝ} (hz : ∀ k < n, z + (k : ℝ) ≠ 0) :
    Real.Gamma (z + (n : ℝ)) = (∏ k ∈ Finset.range n, (z + (k : ℝ))) * Real.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (hz n (Nat.lt_succ_self n)),
      ih fun k hk ↦ hz k (Nat.lt_succ_of_lt hk), Finset.prod_range_succ]; ring

/-- **Power rule for arbitrary-order left-sided Riemann–Liouville fractional derivatives**:
for $a < x$, $\beta > -1$, $\nu < n$, and $\beta + 1 - \nu \notin -\mathbb{N}$,
$(D_{a^+}^{n, \nu} (t \mapsto (t - a)^\beta))(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \nu)} (x - a)^{\beta - \nu}$. -/
theorem riemannLiouvilleDerivOrder_sub_rpow {n : ℕ} {ν β a x : ℝ}
    (hax : a < x) (hβ : -1 < β) (hν : ν < (n : ℝ))
    (hGamma : ∀ k : ℕ, β + 1 - ν ≠ -(k : ℝ)) :
    riemannLiouvilleDerivOrder n ν a (fun t : ℝ ↦ (t - a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - ν) * (x - a) ^ (β - ν) := by
  rw [riemannLiouvilleDerivOrder_sub_rpow_eq_prod hax hβ hν]
  set z : ℝ := β + 1 - ν
  have hz_ne : ∀ k : ℕ, z + (k : ℝ) ≠ 0 := fun k hk ↦ hGamma k (eq_neg_of_add_eq_zero_left hk)
  have hprod_ne : (∏ k ∈ Finset.range n, (z + (k : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hz_ne k
  have hGam : Real.Gamma ((n : ℝ) - ν + β + 1) =
      (∏ k ∈ Finset.range n, (z + (k : ℝ))) * Real.Gamma z := by
    rw [show (n : ℝ) - ν + β + 1 = z + (n : ℝ) by dsimp [z]; ring]
    exact gamma_add_nat_eq_prod_mul_gamma n fun k _ ↦ hz_ne k
  have hprod_eq : (∏ k ∈ Finset.range n, ((n : ℝ) - ν + β - (k : ℝ))) =
      ∏ k ∈ Finset.range n, (z + (k : ℝ)) := by
    rw [← Finset.prod_range_reflect (fun k ↦ z + (k : ℝ)) n]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)),
      Nat.cast_sub (Nat.one_le_of_lt (Finset.mem_range.mp hk)), Nat.cast_one]; dsimp [z]; ring
  rw [hGam, hprod_eq]; field_simp [hprod_ne, Real.Gamma_ne_zero hGamma]

/-- Convenience power rule when $\beta + 1 - \nu > 0$ (which automatically avoids Gamma poles). -/
theorem riemannLiouvilleDerivOrder_sub_rpow_of_pos {n : ℕ} {ν β a x : ℝ}
    (hax : a < x) (hβ : -1 < β) (hν : ν < (n : ℝ)) (hpos : 0 < β + 1 - ν) :
    riemannLiouvilleDerivOrder n ν a (fun t : ℝ ↦ (t - a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - ν) * (x - a) ^ (β - ν) :=
  riemannLiouvilleDerivOrder_sub_rpow hax hβ hν fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Power rule for natural exponents $\beta = k \in \mathbb{N}$ when $n - 1 < \nu < n$ and
$a < x$. -/
theorem riemannLiouvilleDerivOrder_sub_rpow_nat {n : ℕ} (k : ℕ) {ν a x : ℝ}
    (hax : a < x) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ)) :
    riemannLiouvilleDerivOrder n ν a (fun t : ℝ ↦ (t - a) ^ (k : ℝ)) x =
      (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - ν) * (x - a) ^ ((k : ℝ) - ν) := by
  have hGamma : ∀ j : ℕ, (k : ℝ) + 1 - ν ≠ -(j : ℝ) := fun j h ↦ by
    have hν_eq : ν = ((k + 1 + j : ℕ) : ℝ) := by push_cast; linarith
    rw [hν_eq] at hν_lo hν_hi
    have h1 : k + 1 + j < n := Nat.cast_lt.mp hν_hi
    have h2 : n < k + 1 + j + 1 := Nat.cast_lt.mp (by push_cast; linarith : (n : ℝ) < _)
    omega
  rw [riemannLiouvilleDerivOrder_sub_rpow hax (by linarith [Nat.cast_nonneg (α := ℝ) k]) hν_hi
    hGamma, Real.Gamma_nat_eq_factorial]

/-- Power rule for monomials $t \mapsto (t - a)^k$ when $n - 1 < \nu < n$ and $a < x$. -/
theorem riemannLiouvilleDerivOrder_sub_pow {n : ℕ} (k : ℕ) {ν a x : ℝ}
    (hax : a < x) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ)) :
    riemannLiouvilleDerivOrder n ν a (fun t : ℝ ↦ (t - a) ^ k) x =
      (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - ν) * (x - a) ^ ((k : ℝ) - ν) := by
  rw [riemannLiouvilleDerivOrder_congr (b := x + 1) ⟨hax, by linarith⟩
    (fun t _ ↦ (Real.rpow_natCast (t - a) k).symm),
    riemannLiouvilleDerivOrder_sub_rpow_nat k hax hν_lo hν_hi]

/-- **Singular-kernel annihilation**: for $m < n$, $\nu - (m + 1) > -1$, $\nu < n$, and $a < x$,
$(D_{a^+}^{n, \nu}(t \mapsto (t - a)^{\nu - (m + 1)}))(x) = 0$. -/
theorem riemannLiouvilleDerivOrder_sub_rpow_eq_zero {m n : ℕ} {ν a x : ℝ}
    (hm : m < n) (hν_lo : -1 < ν - ((m : ℝ) + 1)) (hν_hi : ν < (n : ℝ)) (hax : a < x) :
    riemannLiouvilleDerivOrder n ν a (fun t : ℝ ↦ (t - a) ^ (ν - ((m : ℝ) + 1))) x = 0 := by
  rw [riemannLiouvilleDerivOrder_sub_rpow_eq_prod hax hν_lo hν_hi]
  have hprod : ∏ k ∈ Finset.range n, ((n : ℝ) - ν + (ν - ((m : ℝ) + 1)) - (k : ℝ)) = 0 := by
    refine Finset.prod_eq_zero (i := n - 1 - m) (Finset.mem_range.mpr (by omega)) ?_
    rw [Nat.cast_sub (by omega : m ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  rw [hprod, zero_mul, mul_zero]

/-- Specialization of singular-kernel annihilation to $n = 2$, $\nu = 1 + \mu$, $m = 0$:
for $-1 < \mu < 1$ and $a < x$, $(D_{a^+}^{2, 1 + \mu}(t \mapsto (t - a)^\mu))(x) = 0$. -/
theorem riemannLiouvilleDerivOrder_two_sub_rpow_eq_zero {μ a x : ℝ}
    (hμ_lo : -1 < μ) (hμ_hi : μ < 1) (hax : a < x) :
    riemannLiouvilleDerivOrder 2 (1 + μ) a (fun t : ℝ ↦ (t - a) ^ μ) x = 0 := by
  simpa only [Nat.cast_zero, zero_add, add_sub_cancel_left] using
    riemannLiouvilleDerivOrder_sub_rpow_eq_zero (m := 0) (n := 2) (ν := 1 + μ)
      (by omega) (by norm_num; linarith) (by norm_num; linarith) hax

end PowerRules

/-! ### Arbitrary-Order Left- and Right-Sided Boundary-Defect Taylor Identities -/

section BoundaryDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iteratedDerivWithin_congr_set_pt {f : ℝ → E} {s t : Set ℝ} {x : ℝ} {n : ℕ}
    (h : s =ᶠ[𝓝 x] t) : iteratedDerivWithin n f s x = iteratedDerivWithin n f t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set h n]

variable [CompleteSpace E]

private lemma hasDerivAt_riemannLiouvilleIntegral_one {a b x : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegral 1 a g) (g x) x := by
  have hint : IntervalIntegrable g volume a x :=
    (hg.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) x hx)
    (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]

private lemma contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat :
    ∀ (m : ℕ) {a b : ℝ} {g : ℝ → E}, ContinuousOn g (Icc a b) →
      ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a g) (Ioo a b) ∧
      ∀ x ∈ Ioo a b,
        iteratedDeriv (m + 1) (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a g) x = g x
  | 0, a, b, g, hg => by
    have hd : ∀ x ∈ Ioo a b, HasDerivAt (riemannLiouvilleIntegral 1 a g) (g x) x :=
      fun _ hx ↦ hasDerivAt_riemannLiouvilleIntegral_one hg hx
    have hcd : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (riemannLiouvilleIntegral 1 a g) (Ioo a b) := by
      rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, by
          rw [Nat.cast_zero, contDiffOn_zero]
          exact (hg.mono Ioo_subset_Icc_self).congr fun x hx ↦ (hd x hx).deriv⟩
    exact ⟨by simpa using hcd, fun x hx ↦ by simpa [iteratedDeriv_one] using (hd x hx).deriv⟩
  | m + 1, a, b, g, hg => by
    obtain ⟨hcd_prev, hder_prev⟩ := contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat m hg
    set h : ℝ → E := riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a g
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hhd : ∀ x ∈ Ioo a b,
        HasDerivAt (riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) a g) (h x) x := fun x hx ↦ by
      have hcont_h := continuousOn_riemannLiouvilleIntegral hm1 (hx.1.le.trans hx.2.le) hg
      refine (hasDerivAt_riemannLiouvilleIntegral_one hcont_h hx).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [show ((m + 2 : ℕ) : ℝ) = 1 + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hm1 hg (Ioo_subset_Icc_self hy)]
    have hcd : ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞)
        (riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) a g) (Ioo a b) := by
      rw [show ((m + 2 : ℕ) : WithTop ℕ∞) = ((m + 1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun x hx ↦ (hhd x hx).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, hcd_prev.congr fun x hx ↦ (hhd x hx).deriv⟩
    refine ⟨hcd, fun x hx ↦ ?_⟩
    rw [iteratedDeriv_succ']
    have hev : deriv (riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) a g) =ᶠ[𝓝 x] h := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hhd y hy).deriv
    rw [hev.iteratedDeriv_eq (m + 1), hder_prev x hx]

/-- For $n \ge 1$ and $g : \mathbb{R} \to E$ continuous on $[a, b]$, $I_{a^+}^n g$ is $C^n$ on
$(a, b)$. -/
theorem contDiffOn_riemannLiouvilleIntegral_nat {n : ℕ} {a b : ℝ} {g : ℝ → E}
    (hn : 1 ≤ n) (hg : ContinuousOn g (Icc a b)) :
    ContDiffOn ℝ n (riemannLiouvilleIntegral (n : ℝ) a g) (Ioo a b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact (contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat m hg).1

/-- For $n \ge 1$, $g : \mathbb{R} \to E$ continuous on $[a, b]$, and $x \in (a, b)$,
$\frac{\mathrm{d}^n}{\mathrm{d}x^n}(I_{a^+}^n g)(x) = g(x)$. -/
theorem iteratedDeriv_riemannLiouvilleIntegral_nat {n : ℕ} {a b x : ℝ} {g : ℝ → E}
    (hn : 1 ≤ n) (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Ioo a b) :
    iteratedDeriv n (riemannLiouvilleIntegral (n : ℝ) a g) x = g x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact (contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat m hg).2 x hx

private lemma taylor_eq_sum_add_riemannLiouvilleIntegral {n : ℕ} {a b t : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f (Icc a b)) (ht : t ∈ Ioo a b) :
    f t = (∑ k ∈ Finset.range n,
        ((t - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a) +
      riemannLiouvilleIntegral (n : ℝ) a (iteratedDerivWithin n f (Icc a b)) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have htay := taylor_integral_remainder
    (by rw [uIcc_of_le ht.1.le]; exact hf.mono (Icc_subset_Icc_right ht.2.le) :
      ContDiffOn ℝ (m + 1 : ℕ) f (uIcc a t))
  rw [uIcc_of_le ht.1.le, taylor_within_apply] at htay
  have hsum : (∑ k ∈ Finset.range (m + 1),
        ((k.factorial : ℝ)⁻¹ * (t - a) ^ k) • iteratedDerivWithin k f (Icc a t) a) =
      ∑ k ∈ Finset.range (m + 1),
        ((t - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset : Icc a t =ᶠ[𝓝 a] Icc a b := by
      filter_upwards [Iio_mem_nhds ht.1] with s hs
      exact ⟨fun h ↦ ⟨h.1, h.2.trans ht.2.le⟩, fun h ↦ ⟨h.1, (mem_Iio.mp hs).le⟩⟩
    rw [div_eq_inv_mul, iteratedDerivWithin_congr_set_pt hset]
  have hrem : (∫ s in a..t, ((t - s) ^ m / (m.factorial : ℝ)) •
        iteratedDerivWithin (m + 1) f (Icc a t) s) =
      riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a (iteratedDerivWithin (m + 1) f (Icc a b)) t := by
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hset : Icc a t =ᶠ[𝓝 s] Icc a b := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact ⟨fun h ↦ ⟨h.1, h.2.trans ht.2.le⟩, fun h ↦ ⟨h.1, hu.2.le⟩⟩
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
      Real.Gamma_nat_eq_factorial, iteratedDerivWithin_congr_set_pt hset]
  rw [hsum, hrem] at htay; exact eq_add_of_sub_eq' htay

private lemma riemannLiouvilleIntegral_taylor_term (α a : ℝ) (k : ℕ) (v : E) :
    riemannLiouvilleIntegral α a (fun t ↦ ((t - a) ^ k / (k.factorial : ℝ)) • v) =
      fun y ↦ (riemannLiouvilleIntegral α a (fun t : ℝ ↦ (t - a) ^ (k : ℝ)) y /
        (k.factorial : ℝ)) • v := by
  ext y
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_div,
    ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [smul_smul, smul_eq_mul, Real.rpow_natCast, mul_div_assoc]

/-- **Arbitrary-order left-sided Riemann–Liouville–Caputo boundary-defect identity** on $[a, b]$:
for $n \ge 1$, $n - 1 < \nu < n$, $x \in (a, b)$, and $f \in C^n([a, b])$,
$(D_{a^+}^{n, \nu} f)(x) = ({}^C D_{a^+}^{n, \nu} f)(x) +
\sum_{k = 0}^{n - 1} \frac{(x - a)^{k - \nu}}{\Gamma(k + 1 - \nu)} f_{[a, b]}^{(k)}(a)$. -/
theorem riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum_within
    {n : ℕ} {ν a b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hx : x ∈ Ioo a b) (hf : ContDiffOn ℝ n f (Icc a b)) :
    riemannLiouvilleDerivOrder n ν a f x =
      caputoDerivOrder n ν a f x +
        ∑ k ∈ Finset.range n,
          ((x - a) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) •
            iteratedDerivWithin k f (Icc a b) a := by
  have hab : a < b := hx.1.trans hx.2; have hα : 0 < (n : ℝ) - ν := sub_pos.mpr hν_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let g : ℝ → E := iteratedDerivWithin n f (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hcap : riemannLiouvilleIntegral ((n : ℝ) - ν) a g x = caputoDerivOrder n ν a f x := by
    rw [caputoDerivOrder_def]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have hset : Icc a b =ᶠ[𝓝 t] univ := by
      filter_upwards [Ioo_mem_nhds ht.1 (ht.2.trans hx.2)] with u hu
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ Ioo_subset_Icc_self hu⟩
    rw [show g t = iteratedDerivWithin n f (Icc a b) t from rfl,
      iteratedDerivWithin_congr_set_pt hset, iteratedDerivWithin_univ]
  let term : ℕ → ℝ → E := fun k ↦ riemannLiouvilleIntegral ((n : ℝ) - ν) a
    (fun t ↦ ((t - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a)
  let rem : ℝ → E := riemannLiouvilleIntegral (n : ℝ) a (riemannLiouvilleIntegral ((n : ℝ) - ν) a g)
  have hev : riemannLiouvilleIntegral ((n : ℝ) - ν) a f =ᶠ[𝓝 x]
      fun y ↦ rem y + ∑ k ∈ Finset.range n, term k y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hsplit : riemannLiouvilleIntegral ((n : ℝ) - ν) a f y =
        riemannLiouvilleIntegral ((n : ℝ) - ν) a
          ((fun t ↦ ∑ k ∈ Finset.range n,
              ((t - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a) +
            riemannLiouvilleIntegral (n : ℝ) a g) y :=
      riemannLiouvilleIntegral_congr fun t ht ↦
        taylor_eq_sum_add_riemannLiouvilleIntegral hn hf ⟨ht.1, ht.2.trans hy.2⟩
    have hterm_int : ∀ k ∈ Finset.range n, RiemannLiouvilleIntegrable ((n : ℝ) - ν) a
        (fun t ↦ ((t - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a) y :=
      fun k _ ↦ ContinuousOn.riemannLiouvilleIntegrable hα
        ((((continuousOn_id.sub continuousOn_const).pow k).div_const _).smul continuousOn_const)
    obtain ⟨hsum_int, hsum_eq⟩ := riemannLiouvilleIntegral_finset_sum_and_int (Finset.range n)
      hterm_int
    have hrem_int : RiemannLiouvilleIntegrable ((n : ℝ) - ν) a
        (riemannLiouvilleIntegral (n : ℝ) a g) y :=
      ContinuousOn.riemannLiouvilleIntegrable hα
        ((continuousOn_riemannLiouvilleIntegral hn_pos hab.le hg_cont).mono
          (Icc_subset_Icc_right hy.2.le))
    rw [hsplit, riemannLiouvilleIntegral_add hsum_int hrem_int, hsum_eq,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hn_pos hg_cont (Ioo_subset_Icc_self hy),
      add_comm ((n : ℝ) - ν) (n : ℝ),
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral hn_pos hα hg_cont
        (Ioo_subset_Icc_self hy), add_comm]
  have hrem_cd : ContDiffAt ℝ n rem x :=
    (contDiffOn_riemannLiouvilleIntegral_nat hn
      (continuousOn_riemannLiouvilleIntegral hα hab.le hg_cont)).contDiffAt
      (Ioo_mem_nhds hx.1 hx.2)
  have hsc : ∀ k : ℕ, ContDiffAt ℝ n
      (fun y ↦ riemannLiouvilleIntegral ((n : ℝ) - ν) a (fun t : ℝ ↦ (t - a) ^ (k : ℝ)) y /
        (k.factorial : ℝ)) x := fun k ↦
    (contDiffAt_riemannLiouvilleIntegral_sub_rpow hα
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) hx.1).div_const _
  have hterm_cd : ∀ k ∈ Finset.range n, ContDiffAt ℝ n (term k) x := fun k _ ↦ by
    rw [show term k = _ from riemannLiouvilleIntegral_taylor_term _ _ _ _]
    exact (hsc k).smul contDiffAt_const
  rw [riemannLiouvilleDerivOrder_def, hev.iteratedDeriv_eq n,
    iteratedDeriv_fun_add hrem_cd (ContDiffAt.sum hterm_cd),
    iteratedDeriv_riemannLiouvilleIntegral_nat hn
      (continuousOn_riemannLiouvilleIntegral hα hab.le hg_cont) hx,
    hcap, iteratedDeriv_fun_sum hterm_cd]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show term k = _ from riemannLiouvilleIntegral_taylor_term _ _ _ _,
    iteratedDeriv_smul_const (hsc k), iteratedDeriv_div_const,
    ← riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_sub_rpow_nat k hx.1 hν_lo hν_hi]
  congr 1; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- **Global arbitrary-order left-sided Riemann–Liouville–Caputo boundary-defect identity** for
$f \in C^n(\mathbb{R})$ and $a < x$. -/
theorem riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum
    {n : ℕ} {ν a x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hax : a < x) (hf : ContDiff ℝ n f) :
    riemannLiouvilleDerivOrder n ν a f x =
      caputoDerivOrder n ν a f x +
        ∑ k ∈ Finset.range n,
          ((x - a) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) • iteratedDeriv k f a := by
  rw [riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum_within
    hn hν_lo hν_hi (b := x + 1) ⟨hax, by linarith⟩ hf.contDiffOn]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : a < x + 1))
    (hf.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)) ⟨le_rfl, by linarith⟩]

/-- **Arbitrary-order right-sided Riemann–Liouville–Caputo boundary-defect identity** on $[a, b]$:
for $n \ge 1$, $n - 1 < \nu < n$, $x \in (a, b)$, and $f \in C^n([a, b])$,
$(D_{b^-}^{n, \nu} f)(x) = ({}^C D_{b^-}^{n, \nu} f)(x) +
\sum_{k = 0}^{n - 1} \frac{(-1)^k (b - x)^{k - \nu}}{\Gamma(k + 1 - \nu)} f_{[a, b]}^{(k)}(b)$. -/
theorem riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within
    {n : ℕ} {ν a b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hx : x ∈ Ioo a b) (hf : ContDiffOn ℝ n f (Icc a b)) :
    riemannLiouvilleDerivRightOrder n ν b f x =
      caputoDerivRightOrder n ν b f x +
        ∑ k ∈ Finset.range n,
          ((-1 : ℝ) ^ k * (b - x) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) •
            iteratedDerivWithin k f (Icc a b) b := by
  let g : ℝ → E := fun s ↦ f (a + b - s)
  have hg : ContDiffOn ℝ n g (Icc a b) :=
    hf.comp (contDiff_const.sub contDiff_id).contDiffOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub n ν a b f x,
    caputoDerivRightOrder_eq_left_comp_sub n ν a b f x,
    riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum_within hn hν_lo hν_hi
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ hg]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvadd : (a + b) +ᵥ -(Icc a b) = Icc a b := by
    ext y; simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨t, ⟨ht1, ht2⟩, hty⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - (a + b), ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hder : iteratedDerivWithin k g (Icc a b) a =
      (-1 : ℝ) ^ k • iteratedDerivWithin k f (Icc a b) b := by
    simpa only [hvadd, add_sub_cancel_left] using
      congrFun (iteratedDerivWithin_comp_const_sub (n := k) (f := f) (s := Icc a b) (a + b)) a
  rw [show a + b - x - a = b - x by ring, hder, smul_smul, mul_div_assoc, mul_comm ((-1 : ℝ) ^ k)]

/-- **Global arbitrary-order right-sided Riemann–Liouville–Caputo boundary-defect identity** for
$f \in C^n(\mathbb{R})$ and $x < b$. -/
theorem riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum
    {n : ℕ} {ν b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hxb : x < b) (hf : ContDiff ℝ n f) :
    riemannLiouvilleDerivRightOrder n ν b f x =
      caputoDerivRightOrder n ν b f x +
        ∑ k ∈ Finset.range n,
          ((-1 : ℝ) ^ k * (b - x) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) •
            iteratedDeriv k f b := by
  rw [riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within
    hn hν_lo hν_hi (a := x - 1) ⟨by linarith, hxb⟩ hf.contDiffOn]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : x - 1 < b))
    (hf.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)) ⟨by linarith, le_rfl⟩]

/-- Homogeneous left-boundary coincidence on $[a, b]$ when $f_{[a, b]}^{(k)}(a) = 0$ ($k < n$). -/
theorem riemannLiouvilleDerivOrder_eq_caputoDerivOrder_within_of_eq_zero
    {n : ℕ} {ν a b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hx : x ∈ Ioo a b) (hf : ContDiffOn ℝ n f (Icc a b))
    (hzero : ∀ k < n, iteratedDerivWithin k f (Icc a b) a = 0) :
    riemannLiouvilleDerivOrder n ν a f x = caputoDerivOrder n ν a f x := by
  rw [riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum_within hn hν_lo hν_hi hx hf,
    Finset.sum_eq_zero fun k hk ↦ by rw [hzero k (Finset.mem_range.mp hk), smul_zero], add_zero]

/-- Homogeneous left-boundary coincidence for $f \in C^n(\mathbb{R})$ when $f^{(k)}(a) = 0$
($k < n$). -/
theorem riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero
    {n : ℕ} {ν a x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hax : a < x) (hf : ContDiff ℝ n f) (hzero : ∀ k < n, iteratedDeriv k f a = 0) :
    riemannLiouvilleDerivOrder n ν a f x = caputoDerivOrder n ν a f x := by
  rw [riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum hn hν_lo hν_hi hax hf,
    Finset.sum_eq_zero fun k hk ↦ by rw [hzero k (Finset.mem_range.mp hk), smul_zero], add_zero]

/-- Homogeneous right-boundary coincidence on $[a, b]$ when $f_{[a, b]}^{(k)}(b) = 0$ ($k < n$). -/
theorem riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_within_of_eq_zero
    {n : ℕ} {ν a b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hx : x ∈ Ioo a b) (hf : ContDiffOn ℝ n f (Icc a b))
    (hzero : ∀ k < n, iteratedDerivWithin k f (Icc a b) b = 0) :
    riemannLiouvilleDerivRightOrder n ν b f x = caputoDerivRightOrder n ν b f x := by
  rw [riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within hn hν_lo hν_hi hx hf,
    Finset.sum_eq_zero fun k hk ↦ by rw [hzero k (Finset.mem_range.mp hk), smul_zero], add_zero]

/-- Homogeneous right-boundary coincidence for $f \in C^n(\mathbb{R})$ when $f^{(k)}(b) = 0$
($k < n$). -/
theorem riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_of_iteratedDeriv_eq_zero
    {n : ℕ} {ν b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hxb : x < b) (hf : ContDiff ℝ n f) (hzero : ∀ k < n, iteratedDeriv k f b = 0) :
    riemannLiouvilleDerivRightOrder n ν b f x = caputoDerivRightOrder n ν b f x := by
  rw [riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum hn hν_lo hν_hi hxb hf,
    Finset.sum_eq_zero fun k hk ↦ by rw [hzero k (Finset.mem_range.mp hk), smul_zero], add_zero]

end BoundaryDefect

/-! ### Non-Vacuity Witnesses on $[-1, 1]$ -/

section Witnesses

/-- Concrete non-zero left-sided boundary-defect witness on $[-1, 1]$ at $x = 0$: for
$f(t) = t + 1$ and $(n, \nu) = (2, 3/2)$, $(D_{(-1)^+}^{2, 3/2} f)(0) = \Gamma(1/2)^{-1} \neq 0$
while $({}^C D_{(-1)^+}^{2, 3/2} f)(0) = 0$. -/
theorem riemannLiouvilleDerivOrder_boundary_defect_witness :
    riemannLiouvilleDerivOrder 2 (3 / 2) (-1) (fun t : ℝ ↦ t + 1) 0 = (Real.Gamma (1 / 2))⁻¹ ∧
      caputoDerivOrder 2 (3 / 2) (-1) (fun t : ℝ ↦ t + 1) 0 = 0 ∧
      riemannLiouvilleDerivOrder 2 (3 / 2) (-1) (fun t : ℝ ↦ t + 1) 0 ≠
        caputoDerivOrder 2 (3 / 2) (-1) (fun t : ℝ ↦ t + 1) 0 := by
  have hf : ContDiff ℝ 2 (fun t : ℝ ↦ t + 1) := contDiff_id.add contDiff_const
  have hd1 : deriv (fun t : ℝ ↦ t + 1) = fun _ ↦ (1 : ℝ) :=
    funext fun t ↦ ((hasDerivAt_id' t).add_const (1 : ℝ)).deriv
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t + 1) = 0 :=
    funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]; rfl
  have hcap : caputoDerivOrder 2 (3 / 2) (-1) (fun t : ℝ ↦ t + 1) 0 = 0 := by
    rw [caputoDerivOrder_def, hd2, riemannLiouvilleIntegral_zero]
  have hrl : riemannLiouvilleDerivOrder 2 (3 / 2) (-1) (fun t : ℝ ↦ t + 1) 0 =
      (Real.Gamma (1 / 2))⁻¹ := by
    rw [riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum (n := 2) (by omega)
      (by norm_num) (by norm_num) (by norm_num : (-1 : ℝ) < 0) hf, hcap, zero_add,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one, hd1,
      sub_neg_eq_add, zero_add, smul_eq_mul, mul_one, Real.one_rpow]
    norm_num
  exact ⟨hrl, hcap, by rw [hrl, hcap]; exact inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'⟩

/-- Concrete non-zero right-sided boundary-defect witness on $[-1, 1]$ at $x = 0$: for
$f(t) = 1 - t$ and $(n, \nu) = (2, 3/2)$, $(D_{1^-}^{2, 3/2} f)(0) = \Gamma(1/2)^{-1} \neq 0$
while $({}^C D_{1^-}^{2, 3/2} f)(0) = 0$. -/
theorem riemannLiouvilleDerivRightOrder_boundary_defect_witness :
    riemannLiouvilleDerivRightOrder 2 (3 / 2) 1 (fun t : ℝ ↦ 1 - t) 0 = (Real.Gamma (1 / 2))⁻¹ ∧
      caputoDerivRightOrder 2 (3 / 2) 1 (fun t : ℝ ↦ 1 - t) 0 = 0 ∧
      riemannLiouvilleDerivRightOrder 2 (3 / 2) 1 (fun t : ℝ ↦ 1 - t) 0 ≠
        caputoDerivRightOrder 2 (3 / 2) 1 (fun t : ℝ ↦ 1 - t) 0 := by
  have hfun : (fun s : ℝ ↦ 1 - (-1 + 1 - s)) = fun s : ℝ ↦ s + 1 := funext fun s ↦ by ring
  rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub 2 (3 / 2) (-1) 1 (fun t : ℝ ↦ 1 - t) 0,
    caputoDerivRightOrder_eq_left_comp_sub 2 (3 / 2) (-1) 1 (fun t : ℝ ↦ 1 - t) 0,
    hfun, show (-1 : ℝ) + 1 - 0 = 0 by ring]
  exact riemannLiouvilleDerivOrder_boundary_defect_witness

end Witnesses

end MeasureTheory
