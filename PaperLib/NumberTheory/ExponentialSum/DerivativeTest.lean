module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.Algebra.BigOperators.ByParts
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Graham--Kolesnik Derivative Tests and Discrete $V^1$ Summation by Parts

This module establishes general-purpose first- and second-derivative exponential-sum tests
(Graham--Kolesnik / van der Corput) and discrete $V^1$ bounded-variation summation-by-parts bounds
in `CircleMethod` over arbitrary integer intervals `Finset.Icc a b`. Using Darboux's theorem for
derivatives on closed intervals, both the first- and second-derivative absolute-value tests require
no continuity assumption on $f'$ or $f''$. Concrete non-vacuous positive and sharpness witnesses
confirm the joint satisfiability of the hypotheses and tightness of the $V^1$ bound.

## Main declarations

- `CircleMethod.norm_sum_Icc_stdExp_le_first_deriv`,
  `CircleMethod.norm_sum_Icc_stdExp_le_first_deriv_abs`: first-derivative exponential-sum tests on
  `Finset.Icc a b`.
- `CircleMethod.norm_sum_Icc_stdExp_le_second_deriv`,
  `CircleMethod.norm_sum_Icc_stdExp_le_second_deriv_abs`,
  `CircleMethod.norm_sum_Icc_stdExp_le_second_deriv_ratio`: second-derivative exponential-sum tests
  on `Finset.Icc a b`.
- `CircleMethod.discreteV1Norm`, `CircleMethod.discreteV1Norm_def`,
  `CircleMethod.discreteV1Norm_of_le`, `CircleMethod.discreteV1Norm_of_lt`,
  `CircleMethod.discreteV1Norm_self`, `CircleMethod.discreteV1Norm_nonneg`,
  `CircleMethod.abs_le_discreteV1Norm`, `CircleMethod.discreteV1Norm_of_monotoneOn`,
  `CircleMethod.discreteV1Norm_le_of_monotoneOn`, `CircleMethod.discreteV1Norm_of_antitoneOn`,
  `CircleMethod.discreteV1Norm_le_of_antitoneOn`, `CircleMethod.discreteV1Norm_split_eq`,
  `CircleMethod.discreteV1Norm_split`: discrete $V^1$ norm and its structural API.
- `CircleMethod.norm_sum_Icc_mul_le_variation`, `CircleMethod.norm_sum_Icc_mul_le_discreteV1Norm`,
  `CircleMethod.norm_sum_Icc_mul_le_discreteV1Norm_sup`,
  `CircleMethod.norm_sum_Icc_mul_stdExp_le_first_deriv`,
  `CircleMethod.norm_sum_Icc_mul_stdExp_le_second_deriv`: discrete $V^1$ summation-by-parts bounds
  and weighted derivative tests.
- `CircleMethod.norm_sum_Icc_stdExp_quarter_le`,
  `CircleMethod.norm_sum_Icc_stdExp_sq_div_hundred_le`, `CircleMethod.norm_sum_Icc_stdExp_zero`,
  `CircleMethod.norm_sum_Icc_mul_discreteV1Norm_sharp_witness`: concrete positive and sharpness
  witnesses.
-/

public section

namespace CircleMethod

/-! ### Private analytic and indexing helpers -/

section Helpers

private lemma sum_Icc_int_eq_sum_Ioc_nat {α : Type*} [AddCommMonoid α] {a b : ℤ}
    (hab : a ≤ b) (h : ℤ → α) :
    ∑ n ∈ Finset.Icc a b, h n =
      ∑ m ∈ Finset.Ioc 0 (b - a + 1).toNat, h (a + (m : ℤ) - 1) := by
  refine Finset.sum_nbij (fun n ↦ (n - a + 1).toNat) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc]; omega
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at heq; omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Ioc] at hm
    refine ⟨a + (m : ℤ) - 1, ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_Icc]; omega
  · intro n hn
    rw [Finset.mem_Icc] at hn; congr 1; omega

private lemma exists_hasDerivAt_eq_fwd_diff {a b n : ℤ} {f f' : ℝ → ℝ}
    (ha : a ≤ n) (hb : n + 1 ≤ b)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x) :
    ∃ ξ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), f ((n : ℝ) + 1) - f (n : ℝ) = f' ξ := by
  have hsub : Set.Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Set.Icc (a : ℝ) (b : ℝ) :=
    Set.Icc_subset_Icc (Int.cast_le.mpr ha) (by exact_mod_cast hb)
  have hcont : ContinuousOn f (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun x hx ↦
    (hderiv x (hsub hx)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt f (f' x) x := fun x hx ↦
    hderiv x (hsub ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : (n : ℝ) < (n : ℝ) + 1)
    hcont hdiff
  rw [add_sub_cancel_left, div_one] at hslope
  exact ⟨ξ, hξ, hslope.symm⟩

private lemma exists_hasDerivAt_eq_second_diff {a b n : ℤ} {f f' f'' : ℝ → ℝ}
    (ha : a ≤ n) (hb : n + 2 ≤ b)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hderiv' : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' x) x) :
    ∃ c ∈ Set.Icc (a : ℝ) (b : ℝ),
      (f ((n : ℝ) + 2) - f ((n : ℝ) + 1)) - (f ((n : ℝ) + 1) - f (n : ℝ)) = f'' c := by
  have hsub_h : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      t ∈ Set.Icc (a : ℝ) (b : ℝ) ∧ t + 1 ∈ Set.Icc (a : ℝ) (b : ℝ) := fun t ht ↦ by
    have ha' : (a : ℝ) ≤ n := Int.cast_le.mpr ha
    have hb' : (n : ℝ) + 2 ≤ b := by exact_mod_cast hb
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hh_deriv : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt (fun x ↦ f (x + 1) - f x) (f' (t + 1) - f' t) t := fun t ht ↦ by
    obtain ⟨ht0, ht1⟩ := hsub_h t ht
    have hcomp : HasDerivAt (fun x ↦ f (x + 1)) (f' (t + 1)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hderiv (t + 1) ht1).comp t ((hasDerivAt_id t).add_const 1)
    exact hcomp.sub (hderiv t ht0)
  have hh_cont : ContinuousOn (fun x ↦ f (x + 1) - f x) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ f (x + 1) - f x)
    (fun t ↦ f' (t + 1) - f' t) (by linarith : (n : ℝ) < (n : ℝ) + 1) hh_cont
    (fun t ht ↦ hh_deriv t ⟨ht.1.le, ht.2.le⟩)
  rw [add_sub_cancel_left, div_one, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hslope1
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Icc (a : ℝ) (b : ℝ) := by
    have ha' : (a : ℝ) ≤ n := Int.cast_le.mpr ha
    have hb' : (n : ℝ) + 2 ≤ b := by exact_mod_cast hb
    exact Set.Icc_subset_Icc (by linarith [hξ.1]) (by linarith [hξ.2])
  have hf'_cont : ContinuousOn f' (Set.Icc ξ (ξ + 1)) := fun t ht ↦
    (hderiv' t (hξ_sub ht)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope2⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith : ξ < ξ + 1)
    hf'_cont (fun t ht ↦ hderiv' t (hξ_sub ⟨ht.1.le, ht.2.le⟩))
  rw [add_sub_cancel_left, div_one] at hslope2
  exact ⟨c, hξ_sub ⟨hc.1.le, hc.2.le⟩, by linarith⟩

private lemma const_sign_of_hasDerivAt_Icc {a b L U : ℝ} {g g' : ℝ → ℝ}
    (hL : 0 < L)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hbd : ∀ x ∈ Set.Icc a b, L ≤ |g' x| ∧ |g' x| ≤ U) :
    (∀ x ∈ Set.Icc a b, L ≤ g' x ∧ g' x ≤ U) ∨
      (∀ x ∈ Set.Icc a b, -U ≤ g' x ∧ g' x ≤ -L) := by
  have hne : ∀ x ∈ Set.Icc a b, g' x ≠ 0 := fun x hx hz ↦ by
    have hlo := (hbd x hx).1
    rw [hz, abs_zero] at hlo
    linarith
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc a b)
      (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hne with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hb := hbd x hx
    rw [abs_of_neg (hneg x hx)] at hb
    exact ⟨by linarith, by linarith⟩
  · refine Or.inl fun x hx ↦ ?_
    have hb := hbd x hx
    rwa [abs_of_pos (hpos x hx)] at hb

end Helpers

/-! ### First derivative test -/

section FirstDerivativeTest

/-- **First derivative test** (Graham--Kolesnik / Kusmin--Landau): if $f$ is differentiable on
$[a, b]$ with monotone or antitone derivative $f'$ satisfying $k + \lambda \le f'(x) \le
k + 1 - \lambda$ for some $k \in \mathbb{Z}$ and $\lambda \in (0, 1/2]$, then
$$\left|\sum_{n = a}^b e(f(n))\right| \le 1 + \frac{1}{\lambda}.$$ -/
theorem norm_sum_Icc_stdExp_le_first_deriv {a b k : ℤ} {f f' : ℝ → ℝ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam_half : lam ≤ 1 / 2)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Set.Icc (a : ℝ) (b : ℝ)) ∨
      AntitoneOn f' (Set.Icc (a : ℝ) (b : ℝ)))
    (hrange : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      (k : ℝ) + lam ≤ f' x ∧ f' x ≤ (k : ℝ) + 1 - lam) :
    ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖ ≤ 1 + 1 / lam := by
  by_cases hab : a ≤ b
  · set N : ℕ := (b - a + 1).toNat
    set φ : ℕ → ℝ := fun m ↦ f ((a + (m : ℤ) - 1 : ℤ) : ℝ)
    rw [sum_Icc_int_eq_sum_Ioc_nat hab (fun n ↦ stdExp (f n))]
    have hmvt : ∀ m ∈ Finset.Ico (0 + 1) N,
        ∃ ξ ∈ Set.Ioo ((a + (m : ℤ) - 1 : ℤ) : ℝ) (((a + (m : ℤ) - 1 : ℤ) : ℝ) + 1),
          ξ ∈ Set.Icc (a : ℝ) (b : ℝ) ∧ φ (m + 1) - φ m = f' ξ := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      set n : ℤ := a + (m : ℤ) - 1
      have ha_le : a ≤ n := by dsimp [n]; omega
      have hb_le : n + 1 ≤ b := by dsimp [n, N] at hm ⊢; omega
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_fwd_diff ha_le hb_le hderiv
      have hξ_mem : ξ ∈ Set.Icc (a : ℝ) (b : ℝ) :=
        ⟨(Int.cast_le.mpr ha_le).trans hξ.1.le,
          hξ.2.le.trans (by exact_mod_cast hb_le)⟩
      refine ⟨ξ, hξ, hξ_mem, ?_⟩
      have hstep : ((a + ((m + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by
        dsimp [n]; push_cast; ring
      simpa only [φ, hstep] using hξeq
    refine norm_sum_Ioc_stdExp_le_kusminLandau (M := 0) (N := N) (φ := φ) (k := k)
      hlam0 hlam_half ?_ ?_
    · intro m hm
      obtain ⟨ξ, _, hξ_mem, hξeq⟩ := hmvt m hm
      rw [hξeq]
      exact hrange ξ hξ_mem
    · have hξ_mono : ∀ m₁ ∈ Finset.Ico (0 + 1) N, ∀ m₂ ∈ Finset.Ico (0 + 1) N, m₁ < m₂ →
          ∃ ξ₁ ∈ Set.Icc (a : ℝ) (b : ℝ), ∃ ξ₂ ∈ Set.Icc (a : ℝ) (b : ℝ),
            ξ₁ ≤ ξ₂ ∧ φ (m₁ + 1) - φ m₁ = f' ξ₁ ∧ φ (m₂ + 1) - φ m₂ = f' ξ₂ :=
        fun m₁ hm₁ m₂ hm₂ hlt ↦ by
          obtain ⟨ξ₁, hξ₁, hξ₁_mem, heq₁⟩ := hmvt m₁ hm₁
          obtain ⟨ξ₂, hξ₂, hξ₂_mem, heq₂⟩ := hmvt m₂ hm₂
          have hmid : ((a + (m₁ : ℤ) - 1 : ℤ) : ℝ) + 1 ≤ ((a + (m₂ : ℤ) - 1 : ℤ) : ℝ) := by
            have : a + (m₁ : ℤ) - 1 + 1 ≤ a + (m₂ : ℤ) - 1 := by omega
            exact_mod_cast this
          exact ⟨ξ₁, hξ₁_mem, ξ₂, hξ₂_mem, by linarith [hξ₁.2, hξ₂.1], heq₁, heq₂⟩
      rcases hmono with hinc | hdec
      · refine Or.inl fun m₁ hm₁ m₂ hm₂ hle ↦ ?_
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · obtain ⟨ξ₁, h₁, ξ₂, h₂, hle', e₁, e₂⟩ := hξ_mono m₁ hm₁ m₂ hm₂ hlt
          rw [e₁, e₂]; exact hinc h₁ h₂ hle'
      · refine Or.inr fun m₁ hm₁ m₂ hm₂ hle ↦ ?_
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · obtain ⟨ξ₁, h₁, ξ₂, h₂, hle', e₁, e₂⟩ := hξ_mono m₁ hm₁ m₂ hm₂ hlt
          rw [e₁, e₂]; exact hdec h₁ h₂ hle'
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero]
    positivity

/-- **First derivative test (absolute-value form)**: if $f$ is differentiable on $[a, b]$ with
monotone or antitone derivative $f'$ satisfying $\lambda \le |f'(x)| \le 1 - \lambda$ for some
$\lambda \in (0, 1/2]$, then
$$\left|\sum_{n = a}^b e(f(n))\right| \le 1 + \frac{1}{\lambda}.$$
Constant sign of $f'$ on $[a, b]$ follows automatically from Darboux's theorem. -/
theorem norm_sum_Icc_stdExp_le_first_deriv_abs {a b : ℤ} {f f' : ℝ → ℝ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam_half : lam ≤ 1 / 2)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Set.Icc (a : ℝ) (b : ℝ)) ∨
      AntitoneOn f' (Set.Icc (a : ℝ) (b : ℝ)))
    (hrange : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), lam ≤ |f' x| ∧ |f' x| ≤ 1 - lam) :
    ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖ ≤ 1 + 1 / lam := by
  rcases const_sign_of_hasDerivAt_Icc hlam0 hderiv hrange with hpos | hneg
  · exact norm_sum_Icc_stdExp_le_first_deriv (k := 0) hlam0 hlam_half hderiv hmono
      fun x hx ↦ by simpa only [Int.cast_zero, zero_add] using hpos x hx
  · exact norm_sum_Icc_stdExp_le_first_deriv (k := -1) hlam0 hlam_half hderiv hmono
      fun x hx ↦ by
        obtain ⟨h1, h2⟩ := hneg x hx
        rw [Int.cast_neg, Int.cast_one]
        exact ⟨by linarith, by linarith⟩

end FirstDerivativeTest

/-! ### Second derivative test -/

section SecondDerivativeTest

private lemma second_diff_linear_bounds {N : ℕ} {Δ : ℕ → ℝ} {lam U : ℝ}
    (hstep : ∀ m ∈ Finset.Ico 1 (N - 1), lam ≤ Δ (m + 1) - Δ m ∧ Δ (m + 1) - Δ m ≤ U) :
    ∀ m₁ ∈ Finset.Ico 1 N, ∀ m₂ ∈ Finset.Ico 1 N, m₁ ≤ m₂ →
      Δ m₁ + ((m₂ - m₁ : ℕ) : ℝ) * lam ≤ Δ m₂ ∧
        Δ m₂ ≤ Δ m₁ + ((m₂ - m₁ : ℕ) : ℝ) * U := by
  have hdiff : ∀ (d m₁ : ℕ), 1 ≤ m₁ → m₁ + d < N →
      Δ m₁ + (d : ℝ) * lam ≤ Δ (m₁ + d) ∧ Δ (m₁ + d) ≤ Δ m₁ + (d : ℝ) * U := by
    intro d
    induction d with
    | zero => intro m₁ _ _; simp
    | succ r ih =>
      intro m₁ hm₁ hm₂
      obtain ⟨ih1, ih2⟩ := ih m₁ hm₁ (by omega)
      have hmem : m₁ + r ∈ Finset.Ico 1 (N - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      obtain ⟨hlo, hhi⟩ := hstep (m₁ + r) hmem
      rw [← Nat.add_assoc]
      push_cast
      exact ⟨by linarith, by linarith⟩
  intro m₁ hm₁ m₂ hm₂ hle
  rw [Finset.mem_Ico] at hm₁ hm₂
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa [Nat.add_sub_cancel_left] using hdiff d m₁ hm₁.1 hm₂.2

private lemma card_filter_near_int_le {N : ℕ} {Δ : ℕ → ℝ} {lam θ : ℝ} (k : ℤ)
    (hlam : 0 < lam) (hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam)
    (hpair : ∀ m₁ ∈ Finset.Ico 1 N, ∀ m₂ ∈ Finset.Ico 1 N, m₁ ≤ m₂ →
      Δ m₁ + ((m₂ - m₁ : ℕ) : ℝ) * lam ≤ Δ m₂) :
    (((Finset.Ico 1 N).filter (fun m ↦ (k : ℝ) - θ ≤ Δ m ∧ Δ m ≤ (k : ℝ) + θ)).card : ℝ) ≤
      1 / Real.sqrt lam + 1 := by
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have h2θ_lam : 2 * θ / lam ≤ 1 / Real.sqrt lam := by
    rw [div_le_div_iff₀ hlam hsqrt_pos, one_mul, show 2 * θ * Real.sqrt lam ≤ lam ↔
      2 * θ * Real.sqrt lam ≤ Real.sqrt lam * Real.sqrt lam by rw [Real.mul_self_sqrt hlam.le]]
    exact mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le
  set S := (Finset.Ico 1 N).filter (fun m ↦ (k : ℝ) - θ ≤ Δ m ∧ Δ m ≤ (k : ℝ) + θ)
  by_cases hne : S.Nonempty
  · set u := S.min' hne; set v := S.max' hne
    have hu_mem := Finset.min'_mem S hne; have hv_mem := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc u v := fun m hm ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩
    have hcard_le : (S.card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
      have huv : u ≤ v := Finset.min'_le S _ hv_mem
      have h1 : S.card ≤ v + 1 - u := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
      exact_mod_cast h1.trans_eq (by omega)
    have hu_f := Finset.mem_filter.mp hu_mem; have hv_f := Finset.mem_filter.mp hv_mem
    have hstep_uv := hpair u hu_f.1 v hv_f.1 (Finset.min'_le S _ hv_mem)
    have hdiv : ((v - u : ℕ) : ℝ) ≤ 2 * θ / lam :=
      (le_div_iff₀ hlam).mpr (by linarith [hu_f.2.1, hv_f.2.2])
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma norm_sum_filter_away_int_le {N : ℕ} {φ Δ : ℕ → ℝ} {θ : ℝ} (k : ℤ)
    (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2) (hΔ_def : ∀ m, Δ m = φ (m + 1) - φ m)
    (hmono_Δ : ∀ m₁ ∈ Finset.Ico 1 N, ∀ m₂ ∈ Finset.Ico 1 N, m₁ ≤ m₂ → Δ m₁ ≤ Δ m₂) :
    ‖∑ m ∈ (Finset.Ico 1 N).filter (fun m ↦ (k : ℝ) + θ < Δ m ∧ Δ m < (k : ℝ) + 1 - θ),
        stdExp (φ m)‖ ≤ 1 + 1 / θ := by
  set G := (Finset.Ico 1 N).filter (fun m ↦ (k : ℝ) + θ < Δ m ∧ Δ m < (k : ℝ) + 1 - θ)
  by_cases hne : G.Nonempty
  · set u₀ := G.min' hne; set v := G.max' hne
    have hu₀_mem := Finset.min'_mem G hne; have hv_mem := Finset.max'_mem G hne
    have hu₀_Ico : 1 ≤ u₀ ∧ u₀ < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_mem).1
    have hv_Ico : 1 ≤ v ∧ v < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_mem).1
    have hu₀_bd := (Finset.mem_filter.mp hu₀_mem).2; have hv_bd := (Finset.mem_filter.mp hv_mem).2
    have hG_eq : G = Finset.Ioc (u₀ - 1) v := by
      ext m
      refine ⟨fun hm ↦ Finset.mem_Ioc.mpr
        ⟨by have := Finset.min'_le G m hm; omega, Finset.le_max' G m hm⟩, fun hm ↦ ?_⟩
      rw [Finset.mem_Ioc] at hm
      have hm_Ico : m ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      exact Finset.mem_filter.mpr ⟨hm_Ico,
        lt_of_lt_of_le hu₀_bd.1 (hmono_Δ u₀ (Finset.mem_Ico.mpr hu₀_Ico) m hm_Ico (by omega)),
        lt_of_le_of_lt (hmono_Δ m hm_Ico v (Finset.mem_Ico.mpr hv_Ico) hm.2) hv_bd.2⟩
    rw [hG_eq]
    refine norm_sum_Ioc_stdExp_le_kusminLandau (M := u₀ - 1) (N := v) (k := k) hθ_pos hθ_half
      (fun m hm ↦ ?_) (Or.inl fun m₁ hm₁ m₂ hm₂ hle ↦ ?_)
    · rw [Finset.mem_Ico] at hm
      have hm_bd := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : m ∈ G)).2
      rw [← hΔ_def m]; exact ⟨hm_bd.1.le, hm_bd.2.le⟩
    · rw [Finset.mem_Ico] at hm₁ hm₂; rw [← hΔ_def m₁, ← hΔ_def m₂]
      exact hmono_Δ m₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        m₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity

private lemma partition_Ico_near_away_int {N : ℕ} {Δ : ℕ → ℝ} {θ : ℝ} {k₀ k₁ : ℤ}
    (hθ_pos : 0 < θ) (hθ_quarter : θ ≤ 1 / 4)
    (hk_range : ∀ m ∈ Finset.Ico 1 N, (k₀ : ℝ) ≤ Δ m ∧ Δ m ≤ (k₁ : ℝ)) :
    let Ks : Finset ℤ := Finset.Icc k₀ k₁
    let Bset : ℤ → Finset ℕ := fun k ↦
      (Finset.Ico 1 N).filter (fun m ↦ (k : ℝ) - θ ≤ Δ m ∧ Δ m ≤ (k : ℝ) + θ)
    let Gopen : ℤ → Finset ℕ := fun k ↦
      (Finset.Ico 1 N).filter (fun m ↦ (k : ℝ) + θ < Δ m ∧ Δ m < (k : ℝ) + 1 - θ)
    (Ks : Set ℤ).PairwiseDisjoint Bset ∧ (Ks : Set ℤ).PairwiseDisjoint Gopen ∧
      Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) ∧
      Finset.Ico 1 N = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
  intro Ks Bset Gopen
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    change Disjoint (Bset a) (Bset b); rw [Finset.disjoint_left]; intro m hma hmb
    simp only [Bset, Finset.mem_filter] at hma hmb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hma.2.2, hmb.2.1, hθ_quarter]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hma.2.1, hmb.2.2, hθ_quarter]
  · intro a _ b _ hab
    change Disjoint (Gopen a) (Gopen b); rw [Finset.disjoint_left]; intro m hma hmb
    simp only [Gopen, Finset.mem_filter] at hma hmb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hma.2.2, hmb.2.1, hθ_pos]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hma.2.1, hmb.2.2, hθ_pos]
  · rw [Finset.disjoint_biUnion_left]; intro k₁' _
    rw [Finset.disjoint_biUnion_right]; intro k₂' _
    rw [Finset.disjoint_left]; intro m hmB hmG
    simp only [Bset, Gopen, Finset.mem_filter] at hmB hmG
    rcases lt_or_ge k₁' (k₂' + 1) with hlt | hge
    · have : (k₁' : ℝ) ≤ (k₂' : ℝ) := by exact_mod_cast Int.le_of_lt_add_one hlt
      linarith [hmB.2.2, hmG.2.1]
    · have : (k₂' : ℝ) + 1 ≤ (k₁' : ℝ) := by exact_mod_cast hge
      linarith [hmB.2.1, hmG.2.2]
  · ext m
    simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter, Ks,
      Finset.mem_Icc]
    refine ⟨fun hm ↦ ?_, by rintro (⟨k, _, hm, _⟩ | ⟨k, _, hm, _⟩) <;> exact hm⟩
    obtain ⟨hlo, hhi⟩ := hk_range m hm; set r : ℤ := ⌊Δ m⌋
    have hr_le : (r : ℝ) ≤ Δ m := Int.floor_le (Δ m)
    have hr_gt : Δ m < (r : ℝ) + 1 := Int.lt_floor_add_one (Δ m)
    have hr_k₀ : k₀ ≤ r := by
      by_contra! hlt
      have : (r : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
      linarith
    have hr_k₁ : r ≤ k₁ := Int.floor_le_iff.mpr (by linarith)
    by_cases hleft : Δ m ≤ (r : ℝ) + θ
    · exact Or.inl ⟨r, ⟨hr_k₀, hr_k₁⟩, hm, ⟨by linarith, hleft⟩⟩
    · by_cases hright : (r : ℝ) + 1 - θ ≤ Δ m
      · have hr1_k₁ : r + 1 ≤ k₁ := by
          by_contra! hgt
          have : (r : ℝ) + 1 ≥ (k₁ : ℝ) + 1 := by exact_mod_cast hgt
          linarith [hθ_quarter]
        exact Or.inl ⟨r + 1, ⟨by omega, hr1_k₁⟩, hm,
          ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · exact Or.inr ⟨r, ⟨hr_k₀, hr_k₁⟩, hm, ⟨by linarith, by linarith⟩⟩

private lemma norm_sum_Ioc_stdExp_le_of_second_diff {N : ℕ} {φ Δ : ℕ → ℝ} {lam U : ℝ}
    (hN : 2 < N) (hlam : 0 < lam) (hU_lt : U < Real.sqrt lam)
    (hΔ_def : ∀ m, Δ m = φ (m + 1) - φ m)
    (hstep : ∀ m ∈ Finset.Ico 1 (N - 1), lam ≤ Δ (m + 1) - Δ m ∧ Δ (m + 1) - Δ m ≤ U) :
    ‖∑ m ∈ Finset.Ioc 0 N, stdExp (φ m)‖ ≤
      9 * ((N : ℝ) * U / Real.sqrt lam) + 28 / Real.sqrt lam := by
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  set θ : ℝ := min (1 / 4) (Real.sqrt lam / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_quarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_half : θ ≤ 1 / 2 := hθ_quarter.trans (by norm_num)
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam := by linarith [min_le_right (1 / 4) (Real.sqrt lam / 2)]
  have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam := by
    rcases le_total (1 / 4) (Real.sqrt lam / 2) with hle | hle
    · rw [show θ = 1 / 4 from min_eq_left hle]
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt lam by positivity]
    · rw [show θ = Real.sqrt lam / 2 from min_eq_right hle,
        show 1 / (Real.sqrt lam / 2) = 2 / Real.sqrt lam by field_simp [hsqrt_pos.ne']]; linarith
  have hpair := second_diff_linear_bounds hstep
  have hlam_le_U : lam ≤ U := by
    obtain ⟨h1, h2⟩ := hstep 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩); linarith
  have hsqrt_lt_one : Real.sqrt lam < 1 := by
    have hlt : Real.sqrt lam * Real.sqrt lam < 1 * Real.sqrt lam := by
      rw [Real.mul_self_sqrt hlam.le, one_mul]; exact hlam_le_U.trans_lt hU_lt
    exact lt_of_mul_lt_mul_right hlt hsqrt_pos.le
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam := (one_le_div hsqrt_pos).mpr hsqrt_lt_one.le
  set k₀ : ℤ := ⌊Δ 1⌋; set k₁ : ℤ := ⌊Δ (N - 1)⌋ + 1
  have h1_mem : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hN1_mem : N - 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hmono_Δ : ∀ m₁ ∈ Finset.Ico 1 N, ∀ m₂ ∈ Finset.Ico 1 N, m₁ ≤ m₂ → Δ m₁ ≤ Δ m₂ :=
    fun m₁ hm₁ m₂ hm₂ hle ↦ by
      have h := (hpair m₁ hm₁ m₂ hm₂ hle).1
      linarith [show (0 : ℝ) ≤ ((m₂ - m₁ : ℕ) : ℝ) * lam by positivity]
  have hk_range : ∀ m ∈ Finset.Ico 1 N, (k₀ : ℝ) ≤ Δ m ∧ Δ m ≤ (k₁ : ℝ) := fun m hm ↦
    ⟨(Int.floor_le (Δ 1)).trans (hmono_Δ 1 h1_mem m hm (Finset.mem_Ico.mp hm).1),
      (hmono_Δ m hm (N - 1) hN1_mem (by have := (Finset.mem_Ico.mp hm).2; omega)).trans
        (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (N - 1))])⟩
  have hk₀_le_k₁ : k₀ ≤ k₁ := by have h := hk_range 1 h1_mem; exact_mod_cast h.1.trans h.2
  have hk_span : ((k₁ - k₀ : ℤ) : ℝ) ≤ (N : ℝ) * U + 2 := by
    have hdiff := (hpair 1 h1_mem (N - 1) hN1_mem (by omega)).2
    have hlen : ((N - 1 - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N - 1 - 1 ≤ N by omega)
    have hk0_gt : Δ 1 - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
    have hk1_le : (k₁ : ℝ) ≤ Δ (N - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (N - 1))]
    push_cast; nlinarith [lt_of_lt_of_le hlam hlam_le_U]
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico 1 N).filter (fun m ↦ (k : ℝ) - θ ≤ Δ m ∧ Δ m ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico 1 N).filter (fun m ↦ (k : ℝ) + θ < Δ m ∧ Δ m < (k : ℝ) + 1 - θ)
  obtain ⟨hdisj_B, hdisj_G, hdisj_union, hpart⟩ :=
    partition_Ico_near_away_int hθ_pos hθ_quarter hk_range
  rw [show Finset.Ioc 0 N = insert N (Finset.Ico 1 N) by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), hpart, Finset.sum_union hdisj_union,
    Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
  have hB_norm : ‖∑ k ∈ Ks, ∑ m ∈ Bset k, stdExp (φ m)‖ ≤
      (Ks.card : ℝ) * (1 / Real.sqrt lam + 1) :=
    calc ‖∑ k ∈ Ks, ∑ m ∈ Bset k, stdExp (φ m)‖
        ≤ ∑ k ∈ Ks, ((Bset k).card : ℝ) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans_eq (by simp))
      _ ≤ ∑ _k ∈ Ks, (1 / Real.sqrt lam + 1) := Finset.sum_le_sum fun k _ ↦
          card_filter_near_int_le k hlam hθ_le_sqrt
            (fun m₁ h₁ m₂ h₂ hle ↦ (hpair m₁ h₁ m₂ h₂ hle).1)
      _ = (Ks.card : ℝ) * (1 / Real.sqrt lam + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_norm : ‖∑ k ∈ Ks, ∑ m ∈ Gopen k, stdExp (φ m)‖ ≤
      (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam) :=
    calc ‖∑ k ∈ Ks, ∑ m ∈ Gopen k, stdExp (φ m)‖
        ≤ ∑ _k ∈ Ks, (5 + 2 / Real.sqrt lam) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦
            (norm_sum_filter_away_int_le k hθ_pos hθ_half hΔ_def hmono_Δ).trans (by linarith))
      _ = (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKs_card : (Ks.card : ℝ) ≤ (N : ℝ) * U + 3 := by
    have hcard_eq : (Ks.card : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc k₀ k₁]
      have hcastR : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega)
      rw [hcastR]; push_cast; ring
    linarith
  have hfactor_le : 6 + 3 / Real.sqrt lam ≤ 9 / Real.sqrt lam := by
    have : 6 ≤ 6 / Real.sqrt lam := by
      rw [show 6 / Real.sqrt lam = 6 * (1 / Real.sqrt lam) by ring]
      exact le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt
    linarith [show 6 / Real.sqrt lam + 3 / Real.sqrt lam = 9 / Real.sqrt lam by ring]
  have htri1 := norm_add_le (stdExp (φ N))
    ((∑ k ∈ Ks, ∑ m ∈ Bset k, stdExp (φ m)) + ∑ k ∈ Ks, ∑ m ∈ Gopen k, stdExp (φ m))
  have htri2 := norm_add_le (∑ k ∈ Ks, ∑ m ∈ Bset k, stdExp (φ m))
    (∑ k ∈ Ks, ∑ m ∈ Gopen k, stdExp (φ m))
  rw [norm_stdExp] at htri1
  have hsum_BG : ‖stdExp (φ N) + ((∑ k ∈ Ks, ∑ m ∈ Bset k, stdExp (φ m)) +
        ∑ k ∈ Ks, ∑ m ∈ Gopen k, stdExp (φ m))‖ ≤
      1 + (Ks.card : ℝ) * (9 / Real.sqrt lam) := by
    have h1 : (Ks.card : ℝ) * (1 / Real.sqrt lam + 1) + (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam) =
        (Ks.card : ℝ) * (6 + 3 / Real.sqrt lam) := by ring
    have h2 := mul_le_mul_of_nonneg_left hfactor_le (Nat.cast_nonneg Ks.card)
    linarith
  have h2 : (Ks.card : ℝ) * (9 / Real.sqrt lam) ≤
      9 * ((N : ℝ) * U / Real.sqrt lam) + 27 / Real.sqrt lam := by
    have hm := mul_le_mul_of_nonneg_right hKs_card (by positivity : 0 ≤ 9 / Real.sqrt lam)
    linarith [show ((N : ℝ) * U + 3) * (9 / Real.sqrt lam) =
      9 * ((N : ℝ) * U / Real.sqrt lam) + 27 / Real.sqrt lam by ring]
  linarith [hone_le_inv_sqrt,
    show 1 / Real.sqrt lam + 27 / Real.sqrt lam = 28 / Real.sqrt lam by ring]

private lemma norm_sum_Icc_stdExp_le_second_deriv_pos {a b : ℤ} {f f' f'' : ℝ → ℝ} {lam U : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hderiv' : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), lam ≤ f'' x ∧ f'' x ≤ U) :
    ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖ ≤
      9 * (((b : ℝ) - a + 1) * U / Real.sqrt lam) + 28 / Real.sqrt lam := by
  have hlam_le_U : lam ≤ U := by
    obtain ⟨h1, h2⟩ := hf'' a ⟨le_rfl, Int.cast_le.mpr hab⟩
    linarith
  have hU_pos : 0 < U := hlam.trans_le hlam_le_U
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  set N : ℕ := (b - a + 1).toNat
  have hN_cast : (N : ℝ) = (b : ℝ) - a + 1 := by
    have h1 : ((N : ℤ) : ℝ) = ((b - a + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (a := b - a + 1) (by omega)
    push_cast at h1 ⊢
    exact h1
  have hcard : ((Finset.Icc a b).card : ℝ) = (N : ℝ) := by
    rw [Int.card_Icc]
    have : b + 1 - a = b - a + 1 := by omega
    rw [this]
  by_cases hU_big : Real.sqrt lam ≤ U
  · have hratio : 1 ≤ U / Real.sqrt lam := (one_le_div hsqrt_pos).mpr hU_big
    have htriv : ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖ ≤ ((b : ℝ) - a + 1) * U / Real.sqrt lam :=
      calc ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖
          ≤ ((Finset.Icc a b).card : ℝ) := (norm_sum_le _ _).trans_eq (by simp)
        _ = (N : ℝ) := hcard
        _ ≤ (N : ℝ) * (U / Real.sqrt lam) := le_mul_of_one_le_right (Nat.cast_nonneg N) hratio
        _ = ((b : ℝ) - a + 1) * U / Real.sqrt lam := by rw [hN_cast, mul_div_assoc]
    have hnn1 : 0 ≤ ((b : ℝ) - a + 1) * U / Real.sqrt lam := by
      rw [← hN_cast]; positivity
    have hnn2 : 0 ≤ 28 / Real.sqrt lam := by positivity
    linarith
  push Not at hU_big
  by_cases hN_small : N ≤ 2
  · have hsqrt_lt_one : Real.sqrt lam < 1 := by
      have hlt : Real.sqrt lam * Real.sqrt lam < 1 * Real.sqrt lam := by
        rw [Real.mul_self_sqrt hlam.le, one_mul]
        exact hlam_le_U.trans_lt hU_big
      exact lt_of_mul_lt_mul_right hlt hsqrt_pos.le
    have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam := (one_le_div hsqrt_pos).mpr hsqrt_lt_one.le
    have htriv : ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖ ≤ 2 :=
      calc ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖
          ≤ ((Finset.Icc a b).card : ℝ) := (norm_sum_le _ _).trans_eq (by simp)
        _ = (N : ℝ) := hcard
        _ ≤ 2 := by exact_mod_cast hN_small
    have hnn1 : 0 ≤ ((b : ℝ) - a + 1) * U / Real.sqrt lam := by
      rw [← hN_cast]; positivity
    linarith [show (2 : ℝ) ≤ 28 / Real.sqrt lam by
      rw [show 28 / Real.sqrt lam = 28 * (1 / Real.sqrt lam) by ring]; linarith]
  push Not at hN_small
  rw [sum_Icc_int_eq_sum_Ioc_nat hab (fun n ↦ stdExp (f n)), ← hN_cast]
  set φ : ℕ → ℝ := fun m ↦ f ((a + (m : ℤ) - 1 : ℤ) : ℝ)
  set Δ : ℕ → ℝ := fun m ↦ φ (m + 1) - φ m
  refine norm_sum_Ioc_stdExp_le_of_second_diff hN_small hlam hU_big (fun _ ↦ rfl) fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  set n : ℤ := a + (m : ℤ) - 1
  have ha_le : a ≤ n := by dsimp [n]; omega
  have hb_le : n + 2 ≤ b := by dsimp [n, N] at hm ⊢; omega
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_second_diff ha_le hb_le hderiv hderiv'
  have hΔ_eq : Δ (m + 1) - Δ m = f'' c := by
    have h1 : ((a + ((m + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by
      dsimp [n]; push_cast; ring
    have h2 : ((a + ((m + 1 + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) + 2 := by
      dsimp [n]; push_cast; ring
    simpa only [Δ, φ, h1, h2] using hceq
  rw [hΔ_eq]
  exact hf'' c hc

/-- **Second derivative test** (van der Corput / Graham--Kolesnik): if $a \le b$ and $f$ is twice
differentiable on $[a, b]$ with $f''(x) \in [\lambda, U]$ throughout $[a, b]$ (or
$f''(x) \in [-U, -\lambda]$ throughout $[a, b]$) for $\lambda > 0$, then
$$\left|\sum_{n = a}^b e(f(n))\right| \le
  9\,\frac{(b - a + 1)\,U}{\sqrt{\lambda}} + \frac{28}{\sqrt{\lambda}}.$$ -/
theorem norm_sum_Icc_stdExp_le_second_deriv {a b : ℤ} {f f' f'' : ℝ → ℝ} {lam U : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hderiv' : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : (∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), lam ≤ f'' x ∧ f'' x ≤ U) ∨
      (∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), -U ≤ f'' x ∧ f'' x ≤ -lam)) :
    ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖ ≤
      9 * (((b : ℝ) - a + 1) * U / Real.sqrt lam) + 28 / Real.sqrt lam := by
  rcases hf'' with hpos | hneg
  · exact norm_sum_Icc_stdExp_le_second_deriv_pos hab hlam hderiv hderiv' hpos
  · rw [show ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖ = ‖∑ n ∈ Finset.Icc a b, stdExp (-f n)‖ by
      rw [← norm_star, star_sum]
      congr 1
      exact Finset.sum_congr rfl fun n _ ↦ star_stdExp (f n)]
    exact norm_sum_Icc_stdExp_le_second_deriv_pos hab hlam
      (fun x hx ↦ (hderiv x hx).neg) (fun x hx ↦ (hderiv' x hx).neg)
      (fun x hx ↦ by obtain ⟨h1, h2⟩ := hneg x hx; exact ⟨by linarith, by linarith⟩)

/-- **Second derivative test (absolute-value form)**: if $a \le b$ and $f$ is twice differentiable
on $[a, b]$ with $\lambda \le |f''(x)| \le U$ for all $x \in [a, b]$ ($\lambda > 0$), then
$$\left|\sum_{n = a}^b e(f(n))\right| \le
  9\,\frac{(b - a + 1)\,U}{\sqrt{\lambda}} + \frac{28}{\sqrt{\lambda}}.$$
Constant sign of $f''$ on $[a, b]$ follows automatically from Darboux's theorem. -/
theorem norm_sum_Icc_stdExp_le_second_deriv_abs {a b : ℤ} {f f' f'' : ℝ → ℝ} {lam U : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hderiv' : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), lam ≤ |f'' x| ∧ |f'' x| ≤ U) :
    ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖ ≤
      9 * (((b : ℝ) - a + 1) * U / Real.sqrt lam) + 28 / Real.sqrt lam :=
  norm_sum_Icc_stdExp_le_second_deriv hab hlam hderiv hderiv'
    (const_sign_of_hasDerivAt_Icc hlam hderiv' hf'')

/-- **Second derivative test (ratio form)**: if $a \le b$ and $f$ is twice differentiable on
$[a, b]$ with $\lambda \le |f''(x)| \le K \lambda$ for all $x \in [a, b]$ ($\lambda > 0$), then
$$\left|\sum_{n = a}^b e(f(n))\right| \le
  9 K \sqrt{\lambda}\,(b - a + 1) + \frac{28}{\sqrt{\lambda}}.$$ -/
theorem norm_sum_Icc_stdExp_le_second_deriv_ratio {a b : ℤ} {f f' f'' : ℝ → ℝ} {lam K : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hderiv' : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), lam ≤ |f'' x| ∧ |f'' x| ≤ K * lam) :
    ‖∑ n ∈ Finset.Icc a b, stdExp (f n)‖ ≤
      9 * K * Real.sqrt lam * ((b : ℝ) - a + 1) + 28 / Real.sqrt lam := by
  have h := norm_sum_Icc_stdExp_le_second_deriv_abs hab hlam hderiv hderiv' hf''
  have hsq : lam / Real.sqrt lam = Real.sqrt lam := Real.div_sqrt
  have heq : 9 * (((b : ℝ) - a + 1) * (K * lam) / Real.sqrt lam) =
      9 * K * Real.sqrt lam * ((b : ℝ) - a + 1) := by
    calc 9 * (((b : ℝ) - a + 1) * (K * lam) / Real.sqrt lam)
        = 9 * K * (lam / Real.sqrt lam) * ((b : ℝ) - a + 1) := by ring
      _ = 9 * K * Real.sqrt lam * ((b : ℝ) - a + 1) := by rw [hsq]
  linarith

end SecondDerivativeTest

/-! ### Discrete $V^1$ norm and summation by parts -/

section DiscreteV1

private lemma int_sum_Ico_sub_real (w : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (w (n + 1) - w n) = w b - w a := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ w (a + k)) (b - a).toNat
  have hba : a + ((b - a).toNat : ℤ) = b := by omega
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc, hba] using htel

/-- Discrete $V^1$ norm of a real weight sequence $w : \mathbb{Z} \to \mathbb{R}$ on $[a, b]$,
defined by $|w(b)| + \sum_{n = a}^{b - 1} |w(n + 1) - w(n)|$ for $a \le b$ and $0$ for $b < a$. -/
noncomputable def discreteV1Norm (w : ℤ → ℝ) (a b : ℤ) : ℝ :=
  if a ≤ b then |w b| + ∑ n ∈ Finset.Ico a b, |w (n + 1) - w n| else 0

/-- Definitional equality for `CircleMethod.discreteV1Norm`. -/
theorem discreteV1Norm_def (w : ℤ → ℝ) (a b : ℤ) :
    discreteV1Norm w a b =
      if a ≤ b then |w b| + ∑ n ∈ Finset.Ico a b, |w (n + 1) - w n| else 0 := by rfl

/-- Evaluation of `CircleMethod.discreteV1Norm` on a nonempty interval $a \le b$. -/
theorem discreteV1Norm_of_le (w : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    discreteV1Norm w a b = |w b| + ∑ n ∈ Finset.Ico a b, |w (n + 1) - w n| := by
  simp [discreteV1Norm_def, hab]

/-- Evaluation of `CircleMethod.discreteV1Norm` on an empty interval $b < a$. -/
@[simp]
theorem discreteV1Norm_of_lt (w : ℤ → ℝ) {a b : ℤ} (hba : b < a) :
    discreteV1Norm w a b = 0 := by
  simp [discreteV1Norm_def, not_le.mpr hba]

/-- Evaluation of `CircleMethod.discreteV1Norm` on a singleton interval $[a, a]$. -/
@[simp, grind =]
theorem discreteV1Norm_self (w : ℤ → ℝ) (a : ℤ) :
    discreteV1Norm w a a = |w a| := by
  rw [discreteV1Norm_of_le w le_rfl, Finset.Ico_self, Finset.sum_empty, add_zero]

/-- The discrete $V^1$ norm of the zero weight vanishes. -/
@[simp, grind =]
theorem discreteV1Norm_zero (a b : ℤ) :
    discreteV1Norm (fun _ ↦ 0) a b = 0 := by
  by_cases hab : a ≤ b
  · simp [discreteV1Norm_of_le _ hab]
  · simp [discreteV1Norm_of_lt _ (lt_of_not_ge hab)]

/-- Negating the weight preserves the discrete $V^1$ norm. -/
@[simp]
theorem discreteV1Norm_neg (w : ℤ → ℝ) (a b : ℤ) :
    discreteV1Norm (fun n ↦ -w n) a b = discreteV1Norm w a b := by
  by_cases hab : a ≤ b
  · rw [discreteV1Norm_of_le _ hab, discreteV1Norm_of_le _ hab, abs_neg]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show -w (n + 1) - -w n = -(w (n + 1) - w n) by ring, abs_neg]
  · rw [discreteV1Norm_of_lt _ (lt_of_not_ge hab), discreteV1Norm_of_lt _ (lt_of_not_ge hab)]

/-- Positive homogeneity of `CircleMethod.discreteV1Norm`: scaling $w$ by $c \in \mathbb{R}$
multiplies the discrete $V^1$ norm by $|c|$. -/
theorem discreteV1Norm_const_mul (c : ℝ) (w : ℤ → ℝ) (a b : ℤ) :
    discreteV1Norm (fun n ↦ c * w n) a b = |c| * discreteV1Norm w a b := by
  by_cases hab : a ≤ b
  · rw [discreteV1Norm_of_le _ hab, discreteV1Norm_of_le _ hab, mul_add, abs_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← mul_sub, abs_mul]
  · rw [discreteV1Norm_of_lt _ (lt_of_not_ge hab), discreteV1Norm_of_lt _ (lt_of_not_ge hab),
      mul_zero]

/-- Triangle inequality for `CircleMethod.discreteV1Norm`. -/
theorem discreteV1Norm_add_le (w₁ w₂ : ℤ → ℝ) (a b : ℤ) :
    discreteV1Norm (fun n ↦ w₁ n + w₂ n) a b ≤
      discreteV1Norm w₁ a b + discreteV1Norm w₂ a b := by
  by_cases hab : a ≤ b
  · rw [discreteV1Norm_of_le _ hab, discreteV1Norm_of_le _ hab, discreteV1Norm_of_le _ hab]
    have hsum : ∑ n ∈ Finset.Ico a b, |(w₁ (n + 1) + w₂ (n + 1)) - (w₁ n + w₂ n)| ≤
        (∑ n ∈ Finset.Ico a b, |w₁ (n + 1) - w₁ n|) +
          ∑ n ∈ Finset.Ico a b, |w₂ (n + 1) - w₂ n| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [show (w₁ (n + 1) + w₂ (n + 1)) - (w₁ n + w₂ n) =
        (w₁ (n + 1) - w₁ n) + (w₂ (n + 1) - w₂ n) by ring]
      exact abs_add_le _ _
    linarith [abs_add_le (w₁ b) (w₂ b)]
  · rw [discreteV1Norm_of_lt _ (lt_of_not_ge hab), discreteV1Norm_of_lt _ (lt_of_not_ge hab),
      discreteV1Norm_of_lt _ (lt_of_not_ge hab), add_zero]

/-- Nonnegativity of `CircleMethod.discreteV1Norm`. -/
theorem discreteV1Norm_nonneg (w : ℤ → ℝ) (a b : ℤ) : 0 ≤ discreteV1Norm w a b := by
  by_cases hab : a ≤ b
  · rw [discreteV1Norm_of_le w hab]
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · rw [discreteV1Norm_of_lt w (lt_of_not_ge hab)]

/-- The discrete $V^1$ norm dominates the supremum norm on $[a, b]$:
$|w(n)| \le \|w\|_{V^1([a, b])}$ for every $n \in [a, b]$. -/
theorem abs_le_discreteV1Norm {w : ℤ → ℝ} {a b n : ℤ} (hn : n ∈ Finset.Icc a b) :
    |w n| ≤ discreteV1Norm w a b := by
  rw [Finset.mem_Icc] at hn
  rw [discreteV1Norm_of_le w (hn.1.trans hn.2)]
  have htel : w n = w b - ∑ k ∈ Finset.Ico n b, (w (k + 1) - w k) := by
    rw [int_sum_Ico_sub_real w hn.2]; ring
  calc |w n|
      = |w b - ∑ k ∈ Finset.Ico n b, (w (k + 1) - w k)| := by rw [htel]
    _ ≤ |w b| + |∑ k ∈ Finset.Ico n b, (w (k + 1) - w k)| := abs_sub _ _
    _ ≤ |w b| + ∑ k ∈ Finset.Ico n b, |w (k + 1) - w k| := by
        linarith [Finset.abs_sum_le_sum_abs (fun k ↦ w (k + 1) - w k) (Finset.Ico n b)]
    _ ≤ |w b| + ∑ k ∈ Finset.Ico a b, |w (k + 1) - w k| := by
        have hsub : ∑ k ∈ Finset.Ico n b, |w (k + 1) - w k| ≤
            ∑ k ∈ Finset.Ico a b, |w (k + 1) - w k| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hn.1)
            fun _ _ _ ↦ abs_nonneg _
        linarith

/-- Exact formula for `CircleMethod.discreteV1Norm` on a monotone weight over $[a, b]$ ($a \le b$):
$\|w\|_{V^1([a, b])} = |w(b)| + w(b) - w(a)$. -/
theorem discreteV1Norm_of_monotoneOn {w : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hw : MonotoneOn w (Set.Icc a b)) :
    discreteV1Norm w a b = |w b| + (w b - w a) := by
  rw [discreteV1Norm_of_le w hab, ← int_sum_Ico_sub_real w hab]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Ico] at hn
  exact abs_of_nonneg (sub_nonneg.mpr (hw ⟨hn.1, hn.2.le⟩ ⟨by omega, by omega⟩ (by omega)))

/-- Uniform $V^1$ bound for a monotone weight on $[a, b]$ bounded in modulus by $M \ge 0$:
$\|w\|_{V^1([a, b])} \le 3 M$. -/
theorem discreteV1Norm_le_of_monotoneOn {w : ℤ → ℝ} {a b : ℤ} {M : ℝ} (hM : 0 ≤ M)
    (hw : MonotoneOn w (Set.Icc a b)) (hbd : ∀ n ∈ Finset.Icc a b, |w n| ≤ M) :
    discreteV1Norm w a b ≤ 3 * M := by
  by_cases hab : a ≤ b
  · rw [discreteV1Norm_of_monotoneOn hab hw]
    have ha := hbd a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hb := hbd b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    linarith [le_abs_self (w b), neg_le_abs (w a)]
  · rw [discreteV1Norm_of_lt w (lt_of_not_ge hab)]
    linarith

/-- Exact formula for `CircleMethod.discreteV1Norm` on an antitone weight over $[a, b]$ ($a \le b$):
$\|w\|_{V^1([a, b])} = |w(b)| + w(a) - w(b)$. -/
theorem discreteV1Norm_of_antitoneOn {w : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hw : AntitoneOn w (Set.Icc a b)) :
    discreteV1Norm w a b = |w b| + (w a - w b) := by
  rw [discreteV1Norm_of_le w hab,
    show w a - w b = -(w b - w a) by ring, ← int_sum_Ico_sub_real w hab, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Ico] at hn
  rw [abs_of_nonpos (sub_nonpos.mpr (hw ⟨hn.1, hn.2.le⟩ ⟨by omega, by omega⟩ (by omega)))]

/-- Uniform $V^1$ bound for an antitone weight on $[a, b]$ bounded in modulus by $M \ge 0$:
$\|w\|_{V^1([a, b])} \le 3 M$. -/
theorem discreteV1Norm_le_of_antitoneOn {w : ℤ → ℝ} {a b : ℤ} {M : ℝ} (hM : 0 ≤ M)
    (hw : AntitoneOn w (Set.Icc a b)) (hbd : ∀ n ∈ Finset.Icc a b, |w n| ≤ M) :
    discreteV1Norm w a b ≤ 3 * M := by
  by_cases hab : a ≤ b
  · rw [discreteV1Norm_of_antitoneOn hab hw]
    have ha := hbd a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hb := hbd b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    linarith [le_abs_self (w a), neg_le_abs (w b)]
  · rw [discreteV1Norm_of_lt w (lt_of_not_ge hab)]
    linarith

/-- Exact interval-splitting identity for `CircleMethod.discreteV1Norm`: for $a \le c \le b$,
$\|w\|_{V^1([a, b])} + |w(c)| = \|w\|_{V^1([a, c])} + \|w\|_{V^1([c, b])}$. -/
theorem discreteV1Norm_split_eq (w : ℤ → ℝ) {a c b : ℤ} (hac : a ≤ c) (hcb : c ≤ b) :
    discreteV1Norm w a b + |w c| = discreteV1Norm w a c + discreteV1Norm w c b := by
  have hunion : Finset.Ico a b = Finset.Ico a c ∪ Finset.Ico c b := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico a c) (Finset.Ico c b) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2
    rw [Finset.mem_Ico] at hn1 hn2; omega
  rw [discreteV1Norm_of_le w (hac.trans hcb), discreteV1Norm_of_le w hac,
    discreteV1Norm_of_le w hcb, hunion, Finset.sum_union hdisj]
  ring

/-- Subadditivity of `CircleMethod.discreteV1Norm` under interval splitting: for $a \le c \le b$,
$\|w\|_{V^1([a, b])} \le \|w\|_{V^1([a, c])} + \|w\|_{V^1([c, b])}$. -/
theorem discreteV1Norm_split (w : ℤ → ℝ) {a c b : ℤ} (hac : a ≤ c) (hcb : c ≤ b) :
    discreteV1Norm w a b ≤ discreteV1Norm w a c + discreteV1Norm w c b := by
  linarith [discreteV1Norm_split_eq w hac hcb, abs_nonneg (w c)]

/-- **Complex-weight discrete summation by parts**: for $a \le b$, if every prefix sum
$\left|\sum_{x = a}^n g(x)\right|$ ($a \le n \le b$) is bounded by $B$, then for any complex
weights $w : \mathbb{Z} \to \mathbb{C}$,
$$\left|\sum_{x = a}^b w(x)\,g(x)\right| \le
  \left(|w(b)| + \sum_{n = a}^{b - 1} |w(n + 1) - w(n)|\right) B.$$ -/
theorem norm_sum_Icc_mul_le_variation {a b : ℤ} {w g : ℤ → ℂ} {B : ℝ} (hab : a ≤ b)
    (hB : ∀ n ∈ Finset.Icc a b, ‖∑ x ∈ Finset.Icc a n, g x‖ ≤ B) :
    ‖∑ x ∈ Finset.Icc a b, w x * g x‖ ≤
      (‖w b‖ + ∑ n ∈ Finset.Ico a b, ‖w (n + 1) - w n‖) * B := by
  have hIcc_eq : ∀ n : ℤ, Finset.Icc a n = Finset.Ico a (n + 1) := fun n ↦ by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hbyparts := Int.sum_Ico_by_parts w g (by omega : a < b + 1)
  simp only [smul_eq_mul, add_sub_cancel_right] at hbyparts
  rw [hIcc_eq b, hbyparts]
  have htop : ‖w b * ∑ x ∈ Finset.Ico a (b + 1), g x‖ ≤ ‖w b‖ * B := by
    rw [norm_mul, ← hIcc_eq b]
    exact mul_le_mul_of_nonneg_left (hB b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)) (norm_nonneg _)
  have hdiff : ‖∑ n ∈ Finset.Ico a b, (w (n + 1) - w n) * ∑ x ∈ Finset.Ico a (n + 1), g x‖ ≤
      (∑ n ∈ Finset.Ico a b, ‖w (n + 1) - w n‖) * B := by
    calc ‖∑ n ∈ Finset.Ico a b, (w (n + 1) - w n) * ∑ x ∈ Finset.Ico a (n + 1), g x‖
        ≤ ∑ n ∈ Finset.Ico a b, ‖(w (n + 1) - w n) * ∑ x ∈ Finset.Ico a (n + 1), g x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico a b, ‖w (n + 1) - w n‖ * B := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [norm_mul, ← hIcc_eq n]
          have hn' := Finset.mem_Ico.mp hn
          exact mul_le_mul_of_nonneg_left
            (hB n (Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.le⟩)) (norm_nonneg _)
      _ = (∑ n ∈ Finset.Ico a b, ‖w (n + 1) - w n‖) * B := (Finset.sum_mul _ _ _).symm
  calc ‖w b * (∑ x ∈ Finset.Ico a (b + 1), g x) -
          ∑ n ∈ Finset.Ico a b, (w (n + 1) - w n) * (∑ x ∈ Finset.Ico a (n + 1), g x)‖
      ≤ ‖w b * ∑ x ∈ Finset.Ico a (b + 1), g x‖ +
          ‖∑ n ∈ Finset.Ico a b, (w (n + 1) - w n) * ∑ x ∈ Finset.Ico a (n + 1), g x‖ :=
        norm_sub_le _ _
    _ ≤ ‖w b‖ * B + (∑ n ∈ Finset.Ico a b, ‖w (n + 1) - w n‖) * B := add_le_add htop hdiff
    _ = (‖w b‖ + ∑ n ∈ Finset.Ico a b, ‖w (n + 1) - w n‖) * B := by ring

/-- **Discrete $V^1$ summation by parts**: if every prefix sum $\left|\sum_{x = a}^n g(x)\right|$
for $n \in [a, b]$ is bounded by $B$, then for any real weight $w : \mathbb{Z} \to \mathbb{R}$,
$$\left|\sum_{x = a}^b w(x)\,g(x)\right| \le \|w\|_{V^1([a, b])}\,B.$$ -/
theorem norm_sum_Icc_mul_le_discreteV1Norm {a b : ℤ} {w : ℤ → ℝ} {g : ℤ → ℂ} {B : ℝ}
    (hB : ∀ n ∈ Finset.Icc a b, ‖∑ x ∈ Finset.Icc a n, g x‖ ≤ B) :
    ‖∑ x ∈ Finset.Icc a b, (w x : ℂ) * g x‖ ≤ discreteV1Norm w a b * B := by
  by_cases hab : a ≤ b
  · have h := norm_sum_Icc_mul_le_variation (w := fun x ↦ (w x : ℂ)) hab hB
    rw [discreteV1Norm_of_le w hab]
    have hnorm : ‖(w b : ℂ)‖ + ∑ n ∈ Finset.Ico a b, ‖(w (n + 1) : ℂ) - (w n : ℂ)‖ =
        |w b| + ∑ n ∈ Finset.Ico a b, |w (n + 1) - w n| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rwa [hnorm] at h
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero,
      discreteV1Norm_of_lt w (lt_of_not_ge hab), zero_mul]

/-- **Discrete $V^1$ summation by parts (supremum form)**: for $a \le b$, any real weight
$w : \mathbb{Z} \to \mathbb{R}$, and any complex sequence $g : \mathbb{Z} \to \mathbb{C}$,
$$\left|\sum_{x = a}^b w(x)\,g(x)\right| \le
  \|w\|_{V^1([a, b])} \max_{a \le n \le b} \left|\sum_{x = a}^n g(x)\right|.$$ -/
theorem norm_sum_Icc_mul_le_discreteV1Norm_sup {a b : ℤ} (hab : a ≤ b)
    (w : ℤ → ℝ) (g : ℤ → ℂ) :
    ‖∑ x ∈ Finset.Icc a b, (w x : ℂ) * g x‖ ≤
      discreteV1Norm w a b *
        (Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr hab)
          (fun n ↦ ‖∑ x ∈ Finset.Icc a n, g x‖) :=
  norm_sum_Icc_mul_le_discreteV1Norm fun _ hn ↦
    Finset.le_sup' (fun m ↦ ‖∑ x ∈ Finset.Icc a m, g x‖) hn

/-- **Weighted first derivative test**: combining `CircleMethod.norm_sum_Icc_mul_le_discreteV1Norm`
with `CircleMethod.norm_sum_Icc_stdExp_le_first_deriv`, for any real weight $w$,
$$\left|\sum_{n = a}^b w(n)\,e(f(n))\right| \le
  \|w\|_{V^1([a, b])}\left(1 + \frac{1}{\lambda}\right).$$ -/
theorem norm_sum_Icc_mul_stdExp_le_first_deriv {a b k : ℤ} {w : ℤ → ℝ} {f f' : ℝ → ℝ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam_half : lam ≤ 1 / 2)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Set.Icc (a : ℝ) (b : ℝ)) ∨
      AntitoneOn f' (Set.Icc (a : ℝ) (b : ℝ)))
    (hrange : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      (k : ℝ) + lam ≤ f' x ∧ f' x ≤ (k : ℝ) + 1 - lam) :
    ‖∑ n ∈ Finset.Icc a b, (w n : ℂ) * stdExp (f n)‖ ≤
      discreteV1Norm w a b * (1 + 1 / lam) := by
  refine norm_sum_Icc_mul_le_discreteV1Norm fun n hn ↦ ?_
  have hsub : Set.Icc (a : ℝ) (n : ℝ) ⊆ Set.Icc (a : ℝ) (b : ℝ) :=
    Set.Icc_subset_Icc_right (Int.cast_le.mpr (Finset.mem_Icc.mp hn).2)
  exact norm_sum_Icc_stdExp_le_first_deriv hlam0 hlam_half (fun x hx ↦ hderiv x (hsub hx))
    (hmono.imp (fun h ↦ h.mono hsub) (fun h ↦ h.mono hsub)) (fun x hx ↦ hrange x (hsub hx))

/-- **Weighted second derivative test**: combining `CircleMethod.norm_sum_Icc_mul_le_discreteV1Norm`
with `CircleMethod.norm_sum_Icc_stdExp_le_second_deriv`, for $a \le b$ and any real weight $w$,
$$\left|\sum_{n = a}^b w(n)\,e(f(n))\right| \le
  \|w\|_{V^1([a, b])}\left(9\,\frac{(b - a + 1)\,U}{\sqrt{\lambda}}
    + \frac{28}{\sqrt{\lambda}}\right).$$ -/
theorem norm_sum_Icc_mul_stdExp_le_second_deriv {a b : ℤ} {w : ℤ → ℝ} {f f' f'' : ℝ → ℝ}
    {lam U : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hderiv' : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : (∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), lam ≤ f'' x ∧ f'' x ≤ U) ∨
      (∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), -U ≤ f'' x ∧ f'' x ≤ -lam)) :
    ‖∑ n ∈ Finset.Icc a b, (w n : ℂ) * stdExp (f n)‖ ≤
      discreteV1Norm w a b *
        (9 * (((b : ℝ) - a + 1) * U / Real.sqrt lam) + 28 / Real.sqrt lam) := by
  have hU_pos : 0 < U := by
    rcases hf'' with h | h <;> linarith [h a ⟨le_rfl, Int.cast_le.mpr hab⟩]
  refine norm_sum_Icc_mul_le_discreteV1Norm fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hsub : Set.Icc (a : ℝ) (n : ℝ) ⊆ Set.Icc (a : ℝ) (b : ℝ) :=
    Set.Icc_subset_Icc_right (Int.cast_le.mpr hn.2)
  have hbd := norm_sum_Icc_stdExp_le_second_deriv hn.1 hlam (fun x hx ↦ hderiv x (hsub hx))
    (fun x hx ↦ hderiv' x (hsub hx))
    (hf''.imp (fun h x hx ↦ h x (hsub hx)) (fun h x hx ↦ h x (hsub hx)))
  have hlen : (n : ℝ) - a + 1 ≤ (b : ℝ) - a + 1 := by
    have : (n : ℝ) ≤ b := Int.cast_le.mpr hn.2
    linarith
  have hmono : ((n : ℝ) - a + 1) * U / Real.sqrt lam ≤ ((b : ℝ) - a + 1) * U / Real.sqrt lam :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlen hU_pos.le) (Real.sqrt_nonneg _)
  linarith

end DiscreteV1

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuous witness for `CircleMethod.norm_sum_Icc_stdExp_le_first_deriv_abs`:
for $f(x) = x / 4$ on $[1, 100]$, $\lambda = 1 / 4$ gives
$\left|\sum_{n = 1}^{100} e(n / 4)\right| \le 5$. -/
theorem norm_sum_Icc_stdExp_quarter_le :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) 100, stdExp ((n : ℝ) / 4)‖ ≤ 5 := by
  have h := norm_sum_Icc_stdExp_le_first_deriv_abs (a := 1) (b := 100)
    (f := fun x : ℝ ↦ x / 4) (f' := fun _ ↦ (1 / 4 : ℝ)) (lam := 1 / 4)
    (by norm_num) (by norm_num)
    (fun x _ ↦ by simpa using (hasDerivAt_id x).div_const (4 : ℝ))
    (Or.inl fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ ↦ by norm_num)
  linarith

/-- Positive non-vacuous witness for `CircleMethod.norm_sum_Icc_stdExp_le_second_deriv_ratio`:
for $f(x) = x^2 / 100$ on $[1, 50]$, $\lambda = 1 / 50$ and $K = 1$ satisfy all hypotheses of the
second-derivative test. -/
theorem norm_sum_Icc_stdExp_sq_div_hundred_le :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) 50, stdExp ((n : ℝ) ^ 2 / 100)‖ ≤
      9 * Real.sqrt (1 / 50) * 50 + 28 / Real.sqrt (1 / 50) := by
  have h := norm_sum_Icc_stdExp_le_second_deriv_ratio (a := 1) (b := 50)
    (f := fun x : ℝ ↦ x ^ 2 / 100) (f' := fun x : ℝ ↦ x / 50)
    (f'' := fun _ ↦ (1 / 50 : ℝ)) (lam := 1 / 50) (K := 1)
    (by decide) (by norm_num)
    (fun x _ ↦ by
      have hd := ((hasDerivAt_pow 2 x).div_const (100 : ℝ))
      convert hd using 1
      ring)
    (fun x _ ↦ by simpa using (hasDerivAt_id x).div_const (50 : ℝ))
    (fun _ _ ↦ by norm_num)
  norm_num at h ⊢
  linarith

/-- Sharpness witness for constant phase $f(x) = 0$: without a positive lower bound on $|f'|$ or
$|f''|$, no cancellation occurs and $\left|\sum_{n = 1}^N e(0)\right| = N$ for every
$N \in \mathbb{N}$. -/
theorem norm_sum_Icc_stdExp_zero (N : ℕ) :
    ‖∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), stdExp 0‖ = (N : ℝ) := by
  rw [Finset.sum_congr rfl fun _ _ ↦ stdExp_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Int.card_Icc, show (N : ℤ) + 1 - 1 = (N : ℤ) by omega, Int.toNat_natCast,
    Complex.norm_natCast]

/-- Sharpness witness for `CircleMethod.norm_sum_Icc_mul_le_discreteV1Norm`: exhibits a
non-monotone real weight $w$ and a sequence $g$ on $[0, 2]$ whose prefix sums have modulus $1$ and
which attain exact equality
$\left|\sum_{x = 0}^2 w(x)\,g(x)\right| = \|w\|_{V^1([0, 2])} \cdot 1 = 5$. -/
theorem norm_sum_Icc_mul_discreteV1Norm_sharp_witness :
    ∃ (w : ℤ → ℝ) (g : ℤ → ℂ),
      w 1 < w 0 ∧ w 1 < w 2 ∧
      (∀ n ∈ Finset.Icc (0 : ℤ) 2, ‖∑ x ∈ Finset.Icc (0 : ℤ) n, g x‖ ≤ 1) ∧
      discreteV1Norm w 0 2 = 5 ∧
      ‖∑ x ∈ Finset.Icc (0 : ℤ) 2, (w x : ℂ) * g x‖ = discreteV1Norm w 0 2 * 1 := by
  refine ⟨fun n ↦ if n = 0 then 3 else if n = 1 then 1 else 2,
    fun n ↦ if n = 0 then 1 else if n = 1 then -2 else 2,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro n hn
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by rw [Finset.mem_Icc] at hn; omega
    rcases hcases with rfl | rfl | rfl
    · simp
    · rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide]
      simp; norm_num
    · rw [show Finset.Icc (0 : ℤ) 2 = {0, 1, 2} by decide]
      simp [Finset.sum_insert]
  · rw [discreteV1Norm_of_le _ (by decide), show Finset.Ico (0 : ℤ) 2 = {0, 1} by decide]
    simp; norm_num
  · rw [discreteV1Norm_of_le _ (by decide), show Finset.Ico (0 : ℤ) 2 = {0, 1} by decide,
      show Finset.Icc (0 : ℤ) 2 = {0, 1, 2} by decide]
    simp [Finset.sum_insert]
    norm_num

end Witnesses

end CircleMethod
