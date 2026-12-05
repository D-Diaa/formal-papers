module

public import PaperLib.NumberTheory.ExponentialSum.KusminLandau
public import PaperLib.NumberTheory.ExponentialSum.VanDerCorput

/-!
# Higher-Derivative van der Corput Exponential Sum Bounds

This module establishes Titchmarsh's $k$-th derivative van der Corput exponential sum bound
(Theorem 5.13) for $k \ge 2$ with uniform constants, exact $k$-th derivative formulas and
interval bounds for $x \mapsto c x^\alpha$, and dyadic corollaries for $x^{3/2}$ and $x^{1/2}$.

## Main declarations

- `Real.iteratedDeriv_const_mul_rpow`, `Real.contDiffOn_const_mul_rpow_Ici`,
  `Real.abs_iteratedDeriv_const_mul_rpow_eq`, `Real.abs_iteratedDeriv_const_mul_rpow_ge`,
  `Real.abs_iteratedDeriv_const_mul_rpow_le`, `Real.abs_iteratedDeriv_const_mul_rpow_bounds`:
  $k$-th derivatives, smoothness on $[a, \infty)$, and two-sided interval bounds for $c t^\alpha$.
- `CircleMethod.norm_sum_Ioc_stdExp_le_second_deriv`: base case ($k = 2$) with constant $28 h$.
- `CircleMethod.norm_sum_Ioc_stdExp_le_kth_deriv`: Titchmarsh's $k$-th derivative bound ($k \ge 2$).
- `CircleMethod.norm_sum_Ioc_floor_stdExp_le_kth_deriv`: floor version with uniform constant $57 h$.
- `CircleMethod.norm_sum_Ioc_floor_stdExp_const_mul_rpow_le`,
  `CircleMethod.norm_sum_Ioc_floor_stdExp_rpow_three_halves_le`,
  `CircleMethod.norm_sum_Ioc_floor_stdExp_rpow_one_half_le`: dyadic power-phase bounds.
-/

public section
namespace Real
/-! ### Iterated derivatives and interval bounds for fractional powers -/
section FractionalPowerDeriv

/-- Exact $k$-th iterated derivative of $t \mapsto c t^\alpha$ at $x > 0$. -/
theorem iteratedDeriv_const_mul_rpow (c α : ℝ) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv k (fun t : ℝ ↦ c * t ^ α) x =
        c * (∏ i ∈ Finset.range k, (α - (i : ℝ))) * x ^ (α - (k : ℝ))
  | 0, x, _ => by simp
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ ↦ c * t ^ α) =ᶠ[nhds x]
        fun t : ℝ ↦ c * (∏ i ∈ Finset.range k, (α - (i : ℝ))) * t ^ (α - (k : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_const_mul_rpow c α k ht
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (p := α - (k : ℝ)) (Or.inl hx.ne')).const_mul _)).deriv,
      Finset.prod_range_succ, Nat.cast_succ]; ring_nf

/-- Smoothness ($C^\infty$) of $t \mapsto c t^\alpha$ on $[a, \infty)$ for $a > 0$. -/
theorem contDiffOn_const_mul_rpow_Ici (c α : ℝ) {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ⊤ (fun t : ℝ ↦ c * t ^ α) (Set.Ici a) :=
  fun _ hx ↦ (contDiffAt_const.mul
    (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le ha hx).ne')).contDiffWithinAt

/-- Exact modulus of the $k$-th iterated derivative of $t \mapsto c t^\alpha$ at $x > 0$. -/
theorem abs_iteratedDeriv_const_mul_rpow_eq (c α : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    |iteratedDeriv k (fun t : ℝ ↦ c * t ^ α) x| =
      |c| * (∏ i ∈ Finset.range k, |α - (i : ℝ)|) * x ^ (α - (k : ℝ)) := by
  rw [iteratedDeriv_const_mul_rpow c α k hx, abs_mul, abs_mul, Finset.abs_prod,
    abs_of_pos (Real.rpow_pos_of_pos hx _)]

private lemma rpow_mem_Icc_bounds {a b x p : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a b) :
    min (a ^ p) (b ^ p) ≤ x ^ p ∧ x ^ p ≤ max (a ^ p) (b ^ p) := by
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  rcases le_total 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha.le hx.1 hp),
      (Real.rpow_le_rpow hx_pos.le hx.2 hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hx_pos hx.2 hp),
      (Real.rpow_le_rpow_of_nonpos ha hx.1 hp).trans (le_max_left _ _)⟩

/-- Lower bound for $|(c t^\alpha)^{(k)}(x)|$ on $[a, b] \subseteq (0, \infty)$. -/
theorem abs_iteratedDeriv_const_mul_rpow_ge {c α δ a b x : ℝ} {k : ℕ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ i < k, δ ≤ |α - (i : ℝ)|) (ha : 0 < a) (hx : x ∈ Set.Icc a b) :
    |c| * δ ^ k * min (a ^ (α - (k : ℝ))) (b ^ (α - (k : ℝ))) ≤
      |iteratedDeriv k (fun t : ℝ ↦ c * t ^ α) x| := by
  rw [abs_iteratedDeriv_const_mul_rpow_eq c α k (lt_of_lt_of_le ha hx.1)]
  have hprod : δ ^ k ≤ ∏ i ∈ Finset.range k, |α - (i : ℝ)| :=
    (by simp [Finset.prod_const] : δ ^ k = ∏ _i ∈ Finset.range k, δ) ▸
      Finset.prod_le_prod₀ (fun _ _ ↦ hδ0) (fun i hi ↦ hδ i (Finset.mem_range.mp hi))
  have hmin : 0 ≤ min (a ^ (α - (k : ℝ))) (b ^ (α - (k : ℝ))) := le_min
    (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (lt_of_lt_of_le ha (hx.1.trans hx.2)).le _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hprod (abs_nonneg c))
    (rpow_mem_Icc_bounds (p := α - (k : ℝ)) ha hx).1 hmin (by positivity)

/-- Upper bound for $|(c t^\alpha)^{(k)}(x)|$ on $[a, b] \subseteq (0, \infty)$. -/
theorem abs_iteratedDeriv_const_mul_rpow_le {c α a b x : ℝ} {k : ℕ}
    (ha : 0 < a) (hx : x ∈ Set.Icc a b) :
    |iteratedDeriv k (fun t : ℝ ↦ c * t ^ α) x| ≤
      |c| * (∏ i ∈ Finset.range k, |α - (i : ℝ)|) *
        max (a ^ (α - (k : ℝ))) (b ^ (α - (k : ℝ))) := by
  rw [abs_iteratedDeriv_const_mul_rpow_eq c α k (lt_of_lt_of_le ha hx.1)]
  exact mul_le_mul_of_nonneg_left (rpow_mem_Icc_bounds (p := α - (k : ℝ)) ha hx).2
    (mul_nonneg (abs_nonneg c) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))

/-- Two-sided derivative-scale bounds for $t \mapsto c t^\alpha$ on $[a, b]$. -/
theorem abs_iteratedDeriv_const_mul_rpow_bounds {c α δ a b : ℝ} {k : ℕ}
    (hc : c ≠ 0) (hδ0 : 0 < δ) (hδ : ∀ i < k, δ ≤ |α - (i : ℝ)|) (ha : 0 < a) (hab : a ≤ b) :
    0 < |c| * (∏ i ∈ Finset.range k, |α - (i : ℝ)|) *
        min (a ^ (α - (k : ℝ))) (b ^ (α - (k : ℝ))) ∧
      1 ≤ (b / a) ^ |α - (k : ℝ)| ∧
      ∀ x ∈ Set.Icc a b,
        |c| * (∏ i ∈ Finset.range k, |α - (i : ℝ)|) *
            min (a ^ (α - (k : ℝ))) (b ^ (α - (k : ℝ))) ≤
          |iteratedDeriv k (fun t : ℝ ↦ c * t ^ α) x| ∧
        |iteratedDeriv k (fun t : ℝ ↦ c * t ^ α) x| ≤
          (b / a) ^ |α - (k : ℝ)| *
            (|c| * (∏ i ∈ Finset.range k, |α - (i : ℝ)|) *
              min (a ^ (α - (k : ℝ))) (b ^ (α - (k : ℝ)))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hprod : 0 < ∏ i ∈ Finset.range k, |α - (i : ℝ)| :=
    Finset.prod_pos fun i hi ↦ lt_of_lt_of_le hδ0 (hδ i (Finset.mem_range.mp hi))
  have hratio : (b / a) ^ |α - (k : ℝ)| * min (a ^ (α - (k : ℝ))) (b ^ (α - (k : ℝ))) =
      max (a ^ (α - (k : ℝ))) (b ^ (α - (k : ℝ))) := by
    set p : ℝ := α - (k : ℝ)
    rcases le_or_gt 0 p with hp | hp
    · have hle := Real.rpow_le_rpow ha.le hab hp
      rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg hp, Real.div_rpow hb.le ha.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha p).ne']
    · have hle := Real.rpow_le_rpow_of_nonpos ha hab hp.le
      rw [min_eq_right hle, max_eq_left hle, abs_of_neg hp, Real.rpow_neg (div_nonneg hb.le ha.le),
        Real.div_rpow hb.le ha.le, inv_div, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb p).ne']
  refine ⟨mul_pos (mul_pos (abs_pos.mpr hc) hprod)
      (lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)),
    Real.one_le_rpow ((one_le_div ha).mpr hab) (abs_nonneg _), fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [abs_iteratedDeriv_const_mul_rpow_eq c α k (lt_of_lt_of_le ha hx.1)]
    exact mul_le_mul_of_nonneg_left (rpow_mem_Icc_bounds (p := α - (k : ℝ)) ha hx).1
      (mul_nonneg (abs_nonneg c) hprod.le)
  · exact (abs_iteratedDeriv_const_mul_rpow_le ha hx).trans_eq (by rw [← hratio]; ring)

end FractionalPowerDeriv
end Real

namespace CircleMethod
/-! ### Second-derivative base case via discrete Kusmin--Landau -/
section SecondDeriv
private lemma continuousOn_iteratedDeriv_Ioo {k m : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hm : m ≤ k) (hcd : ContDiffOn ℝ (k : ℕ∞) f (Set.Icc a b)) :
    ContinuousOn (iteratedDeriv m f) (Set.Ioo a b) :=
  ((hcd.mono Set.Ioo_subset_Icc_self).continuousOn_iteratedDerivWithin (m := m)
    (by exact_mod_cast hm) isOpen_Ioo.uniqueDiffOn).congr fun _ hx ↦
    (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

private lemma differentiableOn_iteratedDeriv_Ioo {k m : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hm : m < k) (hcd : ContDiffOn ℝ (k : ℕ∞) f (Set.Icc a b)) :
    DifferentiableOn ℝ (iteratedDeriv m f) (Set.Ioo a b) :=
  ((hcd.mono Set.Ioo_subset_Icc_self).differentiableOn_iteratedDerivWithin (m := m)
    (by exact_mod_cast hm) isOpen_Ioo.uniqueDiffOn).congr fun _ hx ↦
    (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

private lemma const_sign_of_continuousOn_Ioo {a b L U : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hf : ContinuousOn φ (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, L ≤ |φ x| ∧ |φ x| ≤ U) :
    (∀ x ∈ Set.Ioo a b, L ≤ φ x ∧ φ x ≤ U) ∨
      (∀ x ∈ Set.Ioo a b, -U ≤ φ x ∧ φ x ≤ -L) := by
  have hne : ∀ x ∈ Set.Ioo a b, φ x ≠ 0 := fun x hx hz ↦ by
    have hlo := (hbd x hx).1; rw [hz, abs_zero] at hlo; linarith
  set x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hzero : ∀ (u v : ℝ), u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → φ u < 0 → 0 < φ v → False :=
    fun u v hu hv hneg hpos ↦ by
      rcases le_total u v with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hu.1 hv.2)) ⟨hneg.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hv.1 hu.2)) ⟨hneg.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hv.1 hz.1, lt_of_le_of_lt hz.2 hu.2⟩ hz0
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · exact Or.inr fun x hx ↦ by
      have hxn : φ x < 0 := lt_of_le_of_ne
        (not_lt.mp fun hp ↦ hzero x₀ x hx₀ hx hneg hp) (hne x hx)
      have hb := hbd x hx; rw [abs_of_neg hxn] at hb; exact ⟨by linarith, by linarith⟩
  · exact Or.inl fun x hx ↦ by
      have hxp : 0 < φ x := lt_of_le_of_ne
        (not_lt.mp fun hn ↦ hzero x x₀ hx hx₀ hn hpos) (hne x hx).symm
      have hb := hbd x hx; rwa [abs_of_pos hxp] at hb

private lemma exists_second_deriv_eq_second_diff {M N m : ℕ} {g : ℝ → ℝ}
    (hm : m ∈ Finset.Ico (M + 1) (N - 1))
    (hcd : ContDiffOn ℝ (2 : ℕ∞) g (Set.Icc (M : ℝ) (N : ℝ))) :
    ∃ c ∈ Set.Ioo (M : ℝ) (N : ℝ),
      (g ((m + 2 : ℕ) : ℝ) - g ((m + 1 : ℕ) : ℝ)) -
        (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) = iteratedDeriv 2 g c := by
  rw [Finset.mem_Ico] at hm
  have hd0 : DifferentiableOn ℝ g (Set.Ioo (M : ℝ) N) := by
    simpa [iteratedDeriv_zero] using
      differentiableOn_iteratedDeriv_Ioo (k := 2) (m := 0) (by decide) hcd
  have hd1 : DifferentiableOn ℝ (deriv g) (Set.Ioo (M : ℝ) N) := by
    simpa [iteratedDeriv_one] using
      differentiableOn_iteratedDeriv_Ioo (k := 2) (m := 1) (by decide) hcd
  have hm1_N : ((m + 1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (show m + 2 ≤ N by omega)
  have hh_cont : ContinuousOn (fun t ↦ g (t + 1) - g t) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    (hcd.continuousOn.comp (f := fun t : ℝ ↦ t + 1)
      (continuous_id.add continuous_const).continuousOn
      fun _ hy ↦ ⟨by linarith [hy.1, show (M : ℝ) < m by exact_mod_cast hm.1],
        by linarith [hy.2, hm1_N]⟩).sub (hcd.continuousOn.mono (Set.Icc_subset_Icc
          (by exact_mod_cast (show M ≤ m by omega)) (by exact_mod_cast (show m + 1 ≤ N by omega))))
  have hh_deriv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun x ↦ g (x + 1) - g x) (deriv g (t + 1) - deriv g t) t := fun t ht ↦ by
    have ht0 : t ∈ Set.Ioo (M : ℝ) N := ⟨lt_trans (by exact_mod_cast (show M < m by omega)) ht.1,
      lt_trans ht.2 (by exact_mod_cast (show m + 1 < N by omega))⟩
    have ht1 : t + 1 ∈ Set.Ioo (M : ℝ) N := ⟨by linarith [ht0.1], by linarith [ht.2, hm1_N]⟩
    exact ((hd0.differentiableAt (isOpen_Ioo.mem_nhds ht1)).hasDerivAt.comp t
      ((hasDerivAt_id t).add_const 1)).sub
        (hd0.differentiableAt (isOpen_Ioo.mem_nhds ht0)).hasDerivAt |>.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hs1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ g (x + 1) - g x)
    (fun t ↦ deriv g (t + 1) - deriv g t) (by exact_mod_cast Nat.lt_succ_self m) hh_cont hh_deriv
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Ioo (M : ℝ) N := fun _ hy ↦
    ⟨lt_of_lt_of_le (lt_trans (by exact_mod_cast (show M < m by omega)) hξ.1) hy.1,
      lt_of_le_of_lt hy.2 (by linarith [hξ.2, hm1_N])⟩
  obtain ⟨c, hc, hs2⟩ := exists_deriv_eq_slope (deriv g) (by linarith : ξ < ξ + 1)
    (hd1.continuousOn.mono hξ_sub) (hd1.mono (Set.Ioo_subset_Icc_self.trans hξ_sub))
  refine ⟨c, hξ_sub ⟨hc.1.le, hc.2.le⟩, ?_⟩
  rw [show ((m + 1 : ℕ) : ℝ) - m = 1 by push_cast; ring, div_one,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hs1
  rw [show ξ + 1 - ξ = 1 by ring, div_one] at hs2
  rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    show iteratedDeriv 2 g c = deriv (deriv g) c by simp [iteratedDeriv_succ]]; linarith

private lemma pair_step_bounds_of_second_diff {M N : ℕ} {Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1), Δ (n + 1) - Δ n ≤ U2) :
    ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N, n₁ ≤ n₂ →
      Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧ Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := by
  have hdiff : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
      Δ n₁ + (d : ℝ) * lam2 ≤ Δ (n₁ + d) ∧ Δ (n₁ + d) ≤ Δ n₁ + (d : ℝ) * U2 := fun d ↦ by
    induction d with
    | zero => intro n₁ _ _; simp
    | succ r ih =>
      intro n₁ hn₁ hn₂; obtain ⟨ih1, ih2⟩ := ih n₁ hn₁ (by omega)
      have hm : n₁ + r ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hlo := hstep_lo _ hm; have hhi := hstep_hi _ hm
      rw [← Nat.add_assoc]; push_cast; exact ⟨by linarith, by linarith⟩
  intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa [Nat.add_sub_cancel_left] using hdiff d n₁ hn₁.1 hn₂.2

private lemma pairwiseDisjoint_Ico_filter (I : Finset ℕ) (Ks : Finset ℤ)
    (P : ℤ → ℕ → Prop) [∀ k, DecidablePred (P k)]
    (h : ∀ a b : ℤ, a < b → ∀ n, P a n → P b n → False) :
    (Ks : Set ℤ).PairwiseDisjoint (fun k ↦ I.filter (P k)) := fun a _ b _ hab ↦ by
  change Disjoint _ _; rw [Finset.disjoint_left]; intro n hna hnb
  simp only [Finset.mem_filter] at hna hnb
  exact (lt_or_gt_of_ne hab).elim (fun hlt ↦ h a b hlt n hna.2 hnb.2)
    (fun hgt ↦ h b a hgt n hnb.2 hna.2)

private lemma norm_sum_stdExp_inc_second_deriv {M N : ℕ} {φ Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam2 : 0 < lam2) (hU2_lt : U2 < Real.sqrt lam2)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1), Δ (n + 1) - Δ n ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  set θ : ℝ := min (1 / 4) (Real.sqrt lam2 / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_q : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_half : θ ≤ 1 / 2 := hθ_q.trans (by norm_num)
  have hθ_sq : 2 * θ ≤ Real.sqrt lam2 := by linarith [min_le_right (1 / 4) (Real.sqrt lam2 / 2)]
  have hinv_θ : 1 / θ ≤ 4 + 2 / Real.sqrt lam2 := by
    rcases le_total (1 / 4) (Real.sqrt lam2 / 2) with hle | hle
    · rw [show θ = 1 / 4 from min_eq_left hle]
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt lam2 by positivity]
    · rw [show θ = Real.sqrt lam2 / 2 from min_eq_right hle,
        show 1 / (Real.sqrt lam2 / 2) = 2 / Real.sqrt lam2 by field_simp [hsqrt_pos.ne']]
      linarith
  have hmono_pair := pair_step_bounds_of_second_diff hstep_lo hstep_hi
  have hlam2_le_U2 : lam2 ≤ U2 := by
    have hm : M + 1 ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    linarith [hstep_lo _ hm, hstep_hi _ hm]
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2 := by
    refine (one_le_div hsqrt_pos).mpr (lt_of_mul_lt_mul_right ?_ hsqrt_pos.le).le
    rw [Real.mul_self_sqrt hlam2.le, one_mul]; exact hlam2_le_U2.trans_lt hU2_lt
  set k₀ : ℤ := ⌊Δ (M + 1)⌋; set k₁ : ℤ := ⌊Δ (N - 1)⌋ + 1
  have hk_range : ∀ n ∈ Finset.Ico (M + 1) N, (k₀ : ℝ) ≤ Δ n ∧ Δ n ≤ k₁ := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have h1 := (hmono_pair (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      n (Finset.mem_Ico.mpr hn) hn.1).1
    have h2 := (hmono_pair n (Finset.mem_Ico.mpr hn)
      (N - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega)).1
    have hnn1 : (0 : ℝ) ≤ ((n - (M + 1) : ℕ) : ℝ) * lam2 := by positivity
    have hnn2 : (0 : ℝ) ≤ ((N - 1 - n : ℕ) : ℝ) * lam2 := by positivity
    exact ⟨(Int.floor_le _).trans (by linarith), (by linarith : Δ n ≤ Δ (N - 1)).trans
      (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (N - 1))])⟩
  have hk_span : ((k₁ - k₀ : ℤ) : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 2 := by
    have hdiff := (hmono_pair (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      (N - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega)).2
    have hlen : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
      exact_mod_cast (show N - 1 - (M + 1) ≤ N - M by omega)
    have hk0_gt := Int.sub_one_lt_floor (Δ (M + 1))
    have hk1_le : (k₁ : ℝ) ≤ Δ (N - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (N - 1))]
    push_cast; nlinarith [lt_of_lt_of_le hlam2 hlam2_le_U2]
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hdisj_BG : ∀ k₁' k₂' : ℤ, Disjoint (Bset k₁') (Gopen k₂') := fun k₁' k₂' ↦ by
    rw [Finset.disjoint_left]; intro n hnB hnG
    simp only [Bset, Gopen, Finset.mem_filter] at hnB hnG
    rcases lt_or_ge k₁' (k₂' + 1) with hlt | hge
    · have : (k₁' : ℝ) ≤ k₂' := by exact_mod_cast Int.le_of_lt_add_one hlt
      linarith [hnB.2.2, hnG.2.1]
    · have : (k₂' : ℝ) + 1 ≤ k₁' := by exact_mod_cast hge
      linarith [hnB.2.1, hnG.2.2]
  have hdisj_B : (Ks : Set ℤ).PairwiseDisjoint Bset := pairwiseDisjoint_Ico_filter _ Ks _
    fun a b hlt n ha hb ↦ by have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
                             linarith [ha.2, hb.1, hθ_q]
  have hdisj_G : (Ks : Set ℤ).PairwiseDisjoint Gopen := pairwiseDisjoint_Ico_filter _ Ks _
    fun a b hlt n ha hb ↦ by have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
                             linarith [ha.2, hb.1, hθ_pos]
  have hpart : Finset.Ico (M + 1) N = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
    ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter, Ks,
      Finset.mem_Icc]
    refine ⟨fun hn ↦ ?_, by rintro (⟨k, _, hn, _⟩ | ⟨k, _, hn, _⟩) <;> exact hn⟩
    obtain ⟨_, _⟩ := hk_range n hn; set m : ℤ := ⌊Δ n⌋
    have hm_le := Int.floor_le (Δ n); have hm_gt := Int.lt_floor_add_one (Δ n)
    have hm_k₀ : k₀ ≤ m := by
      by_contra! hlt; have : (m : ℝ) + 1 ≤ k₀ := by exact_mod_cast hlt
      linarith
    have hm_k₁ : m ≤ k₁ := Int.floor_le_iff.mpr (by linarith)
    by_cases hleft : Δ n ≤ (m : ℝ) + θ
    · exact Or.inl ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, hleft⟩⟩
    · by_cases hright : (m : ℝ) + 1 - θ ≤ Δ n
      · have hm1 : m + 1 ≤ k₁ := by
          by_contra! hgt; have : (m : ℝ) + 1 ≥ k₁ + 1 := by exact_mod_cast hgt
          linarith [hθ_q]
        exact Or.inl ⟨m + 1, ⟨by omega, hm1⟩, hn, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · exact Or.inr ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, by linarith⟩⟩
  have hB_card : ∀ k ∈ Ks, ((Bset k).card : ℝ) ≤ 2 * θ / lam2 + 1 := fun k _ ↦ by
    by_cases hne : (Bset k).Nonempty
    · set u := (Bset k).min' hne; set v := (Bset k).max' hne
      have hu_m := Finset.min'_mem (Bset k) hne; have hv_m := Finset.max'_mem (Bset k) hne
      have hcard : ((Bset k).card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
        have h1 := (Finset.card_le_card (fun n hn ↦ Finset.mem_Icc.mpr
          ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩ : Bset k ⊆ Finset.Icc u v)).trans
          (by rw [Nat.card_Icc])
        have huv := Finset.min'_le (Bset k) v hv_m; exact_mod_cast h1.trans_eq (by omega)
      have huf := Finset.mem_filter.mp hu_m; have hvf := Finset.mem_filter.mp hv_m
      have hst := (hmono_pair u huf.1 v hvf.1 (Finset.min'_le (Bset k) v hv_m)).1
      have hdv := (le_div_iff₀ hlam2).mpr
        (by linarith [huf.2.1, hvf.2.2] : ((v - u : ℕ) : ℝ) * lam2 ≤ 2 * θ)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hG_sum : ∀ k ∈ Ks, ‖∑ n ∈ Gopen k, stdExp (φ n)‖ ≤ 1 + 1 / θ := fun k _ ↦ by
    have hmono : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
      linarith [(hmono_pair n₁ hn₁ n₂ hn₂ hle).1,
        show (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 by positivity]
    by_cases hne : (Gopen k).Nonempty
    · let u₀ := (Gopen k).min' hne; let u := u₀ - 1; let v := (Gopen k).max' hne
      have hu₀_m := Finset.min'_mem (Gopen k) hne; have hv_m := Finset.max'_mem (Gopen k) hne
      have hu₀_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_m).1
      have hv_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_m).1
      have hu₀_b := (Finset.mem_filter.mp hu₀_m).2; have hv_b := (Finset.mem_filter.mp hv_m).2
      have hG_eq : Gopen k = Finset.Ioc u v := by
        ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
          ⟨by have := Finset.min'_le (Gopen k) n hn; omega, Finset.le_max' (Gopen k) n hn⟩,
          fun hn ↦ ?_⟩
        rw [Finset.mem_Ioc] at hn
        have hn_Ico : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨hn_Ico,
          lt_of_lt_of_le hu₀_b.1 (hmono u₀ (Finset.mem_Ico.mpr hu₀_Ico) n hn_Ico (by omega)),
          lt_of_le_of_lt (hmono n hn_Ico v (Finset.mem_Ico.mpr hv_Ico) hn.2) hv_b.2⟩
      rw [hG_eq]
      refine norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half (fun n hn ↦ ?_) (Or.inl ?_)
      · rw [Finset.mem_Ico] at hn
        have hb := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : n ∈ Gopen k)).2
        rw [← hΔ_def n]; exact ⟨hb.1.le, hb.2.le⟩
      · intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂; rw [← hΔ_def n₁, ← hΔ_def n₂]
        exact hmono n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  rw [show Finset.Ioc M N = insert N (Finset.Ico (M + 1) N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  have hdisj_u : Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) := by
    simp only [Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
    exact fun k₁' _ k₂' _ ↦ hdisj_BG k₂' k₁'
  rw [hpart, Finset.sum_union hdisj_u, Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
  have h2θ_lam : 2 * θ / lam2 ≤ 1 / Real.sqrt lam2 := by
    rw [div_le_div_iff₀ hlam2 hsqrt_pos, one_mul, show 2 * θ * Real.sqrt lam2 ≤ lam2 ↔
      2 * θ * Real.sqrt lam2 ≤ Real.sqrt lam2 * Real.sqrt lam2 by rw [Real.mul_self_sqrt hlam2.le]]
    exact mul_le_mul_of_nonneg_right hθ_sq hsqrt_pos.le
  have hB_norm : ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ (norm_sum_le _ _).trans
      ((by simp : ∑ n ∈ Bset k, ‖stdExp (φ n)‖ = ((Bset k).card : ℝ)) ▸
        (hB_card k hk).trans (by linarith))).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hG_norm : ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) := by
    calc _ ≤ ∑ k ∈ Ks, ‖∑ n ∈ Gopen k, stdExp (φ n)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Ks, (5 + 2 / Real.sqrt lam2) :=
          Finset.sum_le_sum fun k hk ↦ (hG_sum k hk).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    have h := hk_range (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩); exact_mod_cast h.1.trans h.2
  have hKs_card : (Ks.card : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 3 := by
    have hc : (Ks.card : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc k₀ k₁]
      have hr : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega)
      rw [hr]; push_cast; ring
    linarith
  have h6 : 6 ≤ 6 / Real.sqrt lam2 :=
    (le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt).trans_eq (by ring)
  have hfactor : 6 + 3 / Real.sqrt lam2 ≤ 9 / Real.sqrt lam2 := by
    linarith [show 6 / Real.sqrt lam2 + 3 / Real.sqrt lam2 = 9 / Real.sqrt lam2 by ring]
  have htri1 := norm_add_le (stdExp (φ N))
    ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) + ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  have htri2 := norm_add_le (∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n))
    (∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  rw [norm_stdExp] at htri1
  have h2 := mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg Ks.card)
  have h3 := mul_le_mul_of_nonneg_right hKs_card (by positivity : 0 ≤ 9 / Real.sqrt lam2)
  linarith [hone_le_inv_sqrt,
    show (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) + (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) =
      (Ks.card : ℝ) * (6 + 3 / Real.sqrt lam2) by ring,
    show (((N - M : ℕ) : ℝ) * U2 + 3) * (9 / Real.sqrt lam2) =
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 by ring,
    show 1 / Real.sqrt lam2 + 27 / Real.sqrt lam2 = 28 / Real.sqrt lam2 by ring]

private lemma norm_sum_Ioc_stdExp_le_second_deriv_Ioo {M N : ℕ} {f : ℝ → ℝ} {lam h : ℝ}
    (hMN : M < N) (hlam : 0 < lam) (hh : 1 ≤ h)
    (hcd : ContDiffOn ℝ (2 : ℕ∞) f (Set.Icc (M : ℝ) (N : ℝ)))
    (hbd : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv 2 f x| ∧ |iteratedDeriv 2 f x| ≤ h * lam) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤
      28 * h * (((N - M : ℕ) : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
  set L : ℝ := ((N - M : ℕ) : ℝ); have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hinv : 1 / Real.sqrt lam = lam ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.sqrt_eq_rpow lam, Real.rpow_neg hlam.le]
  have hdiv : lam / Real.sqrt lam = lam ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow lam]; conv_lhs => lhs; rw [← Real.rpow_one lam]
    rw [← Real.rpow_sub hlam]; norm_num
  have htriv : ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤ L :=
    (norm_sum_le _ _).trans_eq (by simp [L, Nat.card_Ioc])
  by_cases hMN2 : N ≤ M + 2
  · have hL2 : L ≤ 2 := by dsimp [L]; exact_mod_cast (show N - M ≤ 2 by omega)
    rcases le_or_gt 1 lam with h1 | h1
    · have hl := le_mul_of_one_le_right hL_nn (Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      nlinarith [Real.rpow_nonneg hlam.le (-(1 / 2 : ℝ)),
        show 0 ≤ L * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ)) by positivity]
    · have hl : 1 ≤ lam ^ (-(1 / 2 : ℝ)) := by
        rw [← hinv]; exact (one_le_div hsqrt).mpr (Real.sqrt_le_one.mpr h1.le)
      nlinarith [Real.rpow_nonneg hlam.le (1 / 2 : ℝ), show 0 ≤ L * lam ^ (1 / 2 : ℝ) by positivity]
  push Not at hMN2
  by_cases hU : Real.sqrt lam ≤ h * lam
  · have h1 : 1 ≤ h * lam ^ (1 / 2 : ℝ) := by
      have hd := (one_le_div hsqrt).mpr hU; rwa [mul_div_assoc, hdiv] at hd
    have h2 := le_mul_of_one_le_right hL_nn h1
    nlinarith [Real.rpow_nonneg hlam.le (-(1 / 2 : ℝ)),
      show 0 ≤ L * lam ^ (1 / 2 : ℝ) by positivity]
  push Not at hU
  have hsign := const_sign_of_continuousOn_Ioo (by exact_mod_cast hMN) hlam
    (continuousOn_iteratedDeriv_Ioo (k := 2) (m := 2) le_rfl hcd) hbd
  have hbd2 : ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤
      9 * L * (h * lam) / Real.sqrt lam + 28 / Real.sqrt lam := by
    rcases hsign with hp | hn
    · exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ f n)
        (Δ := fun n ↦ f ((n + 1 : ℕ) : ℝ) - f n) hMN2 hlam hU (fun _ ↦ rfl)
        (fun m hm ↦ by obtain ⟨c, hc, he⟩ := exists_second_deriv_eq_second_diff hm hcd
                       rw [he]; exact (hp c hc).1)
        (fun m hm ↦ by obtain ⟨c, hc, he⟩ := exists_second_deriv_eq_second_diff hm hcd
                       rw [he]; exact (hp c hc).2)
    · rw [show ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ = ‖∑ n ∈ Finset.Ioc M N, stdExp (-f n)‖ by
        rw [← norm_star, star_sum]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ star_stdExp _)]
      exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ -f n)
        (Δ := fun n ↦ (-f ((n + 1 : ℕ) : ℝ)) - (-f n)) hMN2 hlam hU (fun _ ↦ rfl)
        (fun m hm ↦ by obtain ⟨c, hc, he⟩ := exists_second_deriv_eq_second_diff hm hcd
                       linarith [(hn c hc).2])
        (fun m hm ↦ by obtain ⟨c, hc, he⟩ := exists_second_deriv_eq_second_diff hm hcd
                       linarith [(hn c hc).1])
  refine hbd2.trans ?_
  rw [show 9 * L * (h * lam) / Real.sqrt lam = 9 * h * (L * (lam / Real.sqrt lam)) by ring, hdiv,
    show 28 / Real.sqrt lam = 28 * (1 / Real.sqrt lam) by ring, hinv]
  nlinarith [show 0 ≤ h * (L * lam ^ (1 / 2 : ℝ)) by positivity,
    Real.rpow_nonneg hlam.le (-(1 / 2 : ℝ))]

/-- **Second-derivative van der Corput exponential sum bound** ($k = 2$). -/
private theorem norm_sum_Ioc_stdExp_le_second_deriv {M N : ℕ} {f : ℝ → ℝ} {lam h : ℝ}
    (hMN : M < N) (hlam : 0 < lam) (hh : 1 ≤ h)
    (hcd : ContDiffOn ℝ (2 : ℕ∞) f (Set.Icc (M : ℝ) (N : ℝ)))
    (hbd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv 2 f x| ∧ |iteratedDeriv 2 f x| ≤ h * lam) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤
      28 * h * (((N - M : ℕ) : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) :=
  norm_sum_Ioc_stdExp_le_second_deriv_Ioo hMN hlam hh hcd (fun x hx ↦ hbd x ⟨hx.1.le, hx.2.le⟩)

end SecondDeriv

/-! ### Inductive Weyl--van der Corput step and $k$-th derivative theorem -/
section HigherDeriv
private lemma sum_Ico_rpow_neg_le {H : ℕ} {α : ℝ} (hH : 1 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ (-α) ≤ 2 * (H : ℝ) ^ (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  have hstep : ∀ r : ℕ, 1 ≤ r →
      (1 - α) * (r : ℝ) ^ (-α) ≤ (r : ℝ) ^ (1 - α) - ((r - 1 : ℕ) : ℝ) ^ (1 - α) := fun r hr ↦ by
    by_cases hr1 : r = 1
    · subst hr1; simp [Real.zero_rpow h1α.ne']; linarith
    · have hr1_p : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
      have hc : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Set.Icc ((r - 1 : ℕ) : ℝ) r) :=
        continuousOn_id.rpow_const fun _ ht ↦ Or.inl (lt_of_lt_of_le hr1_p ht.1).ne'
      have hd : ∀ t ∈ Set.Ioo ((r - 1 : ℕ) : ℝ) r,
          HasDerivAt (fun s : ℝ ↦ s ^ (1 - α)) ((1 - α) * t ^ (-α)) t := fun t ht ↦ by
        convert Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (lt_trans hr1_p ht.1).ne') using 2
        ring_nf
      obtain ⟨c, hcm, hsl⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
        (fun t : ℝ ↦ (1 - α) * t ^ (-α)) (by exact_mod_cast (show r - 1 < r by omega)) hc hd
      rw [show (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp,
        div_one] at hsl
      rw [← hsl]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_trans hr1_p hcm.1) hcm.2.le (by linarith)) h1α.le
  have htele : ∀ n : ℕ, ∑ r ∈ Finset.Ico 1 (n + 1),
      ((r : ℝ) ^ (1 - α) - ((r - 1 : ℕ) : ℝ) ^ (1 - α)) = (n : ℝ) ^ (1 - α) := fun n ↦ by
    induction n with
    | zero => simp [Real.zero_rpow h1α.ne']
    | succ m ih =>
      rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
  have hsum : (1 - α) * ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ (-α) ≤ (H : ℝ) ^ (1 - α) :=
    calc _ = ∑ r ∈ Finset.Ico 1 H, (1 - α) * (r : ℝ) ^ (-α) := Finset.mul_sum _ _ _
      _ ≤ ∑ r ∈ Finset.Ico 1 H, ((r : ℝ) ^ (1 - α) - ((r - 1 : ℕ) : ℝ) ^ (1 - α)) :=
          Finset.sum_le_sum fun r hr ↦ hstep r (Finset.mem_Ico.mp hr).1
      _ = ((H - 1 : ℕ) : ℝ) ^ (1 - α) := by rw [← htele (H - 1), show H - 1 + 1 = H by omega]
      _ ≤ (H : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le H 1)) h1α.le
  refine ((le_div_iff₀' h1α).mpr hsum).trans ?_; rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀' h1α).mpr (by linarith))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma shift_sub_cond {k M N r : ℕ} {f : ℝ → ℝ} {lam h : ℝ}
    (hMrN : M + r < N) (hlam : 0 < lam)
    (hcd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) f (Set.Icc (M : ℝ) (N : ℝ)))
    (hbd : ∀ t ∈ Set.Ioo (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv (k + 1) f t| ∧ |iteratedDeriv (k + 1) f t| ≤ h * lam) :
    ContDiffOn ℝ (k : ℕ∞) (fun y ↦ f (y + (r : ℝ)) - f y) (Set.Icc (M : ℝ) ((N - r : ℕ) : ℝ)) ∧
      ∀ x ∈ Set.Ioo (M : ℝ) ((N - r : ℕ) : ℝ),
        (r : ℝ) * lam ≤ |iteratedDeriv k (fun y ↦ f (y + (r : ℝ)) - f y) x| ∧
        |iteratedDeriv k (fun y ↦ f (y + (r : ℝ)) - f y) x| ≤ h * ((r : ℝ) * lam) := by
  have hcastN : ((N - r : ℕ) : ℝ) + (r : ℝ) = N := by exact_mod_cast (show N - r + r = N by omega)
  have hcd_k : ContDiffOn ℝ (k : ℕ∞) f (Set.Icc (M : ℝ) N) :=
    hcd.of_le (by exact_mod_cast Nat.le_succ k)
  refine ⟨(hcd_k.comp (contDiffOn_id.add contDiffOn_const) fun y hy ↦
    ⟨by dsimp; linarith [hy.1, Nat.cast_nonneg (α := ℝ) r], by dsimp; linarith [hy.2, hcastN]⟩).sub
    (hcd_k.mono (Set.Icc_subset_Icc le_rfl (by exact_mod_cast Nat.sub_le N r))), fun x hx ↦ ?_⟩
  have hsub : ∀ u ∈ Set.Icc (0 : ℝ) r, x + u ∈ Set.Ioo (M : ℝ) N :=
    fun u hu ↦ ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2, hcastN]⟩
  have hcd_x : ContDiffAt ℝ (k : ℕ∞) f x := (hcd.contDiffAt (Icc_mem_nhds hx.1
    (lt_of_lt_of_le hx.2 (by exact_mod_cast Nat.sub_le N r)))).of_le
    (by exact_mod_cast Nat.le_succ k)
  have hxr := hsub (r : ℝ) ⟨Nat.cast_nonneg r, le_rfl⟩
  have hcd_xr : ContDiffAt ℝ (k : ℕ∞) (fun y ↦ f (y + (r : ℝ))) x := ((hcd.contDiffAt
    (Icc_mem_nhds hxr.1 hxr.2)).of_le (by exact_mod_cast Nat.le_succ k)).comp x
    (contDiffAt_id.add contDiffAt_const)
  have hsub_eq : iteratedDeriv k (fun y ↦ f (y + (r : ℝ)) - f y) x =
      iteratedDeriv k f (x + (r : ℝ)) - iteratedDeriv k f x := by
    rw [iteratedDeriv_fun_sub hcd_xr hcd_x, iteratedDeriv_comp_add_const]
  have hdk := differentiableOn_iteratedDeriv_Ioo (k := k + 1) (m := k) (Nat.lt_succ_self k) hcd
  have hck := (continuousOn_iteratedDeriv_Ioo (k := k + 1) (m := k + 1) le_rfl hcd).comp
    (continuous_const.add continuous_id).continuousOn (fun u hu ↦ hsub u hu)
  have hit : IntervalIntegrable (fun u : ℝ ↦ iteratedDeriv (k + 1) f (x + u))
      MeasureTheory.volume 0 r := hck.intervalIntegrable_of_Icc (Nat.cast_nonneg r)
  have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
    have hm := hsub u (by simpa [Set.uIcc_of_le (Nat.cast_nonneg r)] using hu)
    have hc := ((hdk.differentiableAt (isOpen_Ioo.mem_nhds hm)).hasDerivAt).comp u
      ((hasDerivAt_id u).const_add x)
    rwa [mul_one, ← iteratedDeriv_succ] at hc) hit
  have hint : iteratedDeriv k (fun y ↦ f (y + (r : ℝ)) - f y) x =
      ∫ u in (0 : ℝ)..r, iteratedDeriv (k + 1) f (x + u) := by simpa [hsub_eq] using hint0.symm
  have hsign := const_sign_of_continuousOn_Ioo (by exact_mod_cast (show M < N by omega)) hlam
    (continuousOn_iteratedDeriv_Ioo (k := k + 1) (m := k + 1) le_rfl hcd) hbd
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r; rw [hint]
  rcases hsign with hp | hn
  · have hlo : (r : ℝ) * lam ≤ ∫ u in (0 : ℝ)..r, iteratedDeriv (k + 1) f (x + u) := by
      simpa using intervalIntegral.integral_mono_on hr_nn intervalIntegrable_const hit
        fun u hu ↦ (hp (x + u) (hsub u hu)).1
    have hhi : ∫ u in (0 : ℝ)..r, iteratedDeriv (k + 1) f (x + u) ≤ h * ((r : ℝ) * lam) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using intervalIntegral.integral_mono_on hr_nn
        hit intervalIntegrable_const fun u hu ↦ (hp (x + u) (hsub u hu)).2
    rw [abs_of_nonneg (by linarith [mul_nonneg hr_nn hlam.le])]; exact ⟨hlo, hhi⟩
  · have hlo : -(h * ((r : ℝ) * lam)) ≤ ∫ u in (0 : ℝ)..r, iteratedDeriv (k + 1) f (x + u) := by
      simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using intervalIntegral.integral_mono_on
        hr_nn intervalIntegrable_const hit fun u hu ↦ (hn (x + u) (hsub u hu)).1
    have hhi : ∫ u in (0 : ℝ)..r, iteratedDeriv (k + 1) f (x + u) ≤ -(r : ℝ) * lam := by
      simpa [neg_mul] using intervalIntegral.integral_mono_on hr_nn hit
        intervalIntegrable_const fun u hu ↦ (hn (x + u) (hsub u hu)).2
    rw [abs_of_nonpos (by linarith [mul_nonneg hr_nn hlam.le])]; exact ⟨by linarith, by linarith⟩

private lemma triv_bound_of_out_of_range {k M N : ℕ} {f : ℝ → ℝ} {lam h : ℝ}
    (hk : 2 ≤ k) (hMN : M < N) (hlam : 0 < lam) (hh : 1 ≤ h)
    (hcase : lam ^ (-(1 / (2 * (2 : ℝ) ^ (k - 1) - 1))) < 1 ∨
      ((N - M : ℕ) : ℝ) < lam ^ (-(1 / (2 * (2 : ℝ) ^ (k - 1) - 1)))) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤
      28 * h * (((N - M : ℕ) : ℝ) * lam ^ (1 / (2 * (2 : ℝ) ^ k - 2)) +
        ((N - M : ℕ) : ℝ) ^ (1 - 2 / (2 : ℝ) ^ k) * lam ^ (-(1 / (2 * (2 : ℝ) ^ k - 2)))) := by
  set L : ℝ := ((N - M : ℕ) : ℝ); set K : ℝ := (2 : ℝ) ^ (k - 1)
  have hK_ge2 : 2 ≤ K := by
    simpa [K] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k - 1))
  have hK2 : 4 ≤ (2 : ℝ) ^ k := by
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hL1 : 1 ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ N - M by omega)
  have hL_nn : 0 ≤ L := by positivity
  have htriv : ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤ L :=
    (norm_sum_le _ _).trans_eq (by simp [L, Nat.card_Ioc])
  have h2K_pos : 0 < 2 * K - 1 := by linarith
  have h2K2_eq : 2 * (2 : ℝ) ^ k - 2 = 2 * (2 * K - 1) := by
    rw [show (2 : ℝ) ^ k = 2 * K by dsimp [K]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    ring
  rcases hcase with hlt1 | hgtL
  · have hlam_ge1 : 1 ≤ lam := by
      by_contra! hlt
      linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlt.le
        (neg_nonpos.mpr (div_nonneg zero_le_one h2K_pos.le))]
    have h2K2_nn : 0 ≤ 1 / (2 * (2 : ℝ) ^ k - 2) := div_nonneg zero_le_one (by linarith)
    have h1 := le_mul_of_one_le_right hL_nn (Real.one_le_rpow hlam_ge1 h2K2_nn)
    nlinarith [htriv, show 0 ≤ L ^ (1 - 2 / (2 : ℝ) ^ k) *
      lam ^ (-(1 / (2 * (2 : ℝ) ^ k - 2))) by positivity]
  · have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 / (2 : ℝ) ^ k := by
      have hd : 2 / (2 : ℝ) ^ k ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
      linarith
    have hL_pow := Real.rpow_le_rpow_of_exponent_le hL1 hhalf
    have hlam_pow : L ^ (1 / 2 : ℝ) ≤ lam ^ (-(1 / (2 * (2 : ℝ) ^ k - 2))) := by
      refine (Real.rpow_le_rpow hL_nn hgtL.le (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hlam.le, h2K2_eq]; congr 1; field_simp [h2K_pos.ne']
    have hL_le : L ≤ L ^ (1 - 2 / (2 : ℝ) ^ k) * lam ^ (-(1 / (2 * (2 : ℝ) ^ k - 2))) := by
      calc L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add (by positivity),
              show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        _ ≤ _ := mul_le_mul hL_pow hlam_pow (Real.rpow_nonneg hL_nn _) (Real.rpow_nonneg hL_nn _)
    nlinarith [htriv, show 0 ≤ L * lam ^ (1 / (2 * (2 : ℝ) ^ k - 2)) by positivity]

private lemma weylVanDerCorput_kth_deriv_step {m M N : ℕ} {f : ℝ → ℝ} {lam h : ℝ}
    (hm : 2 ≤ m) (hMN : M < N) (hlam : 0 < lam) (hh : 1 ≤ h)
    (hcd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) f (Set.Icc (M : ℝ) (N : ℝ)))
    (hbd : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv (m + 1) f x| ∧ |iteratedDeriv (m + 1) f x| ≤ h * lam)
    (ih : ∀ {M' N' : ℕ} {g : ℝ → ℝ} {lam' h' : ℝ},
      M' < N' → 0 < lam' → 1 ≤ h' →
      ContDiffOn ℝ (m : ℕ∞) g (Set.Icc (M' : ℝ) (N' : ℝ)) →
      (∀ x ∈ Set.Ioo (M' : ℝ) (N' : ℝ),
        lam' ≤ |iteratedDeriv m g x| ∧ |iteratedDeriv m g x| ≤ h' * lam') →
      ‖∑ n ∈ Finset.Ioc M' N', stdExp (g n)‖ ≤
        28 * h' * (((N' - M' : ℕ) : ℝ) * lam' ^ (1 / (2 * (2 : ℝ) ^ (m - 1) - 2)) +
          ((N' - M' : ℕ) : ℝ) ^ (1 - 2 / (2 : ℝ) ^ (m - 1)) *
            lam' ^ (-(1 / (2 * (2 : ℝ) ^ (m - 1) - 2))))) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤
      28 * h * (((N - M : ℕ) : ℝ) * lam ^ (1 / (2 * (2 : ℝ) ^ m - 2)) +
        ((N - M : ℕ) : ℝ) ^ (1 - 2 / (2 : ℝ) ^ m) *
          lam ^ (-(1 / (2 * (2 : ℝ) ^ m - 2)))) := by
  set K : ℝ := (2 : ℝ) ^ (m - 1); set L : ℝ := ((N - M : ℕ) : ℝ)
  set H₀ : ℝ := lam ^ (-(1 / (2 * K - 1)))
  have hK_ge2 : 2 ≤ K := by
    simpa [K] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ m - 1))
  have h2K_pos : 0 < 2 * K - 1 := by linarith
  have h2K2_pos : 0 < 2 * K - 2 := by linarith
  have hK1_ne : K - 1 ≠ 0 := by linarith
  have hH₀_pos : 0 < H₀ := Real.rpow_pos_of_pos hlam _
  by_cases hrange : 1 ≤ H₀ ∧ H₀ ≤ L; swap
  · rw [not_and_or, not_le, not_le] at hrange
    exact triv_bound_of_out_of_range hm hMN hlam hh hrange
  obtain ⟨hH₀_ge1, hH₀_le_L⟩ := hrange
  set H : ℕ := ⌊H₀⌋₊; have hH : 1 ≤ H := Nat.le_floor (by simpa using hH₀_ge1)
  have hH_le_H₀ : (H : ℝ) ≤ H₀ := Nat.floor_le hH₀_pos.le
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH₀_le_2H : H₀ ≤ 2 * H := by linarith [Nat.lt_floor_add_one H₀]
  have hH_le_L : (H : ℝ) ≤ L := hH_le_H₀.trans hH₀_le_L
  have hdiag : ∑ n ∈ Finset.Ioc M N, ‖stdExp (f n)‖ ^ 2 = L := by simp [L, Nat.card_Ioc]
  set α : ℝ := 1 / (2 * K - 2); have hα_pos : 0 < α := div_pos one_pos h2K2_pos
  have h1_2K : 0 ≤ 1 - 2 / K := by
    have hd : 2 / K ≤ 1 := (div_le_one (by linarith)).mpr hK_ge2; linarith
  have hr_bound : ∀ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) * (∑ n ∈ Finset.Ioc M (N - r),
        stdExp (f (n + r)) * star (stdExp (f n))).re ≤
      28 * h * (L * (r : ℝ) ^ α * lam ^ α + L ^ (1 - 2 / K) * (r : ℝ) ^ (-α) * lam ^ (-α)) := by
    intro r hr; rw [Finset.mem_Ico] at hr
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr.1
    have hlt_L : (r : ℝ) < L := lt_of_lt_of_le (by exact_mod_cast hr.2) hH_le_L
    have hMrN : M + r < N := by
      have hlt_NM : r < N - M := by dsimp [L] at hlt_L; exact_mod_cast hlt_L
      omega
    have hre : (∑ n ∈ Finset.Ioc M (N - r), stdExp (f (n + r)) * star (stdExp (f n))).re ≤
        ‖∑ n ∈ Finset.Ioc M (N - r), stdExp (f ((n : ℝ) + r) - f n)‖ := by
      rw [Finset.sum_congr rfl fun n _ ↦ by rw [star_stdExp, ← stdExp_add, ← sub_eq_add_neg]]
      exact Complex.re_le_norm _
    have hsh := shift_sub_cond (k := m) (M := M) (N := N) (r := r) hMrN hlam hcd hbd
    have hih := ih (M' := M) (N' := N - r) (g := fun y ↦ f (y + r) - f y)
      (lam' := (r : ℝ) * lam) (h' := h) (by omega) (mul_pos hr_pos hlam) hh hsh.1 hsh.2
    set Lr : ℝ := ((N - r - M : ℕ) : ℝ)
    have hLr : Lr ≤ L := by dsimp [Lr, L]; exact_mod_cast (show N - r - M ≤ N - M by omega)
    have hLr_p := Real.rpow_le_rpow (Nat.cast_nonneg _) hLr h1_2K
    have h1_nn : 0 ≤ 1 - (r : ℝ) / H :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hr.2.le))
    have h1_le : 1 - (r : ℝ) / H ≤ 1 := sub_le_self _ (by positivity)
    calc (1 - (r : ℝ) / H) * (∑ n ∈ Finset.Ioc M (N - r),
          stdExp (f (n + r)) * star (stdExp (f n))).re
        ≤ 1 * ‖∑ n ∈ Finset.Ioc M (N - r), stdExp (f ((n : ℝ) + r) - f n)‖ :=
          (mul_le_mul_of_nonneg_left hre h1_nn).trans
            (mul_le_mul_of_nonneg_right h1_le (norm_nonneg _))
      _ ≤ 28 * h * (Lr * ((r : ℝ) * lam) ^ α + Lr ^ (1 - 2 / K) * ((r : ℝ) * lam) ^ (-α)) := by
          rw [one_mul]; exact hih
      _ ≤ _ := by
          rw [Real.mul_rpow hr_pos.le hlam.le, Real.mul_rpow hr_pos.le hlam.le]
          have h1 : Lr * ((r : ℝ) ^ α * lam ^ α) ≤ L * (r : ℝ) ^ α * lam ^ α :=
            (mul_le_mul_of_nonneg_right hLr (by positivity)).trans_eq (by ring)
          have h2 : Lr ^ (1 - 2 / K) * ((r : ℝ) ^ (-α) * lam ^ (-α)) ≤
              L ^ (1 - 2 / K) * (r : ℝ) ^ (-α) * lam ^ (-α) :=
            (mul_le_mul_of_nonneg_right hLr_p (by positivity)).trans_eq (by ring)
          exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
  have hsum_full : ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) * (∑ n ∈ Finset.Ioc M (N - r),
        stdExp (f (n + r)) * star (stdExp (f n))).re ≤
      28 * h * (L * H * (H : ℝ) ^ α * lam ^ α +
        2 * L ^ (1 - 2 / K) * (H : ℝ) ^ (1 - α) * lam ^ (-α)) := by
    have hsum1 : ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ α ≤ H * (H : ℝ) ^ α := by
      calc _ ≤ ∑ _r ∈ Finset.Ico 1 H, (H : ℝ) ^ α := Finset.sum_le_sum fun r hr ↦
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast (Finset.mem_Ico.mp hr).2.le) hα_pos.le
        _ = ((H - 1 : ℕ) : ℝ) * (H : ℝ) ^ α := by simp [Nat.card_Ico]
        _ ≤ H * (H : ℝ) ^ α := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.sub_le H 1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum2 := sum_Ico_rpow_neg_le hH hα_pos
      (by dsimp [α]; rw [div_le_div_iff₀ h2K2_pos two_pos]; linarith)
    calc _ ≤ ∑ r ∈ Finset.Ico 1 H, 28 * h * (L * (r : ℝ) ^ α * lam ^ α +
            L ^ (1 - 2 / K) * (r : ℝ) ^ (-α) * lam ^ (-α)) := Finset.sum_le_sum hr_bound
      _ = 28 * h * ((L * lam ^ α) * ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ α +
            (L ^ (1 - 2 / K) * lam ^ (-α)) * ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ (-α)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 28 * h * ((L * lam ^ α) * (H * (H : ℝ) ^ α) +
            (L ^ (1 - 2 / K) * lam ^ (-α)) * (2 * (H : ℝ) ^ (1 - α))) := by gcongr
      _ = _ := by ring
  have hH_split : (H : ℝ) ^ (1 - α) / H = (H : ℝ) ^ (-α) := by
    rw [show (H : ℝ) ^ (1 - α) / H = (H : ℝ) ^ (1 - α) / (H : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub (by positivity)]; congr 1; ring
  have hH₀_term1 : (L + H) / H * L ≤ 4 * L ^ 2 * lam ^ (1 / (2 * K - 1)) := by
    have hd := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show L + H ≤ 2 * L by linarith) (Nat.cast_nonneg _)) (by positivity)).trans_eq
      (by ring : (2 * L / H) * L = 2 * L ^ 2 / H)
    refine hd.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith : H₀ / 2 ≤ H)).trans_eq ?_)
    rw [div_div_eq_mul_div, div_eq_mul_inv, show H₀⁻¹ = lam ^ (1 / (2 * K - 1)) by
      dsimp [H₀]; rw [← Real.rpow_neg hlam.le, neg_neg]]; ring
  have hH₀_term2 : (H : ℝ) ^ α * lam ^ α ≤ lam ^ (1 / (2 * K - 1)) := by
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hH_le_H₀ hα_pos.le)
      (Real.rpow_nonneg hlam.le _)).trans_eq ?_
    dsimp [H₀, α]; rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
    congr 1; field_simp [h2K_pos.ne', hK1_ne]; ring
  have hH₀_term3 : (H : ℝ) ^ (-α) * lam ^ (-α) ≤ 2 * lam ^ (-(1 / (2 * K - 1))) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : H₀ / 2 ≤ H)
      (by linarith : -α ≤ 0)
    have h2 : (2 : ℝ) ^ α ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by dsimp [α]; rw [div_le_one h2K2_pos]; linarith)).trans_eq (Real.rpow_one 2)
    calc _ ≤ (H₀ / 2) ^ (-α) * lam ^ (-α) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlam.le _)
      _ = (2 : ℝ) ^ α * (H₀ ^ (-α) * lam ^ (-α)) := by
          rw [Real.div_rpow hH₀_pos.le zero_le_two, Real.rpow_neg hH₀_pos.le,
            Real.rpow_neg zero_le_two, div_inv_eq_mul]; ring
      _ ≤ 2 * lam ^ (-(1 / (2 * K - 1))) := by
          rw [show H₀ ^ (-α) * lam ^ (-α) = lam ^ (-(1 / (2 * K - 1))) by
            dsimp [H₀, α]; rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
            congr 1; field_simp [h2K_pos.ne', hK1_ne]; ring]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hoff_diag : (2 * (L + H) / H) * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
        (∑ n ∈ Finset.Ioc M (N - r), stdExp (f (n + r)) * star (stdExp (f n))).re ≤
      4 * 28 * h * L ^ 2 * lam ^ (1 / (2 * K - 1)) +
        16 * 28 * h * L ^ (2 - 2 / K) * lam ^ (-(1 / (2 * K - 1))) := by
    have hc : 2 * (L + H) / H ≤ 4 * L / H :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hLp : 0 < L := by dsimp [L]; exact_mod_cast Nat.sub_pos_of_lt hMN
    have hL2 : L * L ^ (1 - 2 / K) = L ^ (2 - 2 / K) := by
      conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hLp]; congr 1; ring
    calc _ ≤ (4 * L / H) * (28 * h * (L * H * (H : ℝ) ^ α * lam ^ α +
              2 * L ^ (1 - 2 / K) * (H : ℝ) ^ (1 - α) * lam ^ (-α))) :=
          (mul_le_mul_of_nonneg_left hsum_full (by positivity)).trans
            (mul_le_mul_of_nonneg_right hc (by positivity))
      _ = 4 * 28 * h * L ^ 2 * ((H : ℝ) ^ α * lam ^ α) +
            8 * 28 * h * L ^ (2 - 2 / K) * ((H : ℝ) ^ (-α) * lam ^ (-α)) := by
          calc _ = 4 * 28 * h * L ^ 2 * ((H : ℝ) ^ α * lam ^ α) * ((H : ℝ) / H) +
                  8 * 28 * h * (L * L ^ (1 - 2 / K)) * (((H : ℝ) ^ (1 - α) / H) * lam ^ (-α)) := by
                ring
            _ = _ := by rw [div_self (by positivity : (H : ℝ) ≠ 0), mul_one, hH_split, hL2]
      _ ≤ 4 * 28 * h * L ^ 2 * lam ^ (1 / (2 * K - 1)) +
            8 * 28 * h * L ^ (2 - 2 / K) * (2 * lam ^ (-(1 / (2 * K - 1)))) := by gcongr
      _ = _ := by ring
  have hsq_bound : ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ^ 2 ≤
      (28 * h * (L * lam ^ (1 / (2 * (2 : ℝ) ^ m - 2)) +
        L ^ (1 - 2 / (2 : ℝ) ^ m) * lam ^ (-(1 / (2 * (2 : ℝ) ^ m - 2))))) ^ 2 := by
    have h2K_eq : (2 : ℝ) ^ m = 2 * K := by
      dsimp [K]; rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    set A := L * lam ^ (1 / (2 * (2 : ℝ) ^ m - 2))
    set B := L ^ (1 - 2 / (2 : ℝ) ^ m) * lam ^ (-(1 / (2 * (2 : ℝ) ^ m - 2)))
    have hAs : A ^ 2 = L ^ 2 * lam ^ (1 / (2 * K - 1)) := by
      dsimp [A]; rw [mul_pow, ← Real.rpow_mul_natCast hlam.le, Nat.cast_ofNat, h2K_eq]
      congr 2; field_simp [h2K_pos.ne']
    have hBs : B ^ 2 = L ^ (2 - 2 / K) * lam ^ (-(1 / (2 * K - 1))) := by
      dsimp [B]; rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_mul_natCast hlam.le, Nat.cast_ofNat, h2K_eq]
      congr 2 <;> [field_simp [show K ≠ 0 by positivity]; field_simp [h2K_pos.ne']]
    have hv : ‖∑ m ∈ Finset.Ioc M N, stdExp (f (m : ℝ))‖ ^ 2 ≤
        (L + H) / H * L + (2 * (L + H) / H) * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
          (∑ m ∈ Finset.Ioc M (N - r), stdExp (f ((m : ℝ) + r)) * star (stdExp (f m))).re := by
      simpa [L, hdiag, Nat.cast_add] using
        norm_sum_Ioc_nat_sq_le_weylVanDerCorput (M₁ := M) (M₂ := N) (ξ := fun n ↦ stdExp (f n)) hH
    have hs1 : ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ^ 2 ≤ (4 + 4 * 28 * h) * A ^ 2 +
        (16 * 28 * h) * B ^ 2 := by rw [hAs, hBs]; linarith [hv, hH₀_term1, hoff_diag]
    have hs2 : (4 + 4 * 28 * h) * A ^ 2 + (16 * 28 * h) * B ^ 2 ≤
        (28 * h) ^ 2 * (A ^ 2 + B ^ 2) := by
      rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg A))
        (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg B))
    have hss : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by
      have hc : 0 ≤ 2 * A * B := by positivity
      linarith [add_sq A B]
    exact hs1.trans (hs2.trans ((mul_le_mul_of_nonneg_left hss (sq_nonneg (28 * h))).trans_eq
      (by rw [← mul_pow])))
  exact le_of_sq_le_sq hsq_bound (by positivity)

private lemma norm_sum_Ioc_stdExp_le_kth_deriv_Ioo {k : ℕ} (hk : 2 ≤ k) :
    ∀ {M N : ℕ} {f : ℝ → ℝ} {lam h : ℝ},
      M < N → 0 < lam → 1 ≤ h →
      ContDiffOn ℝ (k : ℕ∞) f (Set.Icc (M : ℝ) (N : ℝ)) →
      (∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ h * lam) →
      ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤
        28 * h * (((N - M : ℕ) : ℝ) * lam ^ (1 / (2 * (2 : ℝ) ^ (k - 1) - 2)) +
          ((N - M : ℕ) : ℝ) ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) *
            lam ^ (-(1 / (2 * (2 : ℝ) ^ (k - 1) - 2)))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro M N f lam h hMN hlam hh hcd hbd
    rw [show (2 : ℝ) * (2 : ℝ) ^ (2 - 1) - 2 = 2 by norm_num,
      show 1 - 2 / (2 : ℝ) ^ (2 - 1) = 0 by norm_num, Real.rpow_zero, one_mul]
    exact norm_sum_Ioc_stdExp_le_second_deriv_Ioo hMN hlam hh hcd hbd
  | succ m hm ih =>
    intro M N f lam h hMN hlam hh hcd hbd
    simpa [Nat.add_sub_cancel] using
      weylVanDerCorput_kth_deriv_step hm hMN hlam hh hcd hbd ih

/-- **Titchmarsh's $k$-th derivative van der Corput exponential sum bound** ($k \ge 2$). -/
private theorem norm_sum_Ioc_stdExp_le_kth_deriv {k M N : ℕ} {f : ℝ → ℝ} {lam h : ℝ}
    (hk : 2 ≤ k) (hMN : M < N) (hlam : 0 < lam) (hh : 1 ≤ h)
    (hcd : ContDiffOn ℝ (k : ℕ∞) f (Set.Icc (M : ℝ) (N : ℝ)))
    (hbd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ h * lam) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤
      28 * h * (((N - M : ℕ) : ℝ) * lam ^ (1 / (2 * (2 : ℝ) ^ (k - 1) - 2)) +
        ((N - M : ℕ) : ℝ) ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) *
          lam ^ (-(1 / (2 * (2 : ℝ) ^ (k - 1) - 2)))) :=
  norm_sum_Ioc_stdExp_le_kth_deriv_Ioo hk hMN hlam hh hcd
    (fun x hx ↦ hbd x ⟨hx.1.le, hx.2.le⟩)

/-- **Real-interval $k$-th derivative van der Corput exponential sum bound** ($k \ge 2$). -/
theorem norm_sum_Ioc_floor_stdExp_le_kth_deriv {k : ℕ} {a b : ℝ} {f : ℝ → ℝ} {lam h : ℝ}
    (hk : 2 ≤ k) (ha : 0 ≤ a) (hab : 1 ≤ b - a) (hlam : 0 < lam) (hh : 1 ≤ h)
    (hcd : ContDiffOn ℝ (k : ℕ∞) f (Set.Icc a b))
    (hbd : ∀ x ∈ Set.Icc a b,
      lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ h * lam) :
    ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, stdExp (f n)‖ ≤
      57 * h * ((b - a) * lam ^ (1 / (2 * (2 : ℝ) ^ (k - 1) - 2)) +
        (b - a) ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) *
          lam ^ (-(1 / (2 * (2 : ℝ) ^ (k - 1) - 2)))) := by
  set K : ℝ := (2 : ℝ) ^ (k - 1)
  have hK_ge2 : 2 ≤ K := by
    simpa [K] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k - 1))
  have h1_sub_nn : 0 ≤ 1 - 2 / K := by
    have hd : 2 / K ≤ 1 := (div_le_one (by positivity)).mpr hK_ge2; linarith
  have hexp_pos : 0 < 1 / (2 * K - 2) := div_pos one_pos (by linarith)
  have hge1_rhs : 1 ≤ (b - a) * lam ^ (1 / (2 * K - 2)) +
      (b - a) ^ (1 - 2 / K) * lam ^ (-(1 / (2 * K - 2))) := by
    have hbp : 1 ≤ (b - a) ^ (1 - 2 / K) := Real.one_le_rpow hab h1_sub_nn
    rcases le_or_gt 1 lam with h1 | h1
    · have := one_le_mul_of_one_le_of_one_le hab (Real.one_le_rpow h1 hexp_pos.le)
      linarith [show 0 ≤ (b - a) ^ (1 - 2 / K) * lam ^ (-(1 / (2 * K - 2))) by positivity]
    · have := one_le_mul_of_one_le_of_one_le hbp
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam h1.le (neg_nonpos.mpr hexp_pos.le))
      linarith [show 0 ≤ (b - a) * lam ^ (1 / (2 * K - 2)) by positivity]
  set M₀ : ℕ := ⌊a⌋₊; set N : ℕ := ⌊b⌋₊; set M : ℕ := M₀ + 1
  have hM_gt : a < M := by dsimp [M, M₀]; push_cast; exact Nat.lt_floor_add_one a
  have hM_le_N : M ≤ N := by
    refine Nat.le_floor ?_; dsimp [M, M₀]; push_cast; linarith [Nat.floor_le ha]
  rcases eq_or_lt_of_le hM_le_N with hMN | hM_lt_N
  · have hcard : ‖∑ n ∈ Finset.Ioc M₀ N, stdExp (f n)‖ ≤ 1 := by
      rw [show Finset.Ioc M₀ N = {M} by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; dsimp [M] at *; omega]
      simp
    nlinarith [hge1_rhs, hh]
  have hN_le : (N : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hsub_Icc : Set.Icc (M : ℝ) N ⊆ Set.Icc a b := Set.Icc_subset_Icc hM_gt.le hN_le
  rw [show Finset.Ioc M₀ N = insert M (Finset.Ioc M N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega,
    Finset.sum_insert (by simp)]
  have htri : ‖stdExp (f M) + ∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ := (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  have hbd' := norm_sum_Ioc_stdExp_le_kth_deriv hk hM_lt_N hlam hh (hcd.mono hsub_Icc)
    fun x hx ↦ hbd x (hsub_Icc hx)
  have hL_le : ((N - M : ℕ) : ℝ) ≤ b - a := by rw [Nat.cast_sub hM_le_N]; linarith
  have hL_pow := Real.rpow_le_rpow (Nat.cast_nonneg _) hL_le h1_sub_nn
  have hmono : 28 * h * (((N - M : ℕ) : ℝ) * lam ^ (1 / (2 * K - 2)) +
        ((N - M : ℕ) : ℝ) ^ (1 - 2 / K) * lam ^ (-(1 / (2 * K - 2)))) ≤
      28 * h * ((b - a) * lam ^ (1 / (2 * K - 2)) +
        (b - a) ^ (1 - 2 / K) * lam ^ (-(1 / (2 * K - 2)))) := by gcongr
  nlinarith [htri, hbd', hmono, hge1_rhs, hh]
end HigherDeriv
/-! ### Fractional-power exponential sum corollaries and sanity checks -/
section FractionalPowerCorollaries
private lemma dyadic_rpow_lam_min {B α : ℝ} {k : ℕ} (hB : 0 < B) (hαk : α ≤ (k : ℝ)) :
    (∏ i ∈ Finset.range k, |α - (i : ℝ)|) *
      min (B ^ (α - (k : ℝ))) ((2 * B) ^ (α - (k : ℝ))) =
    ((∏ i ∈ Finset.range k, |α - (i : ℝ)|) * (2 : ℝ) ^ (α - (k : ℝ))) * B ^ (α - (k : ℝ)) := by
  rw [min_eq_right (Real.rpow_le_rpow_of_nonpos hB (by linarith) (by linarith)),
    Real.mul_rpow zero_le_two hB.le]; ring

private lemma dyadic_rpow_factor {B C a b p e : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (he : a + b * p = e) : B ^ a * (C * B ^ b) ^ p = C ^ p * B ^ e := by
  rw [Real.mul_rpow hC (Real.rpow_nonneg hB.le _), ← Real.rpow_mul hB.le,
    ← mul_assoc, mul_comm (B ^ a), mul_assoc, ← Real.rpow_add hB, he]

/-- Dyadic van der Corput $k$-th derivative bound for $c x^\alpha$ on $[B, 2B]$. -/
theorem norm_sum_Ioc_floor_stdExp_const_mul_rpow_le {k : ℕ} {c α δ B : ℝ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (hδ0 : 0 < δ) (hδ : ∀ i < k, δ ≤ |α - (i : ℝ)|) (hB : 1 ≤ B) :
    let lam : ℝ := |c| * (∏ i ∈ Finset.range k, |α - (i : ℝ)|) *
      min (B ^ (α - (k : ℝ))) ((2 * B) ^ (α - (k : ℝ)))
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊2 * B⌋₊, stdExp (c * (n : ℝ) ^ α)‖ ≤
      57 * (2 : ℝ) ^ |α - (k : ℝ)| *
        (B * lam ^ (1 / (2 * (2 : ℝ) ^ (k - 1) - 2)) +
          B ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) * lam ^ (-(1 / (2 * (2 : ℝ) ^ (k - 1) - 2)))) := by
  have hB_pos : 0 < B := by linarith
  obtain ⟨hlam, hh, hbd⟩ := Real.abs_iteratedDeriv_const_mul_rpow_bounds (k := k)
    (a := B) (b := 2 * B) hc hδ0 hδ hB_pos (by linarith)
  rw [show 2 * B / B = 2 by field_simp [hB_pos.ne']] at hh hbd
  have hcd : ContDiffOn ℝ (k : ℕ∞) (fun t : ℝ ↦ c * t ^ α) (Set.Icc B (2 * B)) :=
    ((Real.contDiffOn_const_mul_rpow_Ici c α hB_pos).mono
      (fun _ (hx : _ ∈ Set.Icc B (2 * B)) ↦ hx.1)).of_le le_top
  simpa [show 2 * B - B = B by ring] using norm_sum_Ioc_floor_stdExp_le_kth_deriv
    (k := k) (a := B) (b := 2 * B) hk hB_pos.le (by linarith) hlam hh hcd hbd

/-- Concrete third-derivative sanity check ($k = 3$): bound for $e(n^{3/2})$ on $[B, 2B]$. -/
theorem norm_sum_Ioc_floor_stdExp_rpow_three_halves_le {B : ℝ} (hB : 1 ≤ B) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊2 * B⌋₊, stdExp ((n : ℝ) ^ (3 / 2 : ℝ))‖ ≤
      57 * (2 : ℝ) ^ (3 / 2 : ℝ) *
        (((3 / 8 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (1 / 6 : ℝ) +
          ((3 / 8 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (-(1 / 6 : ℝ))) * B ^ (3 / 4 : ℝ) := by
  have hB_pos : 0 < B := by linarith
  have hgen := norm_sum_Ioc_floor_stdExp_const_mul_rpow_le (k := 3) (c := 1) (α := 3 / 2)
    (δ := 1 / 2) (by decide) one_ne_zero (by norm_num)
    (fun (i : ℕ) hi ↦ by interval_cases i <;> norm_num) hB
  simp only [one_mul, abs_one] at hgen
  rw [dyadic_rpow_lam_min hB_pos (by norm_num),
    show ∏ i ∈ Finset.range 3, |(3 / 2 : ℝ) - (i : ℝ)| = 3 / 8 by norm_num [Finset.prod_range_succ],
    show |(3 / 2 : ℝ) - ((3 : ℕ) : ℝ)| = 3 / 2 by norm_num,
    show (3 / 2 : ℝ) - ((3 : ℕ) : ℝ) = -(3 / 2 : ℝ) by norm_num,
    show (1 : ℝ) / (2 * (2 : ℝ) ^ (3 - 1) - 2) = 1 / 6 by norm_num,
    show 1 - 2 / (2 : ℝ) ^ (3 - 1) = 1 / 2 by norm_num] at hgen
  set C₀ : ℝ := (3 / 8 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ))
  have ht1 : B * (C₀ * B ^ (-(3 / 2 : ℝ))) ^ (1 / 6 : ℝ) = C₀ ^ (1 / 6 : ℝ) * B ^ (3 / 4 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one B]
    exact dyadic_rpow_factor hB_pos (by positivity) (by norm_num)
  have ht2 : B ^ (1 / 2 : ℝ) * (C₀ * B ^ (-(3 / 2 : ℝ))) ^ (-(1 / 6 : ℝ)) =
      C₀ ^ (-(1 / 6 : ℝ)) * B ^ (3 / 4 : ℝ) :=
    dyadic_rpow_factor hB_pos (by positivity) (by norm_num)
  refine hgen.trans_eq ?_; rw [ht1, ht2]; ring

/-- Concrete second-derivative sanity check ($k = 2$): bound for $e(n^{1/2})$ on $[B, 2B]$. -/
theorem norm_sum_Ioc_floor_stdExp_rpow_one_half_le {B : ℝ} (hB : 1 ≤ B) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊2 * B⌋₊, stdExp ((n : ℝ) ^ (1 / 2 : ℝ))‖ ≤
      57 * (2 : ℝ) ^ (3 / 2 : ℝ) *
        ((2 : ℝ) ^ (-(7 / 4 : ℝ)) * B ^ (1 / 4 : ℝ) + (2 : ℝ) ^ (7 / 4 : ℝ) * B ^ (3 / 4 : ℝ)) := by
  have hB_pos : 0 < B := by linarith
  have hgen := norm_sum_Ioc_floor_stdExp_const_mul_rpow_le (k := 2) (c := 1) (α := 1 / 2)
    (δ := 1 / 2) le_rfl one_ne_zero (by norm_num)
    (fun (i : ℕ) hi ↦ by interval_cases i <;> norm_num) hB
  simp only [one_mul, abs_one] at hgen
  have h4 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (-(7 / 2 : ℝ)) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    congr 1; norm_num
  rw [dyadic_rpow_lam_min hB_pos (by norm_num),
    show ∏ i ∈ Finset.range 2, |(1 / 2 : ℝ) - (i : ℝ)| = 1 / 4 by norm_num [Finset.prod_range_succ],
    show |(1 / 2 : ℝ) - ((2 : ℕ) : ℝ)| = 3 / 2 by norm_num,
    show (1 / 2 : ℝ) - ((2 : ℕ) : ℝ) = -(3 / 2 : ℝ) by norm_num, h4,
    show (1 : ℝ) / (2 * (2 : ℝ) ^ (2 - 1) - 2) = 1 / 2 by norm_num,
    show 1 - 2 / (2 : ℝ) ^ (2 - 1) = 0 by norm_num, Real.rpow_zero, one_mul] at hgen
  have h2n : 0 ≤ (2 : ℝ) ^ (-(7 / 2 : ℝ)) := Real.rpow_nonneg zero_le_two _
  have ht1 : B * ((2 : ℝ) ^ (-(7 / 2 : ℝ)) * B ^ (-(3 / 2 : ℝ))) ^ (1 / 2 : ℝ) =
      (2 : ℝ) ^ (-(7 / 4 : ℝ)) * B ^ (1 / 4 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one B]
    rw [dyadic_rpow_factor (e := 1 / 4) hB_pos h2n (by norm_num), ← Real.rpow_mul zero_le_two]
    congr 1; norm_num
  have ht2 : ((2 : ℝ) ^ (-(7 / 2 : ℝ)) * B ^ (-(3 / 2 : ℝ))) ^ (-(1 / 2 : ℝ)) =
      (2 : ℝ) ^ (7 / 4 : ℝ) * B ^ (3 / 4 : ℝ) := by
    have h0 := dyadic_rpow_factor (B := B) (C := (2 : ℝ) ^ (-(7 / 2 : ℝ)))
      (a := 0) (b := -(3 / 2 : ℝ)) (p := -(1 / 2 : ℝ)) (e := 3 / 4) hB_pos h2n (by norm_num)
    simp only [Real.rpow_zero, one_mul] at h0; rw [h0, ← Real.rpow_mul zero_le_two]
    congr 1; norm_num
  refine hgen.trans_eq ?_; rw [ht1, ht2]
end FractionalPowerCorollaries
end CircleMethod
