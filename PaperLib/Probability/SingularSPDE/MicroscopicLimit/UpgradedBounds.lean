module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.TimeDiagBounds

/-!
# Covariation Dominance and Upgraded Rosenthal/L² Wrappers

This module proves the AM-GM finite-range covariation dominance bounds and specializes the
time-diagonal $L^2$ orthogonality and continuous-time Rosenthal inequalities to
`IsUpgradedMicroscopicHeat`.

## Main results

* `cov_diag_sum_le_of_upgraded`, `cov_abs_sum_le_of_upgraded`: AM-GM finite-range covariation
  dominance bounds.
* `jointMeasurable_Z'_of_upgraded`: joint measurability of `Z'` on `Icc a b × Ω`.
* `integral_pathwiseKernelIntegral_rosenthal_of_upgraded`: specialized time-diagonal Rosenthal
  bound for `IsUpgradedMicroscopicHeat`.
* `integral_pathwiseKernelIntegral_sq_le_of_upgraded`: specialized time-diagonal $L^2$
  kernel-integral orthogonality bound for `IsUpgradedMicroscopicHeat`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section CovariationDominance

private lemma card_filter_abs_sub_le (S : Finset ℤ) (x : ℤ) (R : ℕ) :
    ((S.filter fun y ↦ |x - y| ≤ (R : ℤ)).card : ℝ) ≤ 2 * (R : ℝ) + 1 := by
  have hsub : S.filter (fun y ↦ |x - y| ≤ (R : ℤ)) ⊆ Finset.Icc (x - R) (x + R) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_Icc]
    have hab := abs_le.mp hy.2
    omega
  have hcard : (S.filter fun y ↦ |x - y| ≤ (R : ℤ)).card ≤ 2 * R + 1 := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega
  exact_mod_cast hcard

/-- AM-GM finite-range covariation bound for weighted sums
$\sum_{x,y \in S} K(x) K(y) \gamma(u, x, y)$. -/
theorem cov_diag_sum_le_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (_hN : 1 ≤ N) {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T))
    (S : Finset ℤ) (K : ℤ → ℝ) (om : Ω) :
    ∑ x ∈ S, ∑ y ∈ S, K x * K y * microscopicCovDensity lam N Z' E' u x y om ≤
      (lam ^ 2 + C_E * (2 * (R : ℝ) + 1)) * (N : ℝ)⁻¹ *
        ∑ x ∈ S, (K x * Z' u x om) ^ 2 := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hdiag : ∑ x ∈ S, ∑ y ∈ S, K x * K y *
      (if x = y then lam ^ 2 * (N : ℝ)⁻¹ * (Z' u x om) ^ 2 else 0) =
      lam ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ S, (K x * Z' u x om) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [Ne.symm hyx]) (fun hxS ↦ absurd hx hxS)]
    simp only [↓reduceIte]; ring
  have hoff : ∑ x ∈ S, ∑ y ∈ S, K x * K y * E' u x y om ≤
      C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * ∑ x ∈ S, (K x * Z' u x om) ^ 2 := by
    let A : ℤ → ℝ := fun x ↦ K x * Z' u x om
    have hpt : ∀ x ∈ S, ∀ y ∈ S, K x * K y * E' u x y om ≤
        if |x - y| ≤ (R : ℤ) then
          C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) * (A x ^ 2 + A y ^ 2) else 0 := fun x _ y _ ↦ by
      by_cases hR : |x - y| ≤ (R : ℤ)
      · simp only [hR, ↓reduceIte]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        calc |K x| * |K y| * |E' u x y om|
            ≤ |K x| * |K y| * (C_E * (N : ℝ)⁻¹ * |Z' u x om| * |Z' u y om|) :=
              mul_le_mul_of_nonneg_left (hU.E'_bd om x y u hu)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = C_E * (N : ℝ)⁻¹ * (|A x| * |A y|) := by
              dsimp only [A]; rw [abs_mul (K x), abs_mul (K y)]; ring
          _ ≤ C_E * (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * (A x ^ 2 + A y ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCE hN_nn)
              nlinarith [sq_nonneg (|A x| - |A y|), sq_abs (A x), sq_abs (A y)]
          _ = C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) * (A x ^ 2 + A y ^ 2) := by ring
      · simp only [hR, ↓reduceIte, hU.E'_range om x y (lt_of_not_ge hR) u hu, mul_zero, le_rfl]
    refine (Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpt x hx y hy).trans ?_
    have hterm : ∀ x y : ℤ,
        (if |x - y| ≤ (R : ℤ) then
          C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) * (A x ^ 2 + A y ^ 2) else 0) =
        C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
          ((if |x - y| ≤ (R : ℤ) then A x ^ 2 else 0) +
           (if |x - y| ≤ (R : ℤ) then A y ^ 2 else 0)) := fun x y ↦ by
      split_ifs <;> ring
    have hsplit : ∑ x ∈ S, ∑ y ∈ S,
        (if |x - y| ≤ (R : ℤ) then
          C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) * (A x ^ 2 + A y ^ 2) else 0) =
        C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
          ((∑ x ∈ S, ∑ y ∈ S, if |x - y| ≤ (R : ℤ) then A x ^ 2 else 0) +
           (∑ x ∈ S, ∑ y ∈ S, if |x - y| ≤ (R : ℤ) then A y ^ 2 else 0)) := by
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsplit]
    have hsum1 : ∑ x ∈ S, ∑ y ∈ S, (if |x - y| ≤ (R : ℤ) then A x ^ 2 else 0) ≤
        (2 * (R : ℝ) + 1) * ∑ x ∈ S, A x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_filter_abs_sub_le S x R) (sq_nonneg _)
    have hsum2 : ∑ x ∈ S, ∑ y ∈ S, (if |x - y| ≤ (R : ℤ) then A y ^ 2 else 0) ≤
        (2 * (R : ℝ) + 1) * ∑ y ∈ S, A y ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have heq_f : ∑ x ∈ S, (if |x - y| ≤ (R : ℤ) then A y ^ 2 else 0) =
          ∑ x ∈ S.filter (fun x ↦ |y - x| ≤ (R : ℤ)), A y ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [abs_sub_comm]
      rw [heq_f, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_filter_abs_sub_le S y R) (sq_nonneg _)
    calc C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
          ((∑ x ∈ S, ∑ y ∈ S, if |x - y| ≤ (R : ℤ) then A x ^ 2 else 0) +
           (∑ x ∈ S, ∑ y ∈ S, if |x - y| ≤ (R : ℤ) then A y ^ 2 else 0))
        ≤ C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
            ((2 * (R : ℝ) + 1) * ∑ x ∈ S, A x ^ 2 +
              (2 * (R : ℝ) + 1) * ∑ x ∈ S, A x ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
      _ = C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * ∑ x ∈ S, (K x * Z' u x om) ^ 2 := by
          dsimp only [A]; ring
  calc ∑ x ∈ S, ∑ y ∈ S, K x * K y * microscopicCovDensity lam N Z' E' u x y om
      = (∑ x ∈ S, ∑ y ∈ S, K x * K y *
          (if x = y then lam ^ 2 * (N : ℝ)⁻¹ * (Z' u x om) ^ 2 else 0)) +
        ∑ x ∈ S, ∑ y ∈ S, K x * K y * E' u x y om := by
        simp_rw [microscopicCovDensity_def, mul_add, Finset.sum_add_distrib]
    _ ≤ lam ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ S, (K x * Z' u x om) ^ 2 +
          C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * ∑ x ∈ S, (K x * Z' u x om) ^ 2 :=
        add_le_add hdiag.le hoff
    _ = _ := by ring

/-- AM-GM finite-range absolute covariation sum bound
$\sum_{x,y \in S} |\gamma(u, x, y)|$. -/
theorem cov_abs_sum_le_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (_hN : 1 ≤ N) {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T)) (S : Finset ℤ) (om : Ω) :
    ∑ x ∈ S, ∑ y ∈ S, |microscopicCovDensity lam N Z' E' u x y om| ≤
      (lam ^ 2 + C_E * (2 * (R : ℝ) + 1)) * (N : ℝ)⁻¹ * ∑ x ∈ S, Z' u x om ^ 2 := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hdiag : ∑ x ∈ S, ∑ y ∈ S,
      |if x = y then lam ^ 2 * (N : ℝ)⁻¹ * (Z' u x om) ^ 2 else 0| =
      lam ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ S, Z' u x om ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [Ne.symm hyx]) (fun hxS ↦ absurd hx hxS)]
    simp only [↓reduceIte, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hN_nn)
      (sq_nonneg _))]
  have hoff : ∑ x ∈ S, ∑ y ∈ S, |E' u x y om| ≤
      C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * ∑ x ∈ S, Z' u x om ^ 2 := by
    have hpt : ∀ x ∈ S, ∀ y ∈ S, |E' u x y om| ≤
        if |x - y| ≤ (R : ℤ) then
          C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) * (Z' u x om ^ 2 + Z' u y om ^ 2) else 0 :=
      fun x _ y _ ↦ by
        by_cases hR : |x - y| ≤ (R : ℤ)
        · simp only [hR, ↓reduceIte]
          calc |E' u x y om|
              ≤ C_E * (N : ℝ)⁻¹ * |Z' u x om| * |Z' u y om| := hU.E'_bd om x y u hu
            _ = C_E * (N : ℝ)⁻¹ * (|Z' u x om| * |Z' u y om|) := by ring
            _ ≤ C_E * (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * (Z' u x om ^ 2 + Z' u y om ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCE hN_nn)
                nlinarith [sq_nonneg (|Z' u x om| - |Z' u y om|),
                  sq_abs (Z' u x om), sq_abs (Z' u y om)]
            _ = _ := by ring
        · simp only [hR, ↓reduceIte, hU.E'_range om x y (lt_of_not_ge hR) u hu, abs_zero, le_rfl]
    refine (Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpt x hx y hy).trans ?_
    have hterm : ∀ x y : ℤ,
        (if |x - y| ≤ (R : ℤ) then
          C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) * (Z' u x om ^ 2 + Z' u y om ^ 2) else 0) =
        C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
          ((if |x - y| ≤ (R : ℤ) then Z' u x om ^ 2 else 0) +
           (if |x - y| ≤ (R : ℤ) then Z' u y om ^ 2 else 0)) := fun x y ↦ by
      split_ifs <;> ring
    have hsplit : ∑ x ∈ S, ∑ y ∈ S, (if |x - y| ≤ (R : ℤ) then
          C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) * (Z' u x om ^ 2 + Z' u y om ^ 2) else 0) =
        C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
          ((∑ x ∈ S, ∑ y ∈ S, if |x - y| ≤ (R : ℤ) then Z' u x om ^ 2 else 0) +
           (∑ x ∈ S, ∑ y ∈ S, if |x - y| ≤ (R : ℤ) then Z' u y om ^ 2 else 0)) := by
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsplit]
    have hsum1 : ∑ x ∈ S, ∑ y ∈ S, (if |x - y| ≤ (R : ℤ) then Z' u x om ^ 2 else 0) ≤
        (2 * (R : ℝ) + 1) * ∑ x ∈ S, Z' u x om ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_filter_abs_sub_le S x R) (sq_nonneg _)
    have hsum2 : ∑ x ∈ S, ∑ y ∈ S, (if |x - y| ≤ (R : ℤ) then Z' u y om ^ 2 else 0) ≤
        (2 * (R : ℝ) + 1) * ∑ y ∈ S, Z' u y om ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have heq_f : ∑ x ∈ S, (if |x - y| ≤ (R : ℤ) then Z' u y om ^ 2 else 0) =
          ∑ x ∈ S.filter (fun x ↦ |y - x| ≤ (R : ℤ)), Z' u y om ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [abs_sub_comm]
      rw [heq_f, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_filter_abs_sub_le S y R) (sq_nonneg _)
    calc C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
          ((∑ x ∈ S, ∑ y ∈ S, if |x - y| ≤ (R : ℤ) then Z' u x om ^ 2 else 0) +
           (∑ x ∈ S, ∑ y ∈ S, if |x - y| ≤ (R : ℤ) then Z' u y om ^ 2 else 0))
        ≤ C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
            ((2 * (R : ℝ) + 1) * ∑ x ∈ S, Z' u x om ^ 2 +
             (2 * (R : ℝ) + 1) * ∑ x ∈ S, Z' u x om ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
      _ = C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * ∑ x ∈ S, Z' u x om ^ 2 := by ring
  calc ∑ x ∈ S, ∑ y ∈ S, |microscopicCovDensity lam N Z' E' u x y om|
      ≤ ∑ x ∈ S, ∑ y ∈ S,
          (|if x = y then lam ^ 2 * (N : ℝ)⁻¹ * (Z' u x om) ^ 2 else 0| + |E' u x y om|) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ abs_add_le _ _
    _ = (∑ x ∈ S, ∑ y ∈ S,
          |if x = y then lam ^ 2 * (N : ℝ)⁻¹ * (Z' u x om) ^ 2 else 0|) +
          ∑ x ∈ S, ∑ y ∈ S, |E' u x y om| := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ lam ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ S, Z' u x om ^ 2 +
          C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * ∑ x ∈ S, Z' u x om ^ 2 :=
        add_le_add hdiag.le hoff
    _ = _ := by ring

end CovariationDominance

section UpgradedKernelBounds

private lemma isCadlag_restrict_Icc {c d a b : ℝ} (hsub : Icc a b ⊆ Icc c d) (f : ℝ → ℝ)
    (hf : IsCadlag (fun t : Icc c d ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  let incl : Icc a b → Icc c d := fun t ↦ ⟨t.1, hsub t.2⟩
  have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact
    { isRightContinuous := fun u ↦
        (hf.isRightContinuous (incl u)).comp h_incl.continuousWithinAt fun _ hv ↦ hv
      tendsto_nhdsLT := fun u ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (incl u)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }

private lemma continuousWithinAt_Ici_of_isCadlag_loc {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousWithinAt f (Ici t ∩ Icc a b) t := fun V hV ↦ by
  obtain ⟨U, hU_open, h_t, hU_sub⟩ := mem_nhdsWithin.mp
    ((continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous ⟨t, ht⟩)) hV)
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU_open
  exact mem_nhdsWithin.mpr ⟨W, hW_open, h_t,
    fun u ⟨huW, htu, huIcc⟩ ↦ hU_sub (a := ⟨u, huIcc⟩) ⟨huW, htu⟩⟩

private lemma isCadlag_const_mul {a b : ℝ} (c : ℝ) {f : Icc a b → ℝ} (hf : IsCadlag f) :
    IsCadlag (fun t : Icc a b ↦ c * f t) :=
  hf.continuous_comp (continuous_const.mul continuous_id)

private lemma isCadlag_finset_sum {a b : ℝ} {ι : Type*} (S : Finset ι)
    {f : ι → Icc a b → ℝ} (hf : ∀ i ∈ S, IsCadlag (f i)) :
    IsCadlag (fun t : Icc a b ↦ ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (IsCadlag.const : IsCadlag (fun _ : Icc a b ↦ (0 : ℝ)))
  | @insert i S hi ih =>
    have h1 := hf i (Finset.mem_insert_self i S)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    convert h1.add h2 using 1
    ext t
    simp [Finset.sum_insert hi]

private lemma isCadlag_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  have hc : Continuous (fun t : Icc a b ↦ f t.1) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  refine ⟨fun t ↦ hc.continuousAt.continuousWithinAt, fun t ↦ ⟨f t.1, ?_⟩⟩
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Joint measurability of `Z'` on `Icc a b × Ω` from `IsUpgradedMicroscopicHeat`. -/
theorem jointMeasurable_Z'_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T) (x : ℤ) :
    Measurable (fun p : Icc a b × Ω ↦ Z' p.1.1 x p.2) :=
  jointMeasurable_of_isCadlag_adapted hab
    (fun t ht ↦ (hU.Z'_sm t (Icc_subset_Icc ha hb ht) x).measurable)
    (fun om ↦ isCadlag_restrict_Icc (Icc_subset_Icc ha hb) (fun t ↦ Z' t x om) (hU.Z'_cad om x))

private lemma stopped_cov_integrable_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (σ : Ω → ℝ) (hσ_mem : ∀ ω, σ ω ∈ Icc a b)
    (hσ_st : IsStoppingTime (ℱ.ambientNullAugmentation μ).rightCont
      (fun ω ↦ (σ ω : WithTop ℝ)))
    {t : ℝ} (ht : t ∈ Icc a b) (x y : ℤ) :
    Integrable (fun ω ↦ ∫ u in a..min t (σ ω),
      microscopicCovDensity lam N Z' E' u x y ω) μ := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let T_N : ℝ := (N : ℝ) ^ 2 * T
  let M' := microscopicHeatMartingale α Z' D'
  let γ := microscopicCovDensity lam N Z' E'
  let B' := microscopicBracketMartingale α lam N Z' D' E'
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) T_N := Icc_subset_Icc ha hb
  have ha_TN : a ∈ Icc (0 : ℝ) T_N := hIcc ⟨le_rfl, hab⟩
  have hb_TN : b ∈ Icc (0 : ℝ) T_N := hIcc ⟨hab, le_rfl⟩
  have hM_stop : ∀ z : ℤ, MemLp (fun ω ↦ M' (min t (σ ω)) z ω) 2 μ := fun z ↦
    (DiscreteHeat.martingaleOn_stopped_of_rightContinuous_memLp hab one_le_two
      (fun τ hτ ↦ hU.M'_sm τ (hIcc hτ) z) (hU.M'_lp2 b hb_TN z)
      (fun s hs τ hτ hst ↦ hU.M'_mg s (hIcc hs) τ (hIcc hτ) hst z)
      (.of_forall fun ω τ hτ ↦ continuousWithinAt_Ici_of_isCadlag_loc
        (isCadlag_restrict_Icc hIcc (fun τ ↦ M' τ z ω) (hU.M'_cad ω z)) hτ)
      hσ_mem hσ_st).2.1 t ht
  let B_shift : ℝ → Ω → ℝ := fun τ ω ↦
    (B' x y τ ω - B' x y a ω) - M' a x ω * (M' τ y ω - M' a y ω) -
      M' a y ω * (M' τ x ω - M' a x ω)
  have hB_sm : ∀ τ ∈ Icc a b, StronglyMeasurable[𝒢 τ] (B_shift τ) := fun τ hτ ↦ by
    have hle : 𝒢 a ≤ 𝒢 τ := 𝒢.mono hτ.1
    exact (((hU.B'_sm τ (hIcc hτ) x y).sub ((hU.B'_sm a ha_TN x y).mono hle)).sub
      (((hU.M'_sm a ha_TN x).mono hle).mul ((hU.M'_sm τ (hIcc hτ) y).sub
        ((hU.M'_sm a ha_TN y).mono hle)))).sub
      (((hU.M'_sm a ha_TN y).mono hle).mul ((hU.M'_sm τ (hIcc hτ) x).sub
        ((hU.M'_sm a ha_TN x).mono hle)))
  have hB_lp : ∀ τ ∈ Icc a b, MemLp (B_shift τ) 1 μ := fun τ hτ ↦
    memLp_one_iff_integrable.mpr ((((hU.B'_int τ (hIcc hτ) x y).sub (hU.B'_int a ha_TN x y)).sub
      ((hU.M'_lp2 a ha_TN x).integrable_mul ((hU.M'_lp2 τ (hIcc hτ) y).sub
        (hU.M'_lp2 a ha_TN y)))).sub
      ((hU.M'_lp2 a ha_TN y).integrable_mul ((hU.M'_lp2 τ (hIcc hτ) x).sub
        (hU.M'_lp2 a ha_TN x))))
  have hB_mg : ∀ s ∈ Icc a b, ∀ τ ∈ Icc a b, s ≤ τ →
      μ[B_shift τ | 𝒢 s] =ᵐ[μ] B_shift s :=
    fun s hs τ hτ hst ↦ by
      have hle : 𝒢 a ≤ 𝒢 s := 𝒢.mono hs.1
      have h1 : μ[fun ω ↦ B' x y τ ω - B' x y a ω | 𝒢 s] =ᵐ[μ]
          fun ω ↦ B' x y s ω - B' x y a ω :=
        (condExp_sub (hU.B'_int τ (hIcc hτ) x y) (hU.B'_int a ha_TN x y) (𝒢 s)).trans
          ((hU.B'_mg s (hIcc hs) τ (hIcc hτ) hst x y).sub (EventuallyEq.of_eq
            (condExp_of_stronglyMeasurable (𝒢.le s) ((hU.B'_sm a ha_TN x y).mono hle)
              (hU.B'_int a ha_TN x y))))
      have h2 : μ[fun ω ↦ M' a x ω * (M' τ y ω - M' a y ω) | 𝒢 s] =ᵐ[μ]
          fun ω ↦ M' a x ω * (M' s y ω - M' a y ω) := by
        have hint : Integrable (fun ω ↦ M' a x ω * (M' τ y ω - M' a y ω)) μ :=
          (hU.M'_lp2 a ha_TN x).integrable_mul ((hU.M'_lp2 τ (hIcc hτ) y).sub
            (hU.M'_lp2 a ha_TN y))
        have hce := condExp_mul_of_aestronglyMeasurable_left
          ((hU.M'_sm a ha_TN x).aestronglyMeasurable.mono hle) hint
          (((hU.M'_lp2 τ (hIcc hτ) y).sub (hU.M'_lp2 a ha_TN y)).integrable one_le_two)
        have hm := (condExp_sub ((hU.M'_lp2 τ (hIcc hτ) y).integrable one_le_two)
          ((hU.M'_lp2 a ha_TN y).integrable one_le_two) (𝒢 s)).trans
          ((hU.M'_mg s (hIcc hs) τ (hIcc hτ) hst y).sub (EventuallyEq.of_eq
            (condExp_of_stronglyMeasurable (𝒢.le s) ((hU.M'_sm a ha_TN y).mono hle)
              ((hU.M'_lp2 a ha_TN y).integrable one_le_two))))
        filter_upwards [hce, hm] with ω h1ω h2ω
        exact h1ω.trans (congrArg (M' a x ω * ·) h2ω)
      have h3 : μ[fun ω ↦ M' a y ω * (M' τ x ω - M' a x ω) | 𝒢 s] =ᵐ[μ]
          fun ω ↦ M' a y ω * (M' s x ω - M' a x ω) := by
        have hint : Integrable (fun ω ↦ M' a y ω * (M' τ x ω - M' a x ω)) μ :=
          (hU.M'_lp2 a ha_TN y).integrable_mul ((hU.M'_lp2 τ (hIcc hτ) x).sub
            (hU.M'_lp2 a ha_TN x))
        have hce := condExp_mul_of_aestronglyMeasurable_left
          ((hU.M'_sm a ha_TN y).aestronglyMeasurable.mono hle) hint
          (((hU.M'_lp2 τ (hIcc hτ) x).sub (hU.M'_lp2 a ha_TN x)).integrable one_le_two)
        have hm := (condExp_sub ((hU.M'_lp2 τ (hIcc hτ) x).integrable one_le_two)
          ((hU.M'_lp2 a ha_TN x).integrable one_le_two) (𝒢 s)).trans
          ((hU.M'_mg s (hIcc hs) τ (hIcc hτ) hst x).sub (EventuallyEq.of_eq
            (condExp_of_stronglyMeasurable (𝒢.le s) ((hU.M'_sm a ha_TN x).mono hle)
              ((hU.M'_lp2 a ha_TN x).integrable one_le_two))))
        filter_upwards [hce, hm] with ω h1ω h2ω
        exact h1ω.trans (congrArg (M' a y ω * ·) h2ω)
      have hint12 : Integrable (fun ω ↦ (B' x y τ ω - B' x y a ω) -
          M' a x ω * (M' τ y ω - M' a y ω)) μ :=
        ((hU.B'_int τ (hIcc hτ) x y).sub (hU.B'_int a ha_TN x y)).sub
          ((hU.M'_lp2 a ha_TN x).integrable_mul ((hU.M'_lp2 τ (hIcc hτ) y).sub
            (hU.M'_lp2 a ha_TN y)))
      have hint3 : Integrable (fun ω ↦ M' a y ω * (M' τ x ω - M' a x ω)) μ :=
        (hU.M'_lp2 a ha_TN y).integrable_mul ((hU.M'_lp2 τ (hIcc hτ) x).sub
          (hU.M'_lp2 a ha_TN x))
      have hint1 : Integrable (fun ω ↦ B' x y τ ω - B' x y a ω) μ :=
        (hU.B'_int τ (hIcc hτ) x y).sub (hU.B'_int a ha_TN x y)
      have hint2 : Integrable (fun ω ↦ M' a x ω * (M' τ y ω - M' a y ω)) μ :=
        (hU.M'_lp2 a ha_TN x).integrable_mul ((hU.M'_lp2 τ (hIcc hτ) y).sub
          (hU.M'_lp2 a ha_TN y))
      exact (condExp_sub hint12 hint3 (𝒢 s)).trans
        (((condExp_sub hint1 hint2 (𝒢 s)).trans (h1.sub h2)).sub h3)
  have hB_cad : ∀ ω, IsCadlag (fun τ : Icc a b ↦ B_shift τ.1 ω) := fun ω ↦ by
    have hBc := isCadlag_restrict_Icc hIcc (fun τ ↦ B' x y τ ω) (hU.B'_cad ω x y)
    have hMx := isCadlag_restrict_Icc hIcc (fun τ ↦ M' τ x ω) (hU.M'_cad ω x)
    have hMy := isCadlag_restrict_Icc hIcc (fun τ ↦ M' τ y ω) (hU.M'_cad ω y)
    exact ((hBc.sub IsCadlag.const).sub (isCadlag_const_mul _ (hMy.sub IsCadlag.const))).sub
      (isCadlag_const_mul _ (hMx.sub IsCadlag.const))
  have hB_stop_int : Integrable (fun ω ↦ B_shift (min t (σ ω)) ω) μ :=
    memLp_one_iff_integrable.mp
      ((DiscreteHeat.martingaleOn_stopped_of_rightContinuous_memLp hab le_rfl hB_sm
        (hB_lp b ⟨hab, le_rfl⟩) hB_mg
        (.of_forall fun ω τ hτ ↦ continuousWithinAt_Ici_of_isCadlag_loc (hB_cad ω) hτ)
        hσ_mem hσ_st).2.1 t ht)
  have hM_prod_int : Integrable (fun ω ↦
      (M' (min t (σ ω)) x ω - M' a x ω) * (M' (min t (σ ω)) y ω - M' a y ω)) μ :=
    ((hM_stop x).sub (hU.M'_lp2 a ha_TN x)).integrable_mul
      ((hM_stop y).sub (hU.M'_lp2 a ha_TN y))
  refine (hM_prod_int.sub hB_stop_int).congr (.of_forall fun ω ↦ ?_)
  have hmin_mem : min t (σ ω) ∈ Icc a b :=
    ⟨le_min ht.1 (hσ_mem ω).1, min_le_of_left_le ht.2⟩
  have hsplit : (∫ u in (0 : ℝ)..a, γ u x y ω) + (∫ u in a..min t (σ ω), γ u x y ω) =
      ∫ u in (0 : ℝ)..min t (σ ω), γ u x y ω :=
    intervalIntegral.integral_add_adjacent_intervals (hU.cov_int ω x y a ha_TN)
      ((hU.cov_int ω x y (min t (σ ω)) (hIcc hmin_mem)).mono_set (by
        rw [uIcc_of_le (ha.trans hmin_mem.1), uIcc_of_le hmin_mem.1]
        exact Icc_subset_Icc ha le_rfl))
  dsimp only [Pi.sub_apply, B_shift, B', γ]
  rw [microscopicBracketMartingale_def, microscopicBracketMartingale_def]
  change (M' (min t (σ ω)) x ω - M' a x ω) * (M' (min t (σ ω)) y ω - M' a y ω) -
      ((M' (min t (σ ω)) x ω * M' (min t (σ ω)) y ω -
          ∫ u in (0 : ℝ)..min t (σ ω), γ u x y ω) -
        (M' a x ω * M' a y ω - ∫ u in (0 : ℝ)..a, γ u x y ω) -
        M' a x ω * (M' (min t (σ ω)) y ω - M' a y ω) -
        M' a y ω * (M' (min t (σ ω)) x ω - M' a x ω)) =
    ∫ u in a..min t (σ ω), γ u x y ω
  linarith [hsplit]

/-- Specialized time-diagonal Rosenthal bound (`r : ℕ`, power `2 * 2^r`) for
`IsUpgradedMicroscopicHeat`. -/
theorem integral_pathwiseKernelIntegral_rosenthal_of_upgraded
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ) (J : Ω → ℝ) (r : ℕ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hZ_bd : (∀ u ∈ Icc a b, ∀ x ∈ S,
        Integrable (fun om ↦ |Z' u x om| ^ (2 * 2 ^ r)) μ) ∧
      ∃ B ≥ (0 : ℝ), ∀ u ∈ Icc a b, ∀ x ∈ S,
        ∫ om, |Z' u x om| ^ (2 * 2 ^ r) ∂μ ≤ B)
    (hJ_meas : AEStronglyMeasurable J μ) (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_int : Integrable (fun om ↦ J om ^ (2 * 2 ^ r)) μ)
    (hJ_jump : ∀ᵐ om ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ microscopicHeatMartingale α Z' D' u y om)
        (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (microscopicHeatMartingale α Z' D' τ y om - mLeft y)| ≤ J om) :
    let M' := microscopicHeatMartingale α Z' D'
    let M_shift : ℝ → ℤ → Ω → ℝ := fun τ x om ↦ M' τ x om - M' a x om
    let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
    let V : ℝ → Ω → ℝ := fun u om ↦
      C_cov * (N : ℝ)⁻¹ * ∑ x ∈ S, (K u x * Z' u x om) ^ 2
    Integrable (fun om ↦
      |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M_shift t y om)| ^
        (2 * 2 ^ r)) μ ∧
      ∫ om, |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M_shift t y om)| ^
          (2 * 2 ^ r) ∂μ ≤
        DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ om, (∫ u in a..b, V u om) ^ (2 ^ r) ∂μ +
        DiscreteHeat.discreteRosenthalConst r * ∫ om, J om ^ (2 * 2 ^ r) ∂μ := by
  intro M' M_shift C_cov V
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let T_N : ℝ := (N : ℝ) ^ 2 * T
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) T_N := Icc_subset_Icc ha hb
  have ha_TN : a ∈ Icc (0 : ℝ) T_N := hIcc ⟨le_rfl, hab⟩
  have hb_TN : b ∈ Icc (0 : ℝ) T_N := hIcc ⟨hab, le_rfl⟩
  let W : ℝ → Ω → ℝ := fun u om ↦ C_cov * (N : ℝ)⁻¹ * ∑ x ∈ S, Z' u x om ^ 2
  have hC_cov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
  have hK_cont : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b) := fun y hy u hu ↦
    (hK y hy u hu).continuousWithinAt
  have hK_abs_bd : ∃ CK ≥ (0 : ℝ), ∀ y ∈ S, ∀ u ∈ Icc a b, |K u y| ≤ CK := by
    classical
    have hbd : ∀ y ∈ S, ∃ M ≥ (0 : ℝ), ∀ u ∈ Icc a b, |K u y| ≤ M := fun y hy ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image (hK_cont y hy).abs)
      exact ⟨max M 0, le_max_right _ _, fun u hu ↦
        (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
    choose M hM0 hM using hbd
    let bound : ℤ → ℝ := fun y ↦ if hy : y ∈ S then M y hy else 0
    have hbound_nn : ∀ y, 0 ≤ bound y := fun y ↦ by
      dsimp only [bound]; split_ifs with hy
      · exact hM0 y hy
      · exact le_rfl
    refine ⟨∑ y ∈ S, bound y, Finset.sum_nonneg fun y _ ↦ hbound_nn y,
      fun y hy u hu ↦ ?_⟩
    refine (hM y hy u hu).trans ?_
    calc M y hy = bound y := by simp [bound, hy]
      _ ≤ ∑ y' ∈ S, bound y' := Finset.single_le_sum (fun y' _ ↦ hbound_nn y') hy
  obtain ⟨CK, hCK0, hCK⟩ := hK_abs_bd
  have hZ_jm : ∀ x ∈ S, Measurable (fun p : Icc a b × Ω ↦ Z' p.1.1 x p.2) := fun x _ ↦
    jointMeasurable_Z'_of_upgraded hU hab ha hb x
  have hK_jm : ∀ x ∈ S, Measurable (fun p : Icc a b × Ω ↦ K p.1.1 x) := fun x hx ↦
    (continuousOn_iff_continuous_domRestrict.mp (hK_cont x hx)).measurable.comp measurable_fst
  have hV_jm : Measurable (fun p : Icc a b × Ω ↦ V p.1.1 p.2) :=
    (Finset.measurable_sum S fun x hx ↦
      ((hK_jm x hx).mul (hZ_jm x hx)).pow_const 2).const_mul _
  have hW_jm : Measurable (fun p : Icc a b × Ω ↦ W p.1.1 p.2) :=
    (Finset.measurable_sum S fun x hx ↦ (hZ_jm x hx).pow_const 2).const_mul _
  have hV_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ V u.1 om) := fun om ↦ by
    dsimp only [V]
    refine isCadlag_const_mul _ (isCadlag_finset_sum S fun x hx ↦ ?_)
    have h1 : IsCadlag (fun t : Icc a b ↦ K t.1 x * Z' t.1 x om) :=
      (isCadlag_of_continuousOn (hK_cont x hx)).mul
        (isCadlag_restrict_Icc hIcc (fun t ↦ Z' t x om) (hU.Z'_cad om x))
    exact h1.continuous_comp (continuous_pow 2)
  have hW_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ W u.1 om) := fun om ↦ by
    dsimp only [W]
    exact isCadlag_const_mul _ (isCadlag_finset_sum S fun x _ ↦
      (isCadlag_restrict_Icc hIcc (fun t ↦ Z' t x om) (hU.Z'_cad om x)).continuous_comp
        (continuous_pow 2))
  have hV_nn : ∀ om, ∀ u ∈ Icc a b, 0 ≤ V u om := fun om u _ ↦
    mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr (Nat.cast_nonneg N)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hW_nn : ∀ om, ∀ u ∈ Icc a b, 0 ≤ W u om := fun om u _ ↦
    mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr (Nat.cast_nonneg N)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨hZ_int_p, B, hB0, hZ_bd_p⟩ := hZ_bd
  have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hsum_int : ∀ u ∈ Icc a b,
      Integrable (fun om ↦ (∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r)) μ ∧
      ∫ om, (∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r) ∂μ ≤
        ((S.card : ℝ) ^ (2 ^ r + 1)) * B := fun u hu ↦ by
    have hS_pow : ∀ om, (∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r) ≤
        (S.card : ℝ) ^ (2 ^ r) * ∑ x ∈ S, |Z' u x om| ^ (2 * 2 ^ r) := fun om ↦ by
      by_cases hS : S.Nonempty
      · have hle : ∑ x ∈ S, Z' u x om ^ 2 ≤ (S.card : ℝ) *
            (Finset.sup' S hS fun x ↦ Z' u x om ^ 2) := by
          calc ∑ x ∈ S, Z' u x om ^ 2
              ≤ ∑ _x ∈ S, (Finset.sup' S hS fun x ↦ Z' u x om ^ 2) :=
                Finset.sum_le_sum fun x hx ↦ Finset.le_sup' (fun x ↦ Z' u x om ^ 2) hx
            _ = (S.card : ℝ) * (Finset.sup' S hS fun x ↦ Z' u x om ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        calc (∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r)
            ≤ ((S.card : ℝ) * (Finset.sup' S hS fun x ↦ Z' u x om ^ 2)) ^ (2 ^ r) :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle _
          _ = (S.card : ℝ) ^ (2 ^ r) * (Finset.sup' S hS fun x ↦ Z' u x om ^ 2) ^ (2 ^ r) := by
              rw [mul_pow]
          _ ≤ (S.card : ℝ) ^ (2 ^ r) * ∑ x ∈ S, |Z' u x om| ^ (2 * 2 ^ r) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              obtain ⟨x₀, hx₀, hmax⟩ :=
                Finset.exists_mem_eq_sup' hS fun x ↦ Z' u x om ^ 2
              rw [hmax]
              calc (Z' u x₀ om ^ 2) ^ (2 ^ r)
                  = |Z' u x₀ om| ^ (2 * 2 ^ r) := by
                    rw [← sq_abs (Z' u x₀ om), ← pow_mul]
                _ ≤ ∑ x ∈ S, |Z' u x om| ^ (2 * 2 ^ r) :=
                    Finset.single_le_sum (f := fun x ↦ |Z' u x om| ^ (2 * 2 ^ r))
                      (fun x _ ↦ pow_nonneg (abs_nonneg _) _) hx₀
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
        simp
    have hm : AEStronglyMeasurable (fun om ↦ (∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r)) μ :=
      (Finset.aestronglyMeasurable_fun_sum S fun x _ ↦
        ((hU.Z'_sm u (hIcc hu) x).aestronglyMeasurable.mono (𝒢.le u)).pow 2).pow _
    have hint_rhs : Integrable (fun om ↦
        (S.card : ℝ) ^ (2 ^ r) * ∑ x ∈ S, |Z' u x om| ^ (2 * 2 ^ r)) μ :=
      (integrable_finsetSum S fun x hx ↦ hZ_int_p u hu x hx).const_mul _
    have hint_lhs : Integrable (fun om ↦ (∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r)) μ :=
      hint_rhs.mono hm (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
            pow_nonneg (abs_nonneg _) _))]
        exact hS_pow om)
    refine ⟨hint_lhs, (integral_mono hint_lhs hint_rhs hS_pow).trans ?_⟩
    rw [integral_const_mul, integral_finsetSum S fun x hx ↦ hZ_int_p u hu x hx]
    calc (S.card : ℝ) ^ (2 ^ r) * ∑ x ∈ S, ∫ om, |Z' u x om| ^ (2 * 2 ^ r) ∂μ
        ≤ (S.card : ℝ) ^ (2 ^ r) * ∑ _x ∈ S, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx ↦ hZ_bd_p u hu x hx)
            (by positivity)
      _ = (S.card : ℝ) ^ (2 ^ r + 1) * B := by
          rw [Finset.sum_const, nsmul_eq_mul, pow_succ']; ring
  have hW_int_r : Integrable (fun om ↦ (∫ u in a..b, W u om) ^ (2 ^ r)) μ := by
    have h1 := measurable_and_integral_intervalIntegral_abs_pow_le hab (Nat.one_le_pow r 2
      (by norm_num)) hW_jm hW_cad (fun u hu ↦ by
        have : (fun om ↦ |W u om| ^ (2 ^ r)) = fun om ↦ (C_cov * (N : ℝ)⁻¹) ^ (2 ^ r) *
            (∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r) := by
          ext om
          rw [abs_of_nonneg (hW_nn om u hu)]
          dsimp only [W]; rw [mul_pow]
        rw [this]
        exact (hsum_int u hu).1.const_mul _)
      (hB_nn := by positivity)
      (B := (C_cov * (N : ℝ)⁻¹) ^ (2 ^ r) * ((S.card : ℝ) ^ (2 ^ r + 1) * B))
      (fun u hu ↦ by
        have : (fun om ↦ |W u om| ^ (2 ^ r)) = fun om ↦ (C_cov * (N : ℝ)⁻¹) ^ (2 ^ r) *
            (∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r) := by
          ext om
          rw [abs_of_nonneg (hW_nn om u hu)]
          dsimp only [W]; rw [mul_pow]
        rw [this, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hsum_int u hu).2 (by positivity))
    refine h1.2.1.congr (.of_forall fun om ↦ congrArg (· ^ (2 ^ r)) ?_)
    exact intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hab]
      exact .of_forall fun u hu ↦ abs_of_nonneg (hW_nn om u ⟨hu.1.le, hu.2⟩))
  have hV_int_r : Integrable (fun om ↦ (∫ u in a..b, V u om) ^ (2 ^ r)) μ := by
    have hV_le_W : ∀ om, ∀ u ∈ Icc a b, V u om ≤ CK ^ 2 * W u om := fun om u hu ↦ by
      dsimp only [V, W]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
        rw [abs_of_nonneg hCK0]; exact hCK x hx u hu)) (sq_nonneg _)
    have hV_int_path : ∀ om, IntervalIntegrable (fun u ↦ V u om) volume a b := fun om ↦
      DiscreteHeat.intervalIntegrable_of_isCadlag (hV_cad om) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    have hW_int_path : ∀ om, IntervalIntegrable (fun u ↦ W u om) volume a b := fun om ↦
      DiscreteHeat.intervalIntegrable_of_isCadlag (hW_cad om) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    have hm1 := measurable_and_integral_intervalIntegral_abs_pow_le hab (Nat.one_le_pow r 2
      (by norm_num)) hV_jm hV_cad (fun u hu ↦ by
        refine ((hsum_int u hu).1.const_mul
          ((C_cov * (N : ℝ)⁻¹ * CK ^ 2) ^ (2 ^ r))).mono
          ((continuous_abs.comp_aestronglyMeasurable
            ((Finset.aestronglyMeasurable_fun_sum S fun x _ ↦
              (((hU.Z'_sm u (hIcc hu) x).aestronglyMeasurable.mono
                (𝒢.le u)).const_mul _).pow 2).const_mul _)).pow _)
          (.of_forall fun om ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),
          Real.norm_of_nonneg (mul_nonneg (by positivity)
            (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)),
          abs_of_nonneg (hV_nn om u hu)]
        have h1 := hV_le_W om u hu
        dsimp only [W] at h1
        calc V u om ^ (2 ^ r)
            ≤ (C_cov * (N : ℝ)⁻¹ * CK ^ 2 * ∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r) :=
              pow_le_pow_left₀ (hV_nn om u hu) (by linarith) _
          _ = (C_cov * (N : ℝ)⁻¹ * CK ^ 2) ^ (2 ^ r) *
                (∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r) := by
              rw [mul_pow]) (hB_nn := by positivity)
      (B := (C_cov * (N : ℝ)⁻¹ * CK ^ 2) ^ (2 ^ r) * ((S.card : ℝ) ^ (2 ^ r + 1) * B))
      (fun u hu ↦ by
        have hint1 : Integrable (fun om ↦ |V u om| ^ (2 ^ r)) μ := by
          refine ((hsum_int u hu).1.const_mul
            ((C_cov * (N : ℝ)⁻¹ * CK ^ 2) ^ (2 ^ r))).mono
            ((continuous_abs.comp_aestronglyMeasurable
              ((Finset.aestronglyMeasurable_fun_sum S fun x _ ↦
                (((hU.Z'_sm u (hIcc hu) x).aestronglyMeasurable.mono
                  (𝒢.le u)).const_mul _).pow 2).const_mul _)).pow _)
            (.of_forall fun om ↦ ?_)
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),
            Real.norm_of_nonneg (mul_nonneg (by positivity)
              (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)),
            abs_of_nonneg (hV_nn om u hu)]
          have h1 := hV_le_W om u hu
          dsimp only [W] at h1
          calc V u om ^ (2 ^ r)
              ≤ (C_cov * (N : ℝ)⁻¹ * CK ^ 2 * ∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r) :=
                pow_le_pow_left₀ (hV_nn om u hu) (by linarith) _
            _ = _ := by rw [mul_pow]
        refine (integral_mono hint1
          ((hsum_int u hu).1.const_mul ((C_cov * (N : ℝ)⁻¹ * CK ^ 2) ^ (2 ^ r)))
          fun om ↦ ?_).trans ?_
        · rw [abs_of_nonneg (hV_nn om u hu)]
          have h1 := hV_le_W om u hu
          dsimp only [W] at h1
          calc V u om ^ (2 ^ r)
              ≤ (C_cov * (N : ℝ)⁻¹ * CK ^ 2 * ∑ x ∈ S, Z' u x om ^ 2) ^ (2 ^ r) :=
                pow_le_pow_left₀ (hV_nn om u hu) (by linarith) _
            _ = _ := by rw [mul_pow]
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hsum_int u hu).2 (by positivity))
    exact hm1.2.1.congr (.of_forall fun om ↦ congrArg (· ^ (2 ^ r))
      (intervalIntegral.integral_congr_ae (by
        rw [uIoc_of_le hab]; exact .of_forall fun u hu ↦ abs_of_nonneg (hV_nn om u ⟨hu.1.le,
          hu.2⟩))))
  have hM_shift_sm : ∀ t ∈ Icc a b, ∀ y ∈ S, StronglyMeasurable[𝒢 t] (M_shift t y) :=
    fun t ht y _ ↦ (hU.M'_sm t (hIcc ht) y).sub ((hU.M'_sm a ha_TN y).mono (𝒢.mono ht.1))
  have hM_shift_lp2 : ∀ y ∈ S, MemLp (M_shift b y) 2 μ := fun y _ ↦
    (hU.M'_lp2 b hb_TN y).sub (hU.M'_lp2 a ha_TN y)
  have hM_shift_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ y ∈ S,
      μ[M_shift t y | 𝒢 s] =ᵐ[μ] M_shift s y := fun s hs t ht hst y _ ↦
    (condExp_sub ((hU.M'_lp2 t (hIcc ht) y).integrable one_le_two)
      ((hU.M'_lp2 a ha_TN y).integrable one_le_two) (𝒢 s)).trans
      ((hU.M'_mg s (hIcc hs) t (hIcc ht) hst y).sub (EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (𝒢.le s) ((hU.M'_sm a ha_TN y).mono (𝒢.mono hs.1))
          ((hU.M'_lp2 a ha_TN y).integrable one_le_two))))
  have hM_shift_cad : ∀ om, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M_shift t.1 y om) :=
    fun om y _ ↦ by
      convert (isCadlag_restrict_Icc hIcc (fun τ ↦ M' τ y om) (hU.M'_cad om y)).sub IsCadlag.const
  have hz_sm : ∀ t ∈ Icc a b, ∀ y ∈ S, Measurable[𝒢 t] (Z' t y) := fun t ht y _ ↦
    (hU.Z'_sm t (hIcc ht) y).measurable
  have hz_cad : ∀ om, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ Z' t.1 y om) := fun om y _ ↦
    isCadlag_restrict_Icc hIcc (fun t ↦ Z' t y om) (hU.Z'_cad om y)
  have hB_def : ∀ x y τ om, microscopicBracketMartingale α lam N Z' D' E' x y τ om =
      M' τ x om * M' τ y om -
        ∫ u in (0 : ℝ)..τ, microscopicCovDensity lam N Z' E' u x y om :=
    fun _ _ _ _ ↦ rfl
  have h_stopped_br : ∀ (σ : Ω → ℝ), (∀ ω, σ ω ∈ Icc a b) →
      IsStoppingTime 𝒢 (fun ω ↦ (σ ω : WithTop ℝ)) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x ∈ S, ∀ y ∈ S,
        μ[fun ω ↦ M_shift (min t (σ ω)) x ω * M_shift (min t (σ ω)) y ω -
          ∫ u in a..min t (σ ω), microscopicCovDensity lam N Z' E' u x y ω | 𝒢 s] =ᵐ[μ]
        fun ω ↦ M_shift (min s (σ ω)) x ω * M_shift (min s (σ ω)) y ω -
          ∫ u in a..min s (σ ω), microscopicCovDensity lam N Z' E' u x y ω :=
    fun σ hσ_mem hσ_st s hs t ht hst x _ y _ ↦
      stopped_bracket_martingale_of_upgraded hab ha_TN hb_TN hB_def hU.M'_sm hU.M'_lp2
        hU.M'_mg hU.M'_cad hU.cov_int hU.B'_sm hU.B'_int hU.B'_mg hU.B'_cad hσ_mem hσ_st
        s hs t ht hst x y
  have hjump_z : ∀ om, ∀ y ∈ S, ∀ τ ∈ Ioc a b, ∀ mLeft zLeft : ℝ,
      Tendsto (fun u ↦ M_shift u y om) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 mLeft) →
      Tendsto (fun u ↦ Z' u y om) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 zLeft) →
      |M_shift τ y om - mLeft| ≤ C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ)) * |zLeft| := by
    intro om y _ τ hτ mLeft zLeft hmLeft hzLeft
    have hτ_Ioc : τ ∈ Ioc 0 T_N := ⟨ha.trans_lt hτ.1, hτ.2.trans hb⟩
    have hmem_filt : Icc a b ∈ 𝓝[Iio τ ∩ Icc 0 T_N] τ :=
      mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hτ.1,
        fun u ⟨hua, huτ, _⟩ ↦ ⟨hua.le, huτ.le.trans hτ.2⟩⟩
    have hle_filt : 𝓝[Iio τ ∩ Icc 0 T_N] τ ≤ 𝓝[Iio τ ∩ Icc a b] τ :=
      nhdsWithin_le_iff.mpr (inter_mem
        (mem_of_superset self_mem_nhdsWithin fun _ hu ↦ hu.1) hmem_filt)
    have hm1 : Tendsto (fun u ↦ M' u y om) (𝓝[Iio τ ∩ Icc 0 T_N] τ)
        (𝓝 (mLeft + M' a y om)) :=
      ((hmLeft.add_const (M' a y om)).congr fun u ↦ sub_add_cancel _ _).mono_left hle_filt
    have hz1 : Tendsto (fun u ↦ Z' u y om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 zLeft) :=
      hzLeft.mono_left hle_filt
    have hbd := hU.jump_bd om y τ hτ_Ioc (mLeft + M' a y om) zLeft hm1 hz1
    have heq_sub : M_shift τ y om - mLeft = M' τ y om - (mLeft + M' a y om) := by
      dsimp only [M_shift]; ring
    rw [heq_sub]
    exact hbd
  have hJ_jump_shift : ∀ᵐ om ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M_shift u y om)
        (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M_shift τ y om - mLeft y)| ≤ J om :=
    hJ_jump.mono fun om hω τ hτ mLeft hmLeft ↦ by
      have hmLeft' : ∀ y ∈ S, Tendsto (fun u ↦ M' u y om) (𝓝[Iio τ ∩ Icc a b] τ)
          (𝓝 (mLeft y + M' a y om)) := fun y hy ↦
        (hmLeft y hy).add_const (M' a y om) |>.congr fun u ↦ sub_add_cancel _ _
      have h1 := hω τ hτ (fun y ↦ mLeft y + M' a y om) hmLeft'
      refine (le_of_eq ?_).trans h1
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [M_shift]; ring
  exact integral_pathwiseKernelIntegral_rosenthal_of_timeDiag hab
    (mul_nonneg hCxi (by positivity) : 0 ≤ C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ))) (ℱ := 𝒢) S K K'
    M_shift Z' (microscopicCovDensity lam N Z' E') V W J r hK hK'
    hM_shift_sm hz_sm hM_shift_lp2 hM_shift_mg hM_shift_cad hz_cad h_stopped_br
    (.of_forall fun om x _ y _ ↦ ((hU.cov_int om x y b hb_TN).mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hb_TN.1]; exact Icc_subset_Icc_left ha)))
    (.of_forall fun om ↦ DiscreteHeat.intervalIntegrable_of_isCadlag (hV_cad om)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
    (.of_forall hV_nn) hV_jm hV_int_r
    (.of_forall fun om ↦ DiscreteHeat.intervalIntegrable_of_isCadlag (hW_cad om)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
    (.of_forall hW_nn) hW_jm hW_int_r
    (fun σ t hσ_mem hσ_st ht x _ y _ ↦
      stopped_cov_integrable_of_upgraded hU hab ha hb σ hσ_mem hσ_st ht x y)
    (.of_forall fun om u hu ↦
      cov_diag_sum_le_of_upgraded hN hCE hU (hIcc hu) S (K u) om)
    (.of_forall fun om u hu ↦
      cov_abs_sum_le_of_upgraded hN hCE hU (hIcc hu) S om)
    hjump_z hJ_meas hJ_nn hJ_int hJ_jump_shift
    ⟨0, le_rfl, fun om y _ ↦ by simp [M_shift]⟩

/-- Specialized time-diagonal $L^2$ (`r = 0`) kernel-integral orthogonality bound (without jump
terms) for `IsUpgradedMicroscopicHeat`. -/
theorem integral_pathwiseKernelIntegral_sq_le_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hZ_bd : (∀ u ∈ Icc a b, ∀ x ∈ S, Integrable (fun om ↦ |Z' u x om| ^ 2) μ) ∧
      ∃ B ≥ (0 : ℝ), ∀ u ∈ Icc a b, ∀ x ∈ S, ∫ om, |Z' u x om| ^ 2 ∂μ ≤ B) :
    let M' := microscopicHeatMartingale α Z' D'
    let M_shift : ℝ → ℤ → Ω → ℝ := fun τ x om ↦ M' τ x om - M' a x om
    let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
    let V : ℝ → Ω → ℝ := fun u om ↦
      C_cov * (N : ℝ)⁻¹ * ∑ x ∈ S, (K u x * Z' u x om) ^ 2
    Integrable (fun om ↦
      |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M_shift t y om)| ^ 2) μ ∧
      ∫ om, |DiscreteHeat.pathwiseKernelIntegral a b S K K'
          (fun t y ↦ M_shift t y om)| ^ 2 ∂μ ≤
        ∫ om, (∫ u in a..b, V u om) ∂μ := by
  intro M' M_shift C_cov V
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let T_N : ℝ := (N : ℝ) ^ 2 * T
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) T_N := Icc_subset_Icc ha hb
  have ha_TN : a ∈ Icc (0 : ℝ) T_N := hIcc ⟨le_rfl, hab⟩
  have hb_TN : b ∈ Icc (0 : ℝ) T_N := hIcc ⟨hab, le_rfl⟩
  let W : ℝ → Ω → ℝ := fun u om ↦ C_cov * (N : ℝ)⁻¹ * ∑ x ∈ S, Z' u x om ^ 2
  have hC_cov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
  have hK_cont : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b) := fun y hy u hu ↦
    (hK y hy u hu).continuousWithinAt
  have hK_abs_bd : ∃ CK ≥ (0 : ℝ), ∀ y ∈ S, ∀ u ∈ Icc a b, |K u y| ≤ CK := by
    classical
    have hbd : ∀ y ∈ S, ∃ M ≥ (0 : ℝ), ∀ u ∈ Icc a b, |K u y| ≤ M := fun y hy ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image (hK_cont y hy).abs)
      exact ⟨max M 0, le_max_right _ _, fun u hu ↦
        (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
    choose M hM0 hM using hbd
    let bound : ℤ → ℝ := fun y ↦ if hy : y ∈ S then M y hy else 0
    have hbound_nn : ∀ y, 0 ≤ bound y := fun y ↦ by
      dsimp only [bound]; split_ifs with hy
      · exact hM0 y hy
      · exact le_rfl
    refine ⟨∑ y ∈ S, bound y, Finset.sum_nonneg fun y _ ↦ hbound_nn y,
      fun y hy u hu ↦ ?_⟩
    refine (hM y hy u hu).trans ?_
    calc M y hy = bound y := by simp [bound, hy]
      _ ≤ ∑ y' ∈ S, bound y' := Finset.single_le_sum (fun y' _ ↦ hbound_nn y') hy
  obtain ⟨CK, hCK0, hCK⟩ := hK_abs_bd
  have hZ_jm : ∀ x ∈ S, Measurable (fun p : Icc a b × Ω ↦ Z' p.1.1 x p.2) := fun x _ ↦
    jointMeasurable_Z'_of_upgraded hU hab ha hb x
  have hK_jm : ∀ x ∈ S, Measurable (fun p : Icc a b × Ω ↦ K p.1.1 x) := fun x hx ↦
    (continuousOn_iff_continuous_domRestrict.mp (hK_cont x hx)).measurable.comp measurable_fst
  have hV_jm : Measurable (fun p : Icc a b × Ω ↦ V p.1.1 p.2) :=
    (Finset.measurable_sum S fun x hx ↦
      ((hK_jm x hx).mul (hZ_jm x hx)).pow_const 2).const_mul _
  have hW_jm : Measurable (fun p : Icc a b × Ω ↦ W p.1.1 p.2) :=
    (Finset.measurable_sum S fun x hx ↦ (hZ_jm x hx).pow_const 2).const_mul _
  have hV_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ V u.1 om) := fun om ↦ by
    dsimp only [V]
    refine isCadlag_const_mul _ (isCadlag_finset_sum S fun x hx ↦ ?_)
    have h1 : IsCadlag (fun t : Icc a b ↦ K t.1 x * Z' t.1 x om) :=
      (isCadlag_of_continuousOn (hK_cont x hx)).mul
        (isCadlag_restrict_Icc hIcc (fun t ↦ Z' t x om) (hU.Z'_cad om x))
    exact h1.continuous_comp (continuous_pow 2)
  have hW_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ W u.1 om) := fun om ↦ by
    dsimp only [W]
    exact isCadlag_const_mul _ (isCadlag_finset_sum S fun x _ ↦
      (isCadlag_restrict_Icc hIcc (fun t ↦ Z' t x om) (hU.Z'_cad om x)).continuous_comp
        (continuous_pow 2))
  have hV_nn : ∀ om, ∀ u ∈ Icc a b, 0 ≤ V u om := fun om u _ ↦
    mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr (Nat.cast_nonneg N)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hW_nn : ∀ om, ∀ u ∈ Icc a b, 0 ≤ W u om := fun om u _ ↦
    mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr (Nat.cast_nonneg N)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨hZ_int2, B, hB0, hZ_bd2⟩ := hZ_bd
  have hsum_int : ∀ u ∈ Icc a b,
      Integrable (fun om ↦ ∑ x ∈ S, Z' u x om ^ 2) μ ∧
      ∫ om, ∑ x ∈ S, Z' u x om ^ 2 ∂μ ≤ (S.card : ℝ) * B := fun u hu ↦ by
    have hint : Integrable (fun om ↦ ∑ x ∈ S, Z' u x om ^ 2) μ :=
      integrable_finsetSum S fun x hx ↦ by
        simpa only [sq_abs] using hZ_int2 u hu x hx
    refine ⟨hint, ?_⟩
    rw [integral_finsetSum S fun x hx ↦ by simpa only [sq_abs] using hZ_int2 u hu x hx]
    calc ∑ x ∈ S, ∫ om, Z' u x om ^ 2 ∂μ
        = ∑ x ∈ S, ∫ om, |Z' u x om| ^ 2 ∂μ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_; simp_rw [sq_abs]
      _ ≤ ∑ _x ∈ S, B := Finset.sum_le_sum fun x hx ↦ hZ_bd2 u hu x hx
      _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hW_int : Integrable (fun om ↦ ∫ u in a..b, W u om) μ := by
    have hm1 := measurable_and_integral_intervalIntegral_abs_pow_le hab le_rfl hW_jm hW_cad
      (fun u hu ↦ by
        have : (fun om ↦ |W u om| ^ 1) = fun om ↦ (C_cov * (N : ℝ)⁻¹) *
            ∑ x ∈ S, Z' u x om ^ 2 := by
          ext om; rw [pow_one, abs_of_nonneg (hW_nn om u hu)]
        rw [this]; exact (hsum_int u hu).1.const_mul _)
      (hB_nn := by positivity)
      (B := C_cov * (N : ℝ)⁻¹ * ((S.card : ℝ) * B)) (fun u hu ↦ by
        have : (fun om ↦ |W u om| ^ 1) = fun om ↦ (C_cov * (N : ℝ)⁻¹) *
            ∑ x ∈ S, Z' u x om ^ 2 := by
          ext om; rw [pow_one, abs_of_nonneg (hW_nn om u hu)]
        rw [this, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hsum_int u hu).2 (by positivity))
    refine hm1.2.1.congr (.of_forall fun om ↦ ?_)
    dsimp only
    rw [pow_one]
    exact intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hab]
      exact .of_forall fun u hu ↦ abs_of_nonneg (hW_nn om u ⟨hu.1.le, hu.2⟩))
  have hV_int : Integrable (fun om ↦ ∫ u in a..b, V u om) μ := by
    have hm1 := measurable_and_integral_intervalIntegral_abs_pow_le hab le_rfl hV_jm hV_cad
      (fun u hu ↦ by
        refine ((hsum_int u hu).1.const_mul (C_cov * (N : ℝ)⁻¹ * CK ^ 2)).mono
          ((continuous_abs.comp_aestronglyMeasurable
            ((Finset.aestronglyMeasurable_fun_sum S fun x _ ↦
              (((hU.Z'_sm u (hIcc hu) x).aestronglyMeasurable.mono
                (𝒢.le u)).const_mul _).pow 2).const_mul _)).pow _)
          (.of_forall fun om ↦ ?_)
        rw [pow_one, abs_of_nonneg (hV_nn om u hu),
          Real.norm_of_nonneg (hV_nn om u hu),
          Real.norm_of_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        dsimp only [V]
        rw [mul_assoc (C_cov * (N : ℝ)⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
          rw [abs_of_nonneg hCK0]; exact hCK x hx u hu)) (sq_nonneg _))
      (hB_nn := by positivity)
      (B := C_cov * (N : ℝ)⁻¹ * CK ^ 2 * ((S.card : ℝ) * B)) (fun u hu ↦ by
        have hint1 : Integrable (fun om ↦ |V u om| ^ 1) μ := by
          refine ((hsum_int u hu).1.const_mul (C_cov * (N : ℝ)⁻¹ * CK ^ 2)).mono
            ((continuous_abs.comp_aestronglyMeasurable
              ((Finset.aestronglyMeasurable_fun_sum S fun x _ ↦
                (((hU.Z'_sm u (hIcc hu) x).aestronglyMeasurable.mono
                  (𝒢.le u)).const_mul _).pow 2).const_mul _)).pow _)
            (.of_forall fun om ↦ ?_)
          rw [pow_one, abs_of_nonneg (hV_nn om u hu),
            Real.norm_of_nonneg (hV_nn om u hu),
            Real.norm_of_nonneg (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
          dsimp only [V]
          rw [mul_assoc (C_cov * (N : ℝ)⁻¹)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
            rw [abs_of_nonneg hCK0]; exact hCK x hx u hu)) (sq_nonneg _)
        refine (integral_mono hint1
          ((hsum_int u hu).1.const_mul (C_cov * (N : ℝ)⁻¹ * CK ^ 2)) fun om ↦ ?_).trans ?_
        · rw [pow_one, abs_of_nonneg (hV_nn om u hu)]
          dsimp only [V]
          rw [mul_assoc (C_cov * (N : ℝ)⁻¹)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
            rw [abs_of_nonneg hCK0]; exact hCK x hx u hu)) (sq_nonneg _)
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hsum_int u hu).2 (by positivity))
    refine hm1.2.1.congr (.of_forall fun om ↦ ?_)
    dsimp only
    rw [pow_one]
    exact intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hab]
      exact .of_forall fun u hu ↦ abs_of_nonneg (hV_nn om u ⟨hu.1.le, hu.2⟩))
  have hB_def : ∀ x y τ om, microscopicBracketMartingale α lam N Z' D' E' x y τ om =
      M' τ x om * M' τ y om -
        ∫ u in (0 : ℝ)..τ, microscopicCovDensity lam N Z' E' u x y om :=
    fun _ _ _ _ ↦ rfl
  have hσ_mem : ∀ _ : Ω, b ∈ Icc a b := fun _ ↦ ⟨hab, le_rfl⟩
  have hσ_st : IsStoppingTime 𝒢 (fun _ : Ω ↦ (b : WithTop ℝ)) :=
    isStoppingTime_const 𝒢 b
  have hγ_int_t : ∀ t ∈ Icc a b, ∀ x ∈ S, ∀ y ∈ S,
      Integrable (fun ω ↦ ∫ u in a..t, microscopicCovDensity lam N Z' E' u x y ω) μ :=
    fun t ht x _ y _ ↦ by
      simpa only [min_eq_left ht.2] using
        stopped_cov_integrable_of_upgraded hU hab ha hb (fun _ ↦ b) hσ_mem hσ_st ht x y
  have hbr_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x ∈ S, ∀ y ∈ S,
      μ[fun ω ↦ M_shift t x ω * M_shift t y ω -
        ∫ u in a..t, microscopicCovDensity lam N Z' E' u x y ω | 𝒢 s] =ᵐ[μ]
      fun ω ↦ M_shift s x ω * M_shift s y ω -
        ∫ u in a..s, microscopicCovDensity lam N Z' E' u x y ω :=
    fun s hs t ht hst x _ y _ ↦ by
      simpa only [min_eq_left ht.2, min_eq_left hs.2] using
        stopped_bracket_martingale_of_upgraded hab ha_TN hb_TN hB_def hU.M'_sm hU.M'_lp2
          hU.M'_mg hU.M'_cad hU.cov_int hU.B'_sm hU.B'_int hU.B'_mg hU.B'_cad hσ_mem hσ_st
          s hs t ht hst x y
  exact integral_pathwiseKernelIntegral_sq_le_of_timeDiag hab (ℱ := 𝒢) S K K' M_shift
    (microscopicCovDensity lam N Z' E') V W hK hK'
    (fun t ht y _ ↦ ((hU.M'_sm t (hIcc ht) y).sub
      ((hU.M'_sm a ha_TN y).mono (𝒢.mono ht.1))).aestronglyMeasurable)
    (fun t ht y _ ↦ (hU.M'_lp2 t (hIcc ht) y).sub (hU.M'_lp2 a ha_TN y))
    (fun s hs t ht hst y _ ↦
      (condExp_sub ((hU.M'_lp2 t (hIcc ht) y).integrable one_le_two)
        ((hU.M'_lp2 a ha_TN y).integrable one_le_two) (𝒢 s)).trans
        ((hU.M'_mg s (hIcc hs) t (hIcc ht) hst y).sub (EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (𝒢.le s) ((hU.M'_sm a ha_TN y).mono (𝒢.mono hs.1))
            ((hU.M'_lp2 a ha_TN y).integrable one_le_two)))))
    (fun om y _ ↦ by
      convert (isCadlag_restrict_Icc hIcc (fun τ ↦ M' τ y om) (hU.M'_cad om y)).sub
        IsCadlag.const)
    (.of_forall fun om x _ y _ ↦ ((hU.cov_int om x y b hb_TN).mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hb_TN.1]; exact Icc_subset_Icc_left ha)))
    hγ_int_t hbr_mg
    (.of_forall fun om ↦ DiscreteHeat.intervalIntegrable_of_isCadlag (hV_cad om)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
    (.of_forall hV_nn) hV_int
    (.of_forall fun om ↦ DiscreteHeat.intervalIntegrable_of_isCadlag (hW_cad om)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
    (.of_forall hW_nn) hW_int
    (.of_forall fun om u hu ↦
      cov_diag_sum_le_of_upgraded hN hCE hU (hIcc hu) S (K u) om)
    (.of_forall fun om u hu ↦
      cov_abs_sum_le_of_upgraded hN hCE hU (hIcc hu) S om)

end UpgradedKernelBounds

/-- `microscopicHeatMartingale` vanishes at initial microscopic time $\tau = 0$. -/
@[simp] lemma microscopicHeatMartingale_zero_time {Ω : Type*} (α : ℝ)
    (Z D : ℝ → ℤ → Ω → ℝ) (x : ℤ) (om : Ω) :
    microscopicHeatMartingale α Z D 0 x om = 0 := by
  simp [microscopicHeatMartingale_def]

end ProbabilityTheory.MicroscopicLimit
