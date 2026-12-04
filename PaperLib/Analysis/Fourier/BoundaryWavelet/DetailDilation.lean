module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.DetailPrototypes
import PaperLib.Analysis.Fourier.BoundaryWavelet.AffineRescale

/-!
# Level-`n` Dilation Compatibility of Orthogonal Detail Prototypes

Given an `OrthogonalSplineSeed m` of refinement exponent `K ≥ 2`, this module lifts the four
orthonormal detail prototype families (`S.protoLeft`, `S.protoRight`, `S.protoMid`, `S.protoInt`)
to arbitrary multiresolution scale `n : ℕ` via `S.cellDilate` and `S.midKnotDilate`. It proves:

1. Level-`(n + 1)` MRA membership (`∈ S.mraSubmodule (n + 1)`) for every dilated prototype;
2. Level-`n` orthogonality (`⊥ S.mraSubmodule n`) for every dilated prototype;
3. Exact pairwise cross-orthogonality between all four dilated prototype families at level `n`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Private helpers -/

private theorem two_pow_mul_zpow_neg_dd (N : ℕ) :
    (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℤ)) = 1 := by
  rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]

private theorem continuousMap_eq_of_toLp_eq_dd {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : f.toLp 2 unitIccComapMeasure ℝ = g.toLp 2 unitIccComapMeasure ℝ) : f = g := by
  have hae : (f : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccComapMeasure] g := by
    filter_upwards [ContinuousMap.coeFn_toLp (μ := unitIccComapMeasure) (p := 2) (𝕜 := ℝ) f,
      ContinuousMap.coeFn_toLp (μ := unitIccComapMeasure) (p := 2) (𝕜 := ℝ) g] with x hfx hgx
    rw [← hfx, h, hgx]
  exact DFunLike.ext' ((f.continuous.ae_eq_iff_eq unitIccComapMeasure g.continuous).1 hae)

private theorem inner_toLp_eq_zero_of_mul_eq_zero_dd {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : ∀ x : Set.Icc (0 : ℝ) 1, f x * g x = 0) :
    ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rw [inner_toLp_unitIccComapMeasure]; simp_rw [h]; exact integral_zero _ _

private theorem orth_sup_right_dd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Submodule ℝ H} {u : H}
    (hU : ∀ x ∈ U, ⟪u, x⟫_ℝ = 0) (hV : ∀ y ∈ V, ⟪u, y⟫_ℝ = 0) :
    ∀ z ∈ (U ⊔ V : Submodule ℝ H), ⟪u, z⟫_ℝ = 0 := fun z hz ↦ by
  rcases Submodule.mem_sup.1 hz with ⟨x, hx, y, hy, rfl⟩
  rw [inner_add_right, hU x hx, hV y hy, add_zero]

private theorem orth_iSup_right_dd {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ι → Submodule ℝ H} {u : H} (h : ∀ i, ∀ v ∈ W i, ⟪u, v⟫_ℝ = 0) :
    ∀ v ∈ (⨆ i, W i : Submodule ℝ H), ⟪u, v⟫_ℝ = 0 := fun v hv ↦ by
  have hle : (⨆ i, W i : Submodule ℝ H) ≤ (Submodule.span ℝ {u})ᗮ :=
    iSup_le fun i x hx ↦ (Submodule.mem_orthogonal _ _).2 fun z hz ↦ by
      rcases Submodule.mem_span_singleton.1 hz with ⟨c, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real, h i x hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).1 (hle hv) u (Submodule.subset_span (Set.mem_singleton u))

private theorem integral_unitIcc_comp_affine_dd {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (H F : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hF_mem : ∀ (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) ∈ Set.Icc a b),
      F x = (b - a)⁻¹ * H ⟨((x : ℝ) - a) / (b - a),
        ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hab).le,
         (div_le_one (sub_pos.2 hab)).2 (by linarith [hx.2])⟩⟩)
    (hF_not_mem : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∉ Set.Icc a b → F x = 0) :
    ∫ x : Set.Icc (0 : ℝ) 1, F x ∂unitIccComapMeasure =
      ∫ u : Set.Icc (0 : ℝ) 1, H u ∂unitIccComapMeasure := by
  have hba : 0 < b - a := sub_pos.2 hab
  let H' : ℝ → ℝ := fun u ↦ if hu : u ∈ Set.Icc (0 : ℝ) 1 then H ⟨u, hu⟩ else 0
  let F' : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc a b then (b - a)⁻¹ * H' ((t - a) / (b - a)) else 0
  rw [integral_unitIccComapMeasure_eq_setIntegral (g' := F') fun x ↦ by
    by_cases hx : (x : ℝ) ∈ Set.Icc a b
    · have hu : ((x : ℝ) - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hx.1) hba.le, (div_le_one hba).2 (by linarith [hx.2])⟩
      simp only [F', H', hx, hu, ↓reduceIte, ↓reduceDIte]; exact hF_mem x hx
    · simp only [F', hx, ↓reduceIte]; exact hF_not_mem x hx]
  rw [integral_unitIccComapMeasure_eq_intervalIntegral (g' := H') fun u ↦ by
    simp only [H', u.2, ↓reduceDIte]]
  have hrestr : ∫ x in Set.Icc (0 : ℝ) 1, F' x = ∫ x in Set.Icc a b, F' x :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet
      (Set.Icc_subset_Icc ha hb)
      (Filter.Eventually.of_forall fun t ht ↦ by simp only [F', ht.2, ↓reduceIte])
  rw [hrestr, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_congr (g := fun t ↦ (b - a)⁻¹ * H' ((t - a) / (b - a))) fun t ht ↦ by
      rw [Set.uIcc_of_le hab.le] at ht; simp only [F', ht, ↓reduceIte],
    intervalIntegral.integral_const_mul]
  have haff : ∀ t : ℝ, (t - a) / (b - a) = (b - a)⁻¹ * t + (-(a / (b - a))) := fun t ↦ by
    field_simp [hba.ne']; ring
  simp_rw [haff]
  have hsub := intervalIntegral.integral_comp_mul_add H' (inv_ne_zero hba.ne') (-(a / (b - a)))
    (a := a) (b := b)
  rw [show (b - a)⁻¹ * a + -(a / (b - a)) = 0 by field_simp [hba.ne']; ring,
    show (b - a)⁻¹ * b + -(a / (b - a)) = 1 by field_simp [hba.ne']; ring,
    inv_inv, smul_eq_mul] at hsub
  rw [hsub, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]

namespace OrthogonalSplineSeed

variable {m : ℕ} (S : OrthogonalSplineSeed m)

private theorem four_le_two_pow_K_dd : 4 ≤ 2 ^ S.refinementExp :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ S.refinementExp := Nat.pow_le_pow_right (by norm_num) S.two_le_refinementExp

private theorem mul_pow_K_lt {n k : ℕ} (hk : k < 2 ^ (S.refinementExp * n)) :
    k * 2 ^ S.refinementExp < 2 ^ (S.refinementExp * (n + 1)) := by
  rw [mul_add, mul_one, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hk (pow_pos (by norm_num) _)

private theorem dyadicStep_one_dd : S.dyadicStep 1 = (2 : ℝ) ^ (-(S.refinementExp : ℤ)) := by
  simp [dyadicStep_def]

private theorem two_pow_K_mul_step_one_dd : (2 : ℝ) ^ S.refinementExp * S.dyadicStep 1 = 1 := by
  rw [S.dyadicStep_one_dd]; exact two_pow_mul_zpow_neg_dd S.refinementExp

private theorem dyadicStep_one_le_quarter : S.dyadicStep 1 ≤ 1 / 4 := by
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp := by exact_mod_cast S.four_le_two_pow_K_dd
  have := mul_le_mul_of_nonneg_right h4 (S.dyadicStep_pos 1).le
  rw [S.two_pow_K_mul_step_one_dd] at this; linarith

private theorem dyadicStep_mul_one_dd (n : ℕ) :
    S.dyadicStep n * S.dyadicStep 1 = S.dyadicStep (n + 1) := by
  rw [S.dyadicStep_succ n, S.dyadicStep_one_dd, mul_comm]

private theorem scale_mul_one_dd (n : ℕ) :
    ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) =
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
  rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring

private theorem scale_sq_eq_inv_step_dd (n : ℕ) :
    ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) = (S.dyadicStep n)⁻¹ := by
  rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
    ← Real.rpow_mul (by norm_num), dyadicStep_def, zpow_neg, zpow_natCast, inv_inv,
    show (S.refinementExp : ℝ) * (n : ℝ) = ((S.refinementExp * n : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast]

private theorem halfM_spec_dd : 2 * 2 ^ (S.refinementExp - 1) = 2 ^ S.refinementExp := by
  have hK := S.two_le_refinementExp
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]

private theorem halfM_mul_step_one_dd :
    ((2 ^ (S.refinementExp - 1) : ℕ) : ℝ) * S.dyadicStep 1 = 1 / 2 := by
  have h : (2 : ℝ) * (((2 ^ (S.refinementExp - 1) : ℕ) : ℝ) * S.dyadicStep 1) = 1 := by
    rw [← mul_assoc, show (2 : ℝ) * ((2 ^ (S.refinementExp - 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ S.refinementExp by exact_mod_cast S.halfM_spec_dd, S.two_pow_K_mul_step_one_dd]
  linarith

private theorem cell_bounds_dd (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n))) :
    0 ≤ (k.1 : ℝ) * S.dyadicStep n ∧
    (k.1 : ℝ) * S.dyadicStep n < ((k.1 : ℝ) + 1) * S.dyadicStep n ∧
    ((k.1 : ℝ) + 1) * S.dyadicStep n ≤ 1 :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (S.dyadicStep_pos n).le,
   mul_lt_mul_of_pos_right (by linarith) (S.dyadicStep_pos n),
   (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt k.2)
     (S.dyadicStep_pos n).le).trans (S.two_pow_mul_dyadicStep n).le⟩

/-! ### Private endpoint-vanishing and dilation-composition helpers -/

private theorem leftResSpline_zero_dd (r : Fin (m + 1)) :
    S.leftResSpline r ⟨0, by norm_num⟩ = 0 := by
  rw [leftResSpline_apply]; exact S.leftResFun_eq_zero_of_le_zero r le_rfl

private theorem leftResSpline_one_dd (r : Fin (m + 1)) :
    S.leftResSpline r ⟨1, by norm_num⟩ = 0 := by
  rw [leftResSpline_apply]; exact S.leftResFun_eq_zero_of_half_le r (by norm_num)

private theorem rightResSpline_zero_dd (r : Fin (m + 1)) :
    S.rightResSpline r ⟨0, by norm_num⟩ = 0 := by
  rw [rightResSpline_apply]; dsimp only
  rw [sub_zero, S.leftResFun_eq_zero_of_half_le r (by norm_num), mul_zero]

private theorem rightResSpline_one_dd (r : Fin (m + 1)) :
    S.rightResSpline r ⟨1, by norm_num⟩ = 0 := by
  rw [rightResSpline_apply]; dsimp only
  rw [sub_self, S.leftResFun_eq_zero_of_le_zero r le_rfl, mul_zero]

private theorem midLeftHalfResSpline_zero_dd (r : Fin (m + 1)) :
    S.midLeftHalfResSpline r ⟨0, by norm_num⟩ = 0 := by
  rw [midLeftHalfResSpline_apply]; dsimp only
  rw [sub_zero, S.leftResFun_eq_zero_of_half_le r le_rfl, mul_zero]

private theorem midLeftHalfResSpline_one_dd (r : Fin (m + 1)) :
    S.midLeftHalfResSpline r ⟨1, by norm_num⟩ = 0 := by
  rw [midLeftHalfResSpline_apply]; dsimp only
  rw [S.leftResFun_eq_zero_of_le_zero r (by norm_num), mul_zero]

private theorem midRightHalfResSpline_zero_dd (r : Fin (m + 1)) :
    S.midRightHalfResSpline r ⟨0, by norm_num⟩ = 0 := by
  rw [midRightHalfResSpline_apply]; exact S.leftResFun_eq_zero_of_le_zero r (by norm_num)

private theorem midRightHalfResSpline_one_dd (r : Fin (m + 1)) :
    S.midRightHalfResSpline r ⟨1, by norm_num⟩ = 0 := by
  rw [midRightHalfResSpline_apply]; exact S.leftResFun_eq_zero_of_half_le r (by norm_num)

private theorem midKnotDilate_eq_zero_of_le_left_dd (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : f ⟨0, by norm_num⟩ = 0) (h1 : f ⟨1, by norm_num⟩ = 0)
    (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) ≤ ((k : ℝ) - 1 / 2) * S.dyadicStep n) :
    S.midKnotDilate n k hk1 hk2 f h0 h1 x = 0 := by
  by_cases hmem : (x : ℝ) ∈ Set.Icc (((k : ℝ) - 1 / 2) * S.dyadicStep n)
      (((k : ℝ) + 1 / 2) * S.dyadicStep n)
  · have hxeq : (x : ℝ) = ((k : ℝ) - 1 / 2) * S.dyadicStep n := le_antisymm hx hmem.1
    rw [S.midKnotDilate_apply_mem n k hk1 hk2 f h0 h1 x hmem]
    have hsub : ∀ h, (⟨((x : ℝ) - ((k : ℝ) - 1 / 2) * S.dyadicStep n) / S.dyadicStep n, h⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := fun _ ↦ Subtype.ext (by simp [hxeq])
    rw [hsub _, h0, mul_zero]
  · exact S.midKnotDilate_apply_of_not_mem n k hk1 hk2 f h0 h1 x hmem

private theorem midKnotDilate_eq_zero_of_ge_right_dd (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : f ⟨0, by norm_num⟩ = 0) (h1 : f ⟨1, by norm_num⟩ = 0)
    (x : Set.Icc (0 : ℝ) 1) (hx : ((k : ℝ) + 1 / 2) * S.dyadicStep n ≤ (x : ℝ)) :
    S.midKnotDilate n k hk1 hk2 f h0 h1 x = 0 := by
  by_cases hmem : (x : ℝ) ∈ Set.Icc (((k : ℝ) - 1 / 2) * S.dyadicStep n)
      (((k : ℝ) + 1 / 2) * S.dyadicStep n)
  · have hxeq : (x : ℝ) = ((k : ℝ) + 1 / 2) * S.dyadicStep n := le_antisymm hmem.2 hx
    rw [S.midKnotDilate_apply_mem n k hk1 hk2 f h0 h1 x hmem]
    have hsub : ∀ h, (⟨((x : ℝ) - ((k : ℝ) - 1 / 2) * S.dyadicStep n) / S.dyadicStep n, h⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ := fun _ ↦ Subtype.ext (by
      dsimp only; rw [hxeq, ← sub_mul, show ((k : ℝ) + 1 / 2) - ((k : ℝ) - 1 / 2) = 1 by ring,
        one_mul, div_self (S.dyadicStep_pos n).ne'])
    rw [hsub _, h1, mul_zero]
  · exact S.midKnotDilate_apply_of_not_mem n k hk1 hk2 f h0 h1 x hmem

private theorem cellDilate_congr_k {n : ℕ} {k₁ k₂ : Fin (2 ^ (S.refinementExp * n))}
    (hk : k₁ = k₂) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {h0₁ h1₁ h0₂ h1₂} :
    S.cellDilate n k₁ f h0₁ h1₁ = S.cellDilate n k₂ f h0₂ h1₂ := by subst hk; rfl

private theorem cellDilate_congr_f {n : ℕ} (k : Fin (2 ^ (S.refinementExp * n)))
    {f₁ f₂ : C(Set.Icc (0 : ℝ) 1, ℝ)} (hf : f₁ = f₂) {h0₁ h1₁ h0₂ h1₂} :
    S.cellDilate n k f₁ h0₁ h1₁ = S.cellDilate n k f₂ h0₂ h1₂ := by subst hf; rfl

private theorem cellDilate_sum {ι : Type*} [Fintype ι] (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n))) (c : ι → ℝ) (G : ι → C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : ∀ i, k.1 = 0 ∨ G i ⟨0, by norm_num⟩ = 0)
    (h1 : ∀ i, k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ G i ⟨1, by norm_num⟩ = 0)
    (hf0 : k.1 = 0 ∨ (∑ i, c i • G i) ⟨0, by norm_num⟩ = 0)
    (hf1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ (∑ i, c i • G i) ⟨1, by norm_num⟩ = 0) :
    S.cellDilate n k (∑ i, c i • G i) hf0 hf1 =
      ∑ i, c i • S.cellDilate n k (G i) (h0 i) (h1 i) := by
  ext x
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hx : (x : ℝ) ∈ Set.Icc ((k.1 : ℝ) * S.dyadicStep n) (((k.1 : ℝ) + 1) * S.dyadicStep n)
  · rw [S.cellDilate_apply_mem n k _ hf0 hf1 x hx]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [S.cellDilate_apply_mem n k (G i) (h0 i) (h1 i) x hx]; ring
  · rw [S.cellDilate_apply_of_not_mem n k _ hf0 hf1 x hx]
    exact (Finset.sum_eq_zero fun i _ ↦ by
      rw [S.cellDilate_apply_of_not_mem n k (G i) (h0 i) (h1 i) x hx, mul_zero]).symm

private theorem midKnotDilate_sum {ι : Type*} [Fintype ι] (n k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k < 2 ^ (S.refinementExp * n))
    (c : ι → ℝ) (G : ι → C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : ∀ i, G i ⟨0, by norm_num⟩ = 0) (h1 : ∀ i, G i ⟨1, by norm_num⟩ = 0)
    (hf0 : (∑ i, c i • G i) ⟨0, by norm_num⟩ = 0) (hf1 : (∑ i, c i • G i) ⟨1, by norm_num⟩ = 0) :
    S.midKnotDilate n k hk1 hk2 (∑ i, c i • G i) hf0 hf1 =
      ∑ i, c i • S.midKnotDilate n k hk1 hk2 (G i) (h0 i) (h1 i) := by
  ext x
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hx : (x : ℝ) ∈ Set.Icc (((k : ℝ) - 1 / 2) * S.dyadicStep n)
      (((k : ℝ) + 1 / 2) * S.dyadicStep n)
  · rw [S.midKnotDilate_apply_mem n k hk1 hk2 _ hf0 hf1 x hx]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [S.midKnotDilate_apply_mem n k hk1 hk2 (G i) (h0 i) (h1 i) x hx]; ring
  · rw [S.midKnotDilate_apply_of_not_mem n k hk1 hk2 _ hf0 hf1 x hx]
    exact (Finset.sum_eq_zero fun i _ ↦ by
      rw [S.midKnotDilate_apply_of_not_mem n k hk1 hk2 (G i) (h0 i) (h1 i) x hx, mul_zero]).symm

private theorem knotSpline_eq_zero_of_ge_half_right_dd (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n) + 1)) (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hx : ((k.1 : ℝ) + 1 / 2) * S.dyadicStep n ≤ (x : ℝ)) : S.knotSpline n k r x = 0 := by
  by_cases hk0 : k.1 = 0
  · rw [show k = ⟨0, Nat.succ_pos _⟩ from Fin.ext hk0, S.knotSpline_zero]
    let k0 : Fin (2 ^ (S.refinementExp * n)) := ⟨0, pow_pos (by norm_num) _⟩
    by_cases hmem : (x : ℝ) ∈ Set.Icc ((k0.1 : ℝ) * S.dyadicStep n)
        (((k0.1 : ℝ) + 1) * S.dyadicStep n)
    · rw [S.cellDilate_apply_mem n k0 _ _ _ x hmem,
        S.leftSpline_apply_eq_zero_of_half_le r ((le_div_iff₀ (S.dyadicStep_pos n)).2
          (by simp only [k0, hk0, Nat.cast_zero, zero_add] at hx ⊢; linarith)), mul_zero]
    · exact S.cellDilate_apply_of_not_mem n k0 _ _ _ x hmem
  · by_cases hk1 : k.1 = 2 ^ (S.refinementExp * n)
    · exfalso
      have hk' : (k.1 : ℝ) = (2 : ℝ) ^ (S.refinementExp * n) := by exact_mod_cast hk1
      have : (1 : ℝ) < ((k.1 : ℝ) + 1 / 2) * S.dyadicStep n := by
        rw [hk', add_mul, S.two_pow_mul_dyadicStep]; linarith [S.dyadicStep_pos n]
      linarith [x.2.2]
    · have ha : 1 ≤ k.1 := Nat.pos_of_ne_zero hk0
      have hb : k.1 < 2 ^ (S.refinementExp * n) := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) hk1
      rw [S.knotSpline_mid n k ha hb r]
      exact S.midKnotDilate_eq_zero_of_ge_right_dd n k.1 ha hb _ _ _ x hx

private theorem knotSpline_eq_zero_of_le_half_left_dd (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n) + 1)) (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hk0 : k.1 ≠ 0) (hx : (x : ℝ) ≤ ((k.1 : ℝ) - 1 / 2) * S.dyadicStep n) :
    S.knotSpline n k r x = 0 := by
  by_cases hk1 : k.1 = 2 ^ (S.refinementExp * n)
  · rw [show k = ⟨2 ^ (S.refinementExp * n), Nat.lt_succ_self _⟩ from Fin.ext hk1,
      S.knotSpline_last]
    let km : Fin (2 ^ (S.refinementExp * n)) :=
      ⟨2 ^ (S.refinementExp * n) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
    by_cases hmem : (x : ℝ) ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep n)
        (((km.1 : ℝ) + 1) * S.dyadicStep n)
    · rw [S.cellDilate_apply_mem n km _ _ _ x hmem]
      have hk1' : ((2 ^ (S.refinementExp * n) : ℕ) : ℝ) = (k.1 : ℝ) := by exact_mod_cast hk1.symm
      have hkm : (km.1 : ℝ) = (k.1 : ℝ) - 1 := by
        dsimp only [km]; rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_one, hk1']
      rw [S.rightSpline_apply_eq_zero_of_le_half r
        ((div_le_iff₀ (S.dyadicStep_pos n)).2 (by rw [hkm]; linarith)), mul_zero]
    · exact S.cellDilate_apply_of_not_mem n km _ _ _ x hmem
  · have ha : 1 ≤ k.1 := Nat.pos_of_ne_zero hk0
    have hb : k.1 < 2 ^ (S.refinementExp * n) := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) hk1
    rw [S.knotSpline_mid n k ha hb r]
    exact S.midKnotDilate_eq_zero_of_le_left_dd n k.1 ha hb _ _ _ x hx

private theorem midFineKnot_zero_dd (r : Fin (m + 1)) :
    S.knotSpline 1 ⟨2 ^ (S.refinementExp - 1), by
      have := S.two_le_refinementExp; have := S.halfM_spec_dd; rw [mul_one]; omega⟩ r
      ⟨0, by norm_num⟩ = 0 :=
  S.knotSpline_eq_zero_of_le_half_left_dd 1 _ r ⟨0, by norm_num⟩
    (Nat.pos_iff_ne_zero.1 (pow_pos (by norm_num) _))
    (by dsimp only; rw [sub_mul, S.halfM_mul_step_one_dd]; linarith [S.dyadicStep_one_le_quarter])

private theorem midFineKnot_one_dd (r : Fin (m + 1)) :
    S.knotSpline 1 ⟨2 ^ (S.refinementExp - 1), by
      have := S.two_le_refinementExp; have := S.halfM_spec_dd; rw [mul_one]; omega⟩ r
      ⟨1, by norm_num⟩ = 0 :=
  S.knotSpline_eq_zero_of_ge_half_right_dd 1 _ r ⟨1, by norm_num⟩
    (by dsimp only; rw [add_mul, S.halfM_mul_step_one_dd]; linarith [S.dyadicStep_one_le_quarter])

private theorem knotSpline_on_cell_left_dd (n : ℕ) (j : Fin (2 ^ (S.refinementExp * n)))
    (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep n) (((j.1 : ℝ) + 1) * S.dyadicStep n)) :
    S.knotSpline n ⟨j.1, Nat.lt_succ_of_lt j.2⟩ r x =
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
        S.leftSpline r ⟨((x : ℝ) - (j.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
          ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
           (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ := by
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = ⟨0, pow_pos (by norm_num) _⟩ := Fin.ext hj0; subst hj_eq
    rw [S.knotSpline_zero]
    exact S.cellDilate_apply_mem n ⟨0, pow_pos (by norm_num) _⟩ (S.leftSpline r) _ _ x hx
  · rw [S.knotSpline_mid n ⟨j.1, Nat.lt_succ_of_lt j.2⟩ (Nat.pos_of_ne_zero hj0) j.2 r]
    by_cases hmid : (x : ℝ) ≤ ((j.1 : ℝ) + 1 / 2) * S.dyadicStep n
    · rw [S.midKnotDilate_apply_mem n j.1 _ _ _ _ _ x
        ⟨by linarith [hx.1, S.dyadicStep_pos n], hmid⟩]
      congr 1; rw [midKnotSpline_apply, S.leftSpline_apply,
        S.midKnotFun_eq_leftSpline_of_half_le r
          ((le_div_iff₀ (S.dyadicStep_pos n)).2 (by linarith [hx.1]))]
      congr 1; field_simp [(S.dyadicStep_pos n).ne']; ring
    · rw [S.midKnotDilate_apply_of_not_mem n j.1 _ _ _ _ _ x (fun h ↦ hmid h.2),
        S.leftSpline_apply_eq_zero_of_half_le r
          ((le_div_iff₀ (S.dyadicStep_pos n)).2 (by linarith [not_le.1 hmid])), mul_zero]

private theorem knotSpline_on_cell_right_dd (n : ℕ) (j : Fin (2 ^ (S.refinementExp * n)))
    (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep n) (((j.1 : ℝ) + 1) * S.dyadicStep n)) :
    S.knotSpline n ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ r x =
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
        S.rightSpline r ⟨((x : ℝ) - (j.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
          ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
           (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ := by
  by_cases hj1 : j.1 + 1 = 2 ^ (S.refinementExp * n)
  · have hj_eq : j = ⟨2 ^ (S.refinementExp * n) - 1,
        Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    subst hj_eq
    rw [show (⟨(2 ^ (S.refinementExp * n) - 1) + 1, _⟩ : Fin (2 ^ (S.refinementExp * n) + 1)) =
        ⟨2 ^ (S.refinementExp * n), Nat.lt_succ_self _⟩ from
        Fin.ext (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))), S.knotSpline_last]
    exact S.cellDilate_apply_mem n _ (S.rightSpline r) _ _ x hx
  · have hjlt : j.1 + 1 < 2 ^ (S.refinementExp * n) :=
      Nat.lt_of_le_of_ne (Nat.succ_le_of_lt j.2) hj1
    rw [S.knotSpline_mid n ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_pos j.1) hjlt r]
    by_cases hmid : ((j.1 : ℝ) + 1 / 2) * S.dyadicStep n ≤ (x : ℝ)
    · have hmem : (x : ℝ) ∈ Set.Icc ((((j.1 + 1 : ℕ) : ℝ) - 1 / 2) * S.dyadicStep n)
          ((((j.1 + 1 : ℕ) : ℝ) + 1 / 2) * S.dyadicStep n) := by
        push_cast; exact ⟨by linarith, by linarith [hx.2, S.dyadicStep_pos n]⟩
      rw [S.midKnotDilate_apply_mem n (j.1 + 1) _ _ _ _ _ x hmem]
      congr 1; rw [midKnotSpline_apply, midKnotFun_def, S.rightSpline_apply]; dsimp only
      split_ifs with hcond
      · congr 1; push_cast; field_simp [(S.dyadicStep_pos n).ne']; ring
      · exact absurd ((div_le_iff₀ (S.dyadicStep_pos n)).2 (by push_cast; linarith [hx.2])) hcond
    · have hnmem : (x : ℝ) ∉ Set.Icc ((((j.1 + 1 : ℕ) : ℝ) - 1 / 2) * S.dyadicStep n)
          ((((j.1 + 1 : ℕ) : ℝ) + 1 / 2) * S.dyadicStep n) := fun h ↦ by
        push_cast at h; linarith [h.1]
      rw [S.midKnotDilate_apply_of_not_mem n (j.1 + 1) _ _ _ _ _ x hnmem,
        S.rightSpline_apply_eq_zero_of_le_half r
          ((div_le_iff₀ (S.dyadicStep_pos n)).2 (by linarith [not_le.1 hmid])), mul_zero]

private theorem inner_cellDilate_of_cell_match_dd (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (f g h : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : k.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (hf1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0)
    (hmatch : ∀ (x : Set.Icc (0 : ℝ) 1)
      (hx : (x : ℝ) ∈ Set.Icc ((k.1 : ℝ) * S.dyadicStep n) (((k.1 : ℝ) + 1) * S.dyadicStep n)),
      h x = ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
        g ⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
          ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
           (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩) :
    ⟪(S.cellDilate n k f hf0 hf1).toLp 2 unitIccComapMeasure ℝ,
      h.toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
      ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ := by
  rw [inner_toLp_unitIccComapMeasure, inner_toLp_unitIccComapMeasure]
  let F : C(Set.Icc (0 : ℝ) 1, ℝ) := S.cellDilate n k f hf0 hf1 * h
  let H : C(Set.Icc (0 : ℝ) 1, ℝ) := f * g
  exact integral_unitIcc_comp_affine_dd (S.cell_bounds_dd n k).1 (S.cell_bounds_dd n k).2.1
    (S.cell_bounds_dd n k).2.2 H F
    (fun x hx ↦ by
      simp only [F, H, ContinuousMap.mul_apply]
      rw [S.cellDilate_apply_mem n k f hf0 hf1 x hx, hmatch x hx]
      have hw : ((k.1 : ℝ) + 1) * S.dyadicStep n - (k.1 : ℝ) * S.dyadicStep n = S.dyadicStep n := by
        ring
      have hsub : (⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) /
          (((k.1 : ℝ) + 1) * S.dyadicStep n - (k.1 : ℝ) * S.dyadicStep n),
          ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 (S.cell_bounds_dd n k).2.1).le,
           (div_le_one (sub_pos.2 (S.cell_bounds_dd n k).2.1)).2 (by linarith [hx.2])⟩⟩ :
          Set.Icc (0 : ℝ) 1) =
          ⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
            ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
             (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ :=
        Subtype.ext (by dsimp only; rw [hw])
      rw [hsub, hw, ← S.scale_sq_eq_inv_step_dd n]; ring)
    (fun x hx ↦ by
      simp only [F, ContinuousMap.mul_apply]
      rw [S.cellDilate_apply_of_not_mem n k f hf0 hf1 x hx, zero_mul])

private theorem cellDilate_orth_mraSubmodule_of_orth (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n))) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : k.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (hf1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0)
    (hL : ∀ v ∈ S.leftEdgeSubmodule, ⟪f.toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0)
    (hR : ∀ v ∈ S.rightEdgeSubmodule, ⟪f.toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0)
    (hB : ∀ v ∈ S.bubbleSubmodule, ⟪f.toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0) :
    ∀ v ∈ S.mraSubmodule n,
      ⟪(S.cellDilate n k f hf0 hf1).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
  rw [mraSubmodule_def]
  refine orth_sup_right_dd (orth_iSup_right_dd fun j v hv ↦ ?_) (orth_iSup_right_dd fun j v hv ↦ ?_)
  · rw [knotSubmodule_def] at hv
    refine Submodule.span_induction (p := fun w _ ↦
        ⟪(S.cellDilate n k f hf0 hf1).toLp 2 unitIccComapMeasure ℝ, w⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
    rintro _ ⟨r, rfl⟩; dsimp only
    by_cases hjk : j.1 = k.1
    · rw [show j = ⟨k.1, Nat.lt_succ_of_lt k.2⟩ from Fin.ext hjk,
        S.inner_cellDilate_of_cell_match_dd n k f (S.leftSpline r) _ hf0 hf1
          (S.knotSpline_on_cell_left_dd n k r)]
      exact hL _ (by rw [S.leftEdgeSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)
    · by_cases hjk1 : j.1 = k.1 + 1
      · rw [show j = ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ from Fin.ext hjk1,
          S.inner_cellDilate_of_cell_match_dd n k f (S.rightSpline r) _ hf0 hf1
            (S.knotSpline_on_cell_right_dd n k r)]
        exact hR _ (by rw [S.rightEdgeSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)
      · refine inner_toLp_eq_zero_of_mul_eq_zero_dd fun x ↦ ?_
        by_cases hx : (x : ℝ) ∈ Set.Icc ((k.1 : ℝ) * S.dyadicStep n)
            (((k.1 : ℝ) + 1) * S.dyadicStep n)
        · rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hle : ((j.1 : ℝ) + 1 / 2) * S.dyadicStep n ≤ (k.1 : ℝ) * S.dyadicStep n :=
              mul_le_mul_of_nonneg_right
                (by have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
                    linarith) (S.dyadicStep_pos n).le
            rw [S.knotSpline_eq_zero_of_ge_half_right_dd n j r x (hle.trans hx.1), mul_zero]
          · have hge : ((k.1 : ℝ) + 1) * S.dyadicStep n ≤ ((j.1 : ℝ) - 1 / 2) * S.dyadicStep n :=
              mul_le_mul_of_nonneg_right
                (by have : (k.1 : ℝ) + 2 ≤ (j.1 : ℝ) := by
                      exact_mod_cast (show k.1 + 2 ≤ j.1 by omega)
                    linarith) (S.dyadicStep_pos n).le
            rw [S.knotSpline_eq_zero_of_le_half_left_dd n j r x (by omega) (hx.2.trans hge),
              mul_zero]
        · rw [S.cellDilate_apply_of_not_mem n k f hf0 hf1 x hx, zero_mul]
  · rw [cellBubbleSubmodule_def] at hv
    refine Submodule.span_induction (p := fun w _ ↦
        ⟪(S.cellDilate n k f hf0 hf1).toLp 2 unitIccComapMeasure ℝ, w⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
    rintro _ ⟨b, rfl⟩; dsimp only
    by_cases hjk : k = j
    · subst hjk
      rw [S.inner_cellDilate_same n k f (S.bubbleBasis b) hf0 hf1
        (Or.inr (S.bubbleBasis_zero b)) (Or.inr (S.bubbleBasis_one b))]
      exact hB _ (S.bubbleBasis_mem_bubbleSubmodule b)
    · exact S.inner_cellDilate_disjoint n hjk f (S.bubbleBasis b) hf0 hf1
        (Or.inr (S.bubbleBasis_zero b)) (Or.inr (S.bubbleBasis_one b))

private theorem cellDilate_comp_intKnot (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (j : Fin (2 ^ S.refinementExp - 1)) (r : Fin (m + 1))
    (h0 : k.1 = 0 ∨ S.knotSpline 1 ⟨j.1 + 1, by have := S.four_le_two_pow_K_dd; rw [mul_one]; omega⟩
      r ⟨0, by norm_num⟩ = 0)
    (h1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨
      S.knotSpline 1 ⟨j.1 + 1, by have := S.four_le_two_pow_K_dd; rw [mul_one]; omega⟩
        r ⟨1, by norm_num⟩ = 0) :
    S.cellDilate n k
        (S.knotSpline 1 ⟨j.1 + 1, by have := S.four_le_two_pow_K_dd; rw [mul_one]; omega⟩ r)
        h0 h1 =
      S.knotSpline (n + 1) ⟨k.1 * 2 ^ S.refinementExp + j.1 + 1, by
        have hj := j.2; have h4 := S.four_le_two_pow_K_dd
        have hkm : (k.1 + 1) * 2 ^ S.refinementExp ≤ 2 ^ (S.refinementExp * (n + 1)) := by
          rw [mul_add, mul_one, pow_add]
          exact Nat.mul_le_mul_right (2 ^ S.refinementExp) (Nat.succ_le_of_lt k.2)
        have hmul : (k.1 + 1) * 2 ^ S.refinementExp =
          k.1 * 2 ^ S.refinementExp + 2 ^ S.refinementExp :=
          by ring
        omega⟩ r := by
  have h4 := S.four_le_two_pow_K_dd; have hj := j.2
  have hkm : (k.1 + 1) * 2 ^ S.refinementExp ≤ 2 ^ (S.refinementExp * (n + 1)) := by
    rw [mul_add, mul_one, pow_add]
    exact Nat.mul_le_mul_right (2 ^ S.refinementExp) (Nat.succ_le_of_lt k.2)
  have hmul : (k.1 + 1) * 2 ^ S.refinementExp = k.1 * 2 ^ S.refinementExp + 2 ^ S.refinementExp :=
    by ring
  let k1 : Fin (2 ^ (S.refinementExp * 1) + 1) := ⟨j.1 + 1, by rw [mul_one]; omega⟩
  have hk1a : 1 ≤ k1.1 := by dsimp [k1]; omega
  have hk1b : k1.1 < 2 ^ (S.refinementExp * 1) := by dsimp [k1]; rw [mul_one]; omega
  let kn : Fin (2 ^ (S.refinementExp * (n + 1)) + 1) :=
    ⟨k.1 * 2 ^ S.refinementExp + j.1 + 1, by omega⟩
  have hkna : 1 ≤ kn.1 := by dsimp [kn]; omega
  have hknb : kn.1 < 2 ^ (S.refinementExp * (n + 1)) := by dsimp [kn]; omega
  have hkn_L : ((kn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1) =
      (k.1 : ℝ) * S.dyadicStep n + ((k1.1 : ℝ) - 1 / 2) * S.dyadicStep 1 * S.dyadicStep n := by
    rw [show (kn.1 : ℝ) = (k.1 : ℝ) * (2 : ℝ) ^ S.refinementExp + (k1.1 : ℝ) by
      dsimp only [kn, k1]; push_cast; ring, ← S.dyadicStep_mul_one_dd n]
    linear_combination (k.1 : ℝ) * S.dyadicStep n * S.two_pow_K_mul_step_one_dd
  have hkn_R : ((kn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1) =
      (k.1 : ℝ) * S.dyadicStep n + ((k1.1 : ℝ) + 1 / 2) * S.dyadicStep 1 * S.dyadicStep n := by
    rw [show (kn.1 : ℝ) = (k.1 : ℝ) * (2 : ℝ) ^ S.refinementExp + (k1.1 : ℝ) by
      dsimp only [kn, k1]; push_cast; ring, ← S.dyadicStep_mul_one_dd n]
    linear_combination (k.1 : ℝ) * S.dyadicStep n * S.two_pow_K_mul_step_one_dd
  ext x
  rw [show S.knotSpline (n + 1) kn r = S.midKnotDilate (n + 1) kn.1 hkna hknb (S.midKnotSpline r)
      (S.midKnotSpline_zero r) (S.midKnotSpline_one r) from S.knotSpline_mid (n + 1) kn hkna hknb r]
  by_cases hxk : (x : ℝ) ∈ Set.Icc ((k.1 : ℝ) * S.dyadicStep n) (((k.1 : ℝ) + 1) * S.dyadicStep n)
  · rw [S.cellDilate_apply_mem n k _ h0 h1 x hxk,
      show S.knotSpline 1 k1 r = S.midKnotDilate 1 k1.1 hk1a hk1b (S.midKnotSpline r)
        (S.midKnotSpline_zero r) (S.midKnotSpline_one r) from S.knotSpline_mid 1 k1 hk1a hk1b r]
    let u : Set.Icc (0 : ℝ) 1 := ⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
      ⟨div_nonneg (sub_nonneg.2 hxk.1) (S.dyadicStep_pos n).le,
       (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hxk.2])⟩⟩
    have hu_iff : (u : ℝ) ∈ Set.Icc (((k1.1 : ℝ) - 1 / 2) * S.dyadicStep 1)
        (((k1.1 : ℝ) + 1 / 2) * S.dyadicStep 1) ↔
        (x : ℝ) ∈ Set.Icc (((kn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1))
          (((kn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1)) := by
      have hp := S.dyadicStep_pos n
      rw [Set.mem_Icc, Set.mem_Icc, hkn_L, hkn_R]; dsimp only [u]
      rw [le_div_iff₀ hp, div_le_iff₀ hp]
      constructor <;> intro ⟨hL, hR⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hxn : (x : ℝ) ∈ Set.Icc (((kn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1))
        (((kn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1))
    · rw [S.midKnotDilate_apply_mem 1 k1.1 hk1a hk1b _ _ _ u (hu_iff.2 hxn),
        S.midKnotDilate_apply_mem (n + 1) kn.1 hkna hknb _ _ _ x hxn, ← mul_assoc,
        S.scale_mul_one_dd n]
      congr 2; apply Subtype.ext; dsimp only [u]
      rw [hkn_L, ← S.dyadicStep_mul_one_dd n]
      field_simp [(S.dyadicStep_pos n).ne', (S.dyadicStep_pos 1).ne']; ring
    · rw [S.midKnotDilate_apply_of_not_mem 1 k1.1 hk1a hk1b _ _ _ u (mt hu_iff.1 hxn),
        S.midKnotDilate_apply_of_not_mem (n + 1) kn.1 hkna hknb _ _ _ x hxn, mul_zero]
  · rw [S.cellDilate_apply_of_not_mem n k _ h0 h1 x hxk]
    refine (S.midKnotDilate_apply_of_not_mem (n + 1) kn.1 hkna hknb _ _ _ x fun hxn ↦ hxk ?_).symm
    rw [hkn_L, hkn_R] at hxn
    have hlo : 0 ≤ ((k1.1 : ℝ) - 1 / 2) * S.dyadicStep 1 * S.dyadicStep n :=
      mul_nonneg (mul_nonneg (by have : (1 : ℝ) ≤ (k1.1 : ℝ) := by exact_mod_cast hk1a
                                 linarith) (S.dyadicStep_pos 1).le) (S.dyadicStep_pos n).le
    have hhi : ((k1.1 : ℝ) + 1 / 2) * S.dyadicStep 1 ≤ 1 := by
      have hk1b' : k1.1 < 2 ^ S.refinementExp := by simpa only [mul_one] using hk1b
      have : (k1.1 : ℝ) + 1 ≤ (2 : ℝ) ^ S.refinementExp := by exact_mod_cast Nat.succ_le_of_lt hk1b'
      calc ((k1.1 : ℝ) + 1 / 2) * S.dyadicStep 1
          ≤ (2 : ℝ) ^ S.refinementExp * S.dyadicStep 1 :=
            mul_le_mul_of_nonneg_right (by linarith) (S.dyadicStep_pos 1).le
        _ = 1 := S.two_pow_K_mul_step_one_dd
    have := mul_le_mul_of_nonneg_right hhi (S.dyadicStep_pos n).le
    exact ⟨by linarith [hxn.1], by linarith [hxn.2]⟩

private theorem cellDilate_mem_mraSubmodule_succ_of_mem_cellFine (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n))) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : k.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (hf1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0)
    (hmem : f.toLp 2 unitIccComapMeasure ℝ ∈ S.cellFineSubmodule) :
    (S.cellDilate n k f hf0 hf1).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule (n + 1) := by
  let G : (Fin (2 ^ S.refinementExp) × Fin (Module.finrank ℝ S.bubbleSubmodule)) ⊕
      (Fin (2 ^ S.refinementExp - 1) × Fin (m + 1)) → C(Set.Icc (0 : ℝ) 1, ℝ)
    | Sum.inl (j, b) => S.cellDilate 1 ⟨j.1, by simpa only [mul_one] using j.2⟩ (S.bubbleBasis b)
        (Or.inr (S.bubbleBasis_zero b)) (Or.inr (S.bubbleBasis_one b))
    | Sum.inr (j, r) => S.knotSpline 1 ⟨j.1 + 1, by
        have := S.four_le_two_pow_K_dd; rw [mul_one]; omega⟩ r
  have hG0 : ∀ i, G i ⟨0, by norm_num⟩ = 0 := fun i ↦ match i with
    | Sum.inl (j, b) => by
        dsimp only [G]
        by_cases hj : j.1 = 0
        · have hmem0 : ((0 : ℝ)) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep 1)
              (((j.1 : ℝ) + 1) * S.dyadicStep 1) := by simp [hj, (S.dyadicStep_pos 1).le]
          rw [S.cellDilate_apply_mem 1 _ _ _ _ ⟨0, by norm_num⟩ hmem0]
          have hsub : ∀ h, (⟨((0 : ℝ) - (j.1 : ℝ) * S.dyadicStep 1) / S.dyadicStep 1, h⟩ :
              Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := fun _ ↦ Subtype.ext (by simp [hj])
          rw [hsub _, S.bubbleBasis_zero, mul_zero]
        · exact S.cellDilate_apply_of_not_mem 1 _ _ _ _ ⟨0, by norm_num⟩ fun h ↦ by
            have hpos : (0 : ℝ) < (j.1 : ℝ) * S.dyadicStep 1 :=
              mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hj)) (S.dyadicStep_pos 1)
            linarith [h.1]
    | Sum.inr (j, r) =>
        S.knotSpline_eq_zero_of_le_half_left_dd 1 _ r ⟨0, by norm_num⟩ (by simp)
          (by dsimp; push_cast
              exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j.1])
                (S.dyadicStep_pos 1).le)
  have hG1 : ∀ i, G i ⟨1, by norm_num⟩ = 0 := fun i ↦ match i with
    | Sum.inl (j, b) => by
        dsimp only [G]
        by_cases hj : j.1 + 1 = 2 ^ S.refinementExp
        · have hR : ((j.1 : ℝ) + 1) * S.dyadicStep 1 = 1 := by
            rw [show (j.1 : ℝ) + 1 = (2 : ℝ) ^ S.refinementExp by exact_mod_cast hj,
              S.two_pow_K_mul_step_one_dd]
          have hmem1 : (1 : ℝ) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep 1)
              (((j.1 : ℝ) + 1) * S.dyadicStep 1) := ⟨by linarith [S.dyadicStep_pos 1], hR.ge⟩
          rw [S.cellDilate_apply_mem 1 _ _ _ _ ⟨1, by norm_num⟩ hmem1]
          have hsub : ∀ h, (⟨((1 : ℝ) - (j.1 : ℝ) * S.dyadicStep 1) / S.dyadicStep 1, h⟩ :
              Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ := fun _ ↦ Subtype.ext (by
            dsimp only; rw [div_eq_one_iff_eq (S.dyadicStep_pos 1).ne']; linarith)
          rw [hsub _, S.bubbleBasis_one, mul_zero]
        · exact S.cellDilate_apply_of_not_mem 1 _ _ _ _ ⟨1, by norm_num⟩ fun h ↦ by
            have hlt : ((j.1 : ℝ) + 1) * S.dyadicStep 1 < 1 := by
              have : (j.1 : ℝ) + 1 < (2 : ℝ) ^ S.refinementExp := by
                exact_mod_cast Nat.lt_of_le_of_ne (Nat.succ_le_of_lt j.2) hj
              calc ((j.1 : ℝ) + 1) * S.dyadicStep 1
                  < (2 : ℝ) ^ S.refinementExp * S.dyadicStep 1 :=
                    mul_lt_mul_of_pos_right this (S.dyadicStep_pos 1)
                _ = 1 := S.two_pow_K_mul_step_one_dd
            linarith [h.2]
    | Sum.inr (j, r) =>
        S.knotSpline_eq_zero_of_ge_half_right_dd 1 _ r ⟨1, by norm_num⟩ (by
          dsimp; push_cast
          have h4 := S.four_le_two_pow_K_dd; have hj2 := j.2
          have hj : (j.1 : ℝ) + 1 + 1 / 2 ≤ (2 : ℝ) ^ S.refinementExp := by
            have : (j.1 : ℝ) + 2 ≤ (2 : ℝ) ^ S.refinementExp := by
              exact_mod_cast (by omega : j.1 + 2 ≤ 2 ^ S.refinementExp)
            linarith
          calc ((j.1 : ℝ) + 1 + 1 / 2) * S.dyadicStep 1
              ≤ (2 : ℝ) ^ S.refinementExp * S.dyadicStep 1 :=
                mul_le_mul_of_nonneg_right hj (S.dyadicStep_pos 1).le
            _ = 1 := S.two_pow_K_mul_step_one_dd)
  have hle : S.cellFineSubmodule ≤
      Submodule.span ℝ (Set.range fun i ↦ (G i).toLp 2 unitIccComapMeasure ℝ) := by
    rw [S.cellFineSubmodule_def]
    refine sup_le (iSup_le fun j ↦ ?_) (iSup_le fun j ↦ ?_)
    · rw [cellBubbleSubmodule_def, Submodule.span_le]; rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl (j, b), rfl⟩
    · rw [knotSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr (j, r), rfl⟩
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hle hmem) with ⟨c, hc⟩
  have hf_eq : f = ∑ i, c i • G i :=
    continuousMap_eq_of_toLp_eq_dd (by simpa only [map_sum, map_smul] using hc.symm)
  subst hf_eq
  rw [S.cellDilate_sum n k c G (fun i ↦ Or.inr (hG0 i)) (fun i ↦ Or.inr (hG1 i)) hf0 hf1,
    map_sum]
  refine Submodule.sum_mem _ fun idx _ ↦ ?_
  rw [map_smul]; refine Submodule.smul_mem _ _ ?_
  rcases idx with ⟨j, b⟩ | ⟨j, r⟩
  · dsimp only [G]
    rw [S.cellDilate_comp n k j (S.bubbleBasis b) (Or.inr (S.bubbleBasis_zero b))
      (Or.inr (S.bubbleBasis_one b)) _ _ (Or.inr (S.bubbleBasis_zero b))
      (Or.inr (S.bubbleBasis_one b)), mraSubmodule_def]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _
      (by rw [cellBubbleSubmodule_def]; exact Submodule.subset_span ⟨b, rfl⟩))
  · dsimp only [G]
    rw [S.cellDilate_comp_intKnot n k j r _ _, mraSubmodule_def]
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem _
      (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))

private theorem midKnotDilate_midLeftHalfRes (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (r : Fin (m + 1)) :
    S.midKnotDilate n k hk1 hk2 (S.midLeftHalfResSpline r)
        (S.midLeftHalfResSpline_zero_dd r) (S.midLeftHalfResSpline_one_dd r) =
      S.cellDilate n ⟨k - 1, by omega⟩ (S.rightResSpline r)
        (Or.inr (S.rightResSpline_zero_dd r)) (Or.inr (S.rightResSpline_one_dd r)) := by
  let km : Fin (2 ^ (S.refinementExp * n)) := ⟨k - 1, by omega⟩
  have hkm : (km.1 : ℝ) = (k : ℝ) - 1 := by
    dsimp only [km]; rw [Nat.cast_sub hk1, Nat.cast_one]
  ext x
  by_cases hmemM : (x : ℝ) ∈ Set.Icc (((k : ℝ) - 1 / 2) * S.dyadicStep n)
      (((k : ℝ) + 1 / 2) * S.dyadicStep n)
  · rw [S.midKnotDilate_apply_mem n k hk1 hk2 _ _ _ x hmemM, midLeftHalfResSpline_apply]
    by_cases hle : (x : ℝ) ≤ (k : ℝ) * S.dyadicStep n
    · have hmemC : (x : ℝ) ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep n)
          (((km.1 : ℝ) + 1) * S.dyadicStep n) := by
        rw [Set.mem_Icc, hkm]; exact ⟨by linarith [hmemM.1, S.dyadicStep_pos n], by linarith⟩
      rw [S.cellDilate_apply_mem n km _ _ _ x hmemC, rightResSpline_apply]
      congr 3; dsimp only; rw [hkm]; field_simp [(S.dyadicStep_pos n).ne']; ring
    · push Not at hle
      have hnotC : (x : ℝ) ∉ Set.Icc ((km.1 : ℝ) * S.dyadicStep n)
          (((km.1 : ℝ) + 1) * S.dyadicStep n) := fun h ↦ by rw [hkm] at h; linarith [h.2]
      rw [S.cellDilate_apply_of_not_mem n km _ _ _ x hnotC]
      have hneg : 1 / 2 - ((x : ℝ) - ((k : ℝ) - 1 / 2) * S.dyadicStep n) / S.dyadicStep n ≤ 0 := by
        have := (le_div_iff₀ (S.dyadicStep_pos n)).2 (by linarith : 1 / 2 * S.dyadicStep n ≤
          (x : ℝ) - ((k : ℝ) - 1 / 2) * S.dyadicStep n)
        linarith
      rw [S.leftResFun_eq_zero_of_le_zero r hneg, mul_zero, mul_zero]
  · rw [S.midKnotDilate_apply_of_not_mem n k hk1 hk2 _ _ _ x hmemM]
    by_cases hmemC : (x : ℝ) ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep n)
        (((km.1 : ℝ) + 1) * S.dyadicStep n)
    · rw [S.cellDilate_apply_mem n km _ _ _ x hmemC, rightResSpline_apply]
      have hlt : (x : ℝ) < ((k : ℝ) - 1 / 2) * S.dyadicStep n := by
        by_contra hge; push Not at hge
        rw [Set.mem_Icc, hkm] at hmemC
        exact hmemM ⟨hge, by linarith [hmemC.2, S.dyadicStep_pos n]⟩
      have hge_half : (1 / 2 : ℝ) ≤
          1 - ((x : ℝ) - (km.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n := by
        have := (div_le_iff₀ (S.dyadicStep_pos n)).2 (by rw [hkm]; linarith :
          (x : ℝ) - (km.1 : ℝ) * S.dyadicStep n ≤ 1 / 2 * S.dyadicStep n)
        linarith
      rw [S.leftResFun_eq_zero_of_half_le r hge_half, mul_zero, mul_zero]
    · rw [S.cellDilate_apply_of_not_mem n km _ _ _ x hmemC]

private theorem midKnotDilate_midRightHalfRes (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (r : Fin (m + 1)) :
    S.midKnotDilate n k hk1 hk2 (S.midRightHalfResSpline r)
        (S.midRightHalfResSpline_zero_dd r) (S.midRightHalfResSpline_one_dd r) =
      S.cellDilate n ⟨k, hk2⟩ (S.leftResSpline r)
        (Or.inr (S.leftResSpline_zero_dd r)) (Or.inr (S.leftResSpline_one_dd r)) := by
  let kf : Fin (2 ^ (S.refinementExp * n)) := ⟨k, hk2⟩
  ext x
  by_cases hmemM : (x : ℝ) ∈ Set.Icc (((k : ℝ) - 1 / 2) * S.dyadicStep n)
      (((k : ℝ) + 1 / 2) * S.dyadicStep n)
  · rw [S.midKnotDilate_apply_mem n k hk1 hk2 _ _ _ x hmemM, midRightHalfResSpline_apply]
    by_cases hge : (k : ℝ) * S.dyadicStep n ≤ (x : ℝ)
    · have hmemC : (x : ℝ) ∈ Set.Icc ((kf.1 : ℝ) * S.dyadicStep n)
          (((kf.1 : ℝ) + 1) * S.dyadicStep n) :=
        ⟨hge, by dsimp [kf]; linarith [hmemM.2, S.dyadicStep_pos n]⟩
      rw [S.cellDilate_apply_mem n kf _ _ _ x hmemC, leftResSpline_apply]
      congr 2; dsimp only [kf]; field_simp [(S.dyadicStep_pos n).ne']; ring
    · push Not at hge
      have hnotC : (x : ℝ) ∉ Set.Icc ((kf.1 : ℝ) * S.dyadicStep n)
          (((kf.1 : ℝ) + 1) * S.dyadicStep n) := fun h ↦ by dsimp [kf] at h; linarith [h.1]
      rw [S.cellDilate_apply_of_not_mem n kf _ _ _ x hnotC]
      have hneg : ((x : ℝ) - ((k : ℝ) - 1 / 2) * S.dyadicStep n) / S.dyadicStep n - 1 / 2 ≤ 0 := by
        have := (div_le_iff₀ (S.dyadicStep_pos n)).2 (by linarith :
          (x : ℝ) - ((k : ℝ) - 1 / 2) * S.dyadicStep n ≤ 1 / 2 * S.dyadicStep n)
        linarith
      rw [S.leftResFun_eq_zero_of_le_zero r hneg, mul_zero]
  · rw [S.midKnotDilate_apply_of_not_mem n k hk1 hk2 _ _ _ x hmemM]
    by_cases hmemC : (x : ℝ) ∈ Set.Icc ((kf.1 : ℝ) * S.dyadicStep n)
        (((kf.1 : ℝ) + 1) * S.dyadicStep n)
    · rw [S.cellDilate_apply_mem n kf _ _ _ x hmemC, leftResSpline_apply]
      have hgt : ((k : ℝ) + 1 / 2) * S.dyadicStep n < (x : ℝ) := by
        by_contra hle; push Not at hle
        exact hmemM ⟨by dsimp [kf] at hmemC; linarith [hmemC.1, S.dyadicStep_pos n], hle⟩
      have hge_half : (1 / 2 : ℝ) ≤
          ((x : ℝ) - (kf.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n :=
        (le_div_iff₀ (S.dyadicStep_pos n)).2 (by dsimp [kf]; linarith)
      rw [S.leftResFun_eq_zero_of_half_le r hge_half, mul_zero]
    · rw [S.cellDilate_apply_of_not_mem n kf _ _ _ x hmemC]

private theorem midKnotDilate_midFineKnot (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (r : Fin (m + 1)) :
    S.midKnotDilate n k hk1 hk2
        (S.knotSpline 1 ⟨2 ^ (S.refinementExp - 1), by
          have := S.two_le_refinementExp; have := S.halfM_spec_dd; rw [mul_one]; omega⟩ r)
        (S.midFineKnot_zero_dd r) (S.midFineKnot_one_dd r) =
      S.knotSpline (n + 1) ⟨k * 2 ^ S.refinementExp, Nat.lt_succ_of_lt (S.mul_pow_K_lt hk2)⟩ r := by
  let halfM : ℕ := 2 ^ (S.refinementExp - 1)
  have hK := S.two_le_refinementExp; have hhalf := S.halfM_spec_dd
  have hh1 : 1 ≤ halfM := Nat.one_le_pow _ 2 (by norm_num)
  have hh2 : halfM < 2 ^ (S.refinementExp * 1) := by rw [mul_one]; omega
  let halfK : Fin (2 ^ (S.refinementExp * 1) + 1) := ⟨halfM, by rw [mul_one]; omega⟩
  let kn : Fin (2 ^ (S.refinementExp * (n + 1)) + 1) :=
    ⟨k * 2 ^ S.refinementExp, Nat.lt_succ_of_lt (S.mul_pow_K_lt hk2)⟩
  have hkna : 1 ≤ kn.1 := by dsimp [kn]; have := S.four_le_two_pow_K_dd; nlinarith
  have hknb : kn.1 < 2 ^ (S.refinementExp * (n + 1)) := S.mul_pow_K_lt hk2
  have hkn_L : ((kn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1) =
      ((k : ℝ) - 1 / 2) * S.dyadicStep n +
        ((halfM : ℝ) - 1 / 2) * S.dyadicStep 1 * S.dyadicStep n := by
    rw [show (kn.1 : ℝ) = (k : ℝ) * (2 : ℝ) ^ S.refinementExp by dsimp [kn]; push_cast; rfl,
      ← S.dyadicStep_mul_one_dd n, sub_mul (halfM : ℝ), S.halfM_mul_step_one_dd]
    linear_combination (k : ℝ) * S.dyadicStep n * S.two_pow_K_mul_step_one_dd
  have hkn_R : ((kn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1) =
      ((k : ℝ) - 1 / 2) * S.dyadicStep n +
        ((halfM : ℝ) + 1 / 2) * S.dyadicStep 1 * S.dyadicStep n := by
    rw [show (kn.1 : ℝ) = (k : ℝ) * (2 : ℝ) ^ S.refinementExp by dsimp [kn]; push_cast; rfl,
      ← S.dyadicStep_mul_one_dd n, add_mul (halfM : ℝ), S.halfM_mul_step_one_dd]
    linear_combination (k : ℝ) * S.dyadicStep n * S.two_pow_K_mul_step_one_dd
  ext x
  rw [show S.knotSpline (n + 1) kn r = S.midKnotDilate (n + 1) kn.1 hkna hknb (S.midKnotSpline r)
      (S.midKnotSpline_zero r) (S.midKnotSpline_one r) from S.knotSpline_mid (n + 1) kn hkna hknb r]
  by_cases hxk : (x : ℝ) ∈ Set.Icc (((k : ℝ) - 1 / 2) * S.dyadicStep n)
      (((k : ℝ) + 1 / 2) * S.dyadicStep n)
  · rw [S.midKnotDilate_apply_mem n k hk1 hk2 _ _ _ x hxk,
      show S.knotSpline 1 halfK r = S.midKnotDilate 1 halfM hh1 hh2 (S.midKnotSpline r)
        (S.midKnotSpline_zero r) (S.midKnotSpline_one r) from S.knotSpline_mid 1 halfK hh1 hh2 r]
    let u : Set.Icc (0 : ℝ) 1 := ⟨((x : ℝ) - ((k : ℝ) - 1 / 2) * S.dyadicStep n) / S.dyadicStep n,
      ⟨div_nonneg (sub_nonneg.2 hxk.1) (S.dyadicStep_pos n).le,
       (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hxk.2])⟩⟩
    have hu_iff : (u : ℝ) ∈ Set.Icc (((halfM : ℝ) - 1 / 2) * S.dyadicStep 1)
        (((halfM : ℝ) + 1 / 2) * S.dyadicStep 1) ↔
        (x : ℝ) ∈ Set.Icc (((kn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1))
          (((kn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1)) := by
      have hp := S.dyadicStep_pos n
      rw [Set.mem_Icc, Set.mem_Icc, hkn_L, hkn_R]; dsimp only [u]
      rw [le_div_iff₀ hp, div_le_iff₀ hp]
      constructor <;> intro ⟨hL, hR⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hxn : (x : ℝ) ∈ Set.Icc (((kn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1))
        (((kn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1))
    · rw [S.midKnotDilate_apply_mem 1 halfM hh1 hh2 _ _ _ u (hu_iff.2 hxn),
        S.midKnotDilate_apply_mem (n + 1) kn.1 hkna hknb _ _ _ x hxn, ← mul_assoc,
        S.scale_mul_one_dd n]
      congr 2; apply Subtype.ext; dsimp only [u]
      rw [hkn_L, ← S.dyadicStep_mul_one_dd n]
      field_simp [(S.dyadicStep_pos n).ne', (S.dyadicStep_pos 1).ne']; ring
    · rw [S.midKnotDilate_apply_of_not_mem 1 halfM hh1 hh2 _ _ _ u (mt hu_iff.1 hxn),
        S.midKnotDilate_apply_of_not_mem (n + 1) kn.1 hkna hknb _ _ _ x hxn, mul_zero]
  · rw [S.midKnotDilate_apply_of_not_mem n k hk1 hk2 _ _ _ x hxk]
    refine (S.midKnotDilate_apply_of_not_mem (n + 1) kn.1 hkna hknb _ _ _ x fun hxn ↦ hxk ?_).symm
    rw [hkn_L, hkn_R] at hxn
    have hlo : 0 ≤ ((halfM : ℝ) - 1 / 2) * S.dyadicStep 1 * S.dyadicStep n := by
      rw [sub_mul, S.halfM_mul_step_one_dd]
      exact mul_nonneg (by linarith [S.dyadicStep_one_le_quarter]) (S.dyadicStep_pos n).le
    have hhi : ((halfM : ℝ) + 1 / 2) * S.dyadicStep 1 ≤ 1 := by
      rw [add_mul, S.halfM_mul_step_one_dd]; linarith [S.dyadicStep_one_le_quarter]
    have := mul_le_mul_of_nonneg_right hhi (S.dyadicStep_pos n).le
    exact ⟨by linarith [hxn.1], by linarith [hxn.2]⟩

private theorem inner_cellDilate_fineMidKnot_eq_zero (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n))) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j < 2 ^ (S.refinementExp * n)) (r : Fin (m + 1))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : f ⟨0, by norm_num⟩ = 0) (hf1 : f ⟨1, by norm_num⟩ = 0)
    (hf_mem : f.toLp 2 unitIccComapMeasure ℝ ∈ S.cellFineSubmodule) :
    ⟪(S.cellDilate n k f (Or.inr hf0) (Or.inr hf1)).toLp 2 unitIccComapMeasure ℝ,
      (S.knotSpline (n + 1) ⟨j * 2 ^ S.refinementExp,
        Nat.lt_succ_of_lt (S.mul_pow_K_lt hj2)⟩ r).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  let jn : Fin (2 ^ (S.refinementExp * (n + 1)) + 1) :=
    ⟨j * 2 ^ S.refinementExp, Nat.lt_succ_of_lt (S.mul_pow_K_lt hj2)⟩
  have hjna : 1 ≤ jn.1 := by dsimp [jn]; have := S.four_le_two_pow_K_dd; nlinarith
  have hjnb : jn.1 < 2 ^ (S.refinementExp * (n + 1)) := S.mul_pow_K_lt hj2
  have hjn_pt : (jn.1 : ℝ) * S.dyadicStep (n + 1) = (j : ℝ) * S.dyadicStep n := by
    dsimp only [jn]; push_cast; rw [← S.dyadicStep_mul_one_dd n]
    linear_combination (j : ℝ) * S.dyadicStep n * S.two_pow_K_mul_step_one_dd
  by_cases hkj : k.1 = j
  · have hmatch : ∀ (x : Set.Icc (0 : ℝ) 1)
        (hx : (x : ℝ) ∈ Set.Icc ((k.1 : ℝ) * S.dyadicStep n) (((k.1 : ℝ) + 1) * S.dyadicStep n)),
        S.knotSpline (n + 1) jn r x =
          ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
            S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r
              ⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
                ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
                 (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ := by
      intro x hx
      let u : Set.Icc (0 : ℝ) 1 := ⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
        ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
         (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩
      rw [S.knotSpline_mid (n + 1) jn hjna hjnb r, S.knotSpline_zero 1 r]
      by_cases hle : (x : ℝ) ≤ ((jn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1)
      · have hmemJ : (x : ℝ) ∈ Set.Icc (((jn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1))
            (((jn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1)) := by
          rw [Set.mem_Icc, sub_mul, hjn_pt, ← hkj]
          exact ⟨by linarith [hx.1, S.dyadicStep_pos (n + 1)], hle⟩
        have hmem0 : (u : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep 1)
            ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep 1) := by
          simp only [Set.mem_Icc, Nat.cast_zero, zero_mul, zero_add, one_mul, u]
          refine ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
            (div_le_iff₀ (S.dyadicStep_pos n)).2 ?_⟩
          rw [add_mul, hjn_pt, ← hkj] at hle
          rw [mul_comm (S.dyadicStep 1), S.dyadicStep_mul_one_dd n]
          linarith [S.dyadicStep_pos (n + 1)]
        rw [S.midKnotDilate_apply_mem (n + 1) jn.1 hjna hjnb _ _ _ x hmemJ,
          S.cellDilate_apply_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ u hmem0, ← mul_assoc,
          S.scale_mul_one_dd n, midKnotSpline_apply, S.leftSpline_apply,
          S.midKnotFun_eq_leftSpline_of_half_le r ((le_div_iff₀ (S.dyadicStep_pos (n + 1))).2
            (by rw [sub_mul, hjn_pt, ← hkj]; linarith [hx.1]))]
        congr 2; dsimp only [u]; rw [Nat.cast_zero, zero_mul, sub_zero, sub_mul, hjn_pt, ← hkj,
          ← S.dyadicStep_mul_one_dd n]
        field_simp [(S.dyadicStep_pos n).ne', (S.dyadicStep_pos 1).ne']; ring
      · push Not at hle
        rw [S.midKnotDilate_apply_of_not_mem (n + 1) jn.1 hjna hjnb _ _ _ x
          (fun h ↦ by linarith [h.2])]
        by_cases hmem0 : (u : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep 1)
            ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep 1)
        · rw [S.cellDilate_apply_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ u hmem0]
          have hge_half : (1 / 2 : ℝ) ≤
              ((u : ℝ) - ((0 : ℕ) : ℝ) * S.dyadicStep 1) / S.dyadicStep 1 := by
            rw [Nat.cast_zero, zero_mul, sub_zero, le_div_iff₀ (S.dyadicStep_pos 1)]
            dsimp only [u]; rw [le_div_iff₀ (S.dyadicStep_pos n), mul_assoc,
              mul_comm (S.dyadicStep 1), S.dyadicStep_mul_one_dd n]
            rw [add_mul, hjn_pt, ← hkj] at hle; linarith
          rw [S.leftSpline_apply_eq_zero_of_half_le r hge_half, mul_zero, mul_zero]
        · rw [S.cellDilate_apply_of_not_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ u hmem0, mul_zero]
    rw [S.inner_cellDilate_of_cell_match_dd n k f _ _ (Or.inr hf0) (Or.inr hf1) hmatch]
    exact S.cellFineSubmodule_orth_leftFineKnot _ hf_mem _
      (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)
  · by_cases hkj1 : k.1 + 1 = j
    · have hmatch : ∀ (x : Set.Icc (0 : ℝ) 1)
          (hx : (x : ℝ) ∈ Set.Icc ((k.1 : ℝ) * S.dyadicStep n) (((k.1 : ℝ) + 1) * S.dyadicStep n)),
          S.knotSpline (n + 1) jn r x =
            ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
              S.knotSpline 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ r
                ⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
                  ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
                   (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ := by
        intro x hx
        let u : Set.Icc (0 : ℝ) 1 := ⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
          ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
           (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩
        let km : Fin (2 ^ (S.refinementExp * 1)) :=
          ⟨2 ^ (S.refinementExp * 1) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
        have hkm_cast : (km.1 : ℝ) * S.dyadicStep 1 = 1 - S.dyadicStep 1 := by
          dsimp only [km]; rw [mul_one, Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)),
            Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_mul, S.two_pow_K_mul_step_one_dd,
            one_mul]
        have hkm1_cast : ((km.1 : ℝ) + 1) * S.dyadicStep 1 = 1 := by
          rw [add_mul, one_mul, hkm_cast]; ring
        have hkj' : (j : ℝ) = (k.1 : ℝ) + 1 := by exact_mod_cast hkj1.symm
        rw [S.knotSpline_mid (n + 1) jn hjna hjnb r, S.knotSpline_last 1 r]
        by_cases hge : ((jn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1) ≤ (x : ℝ)
        · have hmemJ : (x : ℝ) ∈ Set.Icc (((jn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1))
              (((jn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1)) := by
            rw [Set.mem_Icc, add_mul, hjn_pt, hkj']
            exact ⟨hge, by linarith [hx.2, S.dyadicStep_pos (n + 1)]⟩
          have hmemM : (u : ℝ) ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep 1)
              (((km.1 : ℝ) + 1) * S.dyadicStep 1) := by
            rw [Set.mem_Icc, hkm_cast, hkm1_cast]; dsimp only [u]
            refine ⟨(le_div_iff₀ (S.dyadicStep_pos n)).2 ?_,
              (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩
            rw [sub_mul, hjn_pt, hkj'] at hge
            rw [sub_mul, one_mul, mul_comm (S.dyadicStep 1), S.dyadicStep_mul_one_dd n]
            linarith [S.dyadicStep_pos (n + 1)]
          rw [S.midKnotDilate_apply_mem (n + 1) jn.1 hjna hjnb _ _ _ x hmemJ,
            S.cellDilate_apply_mem 1 km _ _ _ u hmemM, ← mul_assoc, S.scale_mul_one_dd n,
            midKnotSpline_apply, midKnotFun_def, S.rightSpline_apply]
          have hle_half : ((x : ℝ) - ((jn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1)) /
              S.dyadicStep (n + 1) ≤ 1 / 2 := by
            rw [div_le_iff₀ (S.dyadicStep_pos (n + 1)), sub_mul, hjn_pt, hkj']; linarith [hx.2]
          simp only [hle_half, ↓reduceIte]; congr 2; dsimp only [u]
          rw [hkm_cast, sub_mul, hjn_pt, hkj', ← S.dyadicStep_mul_one_dd n]
          field_simp [(S.dyadicStep_pos n).ne', (S.dyadicStep_pos 1).ne']; ring
        · push Not at hge
          rw [S.midKnotDilate_apply_of_not_mem (n + 1) jn.1 hjna hjnb _ _ _ x
            (fun h ↦ by linarith [h.1])]
          by_cases hmemM : (u : ℝ) ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep 1)
              (((km.1 : ℝ) + 1) * S.dyadicStep 1)
          · rw [S.cellDilate_apply_mem 1 km _ _ _ u hmemM]
            have hle_half : ((u : ℝ) - (km.1 : ℝ) * S.dyadicStep 1) / S.dyadicStep 1 ≤ 1 / 2 := by
              rw [div_le_iff₀ (S.dyadicStep_pos 1), hkm_cast]; dsimp only [u]
              rw [sub_le_iff_le_add, div_le_iff₀ (S.dyadicStep_pos n)]
              rw [sub_mul, hjn_pt, hkj'] at hge
              have : (1 - S.dyadicStep 1 + 1 / 2 * S.dyadicStep 1) * S.dyadicStep n =
                  S.dyadicStep n - 1 / 2 * S.dyadicStep (n + 1) := by
                rw [← S.dyadicStep_mul_one_dd n]; ring
              linarith
            rw [S.rightSpline_apply_eq_zero_of_le_half r hle_half, mul_zero, mul_zero]
          · rw [S.cellDilate_apply_of_not_mem 1 km _ _ _ u hmemM, mul_zero]
      rw [S.inner_cellDilate_of_cell_match_dd n k f _ _ (Or.inr hf0) (Or.inr hf1) hmatch]
      exact S.cellFineSubmodule_orth_rightFineKnot _ hf_mem _
        (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)
    · refine inner_toLp_eq_zero_of_mul_eq_zero_dd fun x ↦ ?_
      by_cases hx : (x : ℝ) ∈ Set.Icc ((k.1 : ℝ) * S.dyadicStep n)
          (((k.1 : ℝ) + 1) * S.dyadicStep n)
      · have hstep_le : S.dyadicStep (n + 1) ≤ S.dyadicStep n := by
          rw [← S.dyadicStep_mul_one_dd n]
          exact (mul_le_mul_of_nonneg_left (show S.dyadicStep 1 ≤ 1 by
            linarith [S.dyadicStep_one_le_quarter]) (S.dyadicStep_pos n).le).trans (by rw [mul_one])
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have hge : ((k.1 : ℝ) + 1) * S.dyadicStep n ≤
              ((jn.1 : ℝ) - 1 / 2) * S.dyadicStep (n + 1) := by
            rw [sub_mul, add_mul, one_mul, hjn_pt]
            have h2 : (k.1 : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast (show k.1 + 2 ≤ j by omega)
            have hmul := mul_le_mul_of_nonneg_right h2 (S.dyadicStep_pos n).le
            rw [add_mul] at hmul; linarith [S.dyadicStep_pos (n + 1)]
          rw [S.knotSpline_eq_zero_of_le_half_left_dd (n + 1) jn r x (by omega) (hx.2.trans hge),
            mul_zero]
        · have hle : ((jn.1 : ℝ) + 1 / 2) * S.dyadicStep (n + 1) ≤ (k.1 : ℝ) * S.dyadicStep n := by
            rw [add_mul, hjn_pt]
            have h1 : (j : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            have hmul := mul_le_mul_of_nonneg_right h1 (S.dyadicStep_pos n).le
            rw [add_mul, one_mul] at hmul; linarith [S.dyadicStep_pos (n + 1)]
          rw [S.knotSpline_eq_zero_of_ge_half_right_dd (n + 1) jn r x (hle.trans hx.1), mul_zero]
      · rw [S.cellDilate_apply_of_not_mem n k f (Or.inr hf0) (Or.inr hf1) x hx, zero_mul]

/-! ### 1. Level-`(n + 1)` MRA Membership and Level-`n` Orthogonality -/

/-- Every level-`n` dilated left-boundary detail prototype lies in `S.mraSubmodule (n + 1)`. -/
theorem cellDilate_protoLeft_mem_mraSubmodule_succ (n : ℕ) (i : Fin (m + 1)) :
    (S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.protoLeft i) (Or.inl rfl)
      (Or.inr (S.protoLeft_apply_of_half_le i (by norm_num)))).toLp 2 unitIccComapMeasure ℝ ∈
      S.mraSubmodule (n + 1) := by
  let G : Fin (m + 1) ⊕ Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)
    | Sum.inl r => S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r
    | Sum.inr r => S.leftResSpline r
  have hG1 : ∀ idx, G idx ⟨1, by norm_num⟩ = 0 := fun idx ↦ match idx with
    | Sum.inl r => S.knotSpline_eq_zero_of_ge_half_right_dd 1 _ r ⟨1, by norm_num⟩ (by
        dsimp only; rw [Nat.cast_zero, zero_add]; linarith [S.dyadicStep_one_le_quarter])
    | Sum.inr r => S.leftResSpline_one_dd r
  have hle : S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩ ⊔ S.leftResSubmodule ≤
      Submodule.span ℝ (Set.range fun idx ↦ (G idx).toLp 2 unitIccComapMeasure ℝ) := by
    refine sup_le ?_ ?_
    · rw [knotSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl r, rfl⟩
    · rw [leftResSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr r, rfl⟩
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hle (S.protoLeft_mem_leftAmbient i)) with
    ⟨c, hc⟩
  have hfeq : S.protoLeft i = ∑ idx, c idx • G idx :=
    continuousMap_eq_of_toLp_eq_dd (by simpa only [map_sum, map_smul] using hc.symm)
  have hcd : S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.protoLeft i) (Or.inl rfl)
      (Or.inr (S.protoLeft_apply_of_half_le i (by norm_num))) =
      ∑ idx, c idx • S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (G idx) (Or.inl rfl)
        (Or.inr (hG1 idx)) := by
    convert S.cellDilate_sum n ⟨0, pow_pos (by norm_num) _⟩ c G (fun _ ↦ Or.inl rfl)
      (fun idx ↦ Or.inr (hG1 idx)) (Or.inl rfl)
      (Or.inr (by rw [← hfeq]; exact S.protoLeft_apply_of_half_le i (by norm_num)))
  rw [hcd, map_sum]
  refine Submodule.sum_mem _ fun idx _ ↦ ?_
  rw [map_smul]; refine Submodule.smul_mem _ _ ?_
  rcases idx with r | r
  · have hknot : S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (G (Sum.inl r)) (Or.inl rfl)
        (Or.inr (hG1 (Sum.inl r))) = S.knotSpline (n + 1) ⟨0, Nat.succ_pos _⟩ r := by
      have hcomp := S.cellDilate_comp n ⟨0, pow_pos (by norm_num) _⟩ ⟨0, pow_pos (by norm_num) _⟩
        (S.leftSpline r) (Or.inl rfl)
        (Or.inr (S.leftSpline_apply_eq_zero_of_half_le r (by norm_num))) (Or.inl rfl)
        (Or.inr (by rw [← S.knotSpline_zero 1 r]; exact hG1 (Sum.inl r))) (Or.inl (by simp))
        (Or.inr (S.leftSpline_apply_eq_zero_of_half_le r (by norm_num)))
      rw [S.knotSpline_zero (n + 1) r]
      exact (S.cellDilate_congr_f _ (S.knotSpline_zero 1 r)).trans
        (hcomp.trans (S.cellDilate_congr_k (Fin.ext (by simp)) _))
    rw [hknot, mraSubmodule_def]
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos _⟩
      (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))
  · exact S.cellDilate_mem_mraSubmodule_succ_of_mem_cellFine n ⟨0, pow_pos (by norm_num) _⟩
      (S.leftResSpline r) (Or.inl rfl) (Or.inr (hG1 (Sum.inr r)))
      (S.leftResSubmodule_le_cellFineSubmodule (by
        rw [leftResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))

/-- Every level-`n` dilated left-boundary detail prototype is orthogonal to `S.mraSubmodule n`. -/
theorem cellDilate_protoLeft_orth_mraSubmodule (n : ℕ) (i : Fin (m + 1)) :
    ∀ v ∈ S.mraSubmodule n,
      ⟪(S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.protoLeft i) (Or.inl rfl)
        (Or.inr (S.protoLeft_apply_of_half_le i (by norm_num)))).toLp 2 unitIccComapMeasure ℝ,
        v⟫_ℝ = 0 :=
  S.cellDilate_orth_mraSubmodule_of_orth n ⟨0, pow_pos (by norm_num) _⟩ (S.protoLeft i)
    (Or.inl rfl) (Or.inr (S.protoLeft_apply_of_half_le i (by norm_num)))
    (S.protoLeft_orth_leftEdge i) (S.protoLeft_orth_rightEdge i) (S.protoLeft_orth_bubble i)

/-- Every level-`n` dilated right-boundary detail prototype lies in `S.mraSubmodule (n + 1)`. -/
theorem cellDilate_protoRight_mem_mraSubmodule_succ (n : ℕ) (i : Fin (m + 1)) :
    (S.cellDilate n ⟨2 ^ (S.refinementExp * n) - 1,
        Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ (S.protoRight i)
      (Or.inr (S.protoRight_apply_of_le_half i (by norm_num)))
      (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))))).toLp 2
        unitIccComapMeasure ℝ ∈ S.mraSubmodule (n + 1) := by
  let km : Fin (2 ^ (S.refinementExp * n)) :=
    ⟨2 ^ (S.refinementExp * n) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
  have hkm1 : km.1 + 1 = 2 ^ (S.refinementExp * n) :=
    Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))
  let G : Fin (m + 1) ⊕ Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)
    | Sum.inl r => S.knotSpline 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ r
    | Sum.inr r => S.rightResSpline r
  have hG0 : ∀ idx, G idx ⟨0, by norm_num⟩ = 0 := fun idx ↦ match idx with
    | Sum.inl r => S.knotSpline_eq_zero_of_le_half_left_dd 1 _ r ⟨0, by norm_num⟩
        (Nat.pos_iff_ne_zero.1 (pow_pos (by norm_num) _))
        (by dsimp only
            have : (1 : ℝ) ≤ ((2 ^ (S.refinementExp * 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
            exact mul_nonneg (by linarith) (S.dyadicStep_pos 1).le)
    | Sum.inr r => S.rightResSpline_zero_dd r
  have hle : S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ ⊔
        S.rightResSubmodule ≤
      Submodule.span ℝ (Set.range fun idx ↦ (G idx).toLp 2 unitIccComapMeasure ℝ) := by
    refine sup_le ?_ ?_
    · rw [knotSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl r, rfl⟩
    · rw [rightResSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr r, rfl⟩
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hle (S.protoRight_mem_rightAmbient i)) with
    ⟨c, hc⟩
  have hfeq : S.protoRight i = ∑ idx, c idx • G idx :=
    continuousMap_eq_of_toLp_eq_dd (by simpa only [map_sum, map_smul] using hc.symm)
  have hcd : S.cellDilate n km (S.protoRight i)
      (Or.inr (S.protoRight_apply_of_le_half i (by norm_num))) (Or.inl hkm1) =
      ∑ idx, c idx • S.cellDilate n km (G idx) (Or.inr (hG0 idx)) (Or.inl hkm1) := by
    convert S.cellDilate_sum n km c G (fun idx ↦ Or.inr (hG0 idx)) (fun _ ↦ Or.inl hkm1)
      (Or.inr (by rw [← hfeq]; exact S.protoRight_apply_of_le_half i (by norm_num))) (Or.inl hkm1)
  rw [hcd, map_sum]
  refine Submodule.sum_mem _ fun idx _ ↦ ?_
  rw [map_smul]; refine Submodule.smul_mem _ _ ?_
  rcases idx with r | r
  · let jM : Fin (2 ^ S.refinementExp) :=
      ⟨2 ^ S.refinementExp - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
    have hjM1 : jM.1 + 1 = 2 ^ S.refinementExp :=
      Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))
    have hidx1 : km.1 * 2 ^ S.refinementExp + jM.1 + 1 = 2 ^ (S.refinementExp * (n + 1)) := by
      have hpow : 2 ^ (S.refinementExp * (n + 1)) =
          2 ^ (S.refinementExp * n) * 2 ^ S.refinementExp := by rw [mul_add, mul_one, pow_add]
      calc km.1 * 2 ^ S.refinementExp + jM.1 + 1
          = (km.1 + 1) * 2 ^ S.refinementExp := by linarith [hjM1]
        _ = 2 ^ (S.refinementExp * (n + 1)) := by rw [hkm1, hpow]
    have hidx : km.1 * 2 ^ S.refinementExp + jM.1 = 2 ^ (S.refinementExp * (n + 1)) - 1 := by omega
    have hjM_eq : S.cellDilate 1 ⟨jM.1, by simp [jM.2]⟩ (S.rightSpline r)
        (Or.inr (S.rightSpline_apply_eq_zero_of_le_half r (by norm_num)))
        (by simpa [mul_one] using Or.inl hjM1) = G (Sum.inl r) := by
      dsimp only [G]; rw [S.knotSpline_last 1 r]
      exact S.cellDilate_congr_k (Fin.ext (by dsimp [jM]; rw [mul_one])) _
    have hcomp := S.cellDilate_comp n km jM (S.rightSpline r)
      (Or.inr (S.rightSpline_apply_eq_zero_of_le_half r (by norm_num))) (Or.inl hjM1)
      (Or.inr (by rw [hjM_eq]; exact hG0 (Sum.inl r))) (Or.inl hkm1)
      (Or.inr (S.rightSpline_apply_eq_zero_of_le_half r (by norm_num))) (Or.inl hidx1)
    have hknot : S.cellDilate n km (G (Sum.inl r)) (Or.inr (hG0 (Sum.inl r))) (Or.inl hkm1) =
        S.knotSpline (n + 1) ⟨2 ^ (S.refinementExp * (n + 1)), Nat.lt_succ_self _⟩ r := by
      rw [S.knotSpline_last (n + 1) r]
      exact (S.cellDilate_congr_f km hjM_eq.symm).trans
        (hcomp.trans (S.cellDilate_congr_k (Fin.ext hidx) _))
    rw [hknot, mraSubmodule_def]
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem _
      (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))
  · exact S.cellDilate_mem_mraSubmodule_succ_of_mem_cellFine n km (S.rightResSpline r)
      (Or.inr (hG0 (Sum.inr r))) (Or.inl hkm1)
      (S.rightResSubmodule_le_cellFineSubmodule (by
        rw [rightResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))

/-- Every level-`n` dilated right-boundary detail prototype is orthogonal to `S.mraSubmodule n`. -/
theorem cellDilate_protoRight_orth_mraSubmodule (n : ℕ) (i : Fin (m + 1)) :
    ∀ v ∈ S.mraSubmodule n,
      ⟪(S.cellDilate n ⟨2 ^ (S.refinementExp * n) - 1,
          Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ (S.protoRight i)
        (Or.inr (S.protoRight_apply_of_le_half i (by norm_num)))
        (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))))).toLp 2
          unitIccComapMeasure ℝ, v⟫_ℝ = 0 :=
  S.cellDilate_orth_mraSubmodule_of_orth n _ (S.protoRight i)
    (Or.inr (S.protoRight_apply_of_le_half i (by norm_num)))
    (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))))
    (S.protoRight_orth_leftEdge i) (S.protoRight_orth_rightEdge i) (S.protoRight_orth_bubble i)

private theorem midKnotDilate_protoMid_decomp (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (i : Fin (2 * (m + 1))) :
    ∃ cL cM cR : Fin (m + 1) → ℝ,
      S.midKnotDilate n k hk1 hk2 (S.protoMid i) (S.protoMid_zero i) (S.protoMid_one i) =
        (∑ r : Fin (m + 1), cL r • S.cellDilate n ⟨k - 1, by omega⟩ (S.rightResSpline r)
            (Or.inr (S.rightResSpline_zero_dd r)) (Or.inr (S.rightResSpline_one_dd r))) +
        (∑ r : Fin (m + 1), cM r • S.knotSpline (n + 1)
            ⟨k * 2 ^ S.refinementExp, Nat.lt_succ_of_lt (S.mul_pow_K_lt hk2)⟩ r) +
        (∑ r : Fin (m + 1), cR r • S.cellDilate n ⟨k, hk2⟩ (S.leftResSpline r)
            (Or.inr (S.leftResSpline_zero_dd r)) (Or.inr (S.leftResSpline_one_dd r))) := by
  let G : Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)
    | Sum.inl r => S.midLeftHalfResSpline r
    | Sum.inr (Sum.inl r) => S.knotSpline 1 ⟨2 ^ (S.refinementExp - 1), by
        have := S.two_le_refinementExp; have := S.halfM_spec_dd; rw [mul_one]; omega⟩ r
    | Sum.inr (Sum.inr r) => S.midRightHalfResSpline r
  have hG0 : ∀ idx, G idx ⟨0, by norm_num⟩ = 0 := fun idx ↦ match idx with
    | Sum.inl r => S.midLeftHalfResSpline_zero_dd r
    | Sum.inr (Sum.inl r) => S.midFineKnot_zero_dd r
    | Sum.inr (Sum.inr r) => S.midRightHalfResSpline_zero_dd r
  have hG1 : ∀ idx, G idx ⟨1, by norm_num⟩ = 0 := fun idx ↦ match idx with
    | Sum.inl r => S.midLeftHalfResSpline_one_dd r
    | Sum.inr (Sum.inl r) => S.midFineKnot_one_dd r
    | Sum.inr (Sum.inr r) => S.midRightHalfResSpline_one_dd r
  have hle : S.midAmbientSubmodule ≤
      Submodule.span ℝ (Set.range fun idx ↦ (G idx).toLp 2 unitIccComapMeasure ℝ) := by
    rw [S.midAmbientSubmodule_def]
    refine sup_le (sup_le (Submodule.span_le.2 ?_) ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨Sum.inl r, rfl⟩
    · rw [knotSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr (Sum.inl r), rfl⟩
    · rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨Sum.inr (Sum.inr r), rfl⟩
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hle (S.protoMid_mem_midAmbient i)) with
    ⟨c, hc⟩
  have hfeq : S.protoMid i = ∑ idx, c idx • G idx :=
    continuousMap_eq_of_toLp_eq_dd (by simpa only [map_sum, map_smul] using hc.symm)
  refine ⟨fun r ↦ c (Sum.inl r), fun r ↦ c (Sum.inr (Sum.inl r)),
    fun r ↦ c (Sum.inr (Sum.inr r)), ?_⟩
  have hsum : S.midKnotDilate n k hk1 hk2 (S.protoMid i) (S.protoMid_zero i) (S.protoMid_one i) =
      ∑ idx, c idx • S.midKnotDilate n k hk1 hk2 (G idx) (hG0 idx) (hG1 idx) := by
    convert S.midKnotDilate_sum n k hk1 hk2 c G hG0 hG1
      (by rw [← hfeq]; exact S.protoMid_zero i) (by rw [← hfeq]; exact S.protoMid_one i)
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [G]; rw [S.midKnotDilate_midLeftHalfRes n k hk1 hk2 r]
    · exact Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [G]; rw [S.midKnotDilate_midFineKnot n k hk1 hk2 r]
  · exact Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [G]; rw [S.midKnotDilate_midRightHalfRes n k hk1 hk2 r]

/-- Every level-`n` dilated interior-knot detail prototype lies in `S.mraSubmodule (n + 1)`. -/
theorem midKnotDilate_protoMid_mem_mraSubmodule_succ (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (i : Fin (2 * (m + 1))) :
    (S.midKnotDilate n k hk1 hk2 (S.protoMid i) (S.protoMid_zero i) (S.protoMid_one i)).toLp 2
        unitIccComapMeasure ℝ ∈ S.mraSubmodule (n + 1) := by
  rcases S.midKnotDilate_protoMid_decomp n k hk1 hk2 i with ⟨cL, cM, cR, hdecomp⟩
  rw [hdecomp, map_add, map_add, map_sum, map_sum, map_sum]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    exact S.cellDilate_mem_mraSubmodule_succ_of_mem_cellFine n ⟨k - 1, by omega⟩
      (S.rightResSpline r) _ _ (S.rightResSubmodule_le_cellFineSubmodule (by
        rw [rightResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))
  · refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    rw [mraSubmodule_def]
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem _
      (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))
  · refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    exact S.cellDilate_mem_mraSubmodule_succ_of_mem_cellFine n ⟨k, hk2⟩
      (S.leftResSpline r) _ _ (S.leftResSubmodule_le_cellFineSubmodule (by
        rw [leftResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))

private theorem inner_cellDilate_midKnotDilate_protoMid_of_orth (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n))) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j < 2 ^ (S.refinementExp * n)) (l : Fin (2 * (m + 1)))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (hf0 : f ⟨0, by norm_num⟩ = 0) (hf1 : f ⟨1, by norm_num⟩ = 0)
    (hmem : f.toLp 2 unitIccComapMeasure ℝ ∈ S.cellFineSubmodule)
    (hL : ∀ v ∈ S.leftResSubmodule, ⟪f.toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0)
    (hR : ∀ v ∈ S.rightResSubmodule, ⟪f.toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0) :
    ⟪(S.cellDilate n k f (Or.inr hf0) (Or.inr hf1)).toLp 2 unitIccComapMeasure ℝ,
      (S.midKnotDilate n j hj1 hj2 (S.protoMid l) (S.protoMid_zero l)
        (S.protoMid_one l)).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rcases S.midKnotDilate_protoMid_decomp n j hj1 hj2 l with ⟨cL, cM, cR, hdecomp⟩
  rw [hdecomp, map_add, map_add, map_sum, map_sum, map_sum, inner_add_right, inner_add_right,
    inner_sum, inner_sum, inner_sum]
  have h1 : ∑ r : Fin (m + 1), ⟪(S.cellDilate n k f (Or.inr hf0) (Or.inr hf1)).toLp 2
      unitIccComapMeasure ℝ, (cL r • S.cellDilate n ⟨j - 1, by omega⟩ (S.rightResSpline r)
        (Or.inr (S.rightResSpline_zero_dd r)) (Or.inr (S.rightResSpline_one_dd r))).toLp 2
        unitIccComapMeasure ℝ⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [map_smul, inner_smul_right]
      by_cases hkj : k = ⟨j - 1, by omega⟩
      · subst hkj; rw [S.inner_cellDilate_same,
          hR _ (by rw [rightResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩), mul_zero]
      · rw [S.inner_cellDilate_disjoint n hkj, mul_zero]
  have h2 : ∑ r : Fin (m + 1), ⟪(S.cellDilate n k f (Or.inr hf0) (Or.inr hf1)).toLp 2
      unitIccComapMeasure ℝ, (cM r • S.knotSpline (n + 1) ⟨j * 2 ^ S.refinementExp,
        Nat.lt_succ_of_lt (S.mul_pow_K_lt hj2)⟩ r).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [map_smul, inner_smul_right,
        S.inner_cellDilate_fineMidKnot_eq_zero n k j hj1 hj2 r f hf0 hf1 hmem, mul_zero]
  have h3 : ∑ r : Fin (m + 1), ⟪(S.cellDilate n k f (Or.inr hf0) (Or.inr hf1)).toLp 2
      unitIccComapMeasure ℝ, (cR r • S.cellDilate n ⟨j, hj2⟩ (S.leftResSpline r)
        (Or.inr (S.leftResSpline_zero_dd r)) (Or.inr (S.leftResSpline_one_dd r))).toLp 2
        unitIccComapMeasure ℝ⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [map_smul, inner_smul_right]
      by_cases hkj : k = ⟨j, hj2⟩
      · subst hkj; rw [S.inner_cellDilate_same,
          hL _ (by rw [leftResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩), mul_zero]
      · rw [S.inner_cellDilate_disjoint n hkj, mul_zero]
  rw [h1, h2, h3, add_zero, add_zero]

/-- Every level-`n` dilated interior-knot detail prototype is orthogonal to `S.mraSubmodule n`. -/
theorem midKnotDilate_protoMid_orth_mraSubmodule (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (i : Fin (2 * (m + 1))) :
    ∀ v ∈ S.mraSubmodule n,
      ⟪(S.midKnotDilate n k hk1 hk2 (S.protoMid i) (S.protoMid_zero i) (S.protoMid_one i)).toLp 2
          unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
  rw [mraSubmodule_def]
  refine orth_sup_right_dd (orth_iSup_right_dd fun j v hv ↦ ?_) (orth_iSup_right_dd fun j v hv ↦ ?_)
  · rw [knotSubmodule_def] at hv
    refine Submodule.span_induction (p := fun w _ ↦
        ⟪(S.midKnotDilate n k hk1 hk2 (S.protoMid i) (S.protoMid_zero i)
          (S.protoMid_one i)).toLp 2 unitIccComapMeasure ℝ, w⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
    rintro _ ⟨r, rfl⟩; dsimp only
    by_cases hjk : j.1 = k
    · rw [show j = ⟨k, by omega⟩ from Fin.ext hjk,
        S.knotSpline_mid n ⟨k, by omega⟩ hk1 hk2 r,
        S.inner_midKnotDilate_same n k hk1 hk2 _ _ _ _ _ _]
      exact S.protoMid_orth_midKnot i _ (Submodule.subset_span ⟨r, rfl⟩)
    · refine inner_toLp_eq_zero_of_mul_eq_zero_dd fun x ↦ ?_
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hstep : ((j.1 : ℝ) + 1 / 2) * S.dyadicStep n ≤ ((k : ℝ) - 1 / 2) * S.dyadicStep n :=
          mul_le_mul_of_nonneg_right
            (by have : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
                linarith) (S.dyadicStep_pos n).le
        rcases le_total (x : ℝ) (((k : ℝ) - 1 / 2) * S.dyadicStep n) with hle | hge
        · rw [S.midKnotDilate_eq_zero_of_le_left_dd n k hk1 hk2 _ _ _ x hle, zero_mul]
        · rw [S.knotSpline_eq_zero_of_ge_half_right_dd n j r x (hstep.trans hge), mul_zero]
      · have hstep : ((k : ℝ) + 1 / 2) * S.dyadicStep n ≤ ((j.1 : ℝ) - 1 / 2) * S.dyadicStep n :=
          mul_le_mul_of_nonneg_right
            (by have : (k : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
                linarith) (S.dyadicStep_pos n).le
        rcases le_total (((k : ℝ) + 1 / 2) * S.dyadicStep n) (x : ℝ) with hge | hle
        · rw [S.midKnotDilate_eq_zero_of_ge_right_dd n k hk1 hk2 _ _ _ x hge, zero_mul]
        · rw [S.knotSpline_eq_zero_of_le_half_left_dd n j r x (by omega) (hle.trans hstep),
            mul_zero]
  · rw [cellBubbleSubmodule_def] at hv
    refine Submodule.span_induction (p := fun w _ ↦
        ⟪(S.midKnotDilate n k hk1 hk2 (S.protoMid i) (S.protoMid_zero i)
          (S.protoMid_one i)).toLp 2 unitIccComapMeasure ℝ, w⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
    rintro _ ⟨b, rfl⟩; dsimp only; rw [real_inner_comm]
    exact S.inner_cellDilate_midKnotDilate_protoMid_of_orth n j k hk1 hk2 i (S.bubbleBasis b)
      (S.bubbleBasis_zero b) (S.bubbleBasis_one b)
      (S.bubbleSubmodule_le_cellFineSubmodule (S.bubbleBasis_mem_bubbleSubmodule b))
      (fun v hv ↦ by
        rw [real_inner_comm]
        exact S.leftResSubmodule_orth_bubbleSubmodule v hv _ (S.bubbleBasis_mem_bubbleSubmodule b))
      (fun v hv ↦ by
        rw [real_inner_comm]
        exact S.rightResSubmodule_orth_bubbleSubmodule v hv _ (S.bubbleBasis_mem_bubbleSubmodule b))

/-- Every level-`n` dilated cell-interior detail prototype lies in `S.mraSubmodule (n + 1)`. -/
theorem cellDilate_protoInt_mem_mraSubmodule_succ (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) :
    (S.cellDilate n k (S.protoInt i) (Or.inr (S.protoInt_zero i))
      (Or.inr (S.protoInt_one i))).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule (n + 1) :=
  S.cellDilate_mem_mraSubmodule_succ_of_mem_cellFine n k (S.protoInt i)
    (Or.inr (S.protoInt_zero i)) (Or.inr (S.protoInt_one i)) (S.protoInt_mem_cellFineSubmodule i)

/-- Every level-`n` dilated cell-interior detail prototype is orthogonal to `S.mraSubmodule n`. -/
theorem cellDilate_protoInt_orth_mraSubmodule (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) :
    ∀ v ∈ S.mraSubmodule n,
      ⟪(S.cellDilate n k (S.protoInt i) (Or.inr (S.protoInt_zero i))
        (Or.inr (S.protoInt_one i))).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 :=
  S.cellDilate_orth_mraSubmodule_of_orth n k (S.protoInt i)
    (Or.inr (S.protoInt_zero i)) (Or.inr (S.protoInt_one i))
    (S.protoInt_orth_leftEdge i) (S.protoInt_orth_rightEdge i) (S.protoInt_orth_bubble i)

/-! ### 2. Level-`n` Cross-Orthogonality Between All Four Detail Families -/

/-- Level-`n` left and right boundary detail prototypes are orthogonal (including at `n = 0`). -/
theorem inner_cellDilate_protoLeft_protoRight_eq_zero (n : ℕ) (i j : Fin (m + 1)) :
    ⟪(S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.protoLeft i) (Or.inl rfl)
        (Or.inr (S.protoLeft_apply_of_half_le i (by norm_num)))).toLp 2 unitIccComapMeasure ℝ,
      (S.cellDilate n ⟨2 ^ (S.refinementExp * n) - 1,
          Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ (S.protoRight j)
        (Or.inr (S.protoRight_apply_of_le_half j (by norm_num)))
        (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))))).toLp 2
          unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rcases n with _ | n
  · simp only [mul_zero, pow_zero, Nat.sub_self]
    rw [S.inner_cellDilate_same 0 ⟨0, by norm_num⟩]; exact S.protoLeft_orth_protoRight i j
  · refine S.inner_cellDilate_disjoint (n + 1) (fun heq ↦ ?_) _ _ _ _ _ _
    have hv := congrArg Fin.val heq; dsimp only at hv
    have h4 : 4 ≤ 2 ^ (S.refinementExp * (n + 1)) :=
      S.four_le_two_pow_K_dd.trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)))
    omega

/-- Level-`n` left-boundary and interior-knot detail prototypes are orthogonal. -/
theorem inner_cellDilate_protoLeft_midKnotDilate_protoMid_eq_zero (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (i : Fin (m + 1)) (j : Fin (2 * (m + 1))) :
    ⟪(S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.protoLeft i) (Or.inl rfl)
        (Or.inr (S.protoLeft_apply_of_half_le i (by norm_num)))).toLp 2 unitIccComapMeasure ℝ,
      (S.midKnotDilate n k hk1 hk2 (S.protoMid j) (S.protoMid_zero j)
        (S.protoMid_one j)).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  refine inner_toLp_eq_zero_of_mul_eq_zero_dd fun x ↦ ?_
  have hstep : (1 / 2 : ℝ) * S.dyadicStep n ≤ ((k : ℝ) - 1 / 2) * S.dyadicStep n :=
    mul_le_mul_of_nonneg_right (by linarith [show (1 : ℝ) ≤ (k : ℝ) from Nat.one_le_cast.2 hk1])
      (S.dyadicStep_pos n).le
  rcases le_total (x : ℝ) (((k : ℝ) - 1 / 2) * S.dyadicStep n) with hle | hge
  · rw [S.midKnotDilate_eq_zero_of_le_left_dd n k hk1 hk2 _ _ _ x hle, mul_zero]
  · by_cases hmem : (x : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep n)
        ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep n)
    · rw [S.cellDilate_apply_mem n ⟨0, pow_pos (by norm_num) _⟩ _ _ _ x hmem,
        S.protoLeft_apply_of_half_le i ((le_div_iff₀ (S.dyadicStep_pos n)).2 (by
          simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith)), mul_zero, zero_mul]
    · rw [S.cellDilate_apply_of_not_mem n ⟨0, pow_pos (by norm_num) _⟩ _ _ _ x hmem, zero_mul]

/-- Level-`n` right-boundary and interior-knot detail prototypes are orthogonal. -/
theorem inner_cellDilate_protoRight_midKnotDilate_protoMid_eq_zero (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (i : Fin (m + 1)) (j : Fin (2 * (m + 1))) :
    ⟪(S.cellDilate n ⟨2 ^ (S.refinementExp * n) - 1,
          Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ (S.protoRight i)
        (Or.inr (S.protoRight_apply_of_le_half i (by norm_num)))
        (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))))).toLp 2
          unitIccComapMeasure ℝ,
      (S.midKnotDilate n k hk1 hk2 (S.protoMid j) (S.protoMid_zero j)
        (S.protoMid_one j)).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  let km : Fin (2 ^ (S.refinementExp * n)) :=
    ⟨2 ^ (S.refinementExp * n) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
  have hstep : ((k : ℝ) + 1 / 2) * S.dyadicStep n ≤ ((km.1 : ℝ) + 1 / 2) * S.dyadicStep n :=
    mul_le_mul_of_nonneg_right
      (by linarith [show (k : ℝ) ≤ (km.1 : ℝ) from Nat.cast_le.2 (by dsimp [km]; omega)])
      (S.dyadicStep_pos n).le
  refine inner_toLp_eq_zero_of_mul_eq_zero_dd fun x ↦ ?_
  rcases le_total (((k : ℝ) + 1 / 2) * S.dyadicStep n) (x : ℝ) with hge | hle
  · rw [S.midKnotDilate_eq_zero_of_ge_right_dd n k hk1 hk2 _ _ _ x hge, mul_zero]
  · by_cases hmem : (x : ℝ) ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep n)
        (((km.1 : ℝ) + 1) * S.dyadicStep n)
    · rw [S.cellDilate_apply_mem n km _ _ _ x hmem,
        S.protoRight_apply_of_le_half i ((div_le_iff₀ (S.dyadicStep_pos n)).2 (by linarith)),
        mul_zero, zero_mul]
    · rw [S.cellDilate_apply_of_not_mem n km _ _ _ x hmem, zero_mul]

/-- Level-`n` cell-interior and left-boundary detail prototypes are orthogonal. -/
theorem inner_cellDilate_protoInt_protoLeft_eq_zero (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n)))
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) (j : Fin (m + 1)) :
    ⟪(S.cellDilate n k (S.protoInt i) (Or.inr (S.protoInt_zero i))
        (Or.inr (S.protoInt_one i))).toLp 2 unitIccComapMeasure ℝ,
      (S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.protoLeft j) (Or.inl rfl)
        (Or.inr (S.protoLeft_apply_of_half_le j (by norm_num)))).toLp 2
          unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  by_cases hk : k = ⟨0, pow_pos (by norm_num) _⟩
  · subst hk; rw [S.inner_cellDilate_same]; exact S.protoInt_orth_protoLeft i j
  · exact S.inner_cellDilate_disjoint n hk _ _ _ _ _ _

/-- Level-`n` cell-interior and right-boundary detail prototypes are orthogonal. -/
theorem inner_cellDilate_protoInt_protoRight_eq_zero (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n)))
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) (j : Fin (m + 1)) :
    ⟪(S.cellDilate n k (S.protoInt i) (Or.inr (S.protoInt_zero i))
        (Or.inr (S.protoInt_one i))).toLp 2 unitIccComapMeasure ℝ,
      (S.cellDilate n ⟨2 ^ (S.refinementExp * n) - 1,
          Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ (S.protoRight j)
        (Or.inr (S.protoRight_apply_of_le_half j (by norm_num)))
        (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))))).toLp 2
          unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  let km : Fin (2 ^ (S.refinementExp * n)) :=
    ⟨2 ^ (S.refinementExp * n) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
  by_cases hk : k = km
  · subst hk; rw [S.inner_cellDilate_same]; exact S.protoInt_orth_protoRight i j
  · exact S.inner_cellDilate_disjoint n hk _ _ _ _ _ _

/-- Level-`n` cell-interior and interior-knot detail prototypes are orthogonal. -/
theorem inner_cellDilate_protoInt_midKnotDilate_protoMid_eq_zero (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n))) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j < 2 ^ (S.refinementExp * n))
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) (l : Fin (2 * (m + 1))) :
    ⟪(S.cellDilate n k (S.protoInt i) (Or.inr (S.protoInt_zero i))
        (Or.inr (S.protoInt_one i))).toLp 2 unitIccComapMeasure ℝ,
      (S.midKnotDilate n j hj1 hj2 (S.protoMid l) (S.protoMid_zero l)
        (S.protoMid_one l)).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 :=
  S.inner_cellDilate_midKnotDilate_protoMid_of_orth n k j hj1 hj2 l (S.protoInt i)
    (S.protoInt_zero i) (S.protoInt_one i) (S.protoInt_mem_cellFineSubmodule i)
    (S.protoInt_orth_leftRes i) (S.protoInt_orth_rightRes i)

end OrthogonalSplineSeed

end PaperLib.MeasureTheory

end
