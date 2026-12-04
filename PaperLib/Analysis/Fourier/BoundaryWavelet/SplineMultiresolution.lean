module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.Basic
public import PaperLib.Analysis.Fourier.BoundaryWavelet.HermiteSpline
public import PaperLib.Analysis.Fourier.BoundaryWavelet.OrthogonalSplineBlock
public import PaperLib.Analysis.Fourier.BoundaryWavelet.DyadicCellDilation
import PaperLib.Analysis.Fourier.BoundaryWavelet.HermiteSplineDensity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Dyadic Spline Multiresolution Analysis on `[0, 1]`

Given an `OrthogonalSplineSeed m` of refinement exponent `K ≥ 2`, this module constructs the
dyadic spline multiresolution analysis `V_n = S.mraSubmodule n ⊆ L^2([0, 1])` spanned by
level-`n` boundary/interior knot splines and rescaled cell bubble bases, proves exact pairwise
orthogonality between all knot and cell-bubble blocks, establishes the exact dimension formula
`finrank V_n = (dimB + (m + 1)) * (2 ^ K) ^ n + (m + 1)`, proves the two-sided Hermite spline
sandwich `H_{K n} ≤ V_n ≤ H_{K (n + 1)}`, deduces monotonicity, polynomial reproduction, and
`L^2([0, 1])` density, and constructs a `C^m([0, 1])` orthonormal basis of the coarse space `V_0`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Private helpers -/

private theorem two_pow_mul_zpow_neg_local (N : ℕ) :
    (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℤ)) = 1 := by
  rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]

private theorem continuousMap_eq_of_toLp_eq {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : f.toLp 2 unitIccComapMeasure ℝ = g.toLp 2 unitIccComapMeasure ℝ) : f = g := by
  have hae : (f : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccComapMeasure] g := by
    filter_upwards [ContinuousMap.coeFn_toLp (μ := unitIccComapMeasure) (p := 2) (𝕜 := ℝ) f,
      ContinuousMap.coeFn_toLp (μ := unitIccComapMeasure) (p := 2) (𝕜 := ℝ) g] with x hfx hgx
    rw [← hfx, h, hgx]
  exact DFunLike.ext' ((f.continuous.ae_eq_iff_eq unitIccComapMeasure g.continuous).1 hae)

private theorem inner_toLp_eq_zero_of_mul_eq_zero {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : ∀ x : Set.Icc (0 : ℝ) 1, f x * g x = 0) :
    ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rw [inner_toLp_unitIccComapMeasure]; simp_rw [h]; exact integral_zero _ _

private theorem linearIndependent_of_inner_eq {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : ι → E} {v : ι → F} (hu : LinearIndependent ℝ u)
    (hinner : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪u i, u j⟫_ℝ) : LinearIndependent ℝ v := by
  rw [linearIndependent_iff'] at hu ⊢
  intro s g hsum i hi
  have hnorm_sq : ‖∑ j ∈ s, g j • u j‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have heq : ∑ x ∈ s, ⟪g x • u x, ∑ j ∈ s, g j • u j⟫_ℝ =
        ∑ x ∈ s, ⟪g x • v x, ∑ j ∈ s, g j • v j⟫_ℝ :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [inner_sum, inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hinner x j]
    rw [heq, ← sum_inner, hsum, inner_zero_left]
  exact hu s g (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq)) i hi

private theorem finrank_sup_eq_add_of_orth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U V : Submodule ℝ H} [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (horth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℝ = 0) :
    Module.finrank ℝ (U ⊔ V : Submodule ℝ H) = Module.finrank ℝ U + Module.finrank ℝ V := by
  have hinf : (U ⊓ V : Submodule ℝ H) = ⊥ :=
    eq_bot_iff.2 fun x hx ↦ inner_self_eq_zero.1 (horth x hx.1 x hx.2)
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hinf, finrank_bot, add_zero] at h; exact h

private theorem orth_iSup_right {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ι → Submodule ℝ H} {u : H} (h : ∀ i, ∀ v ∈ W i, ⟪u, v⟫_ℝ = 0) :
    ∀ v ∈ (⨆ i, W i : Submodule ℝ H), ⟪u, v⟫_ℝ = 0 := fun v hv ↦ by
  have hle : (⨆ i, W i : Submodule ℝ H) ≤ (Submodule.span ℝ {u})ᗮ :=
    iSup_le fun i x hx ↦ (Submodule.mem_orthogonal _ _).2 fun z hz ↦ by
      rcases Submodule.mem_span_singleton.1 hz with ⟨c, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real, h i x hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).1 (hle hv) u (Submodule.subset_span (Set.mem_singleton u))

private theorem finrank_iSup_of_orth {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : ι → Submodule ℝ H) (hfin : ∀ i, FiniteDimensional ℝ (W i))
    (horth : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0) :
    FiniteDimensional ℝ (⨆ i, W i : Submodule ℝ H) ∧
      Module.finrank ℝ (⨆ i, W i : Submodule ℝ H) = ∑ i, Module.finrank ℝ (W i) := by
  classical
  have hgen : ∀ s : Finset ι, FiniteDimensional ℝ (⨆ i ∈ s, W i : Submodule ℝ H) ∧
      Module.finrank ℝ (⨆ i ∈ s, W i : Submodule ℝ H) = ∑ i ∈ s, Module.finrank ℝ (W i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        rw [show (⨆ i ∈ (∅ : Finset ι), W i : Submodule ℝ H) = ⊥ by simp, Finset.sum_empty]
        exact ⟨inferInstance, finrank_bot ℝ H⟩
    | insert a s ha ih =>
        rcases ih with ⟨_, hfr_s⟩; have := hfin a
        rw [show (⨆ i ∈ insert a s, W i : Submodule ℝ H) = W a ⊔ (⨆ i ∈ s, W i) by
          simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left],
          Finset.sum_insert ha]
        have ha_orth : ∀ u ∈ W a, ∀ v ∈ (⨆ i ∈ s, W i : Submodule ℝ H), ⟪u, v⟫_ℝ = 0 :=
          fun u hu v hv ↦ orth_iSup_right
            (fun (i : {x // x ∈ s}) w hw ↦ horth a i.1 (fun heq ↦ ha (heq ▸ i.2)) u hu w hw)
            v (by simpa only [iSup_subtype'] using hv)
        exact ⟨inferInstance, by rw [finrank_sup_eq_add_of_orth ha_orth, hfr_s]⟩
  rw [show (⨆ i, W i : Submodule ℝ H) = ⨆ i ∈ Finset.univ, W i by simp]
  exact hgen Finset.univ

private theorem orthonormal_addCases {a b : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : Fin a → H} {g : Fin b → H}
    (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (horth : ∀ i j, ⟪f i, g j⟫_ℝ = 0) :
    Orthonormal ℝ (Fin.addCases f g) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Fin.addCases (fun k ↦ by simpa using hf.1 k) (fun k ↦ by simpa using hg.1 k) i
  · revert hij; refine Fin.addCases ?_ ?_ i <;> intro i' <;>
      refine Fin.addCases ?_ ?_ j <;> intro j' hij
    · simpa using hf.2 (fun h ↦ hij (by rw [h]))
    · simpa using horth i' j'
    · dsimp only
      rw [Fin.addCases_right, Fin.addCases_left, real_inner_comm]
      exact horth j' i'
    · simpa using hg.2 (fun h ↦ hij (by rw [h]))

private theorem integral_unitIcc_comp_affine {a b : ℝ}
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

private theorem cell_bounds_local (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n))) :
    0 ≤ (k.1 : ℝ) * S.dyadicStep n ∧
    (k.1 : ℝ) * S.dyadicStep n < ((k.1 : ℝ) + 1) * S.dyadicStep n ∧
    ((k.1 : ℝ) + 1) * S.dyadicStep n ≤ 1 :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (S.dyadicStep_pos n).le,
   mul_lt_mul_of_pos_right (by linarith) (S.dyadicStep_pos n),
   (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt k.2)
     (S.dyadicStep_pos n).le).trans (S.two_pow_mul_dyadicStep n).le⟩

/-! ### 1. Level-`n` Knot, Bubble, and MRA Submodules -/

/-- The `r`-th level-`n` knot spline associated with knot `k : Fin (2 ^ (K * n) + 1)`. -/
def knotSpline (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n) + 1)) (r : Fin (m + 1)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  if hk0 : k.1 = 0 then
    S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.leftSpline r) (Or.inl rfl)
      (Or.inr (S.leftSpline_apply_eq_zero_of_half_le r (by norm_num)))
  else if hk1 : k.1 = 2 ^ (S.refinementExp * n) then
    S.cellDilate n ⟨2 ^ (S.refinementExp * n) - 1,
        Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ (S.rightSpline r)
      (Or.inr (S.rightSpline_apply_eq_zero_of_le_half r (by norm_num)))
      (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))))
  else
    S.midKnotDilate n k.1 (Nat.pos_of_ne_zero hk0)
      (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) hk1)
      (S.midKnotSpline r) (S.midKnotSpline_zero r) (S.midKnotSpline_one r)

/-- Evaluation of `knotSpline` at the left boundary knot `k = 0`. -/
theorem knotSpline_zero (n : ℕ) (r : Fin (m + 1)) :
    S.knotSpline n ⟨0, Nat.succ_pos _⟩ r =
      S.cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.leftSpline r) (Or.inl rfl)
        (Or.inr (S.leftSpline_apply_eq_zero_of_half_le r (by norm_num))) := by
  simp [knotSpline]

/-- Evaluation of `knotSpline` at the right boundary knot `k = 2 ^ (K * n)`. -/
theorem knotSpline_last (n : ℕ) (r : Fin (m + 1)) :
    S.knotSpline n ⟨2 ^ (S.refinementExp * n), Nat.lt_succ_self _⟩ r =
      S.cellDilate n ⟨2 ^ (S.refinementExp * n) - 1,
          Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ (S.rightSpline r)
        (Or.inr (S.rightSpline_apply_eq_zero_of_le_half r (by norm_num)))
        (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num)))) := by
  simp [knotSpline]

/-- Evaluation of `knotSpline` at any interior knot `1 ≤ k < 2 ^ (K * n)`. -/
theorem knotSpline_mid (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n) + 1))
    (hk0 : 1 ≤ k.1) (hk1 : k.1 < 2 ^ (S.refinementExp * n)) (r : Fin (m + 1)) :
    S.knotSpline n k r =
      S.midKnotDilate n k.1 hk0 hk1 (S.midKnotSpline r)
        (S.midKnotSpline_zero r) (S.midKnotSpline_one r) := by
  have h0 : k.1 ≠ 0 := by omega
  have h1 : k.1 ≠ 2 ^ (S.refinementExp * n) := by omega
  simp [knotSpline, h0, h1]

/-- Every level-`n` knot spline is `C^m` on `[0, 1]`. -/
theorem contDiffOn_knotSpline (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n) + 1))
    (r : Fin (m + 1)) :
    ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then S.knotSpline n k r ⟨x, hx⟩
      else 0) (Set.Icc (0 : ℝ) 1) := by
  unfold knotSpline; split_ifs with hk0 hk1
  · exact S.contDiffOn_cellDilate n ⟨0, pow_pos (by norm_num) _⟩ (S.leftSpline r) _ _
      (contDiff_dyadicHermiteSpline m S.refinementExp (S.leftJets r))
      (fun x ↦ (S.leftSpline_apply r x).symm) (Or.inl rfl)
      (Or.inr fun x hx ↦ S.leftSpline_eq_zero_of_half_le r (by linarith))
  · exact S.contDiffOn_cellDilate n
      ⟨2 ^ (S.refinementExp * n) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
      (S.rightSpline r) _ _ (contDiff_dyadicHermiteSpline m S.refinementExp (S.rightJets r))
      (fun x ↦ (S.rightSpline_apply r x).symm)
      (Or.inr fun x hx ↦ S.rightSpline_eq_zero_of_le_half r (by linarith))
      (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num))))
  · exact S.contDiffOn_midKnotDilate n k.1 _ _ (S.midKnotSpline r) _ _ (S.contDiff_midKnotFun r)
      (fun x ↦ (S.midKnotSpline_apply r x).symm) (fun _ hx ↦ S.midKnotFun_eq_zero_of_le_zero r hx)
      (fun _ hx ↦ S.midKnotFun_eq_zero_of_one_le r hx)

/-- Level-`n` knot submodule at knot `k`. -/
def knotSubmodule (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n) + 1)) :
    Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
    (S.knotSpline n k r).toLp 2 unitIccComapMeasure ℝ)

/-- Definitional unfolding of `knotSubmodule`. -/
theorem knotSubmodule_def (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n) + 1)) :
    S.knotSubmodule n k = Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
      (S.knotSpline n k r).toLp 2 unitIccComapMeasure ℝ) := by rfl

/-- Level-`n` cell-bubble submodule on cell `k`. -/
def cellBubbleSubmodule (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n))) :
    Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  Submodule.span ℝ (Set.range fun i : Fin (Module.finrank ℝ S.bubbleSubmodule) ↦
    (S.cellDilate n k (S.bubbleBasis i) (Or.inr (S.bubbleBasis_zero i))
      (Or.inr (S.bubbleBasis_one i))).toLp 2 unitIccComapMeasure ℝ)

/-- Definitional unfolding of `cellBubbleSubmodule`. -/
theorem cellBubbleSubmodule_def (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n))) :
    S.cellBubbleSubmodule n k =
      Submodule.span ℝ (Set.range fun i : Fin (Module.finrank ℝ S.bubbleSubmodule) ↦
        (S.cellDilate n k (S.bubbleBasis i) (Or.inr (S.bubbleBasis_zero i))
          (Or.inr (S.bubbleBasis_one i))).toLp 2 unitIccComapMeasure ℝ) := by rfl

/-- Level-`n` spline multiresolution submodule `V_n ⊆ L^2([0, 1])`. -/
def mraSubmodule (n : ℕ) : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  (⨆ k : Fin (2 ^ (S.refinementExp * n) + 1), S.knotSubmodule n k) ⊔
    (⨆ k : Fin (2 ^ (S.refinementExp * n)), S.cellBubbleSubmodule n k)

/-- Definitional unfolding of `mraSubmodule`. -/
theorem mraSubmodule_def (n : ℕ) :
    S.mraSubmodule n = (⨆ k : Fin (2 ^ (S.refinementExp * n) + 1), S.knotSubmodule n k) ⊔
      (⨆ k : Fin (2 ^ (S.refinementExp * n)), S.cellBubbleSubmodule n k) := by rfl

/-- Level-0 knot submodule at `k = 0` coincides with `S.leftEdgeSubmodule`. -/
theorem knotSubmodule_zero_zero : S.knotSubmodule 0 ⟨0, by positivity⟩ = S.leftEdgeSubmodule := by
  rw [knotSubmodule_def, S.leftEdgeSubmodule_def]; congr 1; ext v; simp only [Set.mem_range]
  exact exists_congr fun r ↦ by
    rw [show S.knotSpline 0 ⟨0, by positivity⟩ r = S.leftSpline r by
      unfold knotSpline; simp only [↓reduceDIte]; exact S.cellDilate_zero (S.leftSpline r) _ _]

/-- Level-0 knot submodule at `k = 1` coincides with `S.rightEdgeSubmodule`. -/
theorem knotSubmodule_zero_one : S.knotSubmodule 0 ⟨1, by simp⟩ = S.rightEdgeSubmodule := by
  rw [knotSubmodule_def, S.rightEdgeSubmodule_def]; congr 1; ext v; simp only [Set.mem_range]
  exact exists_congr fun r ↦ by
    rw [show S.knotSpline 0 ⟨1, by simp⟩ r = S.rightSpline r by
      unfold knotSpline; simp only [Nat.one_ne_zero, ↓reduceDIte, mul_zero, pow_zero]
      exact S.cellDilate_zero (S.rightSpline r) _ _]

/-- Level-0 cell-bubble submodule on cell `0` coincides with `S.bubbleSubmodule`. -/
theorem cellBubbleSubmodule_zero_zero :
    S.cellBubbleSubmodule 0 ⟨0, by positivity⟩ = S.bubbleSubmodule := by
  rw [cellBubbleSubmodule_def]; conv_rhs => rw [← S.span_bubbleBasis]
  congr 1; ext v; simp only [Set.mem_range]
  exact exists_congr fun i ↦ by rw [S.cellDilate_zero (S.bubbleBasis i) _ _]

/-- Every level-`n` knot submodule has dimension `m + 1`. -/
@[simp]
theorem finrank_knotSubmodule (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n) + 1)) :
    Module.finrank ℝ (S.knotSubmodule n k) = m + 1 := by
  have hli : LinearIndependent ℝ
      (fun r : Fin (m + 1) ↦ (S.knotSpline n k r).toLp 2 unitIccComapMeasure ℝ) := by
    unfold knotSpline; split_ifs with hk0 hk1
    · exact linearIndependent_of_inner_eq S.linearIndependent_leftSpline_toLp fun _ _ ↦
        S.inner_cellDilate_same n _ _ _ _ _ _ _
    · exact linearIndependent_of_inner_eq S.linearIndependent_rightSpline_toLp fun _ _ ↦
        S.inner_cellDilate_same n _ _ _ _ _ _ _
    · exact linearIndependent_of_inner_eq S.linearIndependent_midKnotSpline_toLp fun _ _ ↦
        S.inner_midKnotDilate_same n k.1 _ _ _ _ _ _ _ _
  rw [knotSubmodule_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every level-`n` cell-bubble submodule has dimension `Module.finrank ℝ S.bubbleSubmodule`. -/
@[simp]
theorem finrank_cellBubbleSubmodule (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n))) :
    Module.finrank ℝ (S.cellBubbleSubmodule n k) = Module.finrank ℝ S.bubbleSubmodule := by
  have hli := linearIndependent_of_inner_eq S.orthonormal_bubbleBasis.linearIndependent fun i j ↦
    S.inner_cellDilate_same n k (S.bubbleBasis i) (S.bubbleBasis j)
      (Or.inr (S.bubbleBasis_zero i)) (Or.inr (S.bubbleBasis_one i))
      (Or.inr (S.bubbleBasis_zero j)) (Or.inr (S.bubbleBasis_one j))
  rw [cellBubbleSubmodule_def, finrank_span_eq_card hli, Fintype.card_fin]

private theorem knotSpline_eq_zero_of_ge_half_right (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n) + 1)) (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hx : ((k.1 : ℝ) + 1 / 2) * S.dyadicStep n ≤ (x : ℝ)) : S.knotSpline n k r x = 0 := by
  unfold knotSpline; split_ifs with hk0 hk1
  · let k0 : Fin (2 ^ (S.refinementExp * n)) := ⟨0, pow_pos (by norm_num) _⟩
    by_cases hmem : (x : ℝ) ∈ Set.Icc ((k0.1 : ℝ) * S.dyadicStep n)
        (((k0.1 : ℝ) + 1) * S.dyadicStep n)
    · rw [S.cellDilate_apply_mem n k0 _ _ _ x hmem,
        S.leftSpline_apply_eq_zero_of_half_le r ((le_div_iff₀ (S.dyadicStep_pos n)).2
          (by simp only [k0, hk0, Nat.cast_zero, zero_add] at hx ⊢; linarith)), mul_zero]
    · exact S.cellDilate_apply_of_not_mem n k0 _ _ _ x hmem
  · exfalso
    have hk' : (k.1 : ℝ) = (2 : ℝ) ^ (S.refinementExp * n) := by exact_mod_cast hk1
    have : (1 : ℝ) < ((k.1 : ℝ) + 1 / 2) * S.dyadicStep n := by
      rw [hk', add_mul, S.two_pow_mul_dyadicStep]; linarith [S.dyadicStep_pos n]
    linarith [x.2.2]
  · by_cases hmem : (x : ℝ) ∈ Set.Icc (((k.1 : ℝ) - 1 / 2) * S.dyadicStep n)
        (((k.1 : ℝ) + 1 / 2) * S.dyadicStep n)
    · rw [S.midKnotDilate_apply_mem n k.1 _ _ _ _ _ x hmem, midKnotSpline_apply,
        S.midKnotFun_eq_zero_of_one_le r ((one_le_div (S.dyadicStep_pos n)).2 (by linarith)),
        mul_zero]
    · exact S.midKnotDilate_apply_of_not_mem n k.1 _ _ _ _ _ x hmem

private theorem knotSpline_eq_zero_of_le_half_left (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n) + 1)) (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hk0 : k.1 ≠ 0) (hx : (x : ℝ) ≤ ((k.1 : ℝ) - 1 / 2) * S.dyadicStep n) :
    S.knotSpline n k r x = 0 := by
  unfold knotSpline; simp only [hk0, ↓reduceDIte]; split_ifs with hk1
  · let km : Fin (2 ^ (S.refinementExp * n)) :=
      ⟨2 ^ (S.refinementExp * n) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
    by_cases hmem : (x : ℝ) ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep n)
        (((km.1 : ℝ) + 1) * S.dyadicStep n)
    · rw [S.cellDilate_apply_mem n km _ _ _ x hmem]
      have hk1' : ((2 ^ (S.refinementExp * n) : ℕ) : ℝ) = (k.1 : ℝ) := by
        exact_mod_cast hk1.symm
      have hkm : (km.1 : ℝ) = (k.1 : ℝ) - 1 := by
        dsimp only [km]
        rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_one, hk1']
      rw [S.rightSpline_apply_eq_zero_of_le_half r
        ((div_le_iff₀ (S.dyadicStep_pos n)).2 (by rw [hkm]; linarith)), mul_zero]
    · exact S.cellDilate_apply_of_not_mem n km _ _ _ x hmem
  · by_cases hmem : (x : ℝ) ∈ Set.Icc (((k.1 : ℝ) - 1 / 2) * S.dyadicStep n)
        (((k.1 : ℝ) + 1 / 2) * S.dyadicStep n)
    · rw [S.midKnotDilate_apply_mem n k.1 _ _ _ _ _ x hmem, midKnotSpline_apply,
        S.midKnotFun_eq_zero_of_le_zero r
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (S.dyadicStep_pos n).le), mul_zero]
    · exact S.midKnotDilate_apply_of_not_mem n k.1 _ _ _ _ _ x hmem

private theorem knotSpline_eq_zero_on_nonadj_cell (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n) + 1)) (j : Fin (2 ^ (S.refinementExp * n)))
    (r : Fin (m + 1)) (hk1 : k.1 ≠ j.1) (hk2 : k.1 ≠ j.1 + 1) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep n) (((j.1 : ℝ) + 1) * S.dyadicStep n)) :
    S.knotSpline n k r x = 0 := by
  rcases lt_or_gt_of_ne hk1 with hlt | hgt
  · have hle : ((k.1 : ℝ) + 1 / 2) * S.dyadicStep n ≤ (j.1 : ℝ) * S.dyadicStep n :=
      mul_le_mul_of_nonneg_right
        (by have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith) (S.dyadicStep_pos n).le
    exact S.knotSpline_eq_zero_of_ge_half_right n k r x (hle.trans hx.1)
  · have hge : ((j.1 : ℝ) + 1) * S.dyadicStep n ≤ ((k.1 : ℝ) - 1 / 2) * S.dyadicStep n :=
      mul_le_mul_of_nonneg_right
        (by have : (j.1 : ℝ) + 2 ≤ (k.1 : ℝ) := by
              exact_mod_cast (show j.1 + 2 ≤ k.1 by omega)
            linarith) (S.dyadicStep_pos n).le
    exact S.knotSpline_eq_zero_of_le_half_left n k r x (by omega) (hx.2.trans hge)

private theorem span_orth_of_gen {ι₁ ι₂ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ι₁ → H} {v : ι₂ → H} (h : ∀ i j, ⟪u i, v j⟫_ℝ = 0) :
    ∀ x ∈ Submodule.span ℝ (Set.range u), ∀ y ∈ Submodule.span ℝ (Set.range v), ⟪x, y⟫_ℝ = 0 := by
  intro x hx y hy
  refine Submodule.span_induction (p := fun z _ ↦ ⟪z, y⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hx
  rintro _ ⟨i, rfl⟩
  refine Submodule.span_induction (p := fun w _ ↦ ⟪u i, w⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hy
  rintro _ ⟨j, rfl⟩; exact h i j

/-- Distinct level-`n` knot submodules are pairwise orthogonal in `L^2([0, 1])`. -/
theorem knotSubmodule_orth_knotSubmodule (n : ℕ)
    {k₁ k₂ : Fin (2 ^ (S.refinementExp * n) + 1)} (hne : k₁ ≠ k₂) :
    ∀ u ∈ S.knotSubmodule n k₁, ∀ v ∈ S.knotSubmodule n k₂, ⟪u, v⟫_ℝ = 0 := by
  refine span_orth_of_gen fun r₁ r₂ ↦ inner_toLp_eq_zero_of_mul_eq_zero fun x ↦ ?_
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hstep : ((k₁.1 : ℝ) + 1 / 2) * S.dyadicStep n ≤ ((k₂.1 : ℝ) - 1 / 2) * S.dyadicStep n :=
      mul_le_mul_of_nonneg_right
        (by have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith) (S.dyadicStep_pos n).le
    rcases le_total (x : ℝ) (((k₁.1 : ℝ) + 1 / 2) * S.dyadicStep n) with hle | hge
    · rw [S.knotSpline_eq_zero_of_le_half_left n k₂ r₂ x (by omega) (hle.trans hstep), mul_zero]
    · rw [S.knotSpline_eq_zero_of_ge_half_right n k₁ r₁ x hge, zero_mul]
  · have hstep : ((k₂.1 : ℝ) + 1 / 2) * S.dyadicStep n ≤ ((k₁.1 : ℝ) - 1 / 2) * S.dyadicStep n :=
      mul_le_mul_of_nonneg_right
        (by have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith) (S.dyadicStep_pos n).le
    rcases le_total (x : ℝ) (((k₂.1 : ℝ) + 1 / 2) * S.dyadicStep n) with hle | hge
    · rw [S.knotSpline_eq_zero_of_le_half_left n k₁ r₁ x (by omega) (hle.trans hstep), zero_mul]
    · rw [S.knotSpline_eq_zero_of_ge_half_right n k₂ r₂ x hge, mul_zero]

/-- Distinct level-`n` cell-bubble submodules are pairwise orthogonal in `L^2([0, 1])`. -/
theorem cellBubbleSubmodule_orth_cellBubbleSubmodule (n : ℕ)
    {j₁ j₂ : Fin (2 ^ (S.refinementExp * n))} (hne : j₁ ≠ j₂) :
    ∀ u ∈ S.cellBubbleSubmodule n j₁, ∀ v ∈ S.cellBubbleSubmodule n j₂, ⟪u, v⟫_ℝ = 0 :=
  span_orth_of_gen fun _ _ ↦ S.inner_cellDilate_disjoint n hne _ _ _ _ _ _

private theorem knotSpline_on_cell_left (n : ℕ) (j : Fin (2 ^ (S.refinementExp * n)))
    (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep n) (((j.1 : ℝ) + 1) * S.dyadicStep n)) :
    S.knotSpline n ⟨j.1, Nat.lt_succ_of_lt j.2⟩ r x =
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
        S.leftSpline r ⟨((x : ℝ) - (j.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
          ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
           (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ := by
  unfold knotSpline; split_ifs with hj0 hj1
  · have hj_eq : j = ⟨0, pow_pos (by norm_num) _⟩ := Fin.ext hj0; subst hj_eq
    exact S.cellDilate_apply_mem n ⟨0, pow_pos (by norm_num) _⟩ (S.leftSpline r) _ _ x hx
  · exact absurd hj1 (ne_of_lt j.2)
  · by_cases hmid : (x : ℝ) ≤ ((j.1 : ℝ) + 1 / 2) * S.dyadicStep n
    · rw [S.midKnotDilate_apply_mem n j.1 _ _ _ _ _ x ⟨by linarith [hx.1, S.dyadicStep_pos n],
        hmid⟩]
      congr 1; rw [midKnotSpline_apply, S.leftSpline_apply,
        S.midKnotFun_eq_leftSpline_of_half_le r
          ((le_div_iff₀ (S.dyadicStep_pos n)).2 (by linarith [hx.1]))]
      congr 1; field_simp [(S.dyadicStep_pos n).ne']; ring
    · rw [S.midKnotDilate_apply_of_not_mem n j.1 _ _ _ _ _ x (fun h ↦ hmid h.2),
        S.leftSpline_apply_eq_zero_of_half_le r
          ((le_div_iff₀ (S.dyadicStep_pos n)).2 (by linarith [not_le.1 hmid])), mul_zero]

private theorem knotSpline_on_cell_right (n : ℕ) (j : Fin (2 ^ (S.refinementExp * n)))
    (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep n) (((j.1 : ℝ) + 1) * S.dyadicStep n)) :
    S.knotSpline n ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ r x =
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
        S.rightSpline r ⟨((x : ℝ) - (j.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
          ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
           (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ := by
  unfold knotSpline; simp only [Nat.succ_ne_zero, ↓reduceDIte]; split_ifs with hj1
  · have hj_eq : j = ⟨2 ^ (S.refinementExp * n) - 1,
        Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    subst hj_eq; exact S.cellDilate_apply_mem n _ (S.rightSpline r) _ _ x hx
  · by_cases hmid : ((j.1 : ℝ) + 1 / 2) * S.dyadicStep n ≤ (x : ℝ)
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

private theorem inner_knot_cellBubble_of_cell_match (n : ℕ) (j : Fin (2 ^ (S.refinementExp * n)))
    (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) (i : Fin (Module.finrank ℝ S.bubbleSubmodule))
    (hmatch : ∀ (x : Set.Icc (0 : ℝ) 1)
      (hx : (x : ℝ) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep n) (((j.1 : ℝ) + 1) * S.dyadicStep n)),
      f x = ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
        g ⟨((x : ℝ) - (j.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
          ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
           (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩)
    (horth : ⟪(S.bubbleBasis i).toLp 2 unitIccComapMeasure ℝ,
      g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0) :
    ⟪f.toLp 2 unitIccComapMeasure ℝ,
      (S.cellDilate n j (S.bubbleBasis i) (Or.inr (S.bubbleBasis_zero i))
        (Or.inr (S.bubbleBasis_one i))).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  have hpow_sq : ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) = (S.dyadicStep n)⁻¹ := by
    rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
      ← Real.rpow_mul (by norm_num), dyadicStep_def, zpow_neg, zpow_natCast, inv_inv,
      show (S.refinementExp : ℝ) * (n : ℝ) = ((S.refinementExp * n : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
  rw [inner_toLp_unitIccComapMeasure]
  let F : C(Set.Icc (0 : ℝ) 1, ℝ) := f * S.cellDilate n j (S.bubbleBasis i)
    (Or.inr (S.bubbleBasis_zero i)) (Or.inr (S.bubbleBasis_one i))
  let H : C(Set.Icc (0 : ℝ) 1, ℝ) := g * S.bubbleBasis i
  have hint := integral_unitIcc_comp_affine (S.cell_bounds_local n j).1
    (S.cell_bounds_local n j).2.1 (S.cell_bounds_local n j).2.2 H F
    (fun x hx ↦ by
      simp only [F, H, ContinuousMap.mul_apply]
      rw [hmatch x hx, S.cellDilate_apply_mem n j _ _ _ x hx]
      have hw : ((j.1 : ℝ) + 1) * S.dyadicStep n - (j.1 : ℝ) * S.dyadicStep n = S.dyadicStep n :=
        by ring
      have hsub : (⟨((x : ℝ) - (j.1 : ℝ) * S.dyadicStep n) /
          (((j.1 : ℝ) + 1) * S.dyadicStep n - (j.1 : ℝ) * S.dyadicStep n),
          ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 (S.cell_bounds_local n j).2.1).le,
           (div_le_one (sub_pos.2 (S.cell_bounds_local n j).2.1)).2 (by linarith [hx.2])⟩⟩ :
          Set.Icc (0 : ℝ) 1) =
          ⟨((x : ℝ) - (j.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
            ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
             (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ :=
        Subtype.ext (by dsimp only; rw [hw])
      rw [hsub, hw, ← hpow_sq]; ring)
    (fun x hx ↦ by
      simp only [F, ContinuousMap.mul_apply]
      rw [S.cellDilate_apply_of_not_mem n j _ _ _ x hx, mul_zero])
  change ∫ x : Set.Icc (0 : ℝ) 1, F x ∂unitIccComapMeasure = 0
  rw [hint]; change ∫ u : Set.Icc (0 : ℝ) 1, g u * S.bubbleBasis i u ∂unitIccComapMeasure = 0
  rw [← inner_toLp_unitIccComapMeasure, real_inner_comm]; exact horth

/-- Every level-`n` knot submodule is orthogonal to every level-`n` cell-bubble submodule. -/
theorem knotSubmodule_orth_cellBubbleSubmodule (n : ℕ)
    (k : Fin (2 ^ (S.refinementExp * n) + 1)) (j : Fin (2 ^ (S.refinementExp * n))) :
    ∀ u ∈ S.knotSubmodule n k, ∀ v ∈ S.cellBubbleSubmodule n j, ⟪u, v⟫_ℝ = 0 := by
  refine span_orth_of_gen fun r i ↦ ?_
  by_cases hkj : k.1 = j.1
  · have hk_eq : k = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := Fin.ext hkj; subst hk_eq
    exact S.inner_knot_cellBubble_of_cell_match n j _ (S.leftSpline r) i
      (S.knotSpline_on_cell_left n j r) (S.inner_bubbleBasis_leftSpline i r)
  · by_cases hkj1 : k.1 = j.1 + 1
    · have hk_eq : k = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := Fin.ext hkj1; subst hk_eq
      exact S.inner_knot_cellBubble_of_cell_match n j _ (S.rightSpline r) i
        (S.knotSpline_on_cell_right n j r) (S.inner_bubbleBasis_rightSpline i r)
    · refine inner_toLp_eq_zero_of_mul_eq_zero fun x ↦ ?_
      by_cases hx : (x : ℝ) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep n)
          (((j.1 : ℝ) + 1) * S.dyadicStep n)
      · rw [S.knotSpline_eq_zero_on_nonadj_cell n k j r hkj hkj1 x hx, zero_mul]
      · rw [S.cellDilate_apply_of_not_mem n j _ _ _ x hx, mul_zero]

/-- Every MRA level `S.mraSubmodule n` is finite-dimensional. -/
theorem finiteDimensional_mraSubmodule (n : ℕ) : FiniteDimensional ℝ (S.mraSubmodule n) := by
  rw [mraSubmodule_def]
  have := (finrank_iSup_of_orth (S.knotSubmodule n)
    (fun k ↦ by
      rw [knotSubmodule_def]
      exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    fun _ _ hne ↦ S.knotSubmodule_orth_knotSubmodule n hne).1
  have := (finrank_iSup_of_orth (S.cellBubbleSubmodule n)
    (fun k ↦ by
      rw [cellBubbleSubmodule_def]
      exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    fun _ _ hne ↦ S.cellBubbleSubmodule_orth_cellBubbleSubmodule n hne).1
  exact inferInstance

/-- Exact dimension formula for the level-`n` spline MRA subspace. -/
@[simp]
theorem finrank_mraSubmodule (n : ℕ) :
    Module.finrank ℝ (S.mraSubmodule n) =
      (Module.finrank ℝ S.bubbleSubmodule + (m + 1)) * (2 ^ S.refinementExp) ^ n + (m + 1) := by
  rw [mraSubmodule_def]
  have h1 := finrank_iSup_of_orth (S.knotSubmodule n)
    (fun k ↦ by
      rw [knotSubmodule_def]
      exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    fun _ _ hne ↦ S.knotSubmodule_orth_knotSubmodule n hne
  have h2 := finrank_iSup_of_orth (S.cellBubbleSubmodule n)
    (fun k ↦ by
      rw [cellBubbleSubmodule_def]
      exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    fun _ _ hne ↦ S.cellBubbleSubmodule_orth_cellBubbleSubmodule n hne
  have := h1.1; have := h2.1
  have horth : ∀ u ∈ (⨆ k, S.knotSubmodule n k),
      ∀ v ∈ (⨆ j, S.cellBubbleSubmodule n j), ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦
    orth_iSup_right (fun j w hw ↦ by
      rw [real_inner_comm]
      exact orth_iSup_right (fun k z hz ↦ by
        rw [real_inner_comm]; exact S.knotSubmodule_orth_cellBubbleSubmodule n k j z hz w hw) u hu)
      v hv
  rw [finrank_sup_eq_add_of_orth horth, h1.2, h2.2]
  simp only [S.finrank_knotSubmodule, S.finrank_cellBubbleSubmodule, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_mul]; ring

/-- Every level-`(K * n)` dyadic Hermite spline belongs to `S.mraSubmodule n`. -/
theorem dyadicHermiteSubmodule_le_mraSubmodule (n : ℕ) :
    dyadicHermiteSubmodule m (S.refinementExp * n) ≤ S.mraSubmodule n := by
  intro f hf
  rcases (mem_dyadicHermiteSubmodule_iff m (S.refinementExp * n) f).1 hf with ⟨jets, rfl⟩
  let N : ℕ := S.refinementExp * n; let h : ℝ := S.dyadicStep n
  have hh_pos : 0 < h := S.dyadicStep_pos n
  let scale : ℝ := ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2)
  have hscale_inv : scale⁻¹ * scale = 1 := inv_mul_cancel₀ (by positivity)
  let knotPart : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ∑ k : Fin (2 ^ N + 1), ∑ r : Fin (m + 1), (scale⁻¹ * h ^ r.1 * jets k r) • S.knotSpline n k r
  have hcell_bubble : ∀ j : Fin (2 ^ N), ∃ α : Fin (Module.finrank ℝ S.bubbleSubmodule) → ℝ,
      ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ Set.Icc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) →
        dyadicHermiteSplineC m N jets x - knotPart x =
          ∑ i : Fin (Module.finrank ℝ S.bubbleSubmodule), (scale⁻¹ * α i) *
            S.cellDilate n j (S.bubbleBasis i) (Or.inr (S.bubbleBasis_zero i))
              (Or.inr (S.bubbleBasis_one i)) x := by
    intro j
    let P : Polynomial ℝ := hermiteUnitPoly m
      (fun r ↦ h ^ r.1 * jets ⟨j.1, Nat.lt_succ_of_lt j.2⟩ r)
      (fun r ↦ h ^ r.1 * jets ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ r)
    have hmem := S.poly_sub_edges_mem_bubbleSubmodule P (natDegree_hermiteUnitPoly_le m _ _)
    rw [← S.span_bubbleBasis, Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨α, hα⟩; refine ⟨α, fun x hx ↦ ?_⟩
    have hC_eq : (⟨fun u : Set.Icc (0 : ℝ) 1 ↦ P.eval (u : ℝ),
          P.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) -
          ∑ r : Fin (m + 1), (iteratedDeriv r.1 P.eval 0) • S.leftSpline r -
          ∑ r : Fin (m + 1), (iteratedDeriv r.1 P.eval 1) • S.rightSpline r =
        ∑ i : Fin (Module.finrank ℝ S.bubbleSubmodule), α i • S.bubbleBasis i :=
      continuousMap_eq_of_toLp_eq (by simpa only [map_sub, map_sum, map_smul] using hα.symm)
    let u : Set.Icc (0 : ℝ) 1 := ⟨((x : ℝ) - (j.1 : ℝ) * h) / h,
      ⟨div_nonneg (sub_nonneg.2 hx.1) hh_pos.le, (div_le_one hh_pos).2 (by linarith [hx.2])⟩⟩
    have hC_u := congrArg (fun F : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ F u) hC_eq
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
      ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P,
      iteratedDeriv_hermiteUnitPoly_zero, iteratedDeriv_hermiteUnitPoly_one] at hC_u
    have hspline_x : dyadicHermiteSplineC m N jets x = P.eval (u : ℝ) := by
      rw [dyadicHermiteSplineC_apply, dyadicHermiteSpline_on_cell m N jets j.2
        (by simpa only [h, dyadicStep_def, N, Nat.cast_add, Nat.cast_one] using hx)]
      dsimp only [P, u]; congr 1
      · rw [eq_div_iff hh_pos.ne', sub_mul, mul_right_comm, S.two_pow_mul_dyadicStep n, one_mul]
      · simp only [h, dyadicStep_def, N]
    have hknot_x : knotPart x =
        (∑ r : Fin (m + 1), (h ^ r.1 * jets ⟨j.1, Nat.lt_succ_of_lt j.2⟩ r) * S.leftSpline r u) +
        (∑ r : Fin (m + 1),
          (h ^ r.1 * jets ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ r) * S.rightSpline r u) := by
      let kL : Fin (2 ^ N + 1) := ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      let kR : Fin (2 ^ N + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      have hk_ne : kL ≠ kR := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp only [kL, kR] at this; omega
      simp only [knotPart, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_add_of_mem kL kR (Finset.mem_univ _) (Finset.mem_univ _) hk_ne
        fun k _ ⟨hkL, hkR⟩ ↦ Finset.sum_eq_zero fun r _ ↦ by
          rw [S.knotSpline_eq_zero_on_nonadj_cell n k j r (fun h1 ↦ hkL (Fin.ext h1))
            (fun h2 ↦ hkR (Fin.ext h2)) x hx, mul_zero]]
      congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
      · rw [S.knotSpline_on_cell_left n j r x hx]
        linear_combination (h ^ r.1 * jets kL r * S.leftSpline r u) * hscale_inv
      · rw [S.knotSpline_on_cell_right n j r x hx]
        linear_combination (h ^ r.1 * jets kR r * S.rightSpline r u) * hscale_inv
    rw [hspline_x, hknot_x, ← sub_sub, hC_u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.cellDilate_apply_mem n j (S.bubbleBasis i) _ _ x hx]
    linear_combination -(α i * S.bubbleBasis i u) * hscale_inv
  choose α hα using hcell_bubble
  let bubblePart : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ∑ j : Fin (2 ^ N), ∑ i : Fin (Module.finrank ℝ S.bubbleSubmodule),
      (scale⁻¹ * α j i) • S.cellDilate n j (S.bubbleBasis i)
        (Or.inr (S.bubbleBasis_zero i)) (Or.inr (S.bubbleBasis_one i))
  have hC_total : dyadicHermiteSplineC m N jets = knotPart + bubblePart := by
    ext x; rcases exists_dyadic_cell_mem N x.2 with ⟨j, hx_mem⟩
    have hx_mem' : (x : ℝ) ∈ Set.Icc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) := by
      simpa only [h, dyadicStep_def, N] using hx_mem
    have hbubble_x : bubblePart x =
        ∑ i : Fin (Module.finrank ℝ S.bubbleSubmodule), (scale⁻¹ * α j i) *
          S.cellDilate n j (S.bubbleBasis i) (Or.inr (S.bubbleBasis_zero i))
            (Or.inr (S.bubbleBasis_one i)) x := by
      simp only [bubblePart, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_single j (fun j' _ hne ↦ Finset.sum_eq_zero fun i _ ↦ ?_)
        (fun h' ↦ (h' (Finset.mem_univ j)).elim)
      suffices S.cellDilate n j' (S.bubbleBasis i) (Or.inr (S.bubbleBasis_zero i))
          (Or.inr (S.bubbleBasis_one i)) x = 0 by rw [this, mul_zero]
      by_cases hx' : (x : ℝ) ∈ Set.Icc ((j'.1 : ℝ) * h) (((j'.1 : ℝ) + 1) * h)
      · rw [S.cellDilate_apply_mem n j' (S.bubbleBasis i) _ _ x hx', S.bubbleBasis_apply]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hx_eq : (x : ℝ) = ((j'.1 : ℝ) + 1) * h := le_antisymm hx'.2
            ((mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_of_lt hlt) hh_pos.le).trans hx_mem'.1)
          rw [dyadicHermiteSpline_eq_zero_of_one_le (S.bubbleBasisJets_top i)
            ((one_le_div hh_pos).2 (by linarith)), mul_zero]
        · have hx_eq : (x : ℝ) = (j'.1 : ℝ) * h := le_antisymm
            (hx_mem'.2.trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_of_lt hgt) hh_pos.le)) hx'.1
          rw [dyadicHermiteSpline_eq_zero_of_le_zero (S.bubbleBasisJets_zero i)
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos.le), mul_zero]
      · exact S.cellDilate_apply_of_not_mem n j' (S.bubbleBasis i) _ _ x hx'
    rw [ContinuousMap.add_apply, hbubble_x, ← hα j x hx_mem']; ring
  rw [dyadicHermiteToLp_apply]
  change (dyadicHermiteSplineC m N jets).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule n
  rw [hC_total, map_add, mraSubmodule_def]
  refine Submodule.add_mem_sup ?_ ?_
  · simp only [knotPart, map_sum, map_smul]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem k
      (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
  · simp only [bubblePart, map_sum, map_smul]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private theorem affineDilation_dyadicHermite_mem (n c : ℕ)
    (jets : Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ)
    (hL : c = 0 ∨ jets ⟨0, Nat.succ_pos _⟩ = 0)
    (hR : 2 ^ (S.refinementExp * (n + 1)) ≤ c + 2 ^ S.refinementExp ∨
      jets ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ = 0)
    (F : C(Set.Icc (0 : ℝ) 1, ℝ)) (a : ℝ) (ha : (c : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) = a)
    (hF_mem : ∀ x : Set.Icc (0 : ℝ) 1,
      (x : ℝ) ∈ Set.Icc (a * S.dyadicStep n) ((a + 1) * S.dyadicStep n) →
      F x = ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
        dyadicHermiteSpline m S.refinementExp jets ((2 : ℝ) ^ (S.refinementExp * n) * (x : ℝ) - a))
    (hF_nmem : ∀ x : Set.Icc (0 : ℝ) 1,
      (x : ℝ) ∉ Set.Icc (a * S.dyadicStep n) ((a + 1) * S.dyadicStep n) → F x = 0) :
    F.toLp 2 unitIccComapMeasure ℝ ∈ dyadicHermiteSubmodule m (S.refinementExp * (n + 1)) := by
  let scale : ℝ := ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2)
  rcases affine_shift_dyadicHermite_Icc (n := n) scale c jets hL hR with ⟨jets', hjets'⟩
  refine (mem_dyadicHermiteSubmodule_iff _ _ _).2 ⟨jets', ?_⟩
  rw [dyadicHermiteToLp_apply]; congr 1; ext x
  rw [dyadicHermiteSplineC_apply, hjets' x x.2, ha]
  by_cases hx : (x : ℝ) ∈ Set.Icc (a * S.dyadicStep n) ((a + 1) * S.dyadicStep n)
  · exact (hF_mem x hx).symm
  · rw [hF_nmem x hx]
    rcases not_and_or.1 hx with hlt | hgt
    · have hc0 : c ≠ 0 := fun h0 ↦ hlt <| by
        rw [← ha, h0, Nat.cast_zero, zero_mul, zero_mul]; exact x.2.1
      have hle : (2 : ℝ) ^ (S.refinementExp * n) * (x : ℝ) ≤ a :=
        calc (2 : ℝ) ^ (S.refinementExp * n) * (x : ℝ)
            ≤ (2 : ℝ) ^ (S.refinementExp * n) * (a * S.dyadicStep n) :=
              mul_le_mul_of_nonneg_left (not_le.1 hlt).le (by positivity)
          _ = a * ((2 : ℝ) ^ (S.refinementExp * n) * S.dyadicStep n) := by ring
          _ = a := by rw [S.two_pow_mul_dyadicStep n, mul_one]
      rw [dyadicHermiteSpline_eq_zero_of_le_zero (hL.resolve_left hc0) (by linarith), mul_zero]
    · have hc1 : ¬ 2 ^ (S.refinementExp * (n + 1)) ≤ c + 2 ^ S.refinementExp := fun h1 ↦ hgt <| by
        have h1' : (2 : ℝ) ^ (S.refinementExp * (n + 1)) ≤
            (c : ℝ) + (2 : ℝ) ^ S.refinementExp := by exact_mod_cast h1
        have ha1 : (2 : ℝ) ^ (S.refinementExp * n) ≤ a + 1 := by
          have hmul := mul_le_mul_of_nonneg_right h1'
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(S.refinementExp : ℤ)))
          rw [mul_add, mul_one, pow_add, mul_assoc, two_pow_mul_zpow_neg_local, mul_one,
            add_mul, ha, two_pow_mul_zpow_neg_local] at hmul
          exact hmul
        have hle : (1 : ℝ) ≤ (a + 1) * S.dyadicStep n := by
          calc (1 : ℝ) = (2 : ℝ) ^ (S.refinementExp * n) * S.dyadicStep n :=
                (S.two_pow_mul_dyadicStep n).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right ha1 (S.dyadicStep_pos n).le
        exact x.2.2.trans hle
      have hge : a + 1 ≤ (2 : ℝ) ^ (S.refinementExp * n) * (x : ℝ) :=
        calc a + 1
            = (a + 1) * ((2 : ℝ) ^ (S.refinementExp * n) * S.dyadicStep n) := by
              rw [S.two_pow_mul_dyadicStep n, mul_one]
          _ = (2 : ℝ) ^ (S.refinementExp * n) * ((a + 1) * S.dyadicStep n) := by ring
          _ ≤ (2 : ℝ) ^ (S.refinementExp * n) * (x : ℝ) :=
              mul_le_mul_of_nonneg_left (not_le.1 hgt).le (by positivity)
      rw [dyadicHermiteSpline_eq_zero_of_one_le (hR.resolve_left hc1) (by linarith), mul_zero]

/-- Every level-`n` MRA subspace lies in the level-`(K * (n + 1))` dyadic Hermite spline space. -/
theorem mraSubmodule_le_dyadicHermiteSubmodule (n : ℕ) :
    S.mraSubmodule n ≤ dyadicHermiteSubmodule m (S.refinementExp * (n + 1)) := by
  have hkM : ∀ c : ℕ, ((c * 2 ^ S.refinementExp : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) =
      (c : ℝ) := fun c ↦ by push_cast; rw [mul_assoc, two_pow_mul_zpow_neg_local, mul_one]
  have hcell_mem : ∀ (k : Fin (2 ^ (S.refinementExp * n))) (jets),
      (k.1 = 0 ∨ jets ⟨0, Nat.succ_pos _⟩ = 0) →
      (k.1 + 1 = 2 ^ (S.refinementExp * n) ∨
        jets ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ = 0) →
      ∀ (h0' : k.1 = 0 ∨ dyadicHermiteSplineC m S.refinementExp jets ⟨0, by norm_num⟩ = 0)
        (h1' : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨
          dyadicHermiteSplineC m S.refinementExp jets ⟨1, by norm_num⟩ = 0),
      (S.cellDilate n k (dyadicHermiteSplineC m S.refinementExp jets) h0' h1').toLp 2
        unitIccComapMeasure ℝ ∈ dyadicHermiteSubmodule m (S.refinementExp * (n + 1)) := by
    intro k jets h0 h1 h0' h1'
    refine S.affineDilation_dyadicHermite_mem n (k.1 * 2 ^ S.refinementExp) jets
      (h0.imp (fun h ↦ by simp [h]) id)
      (h1.imp (fun h ↦ le_of_eq <|
        calc 2 ^ (S.refinementExp * (n + 1))
            = 2 ^ (S.refinementExp * n) * 2 ^ S.refinementExp := by rw [mul_add, mul_one, pow_add]
          _ = (k.1 + 1) * 2 ^ S.refinementExp := congrArg (· * _) h.symm
          _ = k.1 * 2 ^ S.refinementExp + 2 ^ S.refinementExp := by ring) id)
      _ (k.1 : ℝ) (hkM k.1)
      (fun x hx ↦ by
        rw [S.cellDilate_apply_mem n k _ _ _ x hx, dyadicHermiteSplineC_apply]; congr 2; dsimp only
        rw [div_eq_iff (S.dyadicStep_pos n).ne', sub_mul, mul_right_comm,
          S.two_pow_mul_dyadicStep n, one_mul])
      (fun x hx ↦ S.cellDilate_apply_of_not_mem n k _ _ _ x hx)
  rw [mraSubmodule_def]
  refine sup_le (iSup_le fun k ↦ Submodule.span_le.2 ?_) (iSup_le fun k ↦ Submodule.span_le.2 ?_)
  · rintro _ ⟨r, rfl⟩; unfold knotSpline; split_ifs with hk0 hk1
    · simp only [S.leftSpline_def]
      exact hcell_mem ⟨0, pow_pos (by norm_num) _⟩ (S.leftJets r) (Or.inl rfl)
        (Or.inr (S.leftJets_half r ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩
          (by push_cast; rw [two_pow_mul_zpow_neg_local]; norm_num))) _ _
    · simp only [S.rightSpline_def]
      exact hcell_mem ⟨2 ^ (S.refinementExp * n) - 1,
          Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩ (S.rightJets r)
        (Or.inr (S.rightJets_half r ⟨0, Nat.succ_pos _⟩ (by norm_num)))
        (Or.inl (Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by norm_num)))) _ _
    · rcases S.midKnotFun_exists_dyadicHermite r with ⟨midJets, hM0, hM1, hMeq⟩
      let halfM : ℕ := 2 ^ (S.refinementExp - 1); have h2K := S.two_le_refinementExp
      have hhalfM : 2 * halfM = 2 ^ S.refinementExp := by
        dsimp only [halfM]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have hsub : halfM ≤ k.1 * 2 ^ S.refinementExp := by
        have := Nat.pos_of_ne_zero hk0; nlinarith
      have hshift : ((k.1 * 2 ^ S.refinementExp - halfM : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(S.refinementExp : ℤ)) = (k.1 : ℝ) - 1 / 2 := by
        rw [Nat.cast_sub hsub, sub_mul, hkM k.1]
        have : (2 : ℝ) * ((halfM : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ))) = 1 := by
          rw [← mul_assoc, show (2 : ℝ) * (halfM : ℝ) = (2 : ℝ) ^ S.refinementExp by
            exact_mod_cast hhalfM]; exact two_pow_mul_zpow_neg_local S.refinementExp
        linarith
      refine S.affineDilation_dyadicHermite_mem n (k.1 * 2 ^ S.refinementExp - halfM) midJets
        (Or.inr hM0) (Or.inr hM1) _ ((k.1 : ℝ) - 1 / 2) hshift
        (fun x hx ↦ by
          have hx' : (x : ℝ) ∈ Set.Icc (((k.1 : ℝ) - 1 / 2) * S.dyadicStep n)
              (((k.1 : ℝ) + 1 / 2) * S.dyadicStep n) := by
            simpa only [show ((k.1 : ℝ) - 1 / 2) + 1 = (k.1 : ℝ) + 1 / 2 by ring] using hx
          rw [S.midKnotDilate_apply_mem n k.1 _ _ _ _ _ x hx', midKnotSpline_apply, hMeq]
          congr 2; dsimp only
          rw [div_eq_iff (S.dyadicStep_pos n).ne']
          linear_combination -(x : ℝ) * S.two_pow_mul_dyadicStep n)
        (fun x hx ↦ S.midKnotDilate_apply_of_not_mem n k.1 _ _ _ _ _ x (by
          simpa only [show ((k.1 : ℝ) - 1 / 2) + 1 = (k.1 : ℝ) + 1 / 2 by ring] using hx))
  · rintro _ ⟨i, rfl⟩; simp only [S.bubbleBasis_def]
    exact hcell_mem k (S.bubbleBasisJets i)
      (Or.inr (S.bubbleBasisJets_zero i)) (Or.inr (S.bubbleBasisJets_top i)) _ _

/-- Monotonicity of the spline multiresolution ladder `V_0 ≤ V_1 ≤ V_2 ≤ ⋯`. -/
theorem mraSubmodule_mono : Monotone S.mraSubmodule :=
  monotone_nat_of_le_succ fun n ↦
    (S.mraSubmodule_le_dyadicHermiteSubmodule n).trans
      (S.dyadicHermiteSubmodule_le_mraSubmodule (n + 1))

/-- Every polynomial of degree `≤ 2 * m + 1` belongs to `S.mraSubmodule n` for every level `n`. -/
theorem poly_mem_mraSubmodule (n : ℕ) {p : Polynomial ℝ} (hp : p.natDegree ≤ 2 * m + 1) :
    (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ ∈ S.mraSubmodule n :=
  S.dyadicHermiteSubmodule_le_mraSubmodule n
    (poly_mem_dyadicHermiteSubmodule m (S.refinementExp * n) hp)

/-- The union of the spline MRA subspaces `V_n` is dense in `L^2([0, 1])`. -/
theorem dense_iSup_mraSubmodule : (⨆ n : ℕ, S.mraSubmodule n).topologicalClosure = ⊤ := by
  have hle : (⨆ N : ℕ, dyadicHermiteSubmodule m N) ≤ ⨆ n : ℕ, S.mraSubmodule n :=
    iSup_le fun N ↦ (dyadicHermiteSubmodule_mono m (by nlinarith [S.two_le_refinementExp])).trans
      ((S.dyadicHermiteSubmodule_le_mraSubmodule N).trans (le_iSup S.mraSubmodule N))
  exact top_unique (dense_iSup_dyadicHermiteSubmodule m ▸ Submodule.topologicalClosure_mono hle)

/-! ### 2. Level-0 Coarse Orthonormal Basis -/

private def edgeOrthoJets (U : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure))
    (_hfin : FiniteDimensional ℝ U) (hfr : Module.finrank ℝ U = m + 1)
    (hle : U ≤ dyadicHermiteSubmodule m S.refinementExp) (r : Fin (m + 1)) :
    Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ :=
  let b := (stdOrthonormalBasis ℝ U).reindex (finCongr hfr)
  ((mem_dyadicHermiteSubmodule_iff m S.refinementExp (b r : Lp ℝ 2 unitIccComapMeasure)).1
    (hle (b r).2)).choose

private theorem edgeOrthoJets_toLp (U : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure))
    (hfin : FiniteDimensional ℝ U) (hfr : Module.finrank ℝ U = m + 1)
    (hle : U ≤ dyadicHermiteSubmodule m S.refinementExp) (r : Fin (m + 1)) :
    (dyadicHermiteSplineC m S.refinementExp (S.edgeOrthoJets U hfin hfr hle r)).toLp 2
      unitIccComapMeasure ℝ =
      (((stdOrthonormalBasis ℝ U).reindex (finCongr hfr) r : U) : Lp ℝ 2 unitIccComapMeasure) := by
  rw [← dyadicHermiteToLp_apply]
  exact ((mem_dyadicHermiteSubmodule_iff m S.refinementExp _).1
    (hle (((stdOrthonormalBasis ℝ U).reindex (finCongr hfr)) r).2)).choose_spec

/-- Continuous `C^m([0, 1])` orthonormal basis of the coarse MRA space `V_0 = S.mraSubmodule 0`. -/
def coarseBasis :
    Fin ((Module.finrank ℝ S.bubbleSubmodule + (m + 1)) + (m + 1)) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
  Fin.addCases
    (Fin.addCases S.bubbleBasis fun r ↦ dyadicHermiteSplineC m S.refinementExp
      (S.edgeOrthoJets S.leftEdgeSubmodule S.finiteDimensional_leftEdgeSubmodule
        S.finrank_leftEdgeSubmodule S.leftEdgeSubmodule_le_dyadicHermiteSubmodule r))
    (fun r ↦ dyadicHermiteSplineC m S.refinementExp
      (S.edgeOrthoJets S.rightEdgeSubmodule S.finiteDimensional_rightEdgeSubmodule
        S.finrank_rightEdgeSubmodule S.rightEdgeSubmodule_le_dyadicHermiteSubmodule r))

/-- Every coarse basis function is `C^m` on `[0, 1]`. -/
theorem contDiffOn_coarseBasis
    (i : Fin ((Module.finrank ℝ S.bubbleSubmodule + (m + 1)) + (m + 1))) :
    ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then S.coarseBasis i ⟨x, hx⟩
      else 0) (Set.Icc (0 : ℝ) 1) := by
  refine Fin.addCases (fun j ↦ Fin.addCases
    (fun b ↦ by simp only [coarseBasis, Fin.addCases_left, bubbleBasis_def]
                exact contDiffOn_dyadicHermiteSplineC _ _ _)
    (fun r ↦ by simp only [coarseBasis, Fin.addCases_left, Fin.addCases_right]
                exact contDiffOn_dyadicHermiteSplineC _ _ _) j)
    (fun r ↦ by simp only [coarseBasis, Fin.addCases_right]
                exact contDiffOn_dyadicHermiteSplineC _ _ _) i

/-- Orthonormality of `coarseBasis` in `L^2([0, 1])`. -/
theorem orthonormal_coarseBasis :
    Orthonormal ℝ (fun i : Fin ((Module.finrank ℝ S.bubbleSubmodule + (m + 1)) + (m + 1)) ↦
      (S.coarseBasis i).toLp 2 unitIccComapMeasure ℝ) := by
  have := S.finiteDimensional_leftEdgeSubmodule; have := S.finiteDimensional_rightEdgeSubmodule
  let bL := (stdOrthonormalBasis ℝ S.leftEdgeSubmodule).reindex
    (finCongr S.finrank_leftEdgeSubmodule)
  let bR := (stdOrthonormalBasis ℝ S.rightEdgeSubmodule).reindex
    (finCongr S.finrank_rightEdgeSubmodule)
  have hL := S.edgeOrthoJets_toLp S.leftEdgeSubmodule S.finiteDimensional_leftEdgeSubmodule
    S.finrank_leftEdgeSubmodule S.leftEdgeSubmodule_le_dyadicHermiteSubmodule
  have hR := S.edgeOrthoJets_toLp S.rightEdgeSubmodule S.finiteDimensional_rightEdgeSubmodule
    S.finrank_rightEdgeSubmodule S.rightEdgeSubmodule_le_dyadicHermiteSubmodule
  have hLR : ∀ u ∈ S.leftEdgeSubmodule, ∀ v ∈ S.rightEdgeSubmodule, ⟪u, v⟫_ℝ = 0 := by
    rw [← S.knotSubmodule_zero_zero, ← S.knotSubmodule_zero_one]
    exact S.knotSubmodule_orth_knotSubmodule 0 (by simp)
  have hB : ∀ (u) (_ : u ∈ S.bubbleSubmodule) (v)
      (_ : v ∈ S.leftEdgeSubmodule ⊔ S.rightEdgeSubmodule), ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 ((S.mem_bubbleSubmodule_iff u).1 hu).2 v hv
  have hfun : (fun i ↦ (S.coarseBasis i).toLp 2 unitIccComapMeasure ℝ) =
      Fin.addCases (Fin.addCases (fun b ↦ (S.bubbleBasis b).toLp 2 unitIccComapMeasure ℝ)
        (fun r ↦ (bL r : Lp ℝ 2 unitIccComapMeasure)))
        (fun r ↦ (bR r : Lp ℝ 2 unitIccComapMeasure)) := by
    funext i; refine Fin.addCases (fun j ↦ Fin.addCases
      (fun b ↦ by simp only [coarseBasis, Fin.addCases_left])
      (fun r ↦ by simp only [coarseBasis, Fin.addCases_left, Fin.addCases_right, hL]; rfl) j)
      (fun r ↦ by simp only [coarseBasis, Fin.addCases_right, hR]; rfl) i
  rw [hfun]
  refine orthonormal_addCases (orthonormal_addCases S.orthonormal_bubbleBasis
    ⟨fun r ↦ bL.orthonormal.1 r, fun i j hij ↦ bL.orthonormal.2 hij⟩ fun b r ↦
      hB _ (S.bubbleBasis_mem_bubbleSubmodule b) _ (Submodule.mem_sup_left (bL r).2))
    ⟨fun r ↦ bR.orthonormal.1 r, fun i j hij ↦ bR.orthonormal.2 hij⟩ fun k r ↦
      Fin.addCases
        (fun b ↦ by
          simp only [Fin.addCases_left]
          exact hB _ (S.bubbleBasis_mem_bubbleSubmodule b) _ (Submodule.mem_sup_right (bR r).2))
        (fun l ↦ by
          simp only [Fin.addCases_right]
          exact hLR _ (bL l).2 _ (bR r).2) k

/-- The linear span of `coarseBasis` in `L^2([0, 1])` equals `S.mraSubmodule 0`. -/
theorem span_coarseBasis :
    Submodule.span ℝ (Set.range fun i ↦
        (S.coarseBasis i).toLp 2 unitIccComapMeasure ℝ) = S.mraSubmodule 0 := by
  have := S.finiteDimensional_mraSubmodule 0; have := S.finiteDimensional_leftEdgeSubmodule
  have := S.finiteDimensional_rightEdgeSubmodule
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [mraSubmodule_def]
    refine Fin.addCases (fun k ↦ Fin.addCases
      (fun b ↦ by
        simp only [coarseBasis, Fin.addCases_left]
        refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨0, by positivity⟩ ?_)
        rw [S.cellBubbleSubmodule_zero_zero]; exact S.bubbleBasis_mem_bubbleSubmodule b)
      (fun r ↦ by
        simp only [coarseBasis, Fin.addCases_left, Fin.addCases_right]
        refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨0, by positivity⟩ ?_)
        rw [S.knotSubmodule_zero_zero, S.edgeOrthoJets_toLp]
        exact ((stdOrthonormalBasis ℝ S.leftEdgeSubmodule).reindex
          (finCongr S.finrank_leftEdgeSubmodule) r).2) k)
      (fun r ↦ by
        simp only [coarseBasis, Fin.addCases_right]
        refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨1, by simp⟩ ?_)
        rw [S.knotSubmodule_zero_one, S.edgeOrthoJets_toLp]
        exact ((stdOrthonormalBasis ℝ S.rightEdgeSubmodule).reindex
          (finCongr S.finrank_rightEdgeSubmodule) r).2) i
  · rw [finrank_span_eq_card S.orthonormal_coarseBasis.linearIndependent, Fintype.card_fin,
      S.finrank_mraSubmodule 0, pow_zero, mul_one]

end OrthogonalSplineSeed

end PaperLib.MeasureTheory

end
