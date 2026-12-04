module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.EdgeResiduals
import PaperLib.Analysis.Fourier.BoundaryWavelet.AffineRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Orthogonal Detail Prototype Families on `[0, 1]`

Given an `OrthogonalSplineSeed m` of refinement exponent `K ≥ 2`, this module extracts the four
finite `C^m([0, 1])` orthonormal detail prototype families on `[0, 1]`:

- `S.protoLeft` (`m + 1` functions supported in `[0, 1 / 2]`),
- `S.protoRight` (`m + 1` functions supported in `[1 / 2, 1]`),
- `S.protoMid` (`2 * (m + 1)` functions vanishing at `0` and `1`), and
- `S.protoInt` (`(2 ^ K - 1) * dimB + (2 ^ K - 3) * (m + 1)` functions in `S.cellFineSubmodule`),

together with their global `C^m` extensions, support vanishing, and mutual orthogonality against
all coarse boundary, bubble, midpoint, and residual blocks.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Private linear-algebra and measure helpers -/

private theorem two_pow_mul_zpow_neg_dp (N : ℕ) :
    (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℤ)) = 1 := by
  rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]

private theorem inner_toLp_eq_zero_of_mul_eq_zero_dp {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : ∀ x : Set.Icc (0 : ℝ) 1, f x * g x = 0) :
    ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rw [inner_toLp_unitIccComapMeasure]; simp_rw [h]; exact integral_zero _ _

private theorem span_orth_of_gen_dp {ι₁ ι₂ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : ι₁ → H} {v : ι₂ → H} (h : ∀ i j, ⟪u i, v j⟫_ℝ = 0) :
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

private theorem orth_sup_right_dp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Submodule ℝ H} {u : H}
    (hU : ∀ x ∈ U, ⟪u, x⟫_ℝ = 0) (hV : ∀ y ∈ V, ⟪u, y⟫_ℝ = 0) :
    ∀ z ∈ (U ⊔ V : Submodule ℝ H), ⟪u, z⟫_ℝ = 0 := fun z hz ↦ by
  rcases Submodule.mem_sup.1 hz with ⟨x, hx, y, hy, rfl⟩
  rw [inner_add_right, hU x hx, hV y hy, add_zero]

private theorem orth_sup_left_dp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V W : Submodule ℝ H}
    (hU : ∀ x ∈ U, ∀ w ∈ W, ⟪x, w⟫_ℝ = 0) (hV : ∀ y ∈ V, ∀ w ∈ W, ⟪y, w⟫_ℝ = 0) :
    ∀ z ∈ (U ⊔ V : Submodule ℝ H), ∀ w ∈ W, ⟪z, w⟫_ℝ = 0 := fun z hz w hw ↦ by
  rw [real_inner_comm]
  exact orth_sup_right_dp (fun x hx ↦ by rw [real_inner_comm]; exact hU x hx w hw)
    (fun y hy ↦ by rw [real_inner_comm]; exact hV y hy w hw) z hz

private theorem finrank_sup_eq_add_of_orth_dp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U V : Submodule ℝ H} [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (horth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℝ = 0) :
    Module.finrank ℝ (U ⊔ V : Submodule ℝ H) = Module.finrank ℝ U + Module.finrank ℝ V := by
  have hinf : (U ⊓ V : Submodule ℝ H) = ⊥ :=
    eq_bot_iff.2 fun x hx ↦ inner_self_eq_zero.1 (horth x hx.1 x hx.2)
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hinf, finrank_bot, add_zero] at h; exact h

private theorem finrank_inf_orthogonal_dp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U V : Submodule ℝ H}
    [FiniteDimensional ℝ V] (hUV : U ≤ V) :
    Module.finrank ℝ (V ⊓ Uᗮ : Submodule ℝ H) + Module.finrank ℝ U = Module.finrank ℝ V := by
  have : FiniteDimensional ℝ U := Submodule.finiteDimensional_of_le hUV
  have : FiniteDimensional ℝ (V ⊓ Uᗮ : Submodule ℝ H) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hsup : (V ⊓ Uᗮ : Submodule ℝ H) ⊔ U = V := by
    refine le_antisymm (sup_le inf_le_left hUV) fun v hv ↦ ?_
    rcases U.exists_add_mem_mem_orthogonal v with ⟨u, hu, w, hw, hvw⟩
    have hwV : w ∈ V := by
      have : w = v - u := by rw [hvw]; abel
      rw [this]; exact V.sub_mem hv (hUV hu)
    rw [hvw, add_comm]
    exact Submodule.add_mem_sup ⟨hwV, hw⟩ hu
  have horth : ∀ x ∈ (V ⊓ Uᗮ : Submodule ℝ H), ∀ u ∈ U, ⟪x, u⟫_ℝ = 0 :=
    fun x hx u hu ↦ by rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hx.2 u hu
  rw [← finrank_sup_eq_add_of_orth_dp horth, hsup]

private theorem linearIndependent_of_inner_eq_dp {ι E F : Type*}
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

private theorem integral_unitIcc_half_shift_dp (f g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf : ∀ x : Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (x : ℝ) → f x = 0)
    (hg : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ (1 / 2 : ℝ) → g x = 0)
    (heq : ∀ (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) ≤ 1 / 2),
      f x = g ⟨(x : ℝ) + 1 / 2, by linarith [x.2.1], by linarith⟩) :
    ∫ x : Set.Icc (0 : ℝ) 1, f x ∂unitIccComapMeasure =
      ∫ x : Set.Icc (0 : ℝ) 1, g x ∂unitIccComapMeasure := by
  let f' : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then f ⟨t, ht⟩ else 0
  let g' : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then g ⟨t, ht⟩ else 0
  have hf'_cont : ContinuousOn f' (Set.Icc (0 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.2 (by
      have : (Set.Icc (0 : ℝ) 1).domRestrict f' = f := by
        funext x; simp only [Set.domRestrict_apply, f', x.2, ↓reduceDIte]
      rw [this]; exact f.continuous)
  have hg'_cont : ContinuousOn g' (Set.Icc (0 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.2 (by
      have : (Set.Icc (0 : ℝ) 1).domRestrict g' = g := by
        funext x; simp only [Set.domRestrict_apply, g', x.2, ↓reduceDIte]
      rw [this]; exact g.continuous)
  rw [integral_unitIccComapMeasure_eq_intervalIntegral (g' := f')
        (fun x ↦ by simp only [f', x.2, ↓reduceDIte]),
      integral_unitIccComapMeasure_eq_intervalIntegral (g' := g')
        (fun x ↦ by simp only [g', x.2, ↓reduceDIte])]
  have hf_int : ∫ t in (0 : ℝ)..1, f' t = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f' t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (1 : ℝ))
      ((hf'_cont.mono (by rw [Set.uIcc_of_le (by norm_num)]
                          exact Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable)
      ((hf'_cont.mono (by rw [Set.uIcc_of_le (by norm_num)]
                          exact Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable)]
    have h0 : ∫ t in (1 / 2 : ℝ)..1, f' t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have hIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
        simp only [f', hIcc, ↓reduceDIte]; exact hf ⟨t, hIcc⟩ ht.1]
      exact intervalIntegral.integral_zero
    rw [h0, add_zero]
  have hg_int : ∫ t in (0 : ℝ)..1, g' t = ∫ t in (1 / 2 : ℝ)..1, g' t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (1 : ℝ))
      ((hg'_cont.mono (by rw [Set.uIcc_of_le (by norm_num)]
                          exact Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable)
      ((hg'_cont.mono (by rw [Set.uIcc_of_le (by norm_num)]
                          exact Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable)]
    have h0 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g' t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have hIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
        simp only [g', hIcc, ↓reduceDIte]; exact hg ⟨t, hIcc⟩ ht.2]
      exact intervalIntegral.integral_zero
    rw [h0, zero_add]
  have hshift := intervalIntegral.integral_comp_mul_add g' one_ne_zero (1 / 2 : ℝ)
    (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
  simp only [one_mul, inv_one, smul_eq_mul, zero_add] at hshift
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hshift
  rw [hf_int, hg_int, ← hshift]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at ht
  have h1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have h2 : t + 1 / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [f', g', h1, h2, ↓reduceDIte]
  exact heq ⟨t, h1⟩ ht.2

private theorem finiteDimensional_of_le_span_range_dp {ι : Type*} [Finite ι]
    (G : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (W : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure))
    (hle : W ≤ Submodule.span ℝ (Set.range fun i ↦ (G i).toLp 2 unitIccComapMeasure ℝ)) :
    FiniteDimensional ℝ W := by
  have : FiniteDimensional ℝ
      (Submodule.span ℝ (Set.range fun i ↦ (G i).toLp 2 unitIccComapMeasure ℝ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le hle

private def orthoBasisFromSpan {ι : Type*} [Fintype ι] (G : ι → C(Set.Icc (0 : ℝ) 1, ℝ))
    (W : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure))
    (hle : W ≤ Submodule.span ℝ (Set.range fun i ↦ (G i).toLp 2 unitIccComapMeasure ℝ))
    {d : ℕ} (hfr : Module.finrank ℝ W = d) (k : Fin d) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  let _ : FiniteDimensional ℝ W := finiteDimensional_of_le_span_range_dp G W hle
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hfr)
  let c : ι → ℝ := ((Submodule.mem_span_range_iff_exists_fun ℝ).1 (hle (b k).2)).choose
  ∑ i : ι, c i • G i

private theorem orthoBasisFromSpan_toLp {ι : Type*} [Fintype ι] (G : ι → C(Set.Icc (0 : ℝ) 1, ℝ))
    (W : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure))
    (hle : W ≤ Submodule.span ℝ (Set.range fun i ↦ (G i).toLp 2 unitIccComapMeasure ℝ))
    {d : ℕ} (hfr : Module.finrank ℝ W = d) (k : Fin d) :
    let _ : FiniteDimensional ℝ W := finiteDimensional_of_le_span_range_dp G W hle
    (orthoBasisFromSpan G W hle hfr k).toLp 2 unitIccComapMeasure ℝ =
      (((stdOrthonormalBasis ℝ W).reindex (finCongr hfr) k : W) :
        Lp ℝ 2 unitIccComapMeasure) := by
  let _ : FiniteDimensional ℝ W := finiteDimensional_of_le_span_range_dp G W hle
  unfold orthoBasisFromSpan; simp only [map_sum, map_smul]
  exact ((Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hle (((stdOrthonormalBasis ℝ W).reindex (finCongr hfr)) k).2)).choose_spec

private theorem orthonormal_orthoBasisFromSpan {ι : Type*} [Fintype ι]
    (G : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (W : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure))
    (hle : W ≤ Submodule.span ℝ (Set.range fun i ↦ (G i).toLp 2 unitIccComapMeasure ℝ))
    {d : ℕ} (hfr : Module.finrank ℝ W = d) :
    Orthonormal ℝ (fun k : Fin d ↦
      (orthoBasisFromSpan G W hle hfr k).toLp 2 unitIccComapMeasure ℝ) := by
  let _ : FiniteDimensional ℝ W := finiteDimensional_of_le_span_range_dp G W hle
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hfr)
  have hto := fun k ↦ orthoBasisFromSpan_toLp G W hle hfr k
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only; rw [hto k]; exact b.orthonormal.1 k
  · dsimp only; rw [hto i, hto j]; exact b.orthonormal.2 hij

private theorem orthoBasisFromSpan_mem {ι : Type*} [Fintype ι]
    (G : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (W : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure))
    (hle : W ≤ Submodule.span ℝ (Set.range fun i ↦ (G i).toLp 2 unitIccComapMeasure ℝ))
    {d : ℕ} (hfr : Module.finrank ℝ W = d) (k : Fin d) :
    (orthoBasisFromSpan G W hle hfr k).toLp 2 unitIccComapMeasure ℝ ∈ W := by
  let _ : FiniteDimensional ℝ W := finiteDimensional_of_le_span_range_dp G W hle
  rw [orthoBasisFromSpan_toLp G W hle hfr k]
  exact (((stdOrthonormalBasis ℝ W).reindex (finCongr hfr)) k).2

private theorem orthoBasisFromSpan_exists_contDiff_ext {m : ℕ} {ι : Type*} [Fintype ι]
    (G : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (W : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure))
    (hle : W ≤ Submodule.span ℝ (Set.range fun i ↦ (G i).toLp 2 unitIccComapMeasure ℝ))
    {d : ℕ} (hfr : Module.finrank ℝ W = d) (Z : Set ℝ)
    (hext : ∀ i : ι, ∃ g : ℝ → ℝ, ContDiff ℝ m g ∧
      (∀ x : Set.Icc (0 : ℝ) 1, g x = G i x) ∧ (∀ x ∈ Z, g x = 0))
    (k : Fin d) :
    ∃ g : ℝ → ℝ, ContDiff ℝ m g ∧
      (∀ x : Set.Icc (0 : ℝ) 1, g x = orthoBasisFromSpan G W hle hfr k x) ∧
      (∀ x ∈ Z, g x = 0) := by
  choose gExt hg_cd hg_eq hg_zero using hext
  let _ : FiniteDimensional ℝ W := finiteDimensional_of_le_span_range_dp G W hle
  let c : ι → ℝ := ((Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hle (((stdOrthonormalBasis ℝ W).reindex (finCongr hfr)) k).2)).choose
  refine ⟨fun x ↦ ∑ i : ι, c i * gExt i x,
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hg_cd i), fun x ↦ ?_,
    fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ by rw [hg_zero i x hx, mul_zero]⟩
  simp only [orthoBasisFromSpan, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hg_eq i x]

namespace OrthogonalSplineSeed

variable {m : ℕ} (S : OrthogonalSplineSeed m)

private theorem four_le_two_pow_K : 4 ≤ 2 ^ S.refinementExp :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ S.refinementExp := Nat.pow_le_pow_right (by norm_num) S.two_le_refinementExp

private theorem dyadicStep_one : S.dyadicStep 1 = (2 : ℝ) ^ (-(S.refinementExp : ℤ)) := by
  simp [dyadicStep_def]

private theorem two_pow_K_mul_step_one : (2 : ℝ) ^ S.refinementExp * S.dyadicStep 1 = 1 := by
  rw [S.dyadicStep_one]; exact two_pow_mul_zpow_neg_dp S.refinementExp

private theorem inv_step_one : (S.dyadicStep 1)⁻¹ = (2 : ℝ) ^ S.refinementExp := by
  rw [S.dyadicStep_one, zpow_neg, zpow_natCast, inv_inv]

private theorem halfM_spec : 2 * 2 ^ (S.refinementExp - 1) = 2 ^ S.refinementExp := by
  have hK := S.two_le_refinementExp
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]

private theorem halfM_mul_step_one :
    ((2 ^ (S.refinementExp - 1) : ℕ) : ℝ) * S.dyadicStep 1 = 1 / 2 := by
  have h : (2 : ℝ) * (((2 ^ (S.refinementExp - 1) : ℕ) : ℝ) * S.dyadicStep 1) = 1 := by
    rw [← mul_assoc, show (2 : ℝ) * ((2 ^ (S.refinementExp - 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ S.refinementExp by exact_mod_cast S.halfM_spec, S.two_pow_K_mul_step_one]
  linarith

/-! ### 1. Left and Right Boundary Detail Prototypes -/

private def leftAmbientGen : Fin (m + 1) ⊕ Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)
  | Sum.inl r => S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r
  | Sum.inr r => S.leftResSpline r

private theorem leftAmbient_le_span :
    (S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩ ⊔ S.leftResSubmodule) ⊓ S.leftEdgeSubmoduleᗮ ≤
      Submodule.span ℝ (Set.range fun i ↦
        (S.leftAmbientGen i).toLp 2 unitIccComapMeasure ℝ) := by
  refine inf_le_left.trans (sup_le ?_ ?_)
  · rw [knotSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl r, rfl⟩
  · rw [leftResSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr r, rfl⟩

private theorem finrank_leftDetailSubmodule :
    Module.finrank ℝ ((S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩ ⊔ S.leftResSubmodule) ⊓
      S.leftEdgeSubmoduleᗮ : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure)) = m + 1 := by
  have : FiniteDimensional ℝ (S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩) := by
    rw [knotSubmodule_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : FiniteDimensional ℝ S.leftResSubmodule := by
    rw [leftResSubmodule_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hsum := finrank_inf_orthogonal_dp S.leftEdgeSubmodule_le_fineKnot_sup_leftRes
  have horth : ∀ u ∈ S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩,
      ∀ v ∈ S.leftResSubmodule, ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦ by
    rw [real_inner_comm]
    exact S.cellFineSubmodule_orth_leftFineKnot v (S.leftResSubmodule_le_cellFineSubmodule hv) u hu
  rw [finrank_sup_eq_add_of_orth_dp horth, S.finrank_knotSubmodule, S.finrank_leftResSubmodule,
    S.finrank_leftEdgeSubmodule] at hsum
  omega

/-- The `m + 1` orthonormal left-boundary detail prototypes on `[0, 1]`, supported in `[0, 1/2]`
and orthogonal to `S.leftEdgeSubmodule`, `S.bubbleSubmodule`, and `S.rightEdgeSubmodule`. -/
def protoLeft (i : Fin (m + 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  orthoBasisFromSpan S.leftAmbientGen
    ((S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩ ⊔ S.leftResSubmodule) ⊓ S.leftEdgeSubmoduleᗮ)
    S.leftAmbient_le_span S.finrank_leftDetailSubmodule i

/-- Every left-boundary detail prototype admits a global `C^m` extension vanishing on `[1/2, ∞)`. -/
theorem protoLeft_exists_contDiff_ext (i : Fin (m + 1)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ m g ∧
      (∀ x : Set.Icc (0 : ℝ) 1, g x = S.protoLeft i x) ∧
      (∀ x : ℝ, (1 / 2 : ℝ) ≤ x → g x = 0) := by
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp := by exact_mod_cast S.four_le_two_pow_K
  unfold protoLeft
  simpa only [Set.mem_Ici] using orthoBasisFromSpan_exists_contDiff_ext S.leftAmbientGen
    ((S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩ ⊔ S.leftResSubmodule) ⊓ S.leftEdgeSubmoduleᗮ)
    S.leftAmbient_le_span S.finrank_leftDetailSubmodule (Set.Ici (1 / 2 : ℝ))
    (fun j ↦ match j with
      | Sum.inl r =>
          ⟨fun x ↦ ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) *
              dyadicHermiteSpline m S.refinementExp (S.leftJets r)
                ((2 : ℝ) ^ S.refinementExp * x),
           contDiff_const.mul ((contDiff_dyadicHermiteSpline m S.refinementExp
              (S.leftJets r)).comp (contDiff_const.mul contDiff_id)),
           fun x ↦ by
             simp only [leftAmbientGen, S.knotSpline_zero]
             by_cases hmem : (x : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep 1)
                 ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep 1)
             · rw [S.cellDilate_apply_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ x hmem,
                 S.leftSpline_apply]
               congr 2; dsimp only
               rw [Nat.cast_zero, zero_mul, sub_zero, div_eq_mul_inv, S.inv_step_one, mul_comm]
             · rw [S.cellDilate_apply_of_not_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ x hmem]
               have hgt : S.dyadicStep 1 < (x : ℝ) := by
                 rw [Set.mem_Icc, Nat.cast_zero, zero_mul, zero_add, one_mul] at hmem
                 exact lt_of_not_ge fun h ↦ hmem ⟨x.2.1, h⟩
               have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp * (x : ℝ) := by
                 have := mul_le_mul_of_nonneg_left hgt.le
                   (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp)
                 rw [S.two_pow_K_mul_step_one] at this; exact this
               rw [S.leftSpline_eq_zero_of_half_le r (by linarith), mul_zero],
           fun x hx ↦ by
             dsimp only
             rw [S.leftSpline_eq_zero_of_half_le r (by nlinarith [Set.mem_Ici.1 hx]), mul_zero]⟩
      | Sum.inr r =>
          ⟨S.leftResFun r, S.contDiff_leftResFun r, fun x ↦ (S.leftResSpline_apply r x).symm,
           fun x hx ↦ S.leftResFun_eq_zero_of_half_le r hx⟩) i

/-- Every left-boundary detail prototype vanishes on `[1 / 2, 1]`. -/
theorem protoLeft_apply_of_half_le (i : Fin (m + 1)) {x : Set.Icc (0 : ℝ) 1}
    (hx : (1 / 2 : ℝ) ≤ (x : ℝ)) : S.protoLeft i x = 0 := by
  rcases S.protoLeft_exists_contDiff_ext i with ⟨g, _, hgx, hg0⟩
  rw [← hgx x]; exact hg0 x hx

/-- Orthonormality of `S.protoLeft` in `L^2([0, 1])`. -/
theorem orthonormal_protoLeft :
    Orthonormal ℝ (fun i : Fin (m + 1) ↦ (S.protoLeft i).toLp 2 unitIccComapMeasure ℝ) :=
  orthonormal_orthoBasisFromSpan S.leftAmbientGen _ S.leftAmbient_le_span
    S.finrank_leftDetailSubmodule

/-- Every left-boundary detail prototype lies in `S.knotSubmodule 1 0 ⊔ S.leftResSubmodule`. -/
theorem protoLeft_mem_leftAmbient (i : Fin (m + 1)) :
    (S.protoLeft i).toLp 2 unitIccComapMeasure ℝ ∈
      S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩ ⊔ S.leftResSubmodule :=
  (orthoBasisFromSpan_mem S.leftAmbientGen _ S.leftAmbient_le_span
    S.finrank_leftDetailSubmodule i).1

/-- Every left-boundary detail prototype is orthogonal to `S.leftEdgeSubmodule`. -/
theorem protoLeft_orth_leftEdge (i : Fin (m + 1)) :
    ∀ v ∈ S.leftEdgeSubmodule,
      ⟪(S.protoLeft i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := fun v hv ↦ by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1
    (orthoBasisFromSpan_mem S.leftAmbientGen _ S.leftAmbient_le_span
      S.finrank_leftDetailSubmodule i).2 v hv

/-- Every left-boundary detail prototype is orthogonal to `S.bubbleSubmodule`. -/
theorem protoLeft_orth_bubble (i : Fin (m + 1)) :
    ∀ v ∈ S.bubbleSubmodule,
      ⟪(S.protoLeft i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := fun v hv ↦
  orth_sup_left_dp
    (fun u hu w hw ↦ by
      rw [real_inner_comm]
      exact S.cellFineSubmodule_orth_leftFineKnot w
        (S.bubbleSubmodule_le_cellFineSubmodule hw) u hu)
    S.leftResSubmodule_orth_bubbleSubmodule _ (S.protoLeft_mem_leftAmbient i) v hv

/-- Every left-boundary detail prototype is orthogonal to `S.rightEdgeSubmodule`. -/
theorem protoLeft_orth_rightEdge (i : Fin (m + 1)) :
    ∀ v ∈ S.rightEdgeSubmodule,
      ⟪(S.protoLeft i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
  intro v hv; rw [S.rightEdgeSubmodule_def] at hv
  refine Submodule.span_induction (p := fun w _ ↦
      ⟪(S.protoLeft i).toLp 2 unitIccComapMeasure ℝ, w⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
  rintro _ ⟨r, rfl⟩; dsimp only
  refine inner_toLp_eq_zero_of_mul_eq_zero_dp fun x ↦ ?_
  rcases le_total (x : ℝ) (1 / 2 : ℝ) with hx | hx
  · rw [S.rightSpline_apply_eq_zero_of_le_half r hx, mul_zero]
  · rw [S.protoLeft_apply_of_half_le i hx, zero_mul]

/-- The `m + 1` orthonormal right-boundary detail prototypes defined by reflecting `S.protoLeft`. -/
def protoRight (i : Fin (m + 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  reflectUnitIccC (S.protoLeft i)

/-- Definitional unfolding of `protoRight`. -/
theorem protoRight_def (i : Fin (m + 1)) :
    S.protoRight i = reflectUnitIccC (S.protoLeft i) := by rfl

/-- Every right-boundary detail prototype admits a global `C^m` extension vanishing on
`(-∞, 1/2]`. -/
theorem protoRight_exists_contDiff_ext (i : Fin (m + 1)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ m g ∧
      (∀ x : Set.Icc (0 : ℝ) 1, g x = S.protoRight i x) ∧
      (∀ x : ℝ, x ≤ (1 / 2 : ℝ) → g x = 0) := by
  rcases S.protoLeft_exists_contDiff_ext i with ⟨g, hcd, heq, h0⟩
  refine ⟨fun x ↦ g (1 - x), hcd.comp (contDiff_const.sub contDiff_id), fun x ↦ ?_,
    fun x hx ↦ h0 (1 - x) (by linarith)⟩
  rw [protoRight_def, reflectUnitIccC_apply, ← heq]

/-- Every right-boundary detail prototype vanishes on `[0, 1 / 2]`. -/
theorem protoRight_apply_of_le_half (i : Fin (m + 1)) {x : Set.Icc (0 : ℝ) 1}
    (hx : (x : ℝ) ≤ (1 / 2 : ℝ)) : S.protoRight i x = 0 := by
  rcases S.protoRight_exists_contDiff_ext i with ⟨g, _, hgx, hg0⟩
  rw [← hgx x]; exact hg0 x hx

/-- Orthonormality of `S.protoRight` in `L^2([0, 1])`. -/
theorem orthonormal_protoRight :
    Orthonormal ℝ (fun i : Fin (m + 1) ↦ (S.protoRight i).toLp 2 unitIccComapMeasure ℝ) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only; rw [protoRight_def, ← reflectUnitIccL2_toLp, reflectUnitIccL2.norm_map]
    exact S.orthonormal_protoLeft.1 i
  · dsimp only; rw [protoRight_def, protoRight_def, inner_reflectUnitIccC]
    exact S.orthonormal_protoLeft.2 hij

/-- Every right-boundary detail prototype lies in
`S.knotSubmodule 1 (2^K) ⊔ S.rightResSubmodule`. -/
theorem protoRight_mem_rightAmbient (i : Fin (m + 1)) :
    (S.protoRight i).toLp 2 unitIccComapMeasure ℝ ∈
      S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ ⊔ S.rightResSubmodule := by
  rw [protoRight_def, ← reflectUnitIccL2_toLp, ← S.reflectUnitIccL2_map_leftFineKnot,
    ← S.reflectUnitIccL2_map_leftRes, ← Submodule.map_sup]
  exact ⟨_, S.protoLeft_mem_leftAmbient i, rfl⟩

/-- Every right-boundary detail prototype is orthogonal to `S.rightEdgeSubmodule`. -/
theorem protoRight_orth_rightEdge (i : Fin (m + 1)) :
    ∀ v ∈ S.rightEdgeSubmodule,
      ⟪(S.protoRight i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
  intro v hv; rw [← S.reflectUnitIccL2_map_leftEdge] at hv
  rcases hv with ⟨v₀, hv₀, rfl⟩
  rw [protoRight_def, ← reflectUnitIccL2_toLp]
  change ⟪reflectUnitIccL2 _, reflectUnitIccL2 v₀⟫_ℝ = 0
  rw [reflectUnitIccL2.inner_map_map]; exact S.protoLeft_orth_leftEdge i v₀ hv₀

/-- Every right-boundary detail prototype is orthogonal to `S.bubbleSubmodule`. -/
theorem protoRight_orth_bubble (i : Fin (m + 1)) :
    ∀ v ∈ S.bubbleSubmodule,
      ⟪(S.protoRight i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
  intro v hv
  have hv_ref := S.reflectUnitIccL2_mem_bubbleSubmodule hv
  have hv_inv : reflectUnitIccL2 (reflectUnitIccL2 v) = v := by
    rcases S.mem_bubbleSubmodule_exists_jets hv with ⟨jets, ⟨_, _, rfl, _, _⟩, _⟩
    rw [dyadicHermiteToLp_apply, reflectUnitIccL2_toLp, reflectUnitIccL2_toLp,
      reflectUnitIccC_reflectUnitIccC]
  rw [protoRight_def, ← reflectUnitIccL2_toLp, ← hv_inv, reflectUnitIccL2.inner_map_map]
  exact S.protoLeft_orth_bubble i _ hv_ref

/-- Every right-boundary detail prototype is orthogonal to `S.leftEdgeSubmodule`. -/
theorem protoRight_orth_leftEdge (i : Fin (m + 1)) :
    ∀ v ∈ S.leftEdgeSubmodule,
      ⟪(S.protoRight i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
  intro v hv; rw [S.leftEdgeSubmodule_def] at hv
  refine Submodule.span_induction (p := fun w _ ↦
      ⟪(S.protoRight i).toLp 2 unitIccComapMeasure ℝ, w⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
  rintro _ ⟨r, rfl⟩; dsimp only
  refine inner_toLp_eq_zero_of_mul_eq_zero_dp fun x ↦ ?_
  rcases le_total (x : ℝ) (1 / 2 : ℝ) with hx | hx
  · rw [S.protoRight_apply_of_le_half i hx, zero_mul]
  · rw [S.leftSpline_apply_eq_zero_of_half_le r hx, mul_zero]

/-- Left and right boundary detail prototypes are mutually orthogonal. -/
theorem protoLeft_orth_protoRight (i j : Fin (m + 1)) :
    ⟪(S.protoLeft i).toLp 2 unitIccComapMeasure ℝ,
      (S.protoRight j).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 :=
  inner_toLp_eq_zero_of_mul_eq_zero_dp fun x ↦ by
    rcases le_total (x : ℝ) (1 / 2 : ℝ) with hx | hx
    · rw [S.protoRight_apply_of_le_half j hx, mul_zero]
    · rw [S.protoLeft_apply_of_half_le i hx, zero_mul]

/-! ### 2. Interior-Knot Midpoint Detail Prototypes -/

/-- Shifted right-edge residual supported on `[0, 1 / 2]`. -/
def midLeftHalfResSpline (r : Fin (m + 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (-1 : ℝ) ^ r.1 * S.leftResFun r (1 / 2 - (x : ℝ)),
    continuous_const.mul ((S.contDiff_leftResFun r).continuous.comp
      (continuous_const.sub continuous_subtype_val))⟩

/-- Pointwise evaluation of `S.midLeftHalfResSpline r`. -/
@[simp]
theorem midLeftHalfResSpline_apply (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1) :
    S.midLeftHalfResSpline r x = (-1 : ℝ) ^ r.1 * S.leftResFun r (1 / 2 - (x : ℝ)) := by rfl

/-- Shifted left-edge residual supported on `[1 / 2, 1]`. -/
def midRightHalfResSpline (r : Fin (m + 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ S.leftResFun r ((x : ℝ) - 1 / 2),
    (S.contDiff_leftResFun r).continuous.comp (continuous_subtype_val.sub continuous_const)⟩

/-- Pointwise evaluation of `S.midRightHalfResSpline r`. -/
@[simp]
theorem midRightHalfResSpline_apply (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1) :
    S.midRightHalfResSpline r x = S.leftResFun r ((x : ℝ) - 1 / 2) := by rfl

/-- The `3 * (m + 1)`-dimensional ambient subspace for interior-knot detail prototypes. -/
def midAmbientSubmodule : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
      (S.midLeftHalfResSpline r).toLp 2 unitIccComapMeasure ℝ) ⊔
    S.knotSubmodule 1 ⟨2 ^ (S.refinementExp - 1), by
      have := S.two_le_refinementExp; have := S.halfM_spec; rw [mul_one]; omega⟩ ⊔
    Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
      (S.midRightHalfResSpline r).toLp 2 unitIccComapMeasure ℝ)

/-- Definitional unfolding of `midAmbientSubmodule`. -/
theorem midAmbientSubmodule_def :
    S.midAmbientSubmodule =
      Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
          (S.midLeftHalfResSpline r).toLp 2 unitIccComapMeasure ℝ) ⊔
        S.knotSubmodule 1 ⟨2 ^ (S.refinementExp - 1), by
          have := S.two_le_refinementExp; have := S.halfM_spec; rw [mul_one]; omega⟩ ⊔
        Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
          (S.midRightHalfResSpline r).toLp 2 unitIccComapMeasure ℝ) := by rfl

private theorem midFineKnot_on_left_half (s : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ≤ 1 / 2) :
    S.knotSpline 1 ⟨2 ^ (S.refinementExp - 1), by
        have := S.two_le_refinementExp; have := S.halfM_spec; rw [mul_one]; omega⟩ s x =
      S.knotSpline 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ s
        ⟨(x : ℝ) + 1 / 2, by linarith [x.2.1], by linarith⟩ := by
  let halfM : ℕ := 2 ^ (S.refinementExp - 1)
  have hK := S.two_le_refinementExp; have hhalf := S.halfM_spec
  have h1 : 1 ≤ halfM := Nat.one_le_pow _ 2 (by norm_num)
  have h2 : halfM < 2 ^ (S.refinementExp * 1) := by rw [mul_one]; omega
  rw [S.knotSpline_mid 1 _ h1 h2 s, S.knotSpline_last 1 s]
  let km : Fin (2 ^ (S.refinementExp * 1)) :=
    ⟨2 ^ (S.refinementExp * 1) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
  have hhalf_step : (halfM : ℝ) * S.dyadicStep 1 = 1 / 2 := S.halfM_mul_step_one
  have hkm_cast : (km.1 : ℝ) * S.dyadicStep 1 = 1 - S.dyadicStep 1 := by
    dsimp only [km]; rw [mul_one, Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, sub_mul, S.two_pow_K_mul_step_one, one_mul]
  have hkm1_cast : ((km.1 : ℝ) + 1) * S.dyadicStep 1 = 1 := by rw [add_mul, one_mul, hkm_cast]; ring
  by_cases hmem : (x : ℝ) ∈ Set.Icc (((halfM : ℝ) - 1 / 2) * S.dyadicStep 1)
      (((halfM : ℝ) + 1 / 2) * S.dyadicStep 1)
  · have hmemR : (x : ℝ) + 1 / 2 ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep 1)
        (((km.1 : ℝ) + 1) * S.dyadicStep 1) := by
      rw [Set.mem_Icc, hkm_cast, hkm1_cast]
      rw [Set.mem_Icc, sub_mul, hhalf_step] at hmem
      exact ⟨by linarith [hmem.1, S.dyadicStep_pos 1], by linarith⟩
    rw [S.midKnotDilate_apply_mem 1 halfM h1 h2 _ _ _ x hmem,
      S.cellDilate_apply_mem 1 km _ _ _ _ hmemR, midKnotSpline_apply, midKnotFun_def,
      S.rightSpline_apply]
    have hle_half : ((x : ℝ) - ((halfM : ℝ) - 1 / 2) * S.dyadicStep 1) / S.dyadicStep 1 ≤
      1 / 2 := by
      rw [div_le_iff₀ (S.dyadicStep_pos 1), sub_mul, hhalf_step]; linarith
    simp only [hle_half, ↓reduceIte]; congr 2
    rw [hkm_cast, sub_mul, hhalf_step]
    field_simp [(S.dyadicStep_pos 1).ne']; ring
  · rw [S.midKnotDilate_apply_of_not_mem 1 halfM h1 h2 _ _ _ x hmem]
    by_cases hmemR : (x : ℝ) + 1 / 2 ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep 1)
        (((km.1 : ℝ) + 1) * S.dyadicStep 1)
    · rw [S.cellDilate_apply_mem 1 km _ _ _ _ hmemR]
      have hlt : (x : ℝ) < ((halfM : ℝ) - 1 / 2) * S.dyadicStep 1 := by
        by_contra hge; push Not at hge
        exact hmem ⟨hge, by rw [add_mul, hhalf_step]; linarith [S.dyadicStep_pos 1]⟩
      rw [S.rightSpline_apply_eq_zero_of_le_half s ((div_le_iff₀ (S.dyadicStep_pos 1)).2 (by
        rw [hkm_cast]; rw [sub_mul, hhalf_step] at hlt; linarith)), mul_zero]
    · rw [S.cellDilate_apply_of_not_mem 1 km _ _ _ _ hmemR]

private theorem midFineKnot_on_right_half (s : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1)
    (hx : (1 / 2 : ℝ) ≤ (x : ℝ)) :
    S.knotSpline 1 ⟨2 ^ (S.refinementExp - 1), by
        have := S.two_le_refinementExp; have := S.halfM_spec; rw [mul_one]; omega⟩ s x =
      S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ s
        ⟨(x : ℝ) - 1 / 2, by linarith, by linarith [x.2.2]⟩ := by
  let halfM : ℕ := 2 ^ (S.refinementExp - 1)
  have hK := S.two_le_refinementExp; have hhalf := S.halfM_spec
  have h1 : 1 ≤ halfM := Nat.one_le_pow _ 2 (by norm_num)
  have h2 : halfM < 2 ^ (S.refinementExp * 1) := by rw [mul_one]; omega
  rw [S.knotSpline_mid 1 _ h1 h2 s, S.knotSpline_zero 1 s]
  have hhalf_step : (halfM : ℝ) * S.dyadicStep 1 = 1 / 2 := S.halfM_mul_step_one
  by_cases hmem : (x : ℝ) ∈ Set.Icc (((halfM : ℝ) - 1 / 2) * S.dyadicStep 1)
      (((halfM : ℝ) + 1 / 2) * S.dyadicStep 1)
  · have hmemL : (x : ℝ) - 1 / 2 ∈ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep 1)
        ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep 1) := by
      rw [Set.mem_Icc, add_mul, hhalf_step] at hmem
      simp only [Set.mem_Icc, Nat.cast_zero, zero_mul, zero_add, one_mul]
      exact ⟨by linarith, by linarith [hmem.2, S.dyadicStep_pos 1]⟩
    rw [S.midKnotDilate_apply_mem 1 halfM h1 h2 _ _ _ x hmem,
      S.cellDilate_apply_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ _ hmemL, midKnotSpline_apply,
      S.midKnotFun_eq_leftSpline_of_half_le s ((le_div_iff₀ (S.dyadicStep_pos 1)).2 (by
        rw [sub_mul, hhalf_step]; linarith)), S.leftSpline_apply]
    congr 2; dsimp only; rw [Nat.cast_zero, zero_mul, sub_zero, sub_mul, hhalf_step]
    field_simp [(S.dyadicStep_pos 1).ne']; ring
  · rw [S.midKnotDilate_apply_of_not_mem 1 halfM h1 h2 _ _ _ x hmem]
    by_cases hmemL : (x : ℝ) - 1 / 2 ∈ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep 1)
        ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep 1)
    · rw [S.cellDilate_apply_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ _ hmemL]
      have hgt : ((halfM : ℝ) + 1 / 2) * S.dyadicStep 1 < (x : ℝ) := by
        by_contra hle; push Not at hle
        exact hmem ⟨by rw [sub_mul, hhalf_step]; linarith [S.dyadicStep_pos 1], hle⟩
      rw [S.leftSpline_apply_eq_zero_of_half_le s ((le_div_iff₀ (S.dyadicStep_pos 1)).2 (by
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        rw [add_mul, hhalf_step] at hgt; linarith)), mul_zero]
    · rw [S.cellDilate_apply_of_not_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ _ hmemL]

private theorem midKnotSpline_eq_sum_midAmbient (r : Fin (m + 1)) :
    S.midKnotSpline r = S.midLeftHalfResSpline r +
      (((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ)) *
        (((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2))⁻¹) •
        S.knotSpline 1 ⟨2 ^ (S.refinementExp - 1), by
          have := S.two_le_refinementExp; have := S.halfM_spec; rw [mul_one]; omega⟩ r +
      S.midRightHalfResSpline r := by
  ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    midKnotSpline_apply, midLeftHalfResSpline_apply, midRightHalfResSpline_apply]
  rcases le_total (x : ℝ) (1 / 2 : ℝ) with hx | hx
  · rw [S.midFineKnot_on_left_half r x hx,
      S.leftResFun_eq_zero_of_le_zero r (x := (x : ℝ) - 1 / 2) (by linarith), add_zero]
    have hR := congrArg (fun F : C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      F ⟨(x : ℝ) + 1 / 2, by linarith [x.2.1], by linarith⟩) (S.rightResSpline_eq_sub_knotSpline r)
    simp only [rightResSpline_apply, ContinuousMap.sub_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, S.rightSpline_apply,
      show (1 : ℝ) - ((x : ℝ) + 1 / 2) = 1 / 2 - (x : ℝ) by ring] at hR
    rw [midKnotFun_def]; simp only [hx, ↓reduceIte]; linarith
  · rw [S.midFineKnot_on_right_half r x hx,
      S.leftResFun_eq_zero_of_le_zero r (x := 1 / 2 - (x : ℝ)) (by linarith), mul_zero, zero_add]
    have hL := congrArg (fun F : C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      F ⟨(x : ℝ) - 1 / 2, by linarith, by linarith [x.2.2]⟩) (S.leftResSpline_eq_sub_knotSpline r)
    simp only [leftResSpline_apply, ContinuousMap.sub_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, S.leftSpline_apply] at hL
    rw [S.midKnotFun_eq_leftSpline_of_half_le r hx]; linarith

private theorem finrank_midAmbientSubmodule :
    Module.finrank ℝ S.midAmbientSubmodule = 3 * (m + 1) := by
  let halfK : Fin (2 ^ (S.refinementExp * 1) + 1) := ⟨2 ^ (S.refinementExp - 1), by
    have := S.two_le_refinementExp; have := S.halfM_spec; rw [mul_one]; omega⟩
  let U1 := Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
    (S.midLeftHalfResSpline r).toLp 2 unitIccComapMeasure ℝ)
  let U2 := S.knotSubmodule 1 halfK
  let U3 := Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
    (S.midRightHalfResSpline r).toLp 2 unitIccComapMeasure ℝ)
  have h1_in : ∀ r s : Fin (m + 1),
      ⟪(S.midLeftHalfResSpline r).toLp 2 unitIccComapMeasure ℝ,
        (S.midLeftHalfResSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
        ⟪(S.rightResSpline r).toLp 2 unitIccComapMeasure ℝ,
          (S.rightResSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ := fun r s ↦ by
    rw [inner_toLp_unitIccComapMeasure, inner_toLp_unitIccComapMeasure]
    exact integral_unitIcc_half_shift_dp (S.midLeftHalfResSpline r * S.midLeftHalfResSpline s)
      (S.rightResSpline r * S.rightResSpline s)
      (fun x hx ↦ by
        rw [ContinuousMap.mul_apply, midLeftHalfResSpline_apply,
          S.leftResFun_eq_zero_of_le_zero r (by linarith), mul_zero, zero_mul])
      (fun x hx ↦ by
        rw [ContinuousMap.mul_apply, rightResSpline_apply,
          S.leftResFun_eq_zero_of_half_le r (by linarith), mul_zero, zero_mul])
      (fun x _ ↦ by
        simp only [ContinuousMap.mul_apply, midLeftHalfResSpline_apply, rightResSpline_apply,
          show (1 : ℝ) - ((x : ℝ) + 1 / 2) = 1 / 2 - (x : ℝ) by ring])
  have h3_in : ∀ r s : Fin (m + 1),
      ⟪(S.midRightHalfResSpline r).toLp 2 unitIccComapMeasure ℝ,
        (S.midRightHalfResSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
        ⟪(S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ,
          (S.leftResSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ := fun r s ↦ by
    rw [inner_toLp_unitIccComapMeasure, inner_toLp_unitIccComapMeasure]
    exact (integral_unitIcc_half_shift_dp (S.leftResSpline r * S.leftResSpline s)
      (S.midRightHalfResSpline r * S.midRightHalfResSpline s)
      (fun x hx ↦ by
        rw [ContinuousMap.mul_apply, leftResSpline_apply,
          S.leftResFun_eq_zero_of_half_le r hx, zero_mul])
      (fun x hx ↦ by
        rw [ContinuousMap.mul_apply, midRightHalfResSpline_apply,
          S.leftResFun_eq_zero_of_le_zero r (by linarith), zero_mul])
      (fun x _ ↦ by
        simp only [ContinuousMap.mul_apply, leftResSpline_apply, midRightHalfResSpline_apply,
          show ((x : ℝ) + 1 / 2) - 1 / 2 = (x : ℝ) by ring])).symm
  have hfr1 : Module.finrank ℝ U1 = m + 1 := by
    rw [finrank_span_eq_card
      (linearIndependent_of_inner_eq_dp S.linearIndependent_rightResSpline_toLp h1_in),
      Fintype.card_fin]
  have hfr2 : Module.finrank ℝ U2 = m + 1 := S.finrank_knotSubmodule 1 halfK
  have hfr3 : Module.finrank ℝ U3 = m + 1 := by
    rw [finrank_span_eq_card
      (linearIndependent_of_inner_eq_dp S.linearIndependent_leftResSpline_toLp h3_in),
      Fintype.card_fin]
  have : FiniteDimensional ℝ U1 := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : FiniteDimensional ℝ U2 := by
    have hfd := FiniteDimensional.span_of_finite ℝ (Set.finite_range fun r : Fin (m + 1) ↦
      (S.knotSpline 1 halfK r).toLp 2 unitIccComapMeasure ℝ)
    rwa [← S.knotSubmodule_def 1 halfK] at hfd
  have : FiniteDimensional ℝ U3 := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have h12 : ∀ u ∈ U1, ∀ v ∈ U2, ⟪u, v⟫_ℝ = 0 := by
    dsimp only [U1, U2]; rw [knotSubmodule_def]
    refine span_orth_of_gen_dp fun r s ↦ ?_
    rw [inner_toLp_unitIccComapMeasure]
    change ∫ x : Set.Icc (0 : ℝ) 1,
      (S.midLeftHalfResSpline r * S.knotSpline 1 halfK s) x ∂unitIccComapMeasure = 0
    rw [integral_unitIcc_half_shift_dp
      (S.midLeftHalfResSpline r * S.knotSpline 1 halfK s)
      (S.rightResSpline r * S.knotSpline 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ s)
      (fun x hx ↦ by
        rw [ContinuousMap.mul_apply, midLeftHalfResSpline_apply,
          S.leftResFun_eq_zero_of_le_zero r (by linarith), mul_zero, zero_mul])
      (fun x hx ↦ by
        rw [ContinuousMap.mul_apply, rightResSpline_apply,
          S.leftResFun_eq_zero_of_half_le r (by linarith), mul_zero, zero_mul])
      (fun x hx ↦ by
        rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, midLeftHalfResSpline_apply,
          rightResSpline_apply, S.midFineKnot_on_left_half s x hx]
        exact congrArg (· * _)
          (congrArg ((-1 : ℝ) ^ r.1 * ·) (congrArg (S.leftResFun r) (by dsimp only; ring))))]
    change ∫ x : Set.Icc (0 : ℝ) 1, S.rightResSpline r x *
      S.knotSpline 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ s x ∂unitIccComapMeasure = 0
    rw [← inner_toLp_unitIccComapMeasure]
    exact S.cellFineSubmodule_orth_rightFineKnot _
      (S.rightResSubmodule_le_cellFineSubmodule (by
        rw [rightResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)) _
      (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨s, rfl⟩)
  have h13 : ∀ u ∈ U1, ∀ v ∈ U3, ⟪u, v⟫_ℝ = 0 :=
    span_orth_of_gen_dp fun r s ↦ inner_toLp_eq_zero_of_mul_eq_zero_dp fun x ↦ by
      rcases le_total (x : ℝ) (1 / 2 : ℝ) with hx | hx
      · rw [midRightHalfResSpline_apply, S.leftResFun_eq_zero_of_le_zero s (by linarith), mul_zero]
      · rw [midLeftHalfResSpline_apply, S.leftResFun_eq_zero_of_le_zero r (by linarith), mul_zero,
          zero_mul]
  have h23 : ∀ u ∈ U2, ∀ v ∈ U3, ⟪u, v⟫_ℝ = 0 := by
    dsimp only [U2, U3]; rw [knotSubmodule_def]
    refine span_orth_of_gen_dp fun s r ↦ ?_
    rw [real_inner_comm, inner_toLp_unitIccComapMeasure]
    change ∫ x : Set.Icc (0 : ℝ) 1,
      (S.midRightHalfResSpline r * S.knotSpline 1 halfK s) x ∂unitIccComapMeasure = 0
    rw [← integral_unitIcc_half_shift_dp
      (S.leftResSpline r * S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ s)
      (S.midRightHalfResSpline r * S.knotSpline 1 halfK s)
      (fun x hx ↦ by
        rw [ContinuousMap.mul_apply, leftResSpline_apply,
          S.leftResFun_eq_zero_of_half_le r hx, zero_mul])
      (fun x hx ↦ by
        rw [ContinuousMap.mul_apply, midRightHalfResSpline_apply,
          S.leftResFun_eq_zero_of_le_zero r (by linarith), zero_mul])
      (fun x hx ↦ by
        have hx' : (1 / 2 : ℝ) ≤ (x : ℝ) + 1 / 2 := by linarith [x.2.1]
        rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, leftResSpline_apply,
          midRightHalfResSpline_apply,
          S.midFineKnot_on_right_half s ⟨(x : ℝ) + 1 / 2, by linarith [x.2.1], by linarith⟩ hx']
        have hsub : (⟨((⟨(x : ℝ) + 1 / 2, by linarith [x.2.1], by linarith⟩ :
              Set.Icc (0 : ℝ) 1) : ℝ) - 1 / 2, by dsimp; linarith [x.2.1],
              by dsimp; linarith [x.2.2]⟩ : Set.Icc (0 : ℝ) 1) = x :=
          Subtype.ext (by dsimp only; ring)
        rw [hsub]; dsimp only
        rw [show ((x : ℝ) + 1 / 2) - 1 / 2 = (x : ℝ) by ring])]
    change ∫ x : Set.Icc (0 : ℝ) 1, S.leftResSpline r x *
      S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ s x ∂unitIccComapMeasure = 0
    rw [← inner_toLp_unitIccComapMeasure]
    exact S.cellFineSubmodule_orth_leftFineKnot _
      (S.leftResSubmodule_le_cellFineSubmodule (by
        rw [leftResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)) _
      (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨s, rfl⟩)
  rw [midAmbientSubmodule_def, finrank_sup_eq_add_of_orth_dp (orth_sup_left_dp h13 h23),
    finrank_sup_eq_add_of_orth_dp h12, hfr1, hfr2, hfr3]; ring

private def midAmbientGen :
    Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)
  | Sum.inl r => S.midLeftHalfResSpline r
  | Sum.inr (Sum.inl r) => S.knotSpline 1 ⟨2 ^ (S.refinementExp - 1), by
      have := S.two_le_refinementExp; have := S.halfM_spec; rw [mul_one]; omega⟩ r
  | Sum.inr (Sum.inr r) => S.midRightHalfResSpline r

private theorem midDetail_le_span :
    S.midAmbientSubmodule ⊓
      (Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
        (S.midKnotSpline r).toLp 2 unitIccComapMeasure ℝ))ᗮ ≤
      Submodule.span ℝ (Set.range fun i ↦
        (S.midAmbientGen i).toLp 2 unitIccComapMeasure ℝ) := by
  refine inf_le_left.trans ?_
  rw [midAmbientSubmodule_def]
  refine sup_le (sup_le (Submodule.span_le.2 ?_) ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨Sum.inl r, rfl⟩
  · rw [knotSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr (Sum.inl r), rfl⟩
  · rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨Sum.inr (Sum.inr r), rfl⟩

private theorem finrank_midDetailSubmodule :
    Module.finrank ℝ (S.midAmbientSubmodule ⊓
      (Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
        (S.midKnotSpline r).toLp 2 unitIccComapMeasure ℝ))ᗮ :
      Submodule ℝ (Lp ℝ 2 unitIccComapMeasure)) = 2 * (m + 1) := by
  have : FiniteDimensional ℝ S.midAmbientSubmodule := by
    rw [midAmbientSubmodule_def]
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
        (S.midLeftHalfResSpline r).toLp 2 unitIccComapMeasure ℝ)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have : FiniteDimensional ℝ (S.knotSubmodule 1 ⟨2 ^ (S.refinementExp - 1), by
        have := S.two_le_refinementExp; have := S.halfM_spec; rw [mul_one]; omega⟩) := by
      rw [knotSubmodule_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
        (S.midRightHalfResSpline r).toLp 2 unitIccComapMeasure ℝ)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    exact inferInstance
  have hle : Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
      (S.midKnotSpline r).toLp 2 unitIccComapMeasure ℝ) ≤ S.midAmbientSubmodule := by
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; dsimp only
    rw [S.midKnotSpline_eq_sum_midAmbient r, map_add, map_add, map_smul, midAmbientSubmodule_def]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.subset_span ⟨r, rfl⟩)
        (Submodule.smul_mem _ _ (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)))
      (Submodule.subset_span ⟨r, rfl⟩)
  have hsum := finrank_inf_orthogonal_dp hle
  rw [S.finrank_midAmbientSubmodule, finrank_span_eq_card S.linearIndependent_midKnotSpline_toLp,
    Fintype.card_fin] at hsum
  omega

/-- The `2 * (m + 1)` orthonormal interior-knot detail prototypes on `[0, 1]`. -/
def protoMid (i : Fin (2 * (m + 1))) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  orthoBasisFromSpan S.midAmbientGen
    (S.midAmbientSubmodule ⊓
      (Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
        (S.midKnotSpline r).toLp 2 unitIccComapMeasure ℝ))ᗮ)
    S.midDetail_le_span S.finrank_midDetailSubmodule i

/-- Every interior-knot detail prototype admits a global `C^m` extension vanishing on `(-∞, 0]`
and `[1, ∞)`. -/
theorem protoMid_exists_contDiff_ext (i : Fin (2 * (m + 1))) :
    ∃ g : ℝ → ℝ, ContDiff ℝ m g ∧
      (∀ x : Set.Icc (0 : ℝ) 1, g x = S.protoMid i x) ∧
      (∀ x : ℝ, x ≤ 0 → g x = 0) ∧ (∀ x : ℝ, 1 ≤ x → g x = 0) := by
  let halfM : ℕ := 2 ^ (S.refinementExp - 1)
  have hK := S.two_le_refinementExp; have hhalf := S.halfM_spec
  have h1 : 1 ≤ halfM := Nat.one_le_pow _ 2 (by norm_num)
  have h2 : halfM < 2 ^ (S.refinementExp * 1) := by rw [mul_one]; omega
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp := by exact_mod_cast S.four_le_two_pow_K
  rcases orthoBasisFromSpan_exists_contDiff_ext S.midAmbientGen
    (S.midAmbientSubmodule ⊓
      (Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
        (S.midKnotSpline r).toLp 2 unitIccComapMeasure ℝ))ᗮ)
    S.midDetail_le_span S.finrank_midDetailSubmodule (Set.Iic (0 : ℝ) ∪ Set.Ici (1 : ℝ))
    (fun j ↦ match j with
      | Sum.inl r =>
          ⟨fun x ↦ (-1 : ℝ) ^ r.1 * S.leftResFun r (1 / 2 - x),
           contDiff_const.mul ((S.contDiff_leftResFun r).comp (contDiff_const.sub contDiff_id)),
           fun _ ↦ rfl, fun x hx ↦ by
             dsimp only
             rcases hx with hx0 | hx1
             · rw [S.leftResFun_eq_zero_of_half_le r (by linarith [Set.mem_Iic.1 hx0]), mul_zero]
             · rw [S.leftResFun_eq_zero_of_le_zero r (by linarith [Set.mem_Ici.1 hx1]), mul_zero]⟩
      | Sum.inr (Sum.inl r) =>
          let halfK : Fin (2 ^ (S.refinementExp * 1) + 1) :=
            ⟨halfM, by rw [mul_one]; omega⟩
          ⟨fun x ↦ ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) *
              S.midKnotFun r ((2 : ℝ) ^ S.refinementExp * (x - 1 / 2) + 1 / 2),
           contDiff_const.mul ((S.contDiff_midKnotFun r).comp
              ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)),
           fun x ↦ by
             simp only [midAmbientGen]
             rw [show S.knotSpline 1 ⟨2 ^ (S.refinementExp - 1), by
                   have := S.two_le_refinementExp; have := S.halfM_spec; rw [mul_one]; omega⟩ r =
                 S.knotSpline 1 halfK r from rfl, S.knotSpline_mid 1 halfK h1 h2 r]
             have hhs := S.halfM_mul_step_one
             by_cases hmem : (x : ℝ) ∈ Set.Icc (((halfM : ℝ) - 1 / 2) * S.dyadicStep 1)
                 (((halfM : ℝ) + 1 / 2) * S.dyadicStep 1)
             · rw [S.midKnotDilate_apply_mem 1 halfM h1 h2 _ _ _ x hmem, midKnotSpline_apply]
               congr 2; dsimp only
               rw [eq_div_iff (S.dyadicStep_pos 1).ne', sub_mul, hhs]
               linear_combination ((x : ℝ) - 1 / 2) * S.two_pow_K_mul_step_one
             · rw [S.midKnotDilate_apply_of_not_mem 1 halfM h1 h2 _ _ _ x hmem]
               rw [Set.mem_Icc, sub_mul, add_mul, hhs, not_and_or, not_le, not_le] at hmem
               rcases hmem with hlt | hgt
               · have hle : (2 : ℝ) ^ S.refinementExp * ((x : ℝ) - 1 / 2) + 1 / 2 ≤ 0 := by
                   have := mul_le_mul_of_nonneg_left
                     (show (x : ℝ) - 1 / 2 ≤ -(1 / 2) * S.dyadicStep 1 by linarith)
                     (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp)
                   have hK1 := S.two_pow_K_mul_step_one; linarith
                 rw [S.midKnotFun_eq_zero_of_le_zero r hle, mul_zero]
               · have hge : (1 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp * ((x : ℝ) - 1 / 2) + 1 / 2 := by
                   have := mul_le_mul_of_nonneg_left
                     (show 1 / 2 * S.dyadicStep 1 ≤ (x : ℝ) - 1 / 2 by linarith)
                     (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp)
                   have hK1 := S.two_pow_K_mul_step_one; linarith
                 rw [S.midKnotFun_eq_zero_of_one_le r hge, mul_zero],
           fun x hx ↦ by
             dsimp only
             rcases hx with hx0 | hx1
             · rw [S.midKnotFun_eq_zero_of_le_zero r (by nlinarith [Set.mem_Iic.1 hx0]), mul_zero]
             · rw [S.midKnotFun_eq_zero_of_one_le r (by nlinarith [Set.mem_Ici.1 hx1]), mul_zero]⟩
      | Sum.inr (Sum.inr r) =>
          ⟨fun x ↦ S.leftResFun r (x - 1 / 2),
           (S.contDiff_leftResFun r).comp (contDiff_id.sub contDiff_const),
           fun _ ↦ rfl, fun x hx ↦ by
             dsimp only
             rcases hx with hx0 | hx1
             · exact S.leftResFun_eq_zero_of_le_zero r (by linarith [Set.mem_Iic.1 hx0])
             · exact S.leftResFun_eq_zero_of_half_le r (by linarith [Set.mem_Ici.1 hx1])⟩) i
    with ⟨g, hcd, heq, hz⟩
  exact ⟨g, hcd, heq, fun x hx ↦ hz x (Or.inl hx), fun x hx ↦ hz x (Or.inr hx)⟩

/-- Every interior-knot detail prototype vanishes at `0`. -/
theorem protoMid_zero (i : Fin (2 * (m + 1))) : S.protoMid i ⟨0, by norm_num⟩ = 0 := by
  rcases S.protoMid_exists_contDiff_ext i with ⟨g, _, heq, h0, _⟩
  rw [← heq]; exact h0 0 le_rfl

/-- Every interior-knot detail prototype vanishes at `1`. -/
theorem protoMid_one (i : Fin (2 * (m + 1))) : S.protoMid i ⟨1, by norm_num⟩ = 0 := by
  rcases S.protoMid_exists_contDiff_ext i with ⟨g, _, heq, _, h1⟩
  rw [← heq]; exact h1 1 le_rfl

/-- Orthonormality of `S.protoMid` in `L^2([0, 1])`. -/
theorem orthonormal_protoMid :
    Orthonormal ℝ (fun i : Fin (2 * (m + 1)) ↦ (S.protoMid i).toLp 2 unitIccComapMeasure ℝ) :=
  orthonormal_orthoBasisFromSpan S.midAmbientGen _ S.midDetail_le_span
    S.finrank_midDetailSubmodule

/-- Every interior-knot detail prototype lies in `S.midAmbientSubmodule`. -/
theorem protoMid_mem_midAmbient (i : Fin (2 * (m + 1))) :
    (S.protoMid i).toLp 2 unitIccComapMeasure ℝ ∈ S.midAmbientSubmodule :=
  (orthoBasisFromSpan_mem S.midAmbientGen _ S.midDetail_le_span
    S.finrank_midDetailSubmodule i).1

/-- Every interior-knot detail prototype is orthogonal to the coarse midpoint knot span. -/
theorem protoMid_orth_midKnot (i : Fin (2 * (m + 1))) :
    ∀ v ∈ Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
        (S.midKnotSpline r).toLp 2 unitIccComapMeasure ℝ),
      ⟪(S.protoMid i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := fun v hv ↦ by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1
    (orthoBasisFromSpan_mem S.midAmbientGen _ S.midDetail_le_span
      S.finrank_midDetailSubmodule i).2 v hv

/-! ### 3. Cell Interior Detail Prototypes -/

private def cellFineGen :
    (Fin (2 ^ S.refinementExp) × Fin (Module.finrank ℝ S.bubbleSubmodule)) ⊕
      (Fin (2 ^ S.refinementExp - 1) × Fin (m + 1)) → C(Set.Icc (0 : ℝ) 1, ℝ)
  | Sum.inl (j, b) => S.cellDilate 1 ⟨j.1, by simpa only [mul_one] using j.2⟩ (S.bubbleBasis b)
      (Or.inr (S.bubbleBasis_zero b)) (Or.inr (S.bubbleBasis_one b))
  | Sum.inr (j, r) => S.knotSpline 1 ⟨j.1 + 1, by
      have := S.four_le_two_pow_K; rw [mul_one]; omega⟩ r

private theorem intDetail_le_span :
    S.cellFineSubmodule ⊓ (S.leftResSubmodule ⊔ S.bubbleSubmodule ⊔ S.rightResSubmodule)ᗮ ≤
      Submodule.span ℝ (Set.range fun i ↦
        (S.cellFineGen i).toLp 2 unitIccComapMeasure ℝ) := by
  refine inf_le_left.trans ?_
  rw [cellFineSubmodule_def]
  refine sup_le (iSup_le fun j ↦ ?_) (iSup_le fun j ↦ ?_)
  · rw [cellBubbleSubmodule_def, Submodule.span_le]; rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl (j, b), rfl⟩
  · rw [knotSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr (j, r), rfl⟩

private theorem finrank_intDetailSubmodule :
    Module.finrank ℝ (S.cellFineSubmodule ⊓
      (S.leftResSubmodule ⊔ S.bubbleSubmodule ⊔ S.rightResSubmodule)ᗮ :
      Submodule ℝ (Lp ℝ 2 unitIccComapMeasure)) =
      (2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
        (2 ^ S.refinementExp - 3) * (m + 1) := by
  have : FiniteDimensional ℝ S.cellFineSubmodule := by
    have := S.finiteDimensional_mraSubmodule 1
    exact Submodule.finiteDimensional_of_le S.cellFineSubmodule_le_mraSubmodule_one
  have : FiniteDimensional ℝ S.leftResSubmodule := by
    rw [leftResSubmodule_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : FiniteDimensional ℝ S.bubbleSubmodule := S.finiteDimensional_bubbleSubmodule
  have : FiniteDimensional ℝ S.rightResSubmodule := by
    rw [rightResSubmodule_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hle : S.leftResSubmodule ⊔ S.bubbleSubmodule ⊔ S.rightResSubmodule ≤ S.cellFineSubmodule :=
    sup_le (sup_le S.leftResSubmodule_le_cellFineSubmodule S.bubbleSubmodule_le_cellFineSubmodule)
      S.rightResSubmodule_le_cellFineSubmodule
  have hsum := finrank_inf_orthogonal_dp hle
  have horth_lb : ∀ u ∈ S.leftResSubmodule, ∀ v ∈ S.bubbleSubmodule, ⟪u, v⟫_ℝ = 0 :=
    S.leftResSubmodule_orth_bubbleSubmodule
  have horth_lbr : ∀ u ∈ S.leftResSubmodule ⊔ S.bubbleSubmodule,
      ∀ v ∈ S.rightResSubmodule, ⟪u, v⟫_ℝ = 0 :=
    orth_sup_left_dp S.leftResSubmodule_orth_rightResSubmodule (fun u hu v hv ↦ by
      rw [real_inner_comm]; exact S.rightResSubmodule_orth_bubbleSubmodule v hv u hu)
  rw [finrank_sup_eq_add_of_orth_dp horth_lbr, finrank_sup_eq_add_of_orth_dp horth_lb,
    S.finrank_cellFineSubmodule, S.finrank_leftResSubmodule, S.finrank_rightResSubmodule] at hsum
  have h4 := S.four_le_two_pow_K
  zify [show 1 ≤ 2 ^ S.refinementExp by omega, show 3 ≤ 2 ^ S.refinementExp by omega] at hsum ⊢
  linarith

/-- The `(2 ^ K - 1) * dimB + (2 ^ K - 3) * (m + 1)` orthonormal cell-interior detail prototypes
on `[0, 1]`. -/
def protoInt
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  orthoBasisFromSpan S.cellFineGen
    (S.cellFineSubmodule ⊓ (S.leftResSubmodule ⊔ S.bubbleSubmodule ⊔ S.rightResSubmodule)ᗮ)
    S.intDetail_le_span S.finrank_intDetailSubmodule i

/-- Every cell-interior detail prototype admits a global `C^m` extension vanishing on `(-∞, 0]`
and `[1, ∞)`. -/
theorem protoInt_exists_contDiff_ext
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) :
    ∃ g : ℝ → ℝ, ContDiff ℝ m g ∧
      (∀ x : Set.Icc (0 : ℝ) 1, g x = S.protoInt i x) ∧
      (∀ x : ℝ, x ≤ 0 → g x = 0) ∧ (∀ x : ℝ, 1 ≤ x → g x = 0) := by
  have h4 := S.four_le_two_pow_K
  rcases orthoBasisFromSpan_exists_contDiff_ext S.cellFineGen
    (S.cellFineSubmodule ⊓ (S.leftResSubmodule ⊔ S.bubbleSubmodule ⊔ S.rightResSubmodule)ᗮ)
    S.intDetail_le_span S.finrank_intDetailSubmodule (Set.Iic (0 : ℝ) ∪ Set.Ici (1 : ℝ))
    (fun idx ↦ match idx with
      | Sum.inl (j, b) =>
          let j' : Fin (2 ^ (S.refinementExp * 1)) := ⟨j.1, by simpa only [mul_one] using j.2⟩
          ⟨fun x ↦ ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) *
              dyadicHermiteSpline m S.refinementExp (S.bubbleBasisJets b)
                ((2 : ℝ) ^ S.refinementExp * x - (j.1 : ℝ)),
           contDiff_const.mul ((contDiff_dyadicHermiteSpline m S.refinementExp
              (S.bubbleBasisJets b)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)),
           fun x ↦ by
             simp only [cellFineGen]
             by_cases hmem : (x : ℝ) ∈ Set.Icc ((j'.1 : ℝ) * S.dyadicStep 1)
                 (((j'.1 : ℝ) + 1) * S.dyadicStep 1)
             · rw [S.cellDilate_apply_mem 1 j' _ _ _ x hmem, S.bubbleBasis_apply]
               congr 2; dsimp only [j']; rw [sub_div, div_eq_mul_inv, S.inv_step_one,
                 mul_div_cancel_right₀ _ (S.dyadicStep_pos 1).ne', mul_comm]
             · rw [S.cellDilate_apply_of_not_mem 1 j' _ _ _ x hmem]
               rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
               rcases hmem with hlt | hgt
               · have hle : (2 : ℝ) ^ S.refinementExp * (x : ℝ) - (j.1 : ℝ) ≤ 0 := by
                   have hmul := mul_le_mul_of_nonneg_left hlt.le
                     (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp)
                   have hK1 := S.two_pow_K_mul_step_one
                   have : (2 : ℝ) ^ S.refinementExp * ((j'.1 : ℝ) * S.dyadicStep 1) =
                     (j.1 : ℝ) := by
                     dsimp only [j']; rw [mul_left_comm, hK1, mul_one]
                   linarith
                 rw [dyadicHermiteSpline_eq_zero_of_le_zero (S.bubbleBasisJets_zero b) hle,
                   mul_zero]
               · have hge : (1 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp * (x : ℝ) - (j.1 : ℝ) := by
                   have hmul := mul_le_mul_of_nonneg_left hgt.le
                     (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp)
                   have hK1 := S.two_pow_K_mul_step_one
                   have : (2 : ℝ) ^ S.refinementExp * (((j'.1 : ℝ) + 1) * S.dyadicStep 1) =
                       (j.1 : ℝ) + 1 := by
                     dsimp only [j']; rw [mul_left_comm, hK1, mul_one]
                   linarith
                 rw [dyadicHermiteSpline_eq_zero_of_one_le (S.bubbleBasisJets_top b) hge, mul_zero],
           fun x hx ↦ by
             dsimp only
             rcases hx with hx0 | hx1
             · have hle : (2 : ℝ) ^ S.refinementExp * x - (j.1 : ℝ) ≤ 0 := by
                 have : (2 : ℝ) ^ S.refinementExp * x ≤ 0 :=
                   mul_nonpos_of_nonneg_of_nonpos (by positivity) hx0
                 linarith [Nat.cast_nonneg (α := ℝ) j.1]
               rw [dyadicHermiteSpline_eq_zero_of_le_zero (S.bubbleBasisJets_zero b) hle, mul_zero]
             · have hge : (1 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp * x - (j.1 : ℝ) := by
                 have hj1 : (j.1 : ℝ) + 1 ≤ (2 : ℝ) ^ S.refinementExp := by
                   exact_mod_cast Nat.succ_le_of_lt j.2
                 have : (2 : ℝ) ^ S.refinementExp ≤ (2 : ℝ) ^ S.refinementExp * x := by
                   nlinarith [Set.mem_Ici.1 hx1,
                     (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.refinementExp)]
                 linarith
               rw [dyadicHermiteSpline_eq_zero_of_one_le (S.bubbleBasisJets_top b) hge, mul_zero]⟩
      | Sum.inr (j, r) =>
          let kFin : Fin (2 ^ (S.refinementExp * 1) + 1) :=
            ⟨j.1 + 1, by rw [mul_one]; omega⟩
          have hk1 : 1 ≤ kFin.1 := by dsimp [kFin]; omega
          have hk2 : kFin.1 < 2 ^ (S.refinementExp * 1) := by dsimp [kFin]; rw [mul_one]; omega
          ⟨fun x ↦ ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) *
              S.midKnotFun r ((2 : ℝ) ^ S.refinementExp * x - ((kFin.1 : ℝ) - 1 / 2)),
           contDiff_const.mul ((S.contDiff_midKnotFun r).comp
              ((contDiff_const.mul contDiff_id).sub contDiff_const)),
           fun x ↦ by
             simp only [cellFineGen]
             rw [show S.knotSpline 1 ⟨j.1 + 1, by
                   have := S.four_le_two_pow_K; rw [mul_one]; omega⟩ r =
                 S.knotSpline 1 kFin r from rfl, S.knotSpline_mid 1 kFin hk1 hk2 r]
             by_cases hmem : (x : ℝ) ∈ Set.Icc (((kFin.1 : ℝ) - 1 / 2) * S.dyadicStep 1)
                 (((kFin.1 : ℝ) + 1 / 2) * S.dyadicStep 1)
             · rw [S.midKnotDilate_apply_mem 1 kFin.1 hk1 hk2 _ _ _ x hmem, midKnotSpline_apply]
               congr 2; dsimp only
               rw [eq_div_iff (S.dyadicStep_pos 1).ne']
               linear_combination (x : ℝ) * S.two_pow_K_mul_step_one
             · rw [S.midKnotDilate_apply_of_not_mem 1 kFin.1 hk1 hk2 _ _ _ x hmem]
               rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
               rcases hmem with hlt | hgt
               · have hle : (2 : ℝ) ^ S.refinementExp * (x : ℝ) - ((kFin.1 : ℝ) - 1 / 2) ≤ 0 := by
                   have hmul := mul_le_mul_of_nonneg_left hlt.le
                     (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp)
                   have hK1 := S.two_pow_K_mul_step_one
                   have : (2 : ℝ) ^ S.refinementExp * (((kFin.1 : ℝ) - 1 / 2) * S.dyadicStep 1) =
                       (kFin.1 : ℝ) - 1 / 2 := by rw [mul_left_comm, hK1, mul_one]
                   linarith
                 rw [S.midKnotFun_eq_zero_of_le_zero r hle, mul_zero]
               · have hge : (1 : ℝ) ≤
                     (2 : ℝ) ^ S.refinementExp * (x : ℝ) - ((kFin.1 : ℝ) - 1 / 2) := by
                   have hmul := mul_le_mul_of_nonneg_left hgt.le
                     (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp)
                   have hK1 := S.two_pow_K_mul_step_one
                   have : (2 : ℝ) ^ S.refinementExp * (((kFin.1 : ℝ) + 1 / 2) * S.dyadicStep 1) =
                       (kFin.1 : ℝ) + 1 / 2 := by rw [mul_left_comm, hK1, mul_one]
                   linarith
                 rw [S.midKnotFun_eq_zero_of_one_le r hge, mul_zero],
           fun x hx ↦ by
             dsimp only
             rcases hx with hx0 | hx1
             · have hle : (2 : ℝ) ^ S.refinementExp * x - ((kFin.1 : ℝ) - 1 / 2) ≤ 0 := by
                 have : (2 : ℝ) ^ S.refinementExp * x ≤ 0 :=
                   mul_nonpos_of_nonneg_of_nonpos (by positivity) hx0
                 have hk_ge : (1 : ℝ) ≤ (kFin.1 : ℝ) := by exact_mod_cast hk1
                 linarith
               rw [S.midKnotFun_eq_zero_of_le_zero r hle, mul_zero]
             · have hge : (1 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp * x - ((kFin.1 : ℝ) - 1 / 2) := by
                 have hk2' : kFin.1 < 2 ^ S.refinementExp := by simpa only [mul_one] using hk2
                 have hk_le : (kFin.1 : ℝ) + 1 ≤ (2 : ℝ) ^ S.refinementExp := by
                   exact_mod_cast Nat.succ_le_of_lt hk2'
                 have : (2 : ℝ) ^ S.refinementExp ≤ (2 : ℝ) ^ S.refinementExp * x := by
                   nlinarith [Set.mem_Ici.1 hx1,
                     (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.refinementExp)]
                 linarith
               rw [S.midKnotFun_eq_zero_of_one_le r hge, mul_zero]⟩) i
    with ⟨g, hcd, heq, hz⟩
  exact ⟨g, hcd, heq, fun x hx ↦ hz x (Or.inl hx), fun x hx ↦ hz x (Or.inr hx)⟩

/-- Every cell-interior detail prototype vanishes at `0`. -/
theorem protoInt_zero
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) : S.protoInt i ⟨0, by norm_num⟩ = 0 := by
  rcases S.protoInt_exists_contDiff_ext i with ⟨g, _, heq, h0, _⟩
  rw [← heq]; exact h0 0 le_rfl

/-- Every cell-interior detail prototype vanishes at `1`. -/
theorem protoInt_one
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) : S.protoInt i ⟨1, by norm_num⟩ = 0 := by
  rcases S.protoInt_exists_contDiff_ext i with ⟨g, _, heq, _, h1⟩
  rw [← heq]; exact h1 1 le_rfl

/-- Orthonormality of `S.protoInt` in `L^2([0, 1])`. -/
theorem orthonormal_protoInt :
    Orthonormal ℝ (fun i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
        (2 ^ S.refinementExp - 3) * (m + 1)) ↦
      (S.protoInt i).toLp 2 unitIccComapMeasure ℝ) :=
  orthonormal_orthoBasisFromSpan S.cellFineGen _ S.intDetail_le_span
    S.finrank_intDetailSubmodule

/-- Every cell-interior detail prototype belongs to `S.cellFineSubmodule`. -/
theorem protoInt_mem_cellFineSubmodule
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) :
    (S.protoInt i).toLp 2 unitIccComapMeasure ℝ ∈ S.cellFineSubmodule :=
  (orthoBasisFromSpan_mem S.cellFineGen _ S.intDetail_le_span
    S.finrank_intDetailSubmodule i).1

/-- Every cell-interior detail prototype is orthogonal to `S.leftResSubmodule`. -/
theorem protoInt_orth_leftRes
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) :
    ∀ v ∈ S.leftResSubmodule, ⟪(S.protoInt i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 :=
  fun v hv ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1
      (orthoBasisFromSpan_mem S.cellFineGen _ S.intDetail_le_span
        S.finrank_intDetailSubmodule i).2 v (Submodule.mem_sup_left (Submodule.mem_sup_left hv))

/-- Every cell-interior detail prototype is orthogonal to `S.rightResSubmodule`. -/
theorem protoInt_orth_rightRes
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) :
    ∀ v ∈ S.rightResSubmodule, ⟪(S.protoInt i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 :=
  fun v hv ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1
      (orthoBasisFromSpan_mem S.cellFineGen _ S.intDetail_le_span
        S.finrank_intDetailSubmodule i).2 v (Submodule.mem_sup_right hv)

/-- Every cell-interior detail prototype is orthogonal to `S.bubbleSubmodule`. -/
theorem protoInt_orth_bubble
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) :
    ∀ v ∈ S.bubbleSubmodule, ⟪(S.protoInt i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 :=
  fun v hv ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1
      (orthoBasisFromSpan_mem S.cellFineGen _ S.intDetail_le_span
        S.finrank_intDetailSubmodule i).2 v (Submodule.mem_sup_left (Submodule.mem_sup_right hv))

/-- Every cell-interior detail prototype is orthogonal to `S.leftEdgeSubmodule`. -/
theorem protoInt_orth_leftEdge
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) :
    ∀ v ∈ S.leftEdgeSubmodule, ⟪(S.protoInt i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 :=
  fun v hv ↦ orth_sup_right_dp
    (S.cellFineSubmodule_orth_leftFineKnot _ (S.protoInt_mem_cellFineSubmodule i))
    (S.protoInt_orth_leftRes i) v (S.leftEdgeSubmodule_le_fineKnot_sup_leftRes hv)

/-- Every cell-interior detail prototype is orthogonal to `S.rightEdgeSubmodule`. -/
theorem protoInt_orth_rightEdge
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) :
    ∀ v ∈ S.rightEdgeSubmodule, ⟪(S.protoInt i).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 :=
  fun v hv ↦ orth_sup_right_dp
    (S.cellFineSubmodule_orth_rightFineKnot _ (S.protoInt_mem_cellFineSubmodule i))
    (S.protoInt_orth_rightRes i) v (S.rightEdgeSubmodule_le_fineKnot_sup_rightRes hv)

/-- Every cell-interior detail prototype is orthogonal to every left-boundary detail prototype. -/
theorem protoInt_orth_protoLeft
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) (j : Fin (m + 1)) :
    ⟪(S.protoInt i).toLp 2 unitIccComapMeasure ℝ,
      (S.protoLeft j).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 :=
  orth_sup_right_dp
    (S.cellFineSubmodule_orth_leftFineKnot _ (S.protoInt_mem_cellFineSubmodule i))
    (S.protoInt_orth_leftRes i) _ (S.protoLeft_mem_leftAmbient j)

/-- Every cell-interior detail prototype is orthogonal to every right-boundary detail prototype. -/
theorem protoInt_orth_protoRight
    (i : Fin ((2 ^ S.refinementExp - 1) * Module.finrank ℝ S.bubbleSubmodule +
      (2 ^ S.refinementExp - 3) * (m + 1))) (j : Fin (m + 1)) :
    ⟪(S.protoInt i).toLp 2 unitIccComapMeasure ℝ,
      (S.protoRight j).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 :=
  orth_sup_right_dp
    (S.cellFineSubmodule_orth_rightFineKnot _ (S.protoInt_mem_cellFineSubmodule i))
    (S.protoInt_orth_rightRes i) _ (S.protoRight_mem_rightAmbient j)

end OrthogonalSplineSeed

end PaperLib.MeasureTheory

end
