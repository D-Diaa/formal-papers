module

public import PaperLib.Analysis.SidonSet.SteinhausContraction

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cube Discretization, Hahn–Banach Weight Extraction, and Steinhaus Riesz Kernels

This module develops the two harmonic-analytic tools underlying Rider's 1975 de-randomization
theorem (in Pisier's 1978/1981 Drury–Riesz product formulation) on finite-dimensional unit tori
`UnitAddTorus d = (ℝ / ℤ)^d`:

1. **Cube discretization and finite-dimensional Hahn–Banach extraction**: partitioning
   `UnitAddTorus F` into $L^{|F|}$ cubes and pairing a Steinhaus random Sidon inequality with a
   norm-dominating finite torus net `D : Finset (UnitAddTorus d)` (with constant `C ≥ 0`) via
   `exists_extension_of_le_sublinear` produces measurable `D`-supported weights
   `μ : UnitAddTorus F → ↥D → ℂ` with total variation at most `(C / (1 - η)) * max B 0` whose
   Steinhaus-averaged Fourier transforms approximate any bounded target sequence on `F` within
   `ε > 0` (`UnitAddTorus.exists_steinhaus_hahn_banach_weights_general`), together with its
   specialization `UnitAddTorus.exists_steinhaus_hahn_banach_weights` at
   `(C, η, ε) = (2, 1 / 4, 1 / 16)`.
2. **Steinhaus Riesz product kernel**: for any finite index type `ι` (`[Fintype ι]`) and parameter
   `0 < r ≤ 1`, the trigonometric polynomial kernel
   $K_r(u) = r^{-1}\bigl((R_1(u) - 1) + i(R_2(u) - 1)\bigr)$ on `UnitAddTorus ι` satisfies
   `\|K_r\|_{L^1(\mathbb{T}^\iota)} \le 4 / r` and expands over ternary frequencies
   `steinhausRieszFreq ε : ι → ℤ` (`{-1, 0, 1}^ι`) with `k_r(0) = 0`, `k_r(+e_η) = 1`,
   `k_r(-e_η) = 0`, and `‖k_r(ε)‖ ≤ r / 2` whenever at least two coordinates of `ε` are nonzero.

## Main declarations

* `UnitAddTorus.exists_steinhaus_hahn_banach_weights_general`,
  `UnitAddTorus.exists_steinhaus_hahn_banach_weights`
* `UnitAddTorus.steinhausRieszFreq`, `UnitAddTorus.steinhausRieszFreq_def`,
  `UnitAddTorus.steinhausRieszFreq_injective`
* `UnitAddTorus.steinhausRieszSupportCard`, `UnitAddTorus.steinhausRieszSupportCard_def`
* `UnitAddTorus.steinhausRieszKernel`, `UnitAddTorus.steinhausRieszKernel_def`,
  `UnitAddTorus.continuous_steinhausRieszKernel`,
  `UnitAddTorus.integral_norm_steinhausRieszKernel_le`
* `UnitAddTorus.steinhausRieszCoeff`, `UnitAddTorus.steinhausRieszCoeff_def`,
  `UnitAddTorus.steinhausRieszKernel_eq_sum`,
  `UnitAddTorus.steinhausRieszCoeff_of_supportCard_zero`,
  `UnitAddTorus.steinhausRieszCoeff_single_two`, `UnitAddTorus.steinhausRieszCoeff_single_zero`,
  `UnitAddTorus.norm_steinhausRieszCoeff_of_two_le_supportCard`
-/

public section

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace UnitAddTorus

section TorusCubePartition

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq (θ / 2)
      have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
        linarith
      have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        simpa [two_mul] using Real.sin_two_mul (θ / 2)
      calc (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ
          = (-2 * Real.sin (θ / 2) ^ 2) ^ 2 +
              (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ^ 2 := by rw [h1, h2]; ring
        _ = 4 * Real.sin (θ / 2) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
        _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hcs, mul_one]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith [sq_abs θ]
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma finset_sup'_const_mul {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    s.sup' hs (fun x ↦ c * f x) = c * s.sup' hs f := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hs _ fun x hx ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc
  · obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hfx]
    exact Finset.le_sup' (fun y ↦ c * f y) hx

private noncomputable def cellCoord (L : ℕ) (hL : 1 ≤ L) (u : UnitAddCircle) : Fin L :=
  ⟨Nat.floor ((L : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 u).1), by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hu : (AddCircle.equivIco (1 : ℝ) 0 u).1 ∈ Set.Ico (0 : ℝ) 1 := by
      simpa using (AddCircle.equivIco (1 : ℝ) 0 u).2
    exact (Nat.floor_lt (mul_nonneg hL0.le hu.1)).mpr (by nlinarith [hu.2])⟩

private lemma measurable_cellCoord (L : ℕ) (hL : 1 ≤ L) :
    Measurable (cellCoord L hL) := by
  intro s _
  have hval : Measurable (fun u : UnitAddCircle ↦ (cellCoord L hL u).1) :=
    Nat.measurable_floor.comp ((continuous_const.mul continuous_id).measurable.comp
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable))
  have hpre : cellCoord L hL ⁻¹' s = (fun u ↦ (cellCoord L hL u).1) ⁻¹' (Fin.val '' s) := by
    ext u
    simp [Fin.val_inj]
  rw [hpre]
  exact hval (Set.Countable.measurableSet (Set.to_countable _))

private noncomputable def cellPoint {d : Type*} (F : Finset (d → ℤ)) (L : ℕ) (hL : 1 ≤ L)
    (t : UnitAddTorus F) : F → Fin L :=
  fun ξ ↦ cellCoord L hL (t ξ)

private lemma measurable_cellPoint {d : Type*} (F : Finset (d → ℤ)) (L : ℕ) (hL : 1 ≤ L) :
    Measurable (cellPoint F L hL) :=
  Measurable.of_eval fun ξ ↦ (measurable_cellCoord L hL).comp (measurable_pi_apply ξ)

private noncomputable def cubeCorner {d : Type*} (F : Finset (d → ℤ)) (L : ℕ)
    (j : F → Fin L) : UnitAddTorus F :=
  fun ξ ↦ (((j ξ : ℝ) / (L : ℝ) : ℝ) : UnitAddCircle)

private lemma cellCoord_eq_iff {L : ℕ} (hL : 1 ≤ L) (u : UnitAddCircle) (k : Fin L) :
    cellCoord L hL u = k ↔
      (AddCircle.equivIco (1 : ℝ) 0 (u - (((k : ℝ) / (L : ℝ) : ℝ) : UnitAddCircle))).1 <
        (L : ℝ)⁻¹ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hk_lt : (k : ℝ) + 1 ≤ L := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  constructor
  · intro hcell
    have hk_eq : Nat.floor ((L : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 u).1) = k.1 :=
      congrArg Fin.val hcell
    let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 u).1
    have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [r] using (AddCircle.equivIco (1 : ℝ) 0 u).2
    have hfloor_le : (k : ℝ) ≤ (L : ℝ) * r := by
      rw [← hk_eq]; exact Nat.floor_le (mul_nonneg hL0.le hr_mem.1)
    have hfloor_lt : (L : ℝ) * r < (k : ℝ) + 1 := by
      rw [← hk_eq]; exact Nat.lt_floor_add_one _
    have hk_div_le : (k : ℝ) / L ≤ r := (div_le_iff₀ hL0).mpr (by linarith)
    have hr_lt_div : r < (k : ℝ) / L + (L : ℝ)⁻¹ := by
      have h1 : r < ((k : ℝ) + 1) / L := (lt_div_iff₀ hL0).mpr (by linarith)
      linarith [show ((k : ℝ) + 1) / L = (k : ℝ) / L + (L : ℝ)⁻¹ by field_simp [hL0.ne']]
    have hδ_mem : r - (k : ℝ) / L ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      have hk_div0 : (0 : ℝ) ≤ (k : ℝ) / L := div_nonneg hk0 hL0.le
      refine ⟨by linarith, by linarith [hr_mem.2]⟩
    have hcoe : (((r - (k : ℝ) / L : ℝ) : UnitAddCircle)) =
        u - (((k : ℝ) / (L : ℝ) : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_equivIco]
    have heq : (AddCircle.equivIco (1 : ℝ) 0
        (u - (((k : ℝ) / (L : ℝ) : ℝ) : UnitAddCircle))).1 = r - (k : ℝ) / L := by
      rw [← hcoe, AddCircle.equivIco_coe_eq hδ_mem]
    rw [heq]
    linarith
  · intro hw
    let w : ℝ := (AddCircle.equivIco (1 : ℝ) 0
      (u - (((k : ℝ) / (L : ℝ) : ℝ) : UnitAddCircle))).1
    have hw_mem : w ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [w] using (AddCircle.equivIco (1 : ℝ) 0
        (u - (((k : ℝ) / (L : ℝ) : ℝ) : UnitAddCircle))).2
    have hw0 : 0 ≤ w := hw_mem.1
    have hz_mem : (k : ℝ) / L + w ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      refine ⟨by positivity, ?_⟩
      have hdiv1 : (k : ℝ) / L + (L : ℝ)⁻¹ ≤ 1 := by
        rw [show (k : ℝ) / L + (L : ℝ)⁻¹ = ((k : ℝ) + 1) / L by field_simp [hL0.ne']]
        exact (div_le_one hL0).mpr hk_lt
      linarith
    have hz_coe : (((k : ℝ) / L + w : ℝ) : UnitAddCircle) = u := by
      rw [AddCircle.coe_add]
      change (((k : ℝ) / L : ℝ) : UnitAddCircle) +
          ((AddCircle.equivIco (1 : ℝ) 0
            (u - (((k : ℝ) / (L : ℝ) : ℝ) : UnitAddCircle))).1 : UnitAddCircle) = u
      rw [AddCircle.coe_equivIco]
      abel
    have heq : (AddCircle.equivIco (1 : ℝ) 0 u).1 = (k : ℝ) / L + w := by
      rw [← hz_coe, AddCircle.equivIco_coe_eq hz_mem]
    refine Fin.ext ?_
    change Nat.floor ((L : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 u).1) = k.1
    rw [heq]
    have hprod : (L : ℝ) * ((k : ℝ) / L + w) = (k : ℝ) + (L : ℝ) * w := by
      field_simp [hL0.ne']
    have hLw0 : 0 ≤ (L : ℝ) * w := mul_nonneg hL0.le hw0
    have hLw1 : (L : ℝ) * w < 1 := by
      have : (L : ℝ) * w < (L : ℝ) * (L : ℝ)⁻¹ := mul_lt_mul_of_pos_left hw hL0
      simpa [mul_inv_cancel₀ hL0.ne'] using this
    rw [hprod]
    exact Nat.floor_eq_iff (by linarith : (0 : ℝ) ≤ (k : ℝ) + (L : ℝ) * w) |>.mpr
      ⟨by linarith, by linarith⟩

private lemma norm_steinhausCoord_sub_cubeCorner_le {d : Type*} (F : Finset (d → ℤ)) {L : ℕ}
    (hL : 1 ≤ L) (t : UnitAddTorus F) (ξ : F) :
    ‖steinhausCoord F t ξ.1 - steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ.1‖ ≤
      2 * Real.pi / (L : ℝ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  let k : Fin L := cellPoint F L hL t ξ
  let δ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (t ξ - cubeCorner F L (cellPoint F L hL t) ξ)).1
  have hδ0 : 0 ≤ δ := ((AddCircle.equivIco (1 : ℝ) 0 _).2).1
  have hδ_lt : δ < (L : ℝ)⁻¹ := (cellCoord_eq_iff hL (t ξ) k).mp rfl
  have hsub_eq : (δ : UnitAddCircle) = t ξ - cubeCorner F L (cellPoint F L hL t) ξ :=
    AddCircle.coe_equivIco
  have hmul : steinhausCoord F t ξ.1 =
      steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ.1 *
        Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I) := by
    rw [steinhausCoord_of_mem _ ξ.2, steinhausCoord_of_mem _ ξ.2]
    have ht : t ξ = cubeCorner F L (cellPoint F L hL t) ξ + (δ : UnitAddCircle) := by
      rw [hsub_eq]; abel
    rw [ht, AddCircle.toCircle_add, Circle.coe_mul]
    congr 1
    rw [← one_zsmul (δ : UnitAddCircle), fourier_coe_apply']
    congr 1; push_cast; ring
  rw [hmul, show steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ.1 *
      Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I) -
      steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ.1 =
      steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ.1 *
        (Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I) - 1) by ring,
    norm_mul, norm_steinhausCoord_of_mem _ ξ.2, one_mul]
  refine (norm_exp_ofReal_mul_I_sub_one_le (2 * Real.pi * δ)).trans ?_
  rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hδ_lt.le (by positivity)

private lemma integral_comp_cellPoint {d : Type*} (F : Finset (d → ℤ)) [DecidableEq F]
    {L : ℕ} (hL : 1 ≤ L)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : (F → Fin L) → E) :
    ∫ t : UnitAddTorus F, g (cellPoint F L hL t) ∂haarMeasure F =
      (Fintype.card (F → Fin L) : ℝ)⁻¹ • ∑ j : F → Fin L, g j := by
  let J := F → Fin L
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  let Q₀ : Set (UnitAddTorus F) :=
    {v : UnitAddTorus F | ∀ ξ : F, (AddCircle.equivIco (1 : ℝ) 0 (v ξ)).1 < (L : ℝ)⁻¹}
  have hQ₀ : MeasurableSet Q₀ := by
    have : Q₀ = ⋂ ξ : F, (fun v : UnitAddTorus F ↦ (AddCircle.equivIco (1 : ℝ) 0 (v ξ)).1) ⁻¹'
        Set.Iio (L : ℝ)⁻¹ := by
      ext v; simp [Q₀]
    rw [this]
    refine MeasurableSet.iInter fun ξ ↦ ?_
    exact measurableSet_Iio.preimage (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply ξ)))
  let ind₀ : UnitAddTorus F → ℝ := fun v ↦ if v ∈ Q₀ then 1 else 0
  have hind₀_int : Integrable ind₀ (haarMeasure F) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun v ↦ ?_)
    · exact ((measurable_const).ite hQ₀ measurable_const).aestronglyMeasurable
    · dsimp [ind₀]; split_ifs <;> norm_num
  let p₀ : ℝ := ∫ v : UnitAddTorus F, ind₀ v ∂haarMeasure F
  have hp_eq (j : J) :
      ∫ t : UnitAddTorus F, (if cellPoint F L hL t = j then (1 : ℝ) else 0) ∂haarMeasure F =
        p₀ := by
    have hfun : (fun t : UnitAddTorus F ↦ if cellPoint F L hL t = j then (1 : ℝ) else 0) =
        fun t ↦ ind₀ (t - cubeCorner F L j) := by
      ext t
      have hiff : cellPoint F L hL t = j ↔ t - cubeCorner F L j ∈ Q₀ := by
        simp only [funext_iff, cellPoint, cubeCorner, Pi.sub_apply, Q₀, Set.mem_ofPred_eq]
        exact forall_congr' fun ξ ↦ cellCoord_eq_iff hL (t ξ) (j ξ)
      simp only [ind₀, hiff]
    rw [hfun]
    exact integral_sub_right_eq_self ind₀ (cubeCorner F L j)
  have hind_int (j : J) :
      Integrable (fun t : UnitAddTorus F ↦
        if cellPoint F L hL t = j then (1 : ℝ) else 0) (haarMeasure F) := by
    have hset : MeasurableSet {t : UnitAddTorus F | cellPoint F L hL t = j} :=
      (measurableSet_singleton j).preimage (measurable_cellPoint F L hL)
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact ((measurable_const).ite hset measurable_const).aestronglyMeasurable
    · split_ifs <;> norm_num
  have hsum_one : (1 : ℝ) = (Fintype.card J : ℝ) * p₀ := by
    calc (1 : ℝ) = ∫ _t : UnitAddTorus F, (1 : ℝ) ∂haarMeasure F := by simp
      _ = ∫ t : UnitAddTorus F,
            (∑ j : J, if cellPoint F L hL t = j then (1 : ℝ) else 0) ∂haarMeasure F := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          simp
      _ = ∑ j : J, ∫ t : UnitAddTorus F,
            (if cellPoint F L hL t = j then (1 : ℝ) else 0) ∂haarMeasure F :=
          integral_finsetSum Finset.univ fun j _ ↦ hind_int j
      _ = ∑ _j : J, p₀ := Finset.sum_congr rfl fun j _ ↦ hp_eq j
      _ = (Fintype.card J : ℝ) * p₀ := by simp [nsmul_eq_mul]
  have hp₀_val : p₀ = (Fintype.card J : ℝ)⁻¹ := by
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    have hJpos : (0 : ℝ) < Fintype.card J := by positivity
    rw [← inv_mul_eq_iff_eq_mul₀ hJpos.ne'] at hsum_one
    linarith
  have hdecomp : (fun t : UnitAddTorus F ↦ g (cellPoint F L hL t)) =
      fun t ↦ ∑ j : J, (if cellPoint F L hL t = j then (1 : ℝ) else 0) • g j := by
    ext t
    simp
  rw [hdecomp, integral_finsetSum Finset.univ fun j _ ↦ (hind_int j).smul_const (g j)]
  calc ∑ j : J, ∫ t : UnitAddTorus F,
        (if cellPoint F L hL t = j then (1 : ℝ) else 0) • g j ∂haarMeasure F
      = ∑ j : J, p₀ • g j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_smul_const, hp_eq j]
    _ = (Fintype.card J : ℝ)⁻¹ • ∑ j : J, g j := by
        rw [hp₀_val, ← Finset.smul_sum]

end TorusCubePartition

section HahnBanachWeights

/-- **Discretized Hahn–Banach extraction for Steinhaus random Sidon sets**: given a Steinhaus
random Sidon set `S ⊆ (d → ℤ)` with constant `B`, a finite subset `F ⊆ S`, a nonempty finite net
`D : Finset (UnitAddTorus d)` norm-dominating every `F`-polynomial by a factor `C ≥ 0`, parameters
`0 < η < 1` and `0 < ε`, and target coefficients `ω` bounded by `1` on `F`, there exists a
measurable family of discrete weights `μ : UnitAddTorus F → ↥D → ℂ` with `ℓ¹(D)`-norm at most
`(C / (1 - η)) * max B 0` whose Steinhaus-averaged Fourier transform approximates `ω ξ` within `ε`
for every `ξ ∈ F`. -/
theorem exists_steinhaus_hahn_banach_weights_general {d : Type*} [Fintype d]
    {S : Set (d → ℤ)} {B : ℝ} (hS : IsSteinhausRandomSidonWith S B)
    {F : Finset (d → ℤ)} (hF : (F : Set (d → ℤ)) ⊆ S)
    {D : Finset (UnitAddTorus d)} (hD : D.Nonempty)
    {C : ℝ} (hC : 0 ≤ C)
    (hgrid : ∀ a : (d → ℤ) → ℂ,
      ∃ y ∈ D, ‖trigPolyMap F a‖ ≤ C * ‖trigPolyMap F a y‖)
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hε : 0 < ε)
    (ω : (d → ℤ) → ℂ) (hω : ∀ ξ ∈ F, ‖ω ξ‖ ≤ 1) :
    ∃ μ : UnitAddTorus F → ↥D → ℂ,
      (∀ x : ↥D, Measurable fun t : UnitAddTorus F ↦ μ t x) ∧
      (∀ t : UnitAddTorus F, ∑ x : ↥D, ‖μ t x‖ ≤ (C / (1 - η)) * max B 0) ∧
      ∀ ξ : F, ‖(∫ t : UnitAddTorus F,
        steinhausCoord F t ξ.1 * (∑ x : ↥D, μ t x * mFourier ξ.1 x.1)
        ∂haarMeasure F) - ω ξ.1‖ ≤ ε := by
  classical
  let B₁ : ℝ := max B 0
  have hB₁_nonneg : 0 ≤ B₁ := le_max_right B 0
  have hB_le : B ≤ B₁ := le_max_left B 0
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  let K_B : ℝ := (C / (1 - η)) * B₁
  have hK_B : 0 ≤ K_B := mul_nonneg (div_nonneg hC h1η.le) hB₁_nonneg
  let L : ℕ := Nat.ceil (max (2 * Real.pi * K_B / ε) (2 * Real.pi * B₁ / η)) + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL_ge_max : max (2 * Real.pi * K_B / ε) (2 * Real.pi * B₁ / η) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hL_bound : 2 * Real.pi * K_B / (L : ℝ) ≤ ε := by
    have h1 : 2 * Real.pi * K_B / ε ≤ (L : ℝ) := (le_max_left _ _).trans hL_ge_max
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ hL0]
    exact h1.trans_eq (mul_comm (L : ℝ) ε)
  have hpi_B₁ : 2 * Real.pi * B₁ / (L : ℝ) ≤ η := by
    have h1 : 2 * Real.pi * B₁ / η ≤ (L : ℝ) := (le_max_right _ _).trans hL_ge_max
    rw [div_le_iff₀ hη0] at h1
    rw [div_le_iff₀ hL0]
    exact h1.trans_eq (mul_comm (L : ℝ) η)
  let J := F → Fin L
  let X := ↥D
  have hLne : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hXne : Nonempty X := ⟨⟨hD.choose, hD.choose_spec⟩⟩
  have hXuniv : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty
  have hJcard_pos : (0 : ℝ) < Fintype.card J := by positivity
  let T : (F → ℂ) →ₗ[ℂ] (J × X → ℂ) :=
    { toFun a p := ∑ ξ : F, a ξ * steinhausCoord F (cubeCorner F L p.1) ξ.1 * mFourier ξ.1 p.2.1
      map_add' a b := by
        ext ⟨j, x⟩
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' c a := by
        ext ⟨j, x⟩
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ ↦ by ring }
  have hT_inj : Function.Injective T := by
    intro a b hab
    have hsub : T (a - b) = 0 := by rw [map_sub, hab, sub_self]
    let j₀ : J := fun _ ↦ ⟨0, hL⟩
    let d_coeff : (d → ℤ) → ℂ := fun η ↦ if h : η ∈ F then (a - b) ⟨η, h⟩ else 0
    have hgrid0 : ∀ y ∈ D, trigPolyMap F d_coeff y = 0 := fun y hy ↦ by
      have hp := congrFun hsub (j₀, ⟨y, hy⟩)
      simp only [Pi.zero_apply, T, LinearMap.coe_mk, AddHom.coe_mk] at hp
      rw [trigPolyMap_apply, ← Finset.sum_coe_sort F]
      refine Eq.trans (Finset.sum_congr rfl fun ξ _ ↦ ?_) hp
      have hc0 : cubeCorner F L j₀ ξ = 0 := by simp [cubeCorner, j₀]
      have hst : steinhausCoord F (cubeCorner F L j₀) ξ.1 = 1 := by
        rw [steinhausCoord_of_mem _ ξ.2, hc0, AddCircle.toCircle_zero, Circle.coe_one]
      simp only [d_coeff, ξ.2, ↓reduceDIte, hst, mul_one]
    obtain ⟨y, hy, hy_norm⟩ := hgrid d_coeff
    have hP0 : trigPolyMap F d_coeff = 0 := by
      have : ‖trigPolyMap F d_coeff‖ ≤ 0 := by simpa [hgrid0 y hy] using hy_norm
      exact norm_le_zero_iff.mp this
    ext ξ
    have hcoeff0 : ‖d_coeff ξ.1‖ ≤ 0 := by
      simpa [hP0] using norm_coeff_le_norm_trigPolyMap d_coeff ξ.2
    have hmem : d_coeff ξ.1 = 0 := norm_le_zero_iff.mp hcoeff0
    simp only [d_coeff, ξ.2, ↓reduceDIte, Pi.sub_apply, sub_eq_zero] at hmem
    exact hmem
  let N : (J × X → ℂ) → ℝ :=
    fun v ↦ K_B * (Fintype.card J : ℝ)⁻¹ * ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖v (j, x)‖)
  have hN_nonneg : ∀ v, 0 ≤ N v := fun v ↦ by
    refine mul_nonneg (mul_nonneg hK_B (inv_pos.mpr hJcard_pos).le) ?_
    exact Finset.sum_nonneg fun j _ ↦
      (norm_nonneg _).trans
        (Finset.le_sup' (fun x : X ↦ ‖v (j, x)‖) (Finset.mem_univ ⟨hD.choose, hD.choose_spec⟩))
  have hN_hom : ∀ (r : ℝ), 0 < r → ∀ v, N (r • v) = r * N v := fun r hr v ↦ by
    dsimp [N]
    have hsup (j : J) :
        Finset.univ.sup' hXuniv (fun x : X ↦ ‖(r • v) (j, x)‖) =
          r * Finset.univ.sup' hXuniv (fun x : X ↦ ‖v (j, x)‖) := by
      have hfun : (fun x : X ↦ ‖(r • v) (j, x)‖) = fun x ↦ r * ‖v (j, x)‖ := by
        ext x; rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le]
      rw [hfun]
      exact finset_sup'_const_mul Finset.univ hXuniv _ hr.le
    calc K_B * (Fintype.card J : ℝ)⁻¹ *
          ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖(r • v) (j, x)‖)
        = K_B * (Fintype.card J : ℝ)⁻¹ *
            ∑ j : J, r * Finset.univ.sup' hXuniv (fun x : X ↦ ‖v (j, x)‖) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ hsup j
      _ = r * (K_B * (Fintype.card J : ℝ)⁻¹ *
            ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖v (j, x)‖)) := by
          rw [← Finset.mul_sum]; ring
  have hN_add : ∀ u v, N (u + v) ≤ N u + N v := fun u v ↦ by
    dsimp [N]
    have hsum : ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖(u + v) (j, x)‖) ≤
        (∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖u (j, x)‖)) +
          ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖v (j, x)‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ Finset.sup'_le hXuniv _ fun x hx ↦ ?_
      exact (norm_add_le (u (j, x)) (v (j, x))).trans
        (add_le_add (Finset.le_sup' (fun y : X ↦ ‖u (j, y)‖) hx)
          (Finset.le_sup' (fun y : X ↦ ‖v (j, y)‖) hx))
    calc K_B * (Fintype.card J : ℝ)⁻¹ *
          ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖(u + v) (j, x)‖)
        ≤ K_B * (Fintype.card J : ℝ)⁻¹ *
            ((∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖u (j, x)‖)) +
              ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖v (j, x)‖)) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hK_B (inv_pos.mpr hJcard_pos).le)
      _ = N u + N v := by dsimp [N]; ring
  have hN_unit : ∀ (u : ℂ), ‖u‖ = 1 → ∀ v, N (u • v) = N v := fun u hu v ↦ by
    dsimp [N]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (Finset.univ.sup' hXuniv) (funext fun x ↦ ?_)
    rw [norm_mul, hu, one_mul]
  have h_dom : ∀ a : F → ℂ, ∑ ξ : F, ‖a ξ‖ ≤ N (T a) := fun a ↦ by
    let a' : (d → ℤ) → ℂ := fun η ↦ if h : η ∈ F then a ⟨η, h⟩ else 0
    have hsum_eq : ∑ ξ ∈ F, ‖a' ξ‖ = ∑ ξ : F, ‖a ξ‖ := by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      simp only [a', ξ.2, ↓reduceDIte]
    have hrand : ∑ ξ : F, ‖a ξ‖ ≤ B *
        ∫ t : UnitAddTorus F, ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ)‖
          ∂haarMeasure F := by
      rw [← hsum_eq]; exact hS F hF a'
    let P_j : J → ℝ := fun j ↦
      ‖trigPolyMap F (fun ξ ↦ steinhausCoord F (cubeCorner F L j) ξ * a' ξ)‖
    have hpt (t : UnitAddTorus F) :
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ)‖ ≤
          P_j (cellPoint F L hL t) + (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖ := by
      have hdiff : ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ) -
          trigPolyMap F (fun ξ ↦ steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ *
            a' ξ)‖ ≤ (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖ := by
        rw [← trigPolyMap_sub]
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y ↦ ?_
        rw [trigPolyMap_apply, ← Finset.sum_coe_sort F]
        refine (norm_sum_le Finset.univ _).trans ?_
        calc ∑ ξ : F, ‖(steinhausCoord F t ξ.1 * a' ξ.1 -
                steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ.1 * a' ξ.1) *
                mFourier ξ.1 y‖
            = ∑ ξ : F, ‖steinhausCoord F t ξ.1 -
                steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ.1‖ * ‖a ξ‖ := by
              refine Finset.sum_congr rfl fun ξ _ ↦ ?_
              rw [← sub_mul, norm_mul, norm_mul, norm_mFourier_apply, mul_one]
              simp only [a', ξ.2, ↓reduceDIte]
          _ ≤ ∑ ξ : F, (2 * Real.pi / (L : ℝ)) * ‖a ξ‖ :=
              Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_right
                (norm_steinhausCoord_sub_cubeCorner_le F hL t ξ) (norm_nonneg _)
          _ = (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖ := by rw [← Finset.mul_sum]
      calc ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ)‖
          = ‖(trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ) -
                trigPolyMap F (fun ξ ↦
                  steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ * a' ξ)) +
              trigPolyMap F (fun ξ ↦
                steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ * a' ξ)‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ) -
                trigPolyMap F (fun ξ ↦
                  steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ * a' ξ)‖ +
              P_j (cellPoint F L hL t) := norm_add_le _ _
        _ ≤ P_j (cellPoint F L hL t) + (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖ := by
            linarith [hdiff]
    have hint_lhs : Integrable (fun t : UnitAddTorus F ↦
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ)‖) (haarMeasure F) := by
      have hcont : Continuous (fun t : UnitAddTorus F ↦
          ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ)‖) := by
        simp_rw [trigPolyMap_def]
        exact continuous_norm.comp (continuous_finsetSum F fun ξ _ ↦
          ((continuous_steinhausCoord F ξ).mul continuous_const).smul continuous_const)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcell_int : Integrable (fun t : UnitAddTorus F ↦ P_j (cellPoint F L hL t))
        (haarMeasure F) := by
      have hmeas : Measurable (fun t : UnitAddTorus F ↦ P_j (cellPoint F L hL t)) :=
        (measurable_of_finite P_j).comp (measurable_cellPoint F L hL)
      let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty P_j
      exact (integrable_const Cmax).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact Finset.le_sup' P_j (Finset.mem_univ _))
    have hint_le : ∫ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ)‖ ∂haarMeasure F ≤
        (Fintype.card J : ℝ)⁻¹ * (∑ j : J, P_j j) +
          (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖ := by
      calc ∫ t : UnitAddTorus F,
            ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ)‖ ∂haarMeasure F
          ≤ ∫ t : UnitAddTorus F,
              (P_j (cellPoint F L hL t) + (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖)
              ∂haarMeasure F :=
            integral_mono hint_lhs (hcell_int.add (integrable_const _)) hpt
        _ = (∫ t : UnitAddTorus F, P_j (cellPoint F L hL t) ∂haarMeasure F) +
              (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖ := by
            rw [integral_add hcell_int (integrable_const _), integral_const, probReal_univ,
              one_smul]
        _ = (Fintype.card J : ℝ)⁻¹ * (∑ j : J, P_j j) +
              (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖ := by
            rw [integral_comp_cellPoint F hL P_j, smul_eq_mul]
    have hP_le (j : J) : P_j j ≤ C * Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖) := by
      obtain ⟨y, hy, hy_norm⟩ := hgrid (fun ξ ↦ steinhausCoord F (cubeCorner F L j) ξ * a' ξ)
      have hval : ‖trigPolyMap F (fun ξ ↦ steinhausCoord F (cubeCorner F L j) ξ * a' ξ) y‖ =
          ‖T a (j, ⟨y, hy⟩)‖ := by
        congr 1
        rw [trigPolyMap_apply, ← Finset.sum_coe_sort F]
        dsimp [T]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        simp only [a', ξ.2, ↓reduceDIte]
        ring
      have hsup : ‖T a (j, ⟨y, hy⟩)‖ ≤
          Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖) :=
        Finset.le_sup' (fun x : X ↦ ‖T a (j, x)‖) (Finset.mem_univ (⟨y, hy⟩ : X))
      exact hy_norm.trans (hval ▸ mul_le_mul_of_nonneg_left hsup hC)
    have hsum_P : (Fintype.card J : ℝ)⁻¹ * (∑ j : J, P_j j) ≤
        C * (Fintype.card J : ℝ)⁻¹ *
          (∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖)) := by
      calc (Fintype.card J : ℝ)⁻¹ * (∑ j : J, P_j j)
          ≤ (Fintype.card J : ℝ)⁻¹ *
              (∑ j : J, C * Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hP_le j)
              (inv_pos.mpr hJcard_pos).le
        _ = C * (Fintype.card J : ℝ)⁻¹ *
              (∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖)) := by
            rw [← Finset.mul_sum]; ring
    have hB_int : B * ∫ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ)‖ ∂haarMeasure F ≤
        B₁ * ((C * (Fintype.card J : ℝ)⁻¹ *
          ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖)) +
          (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖) :=
      mul_le_mul hB_le (hint_le.trans (add_le_add hsum_P le_rfl))
        (integral_nonneg fun _ ↦ norm_nonneg _) hB₁_nonneg
    have hcomb := hrand.trans hB_int
    have htail : (2 * Real.pi * B₁ / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖ ≤
        η * ∑ ξ : F, ‖a ξ‖ :=
      mul_le_mul_of_nonneg_right hpi_B₁ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have h1sub : (1 - η) * ∑ ξ : F, ‖a ξ‖ ≤
        C * B₁ * (Fintype.card J : ℝ)⁻¹ *
          ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖) := by
      have hB_exp : B₁ * ((C * (Fintype.card J : ℝ)⁻¹ *
            ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖)) +
            (2 * Real.pi / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖) =
          C * B₁ * (Fintype.card J : ℝ)⁻¹ *
            (∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖)) +
            (2 * Real.pi * B₁ / (L : ℝ)) * ∑ ξ : F, ‖a ξ‖ := by ring
      rw [hB_exp] at hcomb
      have h1 : ∑ ξ : F, ‖a ξ‖ ≤
          C * B₁ * (Fintype.card J : ℝ)⁻¹ *
            (∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖)) +
            η * ∑ ξ : F, ‖a ξ‖ :=
        hcomb.trans (add_le_add le_rfl htail)
      rw [sub_mul, one_mul]
      linarith
    calc ∑ ξ : F, ‖a ξ‖ = (1 - η)⁻¹ * ((1 - η) * ∑ ξ : F, ‖a ξ‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1η.ne', one_mul]
      _ ≤ (1 - η)⁻¹ * (C * B₁ * (Fintype.card J : ℝ)⁻¹ *
            ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖T a (j, x)‖)) :=
          mul_le_mul_of_nonneg_left h1sub (inv_pos.mpr h1η).le
      _ = N (T a) := by dsimp [N, K_B]; rw [div_eq_mul_inv]; ring
  let e : (F → ℂ) ≃ₗ[ℂ] LinearMap.range T := LinearEquiv.ofInjective T hT_inj
  let f_c : LinearMap.range T →ₗ[ℂ] ℂ :=
    { toFun v := ∑ ξ : F, ω ξ.1 * (e.symm v ξ)
      map_add' u v := by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' c v := by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ ↦ by ring }
  let f_p : (J × X → ℂ) →ₗ.[ℝ] ℝ :=
    { domain := (LinearMap.range T).restrictScalars ℝ
      toFun := Complex.reCLM.toLinearMap.comp (f_c.restrictScalars ℝ) }
  have hf_p : ∀ v : f_p.domain, f_p v ≤ N v.1 := fun v ↦ by
    let v' : LinearMap.range T := ⟨v.1, v.2⟩
    let a : F → ℂ := e.symm v'
    have hTa : T a = v.1 := by
      have := e.apply_symm_apply v'
      simp [e, a, v']
    have hre_le : f_p v ≤ ‖f_c v'‖ := Complex.re_le_norm _
    have hfc_le : ‖f_c v'‖ ≤ ∑ ξ : F, ‖a ξ‖ := by
      dsimp [f_c]
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun ξ _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hω ξ.1 ξ.2)
    exact hre_le.trans (hfc_le.trans ((h_dom a).trans_eq (congrArg N hTa)))
  obtain ⟨g_r, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f_p N hN_hom hN_add hf_p
  let g_c : (J × X → ℂ) →ₗ[ℂ] ℂ :=
    { toFun v := (g_r v : ℂ) - Complex.I * (g_r (Complex.I • v) : ℂ)
      map_add' u v := by
        rw [g_r.map_add, smul_add, g_r.map_add]
        push_cast; ring
      map_smul' c v := by
        have h1 : c • v = c.re • v + c.im • (Complex.I • v) := by
          ext p
          rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
          change c * v p = (c.re : ℂ) * v p + (c.im : ℂ) * (Complex.I * v p)
          calc c * v p = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * v p := by
                rw [Complex.re_add_im]
            _ = (c.re : ℂ) * v p + (c.im : ℂ) * (Complex.I * v p) := by ring
        have h2 : Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
          ext p
          rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
            Pi.smul_apply]
          change Complex.I * (c * v p) = ((-c.im : ℝ) : ℂ) * v p + (c.re : ℂ) * (Complex.I * v p)
          calc Complex.I * (c * v p) =
                Complex.I * (((c.re : ℂ) + (c.im : ℂ) * Complex.I) * v p) := by
                rw [Complex.re_add_im]
            _ = ((-c.im : ℝ) : ℂ) * v p + (c.re : ℂ) * (Complex.I * v p) := by
                push_cast; linear_combination Complex.I_sq * (c.im : ℂ) * v p
        rw [h2, h1, g_r.map_add, g_r.map_add, g_r.map_smul, g_r.map_smul,
          g_r.map_smul, g_r.map_smul]
        apply Complex.ext
        · simp [smul_eq_mul]
        · simp [smul_eq_mul] }
  have hg_c_ext : ∀ a : F → ℂ, g_c (T a) = ∑ ξ : F, ω ξ.1 * a ξ := fun a ↦ by
    have hTa : T a ∈ f_p.domain := LinearMap.mem_range_self T a
    have hITa : Complex.I • T a ∈ f_p.domain := by
      rw [← map_smul]; exact LinearMap.mem_range_self T (Complex.I • a)
    have hgr1 : g_r (T a) = (∑ ξ : F, ω ξ.1 * a ξ).re := by
      have := hg_ext ⟨T a, hTa⟩
      have hfa : f_p ⟨T a, hTa⟩ = (∑ ξ : F, ω ξ.1 * a ξ).re := by
        change (f_c ⟨T a, hTa⟩).re = (∑ ξ : F, ω ξ.1 * a ξ).re
        congr 1
        dsimp [f_c]
        refine Finset.sum_congr rfl fun ξ _ ↦ congrArg _ ?_
        have heq : (⟨T a, hTa⟩ : LinearMap.range T) = e a := rfl
        rw [heq, e.symm_apply_apply]
      exact this.trans hfa
    have hgr2 : g_r (Complex.I • T a) = -(∑ ξ : F, ω ξ.1 * a ξ).im := by
      have := hg_ext ⟨Complex.I • T a, hITa⟩
      have hfa : f_p ⟨Complex.I • T a, hITa⟩ = -(∑ ξ : F, ω ξ.1 * a ξ).im := by
        change (f_c ⟨Complex.I • T a, hITa⟩).re = _
        have heq : (⟨Complex.I • T a, hITa⟩ : LinearMap.range T) = e (Complex.I • a) := by
          ext p; simp [e]
        rw [show f_c ⟨Complex.I • T a, hITa⟩ = Complex.I * f_c (e a) by
          rw [heq, e.map_smul Complex.I a, f_c.map_smul, smul_eq_mul]]
        have hfe : f_c (e a) = ∑ ξ : F, ω ξ.1 * a ξ := by
          dsimp [f_c]
          refine Finset.sum_congr rfl fun ξ _ ↦ congrArg _ (congrFun (e.symm_apply_apply a) ξ)
        rw [hfe, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
      exact this.trans hfa
    dsimp [g_c]
    rw [hgr1, hgr2]
    apply Complex.ext <;> simp
  have hg_c_norm : ∀ v, ‖g_c v‖ ≤ N v := fun v ↦ by
    by_cases hv : g_c v = 0
    · rw [hv, norm_zero]; exact hN_nonneg v
    · let u : ℂ := starRingEnd ℂ (g_c v) / (‖g_c v‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hv)]
      have hug : u * g_c v = (‖g_c v‖ : ℂ) := by
        dsimp [u]
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff (Complex.ofReal_ne_zero.mpr
          (norm_ne_zero_iff.mpr hv))]
        ring
      have hre : ‖g_c v‖ = g_r (u • v) := by
        have h1 : ‖g_c v‖ = (g_c (u • v)).re := by
          rw [g_c.map_smul, smul_eq_mul, hug, Complex.ofReal_re]
        have h2 : (g_c (u • v)).re = g_r (u • v) := by
          dsimp [g_c]; simp
        exact h1.trans h2
      rw [hre]
      exact (hg_le (u • v)).trans_eq (hN_unit u hu_norm v)
  let m : J → X → ℂ := fun j x ↦ ((Fintype.card J : ℝ) : ℂ) * g_c (Pi.single (j, x) (1 : ℂ))
  have hgc_repr : ∀ v : J × X → ℂ,
      g_c v = ((Fintype.card J : ℝ)⁻¹ : ℂ) * ∑ j : J, ∑ x : X, m j x * v (j, x) := fun v ↦ by
    have hv_eq : v = ∑ j : J, ∑ x : X, v (j, x) • Pi.single (j, x) (1 : ℂ) := by
      ext ⟨j', x'⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single j']
      · rw [Finset.sum_eq_single x']
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro hx; exact absurd (Finset.mem_univ x') hx
      · intro j _ hj
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [hj.symm]
      · intro hj; exact absurd (Finset.mem_univ j') hj
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [m]
    field_simp [hJcard_pos.ne']
  have hm_bd : ∀ j₀ : J, ∑ x : X, ‖m j₀ x‖ ≤ K_B := fun j₀ ↦ by
    let v₀ : J × X → ℂ := fun p ↦
      if p.1 = j₀ then (if m j₀ p.2 = 0 then 0 else starRingEnd ℂ (m j₀ p.2) / (‖m j₀ p.2‖ : ℂ))
      else 0
    have hv₀_bd : ∀ p : J × X, ‖v₀ p‖ ≤ 1 := fun ⟨j, x⟩ ↦ by
      dsimp [v₀]
      by_cases hj : j = j₀
      · simp only [hj, ↓reduceIte]
        by_cases hm : m j₀ x = 0
        · simp [hm]
        · simp only [hm, ↓reduceIte, norm_div, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hm), le_rfl]
      · simp [hj]
    have hNv₀ : N v₀ ≤ K_B * (Fintype.card J : ℝ)⁻¹ := by
      dsimp [N]
      refine (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg hK_B (inv_pos.mpr hJcard_pos).le)).trans_eq (mul_one _)
      calc ∑ j : J, Finset.univ.sup' hXuniv (fun x : X ↦ ‖v₀ (j, x)‖)
          ≤ ∑ j : J, if j = j₀ then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sup'_le hXuniv _ fun x _ ↦ ?_
            by_cases hj : j = j₀
            · subst hj; simpa using hv₀_bd (j, x)
            · simp [v₀, hj]
        _ = 1 := by simp
    have hg_v₀ : g_c v₀ = (((Fintype.card J : ℝ)⁻¹ * ∑ x : X, ‖m j₀ x‖ : ℝ) : ℂ) := by
      rw [hgc_repr v₀]
      have hinner : ∑ j : J, ∑ x : X, m j x * v₀ (j, x) =
          ((∑ x : X, ‖m j₀ x‖ : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single j₀]
        · push_cast
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp [v₀]
          simp only [↓reduceIte]
          by_cases hm : m j₀ x = 0
          · simp [hm]
          · simp only [hm, ↓reduceIte]
            rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
              Complex.ofReal_mul, mul_div_cancel_right₀ _
                (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hm))]
        · intro j _ hj
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          simp [v₀, hj]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      rw [hinner]
      push_cast; rfl
    have hnorm_v₀ : (Fintype.card J : ℝ)⁻¹ * ∑ x : X, ‖m j₀ x‖ ≤ N v₀ := by
      have : (Fintype.card J : ℝ)⁻¹ * ∑ x : X, ‖m j₀ x‖ ≤ ‖g_c v₀‖ := by
        rw [hg_v₀, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_pos.mpr hJcard_pos).le
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]
      exact this.trans (hg_c_norm v₀)
    have hmul := hnorm_v₀.trans hNv₀
    rw [mul_comm K_B] at hmul
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hJcard_pos)).mp hmul
  let μ : UnitAddTorus F → X → ℂ := fun t x ↦ m (cellPoint F L hL t) x
  refine ⟨μ, fun x ↦ (measurable_of_finite fun j ↦ m j x).comp (measurable_cellPoint F L hL),
    fun t ↦ hm_bd (cellPoint F L hL t), fun ξ ↦ ?_⟩
  let aξ : F → ℂ := Pi.single ξ (1 : ℂ)
  have hTa : g_c (T aξ) = ω ξ.1 := by
    rw [hg_c_ext aξ, Finset.sum_eq_single ξ]
    · simp [aξ]
    · intro η _ hη; simp [aξ, hη]
    · intro hξ; exact absurd (Finset.mem_univ ξ) hξ
  let approx : J → ℂ := fun j ↦
    steinhausCoord F (cubeCorner F L j) ξ.1 * ∑ x : X, m j x * mFourier ξ.1 x.1
  have happrox_eq : ∫ t : UnitAddTorus F, approx (cellPoint F L hL t) ∂haarMeasure F =
      ω ξ.1 := by
    rw [integral_comp_cellPoint F hL approx, Complex.real_smul, ← hTa, hgc_repr (T aξ),
      Complex.ofReal_inv]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [approx]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hTx : T aξ (j, x) = steinhausCoord F (cubeCorner F L j) ξ.1 * mFourier ξ.1 x.1 := by
      change (∑ η : F, aξ η * steinhausCoord F (cubeCorner F L j) η.1 * mFourier η.1 x.1) = _
      rw [Finset.sum_eq_single ξ]
      · simp [aξ]
      · intro η _ hη; simp [aξ, hη]
      · intro hξ; exact absurd (Finset.mem_univ ξ) hξ
    rw [hTx]; ring
  have hint_true : Integrable (fun t : UnitAddTorus F ↦
      steinhausCoord F t ξ.1 * ∑ x : X, μ t x * mFourier ξ.1 x.1) (haarMeasure F) := by
    have hmeas : Measurable (fun t : UnitAddTorus F ↦
        steinhausCoord F t ξ.1 * ∑ x : X, μ t x * mFourier ξ.1 x.1) :=
      (continuous_steinhausCoord F ξ.1).measurable.mul
        ((measurable_of_finite (fun j : J ↦ ∑ x : X, m j x * mFourier ξ.1 x.1)).comp
          (measurable_cellPoint F L hL))
    refine (integrable_const K_B).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_steinhausCoord_of_mem t ξ.2, one_mul]
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ x : X, ‖μ t x * mFourier ξ.1 x.1‖
        = ∑ x : X, ‖m (cellPoint F L hL t) x‖ := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
      _ ≤ K_B := hm_bd (cellPoint F L hL t)
  have hint_app : Integrable (fun t : UnitAddTorus F ↦ approx (cellPoint F L hL t))
      (haarMeasure F) := by
    have hmeas : Measurable (fun t : UnitAddTorus F ↦ approx (cellPoint F L hL t)) :=
      (measurable_of_finite approx).comp (measurable_cellPoint F L hL)
    refine (integrable_const K_B).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    dsimp [approx]
    rw [norm_mul, norm_steinhausCoord_of_mem _ ξ.2, one_mul]
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ x : X, ‖m (cellPoint F L hL t) x * mFourier ξ.1 x.1‖
        = ∑ x : X, ‖m (cellPoint F L hL t) x‖ := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
      _ ≤ K_B := hm_bd (cellPoint F L hL t)
  calc ‖(∫ t : UnitAddTorus F,
          steinhausCoord F t ξ.1 * ∑ x : X, μ t x * mFourier ξ.1 x.1
          ∂haarMeasure F) - ω ξ.1‖
      = ‖∫ t : UnitAddTorus F,
          (steinhausCoord F t ξ.1 - steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ.1) *
            (∑ x : X, μ t x * mFourier ξ.1 x.1) ∂haarMeasure F‖ := by
        rw [← happrox_eq, ← integral_sub hint_true hint_app]
        congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp [approx, μ]; ring
    _ ≤ ∫ t : UnitAddTorus F,
          ‖(steinhausCoord F t ξ.1 - steinhausCoord F (cubeCorner F L (cellPoint F L hL t)) ξ.1) *
            (∑ x : X, μ t x * mFourier ξ.1 x.1)‖ ∂haarMeasure F :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _t : UnitAddTorus F, (2 * Real.pi / (L : ℝ)) * K_B ∂haarMeasure F := by
        refine integral_mono (hint_true.sub hint_app |>.congr (ae_of_all _ fun _ ↦ by
          dsimp [approx, μ]; ring) |>.norm) (integrable_const _) fun t ↦ ?_
        rw [norm_mul]
        have hsum_le : ‖∑ x : X, μ t x * mFourier ξ.1 x.1‖ ≤ K_B := by
          refine (norm_sum_le Finset.univ _).trans ?_
          calc ∑ x : X, ‖μ t x * mFourier ξ.1 x.1‖
              = ∑ x : X, ‖m (cellPoint F L hL t) x‖ := Finset.sum_congr rfl fun x _ ↦ by
                  rw [norm_mul, norm_mFourier_apply, mul_one]
            _ ≤ K_B := hm_bd _
        exact mul_le_mul (norm_steinhausCoord_sub_cubeCorner_le F hL t ξ) hsum_le
          (norm_nonneg _) (by positivity)
    _ = 2 * Real.pi * K_B / (L : ℝ) := by simp; ring
    _ ≤ ε := hL_bound

/-- **Discretized Hahn–Banach extraction for Steinhaus random Sidon sets**: specialization of
`UnitAddTorus.exists_steinhaus_hahn_banach_weights_general` to net constant `2`, inflation
parameter `1 / 4`, and approximation tolerance `1 / 16`. -/
theorem exists_steinhaus_hahn_banach_weights {d : Type*} [Fintype d]
    {S : Set (d → ℤ)} {B : ℝ} (hS : IsSteinhausRandomSidonWith S B)
    {F : Finset (d → ℤ)} (hF : (F : Set (d → ℤ)) ⊆ S)
    {D : Finset (UnitAddTorus d)} (hD : D.Nonempty)
    (hgrid : ∀ a : (d → ℤ) → ℂ,
      ∃ y ∈ D, ‖trigPolyMap F a‖ ≤ 2 * ‖trigPolyMap F a y‖)
    (ω : (d → ℤ) → ℂ) (hω : ∀ ξ ∈ F, ‖ω ξ‖ ≤ 1) :
    ∃ μ : UnitAddTorus F → ↥D → ℂ,
      (∀ x : ↥D, Measurable fun t : UnitAddTorus F ↦ μ t x) ∧
      (∀ t : UnitAddTorus F, ∑ x : ↥D, ‖μ t x‖ ≤ (8 / 3 : ℝ) * max B 1) ∧
      ∀ ξ : F, ‖(∫ t : UnitAddTorus F,
        steinhausCoord F t ξ.1 * (∑ x : ↥D, μ t x * mFourier ξ.1 x.1)
        ∂haarMeasure F) - ω ξ.1‖ ≤ 1 / 16 := by
  obtain ⟨μ, hmeas, hnorm, herr⟩ := exists_steinhaus_hahn_banach_weights_general
    hS hF hD (C := 2) (by norm_num) hgrid
    (η := 1 / 4) (ε := 1 / 16) (by norm_num) (by norm_num) (by norm_num) ω hω
  refine ⟨μ, hmeas, fun t ↦ (hnorm t).trans ?_, herr⟩
  have hmax : max B 0 ≤ max B 1 :=
    max_le (le_max_left B 1) (zero_le_one.trans (le_max_right B 1))
  have hcoeff : (2 : ℝ) / (1 - 1 / 4) = 8 / 3 := by norm_num
  rw [hcoeff]
  exact mul_le_mul_of_nonneg_left hmax (by norm_num)

end HahnBanachWeights

section SteinhausRieszKernel

private def sgn3 : Fin 3 → ℤ := ![-1, 0, 1]

private lemma injective_sgn3 : Function.Injective sgn3 := by decide

/-- Ternary frequency vector `ι → ℤ` taking values in `{-1, 0, 1}` corresponding to
`ε : ι → Fin 3`. -/
@[expose] def steinhausRieszFreq {ι : Type*} (ε : ι → Fin 3) : ι → ℤ :=
  fun ξ ↦ ![-1, 0, 1] (ε ξ)

/-- Definitional unfolding of `UnitAddTorus.steinhausRieszFreq`. -/
theorem steinhausRieszFreq_def {ι : Type*} (ε : ι → Fin 3) :
    steinhausRieszFreq ε = fun ξ ↦ ![-1, 0, 1] (ε ξ) := rfl

@[simp, grind =]
theorem steinhausRieszFreq_apply_zero {ι : Type*} (ε : ι → Fin 3) {ξ : ι} (h : ε ξ = 0) :
    steinhausRieszFreq ε ξ = -1 := by simp [steinhausRieszFreq, h]

@[simp, grind =]
theorem steinhausRieszFreq_apply_one {ι : Type*} (ε : ι → Fin 3) {ξ : ι} (h : ε ξ = 1) :
    steinhausRieszFreq ε ξ = 0 := by simp [steinhausRieszFreq, h]

@[simp, grind =]
theorem steinhausRieszFreq_apply_two {ι : Type*} (ε : ι → Fin 3) {ξ : ι} (h : ε ξ = 2) :
    steinhausRieszFreq ε ξ = 1 := by simp [steinhausRieszFreq, h]

/-- Injectivity of `UnitAddTorus.steinhausRieszFreq`. -/
theorem steinhausRieszFreq_injective {ι : Type*} :
    Function.Injective (@steinhausRieszFreq ι) := by
  intro ε₁ ε₂ h
  funext ξ
  exact injective_sgn3 (congrFun h ξ)

/-- Number of nonzero coordinates (`ε ξ ≠ 1`) of a ternary frequency pattern `ε : ι → Fin 3`. -/
@[expose] def steinhausRieszSupportCard {ι : Type*} [Fintype ι] (ε : ι → Fin 3) : ℕ :=
  (Finset.univ.filter fun ξ : ι ↦ ε ξ ≠ 1).card

/-- Definitional unfolding of `UnitAddTorus.steinhausRieszSupportCard`. -/
theorem steinhausRieszSupportCard_def {ι : Type*} [Fintype ι] (ε : ι → Fin 3) :
    steinhausRieszSupportCard ε = (Finset.univ.filter fun ξ : ι ↦ ε ξ ≠ 1).card := rfl

private noncomputable def rieszR1 {ι : Type*} [Fintype ι] (r : ℝ)
    (u : UnitAddTorus ι) : ℝ :=
  ∏ ξ : ι, (1 + r * (fourier 1 (u ξ)).re)

private noncomputable def rieszR2 {ι : Type*} [Fintype ι] (r : ℝ)
    (u : UnitAddTorus ι) : ℝ :=
  ∏ ξ : ι, (1 + r * (fourier 1 (u ξ)).im)

/-- Steinhaus Riesz product kernel
$K_r(u) = r^{-1}\bigl((R_1(u) - 1) + i(R_2(u) - 1)\bigr)$ on `UnitAddTorus ι`. -/
@[expose] noncomputable def steinhausRieszKernel {ι : Type*} [Fintype ι] (r : ℝ)
    (u : UnitAddTorus ι) : ℂ :=
  ((r⁻¹ : ℝ) : ℂ) *
    ((((∏ ξ : ι, (1 + r * (fourier 1 (u ξ)).re)) - 1 : ℝ) : ℂ) +
      Complex.I * (((∏ ξ : ι, (1 + r * (fourier 1 (u ξ)).im)) - 1 : ℝ) : ℂ))

/-- Definitional unfolding of `UnitAddTorus.steinhausRieszKernel`. -/
theorem steinhausRieszKernel_def {ι : Type*} [Fintype ι] (r : ℝ)
    (u : UnitAddTorus ι) :
    steinhausRieszKernel r u =
      ((r⁻¹ : ℝ) : ℂ) *
        ((((∏ ξ : ι, (1 + r * (fourier 1 (u ξ)).re)) - 1 : ℝ) : ℂ) +
          Complex.I * (((∏ ξ : ι, (1 + r * (fourier 1 (u ξ)).im)) - 1 : ℝ) : ℂ)) := rfl

/-- Continuity of `UnitAddTorus.steinhausRieszKernel` on `UnitAddTorus ι`. -/
theorem continuous_steinhausRieszKernel {ι : Type*} [Fintype ι] (r : ℝ) :
    Continuous (steinhausRieszKernel (ι := ι) r) := by
  have h1 : Continuous (rieszR1 (ι := ι) r) := by
    refine continuous_finsetProd Finset.univ fun ξ _ ↦ Continuous.add continuous_const ?_
    exact continuous_const.mul (Complex.continuous_re.comp
      ((fourier 1).continuous.comp (continuous_apply ξ)))
  have h2 : Continuous (rieszR2 (ι := ι) r) := by
    refine continuous_finsetProd Finset.univ fun ξ _ ↦ Continuous.add continuous_const ?_
    exact continuous_const.mul (Complex.continuous_im.comp
      ((fourier 1).continuous.comp (continuous_apply ξ)))
  exact continuous_const.mul ((Complex.continuous_ofReal.comp (h1.sub continuous_const)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (h2.sub continuous_const))))

private lemma rieszR1_nonneg (ι : Type*) [Fintype ι] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (u : UnitAddTorus ι) : 0 ≤ rieszR1 r u := by
  refine Finset.prod_nonneg fun ξ _ ↦ ?_
  have hre : -1 ≤ (fourier 1 (u ξ)).re := by
    have hnorm : |(fourier 1 (u ξ)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [fourier_apply, Circle.norm_coe])
    linarith [(abs_le.mp hnorm).1]
  nlinarith

private lemma rieszR2_nonneg (ι : Type*) [Fintype ι] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (u : UnitAddTorus ι) : 0 ≤ rieszR2 r u := by
  refine Finset.prod_nonneg fun ξ _ ↦ ?_
  have him : -1 ≤ (fourier 1 (u ξ)).im := by
    have hnorm : |(fourier 1 (u ξ)).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans_eq (by rw [fourier_apply, Circle.norm_coe])
    linarith [(abs_le.mp hnorm).1]
  nlinarith

private lemma integral_fourier_one_addCircle :
    ∫ θ : UnitAddCircle, fourier 1 θ ∂AddCircle.haarAddCircle = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (fun t ↦ fourier_add_half_inv_index one_ne_zero one_pos t)

private lemma integral_rieszR1 (ι : Type*) [Fintype ι] (r : ℝ) :
    ∫ u : UnitAddTorus ι, rieszR1 r u ∂haarMeasure ι = 1 := by
  simp only [rieszR1, haarMeasure_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (_ : ι) (θ : UnitAddCircle) ↦ 1 + r * (fourier 1 θ).re)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  have hint : Integrable (fun θ : UnitAddCircle ↦ (fourier 1 θ).re) AddCircle.haarAddCircle :=
    (Complex.continuous_re.comp (fourier 1).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : ∫ θ : UnitAddCircle, (fourier 1 θ).re ∂AddCircle.haarAddCircle = 0 := by
    change ∫ θ, RCLike.re (fourier 1 θ) ∂AddCircle.haarAddCircle = 0
    rw [integral_re ((fourier 1).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), integral_fourier_one_addCircle]
    simp
  rw [integral_add (integrable_const _) (hint.const_mul r), integral_const_mul, hre, mul_zero,
    add_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma integral_rieszR2 (ι : Type*) [Fintype ι] (r : ℝ) :
    ∫ u : UnitAddTorus ι, rieszR2 r u ∂haarMeasure ι = 1 := by
  simp only [rieszR2, haarMeasure_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (_ : ι) (θ : UnitAddCircle) ↦ 1 + r * (fourier 1 θ).im)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  have hint : Integrable (fun θ : UnitAddCircle ↦ (fourier 1 θ).im) AddCircle.haarAddCircle :=
    (Complex.continuous_im.comp (fourier 1).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have him : ∫ θ : UnitAddCircle, (fourier 1 θ).im ∂AddCircle.haarAddCircle = 0 := by
    have hf : Integrable (fourier 1 : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
      (fourier (T := (1 : ℝ)) 1).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show (fun θ : UnitAddCircle ↦ (fourier 1 θ).im) =
        fun θ ↦ Complex.imCLM (fourier 1 θ) from rfl,
      Complex.imCLM.integral_comp_comm hf, integral_fourier_one_addCircle]
    simp
  rw [integral_add (integrable_const _) (hint.const_mul r), integral_const_mul, him, mul_zero,
    add_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- $L^1$ bound for the Steinhaus Riesz product kernel:
`∫ u, ‖steinhausRieszKernel r u‖ ∂haarMeasure ι ≤ 4 / r` whenever `0 < r ≤ 1`. -/
theorem integral_norm_steinhausRieszKernel_le {ι : Type*} [Fintype ι] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ u : UnitAddTorus ι, ‖steinhausRieszKernel r u‖ ∂haarMeasure ι ≤ 4 / r := by
  have hint : Integrable (fun u : UnitAddTorus ι ↦
      r⁻¹ * ((rieszR1 r u + 1) + (rieszR2 r u + 1))) (haarMeasure ι) := by
    have hcont : Continuous (fun u : UnitAddTorus ι ↦
        r⁻¹ * ((rieszR1 r u + 1) + (rieszR2 r u + 1))) := by
      have h1 : Continuous (rieszR1 (ι := ι) r) :=
        continuous_finsetProd Finset.univ fun ξ _ ↦ Continuous.add continuous_const
          (continuous_const.mul (Complex.continuous_re.comp
            ((fourier 1).continuous.comp (continuous_apply ξ))))
      have h2 : Continuous (rieszR2 (ι := ι) r) :=
        continuous_finsetProd Finset.univ fun ξ _ ↦ Continuous.add continuous_const
          (continuous_const.mul (Complex.continuous_im.comp
            ((fourier 1).continuous.comp (continuous_apply ξ))))
      exact continuous_const.mul ((h1.add continuous_const).add (h2.add continuous_const))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt (u : UnitAddTorus ι) :
      ‖steinhausRieszKernel r u‖ ≤ r⁻¹ * ((rieszR1 r u + 1) + (rieszR2 r u + 1)) := by
    change ‖((r⁻¹ : ℝ) : ℂ) * (((rieszR1 r u - 1 : ℝ) : ℂ) +
      Complex.I * ((rieszR2 r u - 1 : ℝ) : ℂ))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hr0).le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hr0).le
    have hadd := norm_add_le ((rieszR1 r u - 1 : ℝ) : ℂ)
      (Complex.I * ((rieszR2 r u - 1 : ℝ) : ℂ))
    rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at hadd
    have h1 : |rieszR1 r u - 1| ≤ rieszR1 r u + 1 :=
      abs_le.mpr ⟨by linarith [rieszR1_nonneg ι hr0.le hr1 u], by linarith⟩
    have h2 : |rieszR2 r u - 1| ≤ rieszR2 r u + 1 :=
      abs_le.mpr ⟨by linarith [rieszR2_nonneg ι hr0.le hr1 u], by linarith⟩
    exact hadd.trans (add_le_add h1 h2)
  have hmono : ∫ u : UnitAddTorus ι, ‖steinhausRieszKernel r u‖ ∂haarMeasure ι ≤
      ∫ u : UnitAddTorus ι, r⁻¹ * ((rieszR1 r u + 1) + (rieszR2 r u + 1)) ∂haarMeasure ι :=
    integral_mono ((continuous_steinhausRieszKernel r).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hint hpt
  have h1c : Continuous (rieszR1 (ι := ι) r) :=
    continuous_finsetProd Finset.univ fun ξ _ ↦ Continuous.add continuous_const
      (continuous_const.mul (Complex.continuous_re.comp
        ((fourier 1).continuous.comp (continuous_apply ξ))))
  have h2c : Continuous (rieszR2 (ι := ι) r) :=
    continuous_finsetProd Finset.univ fun ξ _ ↦ Continuous.add continuous_const
      (continuous_const.mul (Complex.continuous_im.comp
        ((fourier 1).continuous.comp (continuous_apply ξ))))
  have hi1 : Integrable (rieszR1 (ι := ι) r) (haarMeasure ι) :=
    h1c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (rieszR2 (ι := ι) r) (haarMeasure ι) :=
    h2c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hmono.trans_eq ?_
  rw [integral_const_mul]
  have hA : ∫ u : UnitAddTorus ι, (rieszR1 r u + 1) ∂haarMeasure ι =
      ∫ u : UnitAddTorus ι, rieszR1 r u ∂haarMeasure ι + 1 := by
    rw [integral_add hi1 (integrable_const _), integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hB : ∫ u : UnitAddTorus ι, (rieszR2 r u + 1) ∂haarMeasure ι =
      ∫ u : UnitAddTorus ι, rieszR2 r u ∂haarMeasure ι + 1 := by
    rw [integral_add hi2 (integrable_const _), integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hAB : ∫ u : UnitAddTorus ι, ((rieszR1 r u + 1) + (rieszR2 r u + 1)) ∂haarMeasure ι =
      (∫ u : UnitAddTorus ι, (rieszR1 r u + 1) ∂haarMeasure ι) +
        ∫ u : UnitAddTorus ι, (rieszR2 r u + 1) ∂haarMeasure ι :=
    integral_add (hi1.add (integrable_const _)) (hi2.add (integrable_const _))
  rw [hAB, hA, hB, integral_rieszR1, integral_rieszR2]
  ring

private noncomputable def cR1 (r : ℝ) : Fin 3 → ℂ :=
  ![((r / 2 : ℝ) : ℂ), 1, ((r / 2 : ℝ) : ℂ)]

private noncomputable def cR2 (r : ℝ) : Fin 3 → ℂ :=
  ![Complex.I * ((r / 2 : ℝ) : ℂ), 1, -(Complex.I * ((r / 2 : ℝ) : ℂ))]

/-- Fourier coefficient of `UnitAddTorus.steinhausRieszKernel` at the ternary frequency pattern
`ε : ι → Fin 3`. -/
@[expose] noncomputable def steinhausRieszCoeff {ι : Type*} [Fintype ι] (r : ℝ)
    (ε : ι → Fin 3) : ℂ :=
  if ε = (fun _ ↦ 1) then 0
  else
    ((r⁻¹ : ℝ) : ℂ) *
      ((∏ ξ : ι, ![((r / 2 : ℝ) : ℂ), 1, ((r / 2 : ℝ) : ℂ)] (ε ξ)) +
        Complex.I *
          (∏ ξ : ι,
            ![Complex.I * ((r / 2 : ℝ) : ℂ), 1, -(Complex.I * ((r / 2 : ℝ) : ℂ))] (ε ξ)))

/-- Definitional unfolding of `UnitAddTorus.steinhausRieszCoeff`. -/
theorem steinhausRieszCoeff_def {ι : Type*} [Fintype ι] (r : ℝ) (ε : ι → Fin 3) :
    steinhausRieszCoeff r ε =
      if ε = (fun _ ↦ 1) then 0
      else
        ((r⁻¹ : ℝ) : ℂ) *
          ((∏ ξ : ι, ![((r / 2 : ℝ) : ℂ), 1, ((r / 2 : ℝ) : ℂ)] (ε ξ)) +
            Complex.I *
              (∏ ξ : ι,
                ![Complex.I * ((r / 2 : ℝ) : ℂ), 1, -(Complex.I * ((r / 2 : ℝ) : ℂ))]
                  (ε ξ))) := rfl

/-- Exact trigonometric expansion of `UnitAddTorus.steinhausRieszKernel r u` over `ι → Fin 3`. -/
theorem steinhausRieszKernel_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ)
    (u : UnitAddTorus ι) :
    steinhausRieszKernel r u =
      ∑ ε : ι → Fin 3, steinhausRieszCoeff r ε * mFourier (steinhausRieszFreq ε) u := by
  have hs0 : sgn3 0 = -1 := rfl
  have hs1 : sgn3 1 = 0 := rfl
  have hs2 : sgn3 2 = 1 := rfl
  have hc10 : cR1 r 0 = ((r / 2 : ℝ) : ℂ) := rfl
  have hc11 : cR1 r 1 = 1 := rfl
  have hc12 : cR1 r 2 = ((r / 2 : ℝ) : ℂ) := rfl
  have hc20 : cR2 r 0 = Complex.I * ((r / 2 : ℝ) : ℂ) := rfl
  have hc21 : cR2 r 1 = 1 := rfl
  have hc22 : cR2 r 2 = -(Complex.I * ((r / 2 : ℝ) : ℂ)) := rfl
  have hf1 (θ : UnitAddCircle) :
      ((1 + r * (fourier 1 θ).re : ℝ) : ℂ) = ∑ k : Fin 3, cR1 r k * fourier (sgn3 k) θ := by
    rw [Fin.sum_univ_three, hs0, hs1, hs2, hc10, hc11, hc12, fourier_zero, fourier_neg]
    have hadd : fourier 1 θ + starRingEnd ℂ (fourier 1 θ) =
        ((2 * (fourier 1 θ).re : ℝ) : ℂ) := by
      simpa using Complex.add_conj (fourier 1 θ)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hadd
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination -((r : ℂ) / 2) * hadd
  have hf2 (θ : UnitAddCircle) :
      ((1 + r * (fourier 1 θ).im : ℝ) : ℂ) = ∑ k : Fin 3, cR2 r k * fourier (sgn3 k) θ := by
    rw [Fin.sum_univ_three, hs0, hs1, hs2, hc20, hc21, hc22, fourier_zero, fourier_neg]
    have hsub : fourier 1 θ - starRingEnd ℂ (fourier 1 θ) =
        ((2 * (fourier 1 θ).im : ℝ) : ℂ) * Complex.I := by
      simpa using Complex.sub_conj (fourier 1 θ)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hsub
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination ((r : ℂ) / 2) * Complex.I * hsub +
      ((r : ℂ) * ((fourier 1 θ).im : ℂ)) * Complex.I_sq
  have hR1 : (rieszR1 r u : ℂ) =
      ∑ ε : ι → Fin 3, (∏ ξ : ι, cR1 r (ε ξ)) * mFourier (steinhausRieszFreq ε) u := by
    change ((∏ ξ : ι, (1 + r * (fourier 1 (u ξ)).re) : ℝ) : ℂ) = _
    rw [Complex.ofReal_prod]
    simp_rw [hf1, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    simp only [mFourier, ContinuousMap.coe_mk, steinhausRieszFreq, sgn3, Finset.prod_mul_distrib]
  have hR2 : (rieszR2 r u : ℂ) =
      ∑ ε : ι → Fin 3, (∏ ξ : ι, cR2 r (ε ξ)) * mFourier (steinhausRieszFreq ε) u := by
    change ((∏ ξ : ι, (1 + r * (fourier 1 (u ξ)).im) : ℝ) : ℂ) = _
    rw [Complex.ofReal_prod]
    simp_rw [hf2, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    simp only [mFourier, ContinuousMap.coe_mk, steinhausRieszFreq, sgn3, Finset.prod_mul_distrib]
  let ε₀ : ι → Fin 3 := fun _ ↦ 1
  have hα0 : steinhausRieszFreq ε₀ = 0 := by ext ξ; rfl
  have hm0 : mFourier (steinhausRieszFreq ε₀) u = 1 := by
    rw [hα0, mFourier_zero, ContinuousMap.one_apply]
  have hc1_0 : (∏ ξ : ι, cR1 r (ε₀ ξ)) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp [ε₀, hc11]
  have hc2_0 : (∏ ξ : ι, cR2 r (ε₀ ξ)) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp [ε₀, hc21]
  have hsub1 : (rieszR1 r u : ℂ) - 1 =
      ∑ ε : ι → Fin 3, (if ε = ε₀ then (0 : ℂ) else ∏ ξ : ι, cR1 r (ε ξ)) *
        mFourier (steinhausRieszFreq ε) u := by
    rw [hR1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ε₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ε₀)]
    simp only [↓reduceIte, zero_mul, zero_add, hc1_0, hm0, one_mul, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun ε hε ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hε)]
  have hsub2 : (rieszR2 r u : ℂ) - 1 =
      ∑ ε : ι → Fin 3, (if ε = ε₀ then (0 : ℂ) else ∏ ξ : ι, cR2 r (ε ξ)) *
        mFourier (steinhausRieszFreq ε) u := by
    rw [hR2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ε₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ε₀)]
    simp only [↓reduceIte, zero_mul, zero_add, hc2_0, hm0, one_mul, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun ε hε ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hε)]
  change ((r⁻¹ : ℝ) : ℂ) * (((rieszR1 r u - 1 : ℝ) : ℂ) +
    Complex.I * ((rieszR2 r u - 1 : ℝ) : ℂ)) = _
  push_cast
  rw [hsub1, hsub2, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  dsimp [steinhausRieszCoeff]
  by_cases hε : ε = ε₀
  · simp [hε, ε₀]
  · change _ = ((if ε = ε₀ then 0 else _) * mFourier (steinhausRieszFreq ε) u)
    rw [ite_eq_right hε, ite_eq_right hε, ite_eq_right hε, Complex.ofReal_inv]
    change _ = (((r : ℂ)⁻¹ * ((∏ ξ : ι, cR1 r (ε ξ)) +
      Complex.I * (∏ ξ : ι, cR2 r (ε ξ)))) * mFourier (steinhausRieszFreq ε) u)
    ring

/-- The constant-frequency (`supportCard = 0`) Riesz kernel coefficient vanishes. -/
theorem steinhausRieszCoeff_of_supportCard_zero {ι : Type*} [Fintype ι] (r : ℝ)
    {ε : ι → Fin 3} (h0 : steinhausRieszSupportCard ε = 0) :
    steinhausRieszCoeff r ε = 0 := by
  have heq : ε = fun _ ↦ 1 := by
    funext ξ
    by_contra hne
    have hmem : ξ ∈ Finset.univ.filter (fun ξ : ι ↦ ε ξ ≠ 1) := by
      simp [Finset.mem_filter, hne]
    have hpos : 0 < steinhausRieszSupportCard ε := Finset.card_pos.mpr ⟨ξ, hmem⟩
    omega
  simp [steinhausRieszCoeff, heq]

/-- At the positive single-coordinate pattern `Function.update (fun _ ↦ 1) η 2`, the Riesz kernel
coefficient equals `1` whenever `r ≠ 0`. -/
theorem steinhausRieszCoeff_single_two {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℝ}
    (hr : r ≠ 0) (η : ι) :
    steinhausRieszCoeff r (Function.update (fun _ ↦ 1) η 2) = 1 := by
  let ε : ι → Fin 3 := Function.update (fun _ ↦ 1) η 2
  have hne : ε ≠ fun _ ↦ 1 := fun h ↦ by
    have := congrFun h η
    simp [ε] at this
  have hprod1 : ∏ ξ : ι, cR1 r (ε ξ) = ((r / 2 : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ η)]
    have hη : cR1 r (ε η) = ((r / 2 : ℝ) : ℂ) := by simp [ε, cR1]
    have hrest : ∏ ξ ∈ Finset.univ.erase η, cR1 r (ε ξ) = 1 :=
      Finset.prod_eq_one fun ξ hξ ↦ by simp [ε, Finset.ne_of_mem_erase hξ, cR1]
    rw [hη, hrest, mul_one]
  have hprod2 : ∏ ξ : ι, cR2 r (ε ξ) = -(Complex.I * ((r / 2 : ℝ) : ℂ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ η)]
    have hη : cR2 r (ε η) = -(Complex.I * ((r / 2 : ℝ) : ℂ)) := by simp [ε, cR2]
    have hrest : ∏ ξ ∈ Finset.univ.erase η, cR2 r (ε ξ) = 1 :=
      Finset.prod_eq_one fun ξ hξ ↦ by simp [ε, Finset.ne_of_mem_erase hξ, cR2]
    rw [hη, hrest, mul_one]
  change (if ε = fun _ ↦ 1 then 0 else ((r⁻¹ : ℝ) : ℂ) *
    ((∏ ξ : ι, cR1 r (ε ξ)) + Complex.I * (∏ ξ : ι, cR2 r (ε ξ)))) = 1
  rw [ite_eq_right hne, hprod1, hprod2]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hI : Complex.I * -(Complex.I * ((r : ℂ) / 2)) = (r : ℂ) / 2 := by
    rw [mul_neg, ← mul_assoc, ← sq, Complex.I_sq]; ring
  rw [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat, hI]
  field_simp [hrC]; ring

/-- At the negative single-coordinate pattern `Function.update (fun _ ↦ 1) η 0`, the Riesz kernel
coefficient vanishes identically. -/
theorem steinhausRieszCoeff_single_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ)
    (η : ι) :
    steinhausRieszCoeff r (Function.update (fun _ ↦ 1) η 0) = 0 := by
  let ε : ι → Fin 3 := Function.update (fun _ ↦ 1) η 0
  have hne : ε ≠ fun _ ↦ 1 := fun h ↦ by
    have := congrFun h η
    simp [ε] at this
  have hprod1 : ∏ ξ : ι, cR1 r (ε ξ) = ((r / 2 : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ η)]
    have hη : cR1 r (ε η) = ((r / 2 : ℝ) : ℂ) := by simp [ε, cR1]
    have hrest : ∏ ξ ∈ Finset.univ.erase η, cR1 r (ε ξ) = 1 :=
      Finset.prod_eq_one fun ξ hξ ↦ by simp [ε, Finset.ne_of_mem_erase hξ, cR1]
    rw [hη, hrest, mul_one]
  have hprod2 : ∏ ξ : ι, cR2 r (ε ξ) = Complex.I * ((r / 2 : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ η)]
    have hη : cR2 r (ε η) = Complex.I * ((r / 2 : ℝ) : ℂ) := by simp [ε, cR2]
    have hrest : ∏ ξ ∈ Finset.univ.erase η, cR2 r (ε ξ) = 1 :=
      Finset.prod_eq_one fun ξ hξ ↦ by simp [ε, Finset.ne_of_mem_erase hξ, cR2]
    rw [hη, hrest, mul_one]
  change (if ε = fun _ ↦ 1 then 0 else ((r⁻¹ : ℝ) : ℂ) *
    ((∏ ξ : ι, cR1 r (ε ξ)) + Complex.I * (∏ ξ : ι, cR2 r (ε ξ)))) = 0
  rw [ite_eq_right hne, hprod1, hprod2]
  have hzero : ((r / 2 : ℝ) : ℂ) + Complex.I * (Complex.I * ((r / 2 : ℝ) : ℂ)) = 0 := by
    linear_combination ((r / 2 : ℝ) : ℂ) * Complex.I_sq
  rw [hzero, mul_zero]

/-- For every ternary frequency pattern `ε` with at least two nonzero coordinates
(`2 ≤ steinhausRieszSupportCard ε`), the Riesz coefficient satisfies
`‖steinhausRieszCoeff r ε‖ ≤ r / 2` when `0 < r ≤ 1`. -/
theorem norm_steinhausRieszCoeff_of_two_le_supportCard {ι : Type*} [Fintype ι] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) {ε : ι → Fin 3} (h2 : 2 ≤ steinhausRieszSupportCard ε) :
    ‖steinhausRieszCoeff r ε‖ ≤ r / 2 := by
  let S : Finset ι := Finset.univ.filter fun ξ : ι ↦ ε ξ ≠ 1
  have hne : ε ≠ fun _ ↦ 1 := fun h ↦ by
    have : steinhausRieszSupportCard ε = 0 := by simp [steinhausRieszSupportCard, h]
    omega
  have hc1_norm (k : Fin 3) : ‖cR1 r k‖ = if k = 1 then 1 else r / 2 := by
    fin_cases k <;> simp [cR1, Complex.norm_real, hr0.le]
  have hc2_norm (k : Fin 3) : ‖cR2 r k‖ = if k = 1 then 1 else r / 2 := by
    fin_cases k <;> simp [cR2, Complex.norm_real, hr0.le]
  have hp1 : ‖∏ ξ : ι, cR1 r (ε ξ)‖ = (r / 2) ^ S.card := by
    rw [norm_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ξ : ι ↦ ε ξ ≠ 1)]
    have h1 : ∏ ξ ∈ S, ‖cR1 r (ε ξ)‖ = (r / 2) ^ S.card := by
      calc ∏ ξ ∈ S, ‖cR1 r (ε ξ)‖ = ∏ _ξ ∈ S, (r / 2) := by
            refine Finset.prod_congr rfl fun ξ hξ ↦ ?_
            rw [hc1_norm, ite_eq_right (Finset.mem_filter.mp hξ).2]
        _ = (r / 2) ^ S.card := Finset.prod_const _
    have h2' : ∏ ξ ∈ Finset.univ.filter (fun ξ : ι ↦ ¬(ε ξ ≠ 1)), ‖cR1 r (ε ξ)‖ = 1 :=
      Finset.prod_eq_one fun ξ hξ ↦ by
        have hξ1 : ε ξ = 1 := not_not.mp (Finset.mem_filter.mp hξ).2
        simp [hc1_norm, hξ1]
    change (∏ ξ ∈ S, ‖cR1 r (ε ξ)‖) *
        (∏ ξ ∈ Finset.univ.filter (fun ξ : ι ↦ ¬(ε ξ ≠ 1)), ‖cR1 r (ε ξ)‖) = _
    rw [h1, h2', mul_one]
  have hp2 : ‖∏ ξ : ι, cR2 r (ε ξ)‖ = (r / 2) ^ S.card := by
    rw [norm_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ξ : ι ↦ ε ξ ≠ 1)]
    have h1 : ∏ ξ ∈ S, ‖cR2 r (ε ξ)‖ = (r / 2) ^ S.card := by
      calc ∏ ξ ∈ S, ‖cR2 r (ε ξ)‖ = ∏ _ξ ∈ S, (r / 2) := by
            refine Finset.prod_congr rfl fun ξ hξ ↦ ?_
            rw [hc2_norm, ite_eq_right (Finset.mem_filter.mp hξ).2]
        _ = (r / 2) ^ S.card := Finset.prod_const _
    have h2' : ∏ ξ ∈ Finset.univ.filter (fun ξ : ι ↦ ¬(ε ξ ≠ 1)), ‖cR2 r (ε ξ)‖ = 1 :=
      Finset.prod_eq_one fun ξ hξ ↦ by
        have hξ1 : ε ξ = 1 := not_not.mp (Finset.mem_filter.mp hξ).2
        simp [hc2_norm, hξ1]
    change (∏ ξ ∈ S, ‖cR2 r (ε ξ)‖) *
        (∏ ξ ∈ Finset.univ.filter (fun ξ : ι ↦ ¬(ε ξ ≠ 1)), ‖cR2 r (ε ξ)‖) = _
    rw [h1, h2', mul_one]
  change ‖if ε = fun _ ↦ 1 then 0 else ((r⁻¹ : ℝ) : ℂ) *
    ((∏ ξ : ι, cR1 r (ε ξ)) + Complex.I * (∏ ξ : ι, cR2 r (ε ξ)))‖ ≤ r / 2
  rw [ite_eq_right hne, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hr0).le]
  have hsum_le : ‖(∏ ξ : ι, cR1 r (ε ξ)) + Complex.I * (∏ ξ : ι, cR2 r (ε ξ))‖ ≤
      2 * (r / 2) ^ S.card := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, hp1, hp2]; ring_nf; rfl
  have hpow : (r / 2) ^ S.card ≤ (r / 2) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (by linarith) h2
  calc r⁻¹ * ‖(∏ ξ : ι, cR1 r (ε ξ)) + Complex.I * (∏ ξ : ι, cR2 r (ε ξ))‖
      ≤ r⁻¹ * (2 * (r / 2) ^ S.card) := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hr0).le
    _ ≤ r⁻¹ * (2 * (r / 2) ^ 2) := by gcongr
    _ = r / 2 := by field_simp [hr0.ne']

end SteinhausRieszKernel

end UnitAddTorus
