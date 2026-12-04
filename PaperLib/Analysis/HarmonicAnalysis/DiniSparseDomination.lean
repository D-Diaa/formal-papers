module

public import PaperLib.Analysis.HarmonicAnalysis.DiniGrandMaximal

/-!
# Lerner Sparse Domination for Dini-Smooth Calderón–Zygmund Operators

This module proves Lerner's recursive pointwise sparse domination theorem on shifted dyadic cubes
for Calderón–Zygmund operators with a general Dini modulus of continuity `ω` on `ι → ℝ`.

Because Lerner's stopping-time constant depends only on the spatial dimension `d = Fintype.card ι`,
the Dini regularity constant `C₁`, the Dini integral `MeasureTheory.diniIntegral ω`, and the
weak-`(1, 1)` constant `A_T`, the resulting sparse domination constant `C` is explicitly uniform
over any family of operators sharing `(C₁, ω, A_T)` regardless of the off-diagonal kernel size
constant `C₀`.

## Main declarations

* `MeasureTheory.exists_dini_sparse_domination_on_cube`: uniform shifted-dyadic sparse domination on
  `shiftedDyadicCube ω₀ q₀.1 q₀.2` for `L²`-bounded operators of weak type `(1, 1)` with Dini
  Calderón–Zygmund kernels.

## References

* F. Ballesta–Yagüe, J. M. Conde–Alonso, *Sparse domination via the Calderón–Zygmund
  decomposition: the example of Dini-smooth kernels*, J. Geom. Anal. **35** (2025), Article 348.
* A. K. Lerner, *On pointwise estimates involving sparse operators*, New York J. Math. **22**
  (2016), 341–349.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section DiniSparseDomination

variable {ι H G : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Dini shifted-dyadic sparse domination on a cube**: given `C₁, A_T : ℝ≥0` and a Dini modulus
`ω`, there exists a uniform constant `C : ℝ≥0` depending only on `Fintype.card ι`, `C₁`,
`diniIntegral ω`, and `A_T` such that for every `L²`-bounded linear operator `T'` with a Dini
Calderón–Zygmund kernel `K'` (possibly with varying size constant `C₀`), off-support kernel
representation on compact sets, and weak-`(1, 1)` constant `A_T`, every shifted dyadic cube
`Q₀ = Q^{ω₀}(q₀)`, and every `g ∈ L²(ι → ℝ; H)`, there exist `3^d` sparse families `𝒮 ω'` with
disjoint measurable pieces `E ω' r ⊆ Q^{ω'}(r)` satisfying `|Q^{ω'}(r)| ≤ 2 * 16^d * |E ω' r|` and
`‖T' (g · 1_{5 Q₀}) x‖ₑ ≤ C * ∑ ω', sparseOp ω' (𝒮 ω') (‖g ·‖ₑ) x` for a.e. `x ∈ Q₀`. -/
theorem exists_dini_sparse_domination_on_cube
    {C₁ A_T : ℝ≥0} {ω : ℝ → ℝ} (hω : IsDiniModulus ω) :
    ∃ C : ℝ≥0, ∀ {C₀ : ℝ≥0}
      (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
      {K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G},
      StronglyMeasurable (Function.uncurry K') →
      (∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ))) →
      (∀ x x' y, 2 * dist x x' < dist x' y →
        ‖K' x y - K' x' y‖ ≤
          C₁ * (ω (dist x x' / dist x' y) * dist x' y ^ (-(Fintype.card ι : ℝ)))) →
      (∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
        (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y)) →
      (∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
        t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ) →
      ∀ (ω₀ : ι → Fin 3) (q₀ : ℤ × (ι → ℤ)) (g : Lp H 2 (volume : Measure (ι → ℝ))),
        ∃ (𝒮 : (ι → Fin 3) → Set (ℤ × (ι → ℤ)))
          (E : (ι → Fin 3) → ℤ × (ι → ℤ) → Set (ι → ℝ)),
          (∀ ω' r, r ∈ 𝒮 ω' → MeasurableSet (E ω' r)) ∧
          (∀ ω' r, r ∈ 𝒮 ω' → E ω' r ⊆ shiftedDyadicCube ω' r.1 r.2) ∧
          (∀ ω', (𝒮 ω').PairwiseDisjoint (E ω')) ∧
          (∀ ω' r, r ∈ 𝒮 ω' →
            volume (shiftedDyadicCube ω' r.1 r.2) ≤
              (2 * (16 : ℝ≥0∞) ^ Fintype.card ι) * volume (E ω' r)) ∧
          ∀ᵐ x ∂volume.restrict (shiftedDyadicCube ω₀ q₀.1 q₀.2),
            ‖T' (lpIndicator (fiveCube ω₀ q₀.1 q₀.2)
              (measurableSet_fiveCube ω₀ q₀.1 q₀.2) g) x‖ₑ ≤
              (C : ℝ≥0∞) * ∑ ω' : ι → Fin 3, sparseOp ω' (𝒮 ω') (fun y => ‖g y‖ₑ) x := by
  classical
  set d := Fintype.card ι
  set C_osc : ℝ≥0∞ :=
    ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * d + 2) * diniIntegral ω)
  set C_loc : ℝ≥0∞ := 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ d
  set C_hl : ℝ≥0∞ := C_osc + C_loc
  set B_M : ℝ≥0∞ := 2 * C_hl * (4 : ℝ≥0∞) ^ d + 72 * (A_T : ℝ≥0∞)
  set α : ℝ≥0∞ := 8 * (2 : ℝ≥0∞) ^ d * (5 : ℝ≥0∞) ^ d * ((4 : ℝ≥0∞) ^ d + B_M + 1)
  set C_step : ℝ≥0∞ := (1 + C_loc) * α
  set C_tot : ℝ≥0∞ := C_step * (16 : ℝ≥0∞) ^ d
  have hC_tot_fin : C_tot ≠ ∞ := by
    have h1 : C_osc ≠ ∞ := ENNReal.ofReal_ne_top
    have h2 : C_loc ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) (by simp)) (ENNReal.pow_ne_top (by norm_num))
    have h3 : B_M ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨h1, h2⟩))
        (ENNReal.pow_ne_top (by norm_num)),
        ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top⟩
    have h4 : α ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))
        (ENNReal.pow_ne_top (by norm_num)))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (by norm_num), h3⟩,
        ENNReal.one_ne_top⟩)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h2⟩)
      h4) (ENNReal.pow_ne_top (by norm_num))
  have hα_pos : α ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (by norm_num))) (by simp)
  have hα_fin : α ≠ ∞ := by
    intro htop
    have h1 : (1 + C_loc) * α = ∞ := by rw [htop, ENNReal.mul_top (by simp)]
    have h2 : C_tot = ∞ := by
      dsimp only [C_tot, C_step]; rw [h1, ENNReal.top_mul (pow_ne_zero _ (by norm_num))]
    exact hC_tot_fin h2
  refine ⟨C_tot.toNNReal, fun {C₀} T' {K'} hK'_meas hsize hsmooth₁ hrep hweak ω₀ q₀ g => ?_⟩
  rw [ENNReal.coe_toNNReal hC_tot_fin]
  let Q : ℤ × (ι → ℤ) → Set (ι → ℝ) := fun q => shiftedDyadicCube ω₀ q.1 q.2
  let F5 : ℤ × (ι → ℤ) → Set (ι → ℝ) := fun q => fiveCube ω₀ q.1 q.2
  let hCube : ℤ × (ι → ℤ) → Lp H 2 (volume : Measure (ι → ℝ)) :=
    fun q => lpIndicator (F5 q) (measurableSet_fiveCube ω₀ q.1 q.2) g
  let aCube : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q => ⨍⁻ y in F5 q, ‖g y‖ₑ ∂volume
  let badSet : ℤ × (ι → ℤ) → Set (ι → ℝ) := fun q =>
    Q q ∩ ({x | α * aCube q < TauCeti.maximalFunction volume (hCube q) x} ∪
      {x | α * aCube q < grandMaximalOp T' ω₀ (hCube q) x})
  let thresh : ℝ≥0∞ := (4 * (2 : ℝ≥0∞) ^ d)⁻¹
  let children : ℤ × (ι → ℤ) → Set (ℤ × (ι → ℤ)) :=
    fun q => shiftedCZCubes ω₀ ((badSet q).indicator 1) thresh
  let E0 : ℤ × (ι → ℤ) → Set (ι → ℝ) := fun q => Q q \ ⋃ p ∈ children q, Q p
  have hthresh_pos : thresh ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))
  have hthresh_fin : thresh ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
  have hbad_meas : ∀ q, MeasurableSet (badSet q) := fun q =>
    (measurableSet_shiftedDyadicCube ω₀ q.1 q.2).inter
      ((measurableSet_lt measurable_const (TauCeti.measurable_maximalFunction volume _)).union
        (measurableSet_lt measurable_const (measurable_grandMaximalOp T' ω₀ _)))
  have haCube_fin : ∀ q, aCube q < ∞ := fun q => by
    dsimp only [aCube]
    rw [setLAverage_eq]
    have hF5_pos : volume (F5 q) ≠ 0 := by
      rw [volume_fiveCube ω₀ q.1 q.2]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (volume_shiftedDyadicCube_pos ω₀ q.1 q.2).ne'
    have hF5_fin : volume (F5 q) < ∞ := by
      rw [volume_fiveCube ω₀ q.1 q.2]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
        (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2).lt_top
    exact ENNReal.div_lt_top (setLIntegral_enorm_lt_top_of_memLp g hF5_fin).ne hF5_pos
  have hbad_vol : ∀ q, volume (badSet q) ≤ (8 * (2 : ℝ≥0∞) ^ d)⁻¹ * volume (Q q) := fun q => by
    rcases eq_or_ne (aCube q) 0 with ha0 | ha0
    · have hL1 : ∫⁻ y, ‖hCube q y‖ₑ = 0 := by
        rw [lintegral_enorm_lpIndicator]
        have hF5_fin : volume (F5 q) ≠ ∞ := by
          rw [volume_fiveCube ω₀ q.1 q.2]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
            (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2)
        rw [← measure_mul_setLAverage _ hF5_fin]
        change volume (F5 q) * aCube q = 0
        rw [ha0, mul_zero]
      have h0 : hCube q = 0 := lp_eq_zero_of_lintegral_enorm_eq_zero hL1
      have hM0 : ∀ x, TauCeti.maximalFunction volume (hCube q) x = 0 := fun x => by
        rw [h0]
        refine (TauCeti.maximalFunction_congr_ae (g := fun _ : ι → ℝ => (0 : H))
          ((Lp.coeFn_zero H 2 (volume : Measure (ι → ℝ))).mono fun y hy => by
            rw [hy]; rfl)).trans ?_
        simp
      have hG0 : ∀ x, grandMaximalOp T' ω₀ (hCube q) x = 0 := fun x => by
        rw [h0]; exact grandMaximalOp_zero T' ω₀ x
      have hemp : badSet q = ∅ := by
        ext x; simp [badSet, hM0, hG0]
      rw [hemp, measure_empty]; exact zero_le
    · have hαa_pos : α * aCube q ≠ 0 := mul_ne_zero hα_pos ha0
      have hαa_fin : α * aCube q ≠ ∞ := ENNReal.mul_ne_top hα_fin (haCube_fin q).ne
      have hL1_eq : ∫⁻ y, ‖hCube q y‖ₑ = (5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q := by
        rw [lintegral_enorm_lpIndicator]
        have hF5_fin : volume (F5 q) ≠ ∞ := by
          rw [volume_fiveCube ω₀ q.1 q.2]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
            (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2)
        rw [← measure_mul_setLAverage _ hF5_fin, volume_fiveCube ω₀ q.1 q.2]
      have hwk_M := TauCeti.mul_measure_lt_maximalFunction_le volume (hCube q) (α * aCube q)
      rw [Module.finrank_fintype_fun_eq_card] at hwk_M
      have hwk_G := mul_volume_lt_dini_grandMaximalOp_le T' hK'_meas hω hsize hsmooth₁ hrep
        hweak ω₀ (isCompact_fiveCube ω₀ q.1 q.2)
        (ae_eq_zero_of_notMem_lpIndicator (F5 q) (measurableSet_fiveCube ω₀ q.1 q.2) g)
        (α * aCube q)
      have hle : (α * aCube q) * volume (badSet q) ≤
          (α * aCube q) * ((8 * (2 : ℝ≥0∞) ^ d)⁻¹ * volume (Q q)) := by
        calc (α * aCube q) * volume (badSet q)
            ≤ (α * aCube q) * volume
                ({x | α * aCube q < TauCeti.maximalFunction volume (hCube q) x} ∪
                  {x | α * aCube q < grandMaximalOp T' ω₀ (hCube q) x}) :=
              mul_le_mul_right (measure_mono inter_subset_right) _
          _ ≤ (α * aCube q) *
                volume {x | α * aCube q < TauCeti.maximalFunction volume (hCube q) x} +
                (α * aCube q) * volume {x | α * aCube q < grandMaximalOp T' ω₀ (hCube q) x} := by
              rw [← mul_add]; exact mul_le_mul_right (measure_union_le _ _) _
          _ ≤ (4 : ℝ≥0∞) ^ d * (∫⁻ y, ‖hCube q y‖ₑ) + B_M * (∫⁻ y, ‖hCube q y‖ₑ) :=
              add_le_add hwk_M hwk_G
          _ = ((4 : ℝ≥0∞) ^ d + B_M) * ((5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q) := by
              rw [← add_mul, hL1_eq]
          _ ≤ ((4 : ℝ≥0∞) ^ d + B_M + 1) * ((5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q) :=
              mul_le_mul_left le_self_add _
          _ = (α * aCube q) * ((8 * (2 : ℝ≥0∞) ^ d)⁻¹ * volume (Q q)) := by
              have hinv : (8 * (2 : ℝ≥0∞) ^ d) * (8 * (2 : ℝ≥0∞) ^ d)⁻¹ = 1 :=
                ENNReal.mul_inv_cancel
                  (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
                  (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))
              dsimp only [α]
              calc ((4 : ℝ≥0∞) ^ d + B_M + 1) * ((5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q)
                  = ((8 * (2 : ℝ≥0∞) ^ d) * (8 * (2 : ℝ≥0∞) ^ d)⁻¹) *
                      (((4 : ℝ≥0∞) ^ d + B_M + 1) * ((5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q)) := by
                    rw [hinv, one_mul]
                _ = 8 * (2 : ℝ≥0∞) ^ d * (5 : ℝ≥0∞) ^ d * ((4 : ℝ≥0∞) ^ d + B_M + 1) * aCube q *
                      ((8 * (2 : ℝ≥0∞) ^ d)⁻¹ * volume (Q q)) := by ring
      exact (ENNReal.mul_le_mul_iff_right hαa_pos hαa_fin).mp hle
  have havg_bad : ∀ q, ⨍⁻ x in Q q, (badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞) x ∂volume ≤
      thresh := fun q => by
    rw [setLAverage_eq, lintegral_indicator_one (hbad_meas q),
      Measure.restrict_apply (hbad_meas q),
      inter_eq_left.mpr (inter_subset_left : badSet q ⊆ Q q)]
    refine (ENNReal.div_le_div_right (hbad_vol q) _).trans ?_
    rw [ENNReal.div_eq_inv_mul, mul_comm (volume (Q q))⁻¹, mul_assoc,
      ENNReal.mul_inv_cancel (volume_shiftedDyadicCube_pos ω₀ q.1 q.2).ne'
        (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2), mul_one]
    exact ENNReal.inv_le_inv.mpr (mul_le_mul_left (by norm_num) _)
  have hchild_sub : ∀ q p, p ∈ children q → Q p ⊆ Q q := fun q p hp => by
    have hind_eq : (badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞) =
        (Q q).indicator ((badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ Q q
      · simp [hx]
      · have hnb : x ∉ badSet q := fun h => hx h.1
        simp [hx, hnb]
    dsimp only [children] at hp
    rw [hind_eq] at hp
    exact shiftedDyadicCube_subset_of_mem_shiftedCZCubes_indicator (q₀ := q) (havg_bad q) hp
  have hchild_lt : ∀ q p, p ∈ children q → p.1 < q.1 := by
    intro q p hp
    have hsub := hchild_sub q p hp
    have hvol : volume (Q p) ≤ volume (Q q) := measure_mono hsub
    have hle : p.1 ≤ q.1 := by
      by_contra hgt
      push Not at hgt
      have hstrict : (2 : ℝ) ^ q.1 < (2 : ℝ) ^ p.1 :=
        zpow_lt_zpow_right₀ one_lt_two hgt
      have hpos_d : 0 < d := Fintype.card_pos
      have hv_lt : volume (Q q) < volume (Q p) := by
        dsimp only [Q]
        rw [volume_shiftedDyadicCube, volume_shiftedDyadicCube]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (pow_lt_pow_left₀ hstrict (by positivity) hpos_d.ne')
      exact not_lt_of_ge hvol hv_lt
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨x, hx⟩ := shiftedDyadicCube_nonempty ω₀ p.1 p.2
      have hxq : x ∈ Q q := hsub hx
      have hm : p.2 = q.2 := by
        have h1 := mem_shiftedDyadicCube.mp hx
        have h2 := mem_shiftedDyadicCube.mp hxq
        rw [heq] at h1
        exact h1.symm.trans h2
      have hpq : p = q := Prod.ext heq hm
      rw [hpq] at hp
      exact not_lt_of_ge (havg_bad q) (mem_shiftedCZCubes.mp hp).1
  have hchild_vol : ∀ q, volume (⋃ p ∈ children q, Q p) ≤ volume (Q q) / 2 := fun q => by
    have hcz := mul_volume_biUnion_shiftedCZCubes_le (ω := ω₀)
      (g := (badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞)) (t := thresh)
    rw [lintegral_indicator_one (hbad_meas q)] at hcz
    have hle : thresh * volume (⋃ p ∈ children q, Q p) ≤ thresh * (volume (Q q) / 2) := by
      refine hcz.trans ((Measure.restrict_apply_le _ _).trans ((hbad_vol q).trans_eq ?_))
      dsimp only [thresh]
      rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
        ← ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)),
        show (4 * (2 : ℝ≥0∞) ^ d) * 2 = 8 * (2 : ℝ≥0∞) ^ d by ring]
    exact (ENNReal.mul_le_mul_iff_right hthresh_pos hthresh_fin).mp hle
  have hE0_meas : ∀ q, MeasurableSet (E0 q) := fun q =>
    (measurableSet_shiftedDyadicCube ω₀ q.1 q.2).diff
      (MeasurableSet.biUnion (to_countable _) fun p _ => measurableSet_shiftedDyadicCube ω₀ p.1 p.2)
  have hE0_sparse : ∀ q, volume (Q q) ≤ 2 * volume (E0 q) := fun q => by
    have hU_sub : (⋃ p ∈ children q, Q p) ⊆ Q q := iUnion₂_subset (hchild_sub q)
    have hU_meas : MeasurableSet (⋃ p ∈ children q, Q p) :=
      MeasurableSet.biUnion (to_countable _) fun p _ => measurableSet_shiftedDyadicCube ω₀ p.1 p.2
    have hadd : volume (Q q) = volume (E0 q) + volume (⋃ p ∈ children q, Q p) := by
      have hunion : Q q = E0 q ∪ (⋃ p ∈ children q, Q p) := (sdiff_union_of_subset hU_sub).symm
      rw [hunion, measure_union disjoint_sdiff_left hU_meas]
    have hle : volume (Q q) ≤ volume (E0 q) + volume (Q q) / 2 := by
      calc volume (Q q) = volume (E0 q) + volume (⋃ p ∈ children q, Q p) := hadd
        _ ≤ volume (E0 q) + volume (Q q) / 2 := add_le_add_right (hchild_vol q) _
    have hhalf_fin : volume (Q q) / 2 ≠ ∞ :=
      ENNReal.div_ne_top (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2) (by norm_num)
    have hhalf : volume (Q q) / 2 ≤ volume (E0 q) := by
      have h1 : volume (Q q) / 2 + volume (Q q) / 2 ≤ volume (E0 q) + volume (Q q) / 2 := by
        rwa [ENNReal.add_halves]
      exact (ENNReal.add_le_add_iff_right hhalf_fin).mp h1
    calc volume (Q q) = 2 * (volume (Q q) / 2) := by
          rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ 2 * volume (E0 q) := mul_le_mul_right hhalf 2
  have hchild_good_ne : ∀ q p, p ∈ children q → (Q p \ badSet q).Nonempty := by
    intro q p hp
    have hle := setLAverage_le_of_mem_shiftedCZCubes hp
    rw [setLAverage_eq, lintegral_indicator_one (hbad_meas q),
      Measure.restrict_apply (hbad_meas q)] at hle
    have h4 : (2 : ℝ≥0∞) ^ d * thresh = (4 : ℝ≥0∞)⁻¹ := by
      dsimp only [thresh]
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm (4 : ℝ≥0∞)⁻¹,
        ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num))
          (ENNReal.pow_ne_top (by norm_num)), one_mul]
    rw [h4] at hle
    have hvol_lt : volume (badSet q ∩ Q p) < volume (Q p) := by
      have hqp_pos := volume_shiftedDyadicCube_pos ω₀ p.1 p.2
      have hqp_fin := volume_shiftedDyadicCube_ne_top ω₀ p.1 p.2
      have hmul := (ENNReal.div_le_iff_le_mul (Or.inl hqp_pos.ne') (Or.inl hqp_fin)).mp hle
      refine hmul.trans_lt ?_
      dsimp only [Q]
      simpa using ENNReal.mul_lt_mul_left hqp_pos.ne' hqp_fin
        (show (4 : ℝ≥0∞)⁻¹ < 1 by rw [ENNReal.inv_lt_one]; norm_num)
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have heq : badSet q ∩ Q p = Q p := inter_eq_right.mpr hemp
    rw [heq] at hvol_lt
    exact lt_irrefl _ hvol_lt
  have hone_step : ∀ q, ∀ᵐ x ∂volume.restrict (Q q),
      ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q * (Q q).indicator 1 x +
        ∑' p : children q, (Q p.1).indicator (fun y => ‖T' (hCube p.1) y‖ₑ) x := by
    intro q
    have hae_E0 : ∀ᵐ x ∂volume.restrict (E0 q),
        ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q := by
      have hind_le := ae_le_of_forall_notMem_shiftedCZCubes (ω := ω₀)
        (g := (badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞)) (t := thresh)
        (aemeasurable_const.indicator (hbad_meas q))
        (by
          rw [lintegral_indicator_one (hbad_meas q)]
          exact ((hbad_vol q).trans_lt
            (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity))
              (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2).lt_top)).ne)
        hthresh_pos
      have hloc := ae_enorm_le_grandMaximalOp_add_maximalFunction T' hweak ω₀ (hCube q)
      filter_upwards [ae_restrict_mem (hE0_meas q), ae_restrict_of_ae hind_le,
        ae_restrict_of_ae hloc] with x hxE hxCZ hxloc
      have hnot_bad : x ∉ badSet q := by
        intro hmem
        have h1 : (1 : ℝ≥0∞) ≤ thresh := by
          have hcz := hxCZ fun p hp => fun hxp => hxE.2 (mem_biUnion hp hxp)
          simpa [indicator_of_mem hmem] using hcz
        have hlt1 : thresh < 1 := by
          dsimp only [thresh]
          rw [ENNReal.inv_lt_one]
          have h1d : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d := one_le_pow₀ (by norm_num)
          calc (1 : ℝ≥0∞) < 4 := by norm_num
            _ = 4 * 1 := (mul_one 4).symm
            _ ≤ 4 * (2 : ℝ≥0∞) ^ d := mul_le_mul_right h1d 4
        exact not_lt_of_ge h1 hlt1
      have hnot_or : ¬ (α * aCube q < TauCeti.maximalFunction volume (hCube q) x ∨
          α * aCube q < grandMaximalOp T' ω₀ (hCube q) x) :=
        fun hor => hnot_bad ⟨hxE.1, hor⟩
      rw [not_or, not_lt, not_lt] at hnot_or
      calc ‖T' (hCube q) x‖ₑ
          ≤ grandMaximalOp T' ω₀ (hCube q) x +
              C_loc * TauCeti.maximalFunction volume (hCube q) x := hxloc
        _ ≤ α * aCube q + C_loc * (α * aCube q) :=
            add_le_add hnot_or.2 (mul_le_mul_right hnot_or.1 C_loc)
        _ = C_step * aCube q := by dsimp only [C_step]; ring
    have hae_child : ∀ p : children q, ∀ᵐ x ∂volume.restrict (Q p.1),
        ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q + ‖T' (hCube p.1) x‖ₑ := by
      intro p
      obtain ⟨z, hzQp, hz_not_bad⟩ := hchild_good_ne q p.1 p.2
      have hF5_sub : F5 p.1 ⊆ F5 q :=
        fiveCube_mono_of_subset (hchild_lt q p.1 p.2).le (hchild_sub q p.1 p.2)
      have hsplit : hCube p.1 +
          lpIndicator (F5 p.1)ᶜ (measurableSet_fiveCube ω₀ p.1.1 p.1.2).compl (hCube q) =
          hCube q := by
        have h1 : hCube p.1 =
            lpIndicator (F5 p.1) (measurableSet_fiveCube ω₀ p.1.1 p.1.2) (hCube q) :=
          (lpIndicator_of_subset hF5_sub (measurableSet_fiveCube ω₀ p.1.1 p.1.2)
            (measurableSet_fiveCube ω₀ q.1 q.2) g).symm
        rw [h1, lpIndicator_add_compl]
      have hG_le : grandMaximalOp T' ω₀ (hCube q) z ≤ α * aCube q := by
        by_contra hlt
        push Not at hlt
        exact hz_not_bad ⟨hchild_sub q p.1 p.2 hzQp, Or.inr hlt⟩
      have hout_le : ∀ᵐ x ∂volume.restrict (Q p.1),
          ‖T' (lpIndicator (F5 p.1)ᶜ (measurableSet_fiveCube ω₀ p.1.1 p.1.2).compl (hCube q)) x‖ₑ ≤
            α * aCube q :=
        (ae_le_essSup (μ := volume.restrict (Q p.1))).mono fun _ hx =>
          hx.trans ((essSup_le_grandMaximalOp T' ω₀ (hCube q) hzQp).trans hG_le)
      have hTadd : T' (hCube q) = T' (hCube p.1) +
          T' (lpIndicator (F5 p.1)ᶜ (measurableSet_fiveCube ω₀ p.1.1 p.1.2).compl (hCube q)) := by
        rw [← map_add, hsplit]
      filter_upwards [hout_le, ae_restrict_of_ae (Lp.coeFn_add (T' (hCube p.1))
        (T' (lpIndicator (F5 p.1)ᶜ (measurableSet_fiveCube ω₀ p.1.1 p.1.2).compl (hCube q))))]
        with x hxout hadd
      have hα_le : α ≤ C_step := by
        dsimp only [C_step]
        calc α = 1 * α := (one_mul α).symm
          _ ≤ (1 + C_loc) * α := mul_le_mul_left le_self_add α
      calc ‖T' (hCube q) x‖ₑ
          = ‖T' (hCube p.1) x +
              T' (lpIndicator (F5 p.1)ᶜ (measurableSet_fiveCube ω₀ p.1.1 p.1.2).compl
                (hCube q)) x‖ₑ := by rw [hTadd, hadd, Pi.add_apply]
        _ ≤ ‖T' (hCube p.1) x‖ₑ +
              ‖T' (lpIndicator (F5 p.1)ᶜ (measurableSet_fiveCube ω₀ p.1.1 p.1.2).compl
                (hCube q)) x‖ₑ := eNorm_add_le _ _
        _ ≤ ‖T' (hCube p.1) x‖ₑ + α * aCube q := add_le_add_right hxout _
        _ ≤ C_step * aCube q + ‖T' (hCube p.1) x‖ₑ := by
            rw [add_comm]; exact add_le_add_left (mul_le_mul_left hα_le _) _
    have hres_E0 : ∀ᵐ x, x ∈ E0 q → ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q :=
      (ae_restrict_iff' (hE0_meas q)).mp hae_E0
    have hres_ch : ∀ᵐ x, ∀ p : children q, x ∈ Q p.1 →
        ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q + ‖T' (hCube p.1) x‖ₑ :=
      ae_all_iff.mpr fun p => (ae_restrict_iff' (measurableSet_shiftedDyadicCube ω₀ p.1.1 p.1.2)).mp
        (hae_child p)
    filter_upwards [ae_restrict_mem (measurableSet_shiftedDyadicCube ω₀ q.1 q.2),
      ae_restrict_of_ae hres_E0, ae_restrict_of_ae hres_ch] with x hxQ hxE hxch
    rw [indicator_of_mem hxQ, Pi.one_apply, mul_one]
    by_cases hxU : x ∈ ⋃ p ∈ children q, Q p
    · rw [mem_iUnion₂] at hxU
      obtain ⟨p, hp, hxp⟩ := hxU
      refine (hxch ⟨p, hp⟩ hxp).trans (add_le_add_right ?_ _)
      have hterm : ‖T' (hCube p) x‖ₑ = (Q p).indicator (fun y => ‖T' (hCube p) y‖ₑ) x :=
        (indicator_of_mem hxp (fun y => ‖T' (hCube p) y‖ₑ)).symm
      rw [hterm]
      exact le_tsum
        (f := fun r : children q => (Q r.1).indicator (fun y => ‖T' (hCube r.1) y‖ₑ) x) ⟨p, hp⟩
    · exact (hxE ⟨hxQ, hxU⟩).trans le_self_add
  obtain ⟨gen, hgen0, hgen_succ⟩ : ∃ gen : ℕ → Set (ℤ × (ι → ℤ)),
      gen 0 = {q₀} ∧ ∀ n, gen (n + 1) = ⋃ q ∈ gen n, children q :=
    ⟨Nat.rec {q₀} (fun _ prev => ⋃ q ∈ prev, children q), rfl, fun _ => rfl⟩
  have hgen_disj : ∀ n, (gen n).PairwiseDisjoint Q := by
    intro n
    induction n with
    | zero =>
      rw [hgen0]
      exact pairwiseDisjoint_singleton q₀ Q
    | succ n ih =>
      intro p₁ hp₁ p₂ hp₂ hne
      rw [hgen_succ, mem_iUnion₂] at hp₁ hp₂
      obtain ⟨q₁, hq₁, hp₁c⟩ := hp₁
      obtain ⟨q₂, hq₂, hp₂c⟩ := hp₂
      by_cases hqq : q₁ = q₂
      · subst hqq
        exact pairwiseDisjoint_shiftedCZCubes hp₁c hp₂c hne
      · exact (ih hq₁ hq₂ hqq).mono (hchild_sub q₁ p₁ hp₁c) (hchild_sub q₂ p₂ hp₂c)
  have hdesc : ∀ {n m : ℕ}, n < m → ∀ q' ∈ gen m,
      ∃ q ∈ gen n, ∃ p ∈ children q, Q q' ⊆ Q p ∧ q'.1 ≤ p.1 := by
    intro n m hnm
    induction m with
    | zero => omega
    | succ m ih =>
      intro q' hq'
      rw [hgen_succ, mem_iUnion₂] at hq'
      obtain ⟨r, hr, hq'c⟩ := hq'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hnm) with hlt | heq
      · obtain ⟨q, hq, p, hp, hsub, hlev⟩ := ih hlt r hr
        exact ⟨q, hq, p, hp, (hchild_sub r q' hq'c).trans hsub, (hchild_lt r q' hq'c).le.trans hlev⟩
      · subst heq
        exact ⟨r, hr, q', hq'c, Subset.rfl, le_rfl⟩
  have hgen_inter : ∀ {n m : ℕ}, n ≠ m → Disjoint (gen n) (gen m) := by
    intro n m hne
    rw [disjoint_left]
    intro q hqn hqm
    wlog hlt : n < m generalizing n m
    · exact this hne.symm hqm hqn (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    obtain ⟨r, hr, p, hp, hsub, hlev⟩ := hdesc hlt q hqm
    have hsub' : Q q ⊆ Q r := hsub.trans (hchild_sub r p hp)
    have hqr : q = r := by
      by_contra hneq
      obtain ⟨x, hx⟩ := shiftedDyadicCube_nonempty ω₀ q.1 q.2
      exact (disjoint_left.mp (hgen_disj n hqn hr hneq) hx) (hsub' hx)
    subst hqr
    have := hchild_lt q p hp
    omega
  set ℱ : Set (ℤ × (ι → ℤ)) := ⋃ n : ℕ, gen n
  have hE0_disj : ℱ.PairwiseDisjoint E0 := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [mem_iUnion] at hq₁ hq₂
    obtain ⟨n₁, hn₁⟩ := hq₁
    obtain ⟨n₂, hn₂⟩ := hq₂
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · obtain ⟨r, hr, p, hp, hsub, _⟩ := hdesc hlt q₂ hn₂
      by_cases hrq : r = q₁
      · subst hrq
        exact disjoint_sdiff_left.mono_right
          (sdiff_subset.trans (hsub.trans (subset_biUnion_of_mem hp)))
      · exact (hgen_disj n₁ hn₁ hr (Ne.symm hrq)).mono sdiff_subset
          (sdiff_subset.trans (hsub.trans (hchild_sub r p hp)))
    · exact (hgen_disj n₁ hn₁ hn₂ hne).mono sdiff_subset sdiff_subset
    · obtain ⟨r, hr, p, hp, hsub, _⟩ := hdesc hgt q₁ hn₁
      by_cases hrq : r = q₂
      · subst hrq
        exact disjoint_sdiff_right.mono_left
          (sdiff_subset.trans (hsub.trans (subset_biUnion_of_mem hp)))
      · exact (hgen_disj n₂ hr hn₂ hrq).mono
          (sdiff_subset.trans (hsub.trans (hchild_sub r p hp))) sdiff_subset
  let U : ℕ → Set (ι → ℝ) := fun n => ⋃ q ∈ gen n, Q q
  have hU_vol : ∀ n : ℕ, volume (U n) ≤ ((2 : ℝ≥0∞)⁻¹) ^ n * volume (Q q₀) := by
    intro n
    induction n with
    | zero => simp [U, hgen0]
    | succ n ih =>
      have hU_succ : U (n + 1) = ⋃ q ∈ gen n, ⋃ p ∈ children q, Q p := by
        dsimp only [U]
        rw [hgen_succ]
        ext x
        simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨p, ⟨q, hq, hp⟩, hxp⟩ => ⟨q, hq, p, hp, hxp⟩,
          fun ⟨q, hq, p, hp, hxp⟩ => ⟨p, ⟨q, hq, hp⟩, hxp⟩⟩
      have hU_meas : volume (U n) = ∑' q : gen n, volume (Q q.1) := by
        dsimp only [U]
        exact measure_biUnion (to_countable _) (hgen_disj n)
          (fun q _ => measurableSet_shiftedDyadicCube ω₀ q.1 q.2)
      calc volume (U (n + 1))
          = volume (⋃ q : gen n, ⋃ p ∈ children q.1, Q p) := by
            rw [hU_succ, iUnion_subtype]
        _ ≤ ∑' q : gen n, volume (⋃ p ∈ children q.1, Q p) := measure_iUnion_le _
        _ ≤ ∑' q : gen n, (2 : ℝ≥0∞)⁻¹ * volume (Q q.1) :=
            tsum_le_tsum fun q => by
              rw [← ENNReal.div_eq_inv_mul]; exact hchild_vol q.1
        _ = (2 : ℝ≥0∞)⁻¹ * ∑' q : gen n, volume (Q q.1) := ENNReal.tsum_mul_left
        _ = (2 : ℝ≥0∞)⁻¹ * volume (U n) := by rw [← hU_meas]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ n * volume (Q q₀)) := mul_le_mul_right ih _
        _ = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * volume (Q q₀) := by rw [pow_succ']; ring
  have hInter_null : volume (⋂ n : ℕ, U n) = 0 := by
    refine le_antisymm ?_ zero_le
    have htend : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n * volume (Q q₀)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.inv_lt_one]; norm_num)
      simpa using ENNReal.Tendsto.mul_const h0
        (Or.inr (volume_shiftedDyadicCube_ne_top ω₀ q₀.1 q₀.2))
    exact ge_of_tendsto htend (.of_forall fun n =>
      (measure_mono (iInter_subset U n)).trans (hU_vol n))
  have htele : ∀ N : ℕ, ∀ᵐ x ∂volume.restrict (Q q₀),
      ‖T' (hCube q₀) x‖ₑ ≤
        C_step * (∑ n ∈ Finset.range N, ∑' q : gen n, aCube q.1 * (Q q.1).indicator 1 x) +
        ∑' q : gen N, (Q q.1).indicator (fun y => ‖T' (hCube q.1) y‖ₑ) x := by
    intro N
    induction N with
    | zero =>
      filter_upwards [ae_restrict_mem (measurableSet_shiftedDyadicCube ω₀ q₀.1 q₀.2)] with x hx
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
      have hmem : q₀ ∈ gen 0 := by rw [hgen0]; exact mem_singleton q₀
      have hle := le_tsum (f := fun q : gen 0 =>
        (Q q.1).indicator (fun y => ‖T' (hCube q.1) y‖ₑ) x) ⟨q₀, hmem⟩
      simpa [indicator_of_mem hx] using hle
    | succ N ih =>
      have hall : ∀ᵐ x, ∀ q : gen N, x ∈ Q q.1 →
          ‖T' (hCube q.1) x‖ₑ ≤ C_step * aCube q.1 * (Q q.1).indicator 1 x +
            ∑' p : children q.1, (Q p.1).indicator (fun y => ‖T' (hCube p.1) y‖ₑ) x :=
        ae_all_iff.mpr fun q =>
          (ae_restrict_iff' (measurableSet_shiftedDyadicCube ω₀ q.1.1 q.1.2)).mp (hone_step q.1)
      filter_upwards [ih, ae_restrict_of_ae hall] with x hx_ih hx_step
      refine hx_ih.trans ?_
      rw [Finset.sum_range_succ, mul_add, add_assoc]
      refine add_le_add_right ?_ _
      by_cases hxUN : x ∈ U N
      · rw [mem_iUnion₂] at hxUN
        obtain ⟨q, hqN, hxq⟩ := hxUN
        have htsum_N : (∑' r : gen N, (Q r.1).indicator (fun y => ‖T' (hCube r.1) y‖ₑ) x) =
            ‖T' (hCube q) x‖ₑ := by
          refine (tsum_eq_single (⟨q, hqN⟩ : gen N) fun r hr => ?_).trans (indicator_of_mem hxq _)
          have hnot : x ∉ Q r.1 := fun hxr =>
            disjoint_left.mp (hgen_disj N hqN r.2 (fun heq => hr (Subtype.ext heq.symm))) hxq hxr
          exact indicator_of_notMem hnot _
        rw [htsum_N]
        refine (hx_step ⟨q, hqN⟩ hxq).trans (add_le_add ?_ ?_)
        · rw [mul_assoc]
          exact mul_le_mul_right
            (le_tsum (f := fun r : gen N => aCube r.1 * (Q r.1).indicator 1 x) ⟨q, hqN⟩) C_step
        · by_cases hxC : ∃ p ∈ children q, x ∈ Q p
          · obtain ⟨p, hpc, hxp⟩ := hxC
            have hp_next : p ∈ gen (N + 1) := by rw [hgen_succ]; exact mem_biUnion hqN hpc
            have htsum_C : (∑' r : children q, (Q r.1).indicator (fun y => ‖T' (hCube r.1) y‖ₑ) x) =
                ‖T' (hCube p) x‖ₑ := by
              refine (tsum_eq_single (⟨p, hpc⟩ : children q) fun r hr => ?_).trans
                (indicator_of_mem hxp _)
              have hnot : x ∉ Q r.1 := fun hxr =>
                disjoint_left.mp (pairwiseDisjoint_shiftedCZCubes hpc r.2
                  (fun heq => hr (Subtype.ext heq.symm))) hxp hxr
              exact indicator_of_notMem hnot _
            rw [htsum_C, ← indicator_of_mem hxp (fun y => ‖T' (hCube p) y‖ₑ)]
            exact le_tsum
              (f := fun r : gen (N + 1) => (Q r.1).indicator (fun y => ‖T' (hCube r.1) y‖ₑ) x)
              ⟨p, hp_next⟩
          · push Not at hxC
            have h0 : (∑' r : children q, (Q r.1).indicator (fun y => ‖T' (hCube r.1) y‖ₑ) x) =
                0 :=
              tsum_eq_zero_iff.mpr fun r => indicator_of_notMem (hxC r.1 r.2) _
            rw [h0]; exact zero_le
      · have h0 : (∑' r : gen N, (Q r.1).indicator (fun y => ‖T' (hCube r.1) y‖ₑ) x) = 0 :=
          tsum_eq_zero_iff.mpr fun r =>
            indicator_of_notMem (fun hxr => hxUN (mem_biUnion r.2 hxr)) _
        rw [h0]; exact zero_le
  have hdom_F : ∀ᵐ x ∂volume.restrict (Q q₀),
      ‖T' (hCube q₀) x‖ₑ ≤ C_step * ∑' q : ℱ, aCube q.1 * (Q q.1).indicator 1 x := by
    have hnot_inter : ∀ᵐ x, x ∉ ⋂ n : ℕ, U n := by
      rw [ae_iff]
      simpa only [Classical.not_not, ofPred_mem_eq] using hInter_null
    filter_upwards [ae_all_iff.mpr htele, ae_restrict_of_ae hnot_inter] with x hxN hx_out
    rw [mem_iInter, not_forall] at hx_out
    obtain ⟨N, hN⟩ := hx_out
    have hrem0 : (∑' q : gen N, (Q q.1).indicator (fun y => ‖T' (hCube q.1) y‖ₑ) x) = 0 :=
      tsum_eq_zero_iff.mpr fun q =>
        indicator_of_notMem (fun hxq => hN (mem_biUnion q.2 hxq)) _
    have hN_le := hxN N
    rw [hrem0, add_zero] at hN_le
    refine hN_le.trans (mul_le_mul_right ?_ C_step)
    let goodN : Finset ℕ := (Finset.range N).filter fun n => ∃ q ∈ gen n, x ∈ Q q
    have hpick : ∀ n ∈ goodN, ∃ q ∈ gen n, x ∈ Q q := fun n hn => (Finset.mem_filter.mp hn).2
    choose q_of hq_gen hq_mem using hpick
    have hsum_eq : ∑ n ∈ Finset.range N, ∑' q : gen n, aCube q.1 * (Q q.1).indicator 1 x =
        ∑ n ∈ goodN.attach, aCube (q_of n.1 n.2) * (Q (q_of n.1 n.2)).indicator 1 x := by
      have hfilt : ∑ n ∈ Finset.range N, ∑' q : gen n, aCube q.1 * (Q q.1).indicator 1 x =
          ∑ n ∈ goodN, ∑' q : gen n, aCube q.1 * (Q q.1).indicator 1 x := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
        have hno : ∀ q ∈ gen n, x ∉ Q q := by
          intro q hq hxq; exact hnot (Finset.mem_filter.mpr ⟨hn, q, hq, hxq⟩)
        exact tsum_eq_zero_iff.mpr fun q => by
          rw [indicator_of_notMem (hno q.1 q.2), mul_zero]
      rw [hfilt, ← Finset.sum_attach goodN]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine tsum_eq_single (⟨q_of n.1 n.2, hq_gen n.1 n.2⟩ : gen n.1) fun r hr => ?_
      have hnot : x ∉ Q r.1 := fun hxr =>
        disjoint_left.mp (hgen_disj n.1 (hq_gen n.1 n.2) r.2
          (fun heq => hr (Subtype.ext heq.symm))) (hq_mem n.1 n.2) hxr
      rw [indicator_of_notMem hnot, mul_zero]
    rw [hsum_eq]
    let emb : {n // n ∈ goodN} → ℱ := fun n => ⟨q_of n.1 n.2, mem_iUnion.mpr ⟨n.1, hq_gen n.1 n.2⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro n₁ n₂ heq
      have hval : q_of n₁.1 n₁.2 = q_of n₂.1 n₂.2 := congrArg Subtype.val heq
      by_contra hne
      have hne' : n₁.1 ≠ n₂.1 := fun h => hne (Subtype.ext h)
      exact disjoint_left.mp (hgen_inter hne') (hq_gen n₁.1 n₁.2) (hval ▸ hq_gen n₂.1 n₂.2)
    calc ∑ n ∈ goodN.attach, aCube (q_of n.1 n.2) * (Q (q_of n.1 n.2)).indicator 1 x
        = ∑ q ∈ goodN.attach.image emb, aCube q.1 * (Q q.1).indicator 1 x := by
          rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      _ ≤ ∑' q : ℱ, aCube q.1 * (Q q.1).indicator 1 x := sum_le_tsum _
  have hcov : ∀ q : ℤ × (ι → ℤ),
      ∃ ω' : ι → Fin 3, ∃ m' : ι → ℤ, F5 q ⊆ shiftedDyadicCube ω' (q.1 + 4) m' :=
    fun q => exists_shiftedDyadicCube_superset_fiveCube ω₀ q.1 q.2
  choose ω_of m_of hF5_cov using hcov
  let r_of : ℤ × (ι → ℤ) → ℤ × (ι → ℤ) := fun q => (q.1 + 4, m_of q)
  let 𝒮 : (ι → Fin 3) → Set (ℤ × (ι → ℤ)) :=
    fun ω' => {r | ∃ q ∈ ℱ, ω_of q = ω' ∧ r_of q = r}
  let fiber : (ι → Fin 3) → ℤ × (ι → ℤ) → Set (ℤ × (ι → ℤ)) :=
    fun ω' r => {q ∈ ℱ | ω_of q = ω' ∧ r_of q = r}
  let E : (ι → Fin 3) → ℤ × (ι → ℤ) → Set (ι → ℝ) :=
    fun ω' r => ⋃ q ∈ fiber ω' r, E0 q
  refine ⟨𝒮, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω' r _
    exact MeasurableSet.biUnion (to_countable _) fun q _ => hE0_meas q
  · intro ω' r _
    refine iUnion₂_subset fun q ⟨_, hωq, hrq⟩ => ?_
    calc E0 q ⊆ Q q := sdiff_subset
      _ ⊆ F5 q := shiftedDyadicCube_subset_fiveCube ω₀ q.1 q.2
      _ ⊆ shiftedDyadicCube (ω_of q) (q.1 + 4) (m_of q) := hF5_cov q
      _ = shiftedDyadicCube ω' r.1 r.2 := by rw [hωq, ← hrq]
  · intro ω' r₁ _ r₂ _ hne
    refine disjoint_iUnion₂_left.mpr fun q₁ hq₁ => disjoint_iUnion₂_right.mpr fun q₂ hq₂ => ?_
    have hqne : q₁ ≠ q₂ := fun heq => hne (hq₁.2.2.symm.trans (heq ▸ hq₂.2.2))
    exact hE0_disj hq₁.1 hq₂.1 hqne
  · intro ω' r hr
    obtain ⟨q, hqF, hωq, hrq⟩ := hr
    have hr1 : r.1 = q.1 + 4 := by rw [← hrq]
    have hvol_r : volume (shiftedDyadicCube ω' r.1 r.2) = (16 : ℝ≥0∞) ^ d * volume (Q q) := by
      dsimp only [Q]
      rw [hr1, volume_shiftedDyadicCube, volume_shiftedDyadicCube,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow,
        ENNReal.ofReal_mul (by positivity)]
      have h16 : ENNReal.ofReal (((2 : ℝ) ^ (4 : ℤ)) ^ d) = (16 : ℝ≥0∞) ^ d := by
        rw [show ((2 : ℝ) ^ (4 : ℤ)) = 16 by norm_num, ENNReal.ofReal_pow (by norm_num)]
        simp
      rw [mul_comm, h16]
    calc volume (shiftedDyadicCube ω' r.1 r.2)
        = (16 : ℝ≥0∞) ^ d * volume (Q q) := hvol_r
      _ ≤ (16 : ℝ≥0∞) ^ d * (2 * volume (E0 q)) := mul_le_mul_right (hE0_sparse q) _
      _ ≤ (2 * (16 : ℝ≥0∞) ^ d) * volume (E ω' r) := by
          rw [show (16 : ℝ≥0∞) ^ d * (2 * volume (E0 q)) =
            (2 * (16 : ℝ≥0∞) ^ d) * volume (E0 q) by ring]
          exact mul_le_mul_right (measure_mono (subset_biUnion_of_mem (u := E0)
            (show q ∈ fiber ω' r from ⟨hqF, hωq, hrq⟩))) _
  · filter_upwards [hdom_F] with x hx
    refine hx.trans ?_
    dsimp only [C_tot]
    rw [mul_assoc C_step]
    refine mul_le_mul_right ?_ C_step
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hmap : ∀ q ∈ s, ω_of q.1 ∈ (Finset.univ : Finset (ι → Fin 3)) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω' _ => ?_
    set sω := s.filter fun q => ω_of q.1 = ω'
    set Rset : Finset (ℤ × (ι → ℤ)) := sω.image fun q => r_of q.1
    have hmap2 : ∀ q ∈ sω, r_of q.1 ∈ Rset := fun q hq => Finset.mem_image_of_mem _ hq
    rw [← Finset.sum_fiberwise_of_maps_to hmap2, sparseOp_def]
    have hRsub : ∀ r ∈ Rset, r ∈ 𝒮 ω' := fun r hr => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨q.1, q.2, (Finset.mem_filter.mp hq).2, rfl⟩
    calc ∑ r ∈ Rset, ∑ q ∈ sω.filter (fun q => r_of q.1 = r),
            aCube q.1 * (Q q.1).indicator 1 x
        ≤ ∑ r ∈ Rset, (16 : ℝ≥0∞) ^ d *
            ((⨍⁻ y in shiftedDyadicCube ω' r.1 r.2, ‖g y‖ₑ ∂volume) *
              (shiftedDyadicCube ω' r.1 r.2).indicator 1 x) := by
          refine Finset.sum_le_sum fun r _ => ?_
          set fib := sω.filter fun q => r_of q.1 = r
          by_cases hex : ∃ q ∈ fib, x ∈ Q q.1
          · obtain ⟨q₁, hq₁fib, hxq₁⟩ := hex
            have hq₁sω : q₁ ∈ sω := (Finset.mem_filter.mp hq₁fib).1
            have hr₁ : r_of q₁.1 = r := (Finset.mem_filter.mp hq₁fib).2
            have hω₁ : ω_of q₁.1 = ω' := (Finset.mem_filter.mp hq₁sω).2
            have hsingle : ∑ q ∈ fib, aCube q.1 * (Q q.1).indicator 1 x = aCube q₁.1 := by
              rw [Finset.sum_eq_single q₁]
              · rw [indicator_of_mem hxq₁, Pi.one_apply, mul_one]
              · intro q hq hne
                have hrq : r_of q.1 = r := (Finset.mem_filter.mp hq).2
                have hlev : q.1.1 = q₁.1.1 := by
                  have h1 : q.1.1 + 4 = r.1 := congrArg Prod.fst hrq
                  have h2 : q₁.1.1 + 4 = r.1 := congrArg Prod.fst hr₁
                  omega
                have hmne : q.1.2 ≠ q₁.1.2 := fun hm =>
                  hne (Subtype.ext (Prod.ext hlev hm))
                have hnot : x ∉ Q q.1 := fun hxq => by
                  have hxq' : x ∈ shiftedDyadicCube ω₀ q₁.1.1 q.1.2 := hlev ▸ hxq
                  exact disjoint_left.mp (disjoint_shiftedDyadicCube.mpr hmne) hxq' hxq₁
                rw [indicator_of_notMem hnot, mul_zero]
              · intro hnot; exact absurd hq₁fib hnot
            rw [hsingle]
            have hsub_r : F5 q₁.1 ⊆ shiftedDyadicCube ω' r.1 r.2 := by
              rw [← hω₁, ← hr₁]; exact hF5_cov q₁.1
            have hxr : x ∈ shiftedDyadicCube ω' r.1 r.2 :=
              hsub_r (shiftedDyadicCube_subset_fiveCube ω₀ q₁.1.1 q₁.1.2 hxq₁)
            rw [indicator_of_mem hxr, Pi.one_apply, mul_one]
            have hvol_r : volume (shiftedDyadicCube ω' r.1 r.2) =
                (16 : ℝ≥0∞) ^ d * volume (Q q₁.1) := by
              have hr1' : r.1 = q₁.1.1 + 4 := by rw [← hr₁]
              dsimp only [Q]
              rw [hr1', volume_shiftedDyadicCube, volume_shiftedDyadicCube,
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow,
                ENNReal.ofReal_mul (by positivity)]
              have h16 : ENNReal.ofReal (((2 : ℝ) ^ (4 : ℤ)) ^ d) = (16 : ℝ≥0∞) ^ d := by
                rw [show ((2 : ℝ) ^ (4 : ℤ)) = 16 by norm_num, ENNReal.ofReal_pow (by norm_num)]
                simp
              rw [mul_comm, h16]
            have hvol_le : volume (Q q₁.1) ≤ volume (F5 q₁.1) :=
              measure_mono (shiftedDyadicCube_subset_fiveCube ω₀ q₁.1.1 q₁.1.2)
            dsimp only [aCube]
            rw [setLAverage_eq, setLAverage_eq, hvol_r]
            calc (∫⁻ y in F5 q₁.1, ‖g y‖ₑ) / volume (F5 q₁.1)
                ≤ (∫⁻ y in shiftedDyadicCube ω' r.1 r.2, ‖g y‖ₑ) / volume (Q q₁.1) :=
                  ENNReal.div_le_div (lintegral_mono_set hsub_r) hvol_le
              _ = (16 : ℝ≥0∞) ^ d *
                    ((∫⁻ y in shiftedDyadicCube ω' r.1 r.2, ‖g y‖ₑ) /
                      ((16 : ℝ≥0∞) ^ d * volume (Q q₁.1))) := by
                  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
                    ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
                      (Or.inl (ENNReal.pow_ne_top (by norm_num))),
                    ← mul_assoc, ← mul_assoc,
                    ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num))
                      (ENNReal.pow_ne_top (by norm_num)), one_mul]
          · push Not at hex
            have h0 : ∑ q ∈ fib, aCube q.1 * (Q q.1).indicator 1 x = 0 :=
              Finset.sum_eq_zero fun q hq => by rw [indicator_of_notMem (hex q hq), mul_zero]
            rw [h0]; exact zero_le
      _ = (16 : ℝ≥0∞) ^ d * ∑ r ∈ Rset,
            (⨍⁻ y in shiftedDyadicCube ω' r.1 r.2, ‖g y‖ₑ ∂volume) *
              (shiftedDyadicCube ω' r.1 r.2).indicator 1 x := by rw [Finset.mul_sum]
      _ ≤ (16 : ℝ≥0∞) ^ d * ∑' r : 𝒮 ω',
            (⨍⁻ y in shiftedDyadicCube ω' r.1.1 r.1.2, ‖g y‖ₑ ∂volume) *
              (shiftedDyadicCube ω' r.1.1 r.1.2).indicator 1 x := by
          refine mul_le_mul_right ?_ _
          let embR : {r // r ∈ Rset} → 𝒮 ω' := fun r => ⟨r.1, hRsub r.1 r.2⟩
          have hinj : Function.Injective embR := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : 𝒮 ω' → _) h)
          calc ∑ r ∈ Rset,
                (⨍⁻ y in shiftedDyadicCube ω' r.1 r.2, ‖g y‖ₑ ∂volume) *
                  (shiftedDyadicCube ω' r.1 r.2).indicator 1 x
              = ∑ r ∈ Rset.attach,
                  (⨍⁻ y in shiftedDyadicCube ω' r.1.1 r.1.2, ‖g y‖ₑ ∂volume) *
                    (shiftedDyadicCube ω' r.1.1 r.1.2).indicator 1 x :=
                (Finset.sum_attach Rset _).symm
            _ = ∑ r ∈ Rset.attach.image embR,
                  (⨍⁻ y in shiftedDyadicCube ω' r.1.1 r.1.2, ‖g y‖ₑ ∂volume) *
                    (shiftedDyadicCube ω' r.1.1 r.1.2).indicator 1 x := by
                rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            _ ≤ _ := sum_le_tsum _

end DiniSparseDomination

end MeasureTheory
