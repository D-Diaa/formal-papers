module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Probability.BrownianMotion.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Dyadic Block Gluing and Brownian Bridge Interpolation for KMT Coupling

This module provides two reusable reductions under standard Lean axioms for Komlós–Major–Tusnády
(KMT) strong
coupling:

1. **Brownian bridge interpolation from i.i.d. standard Gaussian increments**: given any
   probability space `(Ω₀, P₀)` carrying an i.i.d. `gaussianReal 0 1` sequence `Z : ℕ → Ω₀ → ℝ`,
   interpolating between integer times using independent unit-interval Brownian bridges produces
   a pathwise-continuous standard Brownian motion `W` on `Ω₀ × (ℕ → C(unitInterval, ℝ))` that
   agrees identically with `∑ j ∈ Finset.range k, Z j ω.1` at every integer `k : ℕ`.
2. **Dyadic block concatenation**: given independent dyadic block couplings of sizes `2^m`
   (`m = 0, 1, 2, ...`) whose endpoint deviations have a uniform exponential moment bound `C₁`
   and whose block maximal deviations have exponential moment growth at most `K₀ * 2 ^ (A * m)`,
   concatenating the blocks via `Measure.infinitePi` and interpolating with Brownian bridges yields
   an infinite-horizon KMT strong coupling satisfying the full exponential tail inequality for all
   `n ≥ 1` and `x ≥ 0`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Brownian bridge interpolation from i.i.d. standard Gaussian increments -/

section BrownianBridgeInterpolation

/-- Unit-interval continuous path interpolating linearly from `0` to `z` plus the Brownian bridge
associated to a continuous path `γ : C(unitInterval, ℝ)`. -/
def kmtBridgePath (z : ℝ) (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := (t : ℝ) * z + (γ t - γ 0 - (t : ℝ) * (γ 1 - γ 0))
  continuous_toFun := by
    have ht : Continuous (fun t : unitInterval ↦ (t : ℝ)) := continuous_subtype_val
    exact (ht.mul continuous_const).add
      (((γ.continuous.sub continuous_const).sub (ht.mul continuous_const)))

@[simp]
lemma kmtBridgePath_zero (z : ℝ) (γ : C(unitInterval, ℝ)) :
    kmtBridgePath z γ 0 = 0 := by
  simp [kmtBridgePath]

@[simp]
lemma kmtBridgePath_one (z : ℝ) (γ : C(unitInterval, ℝ)) :
    kmtBridgePath z γ 1 = z := by
  simp [kmtBridgePath]

/-- Continuous real-time process built by gluing unit-interval Brownian bridges driven by
increments `Z : ℕ → Ω₀ → ℝ` and independent unit-interval Wiener paths. -/
noncomputable def kmtGluedBrownian {Ω₀ : Type*} (Z : ℕ → Ω₀ → ℝ)
    (t : ℝ≥0) (ω : Ω₀ × (ℕ → C(unitInterval, ℝ))) : ℝ :=
  gluedWienerProcess t (fun k ↦ kmtBridgePath (Z k ω.1) (ω.2 k))

lemma kmtGluedBrownian_natCast {Ω₀ : Type*} (Z : ℕ → Ω₀ → ℝ)
    (n : ℕ) (ω : Ω₀ × (ℕ → C(unitInterval, ℝ))) :
    kmtGluedBrownian Z (n : ℝ≥0) ω = ∑ k ∈ Finset.range n, Z k ω.1 := by
  rw [kmtGluedBrownian, gluedWienerProcess_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

lemma continuous_kmtGluedBrownian {Ω₀ : Type*} (Z : ℕ → Ω₀ → ℝ)
    (ω : Ω₀ × (ℕ → C(unitInterval, ℝ))) :
    Continuous (fun t : ℝ≥0 ↦ kmtGluedBrownian Z t ω) :=
  continuous_gluedWienerProcess (fun k ↦ kmtBridgePath (Z k ω.1) (ω.2 k))

private noncomputable def kmtLocalTime (k : ℕ) (t : ℝ≥0) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((t : ℝ) - (k : ℝ))

private lemma kmtLocalTime_of_lt {k : ℕ} {t : ℝ≥0} (hk : k < ⌊(t : ℝ)⌋₊) :
    kmtLocalTime k t = 1 := by
  have h1 : (1 : ℝ) ≤ (t : ℝ) - (k : ℝ) := by
    have hk1 : (k : ℝ) + 1 ≤ (⌊(t : ℝ)⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    linarith [Nat.floor_le t.coe_nonneg]
  exact Set.projIcc_of_right_le zero_le_one h1

private lemma kmtLocalTime_floor (t : ℝ≥0) :
    kmtLocalTime ⌊(t : ℝ)⌋₊ t =
      ⟨(t : ℝ) - (⌊(t : ℝ)⌋₊ : ℝ),
        ⟨sub_nonneg.mpr (Nat.floor_le t.coe_nonneg),
          sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (t : ℝ)).le⟩⟩ := by
  ext
  have h0 : 0 ≤ (t : ℝ) - (⌊(t : ℝ)⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le t.coe_nonneg)
  have h1 : (t : ℝ) - (⌊(t : ℝ)⌋₊ : ℝ) ≤ 1 :=
    sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (t : ℝ)).le
  simp [kmtLocalTime, Set.coe_projIcc, h0, h1]

private lemma kmtLocalTime_of_gt {k : ℕ} {t : ℝ≥0} (hk : ⌊(t : ℝ)⌋₊ < k) :
    kmtLocalTime k t = 0 := by
  have h0 : (t : ℝ) - (k : ℝ) ≤ 0 := by
    have hk1 : (⌊(t : ℝ)⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    linarith [Nat.lt_floor_add_one (t : ℝ)]
  exact Set.projIcc_of_le_left zero_le_one h0

private lemma kmtLocalTime_mono (k : ℕ) : Monotone (kmtLocalTime k) := fun _ _ hst ↦
  Set.monotone_projIcc zero_le_one (sub_le_sub_right (NNReal.coe_le_coe.mpr hst) (k : ℝ))

private lemma gluedWienerProcess_eq_sum_kmtLocalTime {N : ℕ} {t : ℝ≥0} (hN : ⌊(t : ℝ)⌋₊ < N)
    (ω : ℕ → C(unitInterval, ℝ)) :
    gluedWienerProcess t ω =
      ∑ k ∈ Finset.range N, (ω k (kmtLocalTime k t) - ω k 0) := by
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hN), Finset.sum_range_succ]
  have hlt : ∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, (ω k (kmtLocalTime k t) - ω k 0) =
      ∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, (ω k 1 - ω k 0) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [kmtLocalTime_of_lt (Finset.mem_range.mp hk)]
  have hgt : ∑ k ∈ Finset.Ico (⌊(t : ℝ)⌋₊ + 1) N, (ω k (kmtLocalTime k t) - ω k 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [kmtLocalTime_of_gt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1), sub_self]
  rw [hlt, kmtLocalTime_floor, hgt, add_zero, gluedWienerProcess_def]

private lemma sum_coe_kmtLocalTime {N : ℕ} {t : ℝ≥0} (hN : ⌊(t : ℝ)⌋₊ < N) :
    ∑ k ∈ Finset.range N, (kmtLocalTime k t : ℝ) = (t : ℝ) := by
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hN), Finset.sum_range_succ]
  have hlt : ∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, (kmtLocalTime k t : ℝ) = (⌊(t : ℝ)⌋₊ : ℝ) := by
    rw [Finset.sum_congr rfl fun k hk ↦ congrArg Subtype.val
      (kmtLocalTime_of_lt (Finset.mem_range.mp hk))]
    simp
  have hgt : ∑ k ∈ Finset.Ico (⌊(t : ℝ)⌋₊ + 1) N, (kmtLocalTime k t : ℝ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [kmtLocalTime_of_gt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1)]
      rfl
  rw [hlt, kmtLocalTime_floor, hgt]
  simp

private lemma kmtBridgePath_eval_eq (z : ℝ) (γ : C(unitInterval, ℝ)) (u : unitInterval) :
    kmtBridgePath z γ u - kmtBridgePath z γ 0 =
      (u : ℝ) * z + ((γ u - γ 0) - (u : ℝ) * (γ 1 - γ 0)) := by
  simp [kmtBridgePath]

/-- Product measure of countably many independent unit-interval standard Wiener measures. -/
noncomputable abbrev kmtWienerPi : Measure (ℕ → C(unitInterval, ℝ)) :=
  Measure.infinitePi (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)))

private lemma isGaussianProcess_kmtGluedBrownian {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z : ℕ → Ω₀ → ℝ}
    (hZ_indep : iIndepFun Z P₀) (hZ_law : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P₀) :
    IsGaussianProcess (kmtGluedBrownian Z) (P₀.prod kmtWienerPi) := by
  classical
  let P : Measure (Ω₀ × (ℕ → C(unitInterval, ℝ))) := P₀.prod kmtWienerPi
  let hW1 : IsWienerMeasure 1 (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
    isWienerMeasure_wienerMeasure 1
  let Q : (ℕ ⊕ (ℕ × unitInterval)) → (Ω₀ × (ℕ → C(unitInterval, ℝ))) → ℝ := fun idx ω ↦
    match idx with
    | Sum.inl k => Z k ω.1
    | Sum.inr p => ω.2 p.1 p.2
  have hQ_gauss : IsGaussianProcess Q P := ⟨fun I ↦ by
    let I₁ : Finset ℕ := I.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
    let I₂ : Finset (ℕ × unitInterval) := I.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have hZ_gauss : HasGaussianLaw (fun ω₀ : Ω₀ ↦ fun k : I₁ ↦ Z k.1 ω₀) P₀ := by
      have hind₁ : iIndepFun (fun k : I₁ ↦ Z k.1) P₀ :=
        hZ_indep.precomp Subtype.val_injective
      exact hind₁.hasGaussianLaw fun k ↦ (hZ_law k.1).hasGaussianLaw
    have hW_gauss : HasGaussianLaw
        (fun ω₂ : ℕ → C(unitInterval, ℝ) ↦ fun p : I₂ ↦ ω₂ p.1.1 p.1.2) kmtWienerPi :=
      hW1.isGaussianProcess_eval_infinitePi.hasGaussianLaw I₂
    have hg1 : HasGaussianLaw
        (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦ fun k : I₁ ↦ Z k.1 ω.1) P := by
      have : IsGaussian (P₀.map (fun ω₀ : Ω₀ ↦ fun k : I₁ ↦ Z k.1 ω₀)) := hZ_gauss.isGaussian_map
      exact ((⟨hZ_gauss.aemeasurable, rfl⟩ : HasLaw _ _ P₀).fun_comp
        (measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).hasLaw).hasGaussianLaw
    have hg2 : HasGaussianLaw
        (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦ fun p : I₂ ↦ ω.2 p.1.1 p.1.2) P := by
      have : IsGaussian (kmtWienerPi.map (fun ω₂ : ℕ → C(unitInterval, ℝ) ↦
          fun p : I₂ ↦ ω₂ p.1.1 p.1.2)) := hW_gauss.isGaussian_map
      exact ((⟨hW_gauss.aemeasurable, rfl⟩ : HasLaw _ _ kmtWienerPi).fun_comp
        (measurePreserving_snd (μ := P₀) (ν := kmtWienerPi)).hasLaw).hasGaussianLaw
    have hpair : HasGaussianLaw
        (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦
          ((fun k : I₁ ↦ Z k.1 ω.1), (fun p : I₂ ↦ ω.2 p.1.1 p.1.2))) P :=
      IndepFun.hasGaussianLaw hg1 hg2
        (indepFun_prod₀ hZ_gauss.aemeasurable hW_gauss.aemeasurable)
    let L₀ : ((I₁ → ℝ) × (I₂ → ℝ)) →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun v i ↦
          match i with
          | ⟨Sum.inl k, hi⟩ => v.1 ⟨k, Finset.mem_preimage.mpr hi⟩
          | ⟨Sum.inr p, hi⟩ => v.2 ⟨p, Finset.mem_preimage.mpr hi⟩
        map_add' := fun x y ↦ by
          ext ⟨s, hs⟩; cases s <;> rfl
        map_smul' := fun c x ↦ by
          ext ⟨s, hs⟩; cases s <;> rfl }
    refine (hpair.map L₀.toContinuousLinearMap).congr (.of_forall fun ω ↦ ?_)
    ext ⟨s, hs⟩
    cases s <;> rfl⟩
  refine hQ_gauss.of_isGaussianProcess fun t ↦ ?_
  let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
  let I : Finset (ℕ ⊕ (ℕ × unitInterval)) :=
    (Finset.range N).image Sum.inl ∪
      ((Finset.range N).image (fun k ↦ Sum.inr (k, kmtLocalTime k t)) ∪
        ((Finset.range N).image (fun k ↦ Sum.inr (k, (0 : unitInterval))) ∪
          (Finset.range N).image (fun k ↦ Sum.inr (k, (1 : unitInterval)))))
  have hmZ (k : Finset.range N) : Sum.inl k.1 ∈ I :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2)
  have hmt (k : Finset.range N) : Sum.inr (k.1, kmtLocalTime k.1 t) ∈ I :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))
  have hm0 (k : Finset.range N) : Sum.inr (k.1, (0 : unitInterval)) ∈ I :=
    Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2)))
  have hm1 (k : Finset.range N) : Sum.inr (k.1, (1 : unitInterval)) ∈ I :=
    Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ k.2)))
  let L₀ : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun x := ∑ k ∈ (Finset.range N).attach,
        ((kmtLocalTime k.1 t : ℝ) * x ⟨Sum.inl k.1, hmZ k⟩ +
          ((x ⟨Sum.inr (k.1, kmtLocalTime k.1 t), hmt k⟩ -
              x ⟨Sum.inr (k.1, (0 : unitInterval)), hm0 k⟩) -
            (kmtLocalTime k.1 t : ℝ) *
              (x ⟨Sum.inr (k.1, (1 : unitInterval)), hm1 k⟩ -
                x ⟨Sum.inr (k.1, (0 : unitInterval)), hm0 k⟩)))
      map_add' x y := by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' c x := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  refine ⟨I, L₀.toContinuousLinearMap, fun ω ↦ ?_⟩
  rw [kmtGluedBrownian, gluedWienerProcess_eq_sum_kmtLocalTime (Nat.lt_succ_self _) _,
    ← Finset.sum_attach (Finset.range N)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [L₀, Q] using kmtBridgePath_eval_eq (Z k.1 ω.1) (ω.2 k.1) (kmtLocalTime k.1 t)

private lemma hasLaw_wiener_inc_prod {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (k : ℕ) (u : unitInterval) :
    HasLaw (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦ ω.2 k u - ω.2 k 0)
      (gaussianReal 0 (1 * ⟨(u : ℝ) - (0 : ℝ), sub_nonneg.mpr u.2.1⟩))
      (P₀.prod kmtWienerPi) := by
  let hW1 : IsWienerMeasure 1 (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
    isWienerMeasure_wienerMeasure 1
  exact (hW1.hasLaw_sub_eval (zero_le : (0 : unitInterval) ≤ u)).fun_comp
    (((measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) k).comp
      (measurePreserving_snd (μ := P₀))).hasLaw)

private lemma integral_kmtGluedBrownian {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z : ℕ → Ω₀ → ℝ}
    (hZ_law : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P₀) (t : ℝ≥0) :
    ∫ ω, kmtGluedBrownian Z t ω ∂(P₀.prod kmtWienerPi) = 0 := by
  let P : Measure (Ω₀ × (ℕ → C(unitInterval, ℝ))) := P₀.prod kmtWienerPi
  let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
  let T (k : ℕ) (ω : Ω₀ × (ℕ → C(unitInterval, ℝ))) : ℝ :=
    (kmtLocalTime k t : ℝ) * Z k ω.1 +
      ((ω.2 k (kmtLocalTime k t) - ω.2 k 0) -
        (kmtLocalTime k t : ℝ) * (ω.2 k 1 - ω.2 k 0))
  have heq : kmtGluedBrownian Z t = fun ω ↦ ∑ k ∈ Finset.range N, T k ω := by
    ext ω
    rw [kmtGluedBrownian, gluedWienerProcess_eq_sum_kmtLocalTime (Nat.lt_succ_self _) _]
    exact Finset.sum_congr rfl fun k _ ↦
      kmtBridgePath_eval_eq (Z k ω.1) (ω.2 k) (kmtLocalTime k t)
  have hZ_int (k : ℕ) : Integrable (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦ Z k ω.1) P :=
    ((hZ_law k).fun_comp
      (measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).hasLaw).hasGaussianLaw.integrable
  have hB_law (k : ℕ) (u : unitInterval) := hasLaw_wiener_inc_prod (P₀ := P₀) k u
  have hT_int (k : ℕ) : Integrable (T k) P :=
    ((hZ_int k).const_mul _).add
      (((hB_law k (kmtLocalTime k t)).hasGaussianLaw.integrable).sub
        (((hB_law k 1).hasGaussianLaw.integrable).const_mul _))
  rw [heq, integral_finsetSum _ fun k _ ↦ hT_int k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h1 : ∫ ω, Z k ω.1 ∂P = 0 :=
    (((hZ_law k).fun_comp
      (measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).hasLaw).integral_eq).trans
      integral_id_gaussianReal
  have h2 (u : unitInterval) : ∫ ω, (ω.2 k u - ω.2 k 0) ∂P = 0 :=
    ((hB_law k u).integral_eq).trans integral_id_gaussianReal
  have hi1 : Integrable (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦
      (kmtLocalTime k t : ℝ) * Z k ω.1) P := (hZ_int k).const_mul _
  have hi2 : Integrable (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦
      ω.2 k (kmtLocalTime k t) - ω.2 k 0) P :=
    (hB_law k (kmtLocalTime k t)).hasGaussianLaw.integrable
  have hi3 : Integrable (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦
      (kmtLocalTime k t : ℝ) * (ω.2 k 1 - ω.2 k 0)) P :=
    ((hB_law k 1).hasGaussianLaw.integrable).const_mul _
  have hi23 : Integrable (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦
      (ω.2 k (kmtLocalTime k t) - ω.2 k 0) -
        (kmtLocalTime k t : ℝ) * (ω.2 k 1 - ω.2 k 0)) P := hi2.sub hi3
  dsimp only [T]
  rw [integral_add hi1 hi23, integral_sub hi2 hi3,
    integral_const_mul, integral_const_mul, h1, h2 _, h2 1]
  ring

private lemma covariance_kmtGluedBrownian_of_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z : ℕ → Ω₀ → ℝ}
    (hZ_indep : iIndepFun Z P₀) (hZ_law : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P₀)
    {s t : ℝ≥0} (hst : s ≤ t) :
    cov[kmtGluedBrownian Z s, kmtGluedBrownian Z t; P₀.prod kmtWienerPi] = (s : ℝ) := by
  let P : Measure (Ω₀ × (ℕ → C(unitInterval, ℝ))) := P₀.prod kmtWienerPi
  let hW1 : IsWienerMeasure 1 (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
    isWienerMeasure_wienerMeasure 1
  let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
  have htN : ⌊(t : ℝ)⌋₊ < N := Nat.lt_succ_self _
  have hsN : ⌊(s : ℝ)⌋₊ < N := (Nat.floor_mono (NNReal.coe_le_coe.mpr hst)).trans_lt htN
  let A (r : ℝ≥0) (k : ℕ) (ω : Ω₀ × (ℕ → C(unitInterval, ℝ))) : ℝ :=
    (kmtLocalTime k r : ℝ) * Z k ω.1
  let B (r : ℝ≥0) (k : ℕ) (ω : Ω₀ × (ℕ → C(unitInterval, ℝ))) : ℝ :=
    (ω.2 k (kmtLocalTime k r) - ω.2 k 0) -
      (kmtLocalTime k r : ℝ) * (ω.2 k 1 - ω.2 k 0)
  let T (r : ℝ≥0) (k : ℕ) (ω : Ω₀ × (ℕ → C(unitInterval, ℝ))) : ℝ := A r k ω + B r k ω
  have hZ_mem (k : ℕ) : MemLp (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦ Z k ω.1) 2 P :=
    ((hZ_law k).fun_comp
      (measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).hasLaw).hasGaussianLaw.memLp_two
  have hB_law (k : ℕ) (u : unitInterval) := hasLaw_wiener_inc_prod (P₀ := P₀) k u
  have hA_mem (r : ℝ≥0) (k : ℕ) : MemLp (A r k) 2 P := (hZ_mem k).const_mul _
  have hB_mem (r : ℝ≥0) (k : ℕ) : MemLp (B r k) 2 P :=
    ((hB_law k (kmtLocalTime k r)).hasGaussianLaw.memLp_two).sub
      (((hB_law k 1).hasGaussianLaw.memLp_two).const_mul _)
  have hT_mem (r : ℝ≥0) (k : ℕ) : MemLp (T r k) 2 P := (hA_mem r k).add (hB_mem r k)
  have heq_s : kmtGluedBrownian Z s = fun ω ↦ ∑ k ∈ Finset.range N, T s k ω := by
    ext ω
    rw [kmtGluedBrownian, gluedWienerProcess_eq_sum_kmtLocalTime hsN _]
    exact Finset.sum_congr rfl fun k _ ↦
      kmtBridgePath_eval_eq (Z k ω.1) (ω.2 k) (kmtLocalTime k s)
  have heq_t : kmtGluedBrownian Z t = fun ω ↦ ∑ k ∈ Finset.range N, T t k ω := by
    ext ω
    rw [kmtGluedBrownian, gluedWienerProcess_eq_sum_kmtLocalTime htN _]
    exact Finset.sum_congr rfl fun k _ ↦
      kmtBridgePath_eval_eq (Z k ω.1) (ω.2 k) (kmtLocalTime k t)
  rw [heq_s, heq_t, covariance_fun_sum_fun_sum' (fun k _ ↦ hT_mem s k) (fun j _ ↦ hT_mem t j)]
  have hcov_AB (r₁ r₂ : ℝ≥0) (k j : ℕ) : cov[A r₁ k, B r₂ j; P] = 0 := by
    have hma : AEMeasurable (fun ω₀ : Ω₀ ↦ (kmtLocalTime k r₁ : ℝ) * Z k ω₀) P₀ :=
      ((hZ_law k).aemeasurable).const_mul _
    have hmb : AEMeasurable (fun ω₂ : ℕ → C(unitInterval, ℝ) ↦
        (ω₂ j (kmtLocalTime j r₂) - ω₂ j 0) -
          (kmtLocalTime j r₂ : ℝ) * (ω₂ j 1 - ω₂ j 0)) kmtWienerPi := by
      refine Measurable.aemeasurable ?_
      exact (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply j)).sub
        ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply j))).sub
        ((((ContinuousMap.measurable_eval 1).comp (measurable_pi_apply j)).sub
          ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply j))).const_mul _)
    exact (indepFun_prod₀ hma hmb).covariance_eq_zero (hA_mem r₁ k) (hB_mem r₂ j)
  have hcov_BA (r₁ r₂ : ℝ≥0) (k j : ℕ) : cov[B r₁ k, A r₂ j; P] = 0 := by
    rw [covariance_comm]; exact hcov_AB r₂ r₁ j k
  have hW_indep := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)))
  have hcov_TT (k j : ℕ) :
      cov[T s k, T t j; P] = cov[A s k, A t j; P] + cov[B s k, B t j; P] := by
    have h1 : T s k = A s k + B s k := rfl
    have h2 : T t j = A t j + B t j := rfl
    rw [h1, h2, covariance_add_left (hA_mem s k) (hB_mem s k) ((hA_mem t j).add (hB_mem t j)),
      covariance_add_right (hA_mem s k) (hA_mem t j) (hB_mem t j),
      covariance_add_right (hB_mem s k) (hA_mem t j) (hB_mem t j),
      hcov_AB, hcov_BA, add_zero, zero_add]
  have hinner (k : ℕ) (hk : k ∈ Finset.range N) :
      ∑ j ∈ Finset.range N, cov[T s k, T t j; P] = (kmtLocalTime k s : ℝ) := by
    rw [Finset.sum_eq_single k]
    · rw [hcov_TT]
      have hAA : cov[A s k, A t k; P] =
          (kmtLocalTime k s : ℝ) * (kmtLocalTime k t : ℝ) := by
        dsimp only [A]
        rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_self (hZ_mem k).aemeasurable]
        have hvar1 : Var[fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦ Z k ω.1; P] = 1 := by
          have hl := (hZ_law k).fun_comp
            (measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).hasLaw
          rw [hl.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
        rw [hvar1, mul_one]
      have hBB : cov[B s k, B t k; P] =
          (kmtLocalTime k s : ℝ) -
            (kmtLocalTime k s : ℝ) * (kmtLocalTime k t : ℝ) := by
        have hmpk : MeasurePreserving (fun ω : Ω₀ × (ℕ → C(unitInterval, ℝ)) ↦ ω.2 k) P
            (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
          (measurePreserving_eval_infinitePi
            (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) k).comp
            measurePreserving_snd
        let f (r : ℝ≥0) (γ : C(unitInterval, ℝ)) : ℝ :=
          (γ (kmtLocalTime k r) - γ 0) - (kmtLocalTime k r : ℝ) * (γ 1 - γ 0)
        have hfm (r : ℝ≥0) : Measurable (f r) :=
          ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval 0)).sub
            (((ContinuousMap.measurable_eval 1).sub (ContinuousMap.measurable_eval 0)).const_mul _)
        change cov[fun ω ↦ f s (ω.2 k), fun ω ↦ f t (ω.2 k); P] = _
        rw [hmpk.hasLaw.covariance_fun_comp (hfm s).aemeasurable (hfm t).aemeasurable]
        have hm (u : unitInterval) : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ u - γ 0) 2
            (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
          (hW1.hasLaw_sub_eval (zero_le : (0 : unitInterval) ≤ u)).hasGaussianLaw.memLp_two
        have hcov_inc (u v : unitInterval) :
            cov[fun γ : C(unitInterval, ℝ) ↦ γ u - γ 0,
                fun γ : C(unitInterval, ℝ) ↦ γ v - γ 0;
                (stdWienerMeasure : Measure C(unitInterval, ℝ))] = min (u : ℝ) (v : ℝ) := by
          rw [covariance_fun_sub_fun_sub (hW1.hasGaussianLaw_eval u).memLp_two
              (hW1.hasGaussianLaw_eval 0).memLp_two (hW1.hasGaussianLaw_eval v).memLp_two
              (hW1.hasGaussianLaw_eval 0).memLp_two,
            hW1.covariance_eval, hW1.covariance_eval, hW1.covariance_eval, hW1.covariance_eval]
          simp [u.2.1, v.2.1]
        dsimp only [f]
        rw [covariance_fun_sub_fun_sub (hm (kmtLocalTime k s))
            ((hm 1).const_mul (kmtLocalTime k s : ℝ)) (hm (kmtLocalTime k t))
            ((hm 1).const_mul (kmtLocalTime k t : ℝ)),
          covariance_const_mul_right, covariance_const_mul_left,
          covariance_const_mul_left, covariance_const_mul_right,
          hcov_inc, hcov_inc, hcov_inc, hcov_inc,
          Set.Icc.coe_one,
          min_eq_left (Subtype.coe_le_coe.mpr (kmtLocalTime_mono k hst)),
          min_eq_left (kmtLocalTime k s).2.2,
          min_eq_right (kmtLocalTime k t).2.2, min_self]
        ring
      rw [hAA, hBB]; ring
    · intro j _ hjk
      rw [hcov_TT]
      have hAA0 : cov[A s k, A t j; P] = 0 := by
        let fa (ω₀ : Ω₀) : ℝ := (kmtLocalTime k s : ℝ) * Z k ω₀
        let fb (ω₀ : Ω₀) : ℝ := (kmtLocalTime j t : ℝ) * Z j ω₀
        change cov[fun ω ↦ fa ω.1, fun ω ↦ fb ω.1; P] = 0
        rw [(measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).hasLaw.covariance_fun_comp
          ((hZ_law k).aemeasurable.const_mul _) ((hZ_law j).aemeasurable.const_mul _)]
        exact ((hZ_indep.indepFun hjk.symm).comp (measurable_const_mul _)
          (measurable_const_mul _)).covariance_eq_zero
          ((hZ_law k).hasGaussianLaw.memLp_two.const_mul _)
          ((hZ_law j).hasGaussianLaw.memLp_two.const_mul _)
      have hBB0 : cov[B s k, B t j; P] = 0 := by
        let fk (γ : C(unitInterval, ℝ)) : ℝ :=
          (γ (kmtLocalTime k s) - γ 0) - (kmtLocalTime k s : ℝ) * (γ 1 - γ 0)
        let fj (γ : C(unitInterval, ℝ)) : ℝ :=
          (γ (kmtLocalTime j t) - γ 0) - (kmtLocalTime j t : ℝ) * (γ 1 - γ 0)
        have hmfk : Measurable fk :=
          ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval 0)).sub
            (((ContinuousMap.measurable_eval 1).sub (ContinuousMap.measurable_eval 0)).const_mul _)
        have hmfj : Measurable fj :=
          ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval 0)).sub
            (((ContinuousMap.measurable_eval 1).sub (ContinuousMap.measurable_eval 0)).const_mul _)
        have hfk_ae : AEMeasurable (fun ω₂ : ℕ → C(unitInterval, ℝ) ↦ fk (ω₂ k)) kmtWienerPi :=
          (hmfk.comp (measurable_pi_apply k)).aemeasurable
        have hfj_ae : AEMeasurable (fun ω₂ : ℕ → C(unitInterval, ℝ) ↦ fj (ω₂ j)) kmtWienerPi :=
          (hmfj.comp (measurable_pi_apply j)).aemeasurable
        change cov[fun ω ↦ fk (ω.2 k), fun ω ↦ fj (ω.2 j); P] = 0
        rw [(measurePreserving_snd (μ := P₀) (ν := kmtWienerPi)).hasLaw.covariance_fun_comp
          hfk_ae hfj_ae]
        have hmem_k : MemLp (fun ω₂ : ℕ → C(unitInterval, ℝ) ↦ fk (ω₂ k)) 2 kmtWienerPi := by
          have hlaw (u : unitInterval) :=
            (hW1.hasLaw_sub_eval (zero_le : (0 : unitInterval) ≤ u)).fun_comp
              (measurePreserving_eval_infinitePi
                (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) k).hasLaw
          exact (hlaw (kmtLocalTime k s)).hasGaussianLaw.memLp_two.sub
            ((hlaw 1).hasGaussianLaw.memLp_two.const_mul _)
        have hmem_j : MemLp (fun ω₂ : ℕ → C(unitInterval, ℝ) ↦ fj (ω₂ j)) 2 kmtWienerPi := by
          have hlaw (u : unitInterval) :=
            (hW1.hasLaw_sub_eval (zero_le : (0 : unitInterval) ≤ u)).fun_comp
              (measurePreserving_eval_infinitePi
                (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) j).hasLaw
          exact (hlaw (kmtLocalTime j t)).hasGaussianLaw.memLp_two.sub
            ((hlaw 1).hasGaussianLaw.memLp_two.const_mul _)
        exact ((hW_indep.indepFun hjk.symm).comp hmfk hmfj).covariance_eq_zero hmem_k hmem_j
      rw [hAA0, hBB0, add_zero]
    · exact fun hk_not ↦ absurd hk hk_not
  rw [Finset.sum_congr rfl hinner, sum_coe_kmtLocalTime hsN]

/-- **Brownian bridge interpolation**: given any i.i.d. `gaussianReal 0 1` sequence `Z` on
`(Ω₀, P₀)`, `kmtGluedBrownian Z` is a standard real Brownian motion on `P₀.prod kmtWienerPi`
whose integer-time values equal `∑ k ∈ Finset.range n, Z k ω.1`. -/
theorem isBrownianReal_kmtGluedBrownian {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z : ℕ → Ω₀ → ℝ}
    (hZ_indep : iIndepFun Z P₀) (hZ_law : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P₀) :
    IsBrownianReal (kmtGluedBrownian Z) (P₀.prod kmtWienerPi) where
  toIsPreBrownianReal :=
    (isGaussianProcess_kmtGluedBrownian hZ_indep hZ_law).isPreBrownianReal_of_covariance
      (integral_kmtGluedBrownian hZ_law) fun _ _ hst ↦
        covariance_kmtGluedBrownian_of_le hZ_indep hZ_law hst
  cont := .of_forall (continuous_kmtGluedBrownian Z)

end BrownianBridgeInterpolation

/-! ### 2. Dyadic block concatenation for infinite-horizon KMT coupling -/

section DyadicBlockConcatenation

/-- Canonical bijection between `ℕ` and the disjoint union `Σ m : ℕ, Fin (2 ^ m)` of dyadic
blocks of lengths `1, 2, 4, 8, ...`, sending block `m` to `[2^m - 1, 2^(m+1) - 1)`. -/
def kmtDyadicEquiv : ℕ ≃ Σ m : ℕ, Fin (2 ^ m) where
  toFun n :=
    ⟨Nat.log 2 (n + 1),
      ⟨n + 1 - 2 ^ Nat.log 2 (n + 1), by
        have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
        have hle : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 :=
          Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
        rw [pow_succ'] at hlt
        omega⟩⟩
  invFun p := 2 ^ p.1 - 1 + p.2.1
  left_inv n := by
    dsimp only
    have hle : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    have hpos : 1 ≤ 2 ^ Nat.log 2 (n + 1) := Nat.one_le_two_pow
    omega
  right_inv p := by
    rcases p with ⟨m, ⟨i, hi⟩⟩
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsum : 2 ^ m - 1 + i + 1 = 2 ^ m + i := by omega
    have hlog : Nat.log 2 (2 ^ m + i) = m := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ']; omega))
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    have h1 : Nat.log 2 (2 ^ m - 1 + i + 1) = m := by rw [hsum, hlog]
    refine Sigma.ext h1 ?_
    refine (Fin.heq_ext_iff (congrArg (fun a ↦ 2 ^ a) h1)).mpr ?_
    dsimp only
    rw [hsum, hlog]
    omega

private lemma kmtDyadicEquiv_symm_apply (m : ℕ) (i : Fin (2 ^ m)) :
    kmtDyadicEquiv.symm ⟨m, i⟩ = 2 ^ m - 1 + i.1 := rfl

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert j t hjt ih =>
    by_cases ht : t.Nonempty
    · have hEq : (fun a ↦ (insert j t).sup' hs (fun i ↦ f i a)) =
          fun a ↦ max (f j a) (t.sup' ht (fun i ↦ f i a)) := by
        ext a; exact Finset.sup'_insert ht _
      rw [hEq]
      exact (hf j (Finset.mem_insert_self j t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have ht' : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht'
      simpa using hf j (Finset.mem_insert_self j ∅)

/-- Type of one dyadic block of size `2^m` holding coupled `(X, Z)` increments. -/
abbrev KmtBlock (m : ℕ) : Type := (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)

/-- Endpoint deviation `|∑ i, (p.1 i - p.2 i)|` of a coupled block `p : KmtBlock m`. -/
def kmtBlockEndDev (m : ℕ) (p : KmtBlock m) : ℝ :=
  |∑ i : Fin (2 ^ m), (p.1 i - p.2 i)|

/-- Definitional unfolding of `kmtBlockEndDev`. -/
lemma kmtBlockEndDev_def (m : ℕ) (p : KmtBlock m) :
    kmtBlockEndDev m p = |∑ i : Fin (2 ^ m), (p.1 i - p.2 i)| := by rfl

/-- Maximal partial-sum deviation `max_{0 ≤ r ≤ 2^m} |∑_{i < r} (p.1 i - p.2 i)|` of a coupled
block `p : KmtBlock m`. -/
noncomputable def kmtBlockMaxDev (m : ℕ) (p : KmtBlock m) : ℝ :=
  (Finset.range (2 ^ m + 1)).sup' Finset.nonempty_range_add_one
    (fun r ↦ |∑ i : Fin (2 ^ m) with i.1 < r, (p.1 i - p.2 i)|)

/-- Definitional unfolding of `kmtBlockMaxDev`. -/
lemma kmtBlockMaxDev_def (m : ℕ) (p : KmtBlock m) :
    kmtBlockMaxDev m p = (Finset.range (2 ^ m + 1)).sup' Finset.nonempty_range_add_one
      (fun r ↦ |∑ i : Fin (2 ^ m) with i.1 < r, (p.1 i - p.2 i)|) := by rfl

lemma measurable_kmtBlockEndDev (m : ℕ) : Measurable (kmtBlockEndDev m) :=
  continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd))

lemma measurable_kmtBlockMaxDev (m : ℕ) : Measurable (kmtBlockMaxDev m) :=
  measurable_finset_sup' Finset.nonempty_range_add_one fun _ _ ↦
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))

lemma kmtBlockMaxDev_nonneg (m : ℕ) (p : KmtBlock m) : 0 ≤ kmtBlockMaxDev m p :=
  le_trans (abs_nonneg _)
    (Finset.le_sup' (f := fun r ↦ |∑ i : Fin (2 ^ m) with i.1 < r, (p.1 i - p.2 i)|)
      (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

lemma kmtBlockEndDev_le_maxDev (m : ℕ) (p : KmtBlock m) :
    kmtBlockEndDev m p ≤ kmtBlockMaxDev m p := by
  have hmem : 2 ^ m ∈ Finset.range (2 ^ m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hle := Finset.le_sup'
    (f := fun r ↦ |∑ i : Fin (2 ^ m) with i.1 < r, (p.1 i - p.2 i)|) hmem
  have hfilt : (Finset.univ.filter fun i : Fin (2 ^ m) ↦ i.1 < 2 ^ m) = Finset.univ := by
    ext i; simp
  rw [kmtBlockEndDev, kmtBlockMaxDev]
  rwa [hfilt] at hle

private lemma kmtPartialSum_block_decomp (f : ∀ m : ℕ, Fin (2 ^ m) → ℝ) (k : ℕ) :
    ∃ (m₀ : ℕ) (r : ℕ), r ≤ 2 ^ m₀ ∧ (m₀ = 0 ∨ 2 ^ m₀ ≤ k) ∧
      ∑ j ∈ Finset.range k, f (kmtDyadicEquiv j).1 (kmtDyadicEquiv j).2 =
        (∑ m ∈ Finset.range m₀, ∑ i : Fin (2 ^ m), f m i) +
          ∑ i : Fin (2 ^ m₀) with i.1 < r, f m₀ i := by
  by_cases hk0 : k = 0
  · refine ⟨0, 0, by norm_num, Or.inl rfl, ?_⟩
    subst hk0; simp
  · let m₀ : ℕ := Nat.log 2 k
    have hpow_le : 2 ^ m₀ ≤ k := Nat.pow_log_le_self 2 hk0
    have hpow_lt : k < 2 ^ (m₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have hpow_pos : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow
    let r : ℕ := k + 1 - 2 ^ m₀
    have hr_le : r ≤ 2 ^ m₀ := by rw [pow_succ'] at hpow_lt; omega
    refine ⟨m₀, r, hr_le, Or.inr hpow_le, ?_⟩
    have hsplit : k = (2 ^ m₀ - 1) + r := by omega
    have hsum1 : ∑ j ∈ Finset.range (2 ^ m₀ - 1),
        f (kmtDyadicEquiv j).1 (kmtDyadicEquiv j).2 =
        ∑ m ∈ Finset.range m₀, ∑ i : Fin (2 ^ m), f m i := by
      clear hr_le hsplit hpow_lt hpow_le hk0 r
      induction m₀ with
      | zero => simp
      | succ m ih =>
        have h1 : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 2 ^ m := by
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [pow_succ']; omega
        rw [h1, Finset.sum_range_add, ih, Finset.sum_range_succ]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (fun x ↦
          f (kmtDyadicEquiv (2 ^ m - 1 + x)).1 (kmtDyadicEquiv (2 ^ m - 1 + x)).2)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinv : kmtDyadicEquiv (2 ^ m - 1 + i.1) = ⟨m, i⟩ :=
          kmtDyadicEquiv.apply_symm_apply ⟨m, i⟩
        rw [hinv]
    rw [hsplit, Finset.sum_range_add, hsum1]
    congr 1
    refine (Finset.sum_nbij (fun i : Fin (2 ^ m₀) ↦ i.1) ?_ ?_ ?_ ?_).symm
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro x hx
      have hxr : x < r := Finset.mem_range.mp hx
      refine ⟨⟨x, lt_of_lt_of_le hxr hr_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr⟩, rfl⟩
    · intro i _
      have hinv : kmtDyadicEquiv (2 ^ m₀ - 1 + i.1) = ⟨m₀, i⟩ :=
        kmtDyadicEquiv.apply_symm_apply ⟨m₀, i⟩
      rw [hinv]

private lemma iIndepFun_dyadicConcat {μb : ∀ m : ℕ, Measure (KmtBlock m)}
    [∀ m, IsProbabilityMeasure (μb m)]
    (proj : ∀ m : ℕ, KmtBlock m → Fin (2 ^ m) → ℝ)
    (hproj_meas : ∀ m i, Measurable (fun p : KmtBlock m ↦ proj m p i))
    (hproj_indep : ∀ m, iIndepFun (fun i p ↦ proj m p i) (μb m)) :
    iIndepFun (fun k (ω : ∀ m, KmtBlock m) ↦
      proj (kmtDyadicEquiv k).1 (ω (kmtDyadicEquiv k).1) (kmtDyadicEquiv k).2)
      (Measure.infinitePi μb) := by
  classical
  let P := Measure.infinitePi μb
  let Y (k : ℕ) (ω : ∀ m, KmtBlock m) : ℝ :=
    proj (kmtDyadicEquiv k).1 (ω (kmtDyadicEquiv k).1) (kmtDyadicEquiv k).2
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let M : Finset ℕ := S.image (fun k ↦ (kmtDyadicEquiv k).1)
  let B' (m : ℕ) : Set (KmtBlock m) :=
    ⋂ i ∈ (Finset.univ.filter fun i : Fin (2 ^ m) ↦ kmtDyadicEquiv.symm ⟨m, i⟩ ∈ S),
      (fun p : KmtBlock m ↦ proj m p i) ⁻¹' sets (kmtDyadicEquiv.symm ⟨m, i⟩)
  have hB'_meas (m : ℕ) : MeasurableSet (B' m) :=
    MeasurableSet.biInter (Set.to_countable _) fun i hi ↦
      (hproj_meas m i) (hsets _ (Finset.mem_filter.mp hi).2)
  have hY_symm (m : ℕ) (i : Fin (2 ^ m)) (ω : ∀ j, KmtBlock j) :
      Y (kmtDyadicEquiv.symm ⟨m, i⟩) ω = proj m (ω m) i := by
    dsimp only [Y]
    rw [kmtDyadicEquiv.apply_symm_apply]
  have hinter : (⋂ k ∈ S, Y k ⁻¹' sets k) = ⋂ m ∈ M, (fun ω : ∀ m, KmtBlock m ↦ ω m) ⁻¹' B' m := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, B', Finset.mem_filter, Finset.mem_univ,
      true_and, M, Finset.mem_image]
    constructor
    · intro h m ⟨_, _, _⟩ i hi
      have h1 := h (kmtDyadicEquiv.symm ⟨m, i⟩) hi
      rwa [hY_symm] at h1
    · intro h k hk
      have h2 := h (kmtDyadicEquiv k).1 ⟨k, hk, rfl⟩ (kmtDyadicEquiv k).2 (by simpa using hk)
      simpa [Y] using h2
  rw [hinter]
  have hblocks := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (TauCeti.Probability.iIndepFun_eval_infinitePi μb)) M (fun m _ ↦ hB'_meas m)
  rw [hblocks]
  have hblock_eval (m : ℕ) :
      P ((fun ω : ∀ j, KmtBlock j ↦ ω m) ⁻¹' B' m) =
        ∏ i ∈ (Finset.univ.filter fun i : Fin (2 ^ m) ↦ kmtDyadicEquiv.symm ⟨m, i⟩ ∈ S),
          P (Y (kmtDyadicEquiv.symm ⟨m, i⟩) ⁻¹' sets (kmtDyadicEquiv.symm ⟨m, i⟩)) := by
    have hmp := measurePreserving_eval_infinitePi μb m
    rw [hmp.measure_preimage (hB'_meas m).nullMeasurableSet]
    have hin := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hproj_indep m))
      (Finset.univ.filter fun i : Fin (2 ^ m) ↦ kmtDyadicEquiv.symm ⟨m, i⟩ ∈ S)
      (sets := fun i ↦ sets (kmtDyadicEquiv.symm ⟨m, i⟩))
      (fun i hi ↦ hsets _ (Finset.mem_filter.mp hi).2)
    rw [show B' m = _ from rfl, hin]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hset_eq : Y (kmtDyadicEquiv.symm ⟨m, i⟩) ⁻¹' sets (kmtDyadicEquiv.symm ⟨m, i⟩) =
        (fun ω : ∀ j, KmtBlock j ↦ ω m) ⁻¹'
          ((fun p : KmtBlock m ↦ proj m p i) ⁻¹' sets (kmtDyadicEquiv.symm ⟨m, i⟩)) := by
      ext ω
      simp only [Set.mem_preimage, hY_symm]
    rw [hset_eq, hmp.measure_preimage ((hproj_meas m i)
      (hsets _ (Finset.mem_filter.mp hi).2)).nullMeasurableSet]
  rw [Finset.prod_congr rfl fun m _ ↦ hblock_eval m]
  rw [← Finset.prod_sigma (f := fun p : (m : ℕ) × Fin (2 ^ m) ↦
    P (Y (kmtDyadicEquiv.symm p) ⁻¹' sets (kmtDyadicEquiv.symm p)))]
  refine Finset.prod_nbij' (fun p ↦ kmtDyadicEquiv.symm ⟨p.1, p.2⟩)
    (fun k ↦ ⟨(kmtDyadicEquiv k).1, (kmtDyadicEquiv k).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
  · intro k hk
    refine Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨k, hk, rfl⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩
  · intro ⟨m, i⟩ _; exact kmtDyadicEquiv.apply_symm_apply ⟨m, i⟩
  · intro k _; simp
  · intro ⟨m, i⟩ _; rfl

/-- **Infinite-horizon KMT coupling from dyadic block exponential-moment bounds**:
if for every dyadic scale `m : ℕ` there exists a coupling `μb m` of `2^m` i.i.d. `ν`-variables
with `2^m` i.i.d. `gaussianReal 0 1` variables whose endpoint deviation has a uniform exponential
moment `≤ C₁` and whose block maximal deviation has exponential moment `≤ K₀ * 2 ^ (A * m)`,
then concatenating independent blocks via `Measure.infinitePi` and interpolating with Brownian
bridges produces a full infinite-horizon KMT strong coupling. -/
theorem kmt_of_dyadic_block_lintegral {ν : Measure ℝ}
    {lam₀ C₁ K₀ A : ℝ} (hlam₀ : 0 < lam₀) (hC₁ : 1 ≤ C₁) (hK₀ : 1 ≤ K₀) (hA : 0 ≤ A)
    (μb : ∀ m : ℕ, Measure (KmtBlock m)) [∀ m, IsProbabilityMeasure (μb m)]
    (hX_indep : ∀ m, iIndepFun (fun i (p : KmtBlock m) ↦ p.1 i) (μb m))
    (hX_law : ∀ m i, HasLaw (fun p : KmtBlock m ↦ p.1 i) ν (μb m))
    (hZ_indep : ∀ m, iIndepFun (fun i (p : KmtBlock m) ↦ p.2 i) (μb m))
    (hZ_law : ∀ m i, HasLaw (fun p : KmtBlock m ↦ p.2 i) (gaussianReal 0 1) (μb m))
    (hend : ∀ m, ∫⁻ p, ENNReal.ofReal (Real.exp (lam₀ * kmtBlockEndDev m p)) ∂(μb m) ≤
      ENNReal.ofReal C₁)
    (hmax : ∀ m, ∫⁻ p, ENNReal.ofReal (Real.exp (lam₀ * kmtBlockMaxDev m p)) ∂(μb m) ≤
      ENNReal.ofReal (K₀ * (2 : ℝ) ^ (A * (m : ℝ)))) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) ν P) ∧
        IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x <
            (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              (fun k ↦ |∑ j ∈ Finset.range k, X j ω - W (k : ℝ≥0) ω|)} ≤
            K * Real.exp (-lam * x) := by
  let Ω₀ : Type := ∀ m : ℕ, KmtBlock m
  let P₀ : Measure Ω₀ := Measure.infinitePi μb
  let X₀ (k : ℕ) (ω₀ : Ω₀) : ℝ := (ω₀ (kmtDyadicEquiv k).1).1 (kmtDyadicEquiv k).2
  let Z₀ (k : ℕ) (ω₀ : Ω₀) : ℝ := (ω₀ (kmtDyadicEquiv k).1).2 (kmtDyadicEquiv k).2
  have hX₀_indep : iIndepFun X₀ P₀ :=
    iIndepFun_dyadicConcat (fun m p ↦ p.1)
      (fun m i ↦ (measurable_pi_apply i).comp measurable_fst) hX_indep
  have hZ₀_indep : iIndepFun Z₀ P₀ :=
    iIndepFun_dyadicConcat (fun m p ↦ p.2)
      (fun m i ↦ (measurable_pi_apply i).comp measurable_snd) hZ_indep
  have hX₀_law (k : ℕ) : HasLaw (X₀ k) ν P₀ :=
    (hX_law (kmtDyadicEquiv k).1 (kmtDyadicEquiv k).2).fun_comp
      (measurePreserving_eval_infinitePi μb (kmtDyadicEquiv k).1).hasLaw
  have hZ₀_law (k : ℕ) : HasLaw (Z₀ k) (gaussianReal 0 1) P₀ :=
    (hZ_law (kmtDyadicEquiv k).1 (kmtDyadicEquiv k).2).fun_comp
      (measurePreserving_eval_infinitePi μb (kmtDyadicEquiv k).1).hasLaw
  let Ω : Type := Ω₀ × (ℕ → C(unitInterval, ℝ))
  let P : Measure Ω := P₀.prod kmtWienerPi
  let X (k : ℕ) (ω : Ω) : ℝ := X₀ k ω.1
  let W : ℝ≥0 → Ω → ℝ := kmtGluedBrownian Z₀
  have hX_ind : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpre : (⋂ k ∈ S, X k ⁻¹' sets k) = Prod.fst ⁻¹' (⋂ k ∈ S, X₀ k ⁻¹' sets k) := by
      ext ω; simp [X]
    have hmS : MeasurableSet (⋂ k ∈ S, X₀ k ⁻¹' sets k) :=
      MeasurableSet.biInter (Finset.countable_toSet _) fun k hk ↦
        (((measurable_pi_apply _).comp measurable_fst).comp (measurable_pi_apply _)) (hsets k hk)
    rw [hpre, (measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).measure_preimage
        hmS.nullMeasurableSet,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX₀_indep) S hsets]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hmk : MeasurableSet (X₀ k ⁻¹' sets k) :=
      (((measurable_pi_apply _).comp measurable_fst).comp (measurable_pi_apply _)) (hsets k hk)
    rw [show X k ⁻¹' sets k = Prod.fst ⁻¹' (X₀ k ⁻¹' sets k) from rfl,
      (measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).measure_preimage hmk.nullMeasurableSet]
  have hX_l (k : ℕ) : HasLaw (X k) ν P :=
    (hX₀_law k).fun_comp (measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).hasLaw
  have hW_bm : IsBrownianReal W P := isBrownianReal_kmtGluedBrownian hZ₀_indep hZ₀_law
  let base : ℝ := 2 * C₁ * (2 : ℝ) ^ A
  have hbase_gt1 : 1 < base := by
    have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ A := Real.one_le_rpow (by norm_num) hA
    nlinarith
  have hlog_base_pos : 0 < Real.log base := Real.log_pos hbase_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := Real.log base / Real.log 2
  have hB_pos : 0 < B := div_pos hlog_base_pos hlog2_pos
  let C : ℝ := B / lam₀
  have hC_pos : 0 < C := div_pos hB_pos hlam₀
  refine ⟨C, K₀, lam₀, hC_pos, by linarith, hlam₀, Ω, inferInstance, P, inferInstance, X, W,
    hX_ind, hX_l, hW_bm, ?_⟩
  intro n hn x hx
  let M : ℕ := Nat.log 2 n
  have h2M_le : 2 ^ M ≤ n := Nat.pow_log_le_self 2 (by omega)
  let D (ω₀ : Ω₀) : ℝ :=
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ |∑ j ∈ Finset.range k, (X₀ j ω₀ - Z₀ j ω₀)|)
  have hD_eq (ω : Ω) :
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |∑ j ∈ Finset.range k, X j ω - W (k : ℝ≥0) ω|) = D ω.1 := by
    refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k _ ↦ ?_
    rw [show W (k : ℝ≥0) ω = ∑ j ∈ Finset.range k, Z₀ j ω.1 from kmtGluedBrownian_natCast Z₀ k ω,
      ← Finset.sum_sub_distrib]
  have hset_eq : {ω : Ω | C * Real.log (n : ℝ) + x <
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |∑ j ∈ Finset.range k, X j ω - W (k : ℝ≥0) ω|)} =
      Prod.fst ⁻¹' {ω₀ : Ω₀ | C * Real.log (n : ℝ) + x < D ω₀} := by
    ext ω
    change (C * Real.log (n : ℝ) + x < _) ↔ (C * Real.log (n : ℝ) + x < D ω.1)
    rw [hD_eq]
  have hX₀_meas (j : ℕ) : Measurable (X₀ j) :=
    ((measurable_pi_apply _).comp measurable_fst).comp (measurable_pi_apply _)
  have hZ₀_meas (j : ℕ) : Measurable (Z₀ j) :=
    ((measurable_pi_apply _).comp measurable_snd).comp (measurable_pi_apply _)
  have hD_meas : Measurable D :=
    measurable_finset_sup' Finset.nonempty_range_add_one fun _ _ ↦
      continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ ↦
        (hX₀_meas j).sub (hZ₀_meas j))
  rw [hset_eq, measureReal_def,
    (measurePreserving_fst (μ := P₀) (ν := kmtWienerPi)).measure_preimage
      (measurableSet_lt measurable_const hD_meas).nullMeasurableSet]
  have hD_le (ω₀ : Ω₀) :
      Real.exp (lam₀ * D ω₀) ≤
        ∑ r ∈ Finset.range (M + 1),
          (∏ m ∈ Finset.range r, Real.exp (lam₀ * kmtBlockEndDev m (ω₀ m))) *
            Real.exp (lam₀ * kmtBlockMaxDev r (ω₀ r)) := by
    have hsup_le : D ω₀ ≤
        (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
          (fun r ↦ (∑ m ∈ Finset.range r, kmtBlockEndDev m (ω₀ m)) +
            kmtBlockMaxDev r (ω₀ r)) := by
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases kmtPartialSum_block_decomp (fun m i ↦ (ω₀ m).1 i - (ω₀ m).2 i) k with
        ⟨m₀, r₀, hr₀, hkm₀, hdecomp⟩
      have hm₀_le : m₀ ≤ M := by
        rcases hkm₀ with rfl | hpow
        · exact Nat.zero_le M
        · exact Nat.le_log_of_pow_le (by norm_num) (hpow.trans hk_le)
      have htri : |∑ j ∈ Finset.range k, (X₀ j ω₀ - Z₀ j ω₀)| ≤
          (∑ m ∈ Finset.range m₀, kmtBlockEndDev m (ω₀ m)) + kmtBlockMaxDev m₀ (ω₀ m₀) := by
        rw [show (∑ j ∈ Finset.range k, (X₀ j ω₀ - Z₀ j ω₀)) =
            (∑ m ∈ Finset.range m₀, ∑ i : Fin (2 ^ m), ((ω₀ m).1 i - (ω₀ m).2 i)) +
              ∑ i : Fin (2 ^ m₀) with i.1 < r₀, ((ω₀ m₀).1 i - (ω₀ m₀).2 i) from hdecomp]
        refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
        exact Finset.le_sup'
          (f := fun r ↦ |∑ i : Fin (2 ^ m₀) with i.1 < r, ((ω₀ m₀).1 i - (ω₀ m₀).2 i)|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₀))
      exact htri.trans (Finset.le_sup'
        (f := fun r ↦ (∑ m ∈ Finset.range r, kmtBlockEndDev m (ω₀ m)) + kmtBlockMaxDev r (ω₀ r))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm₀_le)))
    have hexp_sup : Real.exp (lam₀ * D ω₀) ≤
        (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
          (fun r ↦ Real.exp (lam₀ * ((∑ m ∈ Finset.range r, kmtBlockEndDev m (ω₀ m)) +
            kmtBlockMaxDev r (ω₀ r)))) := by
      have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsup_le hlam₀.le)
      refine h1.trans ?_
      rcases Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
        (fun r ↦ (∑ m ∈ Finset.range r, kmtBlockEndDev m (ω₀ m)) + kmtBlockMaxDev r (ω₀ r))
        with ⟨r, hr, heq⟩
      rw [heq]
      exact Finset.le_sup'
        (f := fun r ↦ Real.exp (lam₀ * ((∑ m ∈ Finset.range r, kmtBlockEndDev m (ω₀ m)) +
          kmtBlockMaxDev r (ω₀ r)))) hr
    refine hexp_sup.trans ?_
    refine Finset.sup'_le _ _ fun r hr ↦ ?_
    have hterm : Real.exp (lam₀ * ((∑ m ∈ Finset.range r, kmtBlockEndDev m (ω₀ m)) +
        kmtBlockMaxDev r (ω₀ r))) =
        (∏ m ∈ Finset.range r, Real.exp (lam₀ * kmtBlockEndDev m (ω₀ m))) *
          Real.exp (lam₀ * kmtBlockMaxDev r (ω₀ r)) := by
      rw [mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun r ↦ (∏ m ∈ Finset.range r, Real.exp (lam₀ * kmtBlockEndDev m (ω₀ m))) *
        Real.exp (lam₀ * kmtBlockMaxDev r (ω₀ r)))
      (fun i _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le) hr
  have hlint : ∫⁻ ω₀, ENNReal.ofReal (Real.exp (lam₀ * D ω₀)) ∂P₀ ≤
      ENNReal.ofReal (K₀ * base ^ M) := by
    have hstep1 : ∫⁻ ω₀, ENNReal.ofReal (Real.exp (lam₀ * D ω₀)) ∂P₀ ≤
        ∑ r ∈ Finset.range (M + 1),
          ∫⁻ ω₀, ENNReal.ofReal ((∏ m ∈ Finset.range r,
            Real.exp (lam₀ * kmtBlockEndDev m (ω₀ m))) *
            Real.exp (lam₀ * kmtBlockMaxDev r (ω₀ r))) ∂P₀ := by
      calc ∫⁻ ω₀, ENNReal.ofReal (Real.exp (lam₀ * D ω₀)) ∂P₀
          ≤ ∫⁻ ω₀, ∑ r ∈ Finset.range (M + 1),
              ENNReal.ofReal ((∏ m ∈ Finset.range r,
                Real.exp (lam₀ * kmtBlockEndDev m (ω₀ m))) *
                Real.exp (lam₀ * kmtBlockMaxDev r (ω₀ r))) ∂P₀ := by
            refine lintegral_mono fun ω₀ ↦ ?_
            rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal (hD_le ω₀)
        _ = _ := lintegral_finsetSum _ fun r _ ↦
            ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _ fun m _ ↦
              (Real.measurable_exp.comp (measurable_const.mul
                (measurable_kmtBlockEndDev m))).comp (measurable_pi_apply m)).mul
              ((Real.measurable_exp.comp (measurable_const.mul
                (measurable_kmtBlockMaxDev r))).comp (measurable_pi_apply r)))
    have hterm_le (r : ℕ) (_ : r ∈ Finset.range (M + 1)) :
        ∫⁻ ω₀, ENNReal.ofReal ((∏ m ∈ Finset.range r,
          Real.exp (lam₀ * kmtBlockEndDev m (ω₀ m))) *
          Real.exp (lam₀ * kmtBlockMaxDev r (ω₀ r))) ∂P₀ ≤
          ENNReal.ofReal (C₁ ^ r * (K₀ * (2 : ℝ) ^ (A * (r : ℝ)))) := by
      let g (m : ℕ) (p : KmtBlock m) : ℝ≥0∞ :=
        if m = r then ENNReal.ofReal (Real.exp (lam₀ * kmtBlockMaxDev m p))
        else ENNReal.ofReal (Real.exp (lam₀ * kmtBlockEndDev m p))
      have hg_meas (m : ℕ) : Measurable (g m) := by
        by_cases hmr : m = r
        · have : (fun p : KmtBlock m ↦ if m = r then
              ENNReal.ofReal (Real.exp (lam₀ * kmtBlockMaxDev m p))
              else ENNReal.ofReal (Real.exp (lam₀ * kmtBlockEndDev m p))) =
              fun p ↦ ENNReal.ofReal (Real.exp (lam₀ * kmtBlockMaxDev m p)) := by
            ext p; simp [hmr]
          change Measurable (fun p : KmtBlock m ↦ if m = r then
              ENNReal.ofReal (Real.exp (lam₀ * kmtBlockMaxDev m p))
              else ENNReal.ofReal (Real.exp (lam₀ * kmtBlockEndDev m p)))
          rw [this]
          exact ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul (measurable_kmtBlockMaxDev m)))
        · have : (fun p : KmtBlock m ↦ if m = r then
              ENNReal.ofReal (Real.exp (lam₀ * kmtBlockMaxDev m p))
              else ENNReal.ofReal (Real.exp (lam₀ * kmtBlockEndDev m p))) =
              fun p ↦ ENNReal.ofReal (Real.exp (lam₀ * kmtBlockEndDev m p)) := by
            ext p; simp [hmr]
          change Measurable (fun p : KmtBlock m ↦ if m = r then
              ENNReal.ofReal (Real.exp (lam₀ * kmtBlockMaxDev m p))
              else ENNReal.ofReal (Real.exp (lam₀ * kmtBlockEndDev m p)))
          rw [this]
          exact ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul (measurable_kmtBlockEndDev m)))
      have hprod_eq (ω₀ : Ω₀) :
          ENNReal.ofReal ((∏ m ∈ Finset.range r, Real.exp (lam₀ * kmtBlockEndDev m (ω₀ m))) *
            Real.exp (lam₀ * kmtBlockMaxDev r (ω₀ r))) =
            ∏ m ∈ Finset.range (r + 1), g m (ω₀ m) := by
        rw [Finset.prod_range_succ, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦
            (Real.exp_pos _).le),
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
        congr 1
        · refine Finset.prod_congr rfl fun m hm ↦ ?_
          have hne : m ≠ r := ne_of_lt (Finset.mem_range.mp hm)
          simp [g, hne]
        · simp [g]
      simp_rw [hprod_eq]
      have hind_g : iIndepFun (fun m (ω₀ : Ω₀) ↦ g m (ω₀ m)) P₀ :=
        (TauCeti.Probability.iIndepFun_eval_infinitePi μb).comp g hg_meas
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind_g
        (fun m ↦ (hg_meas m).comp (measurable_pi_apply m)), Finset.prod_range_succ]
      have hleft : ∏ m ∈ Finset.range r, ∫⁻ ω₀, g m (ω₀ m) ∂P₀ ≤ ENNReal.ofReal (C₁ ^ r) := by
        calc ∏ m ∈ Finset.range r, ∫⁻ ω₀, g m (ω₀ m) ∂P₀
            ≤ ∏ _m ∈ Finset.range r, ENNReal.ofReal C₁ := by
              refine Finset.prod_le_prod fun m hm ↦ ?_
              have hne : m ≠ r := ne_of_lt (Finset.mem_range.mp hm)
              have hgm : (fun ω₀ : Ω₀ ↦ g m (ω₀ m)) =
                  (fun ω₀ : Ω₀ ↦ ENNReal.ofReal (Real.exp (lam₀ * kmtBlockEndDev m (ω₀ m)))) := by
                ext ω₀; simp [g, hne]
              rw [hgm]
              have hmeas_e : Measurable (fun p : KmtBlock m ↦
                  ENNReal.ofReal (Real.exp (lam₀ * kmtBlockEndDev m p))) :=
                ENNReal.measurable_ofReal.comp
                  (Real.measurable_exp.comp (measurable_const.mul (measurable_kmtBlockEndDev m)))
              have hmp := (measurePreserving_eval_infinitePi μb m).lintegral_comp hmeas_e
              simpa only [Function.comp_apply, Function.eval] using hmp.le.trans (hend m)
          _ = ENNReal.ofReal (C₁ ^ r) := by
              rw [Finset.prod_const, Finset.card_range,
                ENNReal.ofReal_pow (by linarith)]
      have hright : ∫⁻ ω₀, g r (ω₀ r) ∂P₀ ≤ ENNReal.ofReal (K₀ * (2 : ℝ) ^ (A * (r : ℝ))) := by
        have hgr : (fun ω₀ : Ω₀ ↦ g r (ω₀ r)) =
            (fun ω₀ : Ω₀ ↦ ENNReal.ofReal (Real.exp (lam₀ * kmtBlockMaxDev r (ω₀ r)))) := by
          ext ω₀; simp [g]
        rw [hgr]
        have hmeas_r : Measurable (fun p : KmtBlock r ↦
            ENNReal.ofReal (Real.exp (lam₀ * kmtBlockMaxDev r p))) :=
          ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul (measurable_kmtBlockMaxDev r)))
        have hmp := (measurePreserving_eval_infinitePi μb r).lintegral_comp hmeas_r
        simpa only [Function.comp_apply, Function.eval] using hmp.le.trans (hmax r)
      rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) r)]
      exact mul_le_mul' hleft hright
    refine hstep1.trans ?_
    calc ∑ r ∈ Finset.range (M + 1),
            ∫⁻ ω₀, ENNReal.ofReal ((∏ m ∈ Finset.range r,
              Real.exp (lam₀ * kmtBlockEndDev m (ω₀ m))) *
              Real.exp (lam₀ * kmtBlockMaxDev r (ω₀ r))) ∂P₀
        ≤ ∑ r ∈ Finset.range (M + 1),
            ENNReal.ofReal (C₁ ^ r * (K₀ * (2 : ℝ) ^ (A * (r : ℝ)))) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ _r ∈ Finset.range (M + 1),
            ENNReal.ofReal (C₁ ^ M * (K₀ * (2 : ℝ) ^ (A * (M : ℝ)))) := by
          refine Finset.sum_le_sum fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
          have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          refine mul_le_mul (pow_le_pow_right₀ hC₁ hrM)
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrM) hA)) (by linarith))
            (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _))
            (pow_nonneg (by linarith) _)
      _ = ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C₁ ^ M * (K₀ * (2 : ℝ) ^ (A * (M : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (K₀ * base ^ M) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hM_le_2M : ((M + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ M := by
            have hnat : M + 1 ≤ 2 ^ M := by
              clear h2M_le hn
              induction M with
              | zero => norm_num
              | succ k ih => rw [pow_succ']; omega
            exact_mod_cast hnat
          have hbase_pow : base ^ M = (2 : ℝ) ^ M * C₁ ^ M * (2 : ℝ) ^ (A * (M : ℝ)) := by
            dsimp only [base]
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ A) M,
              ← Real.rpow_mul (by norm_num)]
          rw [hbase_pow]
          have hnonneg : 0 ≤ K₀ * (C₁ ^ M * (2 : ℝ) ^ (A * (M : ℝ))) :=
            mul_nonneg (by linarith) (mul_nonneg (pow_nonneg (by linarith) _)
              (Real.rpow_nonneg (by norm_num) _))
          calc ((M + 1 : ℕ) : ℝ) * (C₁ ^ M * (K₀ * (2 : ℝ) ^ (A * (M : ℝ))))
              = ((M + 1 : ℕ) : ℝ) * (K₀ * (C₁ ^ M * (2 : ℝ) ^ (A * (M : ℝ)))) := by ring
            _ ≤ (2 : ℝ) ^ M * (K₀ * (C₁ ^ M * (2 : ℝ) ^ (A * (M : ℝ)))) :=
                mul_le_mul_of_nonneg_right hM_le_2M hnonneg
            _ = K₀ * ((2 : ℝ) ^ M * C₁ ^ M * (2 : ℝ) ^ (A * (M : ℝ))) := by ring
  have hmarkov :
      ENNReal.ofReal (Real.exp (lam₀ * (C * Real.log (n : ℝ) + x))) *
        P₀ {ω₀ : Ω₀ | C * Real.log (n : ℝ) + x < D ω₀} ≤
        ∫⁻ ω₀, ENNReal.ofReal (Real.exp (lam₀ * D ω₀)) ∂P₀ := by
    have hsub : {ω₀ : Ω₀ | C * Real.log (n : ℝ) + x < D ω₀} ⊆
        {ω₀ : Ω₀ | ENNReal.ofReal (Real.exp (lam₀ * (C * Real.log (n : ℝ) + x))) ≤
          ENNReal.ofReal (Real.exp (lam₀ * D ω₀))} := fun ω₀ hω₀ ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_of_lt hω₀) hlam₀.le))
    refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
    exact mul_meas_ge_le_lintegral₀
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hD_meas))).aemeasurable _
  have hbaseM_le : base ^ M ≤ Real.exp (lam₀ * (C * Real.log (n : ℝ))) := by
    have hM_log : (M : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have hle_real : ((2 : ℝ) ^ M) ≤ (n : ℝ) := by exact_mod_cast h2M_le
      calc (M : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ M) := (Real.log_pow 2 M).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log h2M_pos hle_real
    have hlamC : lam₀ * C = B := mul_div_cancel₀ B hlam₀.ne'
    rw [← mul_assoc, hlamC, show B = Real.log base / Real.log 2 from rfl,
      show base ^ M = Real.exp ((M : ℝ) * Real.log base) by
        rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) M)]]
    refine Real.exp_le_exp.mpr ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    calc (M : ℝ) * Real.log base * Real.log 2 = (M : ℝ) * Real.log 2 * Real.log base := by ring
      _ ≤ Real.log (n : ℝ) * Real.log base :=
          mul_le_mul_of_nonneg_right hM_log hlog_base_pos.le
      _ = Real.log base * Real.log (n : ℝ) := by ring
  have hfinal_enn :
      P₀ {ω₀ : Ω₀ | C * Real.log (n : ℝ) + x < D ω₀} ≤
        ENNReal.ofReal (K₀ * Real.exp (-lam₀ * x)) := by
    let c := ENNReal.ofReal (Real.exp (lam₀ * (C * Real.log (n : ℝ) + x)))
    have hpos_e : (0 : ℝ≥0∞) < c := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul : c * P₀ {ω₀ : Ω₀ | C * Real.log (n : ℝ) + x < D ω₀} ≤
        c * ENNReal.ofReal (K₀ * Real.exp (-lam₀ * x)) := by
      refine (hmarkov.trans hlint).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_split :
          Real.exp (lam₀ * (C * Real.log (n : ℝ) + x)) * Real.exp (-lam₀ * x) =
            Real.exp (lam₀ * (C * Real.log (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc K₀ * base ^ M ≤ K₀ * Real.exp (lam₀ * (C * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hbaseM_le (by linarith)
        _ = Real.exp (lam₀ * (C * Real.log (n : ℝ) + x)) * (K₀ * Real.exp (-lam₀ * x)) := by
            rw [← hexp_split]; ring
    calc P₀ {ω₀ : Ω₀ | C * Real.log (n : ℝ) + x < D ω₀}
        = c⁻¹ * (c * P₀ {ω₀ : Ω₀ | C * Real.log (n : ℝ) + x < D ω₀}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hpos_e.ne' hne_top, one_mul]
      _ ≤ c⁻¹ * (c * ENNReal.ofReal (K₀ * Real.exp (-lam₀ * x))) := mul_le_mul_right hmul c⁻¹
      _ = ENNReal.ofReal (K₀ * Real.exp (-lam₀ * x)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hpos_e.ne' hne_top, one_mul]
  have htoReal : (P₀ {ω₀ : Ω₀ | C * Real.log (n : ℝ) + x < D ω₀}).toReal ≤
      (ENNReal.ofReal (K₀ * Real.exp (-lam₀ * x))).toReal :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hfinal_enn
  exact htoReal.trans
    (ENNReal.toReal_ofReal (mul_nonneg (by linarith) (Real.exp_pos _).le)).le

end DyadicBlockConcatenation

end ProbabilityTheory
