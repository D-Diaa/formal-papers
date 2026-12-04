module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Modulated Locally Compact Abelian Groups, Character Averaging, and Asymptotic Decay

This module develops the abstract modulated topological group framework used in adelic harmonic
analysis: a commutative topological group `G` equipped with a continuous norm homomorphism
`ν : G →ₜ* ℝ≥0ˣ`, its closed norm-one subgroup `G¹ = ker ν`, and a continuous homomorphic
section `τ : ℝ≥0ˣ →ₜ* G` splitting `G ≃ₜ* G¹ × ℝ≥0ˣ`.

Over this splitting we formalize:
- the filter `|g| → 0+` (`normZeroPlusFilter`) and its `ε`-`δ` characterization;
- the core asymptotic reduction from a uniform norm-power bound
  `‖Φ(τ(t) h) t^(ε/2)‖ ≤ A` to `|g|^ε Φ(g) = o(1)` as `|g| → 0+` and uniform convergence of
  `sup_{h ∈ G¹} ‖Φ(τ(t) h) t^ε‖ → 0` as `t → 0+`, together with its section-free counterpart;
- unitarity of continuous `ℂˣ`-valued characters on compact groups, the normalized probability
  Haar measure on compact Hausdorff topological groups, and the character-averaged transform
  `Φ_ω(g) = ∫_{G¹} Φ(g h) ω(h)⁻¹ dμ(h)` with its equivariance, norm bound, and inherited
  little-o decay;
- the Hardy-Sobolev weights `w_{α, s}` and their smooth equivalents `w̃_{α, s}` together with
  positivity, continuity, norm-one invariance, two-sided equivalence `w ≤ w̃ ≤ 2 w`, and a
  concrete non-vacuity witness on `ℝ≥0ˣ`.

## Main declarations

* `NumberField.AdelicTheta.SUnitDecay.normOneSubgroup`,
  `NumberField.AdelicTheta.SUnitDecay.mem_normOneSubgroup_iff`,
  `NumberField.AdelicTheta.SUnitDecay.isClosed_normOneSubgroup`,
  `NumberField.AdelicTheta.SUnitDecay.modulatedProdEquiv`,
  `NumberField.AdelicTheta.SUnitDecay.modulated_decomp`:
  norm-one subgroup and topological group splitting along a continuous homomorphic section.
* `NumberField.AdelicTheta.SUnitDecay.normZeroPlusFilter`,
  `NumberField.AdelicTheta.SUnitDecay.posRealZeroPlusFilter`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_normZeroPlusFilter_nhds_zero_iff`: filters for
  `|g| → 0+` and `t → 0+`.
* `NumberField.AdelicTheta.SUnitDecay.norm_mul_rpow_le_mul_rpow_half`,
  `NumberField.AdelicTheta.SUnitDecay.norm_section_mul_rpow_le_of_global_bound`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_rpow_mul_zero_of_section_half_bound`,
  `NumberField.AdelicTheta.SUnitDecay.isLittleO_rpow_mul_one_of_section_half_bound`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_sSup_section_mul_rpow_zero`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_rpow_mul_zero_of_half_bound`,
  `NumberField.AdelicTheta.SUnitDecay.isLittleO_rpow_mul_one_of_half_bound`: asymptotic little-o
  decay from uniform half-exponent bounds.
* `NumberField.AdelicTheta.SUnitDecay.norm_continuousMonoidHom_eq_one_of_compactSpace`,
  `NumberField.AdelicTheta.SUnitDecay.norm_inv_continuousMonoidHom_eq_one_of_compactSpace`,
  `NumberField.AdelicTheta.SUnitDecay.compactProbHaar`,
  `NumberField.AdelicTheta.SUnitDecay.compactProbHaar_univ`,
  `NumberField.AdelicTheta.SUnitDecay.charTwistAvg`,
  `NumberField.AdelicTheta.SUnitDecay.charTwistAvg_mul_normOne`,
  `NumberField.AdelicTheta.SUnitDecay.norm_charTwistAvg_le`,
  `NumberField.AdelicTheta.SUnitDecay.norm_charTwistAvg_section_mul_rpow_le`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_rpow_mul_charTwistAvg_zero`,
  `NumberField.AdelicTheta.SUnitDecay.isLittleO_rpow_mul_charTwistAvg_one`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_sSup_section_charTwistAvg_mul_rpow_zero`:
  compact-group characters, normalized Haar probability measure, and character averaging.
* `NumberField.AdelicTheta.SUnitDecay.hardySobolevWeight`,
  `NumberField.AdelicTheta.SUnitDecay.hardySobolevSmoothWeight`,
  `NumberField.AdelicTheta.SUnitDecay.hardySobolevWeight_pos`,
  `NumberField.AdelicTheta.SUnitDecay.hardySobolevSmoothWeight_pos`,
  `NumberField.AdelicTheta.SUnitDecay.continuous_hardySobolevWeight`,
  `NumberField.AdelicTheta.SUnitDecay.continuous_hardySobolevSmoothWeight`,
  `NumberField.AdelicTheta.SUnitDecay.hardySobolevWeight_le_smooth`,
  `NumberField.AdelicTheta.SUnitDecay.hardySobolevSmoothWeight_le_two_mul`: Hardy-Sobolev weights
  and their two-sided equivalence.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Asymptotics NNReal Topology

namespace NumberField.AdelicTheta.SUnitDecay

private lemma nnreal_unit_coe_pos (t : ℝ≥0ˣ) : (0 : ℝ) < ((t : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (Units.zero_lt t)

private lemma nnreal_unit_coe_nonneg (t : ℝ≥0ˣ) : (0 : ℝ) ≤ ((t : ℝ≥0) : ℝ) :=
  (nnreal_unit_coe_pos t).le

private lemma continuous_nnreal_unit_coe : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
  NNReal.continuous_coe.comp Units.continuous_val

/-! ### Modulated group splitting and norm-one subgroup -/

section NormOneSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The norm-one subgroup `G¹ = ker ν` of a topological group equipped with a continuous norm
homomorphism `ν : G →ₜ* ℝ≥0ˣ`. -/
@[expose] def normOneSubgroup (ν : G →ₜ* ℝ≥0ˣ) : Subgroup G :=
  ν.toMonoidHom.ker

@[simp, grind =]
theorem mem_normOneSubgroup_iff (ν : G →ₜ* ℝ≥0ˣ) {g : G} :
    g ∈ normOneSubgroup ν ↔ ν g = 1 :=
  Iff.rfl

/-- The norm-one subgroup `ker ν` is closed in `G`. -/
theorem isClosed_normOneSubgroup (ν : G →ₜ* ℝ≥0ˣ) :
    IsClosed (normOneSubgroup ν : Set G) := by
  have h : (normOneSubgroup ν : Set G) = ν ⁻¹' {(1 : ℝ≥0ˣ)} := by
    ext g
    simp
  rw [h]
  exact isClosed_singleton.preimage ν.continuous

/-- Evaluating `ν` on `τ t * h` for a right inverse `τ` and `h ∈ normOneSubgroup ν` returns `t`. -/
theorem norm_section_mul_normOne (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ ν) (t : ℝ≥0ˣ) (h : normOneSubgroup ν) :
    ν (τ t * (h : G)) = t := by
  rw [map_mul, hτ t, (mem_normOneSubgroup_iff ν).mp h.2, mul_one]

end NormOneSubgroup

section ModulatedSplitting

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The topological group splitting `G ≃ₜ* G¹ × ℝ≥0ˣ` induced by a continuous homomorphic
section `τ : ℝ≥0ˣ →ₜ* G` of `ν : G →ₜ* ℝ≥0ˣ`. -/
def modulatedProdEquiv (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ ν) : G ≃ₜ* normOneSubgroup ν × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse ν τ hτ (fun _ ↦ mem_normOneSubgroup_iff ν)

@[simp]
theorem coe_modulatedProdEquiv_fst (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ ν) (g : G) :
    ((modulatedProdEquiv ν τ hτ g).1 : G) = g * (τ (ν g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst ν τ hτ
    (fun _ ↦ mem_normOneSubgroup_iff ν) g

@[simp]
theorem modulatedProdEquiv_snd (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ ν) (g : G) :
    (modulatedProdEquiv ν τ hτ g).2 = ν g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd ν τ hτ
    (fun _ ↦ mem_normOneSubgroup_iff ν) g

@[simp]
theorem modulatedProdEquiv_symm_apply (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ ν) (p : normOneSubgroup ν × ℝ≥0ˣ) :
    (modulatedProdEquiv ν τ hτ).symm p = (p.1 : G) * τ p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply ν τ hτ
    (fun _ ↦ mem_normOneSubgroup_iff ν) p

/-- Every `g : G` decomposes uniquely as `τ(ν g) * g₁` where `g₁ ∈ normOneSubgroup ν` is the
first component of `modulatedProdEquiv ν τ hτ g`. -/
theorem modulated_decomp (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ ν) (g : G) :
    g = τ (ν g) * ((modulatedProdEquiv ν τ hτ g).1 : G) := by
  rw [coe_modulatedProdEquiv_fst, mul_comm, inv_mul_cancel_right]

end ModulatedSplitting

/-! ### Filters for `|g| → 0+` and asymptotic decay via a section -/

section ZeroPlusFilters

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The filter on `G` corresponding to `|g| → 0+`, defined as the pullback of `𝓝[>] 0` along
`g ↦ ((ν g : ℝ≥0) : ℝ)`. -/
@[expose] def normZeroPlusFilter (ν : G →ₜ* ℝ≥0ˣ) : Filter G :=
  Filter.comap (fun g : G ↦ ((ν g : ℝ≥0) : ℝ)) (𝓝[>] (0 : ℝ))

theorem normZeroPlusFilter_def (ν : G →ₜ* ℝ≥0ˣ) :
    normZeroPlusFilter ν = Filter.comap (fun g : G ↦ ((ν g : ℝ≥0) : ℝ)) (𝓝[>] (0 : ℝ)) :=
  rfl

/-- The filter on `ℝ≥0ˣ` corresponding to `t → 0+`, defined as the pullback of `𝓝[>] 0` along
the canonical coercion `ℝ≥0ˣ → ℝ`. -/
@[expose] def posRealZeroPlusFilter : Filter ℝ≥0ˣ :=
  Filter.comap (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) (𝓝[>] (0 : ℝ))

theorem posRealZeroPlusFilter_def :
    posRealZeroPlusFilter = Filter.comap (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) (𝓝[>] (0 : ℝ)) :=
  rfl

private lemma tendsto_norm_coe_normZeroPlusFilter (ν : G →ₜ* ℝ≥0ˣ) :
    Tendsto (fun g : G ↦ ((ν g : ℝ≥0) : ℝ)) (normZeroPlusFilter ν) (𝓝[>] (0 : ℝ)) :=
  tendsto_comap

private lemma tendsto_coe_posRealZeroPlusFilter :
    Tendsto (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) posRealZeroPlusFilter (𝓝[>] (0 : ℝ)) :=
  tendsto_comap

private lemma tendsto_const_mul_rpow_half_nhdsGT {A ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ A * x ^ (ε / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (ε / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ (ε / 2))) :=
    ((Real.continuous_rpow_const hhalf.le).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  rw [Real.zero_rpow hhalf.ne'] at hrpow
  simpa only [mul_zero] using hrpow.const_mul A

/-- Characterization of convergence to `0` along `normZeroPlusFilter ν` in `ε`-`δ` form. -/
theorem tendsto_normZeroPlusFilter_nhds_zero_iff {E : Type*} [SeminormedAddCommGroup E]
    (ν : G →ₜ* ℝ≥0ˣ) (F : G → E) :
    Tendsto F (normZeroPlusFilter ν) (𝓝 0) ↔
      ∀ δ > 0, ∃ η > 0, ∀ g : G, ((ν g : ℝ≥0) : ℝ) < η → ‖F g‖ < δ := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h δ hδ
    have hev : ∀ᶠ g in normZeroPlusFilter ν, dist (F g) 0 < δ := h δ hδ
    rw [normZeroPlusFilter, Filter.eventually_comap] at hev
    obtain ⟨s, hs, hsub⟩ : ∃ s ∈ 𝓝[>] (0 : ℝ),
        ∀ y ∈ s, ∀ g : G, ((ν g : ℝ≥0) : ℝ) = y → dist (F g) 0 < δ :=
      ⟨_, hev, fun _ hy _ hgy ↦ hy _ hgy⟩
    rw [Metric.mem_nhdsWithin_iff] at hs
    rcases hs with ⟨η, hη, hball⟩
    refine ⟨η, hη, fun g hg ↦ ?_⟩
    have hmem : ((ν g : ℝ≥0) : ℝ) ∈ s := by
      apply hball
      refine ⟨?_, nnreal_unit_coe_pos (ν g)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (nnreal_unit_coe_pos (ν g))]
      exact hg
    simpa [dist_zero_right] using hsub ((ν g : ℝ≥0) : ℝ) hmem g rfl
  · intro h δ hδ
    rcases h δ hδ with ⟨η, hη, hbound⟩
    rw [normZeroPlusFilter, Filter.eventually_comap]
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hη) ?_
    rintro y hy g rfl
    simpa [dist_zero_right] using hbound g hy.2

/-- A uniform half-exponent bound along `τ` implies an `A * t^(ε/2)` bound at exponent `ε`. -/
theorem norm_mul_rpow_le_mul_rpow_half (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    {Φ : G → ℂ} {ε A : ℝ}
    (hbound : ∀ (t : ℝ≥0ˣ) (h : normOneSubgroup ν),
      ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A)
    (t : ℝ≥0ˣ) (h : normOneSubgroup ν) :
    ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖ ≤ A * ((t : ℝ≥0) : ℝ) ^ (ε / 2) := by
  have ht_pos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := nnreal_unit_coe_pos t
  have hpow : ((t : ℝ≥0) : ℝ) ^ ε = ((t : ℝ≥0) : ℝ) ^ (ε / 2) * ((t : ℝ≥0) : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add ht_pos, add_halves]
  have hmul :
      Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) =
        (Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)) *
          ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ) := by
    rw [hpow, Complex.ofReal_mul, mul_assoc]
  rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  exact mul_le_mul_of_nonneg_right (hbound t h) (Real.rpow_nonneg ht_pos.le _)

/-- A global norm-power bound restricts to the corresponding section bound for any continuous
homomorphic right inverse `τ` of `ν`. -/
theorem norm_section_mul_rpow_le_of_global_bound (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ ν) {Φ : G → ℂ} {r A : ℝ}
    (hbound : ∀ g : G, ‖Φ g * ((((ν g : ℝ≥0) : ℝ) ^ r : ℝ) : ℂ)‖ ≤ A)
    (t : ℝ≥0ˣ) (h : normOneSubgroup ν) :
    ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ r : ℝ) : ℂ)‖ ≤ A := by
  simpa [norm_section_mul_normOne ν τ hτ t h] using hbound (τ t * (h : G))

/-- Uniform fiber-supremum decay along a continuous homomorphic section:
`sup_{h ∈ G¹} ‖Φ(τ(t) h) t^ε‖ → 0` as `t → 0+`. -/
theorem tendsto_sSup_section_mul_rpow_zero (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    {Φ : G → ℂ} {ε A : ℝ} (hε : 0 < ε)
    (hbound : ∀ (t : ℝ≥0ˣ) (h : normOneSubgroup ν),
      ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A) :
    Tendsto
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun h : normOneSubgroup ν ↦
          ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖))
      posRealZeroPlusFilter (𝓝 0) := by
  refine squeeze_zero (g := fun t : ℝ≥0ˣ ↦ A * ((t : ℝ≥0) : ℝ) ^ (ε / 2)) (fun t ↦ ?_)
    (fun t ↦ ?_) ?_
  · apply Real.sSup_nonneg
    rintro _ ⟨h, rfl⟩
    exact norm_nonneg _
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨h, rfl⟩
    exact norm_mul_rpow_le_mul_rpow_half ν τ hbound t h
  · exact (tendsto_const_mul_rpow_half_nhdsGT hε).comp tendsto_coe_posRealZeroPlusFilter

/-- Direct (section-free) half-exponent bound implies `|g|^ε Φ(g) → 0` as `|g| → 0+`. -/
theorem tendsto_rpow_mul_zero_of_half_bound (ν : G →ₜ* ℝ≥0ˣ) {Φ : G → ℂ} {ε A : ℝ}
    (hε : 0 < ε)
    (hbound : ∀ g : G, ‖Φ g * ((((ν g : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A) :
    Tendsto (fun g : G ↦ ((((ν g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * Φ g)
      (normZeroPlusFilter ν) (𝓝 0) := by
  refine squeeze_zero_norm (a := fun g : G ↦ A * ((ν g : ℝ≥0) : ℝ) ^ (ε / 2)) (fun g ↦ ?_) ?_
  · have ht_pos : (0 : ℝ) < ((ν g : ℝ≥0) : ℝ) := nnreal_unit_coe_pos (ν g)
    have hpow :
        ((ν g : ℝ≥0) : ℝ) ^ ε =
          ((ν g : ℝ≥0) : ℝ) ^ (ε / 2) * ((ν g : ℝ≥0) : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add ht_pos, add_halves]
    have hmul :
        ((((ν g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * Φ g =
          (Φ g * ((((ν g : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)) *
            ((((ν g : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ) := by
      rw [hpow, Complex.ofReal_mul]
      ring
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    exact mul_le_mul_of_nonneg_right (hbound g) (Real.rpow_nonneg ht_pos.le _)
  · exact (tendsto_const_mul_rpow_half_nhdsGT hε).comp (tendsto_norm_coe_normZeroPlusFilter ν)

/-- Direct (section-free) half-exponent bound implies `|g|^ε Φ(g) = o(1)` as `|g| → 0+`. -/
theorem isLittleO_rpow_mul_one_of_half_bound (ν : G →ₜ* ℝ≥0ˣ) {Φ : G → ℂ} {ε A : ℝ}
    (hε : 0 < ε)
    (hbound : ∀ g : G, ‖Φ g * ((((ν g : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A) :
    (fun g : G ↦ ((((ν g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * Φ g) =o[normZeroPlusFilter ν]
      (fun _ : G ↦ (1 : ℂ)) :=
  (Asymptotics.isLittleO_one_iff (F := ℂ)).mpr (tendsto_rpow_mul_zero_of_half_bound ν hε hbound)

end ZeroPlusFilters

section AsymptoticDecay

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Core asymptotic decay: a uniform half-exponent bound `‖Φ(τ(t) h) t^(ε/2)‖ ≤ A` along a
continuous homomorphic section `τ` implies `|g|^ε Φ(g) → 0` as `|g| → 0+`. -/
theorem tendsto_rpow_mul_zero_of_section_half_bound (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ ν) {Φ : G → ℂ} {ε A : ℝ} (hε : 0 < ε)
    (hbound : ∀ (t : ℝ≥0ˣ) (h : normOneSubgroup ν),
      ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A) :
    Tendsto (fun g : G ↦ ((((ν g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * Φ g)
      (normZeroPlusFilter ν) (𝓝 0) := by
  refine squeeze_zero_norm (a := fun g : G ↦ A * ((ν g : ℝ≥0) : ℝ) ^ (ε / 2)) (fun g ↦ ?_) ?_
  · have hstep := norm_mul_rpow_le_mul_rpow_half ν τ hbound (ν g) (modulatedProdEquiv ν τ hτ g).1
    rw [← modulated_decomp ν τ hτ g, mul_comm] at hstep
    exact hstep
  · exact (tendsto_const_mul_rpow_half_nhdsGT hε).comp (tendsto_norm_coe_normZeroPlusFilter ν)

/-- Little-o formulation of `tendsto_rpow_mul_zero_of_section_half_bound`:
`|g|^ε Φ(g) = o(1)` as `|g| → 0+`. -/
theorem isLittleO_rpow_mul_one_of_section_half_bound (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ ν) {Φ : G → ℂ} {ε A : ℝ} (hε : 0 < ε)
    (hbound : ∀ (t : ℝ≥0ˣ) (h : normOneSubgroup ν),
      ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A) :
    (fun g : G ↦ ((((ν g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * Φ g) =o[normZeroPlusFilter ν]
      (fun _ : G ↦ (1 : ℂ)) :=
  (Asymptotics.isLittleO_one_iff (F := ℂ)).mpr
    (tendsto_rpow_mul_zero_of_section_half_bound ν τ hτ hε hbound)

end AsymptoticDecay

/-! ### Characters on compact groups, normalized Haar measure, and character averaging -/

section CompactCharacters

/-- Every continuous homomorphism `ω : H →ₜ* ℂˣ` on a compact group takes values on
the unit circle: `‖(ω h : ℂ)‖ = 1` for all `h : H`. -/
theorem norm_continuousMonoidHom_eq_one_of_compactSpace {H : Type*} [Group H]
    [TopologicalSpace H] [CompactSpace H]
    (ω : H →ₜ* ℂˣ) (h : H) : ‖(ω h : ℂ)‖ = 1 := by
  have hcont : Continuous (fun x : H ↦ ‖(ω x : ℂ)‖) :=
    continuous_norm.comp (Units.continuous_val.comp ω.continuous)
  have hbdd : BddAbove (Set.range fun x : H ↦ ‖(ω x : ℂ)‖) :=
    (isCompact_range hcont).bddAbove
  rcases hbdd with ⟨M, hM⟩
  have hle_one : ∀ x : H, ‖(ω x : ℂ)‖ ≤ 1 := by
    intro x
    by_contra hx
    push Not at hx
    have hpow : ∀ n : ℕ, ‖(ω x : ℂ)‖ ^ n ≤ M := by
      intro n
      have heq : ‖(ω (x ^ n) : ℂ)‖ = ‖(ω x : ℂ)‖ ^ n := by
        rw [map_pow, Units.val_pow_eq_pow_val, norm_pow]
      rw [← heq]
      exact hM ⟨x ^ n, rfl⟩
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hx).eventually_gt_atTop M |>.exists
    exact not_lt_of_ge (hpow n) hn
  have h1 : ‖(ω h : ℂ)‖ ≤ 1 := hle_one h
  have h2 : ‖(ω h⁻¹ : ℂ)‖ ≤ 1 := hle_one h⁻¹
  have hinv : ‖(ω h⁻¹ : ℂ)‖ = ‖(ω h : ℂ)‖⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv]
  rw [hinv] at h2
  have hpos : 0 < ‖(ω h : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero (ω h))
  have hge_one : 1 ≤ ‖(ω h : ℂ)‖ := by
    rcases (inv_le_one_iff₀).mp h2 with hle0 | hge
    · exact absurd hle0 (not_le_of_gt hpos)
    · exact hge
  exact le_antisymm h1 hge_one

/-- For a continuous homomorphism `ω : H →ₜ* ℂˣ` on a compact group,
`‖((ω h : ℂ)⁻¹)‖ = 1` for all `h : H`. -/
theorem norm_inv_continuousMonoidHom_eq_one_of_compactSpace {H : Type*} [Group H]
    [TopologicalSpace H] [CompactSpace H]
    (ω : H →ₜ* ℂˣ) (h : H) : ‖((ω h : ℂ)⁻¹)‖ = 1 := by
  rw [norm_inv, norm_continuousMonoidHom_eq_one_of_compactSpace ω h, inv_one]

/-- The canonical probability Haar measure on a compact topological group `H`,
normalized so that `compactProbHaar H Set.univ = 1`. -/
@[expose] noncomputable def compactProbHaar (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] :
    Measure H :=
  Measure.haarMeasure (⊤ : PositiveCompacts H)

/-- The canonical Haar measure on a compact topological group gives mass `1` to `Set.univ`. -/
theorem compactProbHaar_univ (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] :
    compactProbHaar H Set.univ = 1 := by
  simpa [compactProbHaar, PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts H)))

/-- `compactProbHaar H` is a probability measure. -/
instance isProbabilityMeasure_compactProbHaar (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] :
    IsProbabilityMeasure (compactProbHaar H) :=
  ⟨compactProbHaar_univ H⟩

/-- `compactProbHaar H` is a Haar measure on `H`. -/
instance isHaarMeasure_compactProbHaar (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] :
    Measure.IsHaarMeasure (compactProbHaar H) :=
  Measure.isHaarMeasure_haarMeasure (⊤ : PositiveCompacts H)

end CompactCharacters

section CharacterAveraging

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Character-averaged transform of `Φ : G → ℂ` over the norm-one subgroup `G¹ = normOneSubgroup ν`
against a continuous character `ω : normOneSubgroup ν →ₜ* ℂˣ` and measure `μ`:
`Φ_ω(g) = ∫_{h ∈ G¹} Φ(g * h) * (ω h)⁻¹ dμ(h)`. -/
@[expose] noncomputable def charTwistAvg {ν : G →ₜ* ℝ≥0ˣ} [MeasurableSpace (normOneSubgroup ν)]
    (μ : Measure (normOneSubgroup ν)) (Φ : G → ℂ) (ω : normOneSubgroup ν →ₜ* ℂˣ) (g : G) : ℂ :=
  ∫ h : normOneSubgroup ν, Φ (g * (h : G)) * ((ω h : ℂ)⁻¹) ∂μ

theorem charTwistAvg_def {ν : G →ₜ* ℝ≥0ˣ} [MeasurableSpace (normOneSubgroup ν)]
    (μ : Measure (normOneSubgroup ν)) (Φ : G → ℂ) (ω : normOneSubgroup ν →ₜ* ℂˣ) (g : G) :
    charTwistAvg μ Φ ω g = ∫ h : normOneSubgroup ν, Φ (g * (h : G)) * ((ω h : ℂ)⁻¹) ∂μ :=
  rfl

/-- `charTwistAvg` is `ω`-equivariant under translation by elements of `normOneSubgroup ν`
whenever `μ` is left-invariant. -/
theorem charTwistAvg_mul_normOne [IsTopologicalGroup G] {ν : G →ₜ* ℝ≥0ˣ}
    [MeasurableSpace (normOneSubgroup ν)] [BorelSpace (normOneSubgroup ν)]
    (μ : Measure (normOneSubgroup ν)) [μ.IsMulLeftInvariant]
    (Φ : G → ℂ) (ω : normOneSubgroup ν →ₜ* ℂˣ) (g : G) (h₀ : normOneSubgroup ν) :
    charTwistAvg μ Φ ω (g * (h₀ : G)) = (ω h₀ : ℂ) * charTwistAvg μ Φ ω g := by
  rw [charTwistAvg_def, charTwistAvg_def]
  have hshift :=
    integral_mul_left_eq_self (μ := μ)
      (fun h : normOneSubgroup ν ↦ Φ (g * (h : G)) * ((ω h : ℂ)⁻¹)) h₀
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  have hω : ((ω (h₀ * h) : ℂ)⁻¹) = (ω h₀ : ℂ)⁻¹ * (ω h : ℂ)⁻¹ := by
    rw [map_mul, Units.val_mul, mul_inv]
  have hne : (ω h₀ : ℂ) ≠ 0 := Units.ne_zero (ω h₀)
  simp only [Subgroup.coe_mul, mul_assoc, hω]
  ring_nf
  rw [mul_inv_cancel_right₀ hne]

/-- Pointwise norm bound on `charTwistAvg`: if `‖Φ(g * h)‖ ≤ B` for all `h ∈ normOneSubgroup ν`,
then `‖charTwistAvg μ Φ ω g‖ ≤ μ.real Set.univ * B`. -/
theorem norm_charTwistAvg_le {ν : G →ₜ* ℝ≥0ˣ} [CompactSpace (normOneSubgroup ν)]
    [MeasurableSpace (normOneSubgroup ν)]
    (μ : Measure (normOneSubgroup ν)) [IsFiniteMeasure μ]
    (Φ : G → ℂ) (ω : normOneSubgroup ν →ₜ* ℂˣ) (g : G) {B : ℝ}
    (hB : ∀ h : normOneSubgroup ν, ‖Φ (g * (h : G))‖ ≤ B) :
    ‖charTwistAvg μ Φ ω g‖ ≤ μ.real Set.univ * B := by
  have hae : ∀ᵐ (h : normOneSubgroup ν) ∂μ, ‖Φ (g * (h : G)) * ((ω h : ℂ)⁻¹)‖ ≤ B :=
    Filter.Eventually.of_forall fun h ↦ by
      rw [norm_mul, norm_inv_continuousMonoidHom_eq_one_of_compactSpace ω h, mul_one]
      exact hB h
  simpa [charTwistAvg_def, mul_comm] using norm_integral_le_of_norm_le_const (μ := μ) hae

/-- Integrating a uniform half-exponent bound over compact `G¹` yields an explicit
`(μ.real Set.univ * A) * t^(ε/2)` bound for `charTwistAvg μ Φ ω` at exponent `ε`. -/
theorem norm_charTwistAvg_section_mul_rpow_le (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    [CompactSpace (normOneSubgroup ν)] [MeasurableSpace (normOneSubgroup ν)]
    (μ : Measure (normOneSubgroup ν)) [IsFiniteMeasure μ]
    {Φ : G → ℂ} (ω : normOneSubgroup ν →ₜ* ℂˣ) {ε A : ℝ}
    (hbound : ∀ (t : ℝ≥0ˣ) (h : normOneSubgroup ν),
      ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A)
    (t : ℝ≥0ˣ) (g₁ : normOneSubgroup ν) :
    ‖charTwistAvg μ Φ ω (τ t * (g₁ : G)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖ ≤
      (μ.real Set.univ * A) * ((t : ℝ≥0) : ℝ) ^ (ε / 2) := by
  have ht_pos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := nnreal_unit_coe_pos t
  have hrpow_pos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos ht_pos _
  have hpow : ((t : ℝ≥0) : ℝ) ^ ε = ((t : ℝ≥0) : ℝ) ^ (ε / 2) * ((t : ℝ≥0) : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add ht_pos, add_halves]
  have hΦ_bound : ∀ h : normOneSubgroup ν,
      ‖Φ ((τ t * (g₁ : G)) * (h : G))‖ ≤ A / ((t : ℝ≥0) : ℝ) ^ (ε / 2) := by
    intro h
    have hstep := hbound t (g₁ * h)
    rw [Subgroup.coe_mul, ← mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hrpow_pos.le] at hstep
    exact (le_div_iff₀ hrpow_pos).mpr hstep
  have havg := norm_charTwistAvg_le μ Φ ω (τ t * (g₁ : G)) hΦ_bound
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  calc
    ‖charTwistAvg μ Φ ω (τ t * (g₁ : G))‖ * ((t : ℝ≥0) : ℝ) ^ ε
        ≤ (μ.real Set.univ * (A / ((t : ℝ≥0) : ℝ) ^ (ε / 2))) * ((t : ℝ≥0) : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right havg (Real.rpow_nonneg ht_pos.le _)
    _ = (μ.real Set.univ * A) * ((t : ℝ≥0) : ℝ) ^ (ε / 2) := by
      rw [hpow]
      field_simp [hrpow_pos.ne']

/-- Character-averaged decay: under a uniform half-exponent bound along `τ`,
`|g|^ε Φ_ω(g) → 0` as `|g| → 0+`. -/
theorem tendsto_rpow_mul_charTwistAvg_zero (ν : G →ₜ* ℝ≥0ˣ)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ ν) [CompactSpace (normOneSubgroup ν)]
    [MeasurableSpace (normOneSubgroup ν)]
    (μ : Measure (normOneSubgroup ν)) [IsFiniteMeasure μ]
    {Φ : G → ℂ} (ω : normOneSubgroup ν →ₜ* ℂˣ) {ε A : ℝ} (hε : 0 < ε)
    (hbound : ∀ (t : ℝ≥0ˣ) (h : normOneSubgroup ν),
      ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A) :
    Tendsto (fun g : G ↦ ((((ν g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * charTwistAvg μ Φ ω g)
      (normZeroPlusFilter ν) (𝓝 0) := by
  refine squeeze_zero_norm
    (a := fun g : G ↦ (μ.real Set.univ * A) * ((ν g : ℝ≥0) : ℝ) ^ (ε / 2)) (fun g ↦ ?_) ?_
  · let g₁ : normOneSubgroup ν := ⟨(τ (ν g))⁻¹ * g, by
      rw [mem_normOneSubgroup_iff, map_mul, map_inv, hτ (ν g), inv_mul_cancel]⟩
    have hdecomp : τ (ν g) * (g₁ : G) = g := mul_inv_cancel_left (τ (ν g)) g
    have hstep := norm_charTwistAvg_section_mul_rpow_le ν τ μ ω hbound (ν g) g₁
    rw [hdecomp, mul_comm] at hstep
    exact hstep
  · exact (tendsto_const_mul_rpow_half_nhdsGT hε).comp (tendsto_norm_coe_normZeroPlusFilter ν)

/-- Little-o decay for `charTwistAvg`: `|g|^ε Φ_ω(g) = o(1)` as `|g| → 0+`. -/
theorem isLittleO_rpow_mul_charTwistAvg_one (ν : G →ₜ* ℝ≥0ˣ)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ ν) [CompactSpace (normOneSubgroup ν)]
    [MeasurableSpace (normOneSubgroup ν)]
    (μ : Measure (normOneSubgroup ν)) [IsFiniteMeasure μ]
    {Φ : G → ℂ} (ω : normOneSubgroup ν →ₜ* ℂˣ) {ε A : ℝ} (hε : 0 < ε)
    (hbound : ∀ (t : ℝ≥0ˣ) (h : normOneSubgroup ν),
      ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A) :
    (fun g : G ↦ ((((ν g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * charTwistAvg μ Φ ω g)
      =o[normZeroPlusFilter ν] (fun _ : G ↦ (1 : ℂ)) :=
  (Asymptotics.isLittleO_one_iff (F := ℂ)).mpr
    (tendsto_rpow_mul_charTwistAvg_zero ν τ hτ μ ω hε hbound)

/-- Uniform fiber-supremum decay for the character-averaged function `Φ_ω`:
`sup_{h ∈ G¹} ‖Φ_ω(τ(t) h) t^ε‖ → 0` as `t → 0+`. -/
theorem tendsto_sSup_section_charTwistAvg_mul_rpow_zero (ν : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    [CompactSpace (normOneSubgroup ν)] [MeasurableSpace (normOneSubgroup ν)]
    (μ : Measure (normOneSubgroup ν)) [IsFiniteMeasure μ]
    {Φ : G → ℂ} (ω : normOneSubgroup ν →ₜ* ℂˣ) {ε A : ℝ} (hε : 0 < ε)
    (hbound : ∀ (t : ℝ≥0ˣ) (h : normOneSubgroup ν),
      ‖Φ (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A) :
    Tendsto
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun h : normOneSubgroup ν ↦
          ‖charTwistAvg μ Φ ω (τ t * (h : G)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖))
      posRealZeroPlusFilter (𝓝 0) := by
  refine squeeze_zero
    (g := fun t : ℝ≥0ˣ ↦ (μ.real Set.univ * A) * ((t : ℝ≥0) : ℝ) ^ (ε / 2))
    (fun t ↦ ?_) (fun t ↦ ?_) ?_
  · apply Real.sSup_nonneg
    rintro _ ⟨h, rfl⟩
    exact norm_nonneg _
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨h, rfl⟩
    exact norm_charTwistAvg_section_mul_rpow_le ν τ μ ω hbound t h
  · exact (tendsto_const_mul_rpow_half_nhdsGT hε).comp tendsto_coe_posRealZeroPlusFilter

end CharacterAveraging

/-! ### Hardy-Sobolev weights -/

section HardySobolevWeights

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The Hardy-Sobolev weight `w_{α, s}(g) = max(|g|^{-2α}, |g|^{2α}) (1 + (log |g|)^2)^{s/2}`
associated with a continuous norm homomorphism `ν : G →ₜ* ℝ≥0ˣ`. -/
@[expose] noncomputable def hardySobolevWeight (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) : ℝ :=
  max (((ν g : ℝ≥0) : ℝ) ^ (-2 * α)) (((ν g : ℝ≥0) : ℝ) ^ (2 * α)) *
    (1 + (Real.log ((ν g : ℝ≥0) : ℝ)) ^ 2) ^ (s / 2)

theorem hardySobolevWeight_def (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    hardySobolevWeight ν α s g =
      max (((ν g : ℝ≥0) : ℝ) ^ (-2 * α)) (((ν g : ℝ≥0) : ℝ) ^ (2 * α)) *
        (1 + (Real.log ((ν g : ℝ≥0) : ℝ)) ^ 2) ^ (s / 2) :=
  rfl

/-- The smooth equivalent Hardy-Sobolev weight
`w̃_{α, s}(g) = (|g|^{-2α} + |g|^{2α}) (1 + (log |g|)^2)^{s/2}`. -/
@[expose] noncomputable def hardySobolevSmoothWeight (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) : ℝ :=
  (((ν g : ℝ≥0) : ℝ) ^ (-2 * α) + ((ν g : ℝ≥0) : ℝ) ^ (2 * α)) *
    (1 + (Real.log ((ν g : ℝ≥0) : ℝ)) ^ 2) ^ (s / 2)

theorem hardySobolevSmoothWeight_def (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    hardySobolevSmoothWeight ν α s g =
      (((ν g : ℝ≥0) : ℝ) ^ (-2 * α) + ((ν g : ℝ≥0) : ℝ) ^ (2 * α)) *
        (1 + (Real.log ((ν g : ℝ≥0) : ℝ)) ^ 2) ^ (s / 2) :=
  rfl

@[simp]
theorem hardySobolevWeight_mul_normOne (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G)
    (h : normOneSubgroup ν) :
    hardySobolevWeight ν α s (g * (h : G)) = hardySobolevWeight ν α s g := by
  simp [hardySobolevWeight_def, map_mul, (mem_normOneSubgroup_iff ν).mp h.2]

@[simp]
theorem hardySobolevSmoothWeight_mul_normOne (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G)
    (h : normOneSubgroup ν) :
    hardySobolevSmoothWeight ν α s (g * (h : G)) = hardySobolevSmoothWeight ν α s g := by
  simp [hardySobolevSmoothWeight_def, map_mul, (mem_normOneSubgroup_iff ν).mp h.2]

private lemma log_factor_pos (ν : G →ₜ* ℝ≥0ˣ) (s : ℝ) (g : G) :
    0 < (1 + (Real.log ((ν g : ℝ≥0) : ℝ)) ^ 2) ^ (s / 2) :=
  Real.rpow_pos_of_pos (by positivity) (s / 2)

/-- The Hardy-Sobolev weight `hardySobolevWeight` is strictly positive everywhere. -/
theorem hardySobolevWeight_pos (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    0 < hardySobolevWeight ν α s g := by
  refine mul_pos ?_ (log_factor_pos ν s g)
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (nnreal_unit_coe_pos (ν g)) _) (le_max_right _ _)

/-- The smooth Hardy-Sobolev weight `hardySobolevSmoothWeight` is strictly positive everywhere. -/
theorem hardySobolevSmoothWeight_pos (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    0 < hardySobolevSmoothWeight ν α s g := by
  refine mul_pos ?_ (log_factor_pos ν s g)
  exact add_pos (Real.rpow_pos_of_pos (nnreal_unit_coe_pos (ν g)) _)
    (Real.rpow_pos_of_pos (nnreal_unit_coe_pos (ν g)) _)

private lemma continuous_rpow_norm_coe (ν : G →ₜ* ℝ≥0ˣ) (r : ℝ) :
    Continuous (fun g : G ↦ ((ν g : ℝ≥0) : ℝ) ^ r) := by
  refine Continuous.rpow_const (continuous_nnreal_unit_coe.comp ν.continuous) (fun g ↦ ?_)
  exact Or.inl (nnreal_unit_coe_pos (ν g)).ne'

private lemma continuous_log_factor (ν : G →ₜ* ℝ≥0ˣ) (s : ℝ) :
    Continuous (fun g : G ↦ (1 + (Real.log ((ν g : ℝ≥0) : ℝ)) ^ 2) ^ (s / 2)) := by
  have hbase : Continuous (fun g : G ↦ 1 + (Real.log ((ν g : ℝ≥0) : ℝ)) ^ 2) := by
    refine continuous_const.add ?_
    refine (Continuous.log (continuous_nnreal_unit_coe.comp ν.continuous) ?_).pow 2
    intro g
    exact (nnreal_unit_coe_pos (ν g)).ne'
  refine hbase.rpow_const (fun g ↦ Or.inl ?_)
  positivity

/-- `hardySobolevWeight ν α s` is continuous on `G`. -/
theorem continuous_hardySobolevWeight (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) :
    Continuous (hardySobolevWeight ν α s) :=
  ((continuous_rpow_norm_coe ν (-2 * α)).max (continuous_rpow_norm_coe ν (2 * α))).mul
    (continuous_log_factor ν s)

/-- `hardySobolevSmoothWeight ν α s` is continuous on `G`. -/
theorem continuous_hardySobolevSmoothWeight (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) :
    Continuous (hardySobolevSmoothWeight ν α s) :=
  ((continuous_rpow_norm_coe ν (-2 * α)).add (continuous_rpow_norm_coe ν (2 * α))).mul
    (continuous_log_factor ν s)

/-- Lower comparison: `hardySobolevWeight ν α s g ≤ hardySobolevSmoothWeight ν α s g`. -/
theorem hardySobolevWeight_le_smooth (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    hardySobolevWeight ν α s g ≤ hardySobolevSmoothWeight ν α s g := by
  refine mul_le_mul_of_nonneg_right ?_ (log_factor_pos ν s g).le
  have h1 : 0 ≤ ((ν g : ℝ≥0) : ℝ) ^ (-2 * α) :=
    Real.rpow_nonneg (nnreal_unit_coe_nonneg (ν g)) _
  have h2 : 0 ≤ ((ν g : ℝ≥0) : ℝ) ^ (2 * α) :=
    Real.rpow_nonneg (nnreal_unit_coe_nonneg (ν g)) _
  exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)

/-- Upper comparison: `hardySobolevSmoothWeight ν α s g ≤ 2 * hardySobolevWeight ν α s g`. -/
theorem hardySobolevSmoothWeight_le_two_mul (ν : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    hardySobolevSmoothWeight ν α s g ≤ 2 * hardySobolevWeight ν α s g := by
  have hmax :
      ((ν g : ℝ≥0) : ℝ) ^ (-2 * α) + ((ν g : ℝ≥0) : ℝ) ^ (2 * α) ≤
        2 * max (((ν g : ℝ≥0) : ℝ) ^ (-2 * α)) (((ν g : ℝ≥0) : ℝ) ^ (2 * α)) := by
    linarith [le_max_left (((ν g : ℝ≥0) : ℝ) ^ (-2 * α)) (((ν g : ℝ≥0) : ℝ) ^ (2 * α)),
      le_max_right (((ν g : ℝ≥0) : ℝ) ^ (-2 * α)) (((ν g : ℝ≥0) : ℝ) ^ (2 * α))]
  rw [hardySobolevSmoothWeight_def, hardySobolevWeight_def, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmax (log_factor_pos ν s g).le

end HardySobolevWeights

/-! ### Non-vacuity witness on `ℝ≥0ˣ` -/

section NonVacuity

/-- Concrete non-vacuity check on `G = ℝ≥0ˣ` with identity norm `ν = id`, section `τ = id`,
and unbounded test function `Φ(t) = t^(-1/2)`: the modulated splitting, compact norm-one
subgroup, probability Haar averaging, asymptotic little-o decay (both unaveraged and
character-averaged), and Hardy-Sobolev weight comparisons are simultaneously inhabited and
non-degenerate. -/
theorem modulated_framework_nonvacuous_nnrealUnits :
    let ν : ℝ≥0ˣ →ₜ* ℝ≥0ˣ := ContinuousMonoidHom.id ℝ≥0ˣ
    let Φ : ℝ≥0ˣ → ℂ := fun t ↦ ((((t : ℝ≥0) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    Function.RightInverse ν ν ∧
    CompactSpace (normOneSubgroup ν) ∧
    (∀ (α s : ℝ) (t : ℝ≥0ˣ),
      0 < hardySobolevWeight ν α s t ∧
      hardySobolevWeight ν α s t ≤ hardySobolevSmoothWeight ν α s t ∧
      hardySobolevSmoothWeight ν α s t ≤ 2 * hardySobolevWeight ν α s t) ∧
    ((fun t : ℝ≥0ˣ ↦ ((((ν t : ℝ≥0) : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) * Φ t)
      =o[normZeroPlusFilter ν] (fun _ : ℝ≥0ˣ ↦ (1 : ℂ))) ∧
    (let _ : MeasurableSpace (normOneSubgroup ν) := borel (normOneSubgroup ν)
     let _ : BorelSpace (normOneSubgroup ν) := ⟨rfl⟩
     ∃ (_ : CompactSpace (normOneSubgroup ν)),
      (fun t : ℝ≥0ˣ ↦
        ((((ν t : ℝ≥0) : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) *
          charTwistAvg (compactProbHaar (normOneSubgroup ν)) Φ 1 t)
        =o[normZeroPlusFilter ν] (fun _ : ℝ≥0ˣ ↦ (1 : ℂ))) := by
  intro ν Φ
  have hsub : Subsingleton (normOneSubgroup ν) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have ha : (a : ℝ≥0ˣ) = 1 := (mem_normOneSubgroup_iff ν).mp a.2
    have hb : (b : ℝ≥0ˣ) = 1 := (mem_normOneSubgroup_iff ν).mp b.2
    exact ha.trans hb.symm
  have hbound : ∀ (t : ℝ≥0ˣ) (h : normOneSubgroup ν),
      ‖Φ (ν t * (h : ℝ≥0ˣ)) * ((((t : ℝ≥0) : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)‖ ≤ 1 := by
    intro t h
    have hh : (h : ℝ≥0ˣ) = 1 := (mem_normOneSubgroup_iff ν).mp h.2
    have ht_pos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := nnreal_unit_coe_pos t
    have hprod :
        Φ (ν t * (h : ℝ≥0ˣ)) * ((((t : ℝ≥0) : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      have hνt : ν t = t := rfl
      simp only [Φ, hνt, hh, mul_one, ← Complex.ofReal_mul]
      rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
    rw [hprod, norm_one]
  refine ⟨fun _ ↦ rfl, inferInstance, fun α s t ↦
    ⟨hardySobolevWeight_pos ν α s t, hardySobolevWeight_le_smooth ν α s t,
      hardySobolevSmoothWeight_le_two_mul ν α s t⟩,
    isLittleO_rpow_mul_one_of_section_half_bound ν ν (fun _ ↦ rfl) zero_lt_one hbound, ?_⟩
  let _ : MeasurableSpace (normOneSubgroup ν) := borel (normOneSubgroup ν)
  have _ : BorelSpace (normOneSubgroup ν) := ⟨rfl⟩
  exact ⟨inferInstance,
    isLittleO_rpow_mul_charTwistAvg_one ν ν (fun _ ↦ rfl)
      (compactProbHaar (normOneSubgroup ν)) 1 zero_lt_one hbound⟩

end NonVacuity

end NumberField.AdelicTheta.SUnitDecay
