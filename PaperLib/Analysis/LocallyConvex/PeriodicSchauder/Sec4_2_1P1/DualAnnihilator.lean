/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.Periodization

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Strong-Dual Transpose of Periodization and the Annihilator $(\ker \Phi_\gamma)^\perp$

This module develops the strong-dual theory of the monogenic periodization operator
$\Phi_\gamma : \mathcal{S}_E(\mathbb{R}_{>0}) \to \mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$
for $\gamma > 1$:

1. **Strong-dual transpose and left inverse**:
   - `periodizationDualCLM γ hγ`: strong-dual transpose
     `StrongDual ℂ (SmoothPosRealQuot γ hγ) →L[ℂ] StrongDual ℂ ExpSchwartzPosReal`
     given by precomposition with `periodizationCLM γ hγ`.
   - `sectionDualCLM γ hγ`: strong-dual transpose
     `StrongDual ℂ ExpSchwartzPosReal →L[ℂ] StrongDual ℂ (SmoothPosRealQuot γ hγ)`
     given by precomposition with the continuous linear section `periodizationSectionCLM γ hγ`.
   - Left-inverse identity `sectionDualCLM_comp_periodizationDualCLM` and injectivity
     `injective_periodizationDualCLM`.
2. **Annihilator $(\ker \Phi_\gamma)^\perp$ and strong-topology identification**:
   - `kerAnnihilator γ hγ : Submodule ℂ (StrongDual ℂ ExpSchwartzPosReal)` defined as
     $\{U \in \mathcal{S}_E(\mathbb{R}_{>0})'_\beta \mid \forall f,\ \Phi_\gamma(f) = 0 \to
     U(f) = 0\}$.
   - Exact range characterization `range_periodizationDualCLM_eq_kerAnnihilator` and closedness
     `isClosed_kerAnnihilator`.
   - Topological linear isomorphism `periodizationDualEquivAnnihilator γ hγ`:
     $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})'_\beta \simeq_L (\ker \Phi_\gamma)^\perp$,
     establishing that the subspace topology inherited from
     $\mathcal{S}_E(\mathbb{R}_{>0})'_\beta$ coincides with the strong dual topology of
     $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})'_\beta$.
3. **Characterization as $\gamma$-dilation-invariant distributions**:
   - `mem_kerAnnihilator_iff_dilate_invariant`:
     $U \in (\ker \Phi_\gamma)^\perp \iff U \circ D_\gamma = U$, proved unconditionally via
     partition-of-unity decomposition in `ExpSchwartzPosReal`.
4. **Unconditional Schauder basis of $(\ker \Phi_\gamma)^\perp$**:
   - `mellinEvalBasis γ hγ m : kerAnnihilator γ hγ` with action
     `f ↦ (log γ)⁻¹ * mellinCLM (-2πim / log γ) f`.
   - `evalPeriodizedExpBasisCLM γ hγ m : kerAnnihilator γ hγ →L[ℂ] ℂ`.
   - `isUnconditionalSchauderBasis_kerAnnihilator`:
     `{mellinEvalBasis γ hγ m}_{m : ℤ}` is an unconditional Schauder basis of
     `kerAnnihilator γ hγ`.

## Main declarations

- `LocallyConvex.periodizationDualCLM`, `LocallyConvex.sectionDualCLM`,
  `LocallyConvex.sectionDualCLM_comp_periodizationDualCLM`,
  `LocallyConvex.injective_periodizationDualCLM`
- `LocallyConvex.kerAnnihilator`, `LocallyConvex.isClosed_kerAnnihilator`,
  `LocallyConvex.periodizationDualEquivAnnihilator`,
  `LocallyConvex.mem_kerAnnihilator_iff_dilate_invariant`
- `LocallyConvex.mellinEvalBasis`, `LocallyConvex.evalPeriodizedExpBasisCLM`,
  `LocallyConvex.isUnconditionalSchauderBasis_kerAnnihilator`

## Source correspondence

Formalizes the strong-dual remark preceding Lemma 4.2.1.5, the identification
$\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})'_\beta \simeq_L (\ker \Phi_\gamma)^\perp$,
$\gamma$-dilation invariance of $(\ker \Phi_\gamma)^\perp$, and the transported unconditional
Schauder basis of $(\ker \Phi_\gamma)^\perp$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace LocallyConvex

open PaperLib.LocallyConvex

section StrongDualTranspose

variable (γ : ℝ) (hγ : 1 < γ)
include hγ

/-- The strong-dual transpose
`Φ_γ^* : StrongDual ℂ (SmoothPosRealQuot γ hγ) →L[ℂ] StrongDual ℂ ExpSchwartzPosReal`
given by `T ↦ T ∘ Φ_γ`. -/
noncomputable def periodizationDualCLM :
    StrongDual ℂ (SmoothPosRealQuot γ hγ) →L[ℂ] StrongDual ℂ ExpSchwartzPosReal :=
  (periodizationCLM γ hγ).precomp ℂ

@[simp]
theorem periodizationDualCLM_apply (T : StrongDual ℂ (SmoothPosRealQuot γ hγ))
    (f : ExpSchwartzPosReal) :
    periodizationDualCLM γ hγ T f = T (periodizationCLM γ hγ f) := rfl

/-- The strong-dual transpose of the continuous linear right inverse `S_γ`:
`S_γ^* : StrongDual ℂ ExpSchwartzPosReal →L[ℂ] StrongDual ℂ (SmoothPosRealQuot γ hγ)`. -/
noncomputable def sectionDualCLM :
    StrongDual ℂ ExpSchwartzPosReal →L[ℂ] StrongDual ℂ (SmoothPosRealQuot γ hγ) :=
  (periodizationSectionCLM γ hγ).precomp ℂ

@[simp]
theorem sectionDualCLM_apply (U : StrongDual ℂ ExpSchwartzPosReal)
    (φ : SmoothPosRealQuot γ hγ) :
    sectionDualCLM γ hγ U φ = U (periodizationSectionCLM γ hγ φ) := rfl

/-- Left-inverse identity `S_γ^* ∘ Φ_γ^* = id` on `StrongDual ℂ (SmoothPosRealQuot γ hγ)`. -/
theorem sectionDualCLM_comp_periodizationDualCLM :
    (sectionDualCLM γ hγ).comp (periodizationDualCLM γ hγ) =
      ContinuousLinearMap.id ℂ (StrongDual ℂ (SmoothPosRealQuot γ hγ)) := by
  ext T φ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sectionDualCLM_apply,
    periodizationDualCLM_apply, periodizationCLM_sectionCLM]

theorem sectionDualCLM_periodizationDualCLM (T : StrongDual ℂ (SmoothPosRealQuot γ hγ)) :
    sectionDualCLM γ hγ (periodizationDualCLM γ hγ T) = T := by
  ext φ
  simp only [sectionDualCLM_apply, periodizationDualCLM_apply, periodizationCLM_sectionCLM]

/-- The strong-dual transpose `periodizationDualCLM γ hγ` is injective. -/
theorem injective_periodizationDualCLM : Function.Injective (periodizationDualCLM γ hγ) :=
  Function.LeftInverse.injective (sectionDualCLM_periodizationDualCLM γ hγ)

/-- The annihilator `(ker Φ_γ)^⊥` in `StrongDual ℂ ExpSchwartzPosReal`, consisting of all
continuous linear functionals vanishing on `ker (periodizationCLM γ hγ)`. -/
def kerAnnihilator : Submodule ℂ (StrongDual ℂ ExpSchwartzPosReal) where
  carrier := {U | ∀ f : ExpSchwartzPosReal, periodizationCLM γ hγ f = 0 → U f = 0}
  add_mem' := fun {U V} hU hV f hf ↦ by simp [hU f hf, hV f hf]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun c {U} hU f hf ↦ by simp [hU f hf]

theorem mem_kerAnnihilator_iff {U : StrongDual ℂ ExpSchwartzPosReal} :
    U ∈ kerAnnihilator γ hγ ↔
      ∀ f : ExpSchwartzPosReal, periodizationCLM γ hγ f = 0 → U f = 0 :=
  Iff.rfl

/-- Every functional in the range of `periodizationDualCLM γ hγ` belongs to
`kerAnnihilator γ hγ`. -/
theorem periodizationDualCLM_mem_kerAnnihilator (T : StrongDual ℂ (SmoothPosRealQuot γ hγ)) :
    periodizationDualCLM γ hγ T ∈ kerAnnihilator γ hγ := fun f hf ↦ by
  rw [periodizationDualCLM_apply, hf, map_zero]

/-- On `kerAnnihilator γ hγ`, `periodizationDualCLM γ hγ ∘ sectionDualCLM γ hγ` is the identity. -/
theorem periodizationDualCLM_sectionDualCLM_of_mem {U : StrongDual ℂ ExpSchwartzPosReal}
    (hU : U ∈ kerAnnihilator γ hγ) :
    periodizationDualCLM γ hγ (sectionDualCLM γ hγ U) = U := by
  ext f
  rw [periodizationDualCLM_apply, sectionDualCLM_apply]
  have hker : periodizationCLM γ hγ
      (periodizationSectionCLM γ hγ (periodizationCLM γ hγ f) - f) = 0 := by
    rw [map_sub, periodizationCLM_sectionCLM, sub_self]
  have hzero := hU _ hker
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- Exact range characterization:
`U ∈ kerAnnihilator γ hγ ↔ ∃ T, periodizationDualCLM γ hγ T = U`. -/
theorem mem_kerAnnihilator_iff_exists_periodizationDualCLM {U : StrongDual ℂ ExpSchwartzPosReal} :
    U ∈ kerAnnihilator γ hγ ↔ ∃ T : StrongDual ℂ (SmoothPosRealQuot γ hγ),
      periodizationDualCLM γ hγ T = U :=
  ⟨fun hU ↦ ⟨sectionDualCLM γ hγ U, periodizationDualCLM_sectionDualCLM_of_mem γ hγ hU⟩,
    fun ⟨T, hT⟩ ↦ hT ▸ periodizationDualCLM_mem_kerAnnihilator γ hγ T⟩

/-- `kerAnnihilator γ hγ` is a closed subspace of `StrongDual ℂ ExpSchwartzPosReal`. -/
theorem isClosed_kerAnnihilator :
    IsClosed (kerAnnihilator γ hγ : Set (StrongDual ℂ ExpSchwartzPosReal)) := by
  have heq : (kerAnnihilator γ hγ : Set (StrongDual ℂ ExpSchwartzPosReal)) =
      ⋂ (f : {f : ExpSchwartzPosReal // periodizationCLM γ hγ f = 0}),
        (fun U : StrongDual ℂ ExpSchwartzPosReal ↦ U f.1) ⁻¹' {0} := by
    ext U
    simp [kerAnnihilator]
  rw [heq]
  exact isClosed_iInter fun f ↦ isClosed_singleton.preimage (continuous_eval_const f.1)

/-- Topological linear isomorphism between the strong dual of `SmoothPosRealQuot γ hγ` and the
annihilator `kerAnnihilator γ hγ` endowed with the subspace topology inherited from
`StrongDual ℂ ExpSchwartzPosReal`. This proves that the strong dual topology on
`𝒮(ℝ_{>0}/γ^ℤ)'_β` coincides with the subspace strong topology on `(ker Φ_γ)^⊥`. -/
noncomputable def periodizationDualEquivAnnihilator :
    StrongDual ℂ (SmoothPosRealQuot γ hγ) ≃L[ℂ] kerAnnihilator γ hγ where
  toFun T := ⟨periodizationDualCLM γ hγ T, periodizationDualCLM_mem_kerAnnihilator γ hγ T⟩
  map_add' _ _ := Subtype.ext (map_add (periodizationDualCLM γ hγ) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (periodizationDualCLM γ hγ) _ _)
  invFun U := sectionDualCLM γ hγ U.1
  left_inv T := sectionDualCLM_periodizationDualCLM γ hγ T
  right_inv U := Subtype.ext (periodizationDualCLM_sectionDualCLM_of_mem γ hγ U.2)
  continuous_toFun := (periodizationDualCLM γ hγ).continuous.subtype_mk _
  continuous_invFun := (sectionDualCLM γ hγ).continuous.comp continuous_subtype_val

@[simp]
theorem periodizationDualEquivAnnihilator_apply
    (T : StrongDual ℂ (SmoothPosRealQuot γ hγ)) :
    (periodizationDualEquivAnnihilator γ hγ T : StrongDual ℂ ExpSchwartzPosReal) =
      periodizationDualCLM γ hγ T := rfl

@[simp]
theorem periodizationDualEquivAnnihilator_symm_apply (U : kerAnnihilator γ hγ) :
    (periodizationDualEquivAnnihilator γ hγ).symm U = sectionDualCLM γ hγ U.1 := rfl

end StrongDualTranspose

/-! ### 2. Characterization of `(ker Φ_γ)^⊥` by `γ`-dilation invariance -/

section DilationInvariance

variable (γ : ℝ) (hγ : 1 < γ)
include hγ

/-- For `f : ExpSchwartzPosReal` and `j : ℤ`, the `j`-th partition-of-unity summand
`t ↦ f t * η (γ^j * t)` in `ExpSchwartzPosReal`. -/
private noncomputable def partitionTerm (f : ExpSchwartzPosReal) (j : ℤ) : ExpSchwartzPosReal :=
  let η : ExpSchwartzPosReal := smoothPartitionOfUnity γ hγ
  ExpSchwartzPosReal.mulLogBounded
    (fun u : ℝ ↦ η.logPullback (u + (j : ℝ) * Real.log γ))
    (η.contDiff_logPullback.comp (contDiff_id.add contDiff_const))
    (fun k ↦ ⟨ExpSchwartzPosReal.seminorm k 0 η, fun u ↦ by
      have hderiv : iteratedDeriv k (fun v : ℝ ↦ η.logPullback (v + (j : ℝ) * Real.log γ)) u =
          iteratedDeriv k η.logPullback (u + (j : ℝ) * Real.log γ) :=
        congrFun (iteratedDeriv_comp_add_const k η.logPullback ((j : ℝ) * Real.log γ)) u
      rw [hderiv]
      have hle := ExpSchwartzPosReal.le_seminorm k 0 η (u + (j : ℝ) * Real.log γ)
      simpa using hle⟩)
    f

private theorem partitionTerm_apply (f : ExpSchwartzPosReal) (j : ℤ) (t : ℝ≥0ˣ) :
    partitionTerm γ hγ f j t =
      smoothPartitionOfUnity γ hγ (posRealUnit γ (zero_lt_one.trans hγ) ^ j * t) * f t := by
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have htpos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)
  change (smoothPartitionOfUnity γ hγ).logPullback (logPosReal t + (j : ℝ) * Real.log γ) * f t = _
  rw [ExpSchwartzPosReal.logPullback_def]
  congr 2
  apply Units.ext
  apply NNReal.eq
  simp only [Units.val_mul, NNReal.coe_mul, coe_expPosReal, logPosReal_def]
  rw [Real.exp_add, Real.exp_log htpos, mul_comm]
  congr 1
  have hpow : (((posRealUnit γ hγpos ^ j : ℝ≥0ˣ) : ℝ≥0) : ℝ) = γ ^ j := by
    rw [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, coe_posRealUnit]
  rw [hpow, ← Real.rpow_intCast, Real.rpow_def_of_pos hγpos, mul_comm]

/-- Translating `partitionTerm γ hγ f j` by `γ^{-j}` aligns its factor with the unshifted
partition of unity `η`: `D_{γ^{-j}} (partitionTerm γ hγ f j) = η * D_{γ^{-j}} f`. -/
private theorem dilate_neg_partitionTerm_apply (f : ExpSchwartzPosReal) (j : ℤ) (t : ℝ≥0ˣ) :
    ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ) ^ (-j))
        (partitionTerm γ hγ f j) t =
      smoothPartitionOfUnity γ hγ t *
        ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ) ^ (-j)) f t := by
  rw [ExpSchwartzPosReal.dilateCLM_apply, partitionTerm_apply, ExpSchwartzPosReal.dilateCLM_apply]
  congr 2
  rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

/-- Summability of the seminorms `p_{k, N}(partitionTerm γ hγ f j)` over `j : ℤ`. -/
private theorem summable_seminorm_partitionTerm (f : ExpSchwartzPosReal) (k N : ℕ) :
    Summable fun j : ℤ ↦ ExpSchwartzPosReal.seminorm k N (partitionTerm γ hγ f j) := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  set η : ExpSchwartzPosReal := smoothPartitionOfUnity γ hγ
  let R : ℝ := 2 * Real.log γ
  have hsupp_zero : ∀ u : ℝ, R ≤ |u| → η.logPullback u = 0 := fun u hu ↦ by
    rw [logPullback_smoothPartitionOfUnity]
    have hzero := (logBump γ hγ).zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]; exact hu)
    rw [hzero, Complex.ofReal_zero, zero_mul]
  have hsupp_deriv : ∀ (i : ℕ) (u : ℝ), R < |u| → iteratedDeriv i η.logPullback u = 0 := by
    intro i u hu
    have hopen : IsOpen {v : ℝ | R < |v|} :=
      isOpen_lt continuous_const continuous_abs
    have hev : η.logPullback =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds hu] with v hv
      exact hsupp_zero v hv.le
    have hder : iteratedDeriv i η.logPullback =ᶠ[𝓝 u] iteratedDeriv i (0 : ℝ → ℂ) :=
      hev.iteratedDeriv i
    rw [hder.eq_of_nhds, iteratedDeriv_const_zero]
  set C : ℝ := Real.exp R * ∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : ℝ) * ExpSchwartzPosReal.seminorm i 0 η *
      ExpSchwartzPosReal.seminorm (k - i) (N + 1) f
  have hbound : ∀ j : ℤ,
      ExpSchwartzPosReal.seminorm k N (partitionTerm γ hγ f j) ≤
        C * Real.exp (-|(j : ℝ) * Real.log γ|) := fun j ↦ by
    have hC0 : 0 ≤ C := by
      dsimp only [C]
      refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ ↦ ?_)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (apply_nonneg _ _)
    refine ExpSchwartzPosReal.seminorm_le_bound k N _
      (mul_nonneg hC0 (Real.exp_pos _).le) fun u ↦ ?_
    have hfun : (partitionTerm γ hγ f j).logPullback =
        fun v : ℝ ↦ η.logPullback (v + (j : ℝ) * Real.log γ) * f.logPullback v :=
      funext fun v ↦ by
        dsimp only [partitionTerm]
        exact ExpSchwartzPosReal.logPullback_mulLogBounded _ _ _ f v
    have hη_shift : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ η.logPullback (v + (j : ℝ) * Real.log γ)) :=
      η.contDiff_logPullback.comp (contDiff_id.add contDiff_const)
    rw [hfun, iteratedDeriv_fun_mul (hη_shift.contDiffAt.of_le (mod_cast le_top))
      (f.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))]
    by_cases hloc : R < |u + (j : ℝ) * Real.log γ|
    · have hsum_zero : (∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℂ) *
            iteratedDeriv i (fun v : ℝ ↦ η.logPullback (v + (j : ℝ) * Real.log γ)) u *
            iteratedDeriv (k - i) f.logPullback u) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hderiv : iteratedDeriv i (fun v : ℝ ↦ η.logPullback (v + (j : ℝ) * Real.log γ)) u =
            iteratedDeriv i η.logPullback (u + (j : ℝ) * Real.log γ) :=
          congrFun (iteratedDeriv_comp_add_const i η.logPullback ((j : ℝ) * Real.log γ)) u
        rw [hderiv, hsupp_deriv i _ hloc, mul_zero, zero_mul]
      rw [hsum_zero, norm_zero, mul_zero]
      exact mul_nonneg hC0 (Real.exp_pos _).le
    · push Not at hloc
      have htri : |(j : ℝ) * Real.log γ| - R ≤ |u| := by
        have h1 := abs_sub_le ((j : ℝ) * Real.log γ) (-u) 0
        rw [sub_neg_eq_add, sub_zero, sub_zero, add_comm ((j : ℝ) * Real.log γ) u, abs_neg] at h1
        linarith
      have hexp_u : Real.exp (-|u|) ≤ Real.exp R * Real.exp (-|(j : ℝ) * Real.log γ|) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp ((N : ℝ) * |u|) *
            ‖∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℂ) *
                iteratedDeriv i (fun v : ℝ ↦ η.logPullback (v + (j : ℝ) * Real.log γ)) u *
                iteratedDeriv (k - i) f.logPullback u‖
          ≤ Real.exp ((N : ℝ) * |u|) *
            ∑ i ∈ Finset.range (k + 1),
              ‖(Nat.choose k i : ℂ) *
                iteratedDeriv i (fun v : ℝ ↦ η.logPullback (v + (j : ℝ) * Real.log γ)) u *
                iteratedDeriv (k - i) f.logPullback u‖ := by
            gcongr; exact norm_sum_le _ _
        _ = (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) *
                ‖iteratedDeriv i η.logPullback (u + (j : ℝ) * Real.log γ)‖ *
                (Real.exp (((N + 1 : ℕ) : ℝ) * |u|) *
                  ‖iteratedDeriv (k - i) f.logPullback u‖)) * Real.exp (-|u|) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hderiv : iteratedDeriv i
                (fun v : ℝ ↦ η.logPullback (v + (j : ℝ) * Real.log γ)) u =
                iteratedDeriv i η.logPullback (u + (j : ℝ) * Real.log γ) :=
              congrFun (iteratedDeriv_comp_add_const i η.logPullback ((j : ℝ) * Real.log γ)) u
            rw [hderiv, norm_mul, norm_mul, Complex.norm_natCast]
            have hexp_split : Real.exp ((N : ℝ) * |u|) =
                Real.exp (((N + 1 : ℕ) : ℝ) * |u|) * Real.exp (-|u|) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            rw [hexp_split]
            ring
        _ ≤ (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * ExpSchwartzPosReal.seminorm i 0 η *
                ExpSchwartzPosReal.seminorm (k - i) (N + 1) f) * Real.exp (-|u|) := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
              (Real.exp_pos _).le
            have hη_le : ‖iteratedDeriv i η.logPullback (u + (j : ℝ) * Real.log γ)‖ ≤
                ExpSchwartzPosReal.seminorm i 0 η := by
              have h := ExpSchwartzPosReal.le_seminorm i 0 η (u + (j : ℝ) * Real.log γ)
              simpa using h
            have hf_le : Real.exp (((N + 1 : ℕ) : ℝ) * |u|) *
                ‖iteratedDeriv (k - i) f.logPullback u‖ ≤
                ExpSchwartzPosReal.seminorm (k - i) (N + 1) f :=
              ExpSchwartzPosReal.le_seminorm (k - i) (N + 1) f u
            gcongr
        _ ≤ (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * ExpSchwartzPosReal.seminorm i 0 η *
                ExpSchwartzPosReal.seminorm (k - i) (N + 1) f) *
              (Real.exp R * Real.exp (-|(j : ℝ) * Real.log γ|)) := by gcongr
        _ = C * Real.exp (-|(j : ℝ) * Real.log γ|) := by dsimp only [C]; ring
  have hsum0 := (tsum_exp_neg_abs_shift_le hlog (N := 1) le_rfl 0).1
  have hsum_exp : Summable fun j : ℤ ↦ C * Real.exp (-|(j : ℝ) * Real.log γ|) :=
    (hsum0.congr fun j ↦ by simp).mul_left C
  exact hsum_exp.of_nonneg_of_le (fun j ↦ apply_nonneg _ _) hbound

/-- Partition-of-unity decomposition in `ExpSchwartzPosReal`:
every `f : ExpSchwartzPosReal` equals the unconditionally convergent series
`∑' j : ℤ, partitionTerm γ hγ f j`. -/
private theorem hasSum_partitionTerm (f : ExpSchwartzPosReal) :
    HasSum (partitionTerm γ hγ f) f := by
  have hsum : Summable (partitionTerm γ hγ f) :=
    ExpSchwartzPosReal.withSeminorms.summable_of_summable_seminorm
      (fun p ↦ summable_seminorm_partitionTerm γ hγ f p.1 p.2)
  have htsum : (∑' j : ℤ, partitionTerm γ hγ f j) = f := by
    apply ExpSchwartzPosReal.ext
    intro t
    have hev := (ExpSchwartzPosReal.evalCLM t).map_tsum hsum
    rw [ExpSchwartzPosReal.evalCLM_apply] at hev
    rw [hev]
    have hfun : (fun j : ℤ ↦ ExpSchwartzPosReal.evalCLM t (partitionTerm γ hγ f j)) =
        fun j : ℤ ↦
          smoothPartitionOfUnity γ hγ (posRealUnit γ (zero_lt_one.trans hγ) ^ j * t) * f t := by
      funext j
      exact partitionTerm_apply γ hγ f j t
    rw [hfun, tsum_mul_right, ← periodization_mk γ hγ, ← periodizationCLM_apply,
      periodization_smoothPartitionOfUnity, one_mul]
  have h := hsum.hasSum
  rwa [htsum] at h

/-- The dilated partition terms `D_{γ^{-j}} (partitionTerm γ hγ f j)` sum unconditionally in
`ExpSchwartzPosReal` to `periodizationSectionCLM γ hγ (periodizationCLM γ hγ f)`. -/
private theorem hasSum_dilate_neg_partitionTerm (f : ExpSchwartzPosReal) :
    HasSum
      (fun j : ℤ ↦
        ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ) ^ (-j))
          (partitionTerm γ hγ f j))
      (periodizationSectionCLM γ hγ (periodizationCLM γ hγ f)) := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  set η : ExpSchwartzPosReal := smoothPartitionOfUnity γ hγ
  let term : ℤ → ExpSchwartzPosReal := fun j ↦
    ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ) ^ (-j))
      (partitionTerm γ hγ f j)
  have hlog_term : ∀ (j : ℤ) (u : ℝ),
      (term j).logPullback u = η.logPullback u * f.logPullback (u + (-j : ℤ) * Real.log γ) := by
    intro j u
    dsimp only [term]
    rw [ExpSchwartzPosReal.logPullback_def, dilate_neg_partitionTerm_apply]
    change η.logPullback u *
      (ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ) ^ (-j)) f).logPullback u =
      _
    rw [ExpSchwartzPosReal.logPullback_dilateCLM, logPosReal_zpow, logPosReal_def, coe_posRealUnit]
    push_cast
    rw [add_comm]
  let R : ℝ := 2 * Real.log γ
  have hsupp_zero : ∀ u : ℝ, R ≤ |u| → η.logPullback u = 0 := fun u hu ↦ by
    rw [logPullback_smoothPartitionOfUnity]
    have hzero := (logBump γ hγ).zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]; exact hu)
    rw [hzero, Complex.ofReal_zero, zero_mul]
  have hsupp_deriv : ∀ (i : ℕ) (u : ℝ), R < |u| → iteratedDeriv i η.logPullback u = 0 := by
    intro i u hu
    have hopen : IsOpen {v : ℝ | R < |v|} := isOpen_lt continuous_const continuous_abs
    have hev : η.logPullback =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds hu] with v hv
      exact hsupp_zero v hv.le
    rw [(hev.iteratedDeriv i).eq_of_nhds, iteratedDeriv_const_zero]
  have hsum : Summable term := by
    refine ExpSchwartzPosReal.withSeminorms.summable_of_summable_seminorm fun p ↦ ?_
    set k := p.1
    set N := p.2
    set C : ℝ := Real.exp R * ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * ExpSchwartzPosReal.seminorm i N η *
        ExpSchwartzPosReal.seminorm (k - i) 1 f
    have hC0 : 0 ≤ C := by
      dsimp only [C]
      refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ ↦ ?_)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (apply_nonneg _ _)
    have hbound : ∀ j : ℤ,
        ExpSchwartzPosReal.seminorm k N (term j) ≤
          C * Real.exp (-|(j : ℝ) * Real.log γ|) := fun j ↦ by
      refine ExpSchwartzPosReal.seminorm_le_bound k N _
        (mul_nonneg hC0 (Real.exp_pos _).le) fun u ↦ ?_
      have hfun : (term j).logPullback =
          fun v : ℝ ↦ η.logPullback v * f.logPullback (v + ((-j : ℤ) : ℝ) * Real.log γ) :=
        funext fun v ↦ hlog_term j v
      have hf_shift : ContDiff ℝ (⊤ : ℕ∞)
          (fun v : ℝ ↦ f.logPullback (v + ((-j : ℤ) : ℝ) * Real.log γ)) :=
        f.contDiff_logPullback.comp (contDiff_id.add contDiff_const)
      rw [hfun, iteratedDeriv_fun_mul
        (η.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))
        (hf_shift.contDiffAt.of_le (mod_cast le_top))]
      by_cases hloc : R < |u|
      · have hzero : (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℂ) * iteratedDeriv i η.logPullback u *
              iteratedDeriv (k - i)
                (fun v : ℝ ↦ f.logPullback (v + ((-j : ℤ) : ℝ) * Real.log γ)) u) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hsupp_deriv i u hloc, mul_zero, zero_mul]
        rw [hzero, norm_zero, mul_zero]
        exact mul_nonneg hC0 (Real.exp_pos _).le
      · push Not at hloc
        have htri : |(j : ℝ) * Real.log γ| - R ≤ |u + ((-j : ℤ) : ℝ) * Real.log γ| := by
          have h1 := abs_sub_le ((j : ℝ) * Real.log γ) u 0
          have harg : (j : ℝ) * Real.log γ - u = -(u + ((-j : ℤ) : ℝ) * Real.log γ) := by
            push_cast; ring
          rw [harg, abs_neg, sub_zero, sub_zero] at h1
          linarith
        have hexp_shift : Real.exp (-|u + ((-j : ℤ) : ℝ) * Real.log γ|) ≤
            Real.exp R * Real.exp (-|(j : ℝ) * Real.log γ|) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        calc Real.exp ((N : ℝ) * |u|) *
              ‖∑ i ∈ Finset.range (k + 1),
                (Nat.choose k i : ℂ) * iteratedDeriv i η.logPullback u *
                  iteratedDeriv (k - i)
                    (fun v : ℝ ↦ f.logPullback (v + ((-j : ℤ) : ℝ) * Real.log γ)) u‖
            ≤ Real.exp ((N : ℝ) * |u|) *
              ∑ i ∈ Finset.range (k + 1),
                ‖(Nat.choose k i : ℂ) * iteratedDeriv i η.logPullback u *
                  iteratedDeriv (k - i)
                    (fun v : ℝ ↦ f.logPullback (v + ((-j : ℤ) : ℝ) * Real.log γ)) u‖ := by
              gcongr; exact norm_sum_le _ _
          _ = (∑ i ∈ Finset.range (k + 1),
                (Nat.choose k i : ℝ) *
                  (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv i η.logPullback u‖) *
                  (Real.exp |u + ((-j : ℤ) : ℝ) * Real.log γ| *
                    ‖iteratedDeriv (k - i) f.logPullback (u + ((-j : ℤ) : ℝ) * Real.log γ)‖)) *
                Real.exp (-|u + ((-j : ℤ) : ℝ) * Real.log γ|) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hderiv : iteratedDeriv (k - i)
                  (fun v : ℝ ↦ f.logPullback (v + ((-j : ℤ) : ℝ) * Real.log γ)) u =
                  iteratedDeriv (k - i) f.logPullback (u + ((-j : ℤ) : ℝ) * Real.log γ) :=
                congrFun (iteratedDeriv_comp_add_const (k - i) f.logPullback
                  (((-j : ℤ) : ℝ) * Real.log γ)) u
              rw [hderiv, norm_mul, norm_mul, Complex.norm_natCast]
              have hexp_one : Real.exp |u + ((-j : ℤ) : ℝ) * Real.log γ| *
                  Real.exp (-|u + ((-j : ℤ) : ℝ) * Real.log γ|) = 1 := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              calc Real.exp ((N : ℝ) * |u|) *
                    ((Nat.choose k i : ℝ) * ‖iteratedDeriv i η.logPullback u‖ *
                      ‖iteratedDeriv (k - i) f.logPullback (u + ((-j : ℤ) : ℝ) * Real.log γ)‖)
                  = (Nat.choose k i : ℝ) *
                      (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv i η.logPullback u‖) *
                      ‖iteratedDeriv (k - i) f.logPullback (u + ((-j : ℤ) : ℝ) * Real.log γ)‖ *
                      1 := by ring
                _ = (Nat.choose k i : ℝ) *
                      (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv i η.logPullback u‖) *
                      ‖iteratedDeriv (k - i) f.logPullback (u + ((-j : ℤ) : ℝ) * Real.log γ)‖ *
                      (Real.exp |u + ((-j : ℤ) : ℝ) * Real.log γ| *
                        Real.exp (-|u + ((-j : ℤ) : ℝ) * Real.log γ|)) := by rw [hexp_one]
                _ = (Nat.choose k i : ℝ) *
                      (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv i η.logPullback u‖) *
                      (Real.exp |u + ((-j : ℤ) : ℝ) * Real.log γ| *
                        ‖iteratedDeriv (k - i) f.logPullback (u + ((-j : ℤ) : ℝ) * Real.log γ)‖) *
                      Real.exp (-|u + ((-j : ℤ) : ℝ) * Real.log γ|) := by ring
          _ ≤ (∑ i ∈ Finset.range (k + 1),
                (Nat.choose k i : ℝ) * ExpSchwartzPosReal.seminorm i N η *
                  ExpSchwartzPosReal.seminorm (k - i) 1 f) *
                Real.exp (-|u + ((-j : ℤ) : ℝ) * Real.log γ|) := by
              refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
                (Real.exp_pos _).le
              have hη_le := ExpSchwartzPosReal.le_seminorm i N η u
              have hf_le := ExpSchwartzPosReal.le_seminorm (k - i) 1 f
                (u + ((-j : ℤ) : ℝ) * Real.log γ)
              rw [Nat.cast_one, one_mul] at hf_le
              gcongr
          _ ≤ (∑ i ∈ Finset.range (k + 1),
                (Nat.choose k i : ℝ) * ExpSchwartzPosReal.seminorm i N η *
                  ExpSchwartzPosReal.seminorm (k - i) 1 f) *
                (Real.exp R * Real.exp (-|(j : ℝ) * Real.log γ|)) := by gcongr
          _ = C * Real.exp (-|(j : ℝ) * Real.log γ|) := by dsimp only [C]; ring
    have hsum0 := (tsum_exp_neg_abs_shift_le hlog (N := 1) le_rfl 0).1
    have hsum_exp : Summable fun j : ℤ ↦ C * Real.exp (-|(j : ℝ) * Real.log γ|) :=
      (hsum0.congr fun j ↦ by simp).mul_left C
    exact hsum_exp.of_nonneg_of_le (fun j ↦ apply_nonneg _ _) hbound
  have htsum : (∑' j : ℤ, term j) =
      periodizationSectionCLM γ hγ (periodizationCLM γ hγ f) := by
    apply ExpSchwartzPosReal.ext
    intro t
    have hev := (ExpSchwartzPosReal.evalCLM t).map_tsum hsum
    rw [ExpSchwartzPosReal.evalCLM_apply] at hev
    rw [hev, periodizationSectionCLM_apply, periodizationCLM_apply, periodization_mk, mul_comm]
    have hfun : (fun j : ℤ ↦ ExpSchwartzPosReal.evalCLM t (term j)) =
        fun j : ℤ ↦ η t * f (posRealUnit γ (zero_lt_one.trans hγ) ^ (-j) * t) := by
      funext j
      rw [ExpSchwartzPosReal.evalCLM_apply]
      dsimp only [term]
      rw [dilate_neg_partitionTerm_apply, ExpSchwartzPosReal.dilateCLM_apply]
    rw [hfun, tsum_mul_left]
    congr 1
    exact Equiv.tsum_eq (Equiv.neg ℤ)
      (fun k : ℤ ↦ f (posRealUnit γ (zero_lt_one.trans hγ) ^ k * t))
  have h := hsum.hasSum
  rwa [htsum] at h

/-- **Characterization of `(ker Φ_γ)^⊥` as `γ`-dilation-invariant distributions**:
a continuous linear functional `U : StrongDual ℂ ExpSchwartzPosReal` lies in `kerAnnihilator γ hγ`
if and only if `U ∘ D_γ = U`. -/
theorem mem_kerAnnihilator_iff_dilate_invariant (U : StrongDual ℂ ExpSchwartzPosReal) :
    U ∈ kerAnnihilator γ hγ ↔
      U.comp (ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ))) = U := by
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  constructor
  · intro hU
    ext f
    rw [ContinuousLinearMap.comp_apply]
    have hker : periodizationCLM γ hγ
        (ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos) f - f) = 0 := by
      rw [map_sub, periodizationCLM_dilateCLM_gamma, sub_self]
    have hzero := hU _ hker
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  · intro hinv
    have hinv_apply : ∀ f : ExpSchwartzPosReal,
        U (ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos) f) = U f := fun f ↦
      DFunLike.congr_fun hinv f
    have hinv_inv : ∀ f : ExpSchwartzPosReal,
        U (ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos)⁻¹ f) = U f := fun f ↦ by
      have h1 := hinv_apply (ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos)⁻¹ f)
      have hcomp : ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos)
          (ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos)⁻¹ f) = f := by
        ext t
        rw [ExpSchwartzPosReal.dilateCLM_apply, ExpSchwartzPosReal.dilateCLM_apply,
          ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hcomp] at h1
      exact h1.symm
    have hinv_zpow : ∀ (k : ℤ) (f : ExpSchwartzPosReal),
        U (ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos ^ k) f) = U f := by
      intro k
      induction k using Int.induction_on with
      | zero =>
        intro f
        have hid : ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos ^ (0 : ℤ)) f = f := by
          ext t
          rw [ExpSchwartzPosReal.dilateCLM_apply, zpow_zero, one_mul]
        rw [hid]
      | succ n ih =>
        intro f
        have hstep : ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos ^ ((n : ℤ) + 1)) f =
            ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos)
              (ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos ^ (n : ℤ)) f) := by
          ext t
          rw [ExpSchwartzPosReal.dilateCLM_apply, ExpSchwartzPosReal.dilateCLM_apply,
            ExpSchwartzPosReal.dilateCLM_apply, zpow_add_one, ← mul_assoc,
            mul_comm (posRealUnit γ hγpos ^ (n : ℤ))]
        rw [hstep, hinv_apply, ih]
      | pred n ih =>
        intro f
        have hstep : ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos ^ (-(n : ℤ) - 1)) f =
            ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos)⁻¹
              (ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos ^ (-(n : ℤ))) f) := by
          ext t
          rw [ExpSchwartzPosReal.dilateCLM_apply, ExpSchwartzPosReal.dilateCLM_apply,
            ExpSchwartzPosReal.dilateCLM_apply, sub_eq_add_neg, zpow_add, zpow_neg_one,
            ← mul_assoc, mul_comm (posRealUnit γ hγpos ^ (-(n : ℤ)))]
        rw [hstep, hinv_inv, ih]
    intro f hf
    have hsum1 := U.hasSum (hasSum_partitionTerm γ hγ f)
    have hsum2 := U.hasSum (hasSum_dilate_neg_partitionTerm γ hγ f)
    rw [hf, map_zero, map_zero] at hsum2
    have hcongr : (fun j : ℤ ↦ U (partitionTerm γ hγ f j)) =
        fun j : ℤ ↦ U (ExpSchwartzPosReal.dilateCLM (posRealUnit γ hγpos ^ (-j))
          (partitionTerm γ hγ f j)) := funext fun j ↦ (hinv_zpow (-j) _).symm
    rw [hcongr] at hsum1
    exact hsum1.unique hsum2

end DilationInvariance

/-! ### 3. Unconditional Schauder basis of `(ker Φ_γ)^⊥` -/

section AnnihilatorBasis

variable (γ : ℝ) (hγ : 1 < γ)
include hγ

/-- The `m`-th canonical basis distribution in `kerAnnihilator γ hγ`, obtained by transporting
`SmoothPosRealQuot.fourierCoeffCLM γ hγ m` along `periodizationDualEquivAnnihilator γ hγ`.
By Mellin–Fourier intertwining, its action on `f : ExpSchwartzPosReal` is
`(log γ)⁻¹ * mellinCLM (-2πim / log γ) f`. -/
noncomputable def mellinEvalBasis (m : ℤ) : kerAnnihilator γ hγ :=
  periodizationDualEquivAnnihilator γ hγ (SmoothPosRealQuot.fourierCoeffCLM γ hγ m)

/-- Explicit Mellin-evaluation formula for `mellinEvalBasis γ hγ m`. -/
theorem mellinEvalBasis_apply (m : ℤ) (f : ExpSchwartzPosReal) :
    (mellinEvalBasis γ hγ m : StrongDual ℂ ExpSchwartzPosReal) f =
      ((Real.log γ)⁻¹ : ℂ) *
        ExpSchwartzPosReal.mellinCLM (-(2 * Real.pi * Complex.I * m / Real.log γ)) f :=
  fourierCoeffCLM_periodizationCLM γ hγ m f

/-- The `m`-th biorthogonal coefficient functional on `kerAnnihilator γ hγ`, sending `U` to
`U (S_γ e_m)`. -/
noncomputable def evalPeriodizedExpBasisCLM (m : ℤ) : kerAnnihilator γ hγ →L[ℂ] ℂ :=
  (SmoothPosRealQuot.evalExpBasisDualCLM γ hγ m).comp
    (periodizationDualEquivAnnihilator γ hγ).symm.toContinuousLinearMap

theorem evalPeriodizedExpBasisCLM_apply (m : ℤ) (U : kerAnnihilator γ hγ) :
    evalPeriodizedExpBasisCLM γ hγ m U =
      U.1 (periodizationSectionCLM γ hγ (SmoothPosRealQuot.expBasis γ hγ m)) := rfl

/-- **Unconditional Schauder basis of `(ker Φ_γ)^⊥`**:
the Mellin-evaluation functionals `mellinEvalBasis γ hγ` form an unconditional Schauder basis of
`kerAnnihilator γ hγ` with biorthogonal coefficient functionals `evalPeriodizedExpBasisCLM γ hγ`. -/
theorem isUnconditionalSchauderBasis_kerAnnihilator :
    IsUnconditionalSchauderBasis (mellinEvalBasis γ hγ) (evalPeriodizedExpBasisCLM γ hγ) :=
  (SmoothPosRealQuot.isUnconditionalSchauderBasis_strongDual γ hγ).map_equiv
    (periodizationDualEquivAnnihilator γ hγ)

/-- Explicit unconditional expansion of every `U ∈ kerAnnihilator γ hγ` in
`StrongDual ℂ ExpSchwartzPosReal`:
`U = ∑' m : ℤ, evalPeriodizedExpBasisCLM γ hγ m U • mellinEvalBasis γ hγ m`. -/
theorem hasSum_kerAnnihilator_strongDual (U : kerAnnihilator γ hγ) :
    HasSum
      (fun m : ℤ ↦
        evalPeriodizedExpBasisCLM γ hγ m U •
          (mellinEvalBasis γ hγ m : StrongDual ℂ ExpSchwartzPosReal))
      (U : StrongDual ℂ ExpSchwartzPosReal) := by
  have h := (isUnconditionalSchauderBasis_kerAnnihilator γ hγ).2 U
  exact (kerAnnihilator γ hγ).subtypeL.hasSum h

end AnnihilatorBasis

end LocallyConvex
