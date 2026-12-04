/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Bounded Null-Controllability and Time-Optimal Control of Linear Systems

Continuous-time constrained linear control theory on `[0, ∞)` for finite index types `d` and `l`:

1. **Measurable constrained controls and linear trajectories**:
   `PaperLib.Matrix.IsMeasurableControlOnIci`, `PaperLib.Matrix.boxControlConstraint`, time-shift
   and piecewise gluing closure, interval integrability under bounded constraints, the cocycle
   identity for `Matrix.linearVariationOfConstants`, and equivalence with the Carathéodory
   integral equation $z(t) + \int_0^t A z = z_0 + \int_0^t B u$.
2. **Bounded null-controllability of Hurwitz controllable systems (Evans, Theorem 2.5)**:
   open-left-half-plane spectrum equivalence for `Matrix.IsHurwitzStable`, rank equivalence for
   `Matrix.IsControllable`, and
   `PaperLib.Matrix.exists_boxControl_linearVariationOfConstants_eq_zero`.
3. **Filippov–Evans existence of time-optimal controls**:
   `PaperLib.Matrix.IsTimeOptimalLinearControl` and
   `PaperLib.Matrix.exists_isLeast_timeOptimal_linearVariationOfConstants` on nonempty compact
   convex sets.
4. **Explicit 1D damped closed-form solution and sharpness witnesses**: optimal time
   $T = \lambda^{-1} \log(1 + \lambda a^{-1} |c|)$, extremal bang control, a.e. uniqueness on
   `(0, T]`, and counterexamples for Hurwitz and controllability.

## Main declarations

- `PaperLib.Matrix.IsMeasurableControlOnIci`, `PaperLib.Matrix.isMeasurableControlOnIci_def`,
  `PaperLib.Matrix.isMeasurableControlOnIci_iff`, `PaperLib.Matrix.isMeasurableControlOnIci_const`,
  `PaperLib.Matrix.IsMeasurableControlOnIci.shift_add`,
  `PaperLib.Matrix.IsMeasurableControlOnIci.ite_lt`,
  `PaperLib.Matrix.IsMeasurableControlOnIci.ite_le`,
  `PaperLib.Matrix.IsMeasurableControlOnIci.piecewise_shift`,
  `PaperLib.Matrix.IsMeasurableControlOnIci.intervalIntegrable_mulVec`.
- `PaperLib.Matrix.boxControlConstraint`, `PaperLib.Matrix.boxControlConstraint_def`,
  `PaperLib.Matrix.mem_boxControlConstraint_iff`, `PaperLib.Matrix.isCompact_boxControlConstraint`,
  `PaperLib.Matrix.convex_boxControlConstraint`, `PaperLib.Matrix.nonempty_boxControlConstraint`.
- `PaperLib.Matrix.linearVariationOfConstants_add_time`,
  `PaperLib.Matrix.integralEq_linearVariationOfConstants_neg`,
  `PaperLib.Matrix.eq_linearVariationOfConstants_neg_iff_integralEq`.
- `PaperLib.Matrix.isHurwitzStable_iff_spectrum_map_ofReal`,
  `PaperLib.Matrix.isControllable_iff_rank_controllabilityMatrix`,
  `PaperLib.Matrix.IsHurwitzStable.exists_boxControl_linearVariationOfConstants_eq_zero`,
  `PaperLib.Matrix.exists_boxControl_linearVariationOfConstants_eq_zero`,
  `PaperLib.Matrix.exists_boxControl_linearVariationOfConstants_eq_zero_fin`.
- `PaperLib.Matrix.IsTimeOptimalLinearControl`, `PaperLib.Matrix.isTimeOptimalLinearControl_def`,
  `PaperLib.Matrix.isTimeOptimalLinearControl_iff`,
  `PaperLib.Matrix.IsTimeOptimalLinearControl.isLeast`,
  `PaperLib.Matrix.exists_isLeast_timeOptimal_linearVariationOfConstants`,
  `PaperLib.Matrix.exists_isLeast_timeOptimal_linearVariationOfConstants_of_hurwitz`.
- `PaperLib.Real.scalarDampedOptimalTime`, `PaperLib.Real.scalarDampedOptimalControl`,
  `PaperLib.Real.isLeast_scalarDampedTimeOptimal`,
  `PaperLib.Matrix.isTimeOptimalLinearControl_fin_one_damped`.
- `PaperLib.Matrix.not_exists_boxControl_linearVariationOfConstants_eq_zero_of_not_hurwitz`,
  `PaperLib.Matrix.not_exists_boxControl_linearVariationOfConstants_eq_zero_of_not_controllable`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Measurable Constrained Controls and Continuous-Time Linear Trajectories -/

section Controls

variable {l : Type*}

/-- A control `u : ℝ → l → ℝ` is measurable and constrained to `U` on `[0, ∞)` if each
coordinate restricted to `Set.Ici 0` is Borel measurable and `u t ∈ U` for all `t ≥ 0`. -/
def IsMeasurableControlOnIci (U : Set (l → ℝ)) (u : ℝ → l → ℝ) : Prop :=
  (∀ j : l, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun t ↦ u t j))) ∧ ∀ t : ℝ, 0 ≤ t → u t ∈ U

/-- Definitional unfolding of `PaperLib.Matrix.IsMeasurableControlOnIci`. -/
theorem isMeasurableControlOnIci_def (U : Set (l → ℝ)) (u : ℝ → l → ℝ) :
    IsMeasurableControlOnIci U u =
      ((∀ j : l, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun t ↦ u t j))) ∧
        ∀ t : ℝ, 0 ≤ t → u t ∈ U) := by rfl

/-- Characterization of `PaperLib.Matrix.IsMeasurableControlOnIci`. -/
@[grind =]
theorem isMeasurableControlOnIci_iff {U : Set (l → ℝ)} {u : ℝ → l → ℝ} :
    IsMeasurableControlOnIci U u ↔
      (∀ j : l, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun t ↦ u t j))) ∧
        ∀ t : ℝ, 0 ≤ t → u t ∈ U := by rfl

/-- Enlarging the control constraint set preserves `PaperLib.Matrix.IsMeasurableControlOnIci`. -/
theorem IsMeasurableControlOnIci.mono {U V : Set (l → ℝ)} {u : ℝ → l → ℝ} (hUV : U ⊆ V)
    (hu : IsMeasurableControlOnIci U u) : IsMeasurableControlOnIci V u :=
  ⟨hu.1, fun t ht ↦ hUV (hu.2 t ht)⟩

/-- Any constant function valued in `U` satisfies `PaperLib.Matrix.IsMeasurableControlOnIci U`. -/
theorem isMeasurableControlOnIci_const {U : Set (l → ℝ)} {v : l → ℝ} (hv : v ∈ U) :
    IsMeasurableControlOnIci U (fun _ ↦ v) := ⟨fun _ ↦ measurable_const, fun _ _ ↦ hv⟩

/-- Forward time-translation `t ↦ u (t + τ)` for `0 ≤ τ` preserves
`PaperLib.Matrix.IsMeasurableControlOnIci`. -/
theorem IsMeasurableControlOnIci.shift_add {U : Set (l → ℝ)} {u : ℝ → l → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hu : IsMeasurableControlOnIci U u) :
    IsMeasurableControlOnIci U (fun t ↦ u (t + τ)) := by
  refine ⟨fun j ↦ ?_, fun t ht ↦ hu.2 (t + τ) (add_nonneg ht hτ)⟩
  let f : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) := fun t ↦ ⟨t.1 + τ, add_nonneg t.2 hτ⟩
  have hf : Measurable f := (measurable_subtype_coe.add measurable_const).subtype_mk
  exact (hu.1 j).comp hf

private lemma isMeasurableControlOnIci_ite_shift {U : Set (l → ℝ)} {u₁ u₂ : ℝ → l → ℝ}
    {s : Set ℝ} [∀ t, Decidable (t ∈ s)] (hs : MeasurableSet s) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ t : ℝ, 0 ≤ t → t ∉ s → 0 ≤ g t)
    (hu₁ : IsMeasurableControlOnIci U u₁) (hu₂ : IsMeasurableControlOnIci U u₂) :
    IsMeasurableControlOnIci U (fun t ↦ if t ∈ s then u₁ t else u₂ (g t)) := by
  classical
  refine ⟨fun j ↦ ?_, fun t ht ↦ ?_⟩
  · let s₀ : Set (Set.Ici (0 : ℝ)) := Subtype.val ⁻¹' s
    refine measurable_of_restrict_of_restrict_compl (hs.preimage measurable_subtype_coe) ?_ ?_
    · have h1 : s₀.domRestrict ((Set.Ici (0 : ℝ)).domRestrict
            (fun t ↦ (if t ∈ s then u₁ t else u₂ (g t)) j)) =
          fun t : s₀ ↦ (Set.Ici (0 : ℝ)).domRestrict (fun r ↦ u₁ r j) t.1 := by
        ext ⟨t, ht⟩; simp [Set.mem_preimage.mp ht]
      exact h1 ▸ (hu₁.1 j).comp measurable_subtype_coe
    · let g₀ : (s₀ᶜ : Set (Set.Ici (0 : ℝ))) → Set.Ici (0 : ℝ) :=
        fun t ↦ ⟨g t.1.1, hg_nn t.1.1 t.1.2 (fun h ↦ t.2 (Set.mem_preimage.mpr h))⟩
      have hg₀ : Measurable g₀ :=
        (hg_meas.comp (measurable_subtype_coe.comp measurable_subtype_coe)).subtype_mk
      have h2 : s₀ᶜ.domRestrict ((Set.Ici (0 : ℝ)).domRestrict
            (fun t ↦ (if t ∈ s then u₁ t else u₂ (g t)) j)) =
          fun t : (s₀ᶜ : Set (Set.Ici (0 : ℝ))) ↦
            (Set.Ici (0 : ℝ)).domRestrict (fun r ↦ u₂ r j) (g₀ t) := by
        ext ⟨t, ht⟩; simp [show (t : ℝ) ∉ s from fun h ↦ ht (Set.mem_preimage.mpr h), g₀]
      exact h2 ▸ (hu₂.1 j).comp hg₀
  · by_cases hm : t ∈ s
    · simp only [hm, ↓reduceIte]; exact hu₁.2 t ht
    · simp only [hm, ↓reduceIte]; exact hu₂.2 (g t) (hg_nn t ht hm)

/-- Strict-threshold piecewise gluing preserves `PaperLib.Matrix.IsMeasurableControlOnIci`. -/
theorem IsMeasurableControlOnIci.ite_lt {U : Set (l → ℝ)} {u₁ u₂ : ℝ → l → ℝ} (T : ℝ)
    (hu₁ : IsMeasurableControlOnIci U u₁) (hu₂ : IsMeasurableControlOnIci U u₂) :
    IsMeasurableControlOnIci U (fun t ↦ if t < T then u₁ t else u₂ t) :=
  isMeasurableControlOnIci_ite_shift measurableSet_Iio measurable_id (fun _ ht _ ↦ ht) hu₁ hu₂

/-- Non-strict-threshold piecewise gluing preserves `PaperLib.Matrix.IsMeasurableControlOnIci`. -/
theorem IsMeasurableControlOnIci.ite_le {U : Set (l → ℝ)} {u₁ u₂ : ℝ → l → ℝ} (T : ℝ)
    (hu₁ : IsMeasurableControlOnIci U u₁) (hu₂ : IsMeasurableControlOnIci U u₂) :
    IsMeasurableControlOnIci U (fun t ↦ if t ≤ T then u₁ t else u₂ t) :=
  isMeasurableControlOnIci_ite_shift measurableSet_Iic measurable_id (fun _ ht _ ↦ ht) hu₁ hu₂

/-- Concatenating `u₁` on `[0, T)` with shifted `t ↦ u₂ (t - T)` on `[T, ∞)` preserves
`PaperLib.Matrix.IsMeasurableControlOnIci`. -/
theorem IsMeasurableControlOnIci.piecewise_shift {U : Set (l → ℝ)} {u₁ u₂ : ℝ → l → ℝ} (T : ℝ)
    (hu₁ : IsMeasurableControlOnIci U u₁) (hu₂ : IsMeasurableControlOnIci U u₂) :
    IsMeasurableControlOnIci U (fun t ↦ if t < T then u₁ t else u₂ (t - T)) :=
  isMeasurableControlOnIci_ite_shift measurableSet_Iio (measurable_id.sub measurable_const)
    (fun _ _ hnot ↦ sub_nonneg.mpr (not_lt.mp hnot)) hu₁ hu₂

/-- A control satisfying `PaperLib.Matrix.IsMeasurableControlOnIci` is `AEStronglyMeasurable` on
`volume.restrict (Set.Ici 0)`. -/
theorem IsMeasurableControlOnIci.aestronglyMeasurable [Finite l] {U : Set (l → ℝ)}
    {u : ℝ → l → ℝ} (hu : IsMeasurableControlOnIci U u) :
    AEStronglyMeasurable u (volume.restrict (Set.Ici (0 : ℝ))) := by
  let uExt : ℝ → l → ℝ := fun t j ↦ if 0 ≤ t then u t j else 0
  have huExt_meas : Measurable uExt := measurable_pi_iff.mpr fun j ↦
    measurable_of_restrict_of_restrict_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici
      (by
        have h1 : (Set.Ici (0 : ℝ)).domRestrict (fun t ↦ uExt t j) =
            (Set.Ici (0 : ℝ)).domRestrict (fun t ↦ u t j) := by
          ext ⟨t, ht⟩; simp [uExt, Set.mem_Ici.mp ht]
        exact h1 ▸ hu.1 j)
      (by
        have h2 : (Set.Ici (0 : ℝ))ᶜ.domRestrict (fun t ↦ uExt t j) = 0 := by
          ext ⟨t, ht⟩; simp [uExt, show ¬ (0 : ℝ) ≤ t by simpa using ht]
        exact h2 ▸ measurable_const)
  refine huExt_meas.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  ext j; simp [uExt, Set.mem_Ici.mp ht]

/-- A control satisfying `PaperLib.Matrix.IsMeasurableControlOnIci` is `AEStronglyMeasurable` on
`volume.restrict (Set.Icc 0 T)` for every `T : ℝ`. -/
theorem IsMeasurableControlOnIci.aestronglyMeasurable_Icc [Finite l] {U : Set (l → ℝ)}
    {u : ℝ → l → ℝ} (hu : IsMeasurableControlOnIci U u) (T : ℝ) :
    AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) T)) :=
  hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl)

/-- For a bounded control set `U`, any `u` satisfying `PaperLib.Matrix.IsMeasurableControlOnIci U u`
yields an interval-integrable forcing `s ↦ B *ᵥ u s` on `0..t` for every `t ≥ 0`. -/
theorem IsMeasurableControlOnIci.intervalIntegrable_mulVec {d : Type*} [Fintype d] [Fintype l]
    (B : Matrix d l ℝ) {U : Set (l → ℝ)} (hU : Bornology.IsBounded U)
    {u : ℝ → l → ℝ} (hu : IsMeasurableControlOnIci U u) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hU
  let L : (l → ℝ) →L[ℝ] (d → ℝ) := B.mulVecLin.toContinuousLinearMap
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := ‖L‖ * max R 0)).mono'
    (L.continuous.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (L.le_opNorm (u s)).trans
    (mul_le_mul_of_nonneg_left ((hR _ (hu.2 s hs.1.le)).trans (le_max_left R 0)) (norm_nonneg L))

/-- Symmetric coordinatewise box control constraint set $\prod_{j \in l} [-b_j, b_j]$. -/
def boxControlConstraint (b : l → ℝ) : Set (l → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Icc (-b j) (b j)

/-- Definitional unfolding of `PaperLib.Matrix.boxControlConstraint`. -/
theorem boxControlConstraint_def (b : l → ℝ) :
    boxControlConstraint b = Set.pi Set.univ fun j ↦ Set.Icc (-b j) (b j) := by rfl

/-- Membership characterization for `PaperLib.Matrix.boxControlConstraint`. -/
@[grind =]
theorem mem_boxControlConstraint_iff {b u : l → ℝ} :
    u ∈ boxControlConstraint b ↔ ∀ j : l, -b j ≤ u j ∧ u j ≤ b j := by
  simp [boxControlConstraint, Pi.le_def, forall_and]

/-- Absolute-value membership characterization for `PaperLib.Matrix.boxControlConstraint`. -/
theorem mem_boxControlConstraint_iff_abs {b u : l → ℝ} :
    u ∈ boxControlConstraint b ↔ ∀ j : l, |u j| ≤ b j := by
  simp [mem_boxControlConstraint_iff, abs_le]

/-- Every box constraint set `PaperLib.Matrix.boxControlConstraint b` is compact. -/
theorem isCompact_boxControlConstraint (b : l → ℝ) : IsCompact (boxControlConstraint b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every box constraint set `PaperLib.Matrix.boxControlConstraint b` is convex. -/
theorem convex_boxControlConstraint (b : l → ℝ) : Convex ℝ (boxControlConstraint b) :=
  convex_pi fun _ _ ↦ convex_Icc _ _

/-- Zero belongs to `PaperLib.Matrix.boxControlConstraint b` whenever every bound `b j` is
nonnegative. -/
theorem zero_mem_boxControlConstraint {b : l → ℝ} (hb : ∀ j : l, 0 ≤ b j) :
    (0 : l → ℝ) ∈ boxControlConstraint b :=
  mem_boxControlConstraint_iff.mpr fun j ↦ ⟨neg_nonpos.mpr (hb j), hb j⟩

/-- `PaperLib.Matrix.boxControlConstraint b` is nonempty whenever every bound `b j` is
nonnegative. -/
theorem nonempty_boxControlConstraint {b : l → ℝ} (hb : ∀ j : l, 0 ≤ b j) :
    (boxControlConstraint b).Nonempty := ⟨0, zero_mem_boxControlConstraint hb⟩

end Controls

section LinearTrajectoryCocycle

variable {d l : Type*} [Fintype d] [DecidableEq d]

private lemma exp_smul_add_mul_toc (A : Matrix d d ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

private lemma continuous_exp_smul_toc (A : Matrix d d ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) := by
  open scoped Matrix.Norms.L2Operator in
  exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma continuous_matrix_mul_const {α p q r : Type*} [TopologicalSpace α] [Fintype q]
    {M : α → Matrix p q ℝ} (hM : Continuous M) (N : Matrix q r ℝ) :
    Continuous fun a ↦ M a * N := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hcoord : ∀ k : q, Continuous fun a ↦ M a i k * N k j := fun k ↦
    ((continuous_apply k).comp ((continuous_apply i).comp hM)).mul continuous_const
  simpa only [Matrix.mul_apply] using continuous_finsetSum Finset.univ fun k _ ↦ hcoord k

private lemma continuous_const_mul_matrix {α p q r : Type*} [TopologicalSpace α] [Fintype q]
    (M : Matrix p q ℝ) {N : α → Matrix q r ℝ} (hN : Continuous N) :
    Continuous fun a ↦ M * N a := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hcoord : ∀ k : q, Continuous fun a ↦ M i k * N a k j := fun k ↦
    continuous_const.mul ((continuous_apply j).comp ((continuous_apply k).comp hN))
  simpa only [Matrix.mul_apply] using continuous_finsetSum Finset.univ fun k _ ↦ hcoord k

private lemma intervalIntegrable_exp_sub_mulVec (A : Matrix d d ℝ) {f : ℝ → d → ℝ} {a b : ℝ}
    (t : ℝ) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) volume a b := by
  classical
  have heq : (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) =
      ∑ i : d, ∑ j : d, fun s ↦ NormedSpace.exp ((t - s) • A) i j • Pi.single i (f s j) := by
    ext s i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  let L : (d → ℝ) →L[ℝ] (d → ℝ) :=
    (LinearMap.single ℝ (fun _ : d ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  exact IntervalIntegrable.continuousOn_smul ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
    (((continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_exp_smul_toc A).comp (continuous_const.sub continuous_id)))).continuousOn)

private lemma exp_smul_mulVec_intervalIntegral (A : Matrix d d ℝ) {f : ℝ → d → ℝ} {t₀ : ℝ}
    (c t₂ : ℝ) (hf : IntervalIntegrable f volume 0 t₀) :
    NormedSpace.exp (t₂ • A) *ᵥ (∫ s in (0 : ℝ)..t₀, NormedSpace.exp ((c - s) • A) *ᵥ f s) =
      ∫ s in (0 : ℝ)..t₀, NormedSpace.exp ((c + t₂ - s) • A) *ᵥ f s := by
  let L : (d → ℝ) →L[ℝ] (d → ℝ) := (NormedSpace.exp (t₂ • A)).mulVecLin.toContinuousLinearMap
  have hcomm := L.intervalIntegral_comp_comm (intervalIntegrable_exp_sub_mulVec A c hf)
  change L (∫ s in (0 : ℝ)..t₀, NormedSpace.exp ((c - s) • A) *ᵥ f s) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change NormedSpace.exp (t₂ • A) *ᵥ (NormedSpace.exp ((c - s) • A) *ᵥ f s) = _
  rw [mulVec_mulVec, ← exp_smul_add_mul_toc, show t₂ + (c - s) = c + t₂ - s by ring]

/-- **Cocycle / concatenation identity** for `Matrix.linearVariationOfConstants`: evolving from
`w₀` on `[0, t₁ + t₂]` equals evolving from `x(t₁)` on `[0, t₂]` under the time-shifted input
`s ↦ B *ᵥ u (s + t₁)`. -/
theorem linearVariationOfConstants_add_time [Fintype l] (A : Matrix d d ℝ) (B : Matrix d l ℝ)
    (u : ℝ → l → ℝ) (w₀ : d → ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hf : IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 (t₁ + t₂)) :
    linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 w₀ (t₁ + t₂) =
      linearVariationOfConstants A (fun s ↦ B *ᵥ u (s + t₁)) 0
        (linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 w₀ t₁) t₂ := by
  have hf₁ : IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 t₁ := hf.mono_set (by
    rw [Set.uIcc_of_le ht₁, Set.uIcc_of_le (add_nonneg ht₁ ht₂)]
    exact Set.Icc_subset_Icc_right (le_add_of_nonneg_right ht₂))
  have hf₂ : IntervalIntegrable (fun s ↦ B *ᵥ u s) volume t₁ (t₁ + t₂) := hf.mono_set (by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right ht₂), Set.uIcc_of_le (add_nonneg ht₁ ht₂)]
    exact Set.Icc_subset_Icc_left ht₁)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_sub_mulVec A (t₁ + t₂) hf₁)
    (intervalIntegrable_exp_sub_mulVec A (t₁ + t₂) hf₂)).symm
  have hL := (exp_smul_mulVec_intervalIntegral A t₁ t₂ hf₁).symm
  have hR : (∫ s in t₁..t₁ + t₂, NormedSpace.exp (((t₁ + t₂) - s) • A) *ᵥ (B *ᵥ u s)) =
      ∫ r in (0 : ℝ)..t₂, NormedSpace.exp ((t₂ - r) • A) *ᵥ (B *ᵥ u (r + t₁)) := by
    have hshift := intervalIntegral.integral_comp_add_right
      (fun s ↦ NormedSpace.exp (((t₁ + t₂) - s) • A) *ᵥ (B *ᵥ u s)) t₁ (a := 0) (b := t₂)
    rw [zero_add, add_comm t₂ t₁] at hshift; rw [← hshift]
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [show t₁ + t₂ - (r + t₁) = t₂ - r by ring]
  have hhom : NormedSpace.exp ((t₁ + t₂) • A) *ᵥ w₀ =
      NormedSpace.exp (t₂ • A) *ᵥ (NormedSpace.exp (t₁ • A) *ᵥ w₀) := by
    rw [add_comm t₁ t₂, exp_smul_add_mul_toc, mulVec_mulVec]
  rw [linearVariationOfConstants_def, linearVariationOfConstants_def,
    linearVariationOfConstants_def, sub_zero, sub_zero, sub_zero, mulVec_add, hhom, hsplit, hL, hR]
  abel

/-- **Carathéodory integral equation** for `Matrix.linearVariationOfConstants (-A)`: on `[0, T]`,
$z(t) = \mathrm{linearVariationOfConstants}(-A, B u, 0, z_0, t)$ satisfies
$z(t) + \int_0^t A z(s)\,ds = z_0 + \int_0^t B u(s)\,ds$. -/
theorem integralEq_linearVariationOfConstants_neg [Fintype l] (A : Matrix d d ℝ) (B : Matrix d l ℝ)
    (u : ℝ → l → ℝ) (z₀ : d → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 T) :
    ∀ t ∈ Set.Icc 0 T,
      linearVariationOfConstants (-A) (fun s ↦ B *ᵥ u s) 0 z₀ t +
          ∫ s in (0 : ℝ)..t, A *ᵥ linearVariationOfConstants (-A) (fun s ↦ B *ᵥ u s) 0 z₀ s =
        z₀ + ∫ s in (0 : ℝ)..t, B *ᵥ u s := by
  intro t ht
  let z : ℝ → d → ℝ := linearVariationOfConstants (-A) (fun s ↦ B *ᵥ u s) 0 z₀
  have hAz : IntervalIntegrable (fun s ↦ A *ᵥ z s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ht.1]
    exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
      ((continuousOn_linearVariationOfConstants (-A) z₀ hT hf).mono (Set.Icc_subset_Icc_right ht.2))
  have hft := hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hT]))
  have hint : z t = z₀ + ∫ s in (0 : ℝ)..t, ((-A) *ᵥ z s + B *ᵥ u s) :=
    integralEq_linearVariationOfConstants (-A) z₀ hT hf t ht
  have hneg : (∫ s in (0 : ℝ)..t, ((-A) *ᵥ z s + B *ᵥ u s)) =
      (∫ s in (0 : ℝ)..t, B *ᵥ u s) - ∫ s in (0 : ℝ)..t, A *ᵥ z s := by
    rw [← intervalIntegral.integral_sub hft hAz]
    exact intervalIntegral.integral_congr fun s _ ↦ by ext i; simp [Matrix.neg_mulVec]; ring
  change z t + ∫ s in (0 : ℝ)..t, A *ᵥ z s = _; rw [hint, hneg]; abel

/-- **Equivalence with the Carathéodory integral equation**: for a continuous curve `z` on `[0, T]`
and interval-integrable forcing `s ↦ B *ᵥ u s`, the integral equation
$z(t) + \int_0^t A z(s)\,ds = z_0 + \int_0^t B u(s)\,ds$ holds on `[0, T]` if and only if
`z` coincides on `[0, T]` with `Matrix.linearVariationOfConstants (-A) (fun s ↦ B *ᵥ u s) 0 z₀`. -/
theorem eq_linearVariationOfConstants_neg_iff_integralEq [Fintype l] (A : Matrix d d ℝ)
    (B : Matrix d l ℝ) (u : ℝ → l → ℝ) (z : ℝ → d → ℝ) (z₀ : d → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hz : ContinuousOn z (Set.Icc 0 T))
    (hf : IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 T) :
    (∀ t ∈ Set.Icc 0 T, z t + ∫ s in (0 : ℝ)..t, A *ᵥ z s = z₀ + ∫ s in (0 : ℝ)..t, B *ᵥ u s) ↔
      ∀ t ∈ Set.Icc 0 T,
        z t = linearVariationOfConstants (-A) (fun s ↦ B *ᵥ u s) 0 z₀ t := by
  refine ⟨fun hint t ht ↦ ?_, fun hsol t ht ↦ ?_⟩
  · have hz0 : z 0 = z₀ := by simpa using hint 0 ⟨le_rfl, hT⟩
    refine hz0 ▸ eq_linearVariationOfConstants_of_integralEq hT hz hf (fun s hs ↦ ?_) t ht
    have hAs : IntervalIntegrable (fun r ↦ A *ᵥ z r) volume 0 s := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hs.1]
      exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (hz.mono (Set.Icc_subset_Icc_right hs.2))
    have hfs := hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hT]))
    have hneg : (∫ r in (0 : ℝ)..s, ((-A) *ᵥ z r + B *ᵥ u r)) =
        (∫ r in (0 : ℝ)..s, B *ᵥ u r) - ∫ r in (0 : ℝ)..s, A *ᵥ z r := by
      rw [← intervalIntegral.integral_sub hfs hAs]
      exact intervalIntegral.integral_congr fun r _ ↦ by ext i; simp [Matrix.neg_mulVec]; ring
    rw [hneg, hz0]
    calc z s = (z s + ∫ r in (0 : ℝ)..s, A *ᵥ z r) - ∫ r in (0 : ℝ)..s, A *ᵥ z r := by abel
      _ = z₀ + ((∫ r in (0 : ℝ)..s, B *ᵥ u r) - ∫ r in (0 : ℝ)..s, A *ᵥ z r) := by
          rw [hint s hs]; abel
  · have hint_eq : (∫ s in (0 : ℝ)..t, A *ᵥ z s) =
        ∫ s in (0 : ℝ)..t, A *ᵥ linearVariationOfConstants (-A) (fun r ↦ B *ᵥ u r) 0 z₀ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.1] at hs; rw [hsol s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hsol t ht, hint_eq]
    exact integralEq_linearVariationOfConstants_neg A B u z₀ hT hf t ht

end LinearTrajectoryCocycle

/-! ### 2. Bounded Null-Controllability of Hurwitz Controllable Systems -/

section BoundedNullControllability

variable {d l : Type*} [Fintype d] [DecidableEq d]

/-- A real square matrix `A` is Hurwitz stable if and only if every element of the complex
spectrum `spectrum ℂ (A.map Complex.ofReal)` has strictly negative real part. -/
theorem isHurwitzStable_iff_spectrum_map_ofReal (A : Matrix d d ℝ) :
    A.IsHurwitzStable ↔ ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z.re < 0 := by
  rw [isHurwitzStable_iff]; refine forall_congr' fun z ↦ ?_
  have hev : (A.map Complex.ofReal).charpoly.eval z = Polynomial.aeval z A.charpoly := by
    change (A.map (algebraMap ℝ ℂ)).charpoly.eval z = _
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hev]

/-- Kalman controllability `Matrix.IsControllable A B` over `ℝ` is equivalent to full row rank
of `Matrix.controllabilityMatrix A B`. -/
theorem isControllable_iff_rank_controllabilityMatrix [Fintype l] (A : Matrix d d ℝ)
    (B : Matrix d l ℝ) :
    A.IsControllable B ↔ (A.controllabilityMatrix B).rank = Fintype.card d := by
  rw [← controllabilityRank_eq_rank, controllabilityRank_eq_card_iff_isControllable]

private lemma gramian_steering_eq_zero [Fintype l] (A : Matrix d d ℝ) (B : Matrix d l ℝ)
    (hctrl : A.IsControllable B) (w₁ : d → ℝ) :
    let W := continuousControllabilityGramian A B 1
    let γ : ℝ → l → ℝ := fun s ↦
      Bᵀ *ᵥ (NormedSpace.exp ((1 - s) • Aᵀ) *ᵥ
        (W⁻¹ *ᵥ (-(NormedSpace.exp ((1 : ℝ) • A) *ᵥ w₁))))
    linearVariationOfConstants A (fun s ↦ B *ᵥ γ s) 0 w₁ 1 = 0 := by
  intro W γ
  let η : d → ℝ := W⁻¹ *ᵥ (-(NormedSpace.exp ((1 : ℝ) • A) *ᵥ w₁))
  have hW_pd : W.PosDef := hctrl.posDef_continuousControllabilityGramian zero_lt_one
  have hWη : W *ᵥ η = -(NormedSpace.exp ((1 : ℝ) • A) *ᵥ w₁) := by
    dsimp [η]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW_pd.det_pos.ne'),
      one_mulVec]
  have hint_eq : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ γ s)) = W *ᵥ η := by
    open scoped Matrix.Norms.L2Operator in
    let F : ℝ → Matrix d d ℝ := fun s ↦
      NormedSpace.exp ((1 - s) • A) * (B * Bᵀ) * NormedSpace.exp ((1 - s) • Aᵀ)
    open scoped Matrix.Norms.L2Operator in
    have hF_cont : Continuous F := by
      let : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ _
      exact ((NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul
          (NormedSpace.exp_continuous.comp
            ((continuous_const.sub continuous_id).smul continuous_const))
    open scoped Matrix.Norms.L2Operator in
    let L : Matrix d d ℝ →L[ℝ] (d → ℝ) :=
      { toFun := fun M ↦ M *ᵥ η
        map_add' := fun M N ↦ Matrix.add_mulVec M N η
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M η
        cont := continuous_id.matrix_mulVec continuous_const }
    open scoped Matrix.Norms.L2Operator in
    have hcomm := L.intervalIntegral_comp_comm (hF_cont.intervalIntegrable 0 1 (μ := volume))
    have hsub : (∫ s in (0 : ℝ)..1, F s) = W := by
      change _ = continuousControllabilityGramian A B 1; rw [continuousControllabilityGramian_def]
      simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
        (fun v ↦ NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) 1 (a := 0) (b := 1)
    have hpt : (fun s ↦ NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ γ s)) = fun s ↦ L (F s) := by
      funext s
      change NormedSpace.exp ((1 - s) • A) *ᵥ
        (B *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((1 - s) • Aᵀ) *ᵥ η))) = F s *ᵥ η
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]; simp only [F, Matrix.mul_assoc]
    rw [hpt, hcomm, hsub]; rfl
  rw [linearVariationOfConstants_def, sub_zero, hint_eq, hWη, add_neg_cancel]

private lemma exists_gramian_steering_bound [Fintype l] (A : Matrix d d ℝ) (B : Matrix d l ℝ) :
    let W := continuousControllabilityGramian A B 1
    let γ : (d → ℝ) → ℝ → l → ℝ := fun w₁ s ↦
      Bᵀ *ᵥ (NormedSpace.exp ((1 - s) • Aᵀ) *ᵥ
        (W⁻¹ *ᵥ (-(NormedSpace.exp ((1 : ℝ) • A) *ᵥ w₁))))
    ∃ C : ℝ, 0 < C ∧ (∀ w₁, Continuous (γ w₁)) ∧
      ∀ (w₁ : d → ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j : l, |γ w₁ s j| ≤ C * ‖w₁‖ := by
  intro W γ
  let M : ℝ → Matrix l d ℝ := fun s ↦
    -(Bᵀ * NormedSpace.exp ((1 - s) • Aᵀ) * W⁻¹ * NormedSpace.exp ((1 : ℝ) • A))
  have hM_cont : Continuous M :=
    (continuous_matrix_mul_const (continuous_matrix_mul_const
      (continuous_const_mul_matrix Bᵀ
        ((continuous_exp_smul_toc Aᵀ).comp (continuous_const.sub continuous_id))) W⁻¹)
      (NormedSpace.exp ((1 : ℝ) • A))).neg
  let Mpi : ℝ → (l → d → ℝ) := fun s j i ↦ M s j i
  have hMpi_cont : Continuous Mpi := continuous_pi fun j ↦ continuous_pi fun i ↦
    (continuous_apply i).comp ((continuous_apply j).comp hM_cont)
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hMpi_cont.continuousOn
  let C : ℝ := (Fintype.card d : ℝ) * max C₀ 0 + 1
  have hγ_eq : ∀ w₁ s, γ w₁ s = M s *ᵥ w₁ := fun w₁ s ↦ by
    dsimp [γ, M]
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mulVec_neg,
      mulVec_mulVec]; simp only [Matrix.mul_assoc]
  have hγ_cont : ∀ w₁, Continuous (γ w₁) := fun w₁ ↦ by
    have hfun : γ w₁ = fun s ↦ M s *ᵥ w₁ := funext (hγ_eq w₁)
    rw [hfun]; exact hM_cont.matrix_mulVec continuous_const
  refine ⟨C, by positivity, hγ_cont, fun w₁ s hs j ↦ ?_⟩
  rw [hγ_eq w₁ s, Matrix.mulVec, dotProduct]
  have hC₀_le : ∀ i : d, |M s j i| ≤ max C₀ 0 := fun i ↦
    (Real.norm_eq_abs _ ▸ (((norm_le_pi_norm (Mpi s j) i).trans
      (norm_le_pi_norm (Mpi s) j)).trans (hC₀ s hs))).trans (le_max_left C₀ 0)
  calc |∑ i : d, M s j i * w₁ i|
    _ ≤ ∑ i : d, |M s j i * w₁ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : d, |M s j i| * |w₁ i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ _i : d, max C₀ 0 * ‖w₁‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (hC₀_le i) (Real.norm_eq_abs _ ▸ norm_le_pi_norm w₁ i)
          (abs_nonneg _) (le_max_right C₀ 0)
    _ = ((Fintype.card d : ℝ) * max C₀ 0) * ‖w₁‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ C * ‖w₁‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg w₁)

/-- **Bounded null-controllability of Hurwitz controllable systems** (Hurwitz / `IsControllable`
form): if `A` is Hurwitz stable and `(A, B)` is controllable, then for every positive box bound
`b : l → ℝ` and every initial state `w₀ : d → ℝ`, there exist `t ≥ 0` and a measurable
`boxControlConstraint b`-valued control `β` steering `w₀` to `0` at time `t`. -/
theorem IsHurwitzStable.exists_boxControl_linearVariationOfConstants_eq_zero [Fintype l]
    {A : Matrix d d ℝ} {B : Matrix d l ℝ} (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B)
    {b : l → ℝ} (hb : ∀ i : l, 0 < b i) (w₀ : d → ℝ) :
    ∃ (t : ℝ) (β : ℝ → l → ℝ), 0 ≤ t ∧
      IsMeasurableControlOnIci (boxControlConstraint b) β ∧
      linearVariationOfConstants A (fun s ↦ B *ᵥ β s) 0 w₀ t = 0 := by
  by_cases hd : IsEmpty d
  · exact ⟨0, 0, le_rfl, isMeasurableControlOnIci_const
      (zero_mem_boxControlConstraint fun i ↦ (hb i).le), Subsingleton.elim _ _⟩
  let W := continuousControllabilityGramian A B 1
  let γ : (d → ℝ) → ℝ → l → ℝ := fun w₁ s ↦
    Bᵀ *ᵥ (NormedSpace.exp ((1 - s) • Aᵀ) *ᵥ
      (W⁻¹ *ᵥ (-(NormedSpace.exp ((1 : ℝ) • A) *ᵥ w₁))))
  obtain ⟨C, hC_pos, hγ_cont, hγ_bound⟩ := exists_gramian_steering_bound A B
  let δ : ℝ := if h : (Finset.univ : Finset l).Nonempty then Finset.univ.inf' h b else 1
  have hδ_pos : 0 < δ := by
    by_cases hl : (Finset.univ : Finset l).Nonempty <;>
      simp [δ, hl, Finset.lt_inf'_iff, hb]
  have hδ_le : ∀ j : l, δ ≤ b j := fun j ↦ by
    have hl : (Finset.univ : Finset l).Nonempty := ⟨j, Finset.mem_univ j⟩
    simp only [δ, hl, ↓reduceDIte]; exact Finset.inf'_le b (Finset.mem_univ j)
  have htend : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ w₀) atTop (𝓝 0) := by
    simpa [Function.comp_def, zero_mulVec] using ((continuous_id.matrix_mulVec
      (continuous_const (y := w₀))).tendsto (0 : Matrix d d ℝ)).comp hA.tendsto_exp_smul_atTop_zero
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (δ / C) (div_pos hδ_pos hC_pos)
  let T : ℝ := max N₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right N₀ 0
  have hT_norm : ‖NormedSpace.exp (T • A) *ᵥ w₀‖ < δ / C := by
    simpa [dist_zero_right] using hN₀ T (le_max_left N₀ 0)
  let w₁ : d → ℝ := NormedSpace.exp (T • A) *ᵥ w₀
  have hCw₁ : ∀ j : l, C * ‖w₁‖ ≤ b j := fun j ↦
    ((mul_le_mul_of_nonneg_left hT_norm.le hC_pos.le).trans_eq
      (mul_div_cancel₀ δ hC_pos.ne')).trans (hδ_le j)
  let γExt : ℝ → l → ℝ := fun s ↦ if s ≤ 1 then γ w₁ s else 0
  have hγExt_univ : IsMeasurableControlOnIci Set.univ γExt :=
    IsMeasurableControlOnIci.ite_le 1
      ⟨fun j ↦ ((continuous_apply j).comp (hγ_cont w₁)).measurable.comp measurable_subtype_coe,
        fun _ _ ↦ Set.mem_univ _⟩ (isMeasurableControlOnIci_const (Set.mem_univ _))
  have hγExt_ctrl : IsMeasurableControlOnIci (boxControlConstraint b) γExt :=
    ⟨hγExt_univ.1, fun s hs ↦ by
      by_cases hs1 : s ≤ 1
      · simp only [γExt, hs1, ↓reduceIte, mem_boxControlConstraint_iff_abs]
        exact fun j ↦ (hγ_bound w₁ s ⟨hs, hs1⟩ j).trans (hCw₁ j)
      · simp only [γExt, hs1, ↓reduceIte]
        exact zero_mem_boxControlConstraint fun j ↦ (hb j).le⟩
  let β : ℝ → l → ℝ := fun s ↦ if s < T then 0 else γExt (s - T)
  have hβ_ctrl : IsMeasurableControlOnIci (boxControlConstraint b) β :=
    (isMeasurableControlOnIci_const
      (zero_mem_boxControlConstraint fun j ↦ (hb j).le)).piecewise_shift T hγExt_ctrl
  have hT_state : linearVariationOfConstants A (fun s ↦ B *ᵥ β s) 0 w₀ T = w₁ := by
    rw [linearVariationOfConstants_def, sub_zero]
    have hneT : ∀ᵐ s ∂volume, s ≠ T := by simp [ae_iff]
    have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 T →
        NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ β s) = 0 := by
      filter_upwards [hneT] with s hsT hs; simp [β, lt_of_le_of_ne hs.2 hsT]
    rw [intervalIntegral.integral_of_le hT_nonneg,
      setIntegral_congr_ae measurableSet_Ioc hae, integral_zero, add_zero]
  refine ⟨T + 1, β, by linarith, hβ_ctrl, ?_⟩
  rw [linearVariationOfConstants_add_time A B β w₀ hT_nonneg zero_le_one
    (hβ_ctrl.intervalIntegrable_mulVec B (isCompact_boxControlConstraint b).isBounded
      (by linarith)), hT_state]
  have heq_int : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ β (s + T))) =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ γ w₁ s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp [β, not_lt.mpr (le_add_of_nonneg_left hs.1), γExt, hs.2]
  rw [linearVariationOfConstants_def, sub_zero, heq_int]
  have hg0 : linearVariationOfConstants A (fun s ↦ B *ᵥ γ w₁ s) 0 w₁ 1 = 0 :=
    gramian_steering_eq_zero A B hctrl w₁
  rwa [linearVariationOfConstants_def, sub_zero] at hg0

/-- **Bounded null-controllability of Hurwitz controllable systems** (Evans, Theorem 2.5):
if `spectrum ℂ (A.map Complex.ofReal)` lies in `{z | z.re < 0}` and
`(A.controllabilityMatrix B).rank = Fintype.card d`, then for every positive box bound
`b : l → ℝ` and every initial state `w₀ : d → ℝ`, there exist `t ≥ 0` and a measurable
`boxControlConstraint b`-valued control `β` steering `w₀` to `0` at time `t`. -/
theorem exists_boxControl_linearVariationOfConstants_eq_zero [Fintype l]
    {A : Matrix d d ℝ} {B : Matrix d l ℝ}
    (hspec : ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z.re < 0)
    (hrank : (A.controllabilityMatrix B).rank = Fintype.card d)
    {b : l → ℝ} (hb : ∀ i : l, 0 < b i) (w₀ : d → ℝ) :
    ∃ (t : ℝ) (β : ℝ → l → ℝ), 0 ≤ t ∧
      IsMeasurableControlOnIci (boxControlConstraint b) β ∧
      linearVariationOfConstants A (fun s ↦ B *ᵥ β s) 0 w₀ t = 0 := by
  have hA := (isHurwitzStable_iff_spectrum_map_ofReal A).mpr hspec
  exact IsHurwitzStable.exists_boxControl_linearVariationOfConstants_eq_zero hA
    ((isControllable_iff_rank_controllabilityMatrix A B).mpr hrank) hb w₀

/-- `Fin n` / `Fin m` specialization of
`PaperLib.Matrix.exists_boxControl_linearVariationOfConstants_eq_zero`. -/
theorem exists_boxControl_linearVariationOfConstants_eq_zero_fin {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hspec : ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z.re < 0)
    (hrank : (A.controllabilityMatrix B).rank = n)
    {b : Fin m → ℝ} (hb : ∀ i : Fin m, 0 < b i) (w₀ : Fin n → ℝ) :
    ∃ (t : ℝ) (β : ℝ → Fin m → ℝ), 0 ≤ t ∧
      IsMeasurableControlOnIci (boxControlConstraint b) β ∧
      linearVariationOfConstants A (fun s ↦ B *ᵥ β s) 0 w₀ t = 0 :=
  exists_boxControl_linearVariationOfConstants_eq_zero hspec (by simpa using hrank) hb w₀

end BoundedNullControllability

/-! ### 3. Filippov–Evans Existence of Time-Optimal Controls -/

section TimeOptimalExistence

variable {d l : Type*} [Fintype d] [DecidableEq d] [Fintype l]

/-- A pair `(tStar, uStar)` is a **time-optimal control** steering `z₀` to `0` for `(A, B, U)` if
`uStar` is a measurable `U`-valued control on `[0, ∞)`, `0 ≤ tStar`, the trajectory reaches `0`
at `tStar`, and every admissible control reaching `0` at time `t ≥ 0` satisfies `tStar ≤ t`. -/
def IsTimeOptimalLinearControl (A : Matrix d d ℝ) (B : Matrix d l ℝ) (U : Set (l → ℝ))
    (z₀ : d → ℝ) (tStar : ℝ) (uStar : ℝ → l → ℝ) : Prop :=
  IsMeasurableControlOnIci U uStar ∧ 0 ≤ tStar ∧
    linearVariationOfConstants A (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0 ∧
    ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ → l → ℝ, IsMeasurableControlOnIci U u →
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t

/-- Definitional unfolding of `PaperLib.Matrix.IsTimeOptimalLinearControl`. -/
theorem isTimeOptimalLinearControl_def (A : Matrix d d ℝ) (B : Matrix d l ℝ) (U : Set (l → ℝ))
    (z₀ : d → ℝ) (tStar : ℝ) (uStar : ℝ → l → ℝ) :
    IsTimeOptimalLinearControl A B U z₀ tStar uStar =
      (IsMeasurableControlOnIci U uStar ∧ 0 ≤ tStar ∧
        linearVariationOfConstants A (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0 ∧
        ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ → l → ℝ, IsMeasurableControlOnIci U u →
          linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t) := by rfl

/-- Equational characterization of `PaperLib.Matrix.IsTimeOptimalLinearControl`. -/
@[grind =]
theorem isTimeOptimalLinearControl_iff {A : Matrix d d ℝ} {B : Matrix d l ℝ} {U : Set (l → ℝ)}
    {z₀ : d → ℝ} {tStar : ℝ} {uStar : ℝ → l → ℝ} :
    IsTimeOptimalLinearControl A B U z₀ tStar uStar ↔
      IsMeasurableControlOnIci U uStar ∧ 0 ≤ tStar ∧
        linearVariationOfConstants A (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0 ∧
        ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ → l → ℝ, IsMeasurableControlOnIci U u →
          linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t := by rfl

/-- `IsLeast` characterization of the optimal time for
`PaperLib.Matrix.IsTimeOptimalLinearControl`. -/
theorem IsTimeOptimalLinearControl.isLeast {A : Matrix d d ℝ} {B : Matrix d l ℝ} {U : Set (l → ℝ)}
    {z₀ : d → ℝ} {tStar : ℝ} {uStar : ℝ → l → ℝ}
    (hopt : IsTimeOptimalLinearControl A B U z₀ tStar uStar) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∃ u : ℝ → l → ℝ, IsMeasurableControlOnIci U u ∧
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0} tStar :=
  ⟨⟨hopt.2.1, uStar, hopt.1, hopt.2.2.1⟩, fun _ ⟨ht, u, hu, heq⟩ ↦ hopt.2.2.2 _ ht u hu heq⟩

private lemma norm_integral_exp_sub_mulVec_le (A : Matrix d d ℝ) (B : Matrix d l ℝ)
    {U : Set (l → ℝ)} (hU : Bornology.IsBounded U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {a b : ℝ} {u : ℝ → l → ℝ}, 0 ≤ a → a ≤ b → b - a ≤ 1 →
      IsMeasurableControlOnIci U u →
      ‖∫ s in a..b, NormedSpace.exp ((b - s) • A) *ᵥ (B *ᵥ u s)‖ ≤ M * (b - a) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hU
  let R : ℝ := max R₀ 0
  let M : ℝ → Matrix d l ℝ := fun r ↦ NormedSpace.exp (r • A) * B
  have hM_cont : Continuous M := continuous_matrix_mul_const (continuous_exp_smul_toc A) B
  let Mpi : ℝ → (d → l → ℝ) := fun r i j ↦ M r i j
  have hMpi_cont : Continuous Mpi := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hM_cont)
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hMpi_cont.continuousOn
  let K : ℝ := (Fintype.card l : ℝ) * max C₀ 0 * R
  refine ⟨K, by positivity, fun {a b u} ha hab hba hu ↦ ?_⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_
    (intervalIntegrable_const (c := K))).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  exact Filter.Eventually.of_forall fun s hs ↦ by
    have hbs : b - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    rw [mulVec_mulVec, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    have hC₀_le : ∀ j : l, |M (b - s) i j| ≤ max C₀ 0 := fun j ↦
      (Real.norm_eq_abs _ ▸ (((norm_le_pi_norm (Mpi (b - s) i) j).trans
        (norm_le_pi_norm (Mpi (b - s)) i)).trans (hC₀ _ hbs))).trans (le_max_left C₀ 0)
    have hu_le : ∀ j : l, |u s j| ≤ R := fun j ↦
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (u s) j).trans
        ((hR₀ _ (hu.2 s (ha.trans hs.1.le))).trans (le_max_left R₀ 0))
    calc |∑ j : l, M (b - s) i j * u s j|
      _ ≤ ∑ j : l, |M (b - s) i j * u s j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : l, |M (b - s) i j| * |u s j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ _j : l, max C₀ 0 * R := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hC₀_le j) (hu_le j) (abs_nonneg _) (le_max_right C₀ 0)
      _ = K := by simp [K, mul_assoc]

private lemma intervalIntegral_exp_neg_mulVec_apply_eq_sum (A : Matrix d d ℝ) (B : Matrix d l ℝ)
    (e : l ≃ Fin (Fintype.card l)) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    {u : ℝ → l → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)))
    (hu_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), ‖u s‖ ≤ R) (i : d) :
    (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) i =
      ∑ k : Fin (Fintype.card l),
        ∫ s in (0 : ℝ)..T, u s (e.symm k) * (NormedSpace.exp ((-s) • A) * B) i (e.symm k) := by
  let L : (l → ℝ) →L[ℝ] (d → ℝ) := B.mulVecLin.toContinuousLinearMap
  have hu_int : IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := ‖L‖ * R)).mono'
      (L.continuous.comp_aestronglyMeasurable
        (hu_meas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))) ?_
    filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hu_bdd]
      with s hs
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg L))
  have hint_exp : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) volume 0 T := by
    simpa [zero_sub] using intervalIntegrable_exp_sub_mulVec A 0 hu_int
  let proj : (d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hproj := proj.intervalIntegral_comp_comm hint_exp
  change proj (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) = _; rw [← hproj]
  let ψ : Fin (Fintype.card l) → ℝ → ℝ := fun k s ↦
    (NormedSpace.exp ((-s) • A) * B) i (e.symm k)
  have hψ_cont : ∀ k, Continuous (ψ k) := fun k ↦
    (continuous_apply (e.symm k)).comp ((continuous_apply i).comp
      (continuous_matrix_mul_const ((continuous_exp_smul_toc A).comp continuous_neg) B))
  have hpt : (fun s ↦ proj (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s))) =
      fun s ↦ ∑ k : Fin (Fintype.card l), u s (e.symm k) * ψ k s := by
    ext s; change (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) i = _
    rw [mulVec_mulVec, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [ψ, mul_comm]
  rw [hpt, intervalIntegral.integral_finsetSum]; intro k _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  obtain ⟨Cψ, hCψ⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    (hψ_cont k).continuousOn
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := R * max Cψ 0)).mono'
    (((continuous_apply (e.symm k)).comp_aestronglyMeasurable
      (hu_meas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))).mul
        (hψ_cont k).aestronglyMeasurable) ?_
  filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hu_bdd,
    ae_restrict_mem measurableSet_Ioc] with s hus hs
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (u s) (e.symm k)).trans hus)
    ((Real.norm_eq_abs _ ▸ hCψ s (Set.Ioc_subset_Icc_self hs)).trans (le_max_left Cψ 0))
    (abs_nonneg _) hR

private lemma exists_weak_limit_control_on_Icc (A : Matrix d d ℝ) (B : Matrix d l ℝ)
    {U : Set (l → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {tStar : ℝ} (htStar_pos : 0 < tStar) {uSeq : ℕ → ℝ → l → ℝ}
    (huSeq_ctrl : ∀ n, IsMeasurableControlOnIci U (uSeq n)) :
    ∃ (φ : ℕ → ℕ) (uStar : ℝ → l → ℝ), StrictMono φ ∧ IsMeasurableControlOnIci U uStar ∧
      Tendsto (fun r ↦ ∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uSeq (φ r) s))
        atTop (𝓝 (∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s))) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hU_comp.isBounded
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  let e : l ≃ Fin (Fintype.card l) := Fintype.equivFin l
  let Φ : (l → ℝ) ≃L[ℝ] (Fin (Fintype.card l) → ℝ) :=
    { toFun := fun v k ↦ v (e.symm k), invFun := fun w j ↦ w (e j)
      left_inv := fun v ↦ by ext j; simp, right_inv := fun w ↦ by ext k; simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
      continuous_invFun := continuous_pi fun _ ↦ continuous_apply _ }
  obtain ⟨φ, uFinLim, hφ_mono, huFinLim_meas, huFinLim_mem, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex htStar_pos.le (hU_comp.image Φ.continuous)
      (hU_conv.linear_image Φ.toLinearMap)
      (fun n ↦ Φ.continuous.comp_aestronglyMeasurable
        ((huSeq_ctrl n).aestronglyMeasurable_Icc tStar))
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact ⟨uSeq n s, (huSeq_ctrl n).2 s hs.1, rfl⟩)
  let uRawLim : ℝ → l → ℝ := fun s ↦ Φ.symm (uFinLim s)
  have huRawLim_meas : AEStronglyMeasurable uRawLim (volume.restrict (Set.Icc 0 tStar)) :=
    Φ.symm.continuous.comp_aestronglyMeasurable huFinLim_meas
  have huRawLim_mem : ∀ᵐ s ∂volume.restrict (Set.Icc 0 tStar), uRawLim s ∈ U := by
    filter_upwards [huFinLim_mem] with s ⟨v, hvU, hv_eq⟩; simpa [uRawLim, ← hv_eq] using hvU
  let uMeas : ℝ → l → ℝ := huRawLim_meas.mk uRawLim
  let P : Set ℝ := Set.Icc 0 tStar ∩ uMeas ⁻¹' U
  have hP_meas : MeasurableSet P :=
    measurableSet_Icc.inter (huRawLim_meas.measurable_mk hU_comp.isClosed.measurableSet)
  let uStar : ℝ → l → ℝ := fun s ↦ if s ∈ P then uMeas s else u₀
  have huStar_meas : Measurable uStar :=
    Measurable.ite hP_meas (show Measurable uMeas from huRawLim_meas.measurable_mk) measurable_const
  have huStar_ctrl : IsMeasurableControlOnIci U uStar :=
    ⟨fun j ↦ ((measurable_pi_iff.mp huStar_meas) j).comp measurable_subtype_coe, fun s _ ↦ by
      by_cases hsP : s ∈ P
      · simp only [uStar, hsP, ↓reduceIte]; exact hsP.2
      · simp only [uStar, hsP, ↓reduceIte]; exact hu₀⟩
  have huStar_ae : uStar =ᵐ[volume.restrict (Set.Icc 0 tStar)] uRawLim := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, huRawLim_meas.ae_eq_mk,
      huRawLim_mem] with s hs_icc hmk hmem
    have hmk' : uRawLim s = uMeas s := hmk
    have hmem_meas : uMeas s ∈ U := by rw [← hmk']; exact hmem
    have hsP : s ∈ P := ⟨hs_icc, hmem_meas⟩
    simp only [uStar, hsP, ↓reduceIte, hmk']
  refine ⟨φ, uStar, hφ_mono, huStar_ctrl, ?_⟩
  have hint_eq_uStar : (∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s)) =
      ∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uRawLim s) := by
    rw [intervalIntegral.integral_of_le htStar_pos.le,
      intervalIntegral.integral_of_le htStar_pos.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hae_ioc := ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) huStar_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_ioc] with s hs hs_ioc
    rw [hs hs_ioc]
  rw [hint_eq_uStar, tendsto_pi_nhds]; intro i
  let ψ : Fin (Fintype.card l) → ℝ → ℝ := fun k s ↦ (NormedSpace.exp ((-s) • A) * B) i (e.symm k)
  have hψ_int : ∀ k, IntegrableOn (ψ k) (Set.Icc 0 tStar) := fun k ↦
    ((continuous_apply (e.symm k)).comp ((continuous_apply i).comp
      (continuous_matrix_mul_const ((continuous_exp_smul_toc A).comp continuous_neg)
        B))).integrableOn_Icc
  have hL : ∀ r, (∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uSeq (φ r) s)) i =
      ∑ k : Fin (Fintype.card l), ∫ s in (0 : ℝ)..tStar, Φ (uSeq (φ r) s) k * ψ k s := fun r ↦
    intervalIntegral_exp_neg_mulVec_apply_eq_sum A B e htStar_pos.le hR_nn
      ((huSeq_ctrl (φ r)).aestronglyMeasurable_Icc tStar) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (hR₀ _ ((huSeq_ctrl (φ r)).2 s hs.1)).trans (le_max_left R₀ 0)) i
  have hR_lim : (∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uRawLim s)) i =
      ∑ k : Fin (Fintype.card l), ∫ s in (0 : ℝ)..tStar, uFinLim s k * ψ k s := by
    have heq := intervalIntegral_exp_neg_mulVec_apply_eq_sum A B e htStar_pos.le hR_nn
      huRawLim_meas (huRawLim_mem.mono fun s hs ↦ (hR₀ _ hs).trans (le_max_left _ _)) i
    refine heq.trans (Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr fun s _ ↦ ?_)
    have hcoord : uRawLim s (e.symm k) = uFinLim s k := by
      change (uFinLim s) (e (e.symm k)) = uFinLim s k; rw [Equiv.apply_symm_apply]
    rw [hcoord]
  simp_rw [hL, hR_lim]
  exact tendsto_finsetSum Finset.univ fun k _ ↦ hweak k (ψ k) (hψ_int k)

private lemma exists_timeOptimal_case_zero {A : Matrix d d ℝ} {B : Matrix d l ℝ}
    {U : Set (l → ℝ)} (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U) {z₀ : d → ℝ}
    {tSeq : ℕ → ℝ} {uSeq : ℕ → ℝ → l → ℝ} (htSeq_nn : ∀ n, 0 ≤ tSeq n)
    (ht0 : Tendsto tSeq atTop (𝓝 0)) (huSeq_ctrl : ∀ n, IsMeasurableControlOnIci U (uSeq n))
    (huSeq_eq : ∀ n, linearVariationOfConstants A (fun s ↦ B *ᵥ uSeq n s) 0 z₀ (tSeq n) = 0) :
    ∃ uStar : ℝ → l → ℝ, IsMeasurableControlOnIci U uStar ∧
      linearVariationOfConstants A (fun s ↦ B *ᵥ uStar s) 0 z₀ 0 = 0 := by
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨M_tail, _, htail_bound⟩ := norm_integral_exp_sub_mulVec_le A B hU_bdd
  have hhom : Tendsto (fun n ↦ NormedSpace.exp (tSeq n • A) *ᵥ z₀) atTop (𝓝 z₀) := by
    simpa [Function.comp_def] using
      (((continuous_exp_smul_toc A).matrix_mulVec continuous_const).tendsto 0).comp ht0
  have hint : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..tSeq n, NormedSpace.exp ((tSeq n - s) • A) *ᵥ (B *ᵥ uSeq n s))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using ht0.const_mul M_tail)
    filter_upwards [ht0.eventually (ge_mem_nhds zero_lt_one)] with n hn
    simpa only [sub_zero] using htail_bound le_rfl (htSeq_nn n) (by linarith) (huSeq_ctrl n)
  have hz0 : z₀ = 0 := by
    have hsum := hhom.add hint; rw [add_zero] at hsum
    exact tendsto_nhds_unique (hsum.congr fun n ↦ by
      have heq := huSeq_eq n; rwa [linearVariationOfConstants_def, sub_zero] at heq)
      tendsto_const_nhds
  exact ⟨fun _ ↦ u₀, isMeasurableControlOnIci_const hu₀,
    by simp [linearVariationOfConstants_self, hz0]⟩

private lemma exists_timeOptimal_case_pos {A : Matrix d d ℝ} {B : Matrix d l ℝ}
    {U : Set (l → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {z₀ : d → ℝ} {tStar : ℝ} (htStar_pos : 0 < tStar) {tSeq : ℕ → ℝ}
    (htSeq_le : ∀ n, tStar ≤ tSeq n) (htSeq_tend : Tendsto tSeq atTop (𝓝 tStar))
    {uSeq : ℕ → ℝ → l → ℝ} (huSeq_ctrl : ∀ n, IsMeasurableControlOnIci U (uSeq n))
    (huSeq_eq : ∀ n, linearVariationOfConstants A (fun s ↦ B *ᵥ uSeq n s) 0 z₀ (tSeq n) = 0) :
    ∃ uStar : ℝ → l → ℝ, IsMeasurableControlOnIci U uStar ∧
      linearVariationOfConstants A (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0 := by
  obtain ⟨φ, uStar, hφ_mono, huStar_ctrl, hweak_vec⟩ :=
    exists_weak_limit_control_on_Icc A B hU_ne hU_comp hU_conv htStar_pos huSeq_ctrl
  obtain ⟨M_tail, _, htail_bound⟩ := norm_integral_exp_sub_mulVec_le A B hU_comp.isBounded
  have hsplit_eq : ∀ n,
      linearVariationOfConstants A (fun s ↦ B *ᵥ uSeq n s) 0 z₀ (tSeq n) =
        NormedSpace.exp (tSeq n • A) *ᵥ z₀ +
          NormedSpace.exp (tSeq n • A) *ᵥ
            (∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uSeq n s)) +
          ∫ s in tStar..tSeq n, NormedSpace.exp ((tSeq n - s) • A) *ᵥ (B *ᵥ uSeq n s) := fun n ↦ by
    have htn_nn : 0 ≤ tSeq n := htStar_pos.le.trans (htSeq_le n)
    have hint_n := (huSeq_ctrl n).intervalIntegrable_mulVec B hU_comp.isBounded htn_nn
    have hint_1 := hint_n.mono_set (by
      rw [Set.uIcc_of_le htStar_pos.le, Set.uIcc_of_le htn_nn]
      exact Set.Icc_subset_Icc_right (htSeq_le n))
    have hint_2 := hint_n.mono_set (by
      rw [Set.uIcc_of_le (htSeq_le n), Set.uIcc_of_le htn_nn]
      exact Set.Icc_subset_Icc_left htStar_pos.le)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_sub_mulVec A (tSeq n) hint_1)
      (intervalIntegrable_exp_sub_mulVec A (tSeq n) hint_2)).symm
    have hL : (∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((tSeq n - s) • A) *ᵥ (B *ᵥ uSeq n s)) =
        NormedSpace.exp (tSeq n • A) *ᵥ
          ∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uSeq n s) := by
      simpa [zero_add, zero_sub] using
        (exp_smul_mulVec_intervalIntegral A 0 (tSeq n) hint_1).symm
    rw [linearVariationOfConstants_def, sub_zero, hsplit, hL, add_assoc]
  have ht_sub : Tendsto (fun r ↦ tSeq (φ r)) atTop (𝓝 tStar) :=
    htSeq_tend.comp hφ_mono.tendsto_atTop
  have htail_sub : Tendsto
      (fun r ↦ ∫ s in tStar..tSeq (φ r),
        NormedSpace.exp ((tSeq (φ r) - s) • A) *ᵥ (B *ᵥ uSeq (φ r) s)) atTop (𝓝 0) := by
    have hdiff0 : Tendsto (fun r ↦ M_tail * (tSeq (φ r) - tStar)) atTop (𝓝 0) := by
      simpa [sub_self, mul_zero] using
        (ht_sub.sub (tendsto_const_nhds (x := tStar))).const_mul M_tail
    refine squeeze_zero_norm' ?_ hdiff0
    filter_upwards [ht_sub.eventually (ge_mem_nhds (lt_add_one tStar))] with r hr
    exact htail_bound htStar_pos.le (htSeq_le (φ r)) (by linarith) (huSeq_ctrl (φ r))
  have hexp_sub : Tendsto (fun r ↦ NormedSpace.exp (tSeq (φ r) • A)) atTop
      (𝓝 (NormedSpace.exp (tStar • A))) :=
    ((continuous_exp_smul_toc A).tendsto tStar).comp ht_sub
  have hterm1 : Tendsto (fun r ↦ NormedSpace.exp (tSeq (φ r) • A) *ᵥ z₀) atTop
      (𝓝 (NormedSpace.exp (tStar • A) *ᵥ z₀)) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hexp_sub
  have hterm2 : Tendsto
      (fun r ↦ NormedSpace.exp (tSeq (φ r) • A) *ᵥ
        ∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uSeq (φ r) s))
      atTop (𝓝 (NormedSpace.exp (tStar • A) *ᵥ
        ∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s))) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp
      (hexp_sub.prodMk_nhds hweak_vec)
  have hzero_lim : NormedSpace.exp (tStar • A) *ᵥ z₀ +
      NormedSpace.exp (tStar • A) *ᵥ
        ∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s) = 0 := by
    have htotal := (hterm1.add hterm2).add htail_sub; rw [add_zero] at htotal
    exact tendsto_nhds_unique (htotal.congr fun r ↦ by rw [← hsplit_eq (φ r), huSeq_eq (φ r)])
      tendsto_const_nhds
  have hcomm_star : NormedSpace.exp (tStar • A) *ᵥ
      ∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s) =
      ∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((tStar - s) • A) *ᵥ (B *ᵥ uStar s) := by
    simpa [zero_add, zero_sub] using exp_smul_mulVec_intervalIntegral A 0 tStar
      (huStar_ctrl.intervalIntegrable_mulVec B hU_comp.isBounded htStar_pos.le)
  refine ⟨uStar, huStar_ctrl, ?_⟩
  rw [linearVariationOfConstants_def, sub_zero, ← hcomm_star]
  exact hzero_lim

/-- **Filippov–Evans existence of time-optimal controls** for linear systems: when `U ⊆ l → ℝ` is
nonempty, compact, and convex, a time-optimal control steering `z₀` to `0` exists if and only if
some admissible control steers `z₀` to `0` in finite nonnegative time. -/
theorem exists_isLeast_timeOptimal_linearVariationOfConstants (A : Matrix d d ℝ) (B : Matrix d l ℝ)
    {U : Set (l → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (z₀ : d → ℝ) :
    (∃ (tStar : ℝ) (uStar : ℝ → l → ℝ), IsTimeOptimalLinearControl A B U z₀ tStar uStar) ↔
      ∃ (t : ℝ) (u : ℝ → l → ℝ), 0 ≤ t ∧ IsMeasurableControlOnIci U u ∧
        linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 := by
  refine ⟨fun ⟨tStar, uStar, hopt⟩ ↦ ⟨tStar, uStar, hopt.2.1, hopt.1, hopt.2.2.1⟩, ?_⟩
  intro hreach
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ u : ℝ → l → ℝ, IsMeasurableControlOnIci U u ∧
    linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0}
  have hS_ne : S.Nonempty := by rcases hreach with ⟨t, u, ht, hu, heq⟩; exact ⟨t, ht, u, hu, heq⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  let tStar : ℝ := sInf S
  have htStar_nn : 0 ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1
  obtain ⟨tSeq, _, htSeq_tend, htSeq_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  choose uSeq huSeq_ctrl huSeq_eq using fun n ↦ (htSeq_mem n).2
  rcases htStar_nn.eq_or_lt with htStar_zero | htStar_pos
  · obtain ⟨uStar, huStar_ctrl, huStar_eq⟩ := exists_timeOptimal_case_zero hU_ne
      hU_comp.isBounded (fun n ↦ (htSeq_mem n).1) (htStar_zero ▸ htSeq_tend) huSeq_ctrl huSeq_eq
    exact ⟨0, uStar, huStar_ctrl, le_rfl, huStar_eq,
      fun t ht u hu heq ↦ htStar_zero ▸ csInf_le hS_bdd ⟨ht, u, hu, heq⟩⟩
  · obtain ⟨uStar, huStar_ctrl, huStar_eq⟩ := exists_timeOptimal_case_pos hU_ne hU_comp hU_conv
      htStar_pos (fun n ↦ csInf_le hS_bdd (htSeq_mem n)) htSeq_tend huSeq_ctrl huSeq_eq
    exact ⟨tStar, uStar, huStar_ctrl, htStar_pos.le, huStar_eq,
      fun t ht u hu heq ↦ csInf_le hS_bdd ⟨ht, u, hu, heq⟩⟩

/-- Combining bounded null-controllability with Filippov–Evans existence: every Hurwitz
controllable linear system with positive box bounds admits a time-optimal control from any
initial state `z₀`. -/
theorem exists_isLeast_timeOptimal_linearVariationOfConstants_of_hurwitz {A : Matrix d d ℝ}
    {B : Matrix d l ℝ} (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B) {b : l → ℝ}
    (hb : ∀ i : l, 0 < b i) (z₀ : d → ℝ) :
    ∃ (tStar : ℝ) (uStar : ℝ → l → ℝ),
      IsTimeOptimalLinearControl A B (boxControlConstraint b) z₀ tStar uStar :=
  (exists_isLeast_timeOptimal_linearVariationOfConstants A B
    (nonempty_boxControlConstraint fun i ↦ (hb i).le) (isCompact_boxControlConstraint b)
    (convex_boxControlConstraint b) z₀).mpr <|
      IsHurwitzStable.exists_boxControl_linearVariationOfConstants_eq_zero hA hctrl hb z₀

end TimeOptimalExistence

end PaperLib.Matrix

/-! ### 4. Explicit 1D Scalar Closed-Form Time-Optimal Control and Witnesses -/

namespace PaperLib.Real

open _root_.Real

/-- Explicit minimum steering time $T = \lambda^{-1} \log(1 + \lambda a^{-1} |c|)$ for the
damped scalar system $\dot{z}(t) + \lambda z(t) = \alpha(t)$ with $|\alpha(t)| \le a$ and
$z(0) = c$. -/
noncomputable def scalarDampedOptimalTime (lam a c : ℝ) : ℝ :=
  lam⁻¹ * Real.log (1 + lam / a * |c|)

/-- Definitional unfolding of `PaperLib.Real.scalarDampedOptimalTime`. -/
theorem scalarDampedOptimalTime_def (lam a c : ℝ) :
    scalarDampedOptimalTime lam a c = lam⁻¹ * Real.log (1 + lam / a * |c|) := by rfl

/-- Explicit bang-zero optimal control for the damped scalar system $\dot{z} + \lambda z = \alpha$
with $|\alpha| \le a$ and $z(0) = c$. -/
noncomputable def scalarDampedOptimalControl (lam a c t : ℝ) : ℝ :=
  if t ∈ Set.Icc 0 (scalarDampedOptimalTime lam a c) then
    (if c < 0 then a else if 0 < c then -a else 0)
  else 0

/-- Definitional unfolding of `PaperLib.Real.scalarDampedOptimalControl`. -/
theorem scalarDampedOptimalControl_def (lam a c t : ℝ) :
    scalarDampedOptimalControl lam a c t =
      if t ∈ Set.Icc 0 (scalarDampedOptimalTime lam a c) then
        (if c < 0 then a else if 0 < c then -a else 0)
      else 0 := by rfl

/-- Nonnegativity of `PaperLib.Real.scalarDampedOptimalTime` for `0 < lam` and `0 < a`. -/
theorem scalarDampedOptimalTime_nonneg {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (c : ℝ) :
    0 ≤ scalarDampedOptimalTime lam a c :=
  mul_nonneg (inv_nonneg.mpr hlam.le)
    (Real.log_nonneg (by linarith [show 0 ≤ lam / a * |c| by positivity]))

/-- `PaperLib.Real.scalarDampedOptimalControl lam a c` is Borel measurable on `[0, ∞)`. -/
theorem measurable_domRestrict_scalarDampedOptimalControl (lam a c : ℝ) :
    Measurable ((Set.Ici (0 : ℝ)).domRestrict (scalarDampedOptimalControl lam a c)) :=
  (Measurable.ite measurableSet_Icc measurable_const measurable_const).comp measurable_subtype_coe

/-- `PaperLib.Real.scalarDampedOptimalControl lam a c t ∈ [-a, a]` whenever `0 ≤ a`. -/
theorem scalarDampedOptimalControl_mem_Icc {lam a : ℝ} (ha : 0 ≤ a) (c t : ℝ) :
    scalarDampedOptimalControl lam a c t ∈ Set.Icc (-a) a := by
  rw [scalarDampedOptimalControl_def]; split_ifs <;> simp [Set.mem_Icc, ha, neg_le_self ha]

private lemma intervalIntegrable_exp_mul_scalar {α : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hmeas : Measurable ((Set.Ici (0 : ℝ)).domRestrict α))
    (hmem : ∀ s : ℝ, 0 ≤ s → α s ∈ Set.Icc (-a) a) (c_exp : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp (c_exp * s) * α s) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  let αExt : ℝ → ℝ := fun s ↦ if 0 ≤ s then α s else 0
  have hαExt_m : Measurable αExt :=
    measurable_of_restrict_of_restrict_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici
      (by
        have h1 : (Set.Ici (0 : ℝ)).domRestrict αExt = (Set.Ici (0 : ℝ)).domRestrict α := by
          ext ⟨s, hs⟩; simp [αExt, Set.mem_Ici.mp hs]
        exact h1 ▸ hmeas)
      (by
        have h0 : (Set.Ici (0 : ℝ))ᶜ.domRestrict αExt = 0 := by
          ext ⟨s, hs⟩; simp [αExt, show ¬ (0 : ℝ) ≤ s by simpa using hs]
        exact h0 ▸ measurable_const)
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  have hα_ae : AEStronglyMeasurable α (volume.restrict (Set.Ioc 0 t)) :=
    (hαExt_m.stronglyMeasurable.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hsub le_rfl)).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; simp [αExt, hs.1.le])
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := Real.exp (max (c_exp * t) 0) * max a 0)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hα_ae) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hexp_le : Real.exp (c_exp * s) ≤ Real.exp (max (c_exp * t) 0) := by
    refine Real.exp_le_exp.mpr ?_
    by_cases hc : 0 ≤ c_exp
    · exact (mul_le_mul_of_nonneg_left hs.2 hc).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hs.1.le).trans (le_max_right _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hexp_le ((abs_le.mpr (hmem s hs.1.le)).trans (le_max_left a 0))
    (abs_nonneg _) (Real.exp_pos _).le

private lemma integral_exp_mul_eq {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (lam * s)) = lam⁻¹ * (Real.exp (lam * t) - 1) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ lam⁻¹ * Real.exp (lam * r)) (Real.exp (lam * s)) s := fun s _ ↦ by
    refine (((Real.hasDerivAt_exp (lam * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul lam)).const_mul lam⁻¹).congr_deriv ?_
    field_simp [hlam.ne']
  simpa [mul_zero, Real.exp_zero, mul_sub, mul_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)

private lemma scalarDamped_ae_eq_neg_of_pos {lam a c : ℝ} (ha : 0 < a)
    {α : ℝ → ℝ} (hT_nn : 0 ≤ scalarDampedOptimalTime lam a c)
    (hα_mem : ∀ s : ℝ, 0 ≤ s → α s ∈ Set.Icc (-a) a)
    (hint_α : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * α s) volume 0
      (scalarDampedOptimalTime lam a c))
    (hint_exp : (∫ s in (0 : ℝ)..scalarDampedOptimalTime lam a c, Real.exp (lam * s)) = c / a)
    (hc_eq : c = -∫ s in (0 : ℝ)..scalarDampedOptimalTime lam a c, Real.exp (lam * s) * α s) :
    α =ᵐ[volume.restrict (Set.Ioc 0 (scalarDampedOptimalTime lam a c))] fun _ ↦ -a := by
  set T := scalarDampedOptimalTime lam a c
  have hint_a : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * a) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 T
  have hpos_int : (∫ s in (0 : ℝ)..T, Real.exp (lam * s) * (a + α s)) = 0 := by
    have hadd : (fun s ↦ Real.exp (lam * s) * (a + α s)) =
        fun s ↦ Real.exp (lam * s) * a + Real.exp (lam * s) * α s := by ext s; ring
    rw [hadd, intervalIntegral.integral_add hint_a hint_α, intervalIntegral.integral_mul_const,
      hint_exp, div_mul_cancel₀ _ ha.ne', hc_eq, neg_add_cancel]
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] (fun s ↦ Real.exp (lam * s) * (a + α s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (Real.exp_pos _).le (by linarith [(hα_mem s hs.1.le).1])
  have hae_zero := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT_nn hae_nn
    (by simpa [mul_add] using hint_a.add hint_α)).mp hpos_int
  filter_upwards [hae_zero] with s hs_eq
  linarith [(mul_eq_zero.mp hs_eq).resolve_left (Real.exp_pos _).ne']

private lemma scalarDamped_reach_zero {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (c : ℝ) :
    let T := scalarDampedOptimalTime lam a c
    let αStar := scalarDampedOptimalControl lam a c
    Real.exp (-lam * T) * c + ∫ s in (0 : ℝ)..T, Real.exp (-lam * (T - s)) * αStar s = 0 := by
  intro T αStar
  have hT_nn : 0 ≤ T := scalarDampedOptimalTime_nonneg hlam ha c
  have harg_pos : 0 < 1 + lam / a * |c| := by positivity
  have hexp_T : Real.exp (lam * T) = 1 + lam / a * |c| := by
    have hmul : lam * T = Real.log (1 + lam / a * |c|) := by
      dsimp [T, scalarDampedOptimalTime]; field_simp [hlam.ne']
    rw [hmul, Real.exp_log harg_pos]
  let σ : ℝ := if c < 0 then a else if 0 < c then -a else 0
  have hcongr : (∫ s in (0 : ℝ)..T, Real.exp (-lam * (T - s)) * αStar s) =
      Real.exp (-lam * T) * (σ * ∫ s in (0 : ℝ)..T, Real.exp (lam * s)) := by
    have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) T,
        Real.exp (-lam * (T - s)) * αStar s = Real.exp (-lam * T) * (σ * Real.exp (lam * s)) := by
      intro s hs; rw [Set.uIcc_of_le hT_nn] at hs; dsimp only [T] at hs
      have hα : αStar s = σ := by simp [αStar, scalarDampedOptimalControl_def, hs, σ]
      rw [hα, show -lam * (T - s) = -lam * T + lam * s by ring, Real.exp_add]; ring
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hcongr, integral_exp_mul_eq hlam T, show -lam * T = -(lam * T) by ring, Real.exp_neg,
    hexp_T]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [show σ = a by simp [σ, hc], abs_of_neg hc]; field_simp [hlam.ne', ha.ne', harg_pos.ne']
    ring
  · simp [σ]
  · rw [show σ = -a by simp [σ, hc, hc.not_gt], abs_of_pos hc]
    field_simp [hlam.ne', ha.ne', harg_pos.ne']; ring

/-- **Closed-form time-optimal control for the 1D damped linear ODE**: for `0 < lam`, `0 < a`,
and `c : ℝ`, `T = PaperLib.Real.scalarDampedOptimalTime lam a c` and
`α* = PaperLib.Real.scalarDampedOptimalControl lam a c` uniquely minimize the time to reach `0`
among all measurable `[-a, a]`-valued controls on `[0, ∞)`, and any optimal control agrees with
`α*` almost everywhere on `(0, T]`. -/
theorem isLeast_scalarDampedTimeOptimal {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (c : ℝ) :
    let T := scalarDampedOptimalTime lam a c
    let αStar := scalarDampedOptimalControl lam a c
    0 ≤ T ∧
    Measurable ((Set.Ici (0 : ℝ)).domRestrict αStar) ∧
    (∀ t : ℝ, 0 ≤ t → αStar t ∈ Set.Icc (-a) a) ∧
    (Real.exp (-lam * T) * c + ∫ s in (0 : ℝ)..T, Real.exp (-lam * (T - s)) * αStar s = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ α : ℝ → ℝ,
      Measurable ((Set.Ici (0 : ℝ)).domRestrict α) →
      (∀ s : ℝ, 0 ≤ s → α s ∈ Set.Icc (-a) a) →
      Real.exp (-lam * t) * c + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * α s = 0 →
      T ≤ t ∧ (t = T → α =ᵐ[volume.restrict (Set.Ioc 0 T)] αStar)) := by
  intro T αStar
  have hT_nn : 0 ≤ T := scalarDampedOptimalTime_nonneg hlam ha c
  have harg_pos : 0 < 1 + lam / a * |c| := by positivity
  have hexp_T : Real.exp (lam * T) = 1 + lam / a * |c| := by
    have hmul : lam * T = Real.log (1 + lam / a * |c|) := by
      dsimp [T, scalarDampedOptimalTime]; field_simp [hlam.ne']
    rw [hmul, Real.exp_log harg_pos]
  refine ⟨hT_nn, measurable_domRestrict_scalarDampedOptimalControl lam a c,
    fun t _ ↦ scalarDampedOptimalControl_mem_Icc ha.le c t,
    scalarDamped_reach_zero hlam ha c, ?_⟩
  intro t ht α hα_m hα_mem hα_eq
  have hint_α := intervalIntegrable_exp_mul_scalar ht hα_m hα_mem lam
  have hc_eq : c = -∫ s in (0 : ℝ)..t, Real.exp (lam * s) * α s := by
    have hmul := congrArg (Real.exp (lam * t) * ·) hα_eq
    rw [mul_zero, mul_add, ← mul_assoc, ← Real.exp_add, show lam * t + -lam * t = 0 by ring,
      Real.exp_zero, one_mul, ← intervalIntegral.integral_const_mul] at hmul
    have hpt : (fun s ↦ Real.exp (lam * t) * (Real.exp (-lam * (t - s)) * α s)) =
        fun s ↦ Real.exp (lam * s) * α s := by
      ext s; rw [← mul_assoc, ← Real.exp_add, show lam * t + -lam * (t - s) = lam * s by ring]
    rw [hpt] at hmul; linarith
  have hc_abs : |c| ≤ a * lam⁻¹ * (Real.exp (lam * t) - 1) := by
    rw [hc_eq, abs_neg]
    have hint_bound : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * a) volume 0 t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id) |>.mul
        continuous_const).intervalIntegrable 0 t
    have h1 : |∫ s in (0 : ℝ)..t, Real.exp (lam * s) * α s| ≤
        ∫ s in (0 : ℝ)..t, |Real.exp (lam * s) * α s| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun s ↦ Real.exp (lam * s) * α s) (μ := volume) ht)
    have h2 : (∫ s in (0 : ℝ)..t, |Real.exp (lam * s) * α s|) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * a := by
      refine intervalIntegral.integral_mono_on ht hint_α.norm hint_bound fun s hs ↦ ?_
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr (hα_mem s hs.1)) (Real.exp_pos _).le
    have h3 : (∫ s in (0 : ℝ)..t, Real.exp (lam * s) * a) =
        a * lam⁻¹ * (Real.exp (lam * t) - 1) := by
      rw [intervalIntegral.integral_mul_const, integral_exp_mul_eq hlam t]; ring
    exact (h1.trans h2).trans_eq h3
  have hexp_le : 1 + lam / a * |c| ≤ Real.exp (lam * t) := by
    have hdiv := mul_le_mul_of_nonneg_left hc_abs (by positivity : 0 ≤ lam / a)
    have hrhs : lam / a * (a * lam⁻¹ * (Real.exp (lam * t) - 1)) = Real.exp (lam * t) - 1 := by
      field_simp [hlam.ne', ha.ne']
    linarith
  have hT_le : T ≤ t := by
    have hlog := Real.log_le_log harg_pos hexp_le; rw [Real.log_exp] at hlog
    calc T = lam⁻¹ * Real.log (1 + lam / a * |c|) := rfl
      _ ≤ lam⁻¹ * (lam * t) := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlam.le)
      _ = t := by field_simp [hlam.ne']
  refine ⟨hT_le, ?_⟩; rintro rfl
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hT_neg : scalarDampedOptimalTime lam a (-c) = T := by
      simp [T, scalarDampedOptimalTime, abs_neg]
    have hint_id : (∫ s in (0 : ℝ)..scalarDampedOptimalTime lam a (-c), Real.exp (lam * s)) =
        (-c) / a := by
      rw [hT_neg, integral_exp_mul_eq hlam T, hexp_T, abs_of_neg hc]
      field_simp [hlam.ne', ha.ne']; ring
    have hint_neg : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * (-α s)) volume 0
        (scalarDampedOptimalTime lam a (-c)) := by
      rw [hT_neg]; exact hint_α.neg.congr fun s _ ↦ by simp [mul_neg]
    have hc_neg : -c = -∫ s in (0 : ℝ)..scalarDampedOptimalTime lam a (-c),
        Real.exp (lam * s) * (-α s) := by
      rw [hT_neg]
      have hneg_int : (∫ s in (0 : ℝ)..T, Real.exp (lam * s) * (-α s)) =
          -∫ s in (0 : ℝ)..T, Real.exp (lam * s) * α s := by
        simpa only [mul_neg] using
          (intervalIntegral.integral_neg (f := fun s ↦ Real.exp (lam * s) * α s)
            (a := 0) (b := T) (μ := volume))
      rw [hneg_int, hc_eq]
    have hae := scalarDamped_ae_eq_neg_of_pos ha (hT_neg ▸ hT_nn)
      (fun s hs ↦ ⟨by linarith [(hα_mem s hs).2], by linarith [(hα_mem s hs).1]⟩)
      hint_neg hint_id hc_neg
    rw [hT_neg] at hae
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with s hs_eq hs_ioc
    dsimp only [T] at hs_ioc
    simp [αStar, scalarDampedOptimalControl_def, hs_ioc.1.le, hs_ioc.2, hc,
      show α s = a by linarith]
  · have hT0 : T = 0 := by simp [T, scalarDampedOptimalTime]
    rw [hT0, Set.Ioc_self, Measure.restrict_empty, Filter.EventuallyEq, ae_zero]
    exact Filter.eventually_bot
  · have hint_id : (∫ s in (0 : ℝ)..T, Real.exp (lam * s)) = c / a := by
      rw [integral_exp_mul_eq hlam T, hexp_T, abs_of_pos hc]; field_simp [hlam.ne', ha.ne']; ring
    have hae := scalarDamped_ae_eq_neg_of_pos ha hT_nn hα_mem hint_α hint_id hc_eq
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with s hs_eq hs_ioc
    dsimp only [T] at hs_ioc
    simp [αStar, scalarDampedOptimalControl_def, hs_ioc.1.le, hs_ioc.2, hc, hc.not_gt, hs_eq]

end PaperLib.Real

namespace PaperLib.Matrix

open _root_.Matrix

section ScalarAndWitnesses

private lemma exp_smul_diag_fin_one (c r : ℝ) :
    NormedSpace.exp (r • Matrix.diagonal (fun _ : Fin 1 ↦ c)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (r * c)) := by
  have hsmul : r • Matrix.diagonal (fun _ : Fin 1 ↦ c) =
      Matrix.diagonal (fun _ : Fin 1 ↦ r * c) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hsmul, Matrix.exp_diagonal]; congr 1; ext i; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]

private lemma linearVariationOfConstants_diag_fin_one (c₀ c : ℝ) (t : ℝ)
    (u : ℝ → Fin 1 → ℝ) :
    linearVariationOfConstants (Matrix.diagonal (fun _ : Fin 1 ↦ c₀))
        (fun s ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u s) 0 (fun _ ↦ c) t 0 =
      Real.exp (c₀ * t) * c + ∫ s in (0 : ℝ)..t, Real.exp (c₀ * (t - s)) * u s 0 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ c₀)
  rw [linearVariationOfConstants_def, sub_zero]
  have hhom : (NormedSpace.exp (t • A) *ᵥ (fun _ : Fin 1 ↦ c)) 0 = Real.exp (c₀ * t) * c := by
    rw [exp_smul_diag_fin_one]; simp [mul_comm]
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  by_cases hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u s))
      volume 0 t
  · have hcomm := proj0.intervalIntegral_comp_comm hint
    change (NormedSpace.exp (t • A) *ᵥ (fun _ : Fin 1 ↦ c)) 0 +
        proj0 (∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • A) *ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u s)) = _
    rw [hhom, ← hcomm]; congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (NormedSpace.exp ((t - s) • A) *ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u s)) 0 = _
    rw [one_mulVec, exp_smul_diag_fin_one]; simp [mul_comm]
  · have hnot : ¬ IntervalIntegrable (fun s ↦ Real.exp (c₀ * (t - s)) * u s 0) volume 0 t := by
      intro hint0; apply hint
      let lift0 : ℝ →L[ℝ] (Fin 1 → ℝ) :=
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun _ ↦ (1 : ℝ))
      have heq :
          (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u s)) =
            fun s ↦ lift0 (Real.exp (c₀ * (t - s)) * u s 0) := by
        ext s i; fin_cases i; rw [one_mulVec, exp_smul_diag_fin_one]; simp [lift0, mul_comm]
      rw [heq]; exact ⟨lift0.integrable_comp hint0.1, lift0.integrable_comp hint0.2⟩
    change (NormedSpace.exp (t • A) *ᵥ (fun _ : Fin 1 ↦ c)) 0 +
        (∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • A) *ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u s)) 0 = _
    rw [hhom, intervalIntegral.integral_undef hint, intervalIntegral.integral_undef hnot]; simp

/-- Connection between `PaperLib.Matrix.IsTimeOptimalLinearControl` on `Fin 1` for
$\dot{z} = -\lambda z + u$ and the explicit scalar closed-form solution
`PaperLib.Real.scalarDampedOptimalTime` and `PaperLib.Real.scalarDampedOptimalControl`. -/
theorem isTimeOptimalLinearControl_fin_one_damped {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (c : ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ -lam)
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := fun _ ↦ a
    let z₀ : Fin 1 → ℝ := fun _ ↦ c
    let T := PaperLib.Real.scalarDampedOptimalTime lam a c
    let uStar : ℝ → Fin 1 → ℝ := fun t _ ↦ PaperLib.Real.scalarDampedOptimalControl lam a c t
    IsTimeOptimalLinearControl A B (boxControlConstraint b) z₀ T uStar := by
  intro A B b z₀ T uStar
  obtain ⟨hT_nn, hmeas, hmem, hreach, hmin⟩ :=
    PaperLib.Real.isLeast_scalarDampedTimeOptimal hlam ha c
  rw [isTimeOptimalLinearControl_iff]
  refine ⟨⟨fun _ ↦ hmeas, fun t ht ↦ mem_boxControlConstraint_iff.mpr fun _ ↦ ?_⟩, hT_nn, ?_, ?_⟩
  · simpa [Set.mem_Icc] using hmem t ht
  · ext i; fin_cases i
    change linearVariationOfConstants (Matrix.diagonal (fun _ : Fin 1 ↦ -lam))
      (fun s ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ uStar s) 0 (fun _ ↦ c) T 0 = 0
    rw [linearVariationOfConstants_diag_fin_one (-lam) c T uStar]
    exact hreach
  · intro t ht u hu heq
    have h0 := congrFun heq 0
    rw [linearVariationOfConstants_diag_fin_one (-lam) c t u] at h0
    exact (hmin t ht (fun s ↦ u s 0) (hu.1 0)
      (fun s hs ↦ mem_boxControlConstraint_iff.mp (hu.2 s hs) 0) h0).1

/-- **Positive `Fin 2` non-vacuity witness**: the coupled 2D Hurwitz controllable system
`(hurwitzControllableAFinTwo, hurwitzWitnessBFinTwo)` from `HurwitzLyapunov` admits a
box-constrained time-optimal control from `w₀ = fun _ ↦ 1` with strictly positive optimal time
`tStar > 0`. -/
private theorem exists_isTimeOptimalLinearControl_fin_two_witness :
    let A := hurwitzControllableAFinTwo
    let B := hurwitzWitnessBFinTwo
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let w₀ : Fin 2 → ℝ := fun _ ↦ 1
    A.IsHurwitzStable ∧ A.IsControllable B ∧
    ∃ (tStar : ℝ) (uStar : ℝ → Fin 1 → ℝ), 0 < tStar ∧
      IsTimeOptimalLinearControl A B (boxControlConstraint b) w₀ tStar uStar := by
  intro A B b w₀
  obtain ⟨tStar, uStar, hopt⟩ := exists_isLeast_timeOptimal_linearVariationOfConstants_of_hurwitz
    isHurwitzStable_hurwitzControllableAFinTwo isControllable_hurwitzControllableAFinTwo
    (fun _ ↦ zero_lt_one) w₀
  have htStar_pos : 0 < tStar := lt_of_le_of_ne hopt.2.1 fun h0 ↦ by
    have heq := hopt.2.2.1; rw [← h0, linearVariationOfConstants_self] at heq
    exact one_ne_zero (congrFun heq 0)
  exact ⟨isHurwitzStable_hurwitzControllableAFinTwo, isControllable_hurwitzControllableAFinTwo,
    tStar, uStar, htStar_pos, hopt⟩

/-- **Sharpness of the Hurwitz hypothesis**: for `A = 1 : Matrix (Fin 1) (Fin 1) ℝ` (controllable
with `B = 1`, non-Hurwitz eigenvalue `+1 > 0`), initial state `w₀ = fun _ ↦ 2` cannot be steered
to `0` at any `t ≥ 0` by any control with `|u s 0| ≤ 1`, and no time-optimal control exists. -/
theorem not_exists_boxControl_linearVariationOfConstants_eq_zero_of_not_hurwitz :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let w₀ : Fin 1 → ℝ := fun _ ↦ 2
    ¬ A.IsHurwitzStable ∧ A.IsControllable B ∧
    (∀ (t : ℝ) (u : ℝ → Fin 1 → ℝ), 0 ≤ t →
      IsMeasurableControlOnIci (boxControlConstraint b) u →
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 w₀ t ≠ 0) ∧
    ¬ ∃ (tStar : ℝ) (uStar : ℝ → Fin 1 → ℝ),
      IsTimeOptimalLinearControl A B (boxControlConstraint b) w₀ tStar uStar := by
  intro A B b w₀
  have hnotH : ¬ A.IsHurwitzStable := by
    rw [isHurwitzStable_iff_forall_eigenvector]; intro h
    have heig := h 1 (fun _ ↦ 1) (fun h0 ↦ one_ne_zero (congrFun h0 0))
      (by ext i; fin_cases i; simp [A])
    norm_num at heig
  have hctrl : A.IsControllable B := by
    rw [isControllable_iff, Submodule.eq_top_iff']
    intro v; simpa [B] using mulVec_mem_reachableSubmodule A B v
  have hno : ∀ (t : ℝ) (u : ℝ → Fin 1 → ℝ), 0 ≤ t →
      IsMeasurableControlOnIci (boxControlConstraint b) u →
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 w₀ t ≠ 0 := by
    intro t u ht hu heq
    have h0 := congrFun heq 0
    have hAdiag : A = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [A]
    rw [hAdiag, show B = 1 from rfl, linearVariationOfConstants_diag_fin_one 1 2 t u, one_mul] at h0
    have hfactor : (∫ s in (0 : ℝ)..t, Real.exp (1 * (t - s)) * u s 0) =
        Real.exp t * ∫ s in (0 : ℝ)..t, Real.exp (-s) * u s 0 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [one_mul, ← mul_assoc, ← Real.exp_add, show t + -s = t - s by ring]
    rw [hfactor, ← mul_add] at h0
    have hint_u0 : IntervalIntegrable (fun s ↦ Real.exp (-s) * u s 0) volume 0 t := by
      simpa using PaperLib.Real.intervalIntegrable_exp_mul_scalar ht (hu.1 0)
        (fun s hs ↦ mem_boxControlConstraint_iff.mp (hu.2 s hs) 0) (-1)
    have hint_neg : IntervalIntegrable (fun s ↦ -Real.exp (-s)) volume 0 t :=
      ((Real.continuous_exp.comp continuous_neg).neg).intervalIntegrable 0 t
    have hmono : (∫ s in (0 : ℝ)..t, -Real.exp (-s)) ≤ ∫ s in (0 : ℝ)..t, Real.exp (-s) * u s 0 :=
      intervalIntegral.integral_mono_on ht hint_neg hint_u0 fun s hs ↦ by
        nlinarith [Real.exp_pos (-s), (mem_boxControlConstraint_iff.mp (hu.2 s hs.1) 0).1]
    have hcalc : (∫ s in (0 : ℝ)..t, -Real.exp (-s)) = -(1 - Real.exp (-t)) := by
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := fun s _ ↦ by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_neg]
      simp only [neg_zero, Real.exp_zero]; ring
    have hpos : 0 < Real.exp t * (2 + ∫ s in (0 : ℝ)..t, Real.exp (-s) * u s 0) :=
      mul_pos (Real.exp_pos t) (by linarith [Real.exp_pos (-t)])
    exact hpos.ne' (by simpa using h0)
  exact ⟨hnotH, hctrl, hno, fun ⟨tStar, uStar, hopt⟩ ↦
    hno tStar uStar hopt.2.1 hopt.1 hopt.2.2.1⟩

/-- **Sharpness of the Kalman controllability hypothesis**: for `A = -1 : Matrix (Fin 1) (Fin 1) ℝ`
and `B = 0`, `A` is Hurwitz stable yet `w₀ = fun _ ↦ 1` never reaches `0` at any finite time
`t ≥ 0`. -/
theorem not_exists_boxControl_linearVariationOfConstants_eq_zero_of_not_controllable :
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let w₀ : Fin 1 → ℝ := fun _ ↦ 1
    A.IsHurwitzStable ∧ ¬ A.IsControllable B ∧
    ∀ (t : ℝ) (u : ℝ → Fin 1 → ℝ), 0 ≤ t →
      IsMeasurableControlOnIci (boxControlConstraint b) u →
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 w₀ t ≠ 0 := by
  intro A B b w₀
  have hH : A.IsHurwitzStable := by
    rw [isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
    have h0 := congrFun hmv 0
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (by ext i; fin_cases i; exact h)
    have hA0 : ((A.map (algebraMap ℝ ℂ)) *ᵥ v) 0 = (-1 : ℂ) * v 0 := by
      simp [A, Matrix.mulVec, dotProduct]
    rw [hA0, Pi.smul_apply, smul_eq_mul] at h0
    have hz : z = (-1 : ℂ) := (mul_left_inj' hv0).mp h0.symm
    norm_num [hz]
  have hnctrl : ¬ A.IsControllable B := by
    intro h; rw [isControllable_iff, Submodule.eq_top_iff'] at h; have hw := h w₀
    have hbot : reachableSubmodule A B = ⊥ := by
      rw [reachableSubmodule_def]; exact iSup_eq_bot.mpr fun k ↦ by simp [B]
    rw [hbot, Submodule.mem_bot] at hw; exact one_ne_zero (congrFun hw 0)
  refine ⟨hH, hnctrl, fun t u _ _ heq ↦ ?_⟩
  have h0 := congrFun heq 0
  have hval : (linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 w₀ t) 0 = Real.exp (-t) := by
    rw [linearVariationOfConstants_def, sub_zero]
    have hzero : (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) = 0 := by
      have hpt : (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) = fun _ ↦ 0 := by
        ext s i; simp [B]
      rw [hpt, intervalIntegral.integral_zero]
    rw [hzero, add_zero, show A = Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ)) from by
        ext i j; fin_cases i; fin_cases j; simp [A], exp_smul_diag_fin_one]; simp [w₀]
  rw [hval] at h0; exact (Real.exp_pos (-t)).ne' h0

end ScalarAndWitnesses

end PaperLib.Matrix
