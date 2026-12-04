module

public import PaperLib.Analysis.Complex.IteratedIntegral

import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Period Nondegeneracy and Unipotent Monodromy Injectivity of Iterated Integrals

Analytic continuation along piecewise-`C¹` loops via the unipotent monodromy operator `Δ_γ(t)`,
injectivity of the iterated integral germ map `iteratedIntegralGerm` under `PeriodNondegenerate`,
and a sharpness counterexample on `ℂ` (`span {dz, z dz}`) showing injectivity fails without period
nondegeneracy.

## Main declarations

* `Complex.PeriodNondegenerate`, `Complex.periodNondegenerate_def`,
  `Complex.periodNondegenerate_bot`, `Complex.PeriodNondegenerate.of_le`
* `Complex.prefixContract`, `Complex.prefixContract_tprod`,
  `Complex.prefixContract_maps_subTensorSpace`
* `Complex.monodromyOp`, `Complex.monodromyOp_zero`, `Complex.monodromyOp_apply_pure`
* `Complex.iteratedIntegralGerm_alongPath_eq_zero`
* `Complex.iteratedIntegralGerm_injective_of_periodNondegenerate`
* `Complex.iteratedIntegralGerm_not_injective_of_trivial_periods`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff DirectSum Interval Manifold TensorProduct

noncomputable section

namespace Complex

/-! ### Period nondegeneracy and unipotent monodromy injectivity -/

section UnipotentMonodromy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]

/-- A subspace `H` of holomorphic `1`-forms on `Y` is period-nondegenerate at `y₀ : Y` if every
nonzero `η ∈ H` has a nonzero integral along some piecewise-`C¹` loop based at `y₀`. -/
def PeriodNondegenerate (H : Submodule ℂ (HolomorphicOneForm E Y)) (y₀ : Y) : Prop :=
  ∀ η ∈ H, (∀ γ : ℝ → Y,
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 →
      γ 0 = y₀ → γ 1 = y₀ → iteratedIntegralList γ [η] 1 = 0) → η = 0

/-- Definitional characterization of `PeriodNondegenerate`. -/
theorem periodNondegenerate_def (H : Submodule ℂ (HolomorphicOneForm E Y)) (y₀ : Y) :
    PeriodNondegenerate H y₀ ↔ ∀ η ∈ H,
      (∀ γ : ℝ → Y, TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 →
        γ 0 = y₀ → γ 1 = y₀ → iteratedIntegralList γ [η] 1 = 0) → η = 0 := Iff.rfl

/-- The trivial subspace `⊥` is vacuously period-nondegenerate at every basepoint `y₀`. -/
@[simp]
theorem periodNondegenerate_bot (y₀ : Y) :
    PeriodNondegenerate (⊥ : Submodule ℂ (HolomorphicOneForm E Y)) y₀ :=
  fun _ hη _ ↦ (Submodule.mem_bot ℂ).mp hη

/-- Period nondegeneracy passes downward to subspaces. -/
theorem PeriodNondegenerate.of_le {H₁ H₂ : Submodule ℂ (HolomorphicOneForm E Y)} {y₀ : Y}
    (hle : H₁ ≤ H₂) (h : PeriodNondegenerate H₂ y₀) : PeriodNondegenerate H₁ y₀ :=
  fun η hη hloops ↦ h η (hle hη) hloops

private lemma isManifold_real_one : IsManifold 𝓘(ℝ, E) 1 Y :=
  (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ω Y)).of_le le_top

private lemma eqOn_zero_of_differentiableOn_ball {f : E → ℂ} {c x₁ : E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r)) (hx₁ : x₁ ∈ ball c r)
    (heq : f =ᶠ[𝓝 x₁] 0) : ∀ z ∈ ball c r, f z = 0 := fun z hz ↦ by
  let line : ℂ → E := fun μ ↦ x₁ + μ • (z - x₁)
  let S : Set ℂ := line ⁻¹' ball c r
  have hcont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hS_conv : Convex ℝ S := fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ by
    change x₁ + (a • μ₁ + b • μ₂) • (z - x₁) ∈ ball c r
    have h1 : (a : ℂ) • x₁ + (b : ℂ) • x₁ = x₁ := by
      rw [← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_smul]
    have hlin : x₁ + (a • μ₁ + b • μ₂) • (z - x₁) =
        a • (x₁ + μ₁ • (z - x₁)) + b • (x₁ + μ₂ • (z - x₁)) := by
      calc x₁ + (a • μ₁ + b • μ₂) • (z - x₁)
          = ((a : ℂ) • x₁ + (b : ℂ) • x₁) +
              ((a : ℂ) • μ₁ • (z - x₁) + (b : ℂ) • μ₂ • (z - x₁)) := by
            rw [h1, add_smul, Complex.real_smul, Complex.real_smul, mul_smul, mul_smul]
        _ = (a : ℂ) • (x₁ + μ₁ • (z - x₁)) +
              (b : ℂ) • (x₁ + μ₂ • (z - x₁)) := by
            rw [smul_add, smul_add]; abel
        _ = a • (x₁ + μ₁ • (z - x₁)) + b • (x₁ + μ₂ • (z - x₁)) := by
            rw [Complex.coe_smul, Complex.coe_smul]
    rw [hlin]; exact convex_ball c r hμ₁ hμ₂ ha hb hab
  have hg_diff : DifferentiableOn ℂ (f ∘ line) S :=
    hf.comp ((differentiable_id.smul_const (z - x₁)).const_add x₁).differentiableOn
      fun _ h ↦ h
  have hlim : Tendsto line (𝓝 (0 : ℂ)) (𝓝 x₁) := by
    simpa [line] using (hcont.continuousAt (x := (0 : ℂ))).tendsto
  have h0S : (0 : ℂ) ∈ S := by simpa [S, line] using hx₁
  have h1S : (1 : ℂ) ∈ S := by simpa [S, line] using hz
  have hzero := (hg_diff.analyticOnNhd
    (isOpen_ball.preimage hcont)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hS_conv.isPreconnected h0S (hlim.eventually heq) h1S
  simpa [line] using hzero

private lemma chartSeg_isPiecewiseContMDiffOn (y₀ : Y) {x₀ z : E}
    (hx₀ : x₀ ∈ chartBall E y₀) (hz : z ∈ chartBall E y₀) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (fun s : ℝ ↦
        (extChartAt 𝓘(ℂ, E) y₀).symm (x₀ + (s : ℂ) • (z - x₀))) 0 1 := by
  have : IsManifold 𝓘(ℝ, E) 1 Y := isManifold_real_one
  have hseg : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
      (fun s : ℝ ↦ x₀ + (s : ℂ) • (z - x₀)) (Icc 0 1) :=
    (contDiff_const.add
      ((Complex.ofRealCLM.contDiff.of_le le_top).smul contDiff_const)).contMDiff.contMDiffOn
  have he_symm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℂ, E) y₀).symm
      (extChartAt 𝓘(ℂ, E) y₀).target := fun w hw ↦ by
    have hcℂ := (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E))
      (n := (ω : WithTop ℕ∞)) y₀ w hw).contMDiffAt
      ((isOpen_extChartAt_target y₀).mem_nhds hw)
    have hmd := contMDiffAt_iff.mp hcℂ
    have hc' : ContDiffAt ℂ ω
        (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) w (extChartAt 𝓘(ℂ, E) y₀).symm)
        ((extChartAt 𝓘(ℂ, E) w) w) := contDiffWithinAt_univ.mp (by simpa using hmd.2)
    exact (contMDiffAt_iff.mpr
      ⟨hmd.1, by simpa using ((hc'.restrict_scalars ℝ).of_le le_top).contDiffWithinAt⟩
      ).contMDiffWithinAt
  exact .of_contMDiffOn zero_lt_one (he_symm.comp hseg fun s hs ↦
    ball_chartBallRadius_subset y₀ (convex_chartBall_mem y₀ hx₀ hz hs))

private lemma update_split_lt {α : Type*} {w k : ℕ} (hk : k ≤ w) [DecidableEq (Fin w)]
    [DecidableEq (Fin k)] (ws : Fin w → α) {i : Fin w} (hi : i.1 < k) (η : α) :
    (fun j : Fin (w - k) ↦ Function.update ws i η ⟨k + j.1, by omega⟩) =
      (fun j : Fin (w - k) ↦ ws ⟨k + j.1, by omega⟩) ∧
    (fun j : Fin k ↦ Function.update ws i η ⟨j.1, by omega⟩) =
      Function.update (fun j : Fin k ↦ ws ⟨j.1, by omega⟩) ⟨i.1, hi⟩ η := by
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · simp only [Function.update_apply]; split_ifs with h
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · rfl
  · simp only [Function.update_apply]; split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (Fin.ext (by simpa using congrArg Fin.val h1))
    · exfalso; exact h1 (Fin.ext (by simpa using congrArg Fin.val h2))
    · rfl

private lemma update_split_ge {α : Type*} {w k : ℕ} (hk : k ≤ w) [DecidableEq (Fin w)]
    [DecidableEq (Fin (w - k))] (ws : Fin w → α) {i : Fin w} (hi : ¬ i.1 < k) (η : α) :
    (fun j : Fin k ↦ Function.update ws i η ⟨j.1, by omega⟩) =
      (fun j : Fin k ↦ ws ⟨j.1, by omega⟩) ∧
    (fun j : Fin (w - k) ↦ Function.update ws i η ⟨k + j.1, by omega⟩) =
      Function.update (fun j : Fin (w - k) ↦ ws ⟨k + j.1, by omega⟩)
        ⟨i.1 - k, by omega⟩ η := by
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · simp only [Function.update_apply]; split_ifs with h
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · rfl
  · simp only [Function.update_apply]; split_ifs with h1 h2 h2
    · rfl
    · exfalso; have := congrArg Fin.val h1; dsimp at this; exact h2 (Fin.ext (by dsimp; omega))
    · exfalso; have := congrArg Fin.val h2; dsimp at this; exact h1 (Fin.ext (by dsimp; omega))
    · rfl

/-- Prefix-contraction linear map `(⨂[ℂ]^w H) →ₗ[ℂ] (⨂[ℂ]^k H)` pairing the trailing
`w - k` factors against `iteratedIntegralList γ · t`. -/
def prefixContract {H : Submodule ℂ (HolomorphicOneForm E Y)} {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (w k : ℕ) (hk : k ≤ w) :
    (⨂[ℂ]^w H) →ₗ[ℂ] (⨂[ℂ]^k H) :=
  PiTensorProduct.lift
    { toFun := fun ws ↦
        (iteratedIntegralTensor hγ (w - k) ht (PiTensorProduct.tprod ℂ fun j : Fin (w - k) ↦
          (ws ⟨k + j.1, by omega⟩ : HolomorphicOneForm E Y))) •
          PiTensorProduct.tprod ℂ (fun j : Fin k ↦ ws ⟨j.1, by omega⟩)
      map_update_add' := fun {_} ws i η₁ η₂ ↦ by
        classical
        by_cases hi : i.1 < k
        · have h := fun η ↦ update_split_lt hk ws hi η
          have htail : ∀ η : H, (fun j : Fin (w - k) ↦
              ((Function.update ws i η ⟨k + j.1, by omega⟩ : H) : HolomorphicOneForm E Y)) =
              (fun j : Fin (w - k) ↦ (ws ⟨k + j.1, by omega⟩ : HolomorphicOneForm E Y)) :=
            fun η ↦ congrArg (fun f j ↦ (f j : HolomorphicOneForm E Y)) (h η).1
          simp only [htail, (h _).2, MultilinearMap.map_update_add, smul_add]
        · have h := fun η ↦ update_split_ge hk ws hi η
          have htail : ∀ η : H, (fun j : Fin (w - k) ↦
              ((Function.update ws i η ⟨k + j.1, by omega⟩ : H) : HolomorphicOneForm E Y)) =
              Function.update (fun j : Fin (w - k) ↦
                (ws ⟨k + j.1, by omega⟩ : HolomorphicOneForm E Y))
                ⟨i.1 - k, by omega⟩ (η : HolomorphicOneForm E Y) := fun η ↦ by
            funext j; rw [congrFun (h η).2 j]
            simp only [Function.update_apply]; split_ifs <;> rfl
          simp only [(h _).1, htail, Submodule.coe_add, MultilinearMap.map_update_add, map_add,
            add_smul]
      map_update_smul' := fun {_} ws i c η ↦ by
        classical
        by_cases hi : i.1 < k
        · have h := fun η' ↦ update_split_lt hk ws hi η'
          have htail : ∀ η' : H, (fun j : Fin (w - k) ↦
              ((Function.update ws i η' ⟨k + j.1, by omega⟩ : H) : HolomorphicOneForm E Y)) =
              (fun j : Fin (w - k) ↦ (ws ⟨k + j.1, by omega⟩ : HolomorphicOneForm E Y)) :=
            fun η' ↦ congrArg (fun f j ↦ (f j : HolomorphicOneForm E Y)) (h η').1
          rw [htail (c • η), htail η, (h (c • η)).2, (h η).2,
            MultilinearMap.map_update_smul, smul_comm]
        · have h := fun η' ↦ update_split_ge hk ws hi η'
          have htail : ∀ η' : H, (fun j : Fin (w - k) ↦
              ((Function.update ws i η' ⟨k + j.1, by omega⟩ : H) : HolomorphicOneForm E Y)) =
              Function.update (fun j : Fin (w - k) ↦
                (ws ⟨k + j.1, by omega⟩ : HolomorphicOneForm E Y))
                ⟨i.1 - k, by omega⟩ (η' : HolomorphicOneForm E Y) := fun η' ↦ by
            funext j; rw [congrFun (h η').2 j]
            simp only [Function.update_apply]; split_ifs <;> rfl
          rw [(h (c • η)).1, (h η).1, htail (c • η), htail η, Submodule.coe_smul_of_tower,
            MultilinearMap.map_update_smul, map_smul, smul_eq_mul, mul_smul] }

/-- Evaluation of `prefixContract` on a pure tensor. -/
@[simp]
theorem prefixContract_tprod {H : Submodule ℂ (HolomorphicOneForm E Y)} {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (w k : ℕ) (hk : k ≤ w) (ws : Fin w → H) :
    prefixContract hγ ht w k hk (PiTensorProduct.tprod ℂ ws) =
      (iteratedIntegralList γ
        ((List.ofFn fun j : Fin w ↦ (ws j : HolomorphicOneForm E Y)).drop k) t) •
        PiTensorProduct.tprod ℂ (fun j : Fin k ↦ ws ⟨j.1, by omega⟩) := by
  rw [prefixContract, PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.coe_mk, iteratedIntegralTensor_tprod]
  congr 2; refine List.ext_getElem (by simp) fun n h1 h2 ↦ by simp [List.getElem_drop]

/-- `prefixContract` maps `subTensorSpace Hsub w` into `subTensorSpace Hsub k`. -/
theorem prefixContract_maps_subTensorSpace {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {ι : Type*} {Hsub : ι → Submodule ℂ H} {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (w k : ℕ) (hk : k ≤ w) {x : ⨂[ℂ]^w H}
    (hx : x ∈ subTensorSpace Hsub w) :
    prefixContract hγ ht w k hk x ∈ subTensorSpace Hsub k := by
  refine Submodule.iSup_induction (fun i ↦ LinearMap.range
      (PiTensorProduct.map fun _ : Fin w ↦ (Hsub i).subtype))
    (motive := fun x ↦ prefixContract hγ ht w k hk x ∈ subTensorSpace Hsub k)
    hx (fun i z hz ↦ ?_) (by simp)
    (fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
  rcases hz with ⟨u, rfl⟩
  induction u using PiTensorProduct.induction_on with
  | smul_tprod c ws =>
    rw [map_smul, map_smul, PiTensorProduct.map_tprod, prefixContract_tprod]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i
      ⟨PiTensorProduct.tprod ℂ (fun j : Fin k ↦ ws ⟨j.1, by omega⟩), by simp⟩))
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb

/-- Unipotent path-continuation / monodromy operator `id + Δ_γ(t)` on
`⨁ w, subTensorSpace Hsub w`, contracting trailing factors against `γ|_{[0, t]}`. -/
def monodromyOp {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    (Hsub : ι → Submodule ℂ H) {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (⨁ w : ℕ, subTensorSpace Hsub w) →ₗ[ℂ] (⨁ w : ℕ, subTensorSpace Hsub w) :=
  DirectSum.toModule ℂ ℕ _ fun w ↦
    ∑ k : Fin (w + 1), (DirectSum.lof ℂ ℕ (fun n ↦ subTensorSpace Hsub n) k.1).comp
      ((prefixContract hγ ht w k.1 (Nat.lt_succ_iff.mp k.2)).restrict
        fun _ hx ↦ prefixContract_maps_subTensorSpace hγ ht w k.1 _ hx)

/-- Evaluation of `iteratedIntegralLocal (γ t)` after `monodromyOp` on a pure tensor in
`subTensorSpace Hsub w`. -/
theorem monodromyOp_apply_pure {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    {Hsub : ι → Submodule ℂ H} {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (w : ℕ) (i : ι) (c : ℂ) (ws : Fin w → Hsub i)
    (hmem : c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)) ∈ subTensorSpace Hsub w)
    (z : Y) (hz : z ∈ (extChartAt 𝓘(ℂ, E) (γ t)).symm '' chartBall E (γ t)) :
    iteratedIntegralLocal (γ t) (subTensorToFull Hsub (monodromyOp Hsub hγ ht
      (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w
        ⟨c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)), hmem⟩))) z =
      c * ∑ k ∈ Finset.range (w + 1),
        iteratedIntegralChart (γ t) (extChartAt 𝓘(ℂ, E) (γ t) (γ t))
          (extChartAt 𝓘(ℂ, E) (γ t) z)
          ((List.ofFn fun j : Fin w ↦ ((ws j : H) : HolomorphicOneForm E Y)).take k) 1 *
        iteratedIntegralList γ
          ((List.ofFn fun j : Fin w ↦ ((ws j : H) : HolomorphicOneForm E Y)).drop k) t := by
  change iteratedIntegralLocal (γ t) (subTensorToFull Hsub (monodromyOp Hsub hγ ht
    (DirectSum.lof ℂ ℕ (fun w ↦ subTensorSpace Hsub w) w
      ⟨c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)), hmem⟩))) z = _
  rw [monodromyOp, DirectSum.toModule_lof, LinearMap.sum_apply, map_sum, map_sum,
    Finset.sum_apply, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 ≤ w := Nat.lt_succ_iff.mp k.2
  have hsub : subTensorToFull Hsub ((DirectSum.lof ℂ ℕ (fun n ↦ subTensorSpace Hsub n) k.1)
      ⟨prefixContract hγ ht w k.1 hk (c • PiTensorProduct.tprod ℂ (fun j ↦ (ws j : H))),
        prefixContract_maps_subTensorSpace hγ ht w k.1 hk hmem⟩) =
      (c * iteratedIntegralList γ
        ((List.ofFn fun j : Fin w ↦ ((ws j : H) : HolomorphicOneForm E Y)).drop k.1) t) •
        DirectSum.of (fun n ↦ ⨂[ℂ]^n (HolomorphicOneForm E Y)) k.1
          (PiTensorProduct.tprod ℂ fun j : Fin k.1 ↦
            ((ws ⟨j.1, by omega⟩ : H) : HolomorphicOneForm E Y)) := by
    rw [DirectSum.lof_eq_of, subTensorToFull_of]
    simp only [map_smul, prefixContract_tprod, PiTensorProduct.map_tprod]
    change (DirectSum.lof ℂ ℕ (fun n ↦ ⨂[ℂ]^n (HolomorphicOneForm E Y)) k.1) _ = _
    rw [map_smul, map_smul, mul_smul, DirectSum.lof_eq_of]; rfl
  simp only [LinearMap.comp_apply, LinearMap.restrict_apply]
  rw [hsub, map_smul, Pi.smul_apply, smul_eq_mul, iteratedIntegralLocal_of_mem hz]
  have htake : (List.ofFn fun j : Fin k.1 ↦
      ((ws ⟨j.1, by omega⟩ : H) : HolomorphicOneForm E Y)) =
      (List.ofFn fun j : Fin w ↦ ((ws j : H) : HolomorphicOneForm E Y)).take k.1 :=
    List.ext_getElem (by simp [hk]) fun n h1 h2 ↦ by simp [List.getElem_take]
  rw [htake]; ring

/-- At `t = 0`, `monodromyOp` is the identity operator. -/
@[simp]
theorem monodromyOp_zero {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    (Hsub : ι → Submodule ℂ H) {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) :
    monodromyOp Hsub hγ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) = LinearMap.id := by
  let h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine LinearMap.ext fun T ↦ ?_
  refine subTensorSpace_directSum_induction
    (P := fun T ↦ monodromyOp Hsub hγ h0 T = T)
    (by simp) (fun a b ha hb ↦ by rw [map_add, ha, hb]) (fun w i c ws hmem ↦ ?_) T
  change DirectSum.toModule ℂ ℕ _ _
    (DirectSum.lof ℂ ℕ (fun w ↦ subTensorSpace Hsub w) w _) = _
  rw [DirectSum.toModule_lof, LinearMap.sum_apply, Finset.sum_eq_single (Fin.last w)]
  · simp only [LinearMap.comp_apply, LinearMap.restrict_apply, Fin.val_last, DirectSum.lof_eq_of]
    congr 1; refine Subtype.ext ?_
    have hdrop : (List.ofFn fun j : Fin w ↦ ((ws j : H) : HolomorphicOneForm E Y)).drop w = [] :=
      List.drop_eq_nil_of_le (by simp)
    simp only [map_smul, prefixContract_tprod, hdrop, iteratedIntegralList_nil, one_smul]
  · intro k _ hne
    have hlt : k.1 < w := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (fun h ↦ hne (Fin.ext h))
    have hdrop : (List.ofFn fun j : Fin w ↦
        ((ws j : H) : HolomorphicOneForm E Y)).drop k.1 ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    simp only [LinearMap.comp_apply, LinearMap.restrict_apply]
    have hval : prefixContract hγ h0 w k.1 (Nat.lt_succ_iff.mp k.2)
        (c • PiTensorProduct.tprod ℂ (fun j ↦ (ws j : H))) = 0 := by
      rw [map_smul, prefixContract_tprod, iteratedIntegralList_zero,
        ite_eq_right_iff.mpr fun h ↦ (hdrop h).elim, zero_smul, smul_zero]
    have hsub0 : (⟨prefixContract hγ h0 w k.1 (Nat.lt_succ_iff.mp k.2)
        (c • PiTensorProduct.tprod ℂ (fun j ↦ (ws j : H))),
        prefixContract_maps_subTensorSpace hγ h0 w k.1 _ hmem⟩ : subTensorSpace Hsub k.1) = 0 :=
      Subtype.ext hval
    rw [hsub0, map_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma monodromyOp_coeff {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    {Hsub : ι → Submodule ℂ H} {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (T : ⨁ w : ℕ, subTensorSpace Hsub w) (N : ℕ)
    (hN : ∀ w > N, T w = 0) :
    (∀ w ≥ N, (monodromyOp Hsub hγ ht T - T) w = 0) ∧
      (∀ n, N = n + 1 →
        (((monodromyOp Hsub hγ ht T - T) n : subTensorSpace Hsub n) : ⨂[ℂ]^n H) =
          prefixContract hγ ht (n + 1) n (Nat.le_succ n) (T (n + 1) : ⨂[ℂ]^(n + 1) H)) := by
  classical
  have hcoord : ∀ (m : ℕ),
      ((monodromyOp Hsub hγ ht T - T) m : ⨂[ℂ]^m H) =
        ∑ w ∈ Finset.range (N + 1), if hw : m < w then
          prefixContract hγ ht w m hw.le (T w : ⨂[ℂ]^w H) else 0 := fun m ↦ by
    have hdecomp : T = ∑ w ∈ Finset.range (N + 1),
        DirectSum.of (fun n ↦ subTensorSpace Hsub n) w (T w) := by
      refine DirectSum.ext fun k ↦ ?_
      rw [DirectSum.sum_apply]
      by_cases hk : k ≤ N
      · rw [Finset.sum_eq_single k]
        · simp [DirectSum.of_eq_same]
        · intro b _ hbk; rw [DirectSum.of_eq_of_ne]; exact hbk.symm
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
      · rw [hN k (by omega), Finset.sum_eq_zero]
        intro b hb; rw [Finset.mem_range] at hb; rw [DirectSum.of_eq_of_ne]; omega
    conv_lhs => rw [hdecomp]
    rw [map_sum, ← Finset.sum_sub_distrib, DirectSum.sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change ((monodromyOp Hsub hγ ht
      (DirectSum.lof ℂ ℕ (fun n ↦ subTensorSpace Hsub n) w (T w)) -
      DirectSum.of (fun n ↦ subTensorSpace Hsub n) w (T w)) m : ⨂[ℂ]^m H) = _
    rw [monodromyOp, DirectSum.toModule_lof, LinearMap.sum_apply, DirectSum.sub_apply,
      DirectSum.sum_apply]
    split_ifs with hmw
    · rw [DirectSum.of_eq_of_ne _ _ _ hmw.ne, sub_zero,
        Finset.sum_eq_single (⟨m, by omega⟩ : Fin (w + 1))]
      · simp
      · intro k _ hkm
        simp only [LinearMap.comp_apply, LinearMap.restrict_apply, DirectSum.lof_eq_of]
        rw [DirectSum.of_eq_of_ne]; exact fun h ↦ hkm (Fin.ext h.symm)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases heq : m = w
      · subst heq
        rw [Finset.sum_eq_single (Fin.last m)]
        · simp only [LinearMap.comp_apply, LinearMap.restrict_apply, Fin.val_last,
            DirectSum.lof_eq_of, DirectSum.of_eq_same, Submodule.coe_sub]
          have hid : ∀ x : ⨂[ℂ]^m H, prefixContract hγ ht m m le_rfl x = x := fun x ↦ by
            induction x using PiTensorProduct.induction_on with
            | smul_tprod c ws =>
              have hd : (List.ofFn fun j : Fin m ↦ (ws j : HolomorphicOneForm E Y)).drop m = [] :=
                List.drop_eq_nil_of_le (by simp)
              rw [map_smul, prefixContract_tprod, hd, iteratedIntegralList_nil, one_smul]
            | add a b ha hb => rw [map_add, ha, hb]
          rw [hid, sub_self]
        · intro k _ hkm
          simp only [LinearMap.comp_apply, LinearMap.restrict_apply, DirectSum.lof_eq_of]
          rw [DirectSum.of_eq_of_ne]; exact fun h ↦ hkm (Fin.ext h.symm)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [DirectSum.of_eq_of_ne _ _ _ heq, sub_zero, Finset.sum_eq_zero]
        · rfl
        · intro k _
          simp only [LinearMap.comp_apply, LinearMap.restrict_apply, DirectSum.lof_eq_of]
          rw [DirectSum.of_eq_of_ne]; omega
  refine ⟨fun w hw ↦ Subtype.ext ?_, fun n hNn ↦ ?_⟩
  · rw [hcoord w, Submodule.coe_zero, Finset.sum_eq_zero]
    intro k hk; rw [Finset.mem_range] at hk; split_ifs <;> first | rfl | omega
  · subst hNn
    rw [hcoord n, Finset.sum_eq_single (n + 1)]
    · split_ifs <;> first | rfl | omega
    · intro k hk hne; rw [Finset.mem_range] at hk; split_ifs <;> first | rfl | omega
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

private lemma double_sum_chen_swap {w : ℕ} (a c : ℕ → ℂ) (b : ℕ → ℕ → ℂ) :
    ∑ k ∈ Finset.range (w + 1), (∑ j ∈ Finset.range (k + 1), a j * b j k) * c k =
      ∑ j ∈ Finset.range (w + 1),
        a j * ∑ m ∈ Finset.range (w - j + 1), b j (j + m) * c (j + m) := by
  induction w with
  | zero => simp [mul_assoc]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := w + 1), add_mul, Finset.sum_mul,
      Finset.sum_range_succ (n := w + 1)]
    have hsplit : ∀ j ∈ Finset.range (w + 1),
        a j * ∑ m ∈ Finset.range (w + 1 - j + 1), b j (j + m) * c (j + m) =
          a j * ∑ m ∈ Finset.range (w - j + 1), b j (j + m) * c (j + m) +
            a j * b j (w + 1) * c (w + 1) := fun j hj ↦ by
      have hjw : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have heq : w + 1 - j + 1 = (w - j + 1) + 1 := by omega
      rw [heq, Finset.sum_range_succ, mul_add, show j + (w - j + 1) = w + 1 by omega]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    rw [Nat.sub_self, Finset.sum_range_one, add_zero]; ring

private lemma chen_monodromy_sum {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {lst : List (HolomorphicOneForm E Y)} {w : ℕ} (hlen : lst.length = w)
    (F₀ F₁ : List (HolomorphicOneForm E Y) → ℂ)
    (hstep : ∀ k ≤ w, F₀ (lst.take k) =
      ∑ j ∈ Finset.range (k + 1),
        F₁ (lst.take j) *
          iteratedIntegralList (fun s ↦ γ (a + s * (b - a))) ((lst.take k).drop j) 1) :
    ∑ k ∈ Finset.range (w + 1), F₀ (lst.take k) * iteratedIntegralList γ (lst.drop k) a =
      ∑ j ∈ Finset.range (w + 1),
        F₁ (lst.take j) * iteratedIntegralList γ (lst.drop j) b := by
  calc ∑ k ∈ Finset.range (w + 1), F₀ (lst.take k) * iteratedIntegralList γ (lst.drop k) a
      = ∑ k ∈ Finset.range (w + 1),
          (∑ j ∈ Finset.range (k + 1), F₁ (lst.take j) *
            iteratedIntegralList (fun s ↦ γ (a + s * (b - a))) ((lst.take k).drop j) 1) *
          iteratedIntegralList γ (lst.drop k) a :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [hstep k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = ∑ j ∈ Finset.range (w + 1), F₁ (lst.take j) *
          ∑ m ∈ Finset.range (w - j + 1),
            iteratedIntegralList (fun s ↦ γ (a + s * (b - a))) ((lst.take (j + m)).drop j) 1 *
            iteratedIntegralList γ (lst.drop (j + m)) a :=
        double_sum_chen_swap _ _ _
    _ = ∑ j ∈ Finset.range (w + 1),
          F₁ (lst.take j) * iteratedIntegralList γ (lst.drop j) b := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
        have hchen := iteratedIntegralList_subinterval_chen hγ ha hab hb (lst.drop j)
          (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
        rw [show a + 1 * (b - a) = b by ring, List.length_drop, hlen] at hchen
        rw [hchen]
        refine Finset.sum_congr rfl fun m _ ↦ by
          rw [List.drop_take, List.drop_drop, add_comm j m, Nat.add_sub_cancel]

private lemma monodromy_continuation_eq_nhds {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {ι : Type*} {Hsub : ι → Submodule ℂ H}
    (hclosed : ∀ i, ∀ η ∈ Hsub i, IsClosedForm (η : HolomorphicOneForm E Y))
    (hwedge : ∀ i, ∀ η₁ ∈ Hsub i, ∀ η₂ ∈ Hsub i,
      WedgeZero (η₁ : HolomorphicOneForm E Y) (η₂ : HolomorphicOneForm E Y))
    {γ : ℝ → Y} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    (T : ⨁ w : ℕ, subTensorSpace Hsub w) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1)
    (hseg : ∀ s ∈ uIcc t₀ t₁,
      γ s ∈ (extChartAt 𝓘(ℂ, E) (γ t₀)).symm '' chartBall E (γ t₀)) :
    iteratedIntegralLocal (γ t₀) (subTensorToFull Hsub (monodromyOp Hsub hγ ht₀ T))
      =ᶠ[𝓝 (γ t₁)]
      iteratedIntegralLocal (γ t₁) (subTensorToFull Hsub (monodromyOp Hsub hγ ht₁ T)) := by
  let y₀ := γ t₀; let y₁ := γ t₁
  let e₀ := extChartAt 𝓘(ℂ, E) y₀; let U₀ := e₀.symm '' chartBall E y₀
  let U₁ := (extChartAt 𝓘(ℂ, E) y₁).symm '' chartBall E y₁
  have hy₁_mem : y₁ ∈ e₀.source ∧ e₀ y₁ ∈ chartBall E y₀ := by
    have h : y₁ ∈ e₀.symm '' chartBall E y₀ := hseg t₁ right_mem_uIcc
    rwa [chartBall_image_eq (E := E) y₀] at h
  have hpre_open : IsOpen (chartBall E y₀ ∩ e₀.symm ⁻¹' U₁) :=
    ((continuousOn_extChartAt_symm y₀).mono
      (ball_chartBallRadius_subset y₀)).isOpen_inter_preimage
      isOpen_ball (isOpen_chartBall_image y₁)
  have hy₁_pre : e₀ y₁ ∈ chartBall E y₀ ∩ e₀.symm ⁻¹' U₁ :=
    ⟨hy₁_mem.2, by
      change e₀.symm (e₀ y₁) ∈ U₁; rw [e₀.left_inv hy₁_mem.1]
      exact self_mem_chartBall_image y₁⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hpre_open (e₀ y₁) hy₁_pre
  have hW_open : IsOpen (e₀.source ∩ e₀ ⁻¹' ball (e₀ y₁) r) :=
    (continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀) isOpen_ball
  filter_upwards [hW_open.mem_nhds ⟨hy₁_mem.1, mem_ball_self hr⟩] with z hz
  have hzU₀ : z ∈ U₀ := by
    change z ∈ e₀.symm '' chartBall E y₀; rw [chartBall_image_eq (E := E) y₀]
    exact ⟨hz.1, (hr_sub hz.2).1⟩
  have hzU₁ : z ∈ U₁ := by
    have h : e₀.symm (e₀ z) ∈ U₁ := (hr_sub hz.2).2
    rwa [e₀.left_inv hz.1] at h
  refine subTensorSpace_directSum_induction
    (P := fun T ↦
      iteratedIntegralLocal y₀ (subTensorToFull Hsub (monodromyOp Hsub hγ ht₀ T)) z =
      iteratedIntegralLocal y₁ (subTensorToFull Hsub (monodromyOp Hsub hγ ht₁ T)) z)
    (by simp) (fun a b ha hb ↦ by simp only [map_add, Pi.add_apply, ha, hb])
    (fun w i c ws hmem ↦ ?_) T
  rw [monodromyOp_apply_pure hγ ht₀ w i c ws hmem z hzU₀,
    monodromyOp_apply_pure hγ ht₁ w i c ws hmem z hzU₁]
  congr 1
  let lst : List (HolomorphicOneForm E Y) :=
    List.ofFn fun j : Fin w ↦ ((ws j : H) : HolomorphicOneForm E Y)
  have hlst_len : lst.length = w := List.length_ofFn
  obtain ⟨hlst_c, hlst_w⟩ := subTensorSpace_list_props hclosed hwedge ws
  have htc : ∀ k, ∀ η ∈ lst.take k, IsClosedForm η := fun k η hη ↦
    hlst_c η (List.mem_of_mem_take hη)
  have htw : ∀ k, (lst.take k).Pairwise WedgeZero := fun k ↦
    hlst_w.sublist (List.take_sublist k lst)
  let β : ℝ → Y := fun s ↦ e₀.symm (e₀ y₁ + (s : ℂ) • (e₀ z - e₀ y₁))
  have hβ_pw := chartSeg_isPiecewiseContMDiffOn y₀ hy₁_mem.2 (hr_sub hz.2).1
  have hβ0 : β 0 = y₁ := by simp [β, e₀.left_inv hy₁_mem.1]
  have hβ1 : β 1 = z := by simp [β, e₀.left_inv hz.1]
  have hβU₀ : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ U₀ := fun s hs ↦
    ⟨_, convex_chartBall_mem y₀ hy₁_mem.2 (hr_sub hz.2).1 hs, rfl⟩
  have hβU₁ : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ U₁ := fun s hs ↦ (hr_sub (by
    have heq : e₀ y₁ + (s : ℂ) • (e₀ z - e₀ y₁) =
        (1 - s) • e₀ y₁ + s • e₀ z := by
      rw [Complex.coe_smul]; module
    rw [heq]; exact convex_ball _ _ (mem_ball_self hr) hz.2 (sub_nonneg.mpr hs.2) hs.1
      (sub_add_cancel 1 s))).2
  rcases lt_trichotomy t₀ t₁ with hlt | rfl | hgt
  · let seg : ℝ → Y := fun s ↦ γ (t₀ + s * (t₁ - t₀))
    have hseg_pw : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 seg 0 1 :=
      (isPiecewiseContMDiffOn_affine_pos (E := E) (γ := γ) (a := t₁ - t₀) (b := t₀) (u := 0)
        (v := 1) (sub_pos.mpr hlt) (by simpa [add_comm] using hγ.mono ht₀.1 hlt ht₁.2)).congr
        fun s _ ↦ by simp [seg, mul_comm, add_comm]
    have hjoin : seg 1 = β 0 := by simp [seg, hβ0, y₁]
    have hcat_pw := isPiecewiseContMDiffOn_pathConcat hseg_pw hβ_pw hjoin
    have hcatU₀ : ∀ s ∈ Icc (0 : ℝ) 1, pathConcat seg β s ∈ U₀ := fun s hs ↦ by
      change (if s ≤ 1 / 2 then seg (2 * s) else β (2 * s - 1)) ∈ U₀
      split_ifs with h
      · exact hseg _ (by rw [uIcc_of_le hlt.le]; exact ⟨by nlinarith [hs.1], by nlinarith⟩)
      · exact hβU₀ _ ⟨by linarith, by linarith [hs.2]⟩
    refine chen_monodromy_sum hγ ht₀.1 hlt ht₁.2 hlst_len
      (fun l ↦ iteratedIntegralChart y₀ (e₀ y₀) (e₀ z) l 1)
      (fun l ↦ iteratedIntegralChart y₁ (extChartAt 𝓘(ℂ, E) y₁ y₁)
        (extChartAt 𝓘(ℂ, E) y₁ z) l 1)
      fun k hk ↦ ?_
    have hL := iteratedIntegralList_eq_iteratedIntegralChart y₀ hcat_pw hcatU₀ (lst.take k)
      (htc k) (htw k) ⟨zero_le_one, le_rfl⟩
    have hcat0 : pathConcat seg β 0 = y₀ := by rw [pathConcat_zero]; simp [seg, y₀]
    have hcat1 : pathConcat seg β 1 = z := by rw [pathConcat_one, hβ1]
    rw [hcat0, hcat1] at hL
    have htake_len : (lst.take k).length = k := by simp [lst, hk]
    rw [← hL, iteratedIntegralList_chen_concat hseg_pw hβ_pw hjoin (lst.take k), htake_len]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [List.take_take, Nat.min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hR := iteratedIntegralList_eq_iteratedIntegralChart y₁ hβ_pw hβU₁ (lst.take j)
      (htc j) (htw j) ⟨zero_le_one, le_rfl⟩
    change iteratedIntegralList β (List.take j lst) 1 =
      iteratedIntegralChart y₁ (extChartAt 𝓘(ℂ, E) y₁ (β 0))
        (extChartAt 𝓘(ℂ, E) y₁ (β 1)) (List.take j lst) 1 at hR
    rw [hβ0, hβ1] at hR; rw [hR]
  · rfl
  · let seg : ℝ → Y := fun s ↦ γ (t₁ + s * (t₀ - t₁))
    have hseg_pw : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 seg 0 1 :=
      (isPiecewiseContMDiffOn_affine_pos (E := E) (γ := γ) (a := t₀ - t₁) (b := t₁) (u := 0)
        (v := 1) (sub_pos.mpr hgt) (by simpa [add_comm] using hγ.mono ht₁.1 hgt ht₀.2)).congr
        fun s _ ↦ by simp [seg, mul_comm, add_comm]
    let α₂ : ℝ → Y := fun s ↦ e₀.symm (e₀ y₀ + (s : ℂ) • (e₀ z - e₀ y₀))
    have hα₂_pw := chartSeg_isPiecewiseContMDiffOn y₀
      (mem_ball_self (chartBallRadius_pos y₀)) (hr_sub hz.2).1
    have hα₂0 : α₂ 0 = y₀ := by simp [α₂, e₀.left_inv (mem_extChartAt_source y₀)]
    have hα₂1 : α₂ 1 = z := by simp [α₂, e₀.left_inv hz.1]
    have hα₂U₀ : ∀ s ∈ Icc (0 : ℝ) 1, α₂ s ∈ U₀ := fun s hs ↦
      ⟨_, convex_chartBall_mem y₀ (mem_ball_self (chartBallRadius_pos y₀))
        (hr_sub hz.2).1 hs, rfl⟩
    have hjoin : seg 1 = α₂ 0 := by simp [seg, hα₂0, y₀]
    have hcat_pw := isPiecewiseContMDiffOn_pathConcat hseg_pw hα₂_pw hjoin
    have hcatU₀ : ∀ s ∈ Icc (0 : ℝ) 1, pathConcat seg α₂ s ∈ U₀ := fun s hs ↦ by
      change (if s ≤ 1 / 2 then seg (2 * s) else α₂ (2 * s - 1)) ∈ U₀
      split_ifs with h
      · exact hseg _ (by rw [uIcc_of_ge hgt.le]; exact ⟨by nlinarith [hs.1], by nlinarith⟩)
      · exact hα₂U₀ _ ⟨by linarith, by linarith [hs.2]⟩
    symm
    refine chen_monodromy_sum hγ ht₁.1 hgt ht₀.2 hlst_len
      (fun l ↦ iteratedIntegralChart y₁ (extChartAt 𝓘(ℂ, E) y₁ y₁)
        (extChartAt 𝓘(ℂ, E) y₁ z) l 1)
      (fun l ↦ iteratedIntegralChart y₀ (e₀ y₀) (e₀ z) l 1)
      fun k hk ↦ ?_
    have hβ1_eq := iteratedIntegralList_eq_iteratedIntegralChart y₁ hβ_pw hβU₁ (lst.take k)
      (htc k) (htw k) ⟨zero_le_one, le_rfl⟩
    have hβ0_eq := iteratedIntegralList_eq_iteratedIntegralChart y₀ hβ_pw hβU₀ (lst.take k)
      (htc k) (htw k) ⟨zero_le_one, le_rfl⟩
    have hcat_eq := iteratedIntegralList_eq_iteratedIntegralChart y₀ hcat_pw hcatU₀ (lst.take k)
      (htc k) (htw k) ⟨zero_le_one, le_rfl⟩
    change iteratedIntegralList β (List.take k lst) 1 =
      iteratedIntegralChart y₁ (extChartAt 𝓘(ℂ, E) y₁ (β 0))
        (extChartAt 𝓘(ℂ, E) y₁ (β 1)) (List.take k lst) 1 at hβ1_eq
    change iteratedIntegralList β (List.take k lst) 1 =
      iteratedIntegralChart y₀ (e₀ (β 0)) (e₀ (β 1)) (List.take k lst) 1 at hβ0_eq
    change iteratedIntegralList (pathConcat seg α₂) (List.take k lst) 1 =
      iteratedIntegralChart y₀ (e₀ (pathConcat seg α₂ 0)) (e₀ (pathConcat seg α₂ 1))
        (List.take k lst) 1 at hcat_eq
    have hcat0 : pathConcat seg α₂ 0 = y₁ := by rw [pathConcat_zero]; simp [seg, y₁]
    have hcat1 : pathConcat seg α₂ 1 = z := by rw [pathConcat_one, hα₂1]
    rw [hβ0, hβ1] at hβ1_eq hβ0_eq; rw [hcat0, hcat1] at hcat_eq
    have htake_len : (lst.take k).length = k := by simp [lst, hk]
    rw [← hβ1_eq, hβ0_eq, ← hcat_eq,
      iteratedIntegralList_chen_concat hseg_pw hα₂_pw hjoin (lst.take k), htake_len]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [List.take_take, Nat.min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hR := iteratedIntegralList_eq_iteratedIntegralChart y₀ hα₂_pw hα₂U₀ (lst.take j)
      (htc j) (htw j) ⟨zero_le_one, le_rfl⟩
    change iteratedIntegralList α₂ (List.take j lst) 1 =
      iteratedIntegralChart y₀ (e₀ (α₂ 0)) (e₀ (α₂ 1)) (List.take j lst) 1 at hR
    rw [hα₂0, hα₂1] at hR; rw [hR]

/-- Analytic continuation of a vanishing iterated integral germ along any piecewise-`C¹` path `γ`
vanishes at the endpoint `γ 1`. -/
theorem iteratedIntegralGerm_alongPath_eq_zero {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {ι : Type*} {Hsub : ι → Submodule ℂ H}
    (hclosed : ∀ i, ∀ η ∈ Hsub i, IsClosedForm (η : HolomorphicOneForm E Y))
    (hwedge : ∀ i, ∀ η₁ ∈ Hsub i, ∀ η₂ ∈ Hsub i,
      WedgeZero (η₁ : HolomorphicOneForm E Y) (η₂ : HolomorphicOneForm E Y))
    {γ : ℝ → Y} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    {T : ⨁ w : ℕ, subTensorSpace Hsub w} (hT : iteratedIntegralGerm Hsub (γ 0) T = 0) :
    iteratedIntegralGerm Hsub (γ 1) (monodromyOp Hsub hγ ⟨zero_le_one, le_rfl⟩ T) = 0 := by
  let A : Set (Icc (0 : ℝ) 1) :=
    {t | ∀ z ∈ (extChartAt 𝓘(ℂ, E) (γ t.1)).symm '' chartBall E (γ t.1),
      iteratedIntegralLocal (γ t.1) (subTensorToFull Hsub (monodromyOp Hsub hγ t.2 T)) z = 0}
  have hvanish : ∀ (t : Icc (0 : ℝ) 1) {y : Y},
      y ∈ (extChartAt 𝓘(ℂ, E) (γ t.1)).symm '' chartBall E (γ t.1) →
      iteratedIntegralLocal (γ t.1)
        (subTensorToFull Hsub (monodromyOp Hsub hγ t.2 T)) =ᶠ[𝓝 y] 0 →
      t ∈ A := fun t y hy hev z hz ↦ by
    let e := extChartAt 𝓘(ℂ, E) (γ t.1)
    have hmem : y ∈ e.source ∧ e y ∈ chartBall E (γ t.1) := by
      have h := hy; rwa [chartBall_image_eq (E := E) (γ t.1)] at h
    have hzmem : z ∈ e.source ∧ e z ∈ chartBall E (γ t.1) := by
      have h := hz; rwa [chartBall_image_eq (E := E) (γ t.1)] at h
    have hca : Tendsto e.symm (𝓝 (e y)) (𝓝 (e.symm (e y))) :=
      ((continuousOn_extChartAt_symm (γ t.1)).continuousAt
        ((isOpen_extChartAt_target (γ t.1)).mem_nhds
          (ball_chartBallRadius_subset (γ t.1) hmem.2))).tendsto
    have hlim : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by rwa [e.left_inv hmem.1] at hca
    have hzero := eqOn_zero_of_differentiableOn_ball
      (hasFDerivAt_iteratedIntegralLocal hclosed hwedge (γ t.1) (monodromyOp Hsub hγ t.2 T))
      hmem.2 (hlim.eventually hev) (e z) hzmem.2
    rw [e.left_inv hzmem.1] at hzero; exact hzero
  have h0A : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1) ∈ A := by
    refine hvanish ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (self_mem_chartBall_image (γ 0)) ?_
    rw [monodromyOp_zero, LinearMap.id_apply]; exact Filter.Germ.coe_eq.mp hT
  have hnbhd : ∀ t₀ : Icc (0 : ℝ) 1, ∃ δ > 0, ∀ t₁ : Icc (0 : ℝ) 1,
      |t₁.1 - t₀.1| < δ → ∀ s ∈ uIcc t₀.1 t₁.1,
        γ s ∈ (extChartAt 𝓘(ℂ, E) (γ t₀.1)).symm '' chartBall E (γ t₀.1) :=
    fun t₀ ↦ by
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hγ.continuousOn t₀.1 t₀.2).preimage_mem_nhdsWithin
        ((isOpen_chartBall_image (E := E) (γ t₀.1)).mem_nhds
          (self_mem_chartBall_image (E := E) (γ t₀.1))))
    refine ⟨δ, hδ, fun t₁ ht₁ s hs ↦ hδ_sub ⟨?_, uIcc_subset_Icc t₀.2 t₁.2 hs⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    rcases le_total t₀.1 t₁.1 with hle | hle
    · rw [uIcc_of_le hle] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [(abs_lt.mp ht₁).2, hs.2]
    · rw [uIcc_of_ge hle] at hs; rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith [(abs_lt.mp ht₁).1, hs.1]
  have hA_open : IsOpen A := Metric.isOpen_iff.mpr fun t₀ ht₀ ↦ by
    obtain ⟨δ, hδ, hδ_seg⟩ := hnbhd t₀
    refine ⟨δ, hδ, fun t₁ ht₁ ↦ ?_⟩
    have hseg := hδ_seg t₁ (by simpa [Subtype.dist_eq, Real.dist_eq] using ht₁)
    exact hvanish t₁ (self_mem_chartBall_image (γ t₁.1))
      ((monodromy_continuation_eq_nhds hclosed hwedge hγ T t₀.2 t₁.2 hseg).symm.trans
        (Filter.eventually_of_mem ((isOpen_chartBall_image (γ t₀.1)).mem_nhds
          (hseg t₁.1 right_mem_uIcc)) fun z hz ↦ ht₀ z hz))
  have hAc_open : IsOpen Aᶜ := Metric.isOpen_iff.mpr fun t₀ ht₀ ↦ by
    obtain ⟨δ, hδ, hδ_seg⟩ := hnbhd t₀
    refine ⟨δ, hδ, fun t₁ ht₁ ht₁A ↦ ht₀ ?_⟩
    have hseg := hδ_seg t₁ (by simpa [Subtype.dist_eq, Real.dist_eq] using ht₁)
    exact hvanish t₀ (hseg t₁.1 right_mem_uIcc)
      ((monodromy_continuation_eq_nhds hclosed hwedge hγ T t₀.2 t₁.2 hseg).trans
        (Filter.eventually_of_mem ((isOpen_chartBall_image (γ t₁.1)).mem_nhds
          (self_mem_chartBall_image (γ t₁.1))) fun z hz ↦ ht₁A z hz))
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  have h1A : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Icc (0 : ℝ) 1) ∈ A :=
    (IsClopen.eq_univ ⟨isOpen_compl_iff.mp hAc_open, hA_open⟩ ⟨_, h0A⟩) ▸ Set.mem_univ _
  refine Filter.Germ.coe_eq.mpr ?_
  exact Filter.eventually_of_mem
    ((isOpen_chartBall_image (γ 1)).mem_nhds
      (self_mem_chartBall_image (γ 1))) fun z hz ↦ h1A z hz

private lemma eq_zero_of_forall_prefixContract_eq_zero {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {y₀ : Y} (hper : PeriodNondegenerate H y₀) {n : ℕ} {x : ⨂[ℂ]^(n + 1) H}
    (hx : ∀ (γ : ℝ → Y)
      (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1),
      γ 0 = y₀ → γ 1 = y₀ →
        prefixContract hγ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
          (n + 1) n (Nat.le_succ n) x = 0) : x = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ H
  let B₁ := Basis.piTensorProduct (fun _ : Fin (n + 1) ↦ b)
  let B₀ := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  apply B₁.repr.injective; ext q; simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  let p : Fin n → _ := fun j ↦ q j.castSucc
  let s := (B₁.repr x).support.filter (fun r ↦ (fun j : Fin n ↦ r j.castSucc) = p)
  let v : H := ∑ r ∈ s, B₁.repr x r • b (r (Fin.last n))
  have hv0 : v = 0 := Subtype.ext <| hper v v.2 fun γ hγ hγ0 hγ1 ↦ by
    let P : H →ₗ[ℂ] ℂ :=
      { toFun := fun η ↦ iteratedIntegralList γ [(η : HolomorphicOneForm E Y)] 1
        map_add' := fun η₁ η₂ ↦ by
          simp only [iteratedIntegralList_cons, iteratedIntegralList_nil, mul_one,
            Submodule.coe_add, pathPullback_add]
          exact intervalIntegral.integral_add (intervalIntegrable_pathPullback _ hγ)
            (intervalIntegrable_pathPullback _ hγ)
        map_smul' := fun c η ↦ by
          simp only [iteratedIntegralList_cons, iteratedIntegralList_nil, mul_one,
            Submodule.coe_smul_of_tower, pathPullback_smul, smul_eq_mul, RingHom.id_apply]
          exact intervalIntegral.integral_const_mul c _ }
    have hx_sum : x = ∑ r ∈ (B₁.repr x).support, B₁.repr x r • B₁ r := by
      have hlin := B₁.linearCombination_repr x
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      exact hlin.symm
    let h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hB : B₀.repr (prefixContract hγ h1 (n + 1) n (Nat.le_succ n) x) p = P v := by
      conv_lhs => rw [hx_sum]
      have hsum₁ : B₀.repr (prefixContract hγ h1 (n + 1) n (Nat.le_succ n)
            (∑ r ∈ (B₁.repr x).support, B₁.repr x r • B₁ r)) =
          ∑ r ∈ (B₁.repr x).support, B₀.repr
            (prefixContract hγ h1 (n + 1) n (Nat.le_succ n) (B₁.repr x r • B₁ r)) := by
        rw [map_sum, map_sum]
      have hsum₂ : P (∑ r ∈ s, B₁.repr x r • b (r (Fin.last n))) =
          ∑ r ∈ s, P (B₁.repr x r • b (r (Fin.last n))) := map_sum P _ s
      rw [hsum₁, Finset.sum_apply', hsum₂, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, map_smul, Basis.piTensorProduct_apply, prefixContract_tprod]
      have hdrop : (List.ofFn fun j : Fin (n + 1) ↦
          ((b (r j) : H) : HolomorphicOneForm E Y)).drop n =
          [((b (r (Fin.last n)) : H) : HolomorphicOneForm E Y)] :=
        List.ext_getElem (by simp) fun i h1 h2 ↦ by
          have hi : i = 0 := by simp at h2; omega
          subst hi; rw [List.getElem_drop, List.getElem_ofFn]; rfl
      rw [hdrop, map_smul, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
        show PiTensorProduct.tprod ℂ (fun j : Fin n ↦ b (r ⟨j.1, by omega⟩)) =
          B₀ (fun j : Fin n ↦ r j.castSucc) from (Basis.piTensorProduct_apply _ _).symm,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with hrp <;> simp [P, smul_eq_mul]
    change P v = 0
    rw [← hB, hx γ hγ hγ0 hγ1, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hcoef : (b.repr v) (q (Fin.last n)) = 0 := by
    have : b.repr v = 0 := by rw [hv0, LinearEquiv.map_zero]
    rw [this]; rfl
  have hsum_repr : (b.repr v) (q (Fin.last n)) =
      ∑ r ∈ s, (b.repr (B₁.repr x r • b (r (Fin.last n)))) (q (Fin.last n)) := by
    have hrepr : b.repr v = ∑ r ∈ s, b.repr (B₁.repr x r • b (r (Fin.last n))) :=
      map_sum b.repr _ s
    rw [hrepr, Finset.sum_apply']
  rw [hsum_repr] at hcoef
  have hne_last : ∀ r, (fun j : Fin n ↦ r j.castSucc) = p → r ≠ q →
      r (Fin.last n) ≠ q (Fin.last n) := fun r hrp hne heq ↦ hne (funext fun k ↦ by
    cases k using Fin.lastCases with
    | last => exact heq
    | cast j => exact congrFun hrp j)
  have hsingle : ∑ r ∈ s,
      (b.repr (B₁.repr x r • b (r (Fin.last n)))) (q (Fin.last n)) = B₁.repr x q := by
    by_cases hq : q ∈ (B₁.repr x).support
    · rw [Finset.sum_eq_single q]
      · simp [Module.Basis.repr_self]
      · intro r hr hne
        rw [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
          Finsupp.single_eq_of_ne (hne_last r (Finset.mem_filter.mp hr).2 hne).symm, smul_zero]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hq, rfl⟩)).elim
    · rw [Finsupp.notMem_support_iff.mp hq, Finset.sum_eq_zero]
      intro r hr
      have hne : r ≠ q := fun heq ↦ hq (heq ▸ (Finset.mem_filter.mp hr).1)
      rw [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_of_ne (hne_last r (Finset.mem_filter.mp hr).2 hne).symm, smul_zero]
  rw [← hsingle]; exact hcoef

/-- **Unipotent monodromy injectivity**: if `H` is period-nondegenerate at `y₀` and each `Hsub i`
consists of closed, pairwise wedge-zero holomorphic `1`-forms, then `iteratedIntegralGerm Hsub y₀`
is injective. -/
theorem iteratedIntegralGerm_injective_of_periodNondegenerate
    {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*} {Hsub : ι → Submodule ℂ H}
    (hclosed : ∀ i, ∀ η ∈ Hsub i, IsClosedForm (η : HolomorphicOneForm E Y))
    (hwedge : ∀ i, ∀ η₁ ∈ Hsub i, ∀ η₂ ∈ Hsub i,
      WedgeZero (η₁ : HolomorphicOneForm E Y) (η₂ : HolomorphicOneForm E Y))
    (y₀ : Y) (hper : PeriodNondegenerate H y₀) :
    Function.Injective (iteratedIntegralGerm Hsub y₀) := by
  classical
  rw [injective_iff_map_eq_zero]
  suffices hbound : ∀ (N : ℕ) (T : ⨁ w : ℕ, subTensorSpace Hsub w),
      (∀ w > N, T w = 0) → iteratedIntegralGerm Hsub y₀ T = 0 → T = 0 from
    fun T hT ↦ hbound (T.support.sup id) T (fun w hw ↦ DFinsupp.notMem_support_iff.mp fun hm ↦
      not_le.mpr hw (Finset.le_sup (f := id) hm)) hT
  intro N
  induction N with
  | zero =>
    intro T hT0 hgerm
    have hat0 : iteratedIntegralLocal y₀ (subTensorToFull Hsub T) y₀ = 0 :=
      (Filter.Germ.coe_eq.mp hgerm).self_of_nhds
    have hT_eq : T = DirectSum.of (fun w ↦ subTensorSpace Hsub w) 0 (T 0) := by
      refine DirectSum.ext fun w ↦ ?_; cases w with
      | zero => simp [DirectSum.of_eq_same]
      | succ k =>
        rw [hT0 (k + 1) (Nat.succ_pos k), DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero k)]
    let e0 := PiTensorProduct.isEmptyEquiv (Fin 0) (R := ℂ) (s := fun _ ↦ H)
    have h0 : (T 0 : ⨂[ℂ]^0 H) =
        e0 (T 0 : ⨂[ℂ]^0 H) • PiTensorProduct.tprod ℂ Fin.elim0 := by
      have hsym := (e0.symm_apply_apply (T 0 : ⨂[ℂ]^0 H)).symm
      rw [PiTensorProduct.isEmptyEquiv_symm_apply] at hsym
      exact hsym.trans (congrArg (e0 (T 0 : ⨂[ℂ]^0 H) • PiTensorProduct.tprod ℂ ·)
        (funext fun i ↦ Fin.elim0 i))
    have hfull : subTensorToFull Hsub T = e0 (T 0 : ⨂[ℂ]^0 H) •
        DirectSum.of (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) 0
          (PiTensorProduct.tprod ℂ Fin.elim0) := by
      rw [hT_eq, subTensorToFull_of, h0, map_smul, PiTensorProduct.map_tprod]
      change (DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) 0) _ = _
      rw [map_smul, DirectSum.lof_eq_of]
      congr 2; exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i ↦ Fin.elim0 i)
    rw [hfull, map_smul, Pi.smul_apply, smul_eq_mul,
      iteratedIntegralLocal_of_mem (self_mem_chartBall_image y₀)] at hat0
    have hnil : iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ y₀)
        (extChartAt 𝓘(ℂ, E) y₀ y₀)
        (List.ofFn (Fin.elim0 : Fin 0 → HolomorphicOneForm E Y)) 1 = 1 := rfl
    rw [hnil, mul_one] at hat0
    have hT0_zero : T 0 = 0 := Subtype.ext (by rw [h0, hat0, zero_smul]; rfl)
    rw [hT_eq, hT0_zero, map_zero]
  | succ n ih =>
    intro T hTN hgerm
    have htop : T (n + 1) = 0 := Subtype.ext <| eq_zero_of_forall_prefixContract_eq_zero hper
      fun γ hγ hγ0 hγ1 ↦ by
        have hcont : iteratedIntegralGerm Hsub y₀
            (monodromyOp Hsub hγ ⟨zero_le_one, le_rfl⟩ T) = 0 := by
          have h := iteratedIntegralGerm_alongPath_eq_zero hclosed hwedge hγ (hγ0.symm ▸ hgerm)
          rwa [hγ1] at h
        have hdiff_germ : iteratedIntegralGerm Hsub y₀
            (monodromyOp Hsub hγ ⟨zero_le_one, le_rfl⟩ T - T) = 0 := by
          rw [map_sub, hcont, hgerm, sub_self]
        obtain ⟨hge, hcoeff⟩ := monodromyOp_coeff hγ ⟨zero_le_one, le_rfl⟩ T (n + 1) hTN
        have hdiff_zero := ih _ (fun w hw ↦ hge w hw) hdiff_germ
        rw [← hcoeff n rfl, hdiff_zero, DirectSum.zero_apply, Submodule.coe_zero]
    exact ih T (fun w hw ↦ by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hw) with rfl | hgt
      · exact htop
      · exact hTN w hgt) hgerm

/-- **Sharpness counterexample on `ℂ`**: with `H = span {dz, z dz}` on `Y = ℂ`, every form is
closed and every pair satisfies `WedgeZero`, yet `PeriodNondegenerate H 0` fails and
`iteratedIntegralGerm` is not injective (`II_ℂ^0(z dz) = II_ℂ^0(dz ⊗ dz)`). -/
theorem iteratedIntegralGerm_not_injective_of_trivial_periods :
    let H : Submodule ℂ (HolomorphicOneForm ℂ ℂ) := Submodule.span ℂ {dzForm, zdzForm}
    let Hsub : Unit → Submodule ℂ H := fun _ ↦ ⊤
    (∀ i, ∀ η ∈ Hsub i, IsClosedForm (η : HolomorphicOneForm ℂ ℂ)) ∧
    (∀ i, ∀ η₁ ∈ Hsub i, ∀ η₂ ∈ Hsub i,
      WedgeZero (η₁ : HolomorphicOneForm ℂ ℂ) (η₂ : HolomorphicOneForm ℂ ℂ)) ∧
    ¬ PeriodNondegenerate H 0 ∧
    ¬ Function.Injective (iteratedIntegralGerm Hsub (0 : ℂ)) := by
  classical
  let H : Submodule ℂ (HolomorphicOneForm ℂ ℂ) := Submodule.span ℂ {dzForm, zdzForm}
  let Hsub : Unit → Submodule ℂ H := fun _ ↦ ⊤
  have hdz_mem : dzForm ∈ H := Submodule.subset_span (by simp)
  have hzdz_mem : zdzForm ∈ H := Submodule.subset_span (by simp)
  have hdz_ch : ∀ w v : ℂ, dzForm.inChartAt (0 : ℂ) w v = v := fun w v ↦ by
    change dzForm ((extChartAt 𝓘(ℂ, ℂ) (0 : ℂ)).symm w)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) (0 : ℂ)).symm w
        ((tangentSpaceCastModel 𝓘(ℂ, ℂ) w).symm v)) = v
    rw [dzForm_apply]; simp [mfderiv_id]; rfl
  have hzdz_ch : ∀ w v : ℂ, zdzForm.inChartAt (0 : ℂ) w v = w * v := fun w v ↦ by
    change zdzForm ((extChartAt 𝓘(ℂ, ℂ) (0 : ℂ)).symm w)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) (0 : ℂ)).symm w
        ((tangentSpaceCastModel 𝓘(ℂ, ℂ) w).symm v)) = w * v
    have hid : ⇑(extChartAt 𝓘(ℂ, ℂ) (0 : ℂ)).symm = id := rfl
    rw [zdzForm_apply, hid]
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun _ η _ ↦ isClosedForm_of_finrank_le_one (by simp) _,
    fun _ η₁ _ η₂ _ ↦ wedgeZero_of_finrank_le_one (by simp) _ _, ?_, ?_⟩
  · intro hper
    refine dzForm_ne_zero (hper dzForm hdz_mem fun γ hγ hγ0 hγ1 ↦ ?_)
    have hpiece : ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
        TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 γ a b →
        ∫ s in a..b, pathPullback γ dzForm s = γ b - γ a := fun a b ha hab hb hseg ↦
      hseg.induction_on (P := fun u v ↦ 0 ≤ u → v ≤ 1 →
          ∫ s in u..v, pathPullback γ dzForm s = γ v - γ u)
        (fun u v huv hp _ _ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le
          hp.continuousOn (fun s hs ↦ by
            have hmd := (hp.mdifferentiableOn one_ne_zero s
              (Ioo_subset_Icc_self hs)).mdifferentiableAt (Icc_mem_nhds hs.1 hs.2)
            rw [pathPullback_eq_inChartAt (0 : ℂ) dzForm hmd (by simp), hdz_ch]
            exact hmd.differentiableAt.hasDerivAt)
          (intervalIntegrable_pathPullback_of_contMDiffOn dzForm huv hp))
        (fun u v w huv hvw ih1 ih2 hu hw ↦ by
          have hint := intervalIntegrable_pathPullback dzForm hγ
          have hsub : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
              IntervalIntegrable (pathPullback γ dzForm) volume x y := fun x y hx hy ↦
            hint.mono_set (uIcc_subset_uIcc (by simpa [uIcc_of_le zero_le_one] using hx)
              (by simpa [uIcc_of_le zero_le_one] using hy))
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hsub u v ⟨hu, by linarith⟩ ⟨by linarith, by linarith⟩)
            (hsub v w ⟨by linarith, by linarith⟩ ⟨by linarith, hw⟩),
            ih1 hu (by linarith), ih2 (by linarith) hw]; ring) ha hb
    rw [iteratedIntegralList_cons]
    have hnil : ∀ s, iteratedIntegralList γ ([] : List (HolomorphicOneForm ℂ ℂ)) s = 1 :=
      fun _ ↦ rfl
    simp_rw [hnil, mul_one]
    simpa [hγ0, hγ1] using hpiece 0 1 le_rfl zero_lt_one le_rfl hγ
  · intro hinj
    let e1 : ⨂[ℂ]^1 H := PiTensorProduct.tprod ℂ ![⟨zdzForm, hzdz_mem⟩]
    let e2 : ⨂[ℂ]^2 H :=
      PiTensorProduct.tprod ℂ ![⟨dzForm, hdz_mem⟩, ⟨dzForm, hdz_mem⟩]
    have he1 : e1 ∈ subTensorSpace Hsub 1 := Submodule.mem_iSup_of_mem ()
      ⟨PiTensorProduct.tprod ℂ ![⟨⟨zdzForm, hzdz_mem⟩, trivial⟩], by
        simp only [PiTensorProduct.map_tprod]; congr 1; ext i; fin_cases i; rfl⟩
    have he2 : e2 ∈ subTensorSpace Hsub 2 := Submodule.mem_iSup_of_mem ()
      ⟨PiTensorProduct.tprod ℂ
          ![⟨⟨dzForm, hdz_mem⟩, trivial⟩, ⟨⟨dzForm, hdz_mem⟩, trivial⟩], by
        simp only [PiTensorProduct.map_tprod]; congr 1; ext i; fin_cases i <;> rfl⟩
    let T₁ : ⨁ w : ℕ, subTensorSpace Hsub w := DirectSum.of _ 1 ⟨e1, he1⟩
    let T₂ : ⨁ w : ℕ, subTensorSpace Hsub w := DirectSum.of _ 2 ⟨e2, he2⟩
    have hT_eq : iteratedIntegralGerm Hsub (0 : ℂ) T₁ =
        iteratedIntegralGerm Hsub (0 : ℂ) T₂ := by
      refine Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem
        ((isOpen_chartBall_image (E := ℂ) (0 : ℂ)).mem_nhds
          (self_mem_chartBall_image (E := ℂ) (0 : ℂ))) fun z hz ↦ ?_)
      have hf1 : subTensorToFull Hsub T₁ =
          DirectSum.of (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm ℂ ℂ)) 1
            (PiTensorProduct.tprod ℂ ![zdzForm]) := by
        rw [show T₁ = DirectSum.of _ 1 ⟨e1, he1⟩ from rfl, subTensorToFull_of]
        simp only [e1, PiTensorProduct.map_tprod]
        exact congrArg (DirectSum.of (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm ℂ ℂ)) 1)
          (congrArg (PiTensorProduct.tprod ℂ) (funext fun i ↦ by fin_cases i; rfl))
      have hf2 : subTensorToFull Hsub T₂ =
          DirectSum.of (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm ℂ ℂ)) 2
            (PiTensorProduct.tprod ℂ ![dzForm, dzForm]) := by
        rw [show T₂ = DirectSum.of _ 2 ⟨e2, he2⟩ from rfl, subTensorToFull_of]
        simp only [e2, PiTensorProduct.map_tprod]
        exact congrArg (DirectSum.of (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm ℂ ℂ)) 2)
          (congrArg (PiTensorProduct.tprod ℂ) (funext fun i ↦ by fin_cases i <;> rfl))
      change iteratedIntegralLocal (0 : ℂ) (subTensorToFull Hsub T₁) z =
        iteratedIntegralLocal (0 : ℂ) (subTensorToFull Hsub T₂) z
      rw [hf1, hf2, iteratedIntegralLocal_of_mem hz, iteratedIntegralLocal_of_mem hz]
      have hlist1 : List.ofFn (![zdzForm] : Fin 1 → HolomorphicOneForm ℂ ℂ) = [zdzForm] := rfl
      have hlist2 : List.ofFn (![dzForm, dzForm] : Fin 2 → HolomorphicOneForm ℂ ℂ) =
          [dzForm, dzForm] := rfl
      have he0 : extChartAt 𝓘(ℂ, ℂ) (0 : ℂ) (0 : ℂ) = 0 := rfl
      have hez : extChartAt 𝓘(ℂ, ℂ) (0 : ℂ) z = z := rfl
      rw [hlist1, hlist2, he0, hez]
      change (∫ s in (0 : ℝ)..1, zdzForm.inChartAt 0 (0 + (s : ℂ) • (z - 0)) (z - 0) * 1) =
        ∫ s in (0 : ℝ)..1, dzForm.inChartAt 0 (0 + (s : ℂ) • (z - 0)) (z - 0) *
          (∫ u in (0 : ℝ)..s, dzForm.inChartAt 0 (0 + (u : ℂ) • (z - 0)) (z - 0) * 1)
      simp only [hdz_ch, hzdz_ch, zero_add, sub_zero, smul_eq_mul, mul_one,
        intervalIntegral.integral_const, Complex.real_smul]
      congr 1; funext s; ring
    have h1 := congrArg
      (fun S : ⨁ w : ℕ, subTensorSpace Hsub w ↦ (S 1 : ⨂[ℂ]^1 H)) (hinj hT_eq)
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne (2 : ℕ) (1 : ℕ) _ (by decide),
      Submodule.coe_zero] at h1
    have hne : e1 ≠ 0 := fun h ↦ zdzForm_ne_zero (by
      have hmap := congrArg (PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin ℂ 1 ℂ) |>.comp
        (PiTensorProduct.map fun _ : Fin 1 ↦
          { toFun := fun η : H ↦ (η : HolomorphicOneForm ℂ ℂ) 1
              ((tangentSpaceCastModel 𝓘(ℂ, ℂ) 1).symm 1)
            map_add' := fun _ _ ↦ by simp
            map_smul' := fun _ _ ↦ by simp })) h
      simp [e1] at hmap)
    exact hne h1

end UnipotentMonodromy

end Complex
