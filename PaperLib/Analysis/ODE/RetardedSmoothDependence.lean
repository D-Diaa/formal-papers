module
public import PaperLib.Analysis.ODE.RetardedWellPosedness
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Smooth Dependence on Initial History for Nonautonomous Retarded Equations

Smooth-vector-field spaces `C^{0,k}_b(Ω, E)` and Banach-space `C^k` smooth dependence on initial
history `u ∈ C(Set.Icc (-τ) 0, E)` (`1 ≤ k ≤ ∞`) for nonautonomous retarded functional differential
equations `y'(t) = F (t, historySlice τ y t)` (`τ ≥ 0`).

## Main declarations

* `ODE.IsContDiffBoundedSnd`: the space `C^{0,k}_b(Ω, E)` of jointly continuous vector fields
  `F : ℝ × C(Icc (-τ) 0, E) → E` that are `C^k` in the history variable on vertical slices with
  jointly continuous, uniformly bounded spatial Fréchet derivatives of orders `1 ≤ j ≤ k`.
* `ODE.IsContDiffBoundedSnd.exists_norm_fderiv_le`,
  `ODE.IsContDiffBoundedSnd.isCompactLipschitzSnd`,
  `ODE.IsContDiffBoundedSnd.isWeaklyNonlinearWith_of_convex_snd`,
  `ODE.IsContDiffBoundedSnd.isWeaklyNonlinear_of_convex_snd`: Lipschitz and weak-nonlinearity
  consequences for `1 ≤ k`.
* `ODE.exists_isOpen_contDiffOn_isNonautRetardedSolOn`: finite-horizon continuation and `C^k`
  smooth dependence of solutions, path maps, pointwise evaluations, and history slices via the
  Banach-space implicit function theorem applied to the glued Volterra equation.
* `ODE.exists_local_contDiffOn_of_isContDiffBoundedSnd`: local existence, uniqueness, and `C^k`
  smooth dependence on initial history around any `(t₀, u₀) ∈ Ω`.
* `ODE.contDiff_nonautRetardedSol`, `ODE.contDiff_historySlice_nonautRetardedSol`: global `C^k`
  smooth dependence of `ODE.nonautRetardedSol` and its history slices on `u`.
* `ODE.exists_variational_isNonautRetardedSolOn`, `ODE.norm_fderiv_isNonautRetardedSolOn_le`,
  `ODE.exists_variational_nonautRetardedSol`, `ODE.norm_fderiv_nonautRetardedSol_le`:
  linearized variational retarded equation and exponential Grönwall bound on the Fréchet
  derivative with respect to initial history.
* `ODE.isContDiffBoundedSnd_eval_neg_tau`, `ODE.contDiff_infty_nonautRetardedSol_eval_neg_tau`,
  `ODE.not_isContDiffBoundedSnd_sq_eval_zero`, `ODE.isContDiffBoundedSnd_sq_eval_zero_ball`:
  non-vacuity and sharpness witnesses.
-/

public section

open Filter Function MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff NNReal Topology

universe u

namespace ODE

local notation "H[" τ ", " E "]" => C(Icc (-τ) 0, E)

private abbrev zIcc {τ : ℝ} (hτ : 0 ≤ τ) : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩

section SpaceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ}

/-- Jointly continuous vector field `F : ℝ × C(Icc (-τ) 0, E) → E` that is `C^k` in the history
variable on vertical slices `{v | (p.1, v) ∈ Ω}` with jointly continuous, uniformly bounded spatial
Fréchet derivatives of orders `1 ≤ j ≤ k` on `Ω`. -/
def IsContDiffBoundedSnd (k : ℕ∞) (Ω : Set (ℝ × H[τ, E])) (F : ℝ × H[τ, E] → E) : Prop :=
  ContinuousOn F Ω ∧
    (∀ p ∈ Ω, ContDiffWithinAt ℝ k (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2) ∧
    ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k →
      ContinuousOn (fun p : ℝ × H[τ, E] ↦
        iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2) Ω ∧
      ∃ M ≥ 0, ∀ p ∈ Ω,
        ‖iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2‖ ≤ M

@[grind =]
theorem isContDiffBoundedSnd_iff (k : ℕ∞) (Ω : Set (ℝ × H[τ, E])) (F : ℝ × H[τ, E] → E) :
    IsContDiffBoundedSnd k Ω F ↔
      ContinuousOn F Ω ∧
        (∀ p ∈ Ω, ContDiffWithinAt ℝ k (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2) ∧
        ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k →
          ContinuousOn (fun p : ℝ × H[τ, E] ↦
            iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2) Ω ∧
          ∃ M ≥ 0, ∀ p ∈ Ω,
            ‖iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2‖ ≤ M :=
  Iff.rfl

theorem isContDiffBoundedSnd_iff_of_isOpen_snd {k : ℕ∞} {Ω : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hΩ : ∀ p ∈ Ω, IsOpen {v | (p.1, v) ∈ Ω}) :
    IsContDiffBoundedSnd k Ω F ↔
      ContinuousOn F Ω ∧
        (∀ p ∈ Ω, ContDiffAt ℝ k (fun v ↦ F (p.1, v)) p.2) ∧
        ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k →
          ContinuousOn (fun p : ℝ × H[τ, E] ↦
            iteratedFDeriv ℝ j (fun v ↦ F (p.1, v)) p.2) Ω ∧
          ∃ M ≥ 0, ∀ p ∈ Ω, ‖iteratedFDeriv ℝ j (fun v ↦ F (p.1, v)) p.2‖ ≤ M := by
  have hcd : (∀ p ∈ Ω, ContDiffWithinAt ℝ k (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2) ↔
      (∀ p ∈ Ω, ContDiffAt ℝ k (fun v ↦ F (p.1, v)) p.2) :=
    forall₂_congr fun p hp ↦ contDiffWithinAt_iff_contDiffAt ((hΩ p hp).mem_nhds hp)
  have heq (j : ℕ) {p} (hp : p ∈ Ω) :
      iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2 =
        iteratedFDeriv ℝ j (fun v ↦ F (p.1, v)) p.2 :=
    iteratedFDerivWithin_of_isOpen j (hΩ p hp) hp
  have hit (j : ℕ) :
      (ContinuousOn (fun p : ℝ × H[τ, E] ↦
        iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2) Ω ∧
      ∃ M ≥ 0, ∀ p ∈ Ω,
        ‖iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2‖ ≤ M) ↔
      (ContinuousOn (fun p : ℝ × H[τ, E] ↦ iteratedFDeriv ℝ j (fun v ↦ F (p.1, v)) p.2) Ω ∧
      ∃ M ≥ 0, ∀ p ∈ Ω, ‖iteratedFDeriv ℝ j (fun v ↦ F (p.1, v)) p.2‖ ≤ M) :=
    and_congr (continuousOn_congr fun _ hp ↦ heq j hp) <|
      exists_congr fun _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun _ hp ↦ by rw [heq j hp]
  exact and_congr_right fun _ ↦ and_congr hcd <| forall₃_congr fun j _ _ ↦ hit j

theorem isContDiffBoundedSnd_iff_of_isOpen {k : ℕ∞} {Ω : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hΩ : IsOpen Ω) :
    IsContDiffBoundedSnd k Ω F ↔
      ContinuousOn F Ω ∧
        (∀ p ∈ Ω, ContDiffAt ℝ k (fun v ↦ F (p.1, v)) p.2) ∧
        ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k →
          ContinuousOn (fun p : ℝ × H[τ, E] ↦
            iteratedFDeriv ℝ j (fun v ↦ F (p.1, v)) p.2) Ω ∧
          ∃ M ≥ 0, ∀ p ∈ Ω, ‖iteratedFDeriv ℝ j (fun v ↦ F (p.1, v)) p.2‖ ≤ M :=
  isContDiffBoundedSnd_iff_of_isOpen_snd fun _ _ ↦
    hΩ.preimage (continuous_const.prodMk continuous_id)

theorem isContDiffBoundedSnd_univ_iff {k : ℕ∞} {F : ℝ × H[τ, E] → E} :
    IsContDiffBoundedSnd k univ F ↔
      Continuous F ∧
        (∀ t : ℝ, ContDiff ℝ k (fun v ↦ F (t, v))) ∧
        ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k →
          Continuous (fun p : ℝ × H[τ, E] ↦
            iteratedFDeriv ℝ j (fun v ↦ F (p.1, v)) p.2) ∧
          ∃ M ≥ 0, ∀ p : ℝ × H[τ, E], ‖iteratedFDeriv ℝ j (fun v ↦ F (p.1, v)) p.2‖ ≤ M := by
  rw [isContDiffBoundedSnd_iff_of_isOpen isOpen_univ]
  simp only [continuousOn_univ, mem_univ, forall_true_left, Prod.forall]
  refine and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  exact ⟨fun h t ↦ contDiff_iff_contDiffAt.mpr (h t), fun h t v ↦ (h t).contDiffAt⟩

theorem IsContDiffBoundedSnd.of_le {k₁ k₂ : ℕ∞} {Ω : Set (ℝ × H[τ, E])} {F : ℝ × H[τ, E] → E}
    (hF : IsContDiffBoundedSnd k₂ Ω F) (hle : k₁ ≤ k₂) : IsContDiffBoundedSnd k₁ Ω F :=
  ⟨hF.1, fun p hp ↦ (hF.2.1 p hp).of_le (by exact_mod_cast hle),
    fun j hj₁ hjk ↦ hF.2.2 j hj₁ (hjk.trans hle)⟩

theorem IsContDiffBoundedSnd.mono_of_isOpen_snd {k : ℕ∞} {Ω₁ Ω₂ : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hF : IsContDiffBoundedSnd k Ω₂ F) (hsub : Ω₁ ⊆ Ω₂)
    (hΩ₁ : ∀ p ∈ Ω₁, IsOpen {v | (p.1, v) ∈ Ω₁})
    (hΩ₂ : ∀ p ∈ Ω₂, IsOpen {v | (p.1, v) ∈ Ω₂}) :
    IsContDiffBoundedSnd k Ω₁ F := by
  rw [isContDiffBoundedSnd_iff_of_isOpen_snd hΩ₁]
  rw [isContDiffBoundedSnd_iff_of_isOpen_snd hΩ₂] at hF
  refine ⟨hF.1.mono hsub, fun p hp ↦ hF.2.1 p (hsub hp), fun j hj₁ hjk ↦ ?_⟩
  obtain ⟨hc, M, hM, hbd⟩ := hF.2.2 j hj₁ hjk
  exact ⟨hc.mono hsub, M, hM, fun p hp ↦ hbd p (hsub hp)⟩

theorem IsContDiffBoundedSnd.add {k : ℕ∞} {Ω : Set (ℝ × H[τ, E])} {F G : ℝ × H[τ, E] → E}
    (hΩ : ∀ p ∈ Ω, UniqueDiffOn ℝ {v | (p.1, v) ∈ Ω})
    (hF : IsContDiffBoundedSnd k Ω F) (hG : IsContDiffBoundedSnd k Ω G) :
    IsContDiffBoundedSnd k Ω (F + G) := by
  refine ⟨hF.1.add hG.1, fun p hp ↦ (hF.2.1 p hp).add (hG.2.1 p hp), fun j hj₁ hjk ↦ ?_⟩
  obtain ⟨hcF, M₁, hM₁, hbdF⟩ := hF.2.2 j hj₁ hjk
  obtain ⟨hcG, M₂, hM₂, hbdG⟩ := hG.2.2 j hj₁ hjk
  have heq {p} (hp : p ∈ Ω) :
      iteratedFDerivWithin ℝ j (fun v ↦ (F + G) (p.1, v)) {v | (p.1, v) ∈ Ω} p.2 =
        iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2 +
        iteratedFDerivWithin ℝ j (fun v ↦ G (p.1, v)) {v | (p.1, v) ∈ Ω} p.2 :=
    iteratedFDerivWithin_add_apply ((hF.2.1 p hp).of_le (by exact_mod_cast hjk))
      ((hG.2.1 p hp).of_le (by exact_mod_cast hjk)) (hΩ p hp) hp
  refine ⟨(hcF.add hcG).congr fun _ hp ↦ heq hp, M₁ + M₂, add_nonneg hM₁ hM₂, fun p hp ↦ ?_⟩
  rw [heq hp]
  exact (norm_add_le _ _).trans (add_le_add (hbdF p hp) (hbdG p hp))

theorem IsContDiffBoundedSnd.neg {k : ℕ∞} {Ω : Set (ℝ × H[τ, E])} {F : ℝ × H[τ, E] → E}
    (hΩ : ∀ p ∈ Ω, UniqueDiffOn ℝ {v | (p.1, v) ∈ Ω})
    (hF : IsContDiffBoundedSnd k Ω F) : IsContDiffBoundedSnd k Ω (-F) := by
  refine ⟨hF.1.neg, fun p hp ↦ (hF.2.1 p hp).neg, fun j hj₁ hjk ↦ ?_⟩
  obtain ⟨hcF, M, hM, hbdF⟩ := hF.2.2 j hj₁ hjk
  have heq {p} (hp : p ∈ Ω) :
      iteratedFDerivWithin ℝ j (fun v ↦ (-F) (p.1, v)) {v | (p.1, v) ∈ Ω} p.2 =
        -iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2 :=
    iteratedFDerivWithin_neg_apply (hΩ p hp) hp
  refine ⟨hcF.neg.congr fun _ hp ↦ heq hp, M, hM, fun p hp ↦ ?_⟩
  rw [heq hp, norm_neg]
  exact hbdF p hp

theorem IsContDiffBoundedSnd.sub {k : ℕ∞} {Ω : Set (ℝ × H[τ, E])} {F G : ℝ × H[τ, E] → E}
    (hΩ : ∀ p ∈ Ω, UniqueDiffOn ℝ {v | (p.1, v) ∈ Ω})
    (hF : IsContDiffBoundedSnd k Ω F) (hG : IsContDiffBoundedSnd k Ω G) :
    IsContDiffBoundedSnd k Ω (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hΩ (hG.neg hΩ)

theorem IsContDiffBoundedSnd.const_smul {k : ℕ∞} {Ω : Set (ℝ × H[τ, E])} {F : ℝ × H[τ, E] → E}
    (hΩ : ∀ p ∈ Ω, UniqueDiffOn ℝ {v | (p.1, v) ∈ Ω}) (c : ℝ)
    (hF : IsContDiffBoundedSnd k Ω F) : IsContDiffBoundedSnd k Ω (c • F) := by
  refine ⟨hF.1.const_smul c, fun p hp ↦ (hF.2.1 p hp).const_smul c, fun j hj₁ hjk ↦ ?_⟩
  obtain ⟨hcF, M, hM, hbdF⟩ := hF.2.2 j hj₁ hjk
  have heq {p} (hp : p ∈ Ω) :
      iteratedFDerivWithin ℝ j (fun v ↦ (c • F) (p.1, v)) {v | (p.1, v) ∈ Ω} p.2 =
        c • iteratedFDerivWithin ℝ j (fun v ↦ F (p.1, v)) {v | (p.1, v) ∈ Ω} p.2 :=
    iteratedFDerivWithin_const_smul_apply
      ((hF.2.1 p hp).of_le (by exact_mod_cast hjk)) (hΩ p hp) hp
  refine ⟨(hcF.const_smul c).congr fun _ hp ↦ heq hp, |c| * M, mul_nonneg (abs_nonneg c) hM,
    fun p hp ↦ ?_⟩
  rw [heq hp, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbdF p hp) (abs_nonneg c)

theorem isContDiffBoundedSnd_const (k : ℕ∞) (Ω : Set (ℝ × H[τ, E])) (c : E) :
    IsContDiffBoundedSnd k Ω (fun _ ↦ c) := by
  refine ⟨continuousOn_const, fun _ _ ↦ contDiffWithinAt_const, fun j hj₁ _ ↦ ?_⟩
  have hne : j ≠ 0 := by omega
  simp only [iteratedFDerivWithin_const_of_ne hne c, Pi.zero_apply, continuousOn_const, norm_zero,
    true_and]
  exact ⟨0, le_rfl, fun _ _ ↦ le_rfl⟩

theorem isContDiffBoundedSnd_timeClampField {k : ℕ∞} {a b : ℝ} (hab : a ≤ b)
    {U : Set H[τ, E]} (hU : IsOpen U) {F : ℝ × H[τ, E] → E}
    (hF : IsContDiffBoundedSnd k (Icc a b ×ˢ U) F) :
    IsContDiffBoundedSnd k (univ ×ˢ U) (timeClampField a b F) := by
  have hS₁ : ∀ p ∈ (Icc a b ×ˢ U : Set (ℝ × H[τ, E])),
      IsOpen {v | (p.1, v) ∈ (Icc a b ×ˢ U : Set (ℝ × H[τ, E]))} := fun p hp ↦ by
    simpa [hp.1] using hU
  have hS₂ : ∀ p ∈ (univ ×ˢ U : Set (ℝ × H[τ, E])),
      IsOpen {v | (p.1, v) ∈ (univ ×ˢ U : Set (ℝ × H[τ, E]))} := fun p _ ↦ by
    simpa using hU
  rw [isContDiffBoundedSnd_iff_of_isOpen_snd hS₁] at hF
  rw [isContDiffBoundedSnd_iff_of_isOpen_snd hS₂]
  let clampMap : ℝ × H[τ, E] → ℝ × H[τ, E] := fun p ↦ (timeClamp a b p.1, p.2)
  have hπc : Continuous clampMap :=
    ((continuous_timeClamp a b).comp continuous_fst).prodMk continuous_snd
  have hπm : MapsTo clampMap (univ ×ˢ U) (Icc a b ×ˢ U) :=
    fun p hp ↦ ⟨timeClamp_mem_Icc hab p.1, hp.2⟩
  refine ⟨hF.1.comp hπc.continuousOn hπm, fun p hp ↦ hF.2.1 (clampMap p) (hπm hp),
    fun j hj₁ hjk ↦ ?_⟩
  obtain ⟨hc, M, hM, hbd⟩ := hF.2.2 j hj₁ hjk
  exact ⟨hc.comp hπc.continuousOn hπm, M, hM, fun p hp ↦ hbd (clampMap p) (hπm hp)⟩

theorem IsContDiffBoundedSnd.continuousOn_fderiv_snd {k : ℕ∞} {Ω : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hΩ : ∀ p ∈ Ω, IsOpen {v | (p.1, v) ∈ Ω}) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k Ω F) :
    ContinuousOn (fun p : ℝ × H[τ, E] ↦ fderiv ℝ (fun v ↦ F (p.1, v)) p.2) Ω := by
  rw [isContDiffBoundedSnd_iff_of_isOpen_snd hΩ] at hF
  have h1 := (hF.2.2 1 le_rfl hk).1
  have hfun : (fun p : ℝ × H[τ, E] ↦ fderiv ℝ (fun v ↦ F (p.1, v)) p.2) =
      (continuousMultilinearCurryFin1 ℝ H[τ, E] E) ∘
        (fun p : ℝ × H[τ, E] ↦ iteratedFDeriv ℝ 1 (fun v ↦ F (p.1, v)) p.2) := by
    ext p v; simp [continuousMultilinearCurryFin1_apply]
  rw [hfun]
  exact (continuousMultilinearCurryFin1 ℝ H[τ, E] E).continuous.comp_continuousOn h1

theorem IsContDiffBoundedSnd.exists_norm_fderiv_le {k : ℕ∞} {Ω : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hΩ : ∀ p ∈ Ω, IsOpen {v | (p.1, v) ∈ Ω}) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k Ω F) :
    ∃ M ≥ 0, ∀ p ∈ Ω, ‖fderiv ℝ (fun v ↦ F (p.1, v)) p.2‖ ≤ M := by
  rw [isContDiffBoundedSnd_iff_of_isOpen_snd hΩ] at hF
  obtain ⟨_, M, hM, hbd⟩ := hF.2.2 1 le_rfl hk
  exact ⟨M, hM, fun p hp ↦ by rw [← norm_iteratedFDeriv_one]; exact hbd p hp⟩

theorem IsContDiffBoundedSnd.isCompactLipschitzSnd {k : ℕ∞} {Ω : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hΩ : IsOpen Ω) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k Ω F) : IsCompactLipschitzSnd Ω F := by
  have hΩs : ∀ p ∈ Ω, IsOpen {v | (p.1, v) ∈ Ω} :=
    fun p _ ↦ hΩ.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM, hbd⟩ := hF.exists_norm_fderiv_le hΩs hk
  have hcd := ((isContDiffBoundedSnd_iff_of_isOpen hΩ).mp hF).2.1
  rw [isCompactLipschitzSnd_iff_locally_lipschitz hΩ hF.1]
  intro p hp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  refine ⟨δ, hδ, max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), hball,
    fun t u v hu hv ↦ ?_⟩
  rw [← ball_prod_same] at hu hv hball
  have hk' : (k : ℕ∞ω) ≠ 0 := by
    intro h
    have hk0 : k = 0 := by exact_mod_cast h
    subst hk0
    simp at hk
  have hdiff : ∀ w ∈ ball p.2 δ, DifferentiableAt ℝ (fun z ↦ F (t, z)) w := fun w hw ↦
    (hcd (t, w) (hball ⟨hu.1, hw⟩)).differentiableAt hk'
  have hwbd : ∀ w ∈ ball p.2 δ, ‖fderiv ℝ (fun z ↦ F (t, z)) w‖ ≤ M := fun w hw ↦
    hbd (t, w) (hball ⟨hu.1, hw⟩)
  exact ((convex_ball p.2 δ).norm_image_sub_le_of_norm_fderiv_le hdiff hwbd hv.2 hu.2).trans
    (mul_le_mul_of_nonneg_right (le_max_left M 1) (norm_nonneg _))

theorem IsContDiffBoundedSnd.isWeaklyNonlinearWith_of_convex_snd {k : ℕ∞} {s : Set ℝ}
    {U : Set H[τ, E]} (hU : IsOpen U) (hU_conv : Convex ℝ U) (hk : (1 : ℕ∞) ≤ k)
    {F : ℝ × H[τ, E] → E} (hF : IsContDiffBoundedSnd k (s ×ˢ U) F) :
    ∃ M ≥ 0, IsWeaklyNonlinearWith M (s ×ˢ U) F := by
  have hΩs : ∀ p ∈ (s ×ˢ U : Set (ℝ × H[τ, E])),
      IsOpen {v | (p.1, v) ∈ (s ×ˢ U : Set (ℝ × H[τ, E]))} := fun p hp ↦ by
    simpa [hp.1] using hU
  obtain ⟨M, hM, hbd⟩ := hF.exists_norm_fderiv_le hΩs hk
  have hcd := ((isContDiffBoundedSnd_iff_of_isOpen_snd hΩs).mp hF).2.1
  refine ⟨M, hM, hM, hF.1, fun t u v hu hv ↦ ?_⟩
  have hk' : (k : ℕ∞ω) ≠ 0 := by
    intro h
    have hk0 : k = 0 := by exact_mod_cast h
    subst hk0
    simp at hk
  have hdiff : ∀ w ∈ U, DifferentiableAt ℝ (fun z ↦ F (t, z)) w := fun w hw ↦
    (hcd (t, w) ⟨hu.1, hw⟩).differentiableAt hk'
  exact hU_conv.norm_image_sub_le_of_norm_fderiv_le hdiff (fun w hw ↦ hbd (t, w) ⟨hu.1, hw⟩)
    hv.2 hu.2

theorem IsContDiffBoundedSnd.isWeaklyNonlinear_of_convex_snd {k : ℕ∞} {s : Set ℝ}
    {U : Set H[τ, E]} (hU : IsOpen U) (hU_conv : Convex ℝ U) (hk : (1 : ℕ∞) ≤ k)
    {F : ℝ × H[τ, E] → E} (hF : IsContDiffBoundedSnd k (s ×ˢ U) F) :
    IsWeaklyNonlinear (s ×ˢ U) F :=
  let ⟨_, _, hM⟩ := hF.isWeaklyNonlinearWith_of_convex_snd hU hU_conv hk
  hM.isWeaklyNonlinear

end SpaceDefs

section SmoothDependenceHelpers

private lemma isNonautRetardedSolOn_comp_cont {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ t₀ b : ℝ} {F : ℝ × H[τ, E] → E} {Ω : Set (ℝ × H[τ, E])}
    {u : H[τ, E]} {y : ℝ → E} (hy : IsNonautRetardedSolOn τ F t₀ b u y)
    (hFc : ContinuousOn F Ω) (hyΩ : ∀ s ∈ Icc t₀ b, (s, historySlice τ y s) ∈ Ω) :
    ContinuousOn (fun s ↦ F (s, historySlice τ y s)) (Icc t₀ b) :=
  hFc.comp (continuousOn_id.prodMk (continuousOn_historySlice hy.continuousOn)) hyΩ

private lemma eqOn_sol_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {τ t₀ b : ℝ} {F : ℝ × H[τ, E] → E} {Ω : Set (ℝ × H[τ, E])} {u : H[τ, E]} {y z : ℝ → E}
    (hFc : ContinuousOn F Ω) (hcomp : IsCompactLipschitzSnd Ω F)
    (hy : IsNonautRetardedSolOn τ F t₀ b u y) (hz : IsNonautRetardedSolOn τ F t₀ b u z)
    (hyΩ : ∀ t ∈ Icc t₀ b, (t, historySlice τ y t) ∈ Ω)
    (hzΩ : ∀ t ∈ Icc t₀ b, (t, historySlice τ z t) ∈ Ω) : EqOn y z (Icc (t₀ - τ) b) := by
  intro r hr
  by_cases hrt : r ≤ t₀
  · let s : Icc (-τ) 0 := ⟨r - t₀, by linarith [hr.1], by linarith⟩
    rw [show r = t₀ + s.1 by simp [s], hy.init_apply s, hz.init_apply s]
  · let gr (w : ℝ → E) (s : ℝ) : ℝ × H[τ, E] := (s, historySlice τ w s)
    have hgy := continuousOn_id.prodMk (continuousOn_historySlice hy.continuousOn)
    have hgz := continuousOn_id.prodMk (continuousOn_historySlice hz.continuousOn)
    obtain ⟨L, hLp, hL⟩ := hcomp (gr y '' Icc t₀ b ∪ gr z '' Icc t₀ b)
      (by rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩); exacts [hyΩ s hs, hzΩ s hs])
      ((isCompact_Icc.image_of_continuousOn hgy).union (isCompact_Icc.image_of_continuousOn hgz))
    have hbd := norm_sub_le_of_perturbed_isNonautRetardedSolOn hy hz
      (isNonautRetardedSolOn_comp_cont hy hFc hyΩ) (isNonautRetardedSolOn_comp_cont hz hFc hzΩ)
      hLp.le le_rfl (fun s hs ↦ hL s _ _ (Or.inl ⟨s, hs, rfl⟩) (Or.inr ⟨s, hs, rfl⟩))
      (fun _ _ ↦ by simp) ⟨(not_le.mp hrt).le, hr.2⟩
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbd))

private lemma isOpen_sliceSet {K E₁ : Type*} [MetricSpace K] [CompactSpace K] [MetricSpace E₁]
    {Ω' : Set (K × E₁)} (hΩ' : IsOpen Ω') :
    IsOpen {η : C(K, E₁) | ∀ t : K, (t, η t) ∈ Ω'} := by
  rw [Metric.isOpen_iff]
  intro η₀ hη₀
  have hcomp : IsCompact (range fun t : K ↦ (t, η₀ t)) :=
    isCompact_range (continuous_id.prodMk η₀.continuous)
  obtain ⟨δ, hδ, hthick⟩ :=
    hcomp.exists_thickening_subset_open hΩ' (by rintro _ ⟨t, rfl⟩; exact hη₀ t)
  refine ⟨δ, hδ, fun η hη t ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(t, η₀ t), mem_range_self t, ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact (ContinuousMap.dist_apply_le_dist t).trans_lt hη

private noncomputable def nemytskiiOn {K E₁ E₂ : Type*} [TopologicalSpace K]
    [TopologicalSpace E₁] [NormedAddCommGroup E₂]
    (Ω' : Set (K × E₁)) (G : K → E₁ → E₂) (hG : ContinuousOn (uncurry G) Ω')
    (η : C(K, E₁)) : C(K, E₂) :=
  @dite _ (∀ t : K, (t, η t) ∈ Ω') (Classical.propDecidable _)
    (fun hη ↦ ⟨fun t ↦ G t (η t),
      hG.comp_continuous (continuous_id.prodMk η.continuous) hη⟩)
    (fun _ ↦ 0)

private lemma nemytskiiOn_apply {K E₁ E₂ : Type*} [TopologicalSpace K] [TopologicalSpace E₁]
    [NormedAddCommGroup E₂] {Ω' : Set (K × E₁)} {G : K → E₁ → E₂}
    {hG : ContinuousOn (uncurry G) Ω'} {η : C(K, E₁)} (hη : ∀ t : K, (t, η t) ∈ Ω') (t : K) :
    nemytskiiOn Ω' G hG η t = G t (η t) := by
  unfold nemytskiiOn
  rw [dite_eq_left hη]
  rfl

private lemma continuousOn_nemytskiiOn {K E₁ E₂ : Type*} [MetricSpace K] [CompactSpace K]
    [MetricSpace E₁] [NormedAddCommGroup E₂]
    {Ω' : Set (K × E₁)} (hΩ' : IsOpen Ω') (G : K → E₁ → E₂) (hG : ContinuousOn (uncurry G) Ω') :
    ContinuousOn (nemytskiiOn Ω' G hG) {η : C(K, E₁) | ∀ t : K, (t, η t) ∈ Ω'} := by
  intro η₀ hη₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcomp : IsCompact (range fun t : K ↦ (t, η₀ t)) :=
    isCompact_range (continuous_id.prodMk η₀.continuous)
  have hsub : range (fun t : K ↦ (t, η₀ t)) ⊆ Ω' := by
    rintro _ ⟨t, rfl⟩; exact hη₀ t
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp (isOpen_sliceSet hΩ') η₀ hη₀
  obtain ⟨δ₁, hδ₁, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt (uncurry G)
      (fun _ hp ↦ hG.continuousAt (hΩ'.mem_nhds (hsub hp)))
      (Metric.dist_mem_uniformity (half_pos hε))
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun η hη hdist ↦ ?_⟩
  refine ((ContinuousMap.dist_le (half_pos hε).le).mpr fun t ↦ ?_).trans_lt (half_lt_self hε)
  rw [nemytskiiOn_apply hη, nemytskiiOn_apply hη₀]
  have hpair : dist (t, η₀ t) (t, η t) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [dist_comm]
  exact (hd hpair (mem_range_self t)).le

private lemma hasFDerivAt_nemytskiiOn {K E₁ E₂ : Type*} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Ω' : Set (K × E₁)} (hΩ' : IsOpen Ω') (G : K → E₁ → E₂)
    (hG_cont : ContinuousOn (uncurry G) Ω')
    (hG_diff : ∀ p ∈ Ω', DifferentiableAt ℝ (G p.1) p.2)
    (hG_fderiv : ContinuousOn (fun p : K × E₁ ↦ fderiv ℝ (G p.1) p.2) Ω')
    {η : C(K, E₁)} (hη : ∀ t : K, (t, η t) ∈ Ω') :
    HasFDerivAt (nemytskiiOn Ω' G hG_cont)
      (ContinuousMap.applyContinuousLinearMap
        ⟨fun t ↦ fderiv ℝ (G t) (η t),
          hG_fderiv.comp_continuous (continuous_id.prodMk η.continuous) hη⟩) η := by
  let Df : K × E₁ → E₁ →L[ℝ] E₂ := fun p ↦ fderiv ℝ (G p.1) p.2
  have hcomp : IsCompact (range fun t : K ↦ (t, η t)) :=
    isCompact_range (continuous_id.prodMk η.continuous)
  have hsub : range (fun t : K ↦ (t, η t)) ⊆ Ω' := by
    rintro _ ⟨t, rfl⟩; exact hη t
  obtain ⟨δ₀, hδ₀, hthick⟩ := hcomp.exists_thickening_subset_open hΩ' hsub
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt Df
      (fun _ hp ↦ hG_fderiv.continuousAt (hΩ'.mem_nhds (hsub hp)))
      (Metric.dist_mem_uniformity hc)
  filter_upwards [ball_mem_nhds η (lt_min hδ₀ hδ₁)] with h hh
  rw [mem_ball] at hh
  have hhW : ∀ t : K, (t, h t) ∈ Ω' := fun t ↦ by
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨(t, η t), mem_range_self t, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt (lt_of_lt_of_le hh (min_le_left _ _))
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  have hpoint : ‖h t - η t‖ < min δ₀ δ₁ := by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hseg_mem : ∀ z ∈ segment ℝ (η t) (h t), (t, z) ∈ Ω' := fun z hz ↦ by
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨(t, η t), mem_range_self t, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
    exact (norm_sub_le_of_mem_segment hz).trans_lt (hpoint.trans_le (min_le_left _ _))
  have hbound : ∀ z ∈ segment ℝ (η t) (h t), ‖fderiv ℝ (G t) z - fderiv ℝ (G t) (η t)‖ ≤ c := by
    intro z hz
    have hpair : dist (t, η t) (t, z) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]
      exact (norm_sub_le_of_mem_segment hz).trans_lt (hpoint.trans_le (min_le_right _ _))
    have hlt : dist (Df (t, η t)) (Df (t, z)) < c := hd hpair (mem_range_self t)
    rw [dist_comm, dist_eq_norm] at hlt
    exact hlt.le
  simp only [ContinuousMap.sub_apply, nemytskiiOn_apply hhW, nemytskiiOn_apply hη,
    ContinuousMap.coe_mk, ContinuousMap.applyContinuousLinearMap_apply]
  exact ((convex_segment (𝕜 := ℝ) (η t) (h t)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz ↦ hG_diff (t, z) (hseg_mem z hz)) hbound
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (h - η) t) hc.le)

private lemma continuousOn_fderiv_of_iter1 {K E₁ E₂ : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Ω' : Set (K × E₁)} {G : K → E₁ → E₂}
    (h1 : ContinuousOn (fun p : K × E₁ ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) Ω') :
    ContinuousOn (fun p : K × E₁ ↦ fderiv ℝ (G p.1) p.2) Ω' := by
  have hfun : (fun p : K × E₁ ↦ fderiv ℝ (G p.1) p.2) =
      (continuousMultilinearCurryFin1 ℝ E₁ E₂) ∘
        (fun p : K × E₁ ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) := by
    ext p v; simp [continuousMultilinearCurryFin1_apply]
  rw [hfun]
  exact (continuousMultilinearCurryFin1 ℝ E₁ E₂).continuous.comp_continuousOn h1

private lemma contDiffOn_nemytskiiOn_nat {K : Type*} [MetricSpace K] [CompactSpace K]
    {E₁ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {Ω' : Set (K × E₁)} (hΩ' : IsOpen Ω') (m : ℕ)
    {E₂ : Type u} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (G : K → E₁ → E₂) (hG_cont : ContinuousOn (uncurry G) Ω')
    (hG_smooth : ∀ p ∈ Ω', ContDiffAt ℝ m (G p.1) p.2)
    (hG_iter : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ContinuousOn (fun p : K × E₁ ↦ iteratedFDeriv ℝ j (G p.1) p.2) Ω') :
    ContDiffOn ℝ m (nemytskiiOn Ω' G hG_cont) {η : C(K, E₁) | ∀ t : K, (t, η t) ∈ Ω'} := by
  induction m generalizing E₂ with
  | zero => exact contDiffOn_zero.mpr (continuousOn_nemytskiiOn hΩ' G hG_cont)
  | succ m ih =>
    have hW : IsOpen {η : C(K, E₁) | ∀ t : K, (t, η t) ∈ Ω'} := isOpen_sliceSet hΩ'
    have hG_fderiv_cont :=
      continuousOn_fderiv_of_iter1 (hG_iter 1 le_rfl (Nat.succ_le_succ (Nat.zero_le m)))
    let G' : K → E₁ → E₁ →L[ℝ] E₂ := fun t x ↦ fderiv ℝ (G t) x
    have hG'_iter : ∀ j : ℕ, 1 ≤ j → j ≤ m →
        ContinuousOn (fun p : K × E₁ ↦ iteratedFDeriv ℝ j (G' p.1) p.2) Ω' := by
      intro j hj₁ hjm
      have hfun : (fun p : K × E₁ ↦ iteratedFDeriv ℝ j (G' p.1) p.2) =
          (continuousMultilinearCurryRightEquiv' ℝ j E₁ E₂) ∘
            (fun p : K × E₁ ↦ iteratedFDeriv ℝ (j + 1) (G p.1) p.2) := by
        ext p; simp [G', iteratedFDeriv_succ_eq_comp_right]
      rw [hfun]
      exact (continuousMultilinearCurryRightEquiv' ℝ j E₁ E₂).continuous.comp_continuousOn
        (hG_iter (j + 1) (by omega) (Nat.succ_le_succ hjm))
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      hW.uniqueDiffOn]
    refine ⟨by simp, ContinuousMap.applyContinuousLinearMap ∘ nemytskiiOn Ω' G' hG_fderiv_cont,
      (ContinuousLinearMap.contDiff _).contDiffOn.comp
        (ih G' hG_fderiv_cont
          (fun p hp ↦ (hG_smooth p hp).fderiv_right (m := m) (by exact_mod_cast le_rfl))
          hG'_iter)
        (mapsTo_univ _ _),
      fun η hη ↦ ?_⟩
    have hderiv := hasFDerivAt_nemytskiiOn hΩ' G hG_cont
      (fun p hp ↦ (hG_smooth p hp).differentiableAt (by simp)) hG_fderiv_cont hη
    have heq : nemytskiiOn Ω' G' hG_fderiv_cont η =
        ⟨fun t ↦ G' t (η t),
          hG_fderiv_cont.comp_continuous (continuous_id.prodMk η.continuous) hη⟩ := by
      apply ContinuousMap.ext
      intro t
      exact nemytskiiOn_apply hη t
    change HasFDerivWithinAt (nemytskiiOn Ω' G hG_cont)
      (ContinuousMap.applyContinuousLinearMap (nemytskiiOn Ω' G' hG_fderiv_cont η)) _ η
    rw [heq]
    exact hderiv.hasFDerivWithinAt

private lemma contDiffOn_nemytskiiOn {K : Type*} [MetricSpace K] [CompactSpace K]
    {E₁ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {E₂ : Type u} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Ω' : Set (K × E₁)} (hΩ' : IsOpen Ω') {k : ℕ∞} (G : K → E₁ → E₂)
    (hG_cont : ContinuousOn (uncurry G) Ω')
    (hG_smooth : ∀ p ∈ Ω', ContDiffAt ℝ k (G p.1) p.2)
    (hG_iter : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k →
      ContinuousOn (fun p : K × E₁ ↦ iteratedFDeriv ℝ j (G p.1) p.2) Ω') :
    ContDiffOn ℝ k (nemytskiiOn Ω' G hG_cont) {η : C(K, E₁) | ∀ t : K, (t, η t) ∈ Ω'} := by
  induction k using ENat.recTopCoe with
  | top =>
    exact contDiffOn_infty.mpr fun m ↦ contDiffOn_nemytskiiOn_nat hΩ' m G hG_cont
      (fun p hp ↦ (hG_smooth p hp).of_le (by simp))
      (fun j hj₁ _ ↦ hG_iter j hj₁ le_top)
  | coe m =>
    exact contDiffOn_nemytskiiOn_nat hΩ' m G hG_cont hG_smooth
      (fun j hj₁ hjm ↦ hG_iter j hj₁ (by exact_mod_cast hjm))

private lemma shiftMem_Icc {τ t₀ b : ℝ} (t : Icc t₀ b) (s : Icc (-τ) 0) :
    t.1 + s.1 ∈ Icc (t₀ - τ) b :=
  ⟨by linarith [t.2.1, s.2.1], by linarith [t.2.2, s.2.2]⟩

private noncomputable def sliceMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ t₀ b : ℝ) : C(Icc (t₀ - τ) b, E) →L[ℝ] C(Icc t₀ b, H[τ, E]) :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ ContinuousMap.curry
        ⟨fun p : Icc t₀ b × Icc (-τ) 0 ↦ γ ⟨p.1.1 + p.2.1, shiftMem_Icc p.1 p.2⟩,
          γ.continuous.comp (((continuous_subtype_val.comp continuous_fst).add
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun γ ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg γ)).mpr fun t ↦
        (ContinuousMap.norm_le _ (norm_nonneg γ)).mpr fun s ↦ ?_
      exact γ.norm_coe_le_norm ⟨t.1 + s.1, shiftMem_Icc t s⟩)

private lemma sliceMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ t₀ b : ℝ) (γ : C(Icc (t₀ - τ) b, E)) (t : Icc t₀ b) (s : Icc (-τ) 0) :
    sliceMap τ t₀ b γ t s = γ ⟨t.1 + s.1, shiftMem_Icc t s⟩ := rfl

private lemma sliceMap_eq_historySlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ t₀ b : ℝ} {y : ℝ → E} (hy : ContinuousOn y (Icc (t₀ - τ) b)) (t : Icc t₀ b) :
    sliceMap τ t₀ b
      ⟨fun r ↦ y r.1, hy.comp_continuous continuous_subtype_val fun r ↦ r.2⟩ t =
      historySlice τ y t.1 := by
  ext s
  have hyt : ContinuousOn y (Icc (t.1 - τ) t.1) :=
    hy.mono (Icc_subset_Icc (by linarith [t.2.1]) t.2.2)
  simp [sliceMap_apply, historySlice_apply_of_continuousOn hyt]

private noncomputable def extHist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 ≤ τ) (t₀ b : ℝ) : H[τ, E] →L[ℝ] C(Icc (t₀ - τ) b, E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun r ↦ u (projIcc (-τ) 0 (neg_nonpos.mpr hτ) (r.1 - t₀)),
          u.continuous.comp (continuous_projIcc.comp (continuous_subtype_val.sub continuous_const))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun u ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun r ↦ u.norm_coe_le_norm _)

private lemma extHist_init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ t₀ b : ℝ} (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (u : H[τ, E]) (s : Icc (-τ) 0) :
    extHist hτ t₀ b u ⟨t₀ + s.1, by linarith [s.2.1], by linarith [s.2.2]⟩ = u s := by
  change u (projIcc (-τ) 0 (neg_nonpos.mpr hτ) (t₀ + s.1 - t₀)) = u s
  simp [projIcc_of_mem (neg_nonpos.mpr hτ) s.2]

private lemma extHist_of_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ t₀ b : ℝ} (hτ : 0 ≤ τ) (u : H[τ, E]) {r : Icc (t₀ - τ) b} (hr : t₀ ≤ r.1) :
    extHist hτ t₀ b u r = u (zIcc hτ) := by
  change u (projIcc (-τ) 0 (neg_nonpos.mpr hτ) (r.1 - t₀)) = u (zIcc hτ)
  congr 1
  exact projIcc_of_right_le (neg_nonpos.mpr hτ) (sub_nonneg.mpr hr)

private noncomputable def volterraExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) {t₀ b : ℝ} (hab : t₀ ≤ b) : C(Icc t₀ b, E) →L[ℝ] C(Icc (t₀ - τ) b, E) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun r ↦ ContinuousMap.intervalIntegralOperator t₀ b hab g (projIcc t₀ b hab r.1),
          (ContinuousMap.intervalIntegralOperator t₀ b hab g).continuous.comp
            (continuous_projIcc.comp continuous_subtype_val)⟩
      map_add' := fun g₁ g₂ ↦ by ext r; simp [map_add]
      map_smul' := fun c g ↦ by ext r; simp [map_smul] }
    ‖ContinuousMap.intervalIntegralOperator (E := E) t₀ b hab‖
    (fun g ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun r ↦
      ((ContinuousMap.intervalIntegralOperator t₀ b hab g).norm_coe_le_norm _).trans
        ((ContinuousMap.intervalIntegralOperator t₀ b hab).le_opNorm g))

private lemma volterraExt_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ t₀ b : ℝ} (hab : t₀ ≤ b) (g : C(Icc t₀ b, E)) {r : Icc (t₀ - τ) b} (hr : r.1 ≤ t₀) :
    volterraExt τ hab g r = 0 := by
  change ContinuousMap.intervalIntegralOperator t₀ b hab g (projIcc t₀ b hab r.1) = 0
  rw [projIcc_of_le_left hab hr, ContinuousMap.intervalIntegralOperator_apply]
  exact intervalIntegral.integral_same

private lemma volterraExt_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ t₀ b : ℝ} (hab : t₀ ≤ b) (g : C(Icc t₀ b, E)) {r : Icc (t₀ - τ) b} (hr : r.1 ∈ Icc t₀ b) :
    volterraExt τ hab g r = ∫ s in t₀..r.1, g (projIcc t₀ b hab s) := by
  change ContinuousMap.intervalIntegralOperator t₀ b hab g (projIcc t₀ b hab r.1) = _
  rw [projIcc_of_mem hab hr, ContinuousMap.intervalIntegralOperator_apply]

private lemma isInvertible_linearizedDDE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ t₀ b : ℝ} (hτ : 0 ≤ τ) (hab : t₀ ≤ b)
    (A : C(Icc t₀ b, H[τ, E] →L[ℝ] E)) :
    (ContinuousLinearMap.id ℝ C(Icc (t₀ - τ) b, E) -
      (volterraExt τ hab).comp
        ((ContinuousMap.applyContinuousLinearMap A).comp (sliceMap τ t₀ b))).IsInvertible := by
  have htb : t₀ - τ ≤ b := by linarith
  set L : C(Icc (t₀ - τ) b, E) →L[ℝ] C(Icc (t₀ - τ) b, E) :=
    ContinuousLinearMap.id ℝ C(Icc (t₀ - τ) b, E) -
      (volterraExt τ hab).comp ((ContinuousMap.applyContinuousLinearMap A).comp (sliceMap τ t₀ b))
  have hinj : L.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro h hh
    have hEq : h =
        volterraExt τ hab (ContinuousMap.applyContinuousLinearMap A (sliceMap τ t₀ b h)) :=
      sub_eq_zero.mp hh
    let z : ℝ → E := fun r ↦ h (projIcc (t₀ - τ) b htb r)
    have hz_cont : Continuous z := h.continuous.comp (continuous_projIcc (h := htb))
    have hz_init : ∀ s : Icc (-τ) 0, z (t₀ + s.1) = (0 : H[τ, E]) s := fun s ↦ by
      have hm : t₀ + s.1 ∈ Icc (t₀ - τ) b := ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      rw [show z (t₀ + s.1) = h ⟨t₀ + s.1, hm⟩ by simp [z, projIcc_of_mem htb hm]]
      rw [hEq, volterraExt_of_le hab _ (by linarith [s.2.2])]
      rfl
    have hz_slice (s : Icc t₀ b) : sliceMap τ t₀ b h s = historySlice τ z s.1 := by
      ext θ
      have hm : s.1 + θ.1 ∈ Icc (t₀ - τ) b := shiftMem_Icc s θ
      rw [sliceMap_apply, historySlice_apply_of_continuous hz_cont]
      simp [z, projIcc_of_mem htb hm]
    let F_lin : ℝ × H[τ, E] → E := fun p ↦ A (projIcc t₀ b hab p.1) p.2
    have hF_lin_cont : Continuous F_lin :=
      isBoundedBilinearMap_apply.continuous.comp
        ((A.continuous.comp ((continuous_projIcc (h := hab)).comp continuous_fst)).prodMk
          continuous_snd)
    have hz_sol : IsNonautRetardedSolOn τ F_lin t₀ b 0 z := by
      refine (isNonautRetardedSolOn_iff_integral hτ hab hz_cont.continuousOn
        (hF_lin_cont.comp_continuousOn (continuousOn_id.prodMk
          (continuousOn_historySlice hz_cont.continuousOn)))).mpr ⟨hz_init, fun r hr ↦ ?_⟩
      have hrm : r ∈ Icc (t₀ - τ) b := ⟨by linarith [hr.1], hr.2⟩
      have hzr := congrArg (fun w : C(Icc (t₀ - τ) b, E) ↦ w ⟨r, hrm⟩) hEq
      rw [volterraExt_of_mem hab _ hr] at hzr
      simp only [z, projIcc_of_mem htb hrm, ContinuousMap.zero_apply, zero_add] at hzr ⊢
      refine hzr.trans (intervalIntegral.integral_congr fun s hs ↦ ?_)
      have hsb : s ∈ Icc t₀ b := uIcc_subset_Icc ⟨le_rfl, hab⟩ hr hs
      rw [ContinuousMap.applyContinuousLinearMap_apply, projIcc_of_mem hab hsb, hz_slice ⟨s, hsb⟩]
      dsimp only [F_lin]
      rw [projIcc_of_mem hab hsb]
    let z0 : ℝ → E := fun _ ↦ 0
    have hz0_slice (s : ℝ) : historySlice τ z0 s = 0 := by
      ext θ; simp [z0, historySlice_apply_of_continuous continuous_const]
    have hz0_sol : IsNonautRetardedSolOn τ F_lin t₀ b 0 z0 :=
      ⟨hτ, hab, continuousOn_const, fun _ ↦ rfl, fun s _ ↦ by
        simpa [F_lin, hz0_slice, z0] using hasDerivWithinAt_const s (Icc t₀ b) (0 : E)⟩
    have hlip : ∀ s ∈ Icc t₀ b,
        ‖F_lin (s, historySlice τ z s) - F_lin (s, historySlice τ z0 s)‖ ≤
          ‖A‖ * ‖historySlice τ z s - historySlice τ z0 s‖ := fun s _ ↦ by
      simp only [F_lin, ← map_sub]
      exact ((A _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _))
    ext r
    by_cases hr : r.1 ≤ t₀
    · have h0 := congrArg (fun w : C(Icc (t₀ - τ) b, E) ↦ w r) hEq
      rw [volterraExt_of_le hab _ hr] at h0
      exact h0
    · have hrb : r.1 ∈ Icc t₀ b := ⟨(not_le.mp hr).le, r.2.2⟩
      have hbd := norm_sub_le_of_perturbed_isNonautRetardedSolOn hz_sol hz0_sol
        (hF_lin_cont.comp_continuousOn (continuousOn_id.prodMk
          (continuousOn_historySlice hz_sol.continuousOn)))
        (hF_lin_cont.comp_continuousOn (continuousOn_id.prodMk
          (continuousOn_historySlice hz0_sol.continuousOn)))
        (norm_nonneg A) le_rfl hlip (fun _ _ ↦ by simp) hrb
      have hz0r : z r.1 = 0 := by
        have hsub0 : z r.1 - z0 r.1 = 0 := by simpa using hbd
        simpa [z0] using sub_eq_zero.mp hsub0
      simpa [z, projIcc_of_mem htb r.2] using hz0r
  have hsurj : L.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro g
    let F_aff : ℝ × H[τ, E] → E := fun p ↦
      A (projIcc t₀ b hab p.1) (p.2 + sliceMap τ t₀ b g (projIcc t₀ b hab p.1))
    have hF_aff_cont : Continuous F_aff :=
      isBoundedBilinearMap_apply.continuous.comp
        ((A.continuous.comp ((continuous_projIcc (h := hab)).comp continuous_fst)).prodMk
          (continuous_snd.add ((sliceMap τ t₀ b g).continuous.comp
            ((continuous_projIcc (h := hab)).comp continuous_fst))))
    have hF_aff_wn : IsWeaklyNonlinear (Ici t₀ ×ˢ univ) F_aff := by
      refine IsWeaklyNonlinearWith.isWeaklyNonlinear (L := ‖A‖) ⟨norm_nonneg A,
        hF_aff_cont.continuousOn, fun t u v _ _ ↦ ?_⟩
      simp only [F_aff, ← map_sub, add_sub_add_right_eq_sub]
      exact ((A _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _))
    let z : ℝ → E := nonautRetardedSol τ F_aff t₀ 0
    have hz_cont : Continuous z := continuous_nonautRetardedSol hτ hF_aff_wn 0
    have hz_sol : IsNonautRetardedSolOn τ F_aff t₀ b 0 z :=
      isNonautRetardedSolOn_nonautRetardedSol hτ hab hF_aff_wn 0
    let h : C(Icc (t₀ - τ) b, E) :=
      ⟨fun r ↦ z r.1 + g r, (hz_cont.comp continuous_subtype_val).add g.continuous⟩
    refine ⟨h, ?_⟩
    let hz_part : C(Icc (t₀ - τ) b, E) := ⟨fun r ↦ z r.1, hz_cont.comp continuous_subtype_val⟩
    have hslice (s : Icc t₀ b) :
        sliceMap τ t₀ b h s = historySlice τ z s.1 + sliceMap τ t₀ b g s := by
      have heq_sum : h = hz_part + g := by ext r; rfl
      rw [heq_sum, map_add, ContinuousMap.add_apply]
      congr 1
      exact sliceMap_eq_historySlice hz_cont.continuousOn s
    ext r
    change h r -
      volterraExt τ hab (ContinuousMap.applyContinuousLinearMap A (sliceMap τ t₀ b h)) r = g r
    by_cases hr : r.1 ≤ t₀
    · rw [volterraExt_of_le hab _ hr, sub_zero]
      let s : Icc (-τ) 0 := ⟨r.1 - t₀, by linarith [r.2.1], by linarith⟩
      have hzs : z r.1 = 0 := by
        rw [show r.1 = t₀ + s.1 by simp [s]]
        exact hz_sol.init_apply s
      simp [h, hzs]
    · have hrb : r.1 ∈ Icc t₀ b := ⟨(not_le.mp hr).le, r.2.2⟩
      rw [volterraExt_of_mem hab _ hrb]
      have hint := ((isNonautRetardedSolOn_iff_integral hτ hab hz_cont.continuousOn
        (hF_aff_cont.comp_continuousOn (continuousOn_id.prodMk
          (continuousOn_historySlice hz_sol.continuousOn)))).mp
        hz_sol).2 r.1 hrb
      simp only [ContinuousMap.zero_apply, zero_add] at hint
      have hcongr : ∫ s in t₀..r.1,
          ContinuousMap.applyContinuousLinearMap A (sliceMap τ t₀ b h) (projIcc t₀ b hab s) =
          ∫ s in t₀..r.1, F_aff (s, historySlice τ z s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          have hsb : s ∈ Icc t₀ b := uIcc_subset_Icc ⟨le_rfl, hab⟩ hrb hs
          simp [ContinuousMap.applyContinuousLinearMap_apply, F_aff, projIcc_of_mem hab hsb,
            hslice ⟨s, hsb⟩]
      rw [hcongr, ← hint]
      exact add_sub_cancel_left (z r.1) (g r)
  exact ⟨ContinuousLinearEquiv.ofBijective L hinj hsurj, rfl⟩

end SmoothDependenceHelpers

section SmoothDependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Finite-horizon continuation and `C^k` smooth dependence on initial history**:
given a solution `y₀` on `[t₀ - τ, b]` inside an open set `Ω` where `F` is `C^{0,k}_b(Ω, E)` with
`1 ≤ k ≤ ∞`, there exists an open neighborhood `U` of `u₀` in `C(Icc (-τ) 0, E)` and a family
`sol` of solutions on `[t₀ - τ, b]` remaining in `Ω`, uniquely determined there, such that the
path map `u ↦ sol u|_{[t₀-τ, b]}`, every evaluation `u ↦ sol u t`, and every history slice
`u ↦ historySlice τ (sol u) t` are `C^k` on `U`. -/
theorem exists_isOpen_contDiffOn_isNonautRetardedSolOn {τ t₀ b : ℝ} {k : ℕ∞}
    {Ω : Set (ℝ × H[τ, E])} {F : ℝ × H[τ, E] → E} {u₀ : H[τ, E]} {y₀ : ℝ → E}
    (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (hΩ : IsOpen Ω) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k Ω F) (hy₀ : IsNonautRetardedSolOn τ F t₀ b u₀ y₀)
    (hy₀Ω : ∀ t ∈ Icc t₀ b, (t, historySlice τ y₀ t) ∈ Ω) :
    ∃ U : Set H[τ, E], ∃ sol : H[τ, E] → ℝ → E, ∃ Φ : H[τ, E] → C(Icc (t₀ - τ) b, E),
      IsOpen U ∧ u₀ ∈ U ∧
      (∀ u ∈ U, Continuous (sol u) ∧ IsNonautRetardedSolOn τ F t₀ b u (sol u) ∧
        (∀ t ∈ Icc t₀ b, (t, historySlice τ (sol u) t) ∈ Ω) ∧
        ∀ z : ℝ → E, IsNonautRetardedSolOn τ F t₀ b u z →
          (∀ t ∈ Icc t₀ b, (t, historySlice τ z t) ∈ Ω) →
          EqOn z (sol u) (Icc (t₀ - τ) b)) ∧
      ContDiffOn ℝ k Φ U ∧ (∀ u ∈ U, ∀ r : Icc (t₀ - τ) b, Φ u r = sol u r.1) ∧
      (∀ t ∈ Icc (t₀ - τ) b, ContDiffOn ℝ k (fun u ↦ sol u t) U) ∧
      (∀ t ∈ Icc t₀ b, ContDiffOn ℝ k (fun u ↦ historySlice τ (sol u) t) U) := by
  have htb : t₀ - τ ≤ b := by linarith
  let Ω' : Set (Icc t₀ b × H[τ, E]) := {p | (p.1.1, p.2) ∈ Ω}
  have hΩ' : IsOpen Ω' :=
    hΩ.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let G : Icc t₀ b → H[τ, E] → E := fun t v ↦ F (t.1, v)
  have hG_cont : ContinuousOn (uncurry G) Ω' :=
    hF.1.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp ↦ hp
  have hF_open := (isContDiffBoundedSnd_iff_of_isOpen hΩ).mp hF
  have hG_smooth : ∀ p ∈ Ω', ContDiffAt ℝ k (G p.1) p.2 := fun p hp ↦ hF_open.2.1 (p.1.1, p.2) hp
  have hG_iter : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k →
      ContinuousOn (fun p : Icc t₀ b × H[τ, E] ↦ iteratedFDeriv ℝ j (G p.1) p.2) Ω' :=
    fun j hj₁ hjk ↦ (hF_open.2.2 j hj₁ hjk).1.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp ↦ hp
  have hn : (k : ℕ∞ω) ≠ 0 := by
    intro h
    have hk0 : k = 0 := by exact_mod_cast h
    subst hk0; simp at hk
  have hG_diff : ∀ p ∈ Ω', DifferentiableAt ℝ (G p.1) p.2 := fun p hp ↦
    (hG_smooth p hp).differentiableAt hn
  have hG_fderiv : ContinuousOn (fun p : Icc t₀ b × H[τ, E] ↦ fderiv ℝ (G p.1) p.2) Ω' :=
    continuousOn_fderiv_of_iter1 (hG_iter 1 le_rfl hk)
  let W : Set C(Icc t₀ b, H[τ, E]) := {η | ∀ t : Icc t₀ b, (t, η t) ∈ Ω'}
  have hW : IsOpen W := isOpen_sliceSet hΩ'
  have hnem_smooth : ContDiffOn ℝ k (nemytskiiOn Ω' G hG_cont) W :=
    contDiffOn_nemytskiiOn hΩ' G hG_cont hG_smooth hG_iter
  let S : Set (H[τ, E] × C(Icc (t₀ - τ) b, E)) := univ ×ˢ (sliceMap τ t₀ b ⁻¹' W)
  have hS : IsOpen S := isOpen_univ.prod (hW.preimage (sliceMap τ t₀ b).continuous)
  let γ₀ : C(Icc (t₀ - τ) b, E) :=
    ⟨fun r ↦ y₀ r.1, hy₀.continuousOn.comp_continuous continuous_subtype_val fun r ↦ r.2⟩
  have hγ₀_slice : ∀ t : Icc t₀ b, sliceMap τ t₀ b γ₀ t = historySlice τ y₀ t.1 :=
    fun t ↦ sliceMap_eq_historySlice hy₀.continuousOn t
  have hγ₀W : sliceMap τ t₀ b γ₀ ∈ W := fun t ↦ by
    change (t.1, sliceMap τ t₀ b γ₀ t) ∈ Ω; rw [hγ₀_slice t]; exact hy₀Ω t.1 t.2
  have hu₀γ₀ : (u₀, γ₀) ∈ S := ⟨trivial, hγ₀W⟩
  let R : H[τ, E] × C(Icc (t₀ - τ) b, E) → C(Icc (t₀ - τ) b, E) := fun p ↦
    p.2 - extHist hτ t₀ b p.1 - volterraExt τ hab (nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b p.2))
  have hR_smooth : ContDiffOn ℝ k R S := by
    let linPart : H[τ, E] × C(Icc (t₀ - τ) b, E) →L[ℝ] C(Icc (t₀ - τ) b, E) :=
      ContinuousLinearMap.snd ℝ H[τ, E] C(Icc (t₀ - τ) b, E) -
        (extHist hτ t₀ b).comp (ContinuousLinearMap.fst ℝ H[τ, E] C(Icc (t₀ - τ) b, E))
    let sliceProj : H[τ, E] × C(Icc (t₀ - τ) b, E) →L[ℝ] C(Icc t₀ b, H[τ, E]) :=
      (sliceMap τ t₀ b).comp (ContinuousLinearMap.snd ℝ H[τ, E] C(Icc (t₀ - τ) b, E))
    exact (linPart.contDiff.contDiffOn (s := S)).sub
      (((volterraExt (E := E) τ hab).contDiff.contDiffOn).comp
        (hnem_smooth.comp (sliceProj.contDiff.contDiffOn (s := S))
          (fun _ hp ↦ hp.2)) (mapsTo_univ _ _))
  have hR_zero : R (u₀, γ₀) = 0 := by
    ext r
    change γ₀ r - extHist hτ t₀ b u₀ r -
      volterraExt τ hab (nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b γ₀)) r = 0
    by_cases hr : r.1 ≤ t₀
    · rw [volterraExt_of_le hab _ hr, sub_zero, sub_eq_zero]
      let s : Icc (-τ) 0 := ⟨r.1 - t₀, by linarith [r.2.1], by linarith⟩
      have hsr : r = ⟨t₀ + s.1, by linarith [s.2.1], by linarith [s.2.2]⟩ := by ext; simp [s]
      rw [hsr, extHist_init hτ hab u₀ s]; exact hy₀.init_apply s
    · have hrb : r.1 ∈ Icc t₀ b := ⟨(not_le.mp hr).le, r.2.2⟩
      rw [extHist_of_ge hτ u₀ hrb.1, volterraExt_of_mem hab _ hrb]
      have hint := ((isNonautRetardedSolOn_iff_integral hτ hab hy₀.continuousOn
        (isNonautRetardedSolOn_comp_cont hy₀ hF.1 hy₀Ω)).mp hy₀).2 r.1 hrb
      have hcongr : ∫ s in t₀..r.1,
          nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b γ₀) (projIcc t₀ b hab s) =
          ∫ s in t₀..r.1, F (s, historySlice τ y₀ s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          have hsb : s ∈ Icc t₀ b := uIcc_subset_Icc ⟨le_rfl, hab⟩ hrb hs
          rw [projIcc_of_mem hab hsb, nemytskiiOn_apply hγ₀W]; simp [G, hγ₀_slice ⟨s, hsb⟩]
      rw [hcongr, sub_eq_zero]; change y₀ r.1 - u₀ (zIcc hτ) = _; rw [hint, add_sub_cancel_left]
  have hR_at : ContDiffAt ℝ k R (u₀, γ₀) := hR_smooth.contDiffAt (hS.mem_nhds hu₀γ₀)
  let A : C(Icc t₀ b, H[τ, E] →L[ℝ] E) :=
    ⟨fun t ↦ fderiv ℝ (G t) (sliceMap τ t₀ b γ₀ t),
      hG_fderiv.comp_continuous (continuous_id.prodMk (sliceMap τ t₀ b γ₀).continuous) hγ₀W⟩
  have hpartial : HasFDerivAt (fun γ ↦ R (u₀, γ))
      (ContinuousLinearMap.id ℝ C(Icc (t₀ - τ) b, E) -
        (volterraExt τ hab).comp
          ((ContinuousMap.applyContinuousLinearMap A).comp (sliceMap τ t₀ b))) γ₀ := by
    have h1 : HasFDerivAt (fun γ ↦ γ - extHist hτ t₀ b u₀)
        (ContinuousLinearMap.id ℝ C(Icc (t₀ - τ) b, E)) γ₀ := (hasFDerivAt_id γ₀).sub_const _
    have hsl_d := ContinuousLinearMap.hasFDerivAt (sliceMap (E := E) τ t₀ b) (x := γ₀)
    have hnem_d := hasFDerivAt_nemytskiiOn hΩ' G hG_cont hG_diff hG_fderiv hγ₀W
    have hvol_d := ContinuousLinearMap.hasFDerivAt (volterraExt (E := E) τ hab)
      (x := nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b γ₀))
    exact h1.sub (hvol_d.comp γ₀ (hnem_d.comp γ₀ hsl_d))
  have hinv :
      (fderiv ℝ R (u₀, γ₀) ∘L
        ContinuousLinearMap.inr ℝ H[τ, E] C(Icc (t₀ - τ) b, E)).IsInvertible := by
    rw [((hR_at.differentiableAt hn).hasFDerivAt.comp γ₀
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) u₀ γ₀)).unique hpartial]
    exact isInvertible_linearizedDDE hτ hab A
  obtain ⟨U₀, hU₀, hu₀U₀, hψU₀⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hR_smooth hS hu₀γ₀ hn hinv
  let ψ : H[τ, E] → C(Icc (t₀ - τ) b, E) := hR_at.implicitFunction hn hinv
  have hψu₀ : ψ u₀ = γ₀ := hR_at.implicitFunction_apply_self hn hinv
  obtain ⟨V₁, hV₁_sub, hV₁_open, hu₀V₁⟩ :=
    _root_.mem_nhds_iff.mp (hR_at.eventually_apply_implicitFunction hn hinv)
  let U₁ : Set H[τ, E] := U₀ ∩ ψ ⁻¹' (sliceMap τ t₀ b ⁻¹' W)
  have hU₁_open : IsOpen U₁ := isOpen_iff_mem_nhds.mpr fun u ⟨hu₀, huW⟩ ↦
    inter_mem (hU₀.mem_nhds hu₀)
      ((hψU₀.continuousOn.continuousAt (hU₀.mem_nhds hu₀)).preimage_mem_nhds
        ((hW.preimage (sliceMap τ t₀ b).continuous).mem_nhds huW))
  have hu₀U₁ : u₀ ∈ U₁ := ⟨hu₀U₀, by change sliceMap τ t₀ b (ψ u₀) ∈ W; rwa [hψu₀]⟩
  let U : Set H[τ, E] := V₁ ∩ U₁
  have hU_open : IsOpen U := hV₁_open.inter hU₁_open
  have hu₀U : u₀ ∈ U := ⟨hu₀V₁, hu₀U₁⟩
  have hψU : ContDiffOn ℝ k ψ U := hψU₀.mono (inter_subset_right.trans inter_subset_left)
  let sol (u : H[τ, E]) (r : ℝ) : E := ψ u (projIcc (t₀ - τ) b htb r)
  have hsol_cont (u : H[τ, E]) : Continuous (sol u) :=
    (ψ u).continuous.comp (continuous_projIcc (h := htb))
  have hsol_eq (u : H[τ, E]) {r : ℝ} (hr : r ∈ Icc (t₀ - τ) b) :
      sol u r = ψ u ⟨r, hr⟩ := by
    simp [sol, projIcc_of_mem htb hr]
  have hsol_slice (u : H[τ, E]) (t : Icc t₀ b) :
      historySlice τ (sol u) t.1 = sliceMap τ t₀ b (ψ u) t := by
    ext s
    rw [historySlice_apply_of_continuous (hsol_cont u), sliceMap_apply,
      hsol_eq u (shiftMem_Icc t s)]
  have hsol_prop : ∀ u ∈ U, Continuous (sol u) ∧ IsNonautRetardedSolOn τ F t₀ b u (sol u) ∧
      (∀ t ∈ Icc t₀ b, (t, historySlice τ (sol u) t) ∈ Ω) ∧
      ∀ z : ℝ → E, IsNonautRetardedSolOn τ F t₀ b u z →
        (∀ t ∈ Icc t₀ b, (t, historySlice τ z t) ∈ Ω) → EqOn z (sol u) (Icc (t₀ - τ) b) := by
    intro u hu
    have hRu : R (u, ψ u) = 0 := (hV₁_sub hu.1).trans hR_zero
    have huW : sliceMap τ t₀ b (ψ u) ∈ W := hu.2.2
    have huΩ : ∀ t ∈ Icc t₀ b, (t, historySlice τ (sol u) t) ∈ Ω := fun t ht ↦ by
      rw [hsol_slice u ⟨t, ht⟩]
      exact huW ⟨t, ht⟩
    have hinit : ∀ s : Icc (-τ) 0, sol u (t₀ + s.1) = u s := fun s ↦ by
      have hm : t₀ + s.1 ∈ Icc (t₀ - τ) b := ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      have hpt := congrArg (fun w : C(Icc (t₀ - τ) b, E) ↦ w ⟨t₀ + s.1, hm⟩) hRu
      change ψ u ⟨t₀ + s.1, hm⟩ - extHist hτ t₀ b u ⟨t₀ + s.1, hm⟩ -
        volterraExt τ hab (nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b (ψ u))) ⟨t₀ + s.1, hm⟩ = 0
        at hpt
      rw [volterraExt_of_le hab _ (by linarith [s.2.2]), sub_zero, sub_eq_zero,
        extHist_init hτ hab u s] at hpt
      exact (hsol_eq u hm).trans hpt
    have hint : ∀ r ∈ Icc t₀ b,
        sol u r = u (zIcc hτ) + ∫ s in t₀..r, F (s, historySlice τ (sol u) s) :=
      fun r hr ↦ by
        have hrm : r ∈ Icc (t₀ - τ) b := ⟨by linarith [hr.1], hr.2⟩
        have hpt := congrArg (fun w : C(Icc (t₀ - τ) b, E) ↦ w ⟨r, hrm⟩) hRu
        change ψ u ⟨r, hrm⟩ - extHist hτ t₀ b u ⟨r, hrm⟩ -
          volterraExt τ hab (nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b (ψ u))) ⟨r, hrm⟩ = 0 at hpt
        rw [extHist_of_ge hτ u hr.1, volterraExt_of_mem hab _ hr, sub_eq_zero] at hpt
        have hcongr : ∫ s in t₀..r,
            nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b (ψ u)) (projIcc t₀ b hab s) =
            ∫ s in t₀..r, F (s, historySlice τ (sol u) s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            have hsb : s ∈ Icc t₀ b := uIcc_subset_Icc ⟨le_rfl, hab⟩ hr hs
            rw [projIcc_of_mem hab hsb, nemytskiiOn_apply huW]
            simp [G, hsol_slice u ⟨s, hsb⟩]
        rw [hcongr] at hpt
        rw [hsol_eq u hrm, eq_add_of_sub_eq' hpt]
    have hFc_sol : ContinuousOn (fun s ↦ F (s, historySlice τ (sol u) s)) (Icc t₀ b) :=
      hF.1.comp (continuousOn_id.prodMk (continuousOn_historySlice (hsol_cont u).continuousOn)) huΩ
    have hsol_is :=
      (isNonautRetardedSolOn_iff_integral hτ hab (hsol_cont u).continuousOn hFc_sol).mpr
        ⟨hinit, hint⟩
    refine ⟨hsol_cont u, hsol_is, huΩ, fun z hz hzΩ ↦ ?_⟩
    exact eqOn_sol_Icc hF.1 (hF.isCompactLipschitzSnd hΩ hk) hz hsol_is hzΩ huΩ
  refine ⟨U, sol, ψ, hU_open, hu₀U, hsol_prop, hψU, fun u _ r ↦ (hsol_eq u r.2).symm,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have heval : (fun u ↦ sol u t) = (ContinuousMap.evalCLM (R := ℝ) ⟨t, ht⟩) ∘ ψ := by
      ext u; exact hsol_eq u ht
    rw [heval]
    exact (ContinuousMap.evalCLM (R := ℝ) ⟨t, ht⟩).contDiff.contDiffOn.comp hψU (mapsTo_univ _ _)
  · have heval2 : (fun u ↦ historySlice τ (sol u) t) =
        ((ContinuousMap.evalCLM (R := ℝ) (⟨t, ht⟩ : Icc t₀ b)).comp (sliceMap τ t₀ b)) ∘ ψ := by
      ext u s
      exact congrArg (fun w : H[τ, E] ↦ w s) (hsol_slice u ⟨t, ht⟩)
    rw [heval2]
    exact ((ContinuousMap.evalCLM (R := ℝ) (⟨t, ht⟩ : Icc t₀ b)).comp
      (sliceMap τ t₀ b)).contDiff.contDiffOn.comp hψU (mapsTo_univ _ _)

/-- **Local existence, uniqueness, and `C^k` smooth dependence** (Hale–Verduyn Lunel Ch. 2 Thm 4.1):
around any `(t₀, u₀) ∈ Ω` where `Ω` is open and `F ∈ C^{0,k}_b(Ω, E)` (`1 ≤ k ≤ ∞`), there exist
`c > 0`, an open neighborhood `U` of `u₀`, and unique local solutions remaining in `Ω` on
`[t₀, t₀ + c]` depending `C^k`-smoothly on `u ∈ U`. -/
theorem exists_local_contDiffOn_of_isContDiffBoundedSnd {τ t₀ : ℝ} {k : ℕ∞}
    {Ω : Set (ℝ × H[τ, E])} {F : ℝ × H[τ, E] → E} {u₀ : H[τ, E]}
    (hτ : 0 ≤ τ) (hΩ : IsOpen Ω) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k Ω F) (hu₀ : (t₀, u₀) ∈ Ω) :
    ∃ U : Set H[τ, E], ∃ c > 0, ∃ sol : H[τ, E] → ℝ → E,
      ∃ Φ : H[τ, E] → C(Icc (t₀ - τ) (t₀ + c), E),
      IsOpen U ∧ u₀ ∈ U ∧
      (∀ u ∈ U, Continuous (sol u) ∧ IsNonautRetardedSolOn τ F t₀ (t₀ + c) u (sol u) ∧
        (∀ t ∈ Icc t₀ (t₀ + c), (t, historySlice τ (sol u) t) ∈ Ω) ∧
        ∀ z : ℝ → E, IsNonautRetardedSolOn τ F t₀ (t₀ + c) u z →
          (∀ t ∈ Icc t₀ (t₀ + c), (t, historySlice τ z t) ∈ Ω) →
          EqOn z (sol u) (Icc (t₀ - τ) (t₀ + c))) ∧
      ContDiffOn ℝ k Φ U ∧ (∀ u ∈ U, ∀ r : Icc (t₀ - τ) (t₀ + c), Φ u r = sol u r.1) ∧
      (∀ t ∈ Icc (t₀ - τ) (t₀ + c), ContDiffOn ℝ k (fun u ↦ sol u t) U) ∧
      (∀ t ∈ Icc t₀ (t₀ + c), ContDiffOn ℝ k (fun u ↦ historySlice τ (sol u) t) U) := by
  obtain ⟨η, hη, c, hc, _, _, sol₀, hsol₀, _⟩ :=
    exists_local_sol_of_isCompactLipschitzSnd hτ hΩ hF.1 (hF.isCompactLipschitzSnd hΩ hk) hu₀
  obtain ⟨_, hy₀_sol, hy₀Ω, _⟩ := hsol₀ u₀ (mem_ball_self hη)
  obtain ⟨U, sol, Φ, hU, hu₀U, hsol, hΦ, hΦeq, hpt, hsl⟩ :=
    exists_isOpen_contDiffOn_isNonautRetardedSolOn hτ (by linarith : t₀ ≤ t₀ + c) hΩ hk hF
      hy₀_sol hy₀Ω
  exact ⟨U, c, hc, sol, Φ, hU, hu₀U, hsol, hΦ, hΦeq, hpt, hsl⟩

/-- **Global path-level `C^k` smooth dependence of `ODE.nonautRetardedSol`**:
for `F ∈ C^{0,k}_b([t₀, ∞) × C([-τ, 0], E), E)` (`1 ≤ k ≤ ∞`) and any `b ≥ t₀`, the map
`u ↦ nonautRetardedSol τ F t₀ u|_{[t₀ - τ, b]}` into `C(Icc (t₀ - τ) b, E)` is globally `C^k`. -/
theorem contDiff_nonautRetardedSol_path {τ t₀ b : ℝ} {k : ℕ∞} {F : ℝ × H[τ, E] → E}
    (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k (Ici t₀ ×ˢ univ) F) :
    ContDiff ℝ k (fun u : H[τ, E] ↦
      (⟨fun r : Icc (t₀ - τ) b ↦ nonautRetardedSol τ F t₀ u r.1,
        (continuous_nonautRetardedSol hτ
          (hF.isWeaklyNonlinear_of_convex_snd isOpen_univ convex_univ hk) u).comp
          continuous_subtype_val⟩ : C(Icc (t₀ - τ) b, E))) := by
  have hF_wn : IsWeaklyNonlinear (Ici t₀ ×ˢ univ) F :=
    hF.isWeaklyNonlinear_of_convex_snd isOpen_univ convex_univ hk
  have hF_icc : IsContDiffBoundedSnd k (Icc t₀ b ×ˢ univ) F :=
    hF.mono_of_isOpen_snd (prod_mono_left Icc_subset_Ici_self)
      (fun p hp ↦ by simp [hp.1])
      (fun p hp ↦ by simp [hp.1])
  have hF_cl : IsContDiffBoundedSnd k univ (timeClampField t₀ b F) := by
    rw [← univ_prod_univ]
    exact isContDiffBoundedSnd_timeClampField hab isOpen_univ hF_icc
  rw [contDiff_iff_contDiffAt]
  intro u₀
  have hy₀ : IsNonautRetardedSolOn τ (timeClampField t₀ b F) t₀ b u₀
      (nonautRetardedSol τ F t₀ u₀) :=
    (isNonautRetardedSolOn_timeClampField_iff le_rfl le_rfl).mpr
      (isNonautRetardedSolOn_nonautRetardedSol hτ hab hF_wn u₀)
  obtain ⟨U, sol, Φ, hU, hu₀U, hsol, hΦ, hΦeq, _, _⟩ :=
    exists_isOpen_contDiffOn_isNonautRetardedSolOn hτ hab isOpen_univ hk hF_cl hy₀
      (fun _ _ ↦ trivial)
  refine (hΦ.contDiffAt (hU.mem_nhds hu₀U)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hu₀U] with u hu
  have hyu : IsNonautRetardedSolOn τ (timeClampField t₀ b F) t₀ b u (nonautRetardedSol τ F t₀ u) :=
    (isNonautRetardedSolOn_timeClampField_iff le_rfl le_rfl).mpr
      (isNonautRetardedSolOn_nonautRetardedSol hτ hab hF_wn u)
  have heq := (hsol u hu).2.2.2 _ hyu (fun _ _ ↦ trivial)
  ext r
  rw [ContinuousMap.coe_mk, heq r.2, ← hΦeq u hu r]

/-- **Global pointwise `C^k` smooth dependence of `ODE.nonautRetardedSol`**:
for `F ∈ C^{0,k}_b([t₀, ∞) × C([-τ, 0], E), E)` (`1 ≤ k ≤ ∞`) and any `t ≥ t₀ - τ`, the map
`u ↦ nonautRetardedSol τ F t₀ u t` is globally `C^k`. -/
theorem contDiff_nonautRetardedSol {τ t₀ t : ℝ} {k : ℕ∞} {F : ℝ × H[τ, E] → E}
    (hτ : 0 ≤ τ) (ht : t₀ - τ ≤ t) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k (Ici t₀ ×ˢ univ) F) :
    ContDiff ℝ k (fun u : H[τ, E] ↦ nonautRetardedSol τ F t₀ u t) := by
  have hbm : t ∈ Icc (t₀ - τ) (max t t₀) := ⟨ht, le_max_left t t₀⟩
  exact (ContinuousMap.evalCLM (R := ℝ) ⟨t, hbm⟩).contDiff.comp
    (contDiff_nonautRetardedSol_path hτ (le_max_right t t₀) hk hF)

/-- **Global slice-level `C^k` smooth dependence of `ODE.nonautRetardedSol`**:
for `F ∈ C^{0,k}_b([t₀, ∞) × C([-τ, 0], E), E)` (`1 ≤ k ≤ ∞`) and any `t ≥ t₀`, the map
`u ↦ historySlice τ (nonautRetardedSol τ F t₀ u) t` is globally `C^k`. -/
theorem contDiff_historySlice_nonautRetardedSol {τ t₀ t : ℝ} {k : ℕ∞} {F : ℝ × H[τ, E] → E}
    (hτ : 0 ≤ τ) (ht : t₀ ≤ t) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k (Ici t₀ ×ˢ univ) F) :
    ContDiff ℝ k (fun u : H[τ, E] ↦ historySlice τ (nonautRetardedSol τ F t₀ u) t) := by
  have hF_wn : IsWeaklyNonlinear (Ici t₀ ×ˢ univ) F :=
    hF.isWeaklyNonlinear_of_convex_snd isOpen_univ convex_univ hk
  have hcomp :=
    ((ContinuousMap.evalCLM (R := ℝ) ⟨t, ht, le_rfl⟩).comp (sliceMap τ t₀ t)).contDiff.comp
      (contDiff_nonautRetardedSol_path hτ ht hk hF)
  have hfn : (fun u : H[τ, E] ↦ historySlice τ (nonautRetardedSol τ F t₀ u) t) =
      ((ContinuousMap.evalCLM (R := ℝ) ⟨t, ht, le_rfl⟩).comp (sliceMap τ t₀ t)) ∘
        (fun u : H[τ, E] ↦ ⟨fun r : Icc (t₀ - τ) t ↦ nonautRetardedSol τ F t₀ u r.1,
          (continuous_nonautRetardedSol hτ hF_wn u).comp continuous_subtype_val⟩) := by
    ext u s
    exact (sliceMap_eq_historySlice (continuous_nonautRetardedSol hτ hF_wn u).continuousOn
      ⟨t, ht, le_rfl⟩).symm ▸ rfl
  rw [hfn]
  exact hcomp

/-- **Linearized variational equation along a finite-horizon solution family**:
for any open neighborhood `U` of `u₀` carrying solutions `sol u` on `[t₀ - τ, b]` inside an open
set `Ω` where `F ∈ C^{0,k}_b(Ω, E)` (`1 ≤ k`), and any direction `v ∈ C(Icc (-τ) 0, E)`, the
directional Fréchet derivative `t ↦ fderiv ℝ (fun u ↦ sol u t) u₀ v` solves the linearized
retarded equation `z'(t) = D_2 F(t, [sol u₀]_t)[z_t]` on `[t₀, b]` with initial history `v`. -/
theorem exists_variational_isNonautRetardedSolOn {τ t₀ b : ℝ} {k : ℕ∞}
    {Ω : Set (ℝ × H[τ, E])} {F : ℝ × H[τ, E] → E} {U : Set H[τ, E]} {u₀ : H[τ, E]}
    {sol : H[τ, E] → ℝ → E} (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (hΩ : IsOpen Ω) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k Ω F) (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hsol : ∀ u ∈ U, IsNonautRetardedSolOn τ F t₀ b u (sol u) ∧
      ∀ t ∈ Icc t₀ b, (t, historySlice τ (sol u) t) ∈ Ω) (v : H[τ, E]) :
    ∃ z : ℝ → E, Continuous z ∧
      (∀ t ∈ Icc (t₀ - τ) b,
        DifferentiableAt ℝ (fun u ↦ sol u t) u₀ ∧ z t = fderiv ℝ (fun u ↦ sol u t) u₀ v) ∧
      IsNonautRetardedSolOn τ
        (fun p ↦ fderiv ℝ (fun w ↦ F (projIcc t₀ b hab p.1, w))
          (historySlice τ (sol u₀) (projIcc t₀ b hab p.1)) p.2) t₀ b v z := by
  have htb : t₀ - τ ≤ b := by linarith
  have hn : (k : ℕ∞ω) ≠ 0 := by
    intro h
    have hk0 : k = 0 := by exact_mod_cast h
    subst hk0; simp at hk
  obtain ⟨U', sol', Φ, hU', hu₀', hsol', hΦ, hΦeq, _, _⟩ :=
    exists_isOpen_contDiffOn_isNonautRetardedSolOn hτ hab hΩ hk hF (hsol u₀ hu₀).1 (hsol u₀ hu₀).2
  have hUU' : U ∩ U' ∈ 𝓝 u₀ := (hU.inter hU').mem_nhds ⟨hu₀, hu₀'⟩
  have heq_sol : ∀ u ∈ U ∩ U', ∀ r : Icc (t₀ - τ) b, sol u r.1 = Φ u r := fun u hu r ↦
    ((hsol' u hu.2).2.2.2 (sol u) (hsol u hu.1).1 (hsol u hu.1).2 r.2).trans (hΦeq u hu.2 r).symm
  let Ω' : Set (Icc t₀ b × H[τ, E]) := {p | (p.1.1, p.2) ∈ Ω}
  have hΩ' : IsOpen Ω' :=
    hΩ.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let G : Icc t₀ b → H[τ, E] → E := fun t w ↦ F (t.1, w)
  have hG_cont : ContinuousOn (uncurry G) Ω' :=
    hF.1.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp ↦ hp
  have hF_open := (isContDiffBoundedSnd_iff_of_isOpen hΩ).mp hF
  have hG_diff : ∀ p ∈ Ω', DifferentiableAt ℝ (G p.1) p.2 := fun p hp ↦
    (hF_open.2.1 (p.1.1, p.2) hp).differentiableAt hn
  have hG_fderiv : ContinuousOn (fun p : Icc t₀ b × H[τ, E] ↦ fderiv ℝ (G p.1) p.2) Ω' :=
    continuousOn_fderiv_of_iter1 ((hF_open.2.2 1 le_rfl hk).1.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp ↦ hp)
  have hslice_Φ : ∀ u ∈ U', ∀ t : Icc t₀ b,
      sliceMap τ t₀ b (Φ u) t = historySlice τ (sol' u) t.1 := fun u hu t ↦ by
    ext s
    rw [sliceMap_apply, hΦeq u hu ⟨t.1 + s.1, shiftMem_Icc t s⟩,
      historySlice_apply_of_continuous (hsol' u hu).1]
  have hΦW : ∀ u ∈ U', ∀ t : Icc t₀ b, (t, sliceMap τ t₀ b (Φ u) t) ∈ Ω' := fun u hu t ↦ by
    change (t.1, sliceMap τ t₀ b (Φ u) t) ∈ Ω
    rw [hslice_Φ u hu t]; exact (hsol' u hu).2.2.1 t.1 t.2
  have hΦ_fp : ∀ u ∈ U', Φ u = extHist hτ t₀ b u +
      volterraExt τ hab (nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b (Φ u))) := fun u hu ↦ by
    ext r; rw [ContinuousMap.add_apply, hΦeq u hu r]
    by_cases hr : r.1 ≤ t₀
    · rw [volterraExt_of_le hab _ hr, add_zero]
      let s : Icc (-τ) 0 := ⟨r.1 - t₀, by linarith [r.2.1], by linarith⟩
      have hsr : r = ⟨t₀ + s.1, by linarith [s.2.1], by linarith [s.2.2]⟩ := by ext; simp [s]
      rw [hsr, extHist_init hτ hab u s]; exact (hsol' u hu).2.1.init_apply s
    · have hrb : r.1 ∈ Icc t₀ b := ⟨(not_le.mp hr).le, r.2.2⟩
      rw [extHist_of_ge hτ u hrb.1, volterraExt_of_mem hab _ hrb]
      have hint := ((isNonautRetardedSolOn_iff_integral hτ hab (hsol' u hu).1.continuousOn
        (isNonautRetardedSolOn_comp_cont (hsol' u hu).2.1 hF.1 (hsol' u hu).2.2.1)).mp
        (hsol' u hu).2.1).2 r.1 hrb
      rw [hint]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsb : s ∈ Icc t₀ b := uIcc_subset_Icc ⟨le_rfl, hab⟩ hrb hs
      rw [projIcc_of_mem hab hsb, nemytskiiOn_apply (hΦW u hu), hslice_Φ u hu ⟨s, hsb⟩]
  have hΦ_diff : DifferentiableAt ℝ Φ u₀ :=
    (hΦ.contDiffAt (hU'.mem_nhds hu₀')).differentiableAt hn
  let A : C(Icc t₀ b, H[τ, E] →L[ℝ] E) :=
    ⟨fun t ↦ fderiv ℝ (G t) (sliceMap τ t₀ b (Φ u₀) t),
      hG_fderiv.comp_continuous (continuous_id.prodMk (sliceMap τ t₀ b (Φ u₀)).continuous)
        (hΦW u₀ hu₀')⟩
  have hRHS_d : HasFDerivAt
      (fun u ↦ extHist hτ t₀ b u +
        volterraExt τ hab (nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b (Φ u))))
      (extHist hτ t₀ b +
        ((volterraExt τ hab).comp
          ((ContinuousMap.applyContinuousLinearMap A).comp (sliceMap τ t₀ b))).comp
            (fderiv ℝ Φ u₀)) u₀ := by
    have hext_d := ContinuousLinearMap.hasFDerivAt (extHist (E := E) hτ t₀ b) (x := u₀)
    have hsl_d := ContinuousLinearMap.hasFDerivAt (sliceMap (E := E) τ t₀ b) (x := Φ u₀)
    have hnem_d := hasFDerivAt_nemytskiiOn hΩ' G hG_cont hG_diff hG_fderiv (hΦW u₀ hu₀')
    have hvol_d := ContinuousLinearMap.hasFDerivAt (volterraExt (E := E) τ hab)
      (x := nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b (Φ u₀)))
    have hγ_d : HasFDerivAt
        (fun γ ↦ volterraExt τ hab (nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b γ)))
        ((volterraExt τ hab).comp
          ((ContinuousMap.applyContinuousLinearMap A).comp (sliceMap τ t₀ b))) (Φ u₀) :=
      hvol_d.comp (Φ u₀) (hnem_d.comp (Φ u₀) hsl_d)
    exact hext_d.add (hγ_d.comp u₀ hΦ_diff.hasFDerivAt)
  have hLHS_d : HasFDerivAt
      (fun u ↦ extHist hτ t₀ b u +
        volterraExt τ hab (nemytskiiOn Ω' G hG_cont (sliceMap τ t₀ b (Φ u))))
      (fderiv ℝ Φ u₀) u₀ :=
    hΦ_diff.hasFDerivAt.congr_of_eventuallyEq
      (by filter_upwards [hU'.mem_nhds hu₀'] with u hu; exact (hΦ_fp u hu).symm)
  let h : C(Icc (t₀ - τ) b, E) := fderiv ℝ Φ u₀ v
  have hh_eq : h = extHist hτ t₀ b v +
      volterraExt τ hab (ContinuousMap.applyContinuousLinearMap A (sliceMap τ t₀ b h)) :=
    congrArg (fun L : H[τ, E] →L[ℝ] C(Icc (t₀ - τ) b, E) ↦ L v) (hLHS_d.unique hRHS_d)
  let z (r : ℝ) : E := h (projIcc (t₀ - τ) b htb r)
  have hz_cont : Continuous z := h.continuous.comp (continuous_projIcc (h := htb))
  have hz_pt : ∀ t ∈ Icc (t₀ - τ) b,
      DifferentiableAt ℝ (fun u ↦ sol u t) u₀ ∧ z t = fderiv ℝ (fun u ↦ sol u t) u₀ v := by
    intro t ht
    let ev : C(Icc (t₀ - τ) b, E) →L[ℝ] E := ContinuousMap.evalCLM (R := ℝ) ⟨t, ht⟩
    have hsol_d : HasFDerivAt (fun u ↦ sol u t) (ev.comp (fderiv ℝ Φ u₀)) u₀ :=
      ((ContinuousLinearMap.hasFDerivAt ev (x := Φ u₀)).comp u₀
        hΦ_diff.hasFDerivAt).congr_of_eventuallyEq
        (by filter_upwards [hUU'] with u hu; exact heq_sol u hu ⟨t, ht⟩)
    exact ⟨hsol_d.differentiableAt, by rw [hsol_d.fderiv]; simp [z, h, ev, projIcc_of_mem htb ht]⟩
  have hsol_u₀_slice : ∀ t : Icc t₀ b,
      sliceMap τ t₀ b (Φ u₀) t = historySlice τ (sol u₀) t.1 := fun t ↦ by
    rw [hslice_Φ u₀ hu₀' t]; ext s
    rw [historySlice_apply_of_continuous (hsol' u₀ hu₀').1,
      historySlice_apply_of_continuousOn
        ((hsol u₀ hu₀).1.continuousOn.mono (Icc_subset_Icc (by linarith [t.2.1]) t.2.2))]
    exact ((hsol' u₀ hu₀').2.2.2 (sol u₀) (hsol u₀ hu₀).1 (hsol u₀ hu₀).2 (shiftMem_Icc t s)).symm
  let F_lin : ℝ × H[τ, E] → E := fun p ↦
    fderiv ℝ (fun w ↦ F (projIcc t₀ b hab p.1, w))
      (historySlice τ (sol u₀) (projIcc t₀ b hab p.1)) p.2
  have hF_lin_eq : F_lin = fun p ↦ A (projIcc t₀ b hab p.1) p.2 := by
    ext ⟨s, w⟩; dsimp only [F_lin, A, G]; rw [ContinuousMap.coe_mk, hsol_u₀_slice _]
  have hF_lin_cont : Continuous F_lin := by
    rw [hF_lin_eq]
    exact isBoundedBilinearMap_apply.continuous.comp
      ((A.continuous.comp ((continuous_projIcc (h := hab)).comp continuous_fst)).prodMk
        continuous_snd)
  have hz_slice (s : Icc t₀ b) : sliceMap τ t₀ b h s = historySlice τ z s.1 := by
    ext θ; rw [sliceMap_apply, historySlice_apply_of_continuous hz_cont]
    simp [z, projIcc_of_mem htb (shiftMem_Icc s θ)]
  have hz_init : ∀ s : Icc (-τ) 0, z (t₀ + s.1) = v s := fun s ↦ by
    have hm : t₀ + s.1 ∈ Icc (t₀ - τ) b := ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have hpt := congrArg (fun w : C(Icc (t₀ - τ) b, E) ↦ w ⟨t₀ + s.1, hm⟩) hh_eq
    rw [ContinuousMap.add_apply, volterraExt_of_le hab _ (by linarith [s.2.2]), add_zero,
      extHist_init hτ hab v s] at hpt
    simpa [z, projIcc_of_mem htb hm] using hpt
  refine ⟨z, hz_cont, hz_pt, (isNonautRetardedSolOn_iff_integral hτ hab hz_cont.continuousOn
    (hF_lin_cont.comp_continuousOn (continuousOn_id.prodMk
      (continuousOn_historySlice hz_cont.continuousOn)))).mpr ⟨hz_init, fun r hr ↦ ?_⟩⟩
  have hrm : r ∈ Icc (t₀ - τ) b := ⟨by linarith [hr.1], hr.2⟩
  have hpt := congrArg (fun w : C(Icc (t₀ - τ) b, E) ↦ w ⟨r, hrm⟩) hh_eq
  rw [ContinuousMap.add_apply, extHist_of_ge hτ v hr.1, volterraExt_of_mem hab _ hr] at hpt
  rw [show z r = h ⟨r, hrm⟩ by simp [z, projIcc_of_mem htb hrm], hpt]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsb : s ∈ Icc t₀ b := uIcc_subset_Icc ⟨le_rfl, hab⟩ hr hs
  rw [ContinuousMap.applyContinuousLinearMap_apply, projIcc_of_mem hab hsb, hz_slice ⟨s, hsb⟩,
    hF_lin_eq]
  simp [projIcc_of_mem hab hsb]

/-- **Exponential Grönwall bound on the Fréchet derivative of a finite-horizon solution map**:
along any solution trajectory remaining in an open set `Ω` where `F ∈ C^{0,k}_b(Ω, E)` (`1 ≤ k`)
and `‖D_2 F(s, [sol u₀]_s)‖ ≤ M` on `[t₀, b]` (`0 ≤ M`), the Fréchet derivative with respect to
initial history satisfies `‖fderiv ℝ (fun u ↦ sol u t) u₀‖ ≤ Real.exp (M * (t - t₀))` for all
`t ∈ [t₀, b]`. -/
theorem norm_fderiv_isNonautRetardedSolOn_le {τ t₀ b M : ℝ} {k : ℕ∞}
    {Ω : Set (ℝ × H[τ, E])} {F : ℝ × H[τ, E] → E} {U : Set H[τ, E]} {u₀ : H[τ, E]}
    {sol : H[τ, E] → ℝ → E} (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (hΩ : IsOpen Ω) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k Ω F) (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hsol : ∀ u ∈ U, IsNonautRetardedSolOn τ F t₀ b u (sol u) ∧
      ∀ t ∈ Icc t₀ b, (t, historySlice τ (sol u) t) ∈ Ω)
    (hM_nn : 0 ≤ M)
    (hM : ∀ s ∈ Icc t₀ b, ‖fderiv ℝ (fun w ↦ F (s, w)) (historySlice τ (sol u₀) s)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc t₀ b) :
    ‖fderiv ℝ (fun u ↦ sol u t) u₀‖ ≤ Real.exp (M * (t - t₀)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  obtain ⟨z, hz_cont, hz_pt, hz_sol⟩ :=
    exists_variational_isNonautRetardedSolOn hτ hab hΩ hk hF hU hu₀ hsol v
  let F_lin : ℝ × H[τ, E] → E := fun p ↦
    fderiv ℝ (fun w ↦ F (projIcc t₀ b hab p.1, w))
      (historySlice τ (sol u₀) (projIcc t₀ b hab p.1)) p.2
  let z0 : ℝ → E := fun _ ↦ 0
  have hz0_slice (s : ℝ) : historySlice τ z0 s = 0 := by
    ext θ; simp [z0, historySlice_apply_of_continuous continuous_const]
  have hz0_sol : IsNonautRetardedSolOn τ F_lin t₀ b 0 z0 :=
    ⟨hτ, hab, continuousOn_const, fun _ ↦ rfl, fun s _ ↦ by
      simpa [F_lin, hz0_slice, z0] using hasDerivWithinAt_const s (Icc t₀ b) (0 : E)⟩
  have hA_cont : ContinuousOn (fun s ↦
      fderiv ℝ (fun w ↦ F (s, w)) (historySlice τ (sol u₀) s)) (Icc t₀ b) :=
    (hF.continuousOn_fderiv_snd
      (fun _ _ ↦ hΩ.preimage (continuous_const.prodMk continuous_id)) hk).comp
      (continuousOn_id.prodMk (continuousOn_historySlice (hsol u₀ hu₀).1.continuousOn))
      (hsol u₀ hu₀).2
  have hF_lin_cont : Continuous F_lin :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hA_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
        fun s ↦ (projIcc t₀ b hab s).2).comp continuous_fst).prodMk continuous_snd)
  have hlip : ∀ s ∈ Icc t₀ b,
      ‖F_lin (s, historySlice τ z s) - F_lin (s, historySlice τ z0 s)‖ ≤
        M * ‖historySlice τ z s - historySlice τ z0 s‖ := fun s hs ↦ by
    dsimp only [F_lin]; rw [projIcc_of_mem hab hs, ← map_sub]
    exact ((fderiv ℝ (fun w ↦ F (s, w)) _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _))
  have hbd := norm_sub_le_of_perturbed_isNonautRetardedSolOn hz_sol hz0_sol
    (hF_lin_cont.comp_continuousOn (continuousOn_id.prodMk
      (continuousOn_historySlice hz_cont.continuousOn)))
    (hF_lin_cont.comp_continuousOn (continuousOn_id.prodMk
      (continuousOn_historySlice hz0_sol.continuousOn)))
    hM_nn le_rfl hlip (fun _ _ ↦ by dsimp only [F_lin]; rw [sub_self, norm_zero]) ht
  rw [← (hz_pt t ⟨by linarith [ht.1], ht.2⟩).2]
  simpa [z0, mul_comm] using hbd

private lemma timeClamp_nonautRetardedSol_setup {τ t₀ b : ℝ} {k : ℕ∞} {F : ℝ × H[τ, E] → E}
    (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k (Ici t₀ ×ˢ univ) F) :
    IsContDiffBoundedSnd k univ (timeClampField t₀ b F) ∧
      ∀ u ∈ (univ : Set H[τ, E]),
        IsNonautRetardedSolOn τ (timeClampField t₀ b F) t₀ b u (nonautRetardedSol τ F t₀ u) ∧
        ∀ s ∈ Icc t₀ b, (s, historySlice τ (nonautRetardedSol τ F t₀ u) s) ∈ (univ : Set _) := by
  have hF_wn := hF.isWeaklyNonlinear_of_convex_snd isOpen_univ convex_univ hk
  have hF_icc : IsContDiffBoundedSnd k (Icc t₀ b ×ˢ univ) F :=
    hF.mono_of_isOpen_snd (prod_mono_left Icc_subset_Ici_self)
      (fun p hp ↦ by simp [hp.1]) (fun p hp ↦ by simp [hp.1])
  refine ⟨by
      rw [← univ_prod_univ]
      exact isContDiffBoundedSnd_timeClampField hab isOpen_univ hF_icc,
    fun u _ ↦ ⟨(isNonautRetardedSolOn_timeClampField_iff le_rfl le_rfl).mpr
      (isNonautRetardedSolOn_nonautRetardedSol hτ hab hF_wn u), fun _ _ ↦ trivial⟩⟩

/-- **Global variational retarded equation for `ODE.nonautRetardedSol`**. -/
theorem exists_variational_nonautRetardedSol {τ t₀ b : ℝ} {k : ℕ∞} {F : ℝ × H[τ, E] → E}
    (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k (Ici t₀ ×ˢ univ) F) (u₀ v : H[τ, E]) :
    ∃ z : ℝ → E, Continuous z ∧
      (∀ t ∈ Icc (t₀ - τ) b, z t = fderiv ℝ (fun u ↦ nonautRetardedSol τ F t₀ u t) u₀ v) ∧
      IsNonautRetardedSolOn τ
        (fun p ↦ fderiv ℝ (fun w ↦ F (projIcc t₀ b hab p.1, w))
          (historySlice τ (nonautRetardedSol τ F t₀ u₀) (projIcc t₀ b hab p.1)) p.2)
        t₀ b v z := by
  obtain ⟨hF_cl, hsol_cl⟩ := timeClamp_nonautRetardedSol_setup hτ hab hk hF
  obtain ⟨z, hz_c, hz_pt, hz_sol⟩ := exists_variational_isNonautRetardedSolOn hτ hab isOpen_univ
    hk hF_cl isOpen_univ (mem_univ u₀) hsol_cl v
  have hcl_eq : (fun p : ℝ × H[τ, E] ↦
      fderiv ℝ (fun w ↦ timeClampField t₀ b F (projIcc t₀ b hab p.1, w))
        (historySlice τ (nonautRetardedSol τ F t₀ u₀) (projIcc t₀ b hab p.1)) p.2) =
      (fun p ↦ fderiv ℝ (fun w ↦ F (projIcc t₀ b hab p.1, w))
        (historySlice τ (nonautRetardedSol τ F t₀ u₀) (projIcc t₀ b hab p.1)) p.2) := by
    ext ⟨s, w⟩
    have hfn : (fun q ↦ timeClampField t₀ b F (projIcc t₀ b hab s, q)) =
        fun q ↦ F (projIcc t₀ b hab s, q) := by
      ext q; exact timeClampField_eq_of_mem_Icc (projIcc t₀ b hab s).2 F q
    rw [hfn]
  rw [hcl_eq] at hz_sol
  exact ⟨z, hz_c, fun t ht ↦ (hz_pt t ht).2, hz_sol⟩

/-- **Global exponential Grönwall bound on `fderiv` of `ODE.nonautRetardedSol`**. -/
theorem norm_fderiv_nonautRetardedSol_le {τ t₀ t M : ℝ} {k : ℕ∞} {F : ℝ × H[τ, E] → E}
    (hτ : 0 ≤ τ) (ht : t₀ ≤ t) (hk : (1 : ℕ∞) ≤ k)
    (hF : IsContDiffBoundedSnd k (Ici t₀ ×ˢ univ) F) (u₀ : H[τ, E]) (hM_nn : 0 ≤ M)
    (hM : ∀ s ∈ Icc t₀ t,
      ‖fderiv ℝ (fun w ↦ F (s, w)) (historySlice τ (nonautRetardedSol τ F t₀ u₀) s)‖ ≤ M) :
    ‖fderiv ℝ (fun u ↦ nonautRetardedSol τ F t₀ u t) u₀‖ ≤ Real.exp (M * (t - t₀)) := by
  obtain ⟨hF_cl, hsol_cl⟩ := timeClamp_nonautRetardedSol_setup hτ ht hk hF
  refine norm_fderiv_isNonautRetardedSolOn_le hτ ht isOpen_univ hk hF_cl isOpen_univ
    (mem_univ u₀) hsol_cl hM_nn (fun s hs ↦ ?_) ⟨ht, le_rfl⟩
  have hfn : (fun w ↦ timeClampField t₀ t F (s, w)) = fun w ↦ F (s, w) := by
    ext w; exact timeClampField_eq_of_mem_Icc hs F w
  rw [hfn]; exact hM s hs

end SmoothDependence

section Witnesses

private lemma iteratedFDeriv_clm_add_two {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (j : ℕ) (x : E₁) :
    iteratedFDeriv ℝ (j + 2) L x = 0 := by
  rw [show j + 2 = (j + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right]
  have hfd : (fun y : E₁ ↦ fderiv ℝ L y) = fun _ ↦ L := by ext y v; simp
  rw [Function.comp_apply, hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) L]; simp

/-- Any time-independent continuous linear map `L : C(Icc (-τ) 0, E) →L[ℝ] E` belongs to
`C^{0,∞}_b(univ, E)`. -/
theorem isContDiffBoundedSnd_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ}
    (L : H[τ, E] →L[ℝ] E) :
    IsContDiffBoundedSnd (⊤ : ℕ∞) univ (fun p : ℝ × H[τ, E] ↦ L p.2) := by
  rw [isContDiffBoundedSnd_univ_iff]
  refine ⟨L.continuous.comp continuous_snd, fun _ ↦ L.contDiff, fun j hj₁ _ ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le hj₁ with ⟨m, rfl⟩
  cases m with
  | zero =>
    simp only [Nat.add_zero]
    have hpt (w : H[τ, E]) :
        iteratedFDeriv ℝ 1 (⇑L) w = (continuousMultilinearCurryFin1 ℝ H[τ, E] E).symm L := by
      ext v; simp [continuousMultilinearCurryFin1_symm_apply]
    have h1 : (fun p : ℝ × H[τ, E] ↦ iteratedFDeriv ℝ 1 (⇑L) p.2) =
        fun _ ↦ (continuousMultilinearCurryFin1 ℝ H[τ, E] E).symm L := funext fun p ↦ hpt p.2
    exact ⟨h1 ▸ continuous_const, ‖L‖, norm_nonneg L, fun p ↦ by
      change ‖iteratedFDeriv ℝ 1 (⇑L) p.2‖ ≤ ‖L‖
      rw [hpt p.2, LinearIsometryEquiv.norm_map]⟩
  | succ n =>
    have hlen : 1 + (n + 1) = n + 2 := by omega
    rw [hlen]
    have h2 : (fun p : ℝ × H[τ, E] ↦ iteratedFDeriv ℝ (n + 2) (⇑L) p.2) = 0 :=
      funext fun p ↦ iteratedFDeriv_clm_add_two L n p.2
    exact ⟨h2 ▸ continuous_const, 0, le_rfl, fun p ↦ by
      change ‖iteratedFDeriv ℝ (n + 2) (⇑L) p.2‖ ≤ 0
      rw [iteratedFDeriv_clm_add_two L n p.2, norm_zero]⟩

/-- **Non-vacuity witness 1**: the delayed linear equation `F(t, u) = K₀ • u(-τ)` on any Banach
space `E` lies in `C^{0,∞}_b(univ, E)`, and its global solution `ODE.nonautRetardedSol` is `C^∞` in
the initial history `u`. -/
theorem isContDiffBoundedSnd_eval_neg_tau {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 ≤ τ) (K₀ : ℝ) :
    IsContDiffBoundedSnd (⊤ : ℕ∞) univ
      (fun p : ℝ × H[τ, E] ↦ K₀ • p.2 ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩) := by
  let pt : Icc (-τ) 0 := ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩
  let ev : H[τ, E] →L[ℝ] E := ContinuousMap.evalCLM (R := ℝ) pt
  exact isContDiffBoundedSnd_clm (K₀ • ev)

theorem contDiff_infty_nonautRetardedSol_eval_neg_tau {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ t₀ t : ℝ} (hτ : 0 ≤ τ) (ht : t₀ - τ ≤ t) (K₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : H[τ, E] ↦
      nonautRetardedSol τ
        (fun p : ℝ × H[τ, E] ↦ K₀ • p.2 ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩) t₀ u t) :=
  contDiff_nonautRetardedSol (k := ⊤) hτ ht (by simp)
    ((isContDiffBoundedSnd_eval_neg_tau hτ K₀).mono_of_isOpen_snd (subset_univ _)
      (fun p hp ↦ by simp [hp.1]) (fun _ _ ↦ isOpen_univ))

/-- **Non-vacuity and sharpness witness 2**: the quadratic evaluation field `F(t, u) = (u 0)^2` on
`ℝ × C(Icc (-τ) 0, ℝ)` is NOT in `C^{0,1}_b(univ, ℝ)`, while lying in
`C^{0,∞}_b(univ ×ˢ ball 0 R, ℝ)` on every bounded open cylinder. -/
theorem not_isContDiffBoundedSnd_sq_eval_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    ¬ IsContDiffBoundedSnd 1 univ
      (fun p : ℝ × H[τ, ℝ] ↦ (p.2 ⟨0, neg_nonpos.mpr hτ, le_rfl⟩) ^ 2) := by
  intro h
  rw [isContDiffBoundedSnd_univ_iff] at h
  obtain ⟨_, M, hM, hbd⟩ := h.2.2 1 le_rfl le_rfl
  let s₀ : Icc (-τ) 0 := zIcc hτ
  let eval₀ : H[τ, ℝ] →L[ℝ] ℝ := ContinuousMap.evalCLM (R := ℝ) s₀
  let u₀ : H[τ, ℝ] := constHistory τ (M + 1)
  let w : H[τ, ℝ] := constHistory τ 1
  have heval_d : HasFDerivAt eval₀ eval₀ u₀ := ContinuousLinearMap.hasFDerivAt eval₀
  have hderiv : HasFDerivAt (fun v : H[τ, ℝ] ↦ (v s₀) ^ 2) ((2 * u₀ s₀) • eval₀) u₀ := by
    have hmul := heval_d.mul heval_d
    have hfn : (fun v : H[τ, ℝ] ↦ (v s₀) ^ 2) = fun v ↦ eval₀ v * eval₀ v := by ext v; exact sq _
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext v; simp [eval₀]; ring
  have hop : ‖((2 * u₀ s₀) • eval₀) w‖ ≤
      ‖fderiv ℝ (fun v : H[τ, ℝ] ↦ (v s₀) ^ 2) u₀‖ * ‖w‖ := by
    rw [← hderiv.fderiv]; exact ContinuousLinearMap.le_opNorm _ w
  have hbd₀ : ‖iteratedFDeriv ℝ 1 (fun v : H[τ, ℝ] ↦ (v s₀) ^ 2) u₀‖ ≤ M := hbd (0, u₀)
  have hle : ‖((2 * u₀ s₀) • eval₀) w‖ ≤ M * ‖w‖ :=
    hop.trans
      (mul_le_mul_of_nonneg_right (by rwa [norm_iteratedFDeriv_one] at hbd₀) (norm_nonneg w))
  have hnorm_w : ‖w‖ = 1 := by simp [w, norm_constHistory hτ]
  have hu₀s : u₀ s₀ = M + 1 := by simp [u₀]
  have hw0 : w s₀ = 1 := by simp [w]
  rw [hnorm_w, mul_one, FunLike.coe_smul, Pi.smul_apply, ContinuousMap.evalCLM_apply,
    hu₀s, hw0, smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
  linarith

theorem isContDiffBoundedSnd_sq_eval_zero_ball {τ R : ℝ} (hτ : 0 ≤ τ) :
    IsContDiffBoundedSnd (⊤ : ℕ∞) (univ ×ˢ ball (0 : H[τ, ℝ]) R)
      (fun p : ℝ × H[τ, ℝ] ↦ (p.2 ⟨0, neg_nonpos.mpr hτ, le_rfl⟩) ^ 2) := by
  let s₀ : Icc (-τ) 0 := zIcc hτ
  let eval₀ : H[τ, ℝ] →L[ℝ] ℝ := ContinuousMap.evalCLM (R := ℝ) s₀
  let g : ℝ → ℝ := fun x ↦ x ^ 2
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_id.pow 2
  have hS : ∀ p ∈ (univ ×ˢ ball (0 : H[τ, ℝ]) R : Set (ℝ × H[τ, ℝ])),
      IsOpen {v | (p.1, v) ∈ (univ ×ˢ ball (0 : H[τ, ℝ]) R : Set (ℝ × H[τ, ℝ]))} := fun _ _ ↦ by
    simp only [mem_prod, mem_univ, true_and]
    exact isOpen_ball
  rw [isContDiffBoundedSnd_iff_of_isOpen_snd hS]
  refine ⟨((continuous_pow 2).comp (eval₀.continuous.comp continuous_snd)).continuousOn,
    fun _ _ ↦ (hg_cd.comp eval₀.contDiff).contDiffAt, fun j _ _ ↦ ?_⟩
  have hcomp_pt : ∀ w : H[τ, ℝ], iteratedFDeriv ℝ j (fun v : H[τ, ℝ] ↦ (v s₀) ^ 2) w =
      (iteratedFDeriv ℝ j g (w s₀)).compContinuousLinearMap (fun _ ↦ eval₀) := fun w ↦
    eval₀.iteratedFDeriv_comp_right hg_cd w (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  have hcomp_eq : (fun p : ℝ × H[τ, ℝ] ↦ iteratedFDeriv ℝ j (fun v ↦ (v s₀) ^ 2) p.2) =
      fun p ↦ (iteratedFDeriv ℝ j g (p.2 s₀)).compContinuousLinearMap (fun _ ↦ eval₀) :=
    funext fun p ↦ hcomp_pt p.2
  let compCLM : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ℝ) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ H[τ, ℝ]) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.compContinuousLinearMap (fun _ ↦ eval₀)
        map_add' := fun _ _ ↦ by ext _; simp
        map_smul' := fun _ _ ↦ by ext _; simp }
      (‖eval₀‖ ^ j)
      (fun T ↦ (T.norm_compContinuousLinearMap_le (fun _ ↦ eval₀)).trans_eq
        (by simp [Finset.prod_const, mul_comm]))
  have hj_le : (j : ℕ∞ω) ≤ (⊤ : ℕ∞) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hc : Continuous (fun p : ℝ × H[τ, ℝ] ↦
      (iteratedFDeriv ℝ j g (p.2 s₀)).compContinuousLinearMap (fun _ ↦ eval₀)) :=
    compCLM.continuous.comp ((hg_cd.continuous_iteratedFDeriv hj_le).comp
      (eval₀.continuous.comp continuous_snd))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (max R 0)).exists_bound_of_continuousOn
    (hg_cd.continuous_iteratedFDeriv hj_le).continuousOn
  have heval_le : ‖eval₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [eval₀, one_mul] using v.norm_coe_le_norm s₀
  refine ⟨hcomp_eq.symm ▸ hc.continuousOn, max M 0 * 1 ^ j,
    mul_nonneg (le_max_right M 0) (by positivity), fun p hp ↦ ?_⟩
  change ‖iteratedFDeriv ℝ j (fun v : H[τ, ℝ] ↦ (v s₀) ^ 2) p.2‖ ≤ max M 0 * 1 ^ j
  rw [hcomp_pt p.2]
  have hp_ball : p.2 s₀ ∈ closedBall (0 : ℝ) (max R 0) := by
    rw [mem_closedBall_zero_iff]
    have hv : ‖p.2‖ < R := by simpa using hp.2
    exact (p.2.norm_coe_le_norm s₀).trans (hv.le.trans (le_max_left R 0))
  refine ((iteratedFDeriv ℝ j g (p.2 s₀)).norm_compContinuousLinearMap_le (fun _ ↦ eval₀)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul ((hM _ hp_ball).trans (le_max_left M 0))
    (pow_le_pow_left₀ (norm_nonneg _) heval_le j) (by positivity) (le_max_right M 0)

end Witnesses

end ODE

end
