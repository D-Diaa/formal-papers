module

public import PaperLib.Analysis.PDE.FractionalDiffusionWave.Basic
public import PaperLib.Analysis.SpecialFunctions.FractionalAdjoint

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spacetime Transposition for Fractional Diffusion-Wave Equations

Defines classical-strong spacetime solution predicates for the forward Caputo fractional
diffusion-wave problem and its backward Riemann--Liouville adjoint problem on smooth connected
domains $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), proves terminal-data vanishing for
interior-vanishing adjoint profiles, establishes second-order Caputo--Riemann--Liouville
integration by parts under joint Fubini integrability, proves the general spacetime transposition
identity, and provides a zero-data witness.

## Main declarations

* `PDE.IsFractionalAdjointSolution`, `PDE.isFractionalAdjointSolution_def`,
  `PDE.isFractionalAdjointSolution_iff`: classical-strong solution predicate for the backward
  fractional adjoint problem with homogeneous Dirichlet boundary condition.
* `PDE.IsFractionalForwardSolution`, `PDE.isFractionalForwardSolution_def`,
  `PDE.isFractionalForwardSolution_iff`: classical-strong solution predicate for the forward
  Caputo fractional diffusion-wave problem with partitioned Dirichlet boundary control.
* `PDE.eqOn_zero_terminalData_of_isFractionalAdjointSolution`: vanishing of terminal data
  $(w_0, w_1)$ on $\Omega$ when the adjoint density $w$ vanishes on $(0, T) \times \Omega$.
* `PDE.integral_caputoDerivOrder_two_mul_eq_of_integrableOn`: second-order
  Caputo--Riemann--Liouville integration by parts on $[a, b]$ under joint Fubini integrability.
* `PDE.integral_fractionalForward_mul_adjoint_eq`: spacetime transposition identity pairing a
  forward solution $u$ with an adjoint solution $(w, \varphi)$ across $(0, T) \times \Omega$.
* `PDE.zero_isFractionalAdjointAndForwardSolution`: zero-data witness inhabiting both
  `IsFractionalAdjointSolution` and `IsFractionalForwardSolution`.

All results are proved strictly under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PDE

/-! ### Solution Predicates and Terminal-Data Vanishing -/

/-- Classical-strong spacetime solution predicate for the backward fractional adjoint problem on
`(0, T) × Ω`: `I_{T⁻}^{2 - α} w = φ` in `(0, T) × Ω`, `∂_t² φ = Δw` in `(0, T) × Ω`,
`w = 0` on `(0, T) × frontier Ω`, and terminal data `(φ(T), ∂_t φ(T)) = (w₀, w₁)` on `Ω`. -/
def IsFractionalAdjointSolution {N : ℕ} (α T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (w φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (w₀ w₁ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x ∈ Ω, IntegrableOn (fun s ↦ w s x) (Ioo 0 T)) ∧
  (∀ x ∈ Ω,
    (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (fun s ↦ φ s x) t) ∧
    (∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun s ↦ φ s x) t) ∧
    IntegrableOn (fun s ↦ iteratedDeriv 2 (fun r ↦ φ r x) s) (Ioo 0 T)) ∧
  (∀ x ∈ Ω,
    EqOn (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) T (fun s ↦ w s x))
      (fun t ↦ φ t x) (Ioo 0 T)) ∧
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (w t)) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
    iteratedDeriv 2 (fun s ↦ φ s x) t = Laplacian.laplacian (w t) x) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, w t x = 0) ∧
  (∀ x ∈ Ω, φ T x = w₀ x ∧ deriv (fun s ↦ φ s x) T = w₁ x)

/-- Definitional unfolding of `IsFractionalAdjointSolution`. -/
theorem isFractionalAdjointSolution_def {N : ℕ} (α T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (w φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (w₀ w₁ : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsFractionalAdjointSolution α T Ω w φ w₀ w₁ =
      ((∀ x ∈ Ω, IntegrableOn (fun s ↦ w s x) (Ioo 0 T)) ∧
      (∀ x ∈ Ω,
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (fun s ↦ φ s x) t) ∧
        (∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun s ↦ φ s x) t) ∧
        IntegrableOn (fun s ↦ iteratedDeriv 2 (fun r ↦ φ r x) s) (Ioo 0 T)) ∧
      (∀ x ∈ Ω,
        EqOn (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) T (fun s ↦ w s x))
          (fun t ↦ φ t x) (Ioo 0 T)) ∧
      (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (w t)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        iteratedDeriv 2 (fun s ↦ φ s x) t = Laplacian.laplacian (w t) x) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, w t x = 0) ∧
      (∀ x ∈ Ω, φ T x = w₀ x ∧ deriv (fun s ↦ φ s x) T = w₁ x)) := by
  rw [IsFractionalAdjointSolution]

/-- Equivalence characterization of `IsFractionalAdjointSolution`. -/
@[simp]
theorem isFractionalAdjointSolution_iff {N : ℕ} (α T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (w φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (w₀ w₁ : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsFractionalAdjointSolution α T Ω w φ w₀ w₁ ↔
      (∀ x ∈ Ω, IntegrableOn (fun s ↦ w s x) (Ioo 0 T)) ∧
      (∀ x ∈ Ω,
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (fun s ↦ φ s x) t) ∧
        (∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun s ↦ φ s x) t) ∧
        IntegrableOn (fun s ↦ iteratedDeriv 2 (fun r ↦ φ r x) s) (Ioo 0 T)) ∧
      (∀ x ∈ Ω,
        EqOn (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) T (fun s ↦ w s x))
          (fun t ↦ φ t x) (Ioo 0 T)) ∧
      (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (w t)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        iteratedDeriv 2 (fun s ↦ φ s x) t = Laplacian.laplacian (w t) x) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, w t x = 0) ∧
      (∀ x ∈ Ω, φ T x = w₀ x ∧ deriv (fun s ↦ φ s x) T = w₁ x) :=
  Iff.rfl

/-- Classical-strong spacetime solution predicate for the forward Caputo fractional diffusion-wave
problem on `(0, T) × Ω` with boundary control `u = g` on `Γ₁` and `u = 0` on `Γ₂`:
`{}^C D_{0^+}^{2, α} u = Δu` in `(0, T) × Ω` and `u(0) = ∂_t u(0) = 0` on `Ω`. -/
def IsFractionalForwardSolution {N : ℕ} (α T : ℝ)
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (u g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x ∈ Ω,
    (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (fun s ↦ u s x) t) ∧
    (∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun s ↦ u s x) t) ∧
    IntegrableOn (fun s ↦ iteratedDeriv 2 (fun r ↦ u r x) s) (Ioo 0 T)) ∧
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
    MeasureTheory.caputoDerivOrder 2 α 0 (fun s ↦ u s x) t = Laplacian.laplacian (u t) x) ∧
  (∀ x ∈ Ω, u 0 x = 0 ∧ deriv (fun s ↦ u s x) 0 = 0) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Γ₁, u t x = g t x) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Γ₂, u t x = 0)

/-- Definitional unfolding of `IsFractionalForwardSolution`. -/
theorem isFractionalForwardSolution_def {N : ℕ} (α T : ℝ)
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (u g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsFractionalForwardSolution α T Ω Γ₁ Γ₂ u g =
      ((∀ x ∈ Ω,
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (fun s ↦ u s x) t) ∧
        (∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun s ↦ u s x) t) ∧
        IntegrableOn (fun s ↦ iteratedDeriv 2 (fun r ↦ u r x) s) (Ioo 0 T)) ∧
      (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        MeasureTheory.caputoDerivOrder 2 α 0 (fun s ↦ u s x) t = Laplacian.laplacian (u t) x) ∧
      (∀ x ∈ Ω, u 0 x = 0 ∧ deriv (fun s ↦ u s x) 0 = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Γ₁, u t x = g t x) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Γ₂, u t x = 0)) := by
  rw [IsFractionalForwardSolution]

/-- Equivalence characterization of `IsFractionalForwardSolution`. -/
@[simp]
theorem isFractionalForwardSolution_iff {N : ℕ} (α T : ℝ)
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (u g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsFractionalForwardSolution α T Ω Γ₁ Γ₂ u g ↔
      (∀ x ∈ Ω,
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (fun s ↦ u s x) t) ∧
        (∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun s ↦ u s x) t) ∧
        IntegrableOn (fun s ↦ iteratedDeriv 2 (fun r ↦ u r x) s) (Ioo 0 T)) ∧
      (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        MeasureTheory.caputoDerivOrder 2 α 0 (fun s ↦ u s x) t = Laplacian.laplacian (u t) x) ∧
      (∀ x ∈ Ω, u 0 x = 0 ∧ deriv (fun s ↦ u s x) 0 = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Γ₁, u t x = g t x) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Γ₂, u t x = 0) :=
  Iff.rfl

/-- If an adjoint solution `(w, φ)` satisfies `w = 0` on `(0, T) × Ω` with `0 < T`, then its
terminal data `(w₀, w₁)` vanish identically on `Ω`. -/
theorem eqOn_zero_terminalData_of_isFractionalAdjointSolution {N : ℕ} {α T : ℝ}
    (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {w φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {w₀ w₁ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : IsFractionalAdjointSolution α T Ω w φ w₀ w₁)
    (hw0 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, w t x = 0) :
    ∀ x ∈ Ω, w₀ x = 0 ∧ w₁ x = 0 := by
  intro x hxΩ
  obtain ⟨_, hφ_reg, hφ_eq, _, _, _, hφ_term⟩ := hw
  obtain ⟨hφ1, _, _⟩ := hφ_reg x hxΩ
  obtain ⟨hφT, hφ'T⟩ := hφ_term x hxΩ
  have hφ_zero : ∀ t ∈ Ioo 0 T, φ t x = 0 := by
    intro t ht
    have hrl : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) T (fun s ↦ w s x) t = 0 := by
      have hcongr : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) T (fun s ↦ w s x) t =
          MeasureTheory.riemannLiouvilleIntegralRight (2 - α) T (0 : ℝ → ℝ) t :=
        MeasureTheory.riemannLiouvilleIntegralRight_congr fun s hs ↦
          hw0 s ⟨ht.1.trans hs.1, hs.2⟩ x hxΩ
      rw [hcongr, MeasureTheory.riemannLiouvilleIntegralRight_zero]
    exact (hφ_eq x hxΩ ht).symm.trans hrl
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hφT_cont : ContinuousAt (fun s ↦ φ s x) T := (hφ1 T hT_mem).continuousAt
  have hφ_ev : ∀ᶠ t in 𝓝[<] T, φ t x = 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hT]
    exact eventually_nhdsWithin_of_forall hφ_zero
  have hw0_eq : w₀ x = 0 := by
    rw [← hφT]
    exact tendsto_nhds_unique (hφT_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hφ_ev.mono fun _ h ↦ h.symm))
  have hφ'_cont : ContinuousAt (deriv (fun s ↦ φ s x)) T :=
    (((hφ1 T hT_mem).fderiv_right (m := 0) le_rfl).clm_apply contDiffAt_const).continuousAt
  have hφ'_ev : ∀ᶠ t in 𝓝[<] T, deriv (fun s ↦ φ s x) t = 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hT]
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    have hev : (fun s ↦ φ s x) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) hφ_zero
    rw [hev.deriv_eq, deriv_const]
  have hw1_eq : w₁ x = 0 := by
    rw [← hφ'T]
    exact tendsto_nhds_unique (hφ'_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hφ'_ev.mono fun _ h ↦ h.symm))
  exact ⟨hw0_eq, hw1_eq⟩

/-! ### Caputo--Riemann--Liouville IBP and Spacetime Transposition -/

private lemma continuousOn_deriv_of_contDiffAt_one {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t) :
    ContinuousOn (deriv f) (Icc a b) := by
  intro t ht
  have h0 : ContDiffAt ℝ 0 (fderiv ℝ f) t := (hf t ht).fderiv_right (m := 0) le_rfl
  exact (h0.clm_apply contDiffAt_const).continuousAt.continuousWithinAt

private lemma intervalIntegral_ibp_of_contDiffAt_one_two {a b : ℝ} (hab : a < b)
    {f g : ℝ → ℝ}
    (hf1 : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t)
    (hf2 : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 f t)
    (hf'' : IntegrableOn (iteratedDeriv 2 f) (Ioo a b))
    (hg1 : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g t) :
    (∫ t in a..b, iteratedDeriv 2 f t * g t) =
      deriv f b * g b - deriv f a * g a - ∫ t in a..b, deriv f t * deriv g t := by
  have hf'_cont : ContinuousOn (deriv f) (Icc a b) := continuousOn_deriv_of_contDiffAt_one hf1
  have hg_cont : ContinuousOn g (Icc a b) := fun t ht ↦
    (hg1 t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn (deriv g) (Icc a b) := continuousOn_deriv_of_contDiffAt_one hg1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hi1 : IntegrableOn (fun t ↦ iteratedDeriv 2 f t * g t) (Ioo a b) := by
    have hmul : IntegrableOn (fun t ↦ g t * iteratedDeriv 2 f t) (Ioo a b) := by
      refine hf''.bdd_mul (c := M)
        ((hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hM t (Ioo_subset_Icc_self ht)
    exact hmul.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioo
  have hi2 : IntegrableOn (fun t ↦ deriv f t * deriv g t) (Ioo a b) :=
    (hf'_cont.mul hg'_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ deriv f s * g s)
        (iteratedDeriv 2 f t * g t + deriv f t * deriv g t) t := by
    intro t ht
    have hdf : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (((hf2 t ht).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const |>.differentiableAt (by norm_num)).hasDerivAt
    have hdg : HasDerivAt g (deriv g t) t :=
      ((hg1 t (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num)).hasDerivAt
    exact hdf.mul hdg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hf'_cont.mul hg_cont) hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr (hi1.add hi2))
  simp only [Pi.mul_apply] at hftc
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hi1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hi2)] at hftc
  linarith

/-- **Second-Order Caputo--Riemann--Liouville Integration by Parts on `[a, b]`**:
for `a < b`, `u, φ ∈ C¹([a, b]) ∩ C²((a, b))` with `u'', φ'' ∈ L¹(a, b)`, `u(a) = u'(a) = 0`,
`I_{b⁻}^{2 - α} w = φ` on `(a, b)`, and joint Fubini integrability of the fractional kernel,
`∫_a^b ({}^C D_{a^+}^{2, α} u)(t) w(t) dt = u'(b) φ(b) - u(b) φ'(b) + ∫_a^b u(t) φ''(t) dt`. -/
theorem integral_caputoDerivOrder_two_mul_eq_of_integrableOn {α a b : ℝ}
    {u w φ : ℝ → ℝ} (hab : a < b)
    (hu1 : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 u t)
    (hu2 : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 u t)
    (hu'' : IntegrableOn (iteratedDeriv 2 u) (Ioo a b))
    (hu0 : u a = 0) (hu'0 : deriv u a = 0)
    (hφ1 : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 φ t)
    (hφ2 : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 φ t)
    (hφ'' : IntegrableOn (iteratedDeriv 2 φ) (Ioo a b))
    (hφ_eq : EqOn (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) b w) φ (Ioo a b))
    (hfubini : IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
        iteratedDeriv 2 u p.2 * w p.1)
      {p : ℝ × ℝ | p ∈ Ioo a b ×ˢ Ioo a b ∧ p.2 < p.1}) :
    ∫ t in a..b, MeasureTheory.caputoDerivOrder 2 α a u t * w t =
      deriv u b * φ b - u b * deriv φ b + ∫ t in a..b, u t * iteratedDeriv 2 φ t := by
  have hstep1 : (∫ t in a..b, MeasureTheory.caputoDerivOrder 2 α a u t * w t) =
      ∫ t in a..b, iteratedDeriv 2 u t * φ t := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hcap : (∫ t in Ioo a b, MeasureTheory.caputoDerivOrder 2 α a u t * w t) =
        ∫ s in Ioo a b, iteratedDeriv 2 u s *
          MeasureTheory.riemannLiouvilleIntegralRight (2 - α) b w s := by
      simp_rw [MeasureTheory.caputoDerivOrder_def, show ((2 : ℕ) : ℝ) - α = 2 - α by norm_num]
      exact MeasureTheory.integral_riemannLiouvilleIntegral_mul_eq_of_integrableOn hfubini
    rw [hcap]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hφ_eq ht]
  have hibp1 := intervalIntegral_ibp_of_contDiffAt_one_two hab hu1 hu2 hu'' hφ1
  have hibp2 := intervalIntegral_ibp_of_contDiffAt_one_two hab hφ1 hφ2 hφ'' hu1
  have hcomm : (∫ t in a..b, deriv φ t * deriv u t) = ∫ t in a..b, deriv u t * deriv φ t := by
    refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hcomm2 : (∫ t in a..b, iteratedDeriv 2 φ t * u t) =
      ∫ t in a..b, u t * iteratedDeriv 2 φ t := by
    refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hcomm, hcomm2] at hibp2
  rw [hu'0, zero_mul, sub_zero] at hibp1
  rw [hu0, mul_zero, sub_zero] at hibp2
  linarith

private lemma integrable_surfaceMeasure_of_continuous {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.PDE.surfaceMeasure Ω) := by
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    ⟨surfaceMeasure_lt_top_allDim hN hΩ⟩
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
  exact hC x hx

/-- **General Spacetime Transposition Identity (`N ≥ 1`)**: for any smooth connected domain
`Ω ⊆ ℝ^N` (`N ≥ 1`), measurable boundary partition `frontier Ω = Γ₁ ∪ Γ₂`, forward solution `u`
with Dirichlet control `g` on `Γ₁` and `0` on `Γ₂`, and adjoint solution `(w, φ)` with terminal
data `(z₀, z₁)`,
`∫_Ω u(T) z₁ - ∫_Ω ∂_t u(T) z₀ = ∫_0^T ∫_{Γ₁} g(t, x) ∂_ν w(t, x) dσ dt`. -/
theorem integral_fractionalForward_mul_adjoint_eq {N : ℕ} (hN : 1 ≤ N)
    {α T : ℝ} (hT : 0 < T)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂)
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u g w φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {z₀ z₁ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsFractionalForwardSolution α T Ω Γ₁ Γ₂ u g)
    (hw : IsFractionalAdjointSolution α T Ω w φ z₀ z₁)
    (hfubini : ∀ x ∈ Ω, IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
        iteratedDeriv 2 (fun r ↦ u r x) p.2 * w p.1 x)
      {p : ℝ × ℝ | p ∈ Ioo 0 T ×ˢ Ioo 0 T ∧ p.2 < p.1})
    (hint_uz1 : IntegrableOn (fun x ↦ u T x * z₁ x) Ω)
    (hint_u'z0 : IntegrableOn (fun x ↦ deriv (fun s ↦ u s x) T * z₀ x) Ω)
    (hint_Δuw : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ Laplacian.laplacian (u p.1) p.2 * w p.1 p.2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)))
    (hint_uΔw : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u p.1 p.2 * Laplacian.laplacian (w p.1) p.2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω))) :
    (∫ x in Ω, u T x * z₁ x) - (∫ x in Ω, deriv (fun s ↦ u s x) T * z₀ x) =
      ∫ t in (0 : ℝ)..T, ∫ x in Γ₁, g t x * outwardNormalDeriv ρ (w t) x
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have htime : ∀ x ∈ Ω,
      (∫ t in Ioo 0 T, Laplacian.laplacian (u t) x * w t x) =
        deriv (fun s ↦ u s x) T * z₀ x - u T x * z₁ x +
          ∫ t in Ioo 0 T, u t x * Laplacian.laplacian (w t) x := by
    intro x hxΩ
    obtain ⟨hu1, hu2, hu''⟩ := hu.1 x hxΩ
    obtain ⟨hu0, hu'0⟩ := hu.2.2.2.1 x hxΩ
    obtain ⟨hφ1, hφ2, hφ''⟩ := hw.2.1 x hxΩ
    obtain ⟨hz0, hz1⟩ := hw.2.2.2.2.2.2 x hxΩ
    have hibp := integral_caputoDerivOrder_two_mul_eq_of_integrableOn hT hu1 hu2 hu''
      hu0 hu'0 hφ1 hφ2 hφ'' (hw.2.2.1 x hxΩ) (hfubini x hxΩ)
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hz0, hz1] at hibp
    have hlhs : (∫ t in Ioo 0 T, Laplacian.laplacian (u t) x * w t x) =
        ∫ t in Ioo 0 T, MeasureTheory.caputoDerivOrder 2 α 0 (fun s ↦ u s x) t * w t x :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hu.2.2.1 t ht x hxΩ]
    have hrhs : (∫ t in Ioo 0 T, u t x * Laplacian.laplacian (w t) x) =
        ∫ t in Ioo 0 T, u t x * iteratedDeriv 2 (fun s ↦ φ s x) t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hw.2.2.2.2.1 t ht x hxΩ]
    rw [hlhs, hrhs, hibp]
  have hspace : ∀ t ∈ Ioo 0 T,
      (∫ x in Ω, Laplacian.laplacian (u t) x * w t x) -
        (∫ x in Ω, u t x * Laplacian.laplacian (w t) x) =
      -(∫ x in Γ₁, g t x * outwardNormalDeriv ρ (w t) x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
    intro t ht
    have hut := hu.2.1 t ht
    have hwt := hw.2.2.2.1 t ht
    have hcl := hΩ.isSmoothBoundedDomain.isCompact_closure
    have hi1 : IntegrableOn (fun x ↦ Laplacian.laplacian (u t) x * w t x) Ω :=
      ((hut.continuous_laplacian.mul hwt.continuous).continuousOn.integrableOn_compact
        hcl).mono_set subset_closure
    have hi2 : IntegrableOn (fun x ↦ u t x * Laplacian.laplacian (w t) x) Ω :=
      ((hut.continuous.mul hwt.continuous_laplacian).continuousOn.integrableOn_compact
        hcl).mono_set subset_closure
    rw [← integral_sub hi1 hi2,
      greenSecondIdentity_of_eq_zero_frontier_allDim hN hΩ hρ_cd hρ_pos hρ_zero hρ_norm
        hut hwt (hw.2.2.2.2.2.1 t ht)]
    have hsurf_int : Integrable (fun x ↦ u t x * outwardNormalDeriv ρ (w t) x)
        (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surfaceMeasure_of_continuous hN hΩ.isSmoothBoundedDomain
        (hut.continuous.mul ((hwt.continuous_gradient (by norm_num)).inner
          (hρ_cd.continuous_gradient (by simp)).neg))
    exact neg_integral_surfaceMeasure_boundaryControl hpart
      (hu.2.2.2.2.1 t ht) (hu.2.2.2.2.2 t ht) hsurf_int
  have hint_t1 : IntegrableOn (fun t ↦ ∫ x in Ω, Laplacian.laplacian (u t) x * w t x)
      (Ioo 0 T) := hint_Δuw.integral_prod_left
  have hint_t2 : IntegrableOn (fun t ↦ ∫ x in Ω, u t x * Laplacian.laplacian (w t) x)
      (Ioo 0 T) := hint_uΔw.integral_prod_left
  have hswap1 : (∫ t in Ioo 0 T, ∫ x in Ω, Laplacian.laplacian (u t) x * w t x) =
      ∫ x in Ω, ∫ t in Ioo 0 T, Laplacian.laplacian (u t) x * w t x :=
    integral_integral_swap hint_Δuw
  have hswap2 : (∫ t in Ioo 0 T, ∫ x in Ω, u t x * Laplacian.laplacian (w t) x) =
      ∫ x in Ω, ∫ t in Ioo 0 T, u t x * Laplacian.laplacian (w t) x :=
    integral_integral_swap hint_uΔw
  have hchain : (∫ x in Ω, deriv (fun s ↦ u s x) T * z₀ x) - (∫ x in Ω, u T x * z₁ x) +
      (∫ x in Ω, ∫ t in Ioo 0 T, u t x * Laplacian.laplacian (w t) x) =
      (∫ t in Ioo 0 T, ∫ x in Ω, u t x * Laplacian.laplacian (w t) x) -
        ∫ t in Ioo 0 T, ∫ x in Γ₁, g t x * outwardNormalDeriv ρ (w t) x
          ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    have hint_x2 : IntegrableOn (fun x ↦ ∫ t in Ioo 0 T, u t x * Laplacian.laplacian (w t) x) Ω :=
      hint_uΔw.integral_prod_right
    have h1a : (∫ x in Ω, deriv (fun s ↦ u s x) T * z₀ x - u T x * z₁ x +
        ∫ t in Ioo 0 T, u t x * Laplacian.laplacian (w t) x) =
        (∫ x in Ω, deriv (fun s ↦ u s x) T * z₀ x - u T x * z₁ x) +
          ∫ x in Ω, ∫ t in Ioo 0 T, u t x * Laplacian.laplacian (w t) x :=
      integral_add (hint_u'z0.sub hint_uz1) hint_x2
    have h1b : (∫ x in Ω, deriv (fun s ↦ u s x) T * z₀ x - u T x * z₁ x) =
        (∫ x in Ω, deriv (fun s ↦ u s x) T * z₀ x) - ∫ x in Ω, u T x * z₁ x :=
      integral_sub hint_u'z0 hint_uz1
    have h1 : (∫ x in Ω, ∫ t in Ioo 0 T, Laplacian.laplacian (u t) x * w t x) =
        (∫ x in Ω, deriv (fun s ↦ u s x) T * z₀ x) - (∫ x in Ω, u T x * z₁ x) +
          ∫ x in Ω, ∫ t in Ioo 0 T, u t x * Laplacian.laplacian (w t) x := by
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet htime, h1a, h1b]
    have h2 : (∫ t in Ioo 0 T, (∫ x in Ω, Laplacian.laplacian (u t) x * w t x) -
          (∫ x in Ω, u t x * Laplacian.laplacian (w t) x)) =
        -(∫ t in Ioo 0 T, ∫ x in Γ₁, g t x * outwardNormalDeriv ρ (w t) x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hspace, integral_neg]
    rw [integral_sub hint_t1 hint_t2, hswap1, hswap2, h1] at h2
    linarith
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  linarith

/-! ### Zero-Data Witness -/

/-- **Zero-Data Witness**: the identically zero fields satisfy both
`IsFractionalAdjointSolution` (with zero terminal data) and `IsFractionalForwardSolution`
(with zero boundary control) for any `N : ℕ`, `α, T : ℝ`, and `Ω, Γ₁, Γ₂ ⊆ ℝ^N`. -/
theorem zero_isFractionalAdjointAndForwardSolution {N : ℕ} (α T : ℝ)
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N))) :
    IsFractionalAdjointSolution α T Ω 0 0 0 0 ∧
      IsFractionalForwardSolution α T Ω Γ₁ Γ₂ 0 0 := by
  have hid0 : ∀ s : ℝ, iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := by
    intro s
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp
  have hlap0 : ∀ x : EuclideanSpace ℝ (Fin N),
      Laplacian.laplacian (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
    intro x
    rw [TauCeti.laplacian_eq_traceL]
    have hf0 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin N) → ℝ) = 0 := by
      ext y v
      simp
    rw [hf0]
    have hf00 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) x =
        0 := by
      ext v w
      simp
    rw [hf00, map_zero]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro _ _
    exact integrableOn_zero
  · intro _ _
    refine ⟨fun _ _ ↦ contDiffAt_const, fun _ _ ↦ contDiffAt_const, ?_⟩
    exact (integrableOn_zero (μ := volume) (s := Ioo 0 T)).congr_fun
      (fun s _ ↦ (hid0 s).symm) measurableSet_Ioo
  · intro _ _ t _
    exact MeasureTheory.riemannLiouvilleIntegralRight_zero (2 - α) T t
  · intro _ _
    exact contDiff_const
  · intro t _ x _
    change iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) t =
      Laplacian.laplacian (0 : EuclideanSpace ℝ (Fin N) → ℝ) x
    rw [hid0 t, hlap0 x]
  · intro _ _ _ _
    rfl
  · intro _ _
    exact ⟨rfl, deriv_const T 0⟩
  · intro _ _
    refine ⟨fun _ _ ↦ contDiffAt_const, fun _ _ ↦ contDiffAt_const, ?_⟩
    exact (integrableOn_zero (μ := volume) (s := Ioo 0 T)).congr_fun
      (fun s _ ↦ (hid0 s).symm) measurableSet_Ioo
  · intro _ _
    exact contDiff_const
  · intro t _ x _
    change MeasureTheory.caputoDerivOrder 2 α 0 (0 : ℝ → ℝ) t =
      Laplacian.laplacian (0 : EuclideanSpace ℝ (Fin N) → ℝ) x
    rw [MeasureTheory.caputoDerivOrder_zero, hlap0 x]
  · intro _ _
    exact ⟨rfl, deriv_const 0 0⟩
  · intro _ _ _ _
    rfl
  · intro _ _ _ _
    rfl

end PDE

end
