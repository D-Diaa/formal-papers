/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.DiskControlBlowup
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.ODE.LocalFlow

/-!
# Local Hyperbolic Stratification and Switching-Contact Regularity for Disk Control

This module builds on `PaperLib.Optimization.Control.DiskControlSingularity` and
`PaperLib.Optimization.Control.DiskControlBlowup` over an arbitrary finite-dimensional real normed
state space `E` to establish:

1. Local smooth maximized Hamiltonian flow away from the singular locus `Σ` (covering the open
   stratum `S₀`);
2. Surjectivity of the switching-function pair `(H₁, H₂)` Fréchet derivative whenever `F₁(x)` and
   `F₂(x)` are linearly independent;
3. Local `C^(n+1)` hyperbolic stratification and contact-point regularity around any hyperbolic
   singular point `z̄ ∈ Σ₋` where `F₁(z̄.1)` and `F₂(z̄.1)` are linearly independent:
   codimension-one embedded switching submanifolds `S^s`, `S^u` flattened via
   `TauCeti.IsSliceChart` onto model hyperplanes of dimension `2 * dim E - 1`, smooth
   switching-time and singular-contact maps `t̄`, `z_*`, continuous concatenated extremal flow
   `C^(n+1)` off `{(t̄(z₀), z₀)}`, and explicit left/right switching velocities at `t = t̄(z₀)`.

## Main declarations

- `PaperLib.Optimization.Control.surjective_fderiv_switchingPair_of_linearIndependent`:
  surjectivity of `D(H₁, H₂)_z` from linear independence of `F₁(z.1)` and `F₂(z.1)`.
- `PaperLib.Optimization.Control.exists_contDiffAt_diskSmoothExtremalFlow_of_notMem`: local
  `C^(n+1)` maximized Hamiltonian flow around any non-singular point `z₀ ∉ Σ`.
- `PaperLib.Optimization.Control.exists_fullNeighborhood_diskSeparatrices`: full-neighborhood
  incoming and outgoing `C^(n+1)` separatrix charts around a hyperbolic singular point.
- `PaperLib.Optimization.Control.exists_diskSwitchingStratification`: local hyperbolic
  stratification and contact-point regularity around `z̄ ∈ Σ₋`.

## References

- G. Stefani, U. Boscain, J.-P. Gauthier, A. Sarychev, and M. Sigalotti (eds.),
  *Geometric Control Theory and Sub-Riemannian Geometry*, Springer INdAM Series **5** (2014).
- L. Cesari, *Optimization—Theory and Applications*, Springer Applications of Mathematics **17**
  (1983).
- J.-B. Caillau and B. Bonnard, *Riemannian metric of the averaged energy minimization problem in
  orbital transfer with low thrust*, Ann. Inst. H. Poincaré C Anal. Non Linéaire (2006).
- A. A. Agrachev, *Feedback-Invariant Optimal Control Theory and Differential Geometry, II.
  Jacobi Curves for Singular Extremals*, J. Dynamical and Control Systems (1998).
-/

public section

open Filter Set TauCeti Dynamics
open scoped ContDiff Topology

noncomputable section

namespace PaperLib.Optimization.Control

section Stratification

universe u

private lemma contDiffAt_diskExtremalField_univ {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} {F₀ F₁ F₂ : E → E}
    {z : E × StrongDual ℝ E} {u : ℝ × ℝ}
    (hF₀ : ContDiffAt ℝ (n + 1) F₀ z.1) (hF₁ : ContDiffAt ℝ (n + 1) F₁ z.1)
    (hF₂ : ContDiffAt ℝ (n + 1) F₂ z.1) :
    ContDiffAt ℝ n (fun p : (E × StrongDual ℝ E) × (ℝ × ℝ) ↦
      diskExtremalField F₀ F₁ F₂ p.1 p.2) (z, u) := by
  have hX : ∀ F : E → E, ContDiffAt ℝ (n + 1) F z.1 →
      ContDiffAt ℝ n (fun w : E × StrongDual ℝ E ↦
        strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F) w) z := by
    intro F hF
    have hev : (fun w : E × StrongDual ℝ E ↦
          strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F) w) =ᶠ[𝓝 z]
        fun w ↦ (F w.1, -(w.2.comp (fderiv ℝ F w.1))) := by
      have hd : ∀ᶠ x in 𝓝 z.1, DifferentiableAt ℝ F x :=
        ((hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ n + 1)).eventually (by simp)).mono
          fun _ hx ↦ hx.differentiableAt one_ne_zero
      filter_upwards [continuousAt_fst.eventually hd] with w hw
      exact hamiltonianVectorField_linearHamiltonian hw
    have hcomp : ContDiffAt ℝ n (fun w : E × StrongDual ℝ E ↦
        -(w.2.comp (fderiv ℝ F w.1))) z := by
      have hbil : ContDiff ℝ n (fun p : StrongDual ℝ E × (E →L[ℝ] E) ↦ p.1.comp p.2) :=
        (ContinuousLinearMap.compL ℝ E E ℝ).isBoundedBilinearMap.contDiff
      exact (hbil.contDiffAt.comp z
        (contDiffAt_snd.prodMk ((hF.fderiv_right le_rfl).comp z contDiffAt_fst))).neg
    exact (((hF.of_le (by simp)).comp z contDiffAt_fst).prodMk hcomp).congr_of_eventuallyEq hev
  have h0 := (hX F₀ hF₀).comp (z, u) contDiffAt_fst
  have h1 := (hX F₁ hF₁).comp (z, u) contDiffAt_fst
  have h2 := (hX F₂ hF₂).comp (z, u) contDiffAt_fst
  exact (h0.add ((contDiffAt_fst.comp (z, u) contDiffAt_snd).smul h1)).add
    ((contDiffAt_snd.comp (z, u) contDiffAt_snd).smul h2)

/-- Local smooth maximized Hamiltonian flow away from the singular locus `Σ`.
Around any non-singular point `z₀ ∉ Σ` where `F₀, F₁, F₂` are `C^(n+2)` on an open neighborhood
`U_E` of `z₀.1`, the maximized Hamiltonian vector field `X_{H^{max}}` admits a `C^(n+1)` local
flow `(z, t) ↦ Φ z t` solving `d/dt Φ z t = X_{H^{max}}(Φ z t)` with `Φ z t ∉ Σ` near `(z₀, 0)`.
This yields smoothness on the open stratum `S₀ = O \ (S^s ∪ Σ)`. -/
theorem exists_contDiffAt_diskSmoothExtremalFlow_of_notMem {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {z₀ : E × StrongDual ℝ E} (hz₀ : z₀ ∉ diskSingularLocus F₁ F₂)
    {U_E : Set E} (hU_E : IsOpen U_E) (hz₀_E : z₀.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E) :
    ∃ Φ : (E × StrongDual ℝ E) → ℝ → (E × StrongDual ℝ E),
      ContDiffAt ℝ (n + 1) (fun p : (E × StrongDual ℝ E) × ℝ ↦ Φ p.1 p.2) (z₀, 0) ∧
      (∀ z, Φ z 0 = z) ∧ (∀ z t u, Φ z (t + u) = Φ (Φ z t) u) ∧
      ∀ᶠ p in 𝓝 ((z₀, 0) : (E × StrongDual ℝ E) × ℝ),
        Φ p.1 p.2 ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (Φ p.1)
          (strongDualCotangentSymplecticForm.hamiltonianVectorField
            (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ p.1 p.2)) p.2 := by
  have h1le2 : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 :=
    le_trans (by norm_num) (le_add_left le_rfl)
  have hplus : ((n + 1 : ℕ∞) : WithTop ℕ∞) + 1 = (n : WithTop ℕ∞) + 2 := by
    rw [show ((n + 1 : ℕ∞) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp, add_assoc]; norm_num
  have hle : ((n + 1 : ℕ∞) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 := by
    rw [← hplus]; exact le_self_add
  let Z := E × StrongDual ℝ E
  let v : Z → Z := strongDualCotangentSymplecticForm.hamiltonianVectorField
    (diskMaxHamiltonian F₀ F₁ F₂ p0)
  have hH_cont (F : E → E) (hF : ContDiffOn ℝ (n + 2) F U_E) :
      ContinuousOn (linearHamiltonian F) (Prod.fst ⁻¹' U_E) := fun z hz ↦
    (differentiableAt_linearHamiltonian
      (((hF.contDiffAt (hU_E.mem_nhds hz)).of_le h1le2).differentiableAt
        one_ne_zero)).continuousAt.continuousWithinAt
  have hnotSig_open : IsOpen ((Prod.fst ⁻¹' U_E : Set Z) ∩ (diskSingularLocus F₁ F₂)ᶜ) := by
    have hUopen : IsOpen (Prod.fst ⁻¹' U_E : Set Z) := hU_E.preimage continuous_fst
    have hEq : (Prod.fst ⁻¹' U_E : Set Z) ∩ (diskSingularLocus F₁ F₂)ᶜ =
        (Prod.fst ⁻¹' U_E) ∩ (fun z : Z ↦ (linearHamiltonian F₁ z, linearHamiltonian F₂ z)) ⁻¹'
          ({(0 : ℝ × ℝ)}ᶜ) := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff, Prod.ext_iff,
        Prod.fst_zero, Prod.snd_zero]
      rw [mem_diskSingularLocus_iff]
    rw [hEq]
    exact ((hH_cont F₁ hF₁).prodMk (hH_cont F₂ hF₂)).isOpen_inter_preimage hUopen
      isClosed_singleton.isOpen_compl
  set S : Set Z := (Prod.fst ⁻¹' U_E : Set Z) ∩ (diskSingularLocus F₁ F₂)ᶜ
  have hz₀S : z₀ ∈ S := ⟨hz₀_E, hz₀⟩
  have hv_cd : ContDiffOn ℝ (n + 1) v S := by
    intro z hz
    have hF0z := hF₀.contDiffAt (hU_E.mem_nhds hz.1)
    have hF1z := hF₁.contDiffAt (hU_E.mem_nhds hz.1)
    have hF2z := hF₂.contDiffAt (hU_E.mem_nhds hz.1)
    have hev : v =ᶠ[𝓝 z] fun w ↦ diskExtremalField F₀ F₁ F₂ w
        (diskMaximizer (linearHamiltonian F₁ w) (linearHamiltonian F₂ w)) := by
      filter_upwards [hnotSig_open.mem_nhds hz] with w hw
      exact hamiltonianVectorField_diskMaxHamiltonian_of_notMem hw.2
        (((hF₀.contDiffAt (hU_E.mem_nhds hw.1)).of_le h1le2).differentiableAt one_ne_zero)
        (((hF₁.contDiffAt (hU_E.mem_nhds hw.1)).of_le h1le2).differentiableAt one_ne_zero)
        (((hF₂.contDiffAt (hU_E.mem_nhds hw.1)).of_le h1le2).differentiableAt one_ne_zero)
    have hH1 : ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω) (linearHamiltonian F₁) z :=
      contDiffAt_linearHamiltonian (hF1z.of_le hle)
    have hH2 : ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω) (linearHamiltonian F₂) z :=
      contDiffAt_linearHamiltonian (hF2z.of_le hle)
    have hr2 : (linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2 ≠ 0 := by
      intro h0
      have ha0 : linearHamiltonian F₁ z = 0 := by
        nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)]
      have hb0 : linearHamiltonian F₂ z = 0 := by
        nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)]
      exact hz.2 ⟨ha0, hb0⟩
    have hr : ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω)
        (fun w ↦ Real.sqrt ((linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2)) z :=
      ((hH1.pow 2).add (hH2.pow 2)).sqrt hr2
    have hr0 : Real.sqrt ((linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hr2.symm)).ne'
    have hu : ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω)
        (fun w ↦ diskMaximizer (linearHamiltonian F₁ w) (linearHamiltonian F₂ w)) z :=
      (hH1.div hr hr0).prodMk (hH2.div hr hr0)
    have hcd := (contDiffAt_diskExtremalField_univ (n := n + 1) (hplus.symm ▸ hF0z)
      (hplus.symm ▸ hF1z) (hplus.symm ▸ hF2z)).comp z (contDiffAt_id.prodMk hu)
    have hcd' : ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω)
        (fun w ↦ diskExtremalField F₀ F₁ F₂ w
          (diskMaximizer (linearHamiltonian F₁ w) (linearHamiltonian F₂ w))) z := hcd
    have hcdw : ContDiffWithinAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω) v S z :=
      (hcd'.congr_of_eventuallyEq hev).contDiffWithinAt
    simpa using hcdw
  obtain ⟨Φ, hΦ_cd, hΦ0, hΦadd, hΦode⟩ :=
    ODE.exists_contDiffAt_localFlow v hv_cd (hnotSig_open.mem_nhds hz₀S)
  refine ⟨Φ, hΦ_cd, hΦ0, hΦadd, ?_⟩
  have hmem : ∀ᶠ p : Z × ℝ in 𝓝 (z₀, 0), Φ p.1 p.2 ∈ S := by
    have htend : Tendsto (fun p : Z × ℝ ↦ Φ p.1 p.2) (𝓝 (z₀, 0)) (𝓝 z₀) := by
      simpa only [ContinuousAt, hΦ0] using hΦ_cd.continuousAt
    exact htend.eventually (hnotSig_open.mem_nhds hz₀S)
  filter_upwards [hmem, hΦode] with p hpS hpode
  exact ⟨hpS.2, hpode⟩

/-- Whenever the control vectors `F₁(z.1)` and `F₂(z.1)` are linearly independent over `ℝ`, the
pair of linear switching Hamiltonians `(H₁, H₂)` has surjective Fréchet derivative at `z`
(so the switching locus `Σ = (H₁, H₂)⁻¹(0)` is locally a codimension-2 submanifold). -/
theorem surjective_fderiv_switchingPair_of_linearIndependent {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F₁ F₂ : E → E} {z : E × StrongDual ℝ E}
    (hli : LinearIndependent ℝ ![F₁ z.1, F₂ z.1])
    (hF₁ : DifferentiableAt ℝ F₁ z.1) (hF₂ : DifferentiableAt ℝ F₂ z.1) :
    Function.Surjective
      (fderiv ℝ (fun w ↦ (linearHamiltonian F₁ w, linearHamiltonian F₂ w)) z) := by
  intro ⟨r1, r2⟩
  let b := Module.Basis.span hli
  let flin : Submodule.span ℝ (Set.range ![F₁ z.1, F₂ z.1]) →ₗ[ℝ] ℝ :=
    b.constr ℝ ![r1, r2]
  obtain ⟨g, hg⟩ := flin.exists_extend
  let β : StrongDual ℝ E := LinearMap.toContinuousLinearMap g
  have hβ0 : β (F₁ z.1) = r1 := by
    have hmem : F₁ z.1 ∈ Submodule.span ℝ (Set.range ![F₁ z.1, F₂ z.1]) :=
      Submodule.subset_span ⟨0, rfl⟩
    calc β (F₁ z.1)
        = (g ∘ₗ (Submodule.span ℝ (Set.range ![F₁ z.1, F₂ z.1])).subtype) ⟨F₁ z.1, hmem⟩ := rfl
      _ = flin ⟨F₁ z.1, hmem⟩ := LinearMap.congr_fun hg _
      _ = flin (b 0) := by congr 1; ext; simp [b]
      _ = r1 := by simp [flin]
  have hβ1 : β (F₂ z.1) = r2 := by
    have hmem : F₂ z.1 ∈ Submodule.span ℝ (Set.range ![F₁ z.1, F₂ z.1]) :=
      Submodule.subset_span ⟨1, rfl⟩
    calc β (F₂ z.1)
        = (g ∘ₗ (Submodule.span ℝ (Set.range ![F₁ z.1, F₂ z.1])).subtype) ⟨F₂ z.1, hmem⟩ := rfl
      _ = flin ⟨F₂ z.1, hmem⟩ := LinearMap.congr_fun hg _
      _ = flin (b 1) := by congr 1; ext; simp [b]
      _ = r2 := by simp [flin]
  refine ⟨(0, β), ?_⟩
  have hd := (hasFDerivAt_linearHamiltonian hF₁.hasFDerivAt).prodMk
    (hasFDerivAt_linearHamiltonian hF₂.hasFDerivAt)
  rw [hd.fderiv]
  ext
  · simp [hβ0]
  · simp [hβ1]

private lemma diskLimitControl_spec_cotangent {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₀ F₁ F₂ : E → E} {z : E × StrongDual ℝ E} {s : ℝ}
    (hs : s ^ 2 = 1)
    (hhyp : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2) :
    let a := strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z
    let b := strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z
    let h := strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z
    let u := diskLimitControl s a b h
    u.1 ^ 2 + u.2 ^ 2 = 1 ∧ a * u.2 - b * u.1 = h ∧
      -(a * u.1 + b * u.2) = -s * Real.sqrt (a ^ 2 + b ^ 2 - h ^ 2) := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simpa [diskIncomingControl_def] using
      diskIncomingControl_spec (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (z := z) hhyp
  · simpa [diskOutgoingControl_def] using
      diskOutgoingControl_spec (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (z := z) hhyp

/-- Universe-polymorphic lift of `exists_contDiffOn_diskSeparatrix` via a real linear homeomorphism
onto the finite-dimensional coordinate model `EuclideanSpace ℝ (Fin d)`. -/
private theorem exists_contDiffOn_diskSeparatrix_univ {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} {F₀ F₁ F₂ : E → E} {p0 : ℝ} {s : ℝ}
    (hs : s ^ 2 = 1) {zBar : E × StrongDual ℝ E} (hzBar : zBar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    {U_E : Set E} (hU_E : IsOpen U_E) (hzBar_E : zBar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E) :
    ∃ (Φ : (E × StrongDual ℝ E) × ℝ → E × StrongDual ℝ E)
      (U : Set (E × StrongDual ℝ E)) (ε : ℝ),
      IsOpen U ∧ zBar ∈ U ∧ 0 < ε ∧
      ContDiffOn ℝ (n + 1 : ℕ∞ω) Φ (U ×ˢ Ioo (-ε) ε) ∧
      (∀ z₀ ∈ U, Φ (z₀, 0) = z₀) ∧
      (∀ z₀ ∈ U, HasDerivAt (fun t ↦ Φ (z₀, t))
        (diskExtremalField F₀ F₁ F₂ z₀
          (diskLimitControl s
            (strongDualCotangentSymplecticForm.poissonBracket
              (linearHamiltonian F₀) (linearHamiltonian F₁) z₀)
            (strongDualCotangentSymplecticForm.poissonBracket
              (linearHamiltonian F₀) (linearHamiltonian F₂) z₀)
            (strongDualCotangentSymplecticForm.poissonBracket
              (linearHamiltonian F₁) (linearHamiltonian F₂) z₀))) 0) ∧
      (∀ z₀ ∈ U ∩ diskSingularLocus F₁ F₂, ∀ t ∈ Ioo (-ε) ε, s * t < 0 →
        Φ (z₀, t) ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ Φ (z₀, r))
          (strongDualCotangentSymplecticForm.hamiltonianVectorField
            (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ (z₀, t))) t) := by
  let d := Module.finrank ℝ E
  let E0 := EuclideanSpace ℝ (Fin d)
  let e : E ≃L[ℝ] E0 :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm
  let eDual : StrongDual ℝ E ≃L[ℝ] StrongDual ℝ E0 :=
    { toFun := fun p ↦ p.comp (e.symm : E0 →L[ℝ] E)
      invFun := fun q ↦ q.comp (e : E →L[ℝ] E0)
      left_inv := fun p ↦ by ext x; simp
      right_inv := fun q ↦ by ext y; simp
      map_add' := fun p q ↦ by ext y; rfl
      map_smul' := fun c p ↦ by ext y; rfl
      continuous_toFun :=
        (ContinuousLinearMap.precomp ℝ (e.symm : E0 →L[ℝ] E) :
          StrongDual ℝ E →L[ℝ] StrongDual ℝ E0).continuous
      continuous_invFun :=
        (ContinuousLinearMap.precomp ℝ (e : E →L[ℝ] E0) :
          StrongDual ℝ E0 →L[ℝ] StrongDual ℝ E).continuous }
  let eZ : (E × StrongDual ℝ E) ≃L[ℝ] (E0 × StrongDual ℝ E0) := e.prodCongr eDual
  let G₀ : E0 → E0 := fun y ↦ e (F₀ (e.symm y))
  let G₁ : E0 → E0 := fun y ↦ e (F₁ (e.symm y))
  let G₂ : E0 → E0 := fun y ↦ e (F₂ (e.symm y))
  let V_E : Set E0 := e.symm ⁻¹' U_E
  have hVE_open : IsOpen V_E := hU_E.preimage e.symm.continuous
  have heZ_E : (eZ zBar).1 ∈ V_E := by simpa [V_E, eZ] using hzBar_E
  have hG_cd {F : E → E} (hF : ContDiffOn ℝ (n + 2) F U_E) :
      ContDiffOn ℝ (n + 2) (fun y ↦ e (F (e.symm y))) V_E :=
    (e.contDiff.comp_contDiffOn hF).comp e.symm.contDiff.contDiffOn (fun _ hy ↦ hy)
  have hG₀ : ContDiffOn ℝ (n + 2) G₀ V_E := hG_cd hF₀
  have hG₁ : ContDiffOn ℝ (n + 2) G₁ V_E := hG_cd hF₁
  have hG₂ : ContDiffOn ℝ (n + 2) G₂ V_E := hG_cd hF₂
  have heZ_lh (F : E → E) (z : E × StrongDual ℝ E) :
      linearHamiltonian (fun y ↦ e (F (e.symm y))) (eZ z) = linearHamiltonian F z := by
    change z.2 (e.symm (e (F (e.symm (e z.1))))) = z.2 (F z.1)
    simp
  have heZ_sig (z : E × StrongDual ℝ E) :
      eZ z ∈ diskSingularLocus G₁ G₂ ↔ z ∈ diskSingularLocus F₁ F₂ := by
    rw [mem_diskSingularLocus_iff, mem_diskSingularLocus_iff]
    change linearHamiltonian (fun y ↦ e (F₁ (e.symm y))) (eZ z) = 0 ∧
        linearHamiltonian (fun y ↦ e (F₂ (e.symm y))) (eZ z) = 0 ↔
      linearHamiltonian F₁ z = 0 ∧ linearHamiltonian F₂ z = 0
    rw [heZ_lh, heZ_lh]
  have heZ_fderiv {F : E → E} {z : E × StrongDual ℝ E} (hF : DifferentiableAt ℝ F z.1) :
      fderiv ℝ (fun y ↦ e (F (e.symm y))) (e z.1) =
        (e : E →L[ℝ] E0).comp ((fderiv ℝ F z.1).comp (e.symm : E0 →L[ℝ] E)) := by
    have hA : HasFDerivAt F (fderiv ℝ F z.1) (e.symm (e z.1)) := by
      simpa only [e.symm_apply_apply] using hF.hasFDerivAt
    exact (e.hasFDerivAt.comp _ (hA.comp (e z.1) e.symm.hasFDerivAt)).fderiv
  have heZ_diff {F : E → E} {z : E × StrongDual ℝ E} (hF : DifferentiableAt ℝ F z.1) :
      DifferentiableAt ℝ (fun y ↦ e (F (e.symm y))) (eZ z).1 := by
    have hA : HasFDerivAt F (fderiv ℝ F z.1) (e.symm (e z.1)) := by
      simpa only [e.symm_apply_apply] using hF.hasFDerivAt
    exact (e.hasFDerivAt.comp _ (hA.comp (e z.1) e.symm.hasFDerivAt)).differentiableAt
  have heZ_pb (F G : E → E) {z : E × StrongDual ℝ E}
      (hF : DifferentiableAt ℝ F z.1) (hG : DifferentiableAt ℝ G z.1) :
      strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian (fun y ↦ e (F (e.symm y))))
          (linearHamiltonian (fun y ↦ e (G (e.symm y)))) (eZ z) =
        strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F) (linearHamiltonian G) z := by
    have hdF := heZ_diff hF (z := z)
    have hdG := heZ_diff hG (z := z)
    rw [poissonBracket_linearHamiltonian hdF hdG, poissonBracket_linearHamiltonian hF hG,
      linearHamiltonian_def, linearHamiltonian_def]
    have hlb : VectorField.lieBracket ℝ (fun y ↦ e (F (e.symm y)))
        (fun y ↦ e (G (e.symm y))) (e z.1) = e (VectorField.lieBracket ℝ F G z.1) := by
      rw [VectorField.lieBracket_eq, VectorField.lieBracket_eq]
      dsimp only
      rw [heZ_fderiv hG, heZ_fderiv hF]
      simp
    change -(z.2 (e.symm (VectorField.lieBracket ℝ (fun y ↦ e (F (e.symm y)))
      (fun y ↦ e (G (e.symm y))) (e z.1)))) = -z.2 (VectorField.lieBracket ℝ F G z.1)
    rw [hlb, e.symm_apply_apply]
  have heZ_hvf (F : E → E) {z : E × StrongDual ℝ E} (hF : DifferentiableAt ℝ F z.1) :
      eZ (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (linearHamiltonian F) z) =
      strongDualCotangentSymplecticForm.hamiltonianVectorField
        (linearHamiltonian (fun y ↦ e (F (e.symm y)))) (eZ z) := by
    have hG := heZ_diff hF (z := z)
    rw [hamiltonianVectorField_linearHamiltonian hF, hamiltonianVectorField_linearHamiltonian hG]
    ext v
    · simp [eZ]
    · simp only [eZ, ContinuousLinearEquiv.prodCongr_apply, eDual]
      change -z.2 (fderiv ℝ F z.1 (e.symm v)) =
        -(z.2 (e.symm (fderiv ℝ (fun y ↦ e (F (e.symm y))) (e z.1) v)))
      rw [heZ_fderiv hF]; simp
  have heZ_ext {z : E × StrongDual ℝ E} (hF0 : DifferentiableAt ℝ F₀ z.1)
      (hF1 : DifferentiableAt ℝ F₁ z.1) (hF2 : DifferentiableAt ℝ F₂ z.1) (u : ℝ × ℝ) :
      diskExtremalField F₀ F₁ F₂ z u =
        eZ.symm (diskExtremalField G₀ G₁ G₂ (eZ z) u) := by
    apply eZ.injective
    rw [eZ.apply_symm_apply]
    simp only [diskExtremalField_def, map_add, map_smul]
    rw [heZ_hvf F₀ hF0, heZ_hvf F₁ hF1, heZ_hvf F₂ hF2]
  have h1le2 : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 :=
    le_trans (by norm_num) (le_add_left le_rfl)
  have hzBar_hyp : eZ zBar ∈ diskHyperbolicLocus G₀ G₁ G₂ := by
    refine ⟨(heZ_sig zBar).mpr hzBar.1, ?_⟩
    have hF0d := ((hF₀.contDiffAt (hU_E.mem_nhds hzBar_E)).of_le h1le2).differentiableAt one_ne_zero
    have hF1d := ((hF₁.contDiffAt (hU_E.mem_nhds hzBar_E)).of_le h1le2).differentiableAt one_ne_zero
    have hF2d := ((hF₂.contDiffAt (hU_E.mem_nhds hzBar_E)).of_le h1le2).differentiableAt one_ne_zero
    rw [heZ_pb F₁ F₂ hF1d hF2d, heZ_pb F₀ F₁ hF0d hF1d, heZ_pb F₀ F₂ hF0d hF2d]
    exact hzBar.2
  obtain ⟨Ψ, V, ε₀, hV_open, heZ_V, hε₀_pos, hΨ_cd, hΨ0, hΨ_d, hΨ_ode⟩ :=
    exists_contDiffOn_diskSeparatrix (n := n) (p0 := p0) hs hzBar_hyp hVE_open heZ_E hG₀ hG₁ hG₂
  let Φ : (E × StrongDual ℝ E) × ℝ → E × StrongDual ℝ E := fun p ↦ eZ.symm (Ψ (eZ p.1, p.2))
  have hΦ_cont0 : ContinuousAt Φ (zBar, 0) :=
    eZ.symm.continuous.continuousAt.comp
      ((hΨ_cd.contDiffAt ((hV_open.prod isOpen_Ioo).mem_nhds
        ⟨heZ_V, by simp [hε₀_pos]⟩)).continuousAt.comp
          ((eZ.continuous.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd))
  have hΦ_in_UE : ∀ᶠ p : (E × StrongDual ℝ E) × ℝ in 𝓝 (zBar, (0 : ℝ)), (Φ p).1 ∈ U_E :=
    hΦ_cont0.fst.eventually (by
      change U_E ∈ 𝓝 (Φ (zBar, 0)).1
      simpa [Φ, hΨ0 (eZ zBar) heZ_V] using hU_E.mem_nhds hzBar_E)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hΦ_in_UE
  obtain ⟨pU, hpU, pI, hpI, hUI⟩ := hΦ_in_UE
  obtain ⟨U1, hU1_sub, hU1_open, hzBar_U1⟩ := mem_nhds_iff.mp hpU
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.mem_nhds_iff.mp hpI
  let U := (Prod.fst ⁻¹' U_E : Set (E × StrongDual ℝ E)) ∩ (eZ ⁻¹' V) ∩ U1
  have hU_open : IsOpen U :=
    ((hU_E.preimage continuous_fst).inter (hV_open.preimage eZ.continuous)).inter hU1_open
  have hzBar_U : zBar ∈ U := ⟨⟨hzBar_E, heZ_V⟩, hzBar_U1⟩
  let ε := min ε₀ δ1
  have hε_pos : 0 < ε := lt_min hε₀_pos hδ1_pos
  refine ⟨Φ, U, ε, hU_open, hzBar_U, hε_pos, ?_, ?_, ?_, ?_⟩
  · have harg : ContDiffOn ℝ (n + 1 : ℕ∞ω)
        (fun p : (E × StrongDual ℝ E) × ℝ ↦ (eZ p.1, p.2)) (U ×ˢ Ioo (-ε) ε) :=
      (eZ.contDiff.comp_contDiffOn contDiffOn_fst).prodMk contDiffOn_snd
    have hmaps : MapsTo (fun p : (E × StrongDual ℝ E) × ℝ ↦ (eZ p.1, p.2))
        (U ×ˢ Ioo (-ε) ε) (V ×ˢ Ioo (-ε₀) ε₀) := fun p hp ↦
      ⟨hp.1.1.2, lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hp.2.1,
        lt_of_lt_of_le hp.2.2 (min_le_left _ _)⟩
    exact eZ.symm.contDiff.comp_contDiffOn (hΨ_cd.comp harg hmaps)
  · intro z₀ hz₀
    simp [Φ, hΨ0 (eZ z₀) hz₀.1.2]
  · intro z₀ hz₀
    have hF0d := ((hF₀.contDiffAt (hU_E.mem_nhds hz₀.1.1)).of_le h1le2).differentiableAt one_ne_zero
    have hF1d := ((hF₁.contDiffAt (hU_E.mem_nhds hz₀.1.1)).of_le h1le2).differentiableAt one_ne_zero
    have hF2d := ((hF₂.contDiffAt (hU_E.mem_nhds hz₀.1.1)).of_le h1le2).differentiableAt one_ne_zero
    have hd := eZ.symm.hasFDerivAt.comp_hasDerivAt 0 (hΨ_d (eZ z₀) hz₀.1.2)
    refine hd.congr_deriv ?_
    rw [heZ_ext hF0d hF1d hF2d, heZ_pb F₀ F₁ hF0d hF1d, heZ_pb F₀ F₂ hF0d hF2d,
      heZ_pb F₁ F₂ hF1d hF2d]
    rfl
  · intro z₀ ⟨hz₀U, hz₀Sig⟩ t ht hst
    have ht0 : t ∈ Ioo (-ε₀) ε₀ :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
        lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hode := hΨ_ode (eZ z₀) ⟨hz₀U.1.2, (heZ_sig z₀).mpr hz₀Sig⟩ t ht0 hst
    have hnotSig : Φ (z₀, t) ∉ diskSingularLocus F₁ F₂ := by
      rw [← heZ_sig]
      simpa [Φ] using hode.1
    refine ⟨hnotSig, ?_⟩
    have hΦ_UE : (Φ (z₀, t)).1 ∈ U_E := hUI (hU1_sub hz₀U.2) (hδ1 (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
        lt_of_lt_of_le ht.2 (min_le_right _ _)⟩))
    have hF0d := ((hF₀.contDiffAt (hU_E.mem_nhds hΦ_UE)).of_le h1le2).differentiableAt one_ne_zero
    have hF1d := ((hF₁.contDiffAt (hU_E.mem_nhds hΦ_UE)).of_le h1le2).differentiableAt one_ne_zero
    have hF2d := ((hF₂.contDiffAt (hU_E.mem_nhds hΦ_UE)).of_le h1le2).differentiableAt one_ne_zero
    have hPhi_eZ : Ψ (eZ z₀, t) = eZ (Φ (z₀, t)) := (eZ.apply_symm_apply _).symm
    have hG0d : DifferentiableAt ℝ G₀ (Ψ (eZ z₀, t)).1 := hPhi_eZ ▸ heZ_diff hF0d (z := Φ (z₀, t))
    have hG1d : DifferentiableAt ℝ G₁ (Ψ (eZ z₀, t)).1 := hPhi_eZ ▸ heZ_diff hF1d (z := Φ (z₀, t))
    have hG2d : DifferentiableAt ℝ G₂ (Ψ (eZ z₀, t)).1 := hPhi_eZ ▸ heZ_diff hF2d (z := Φ (z₀, t))
    have hmax_F :=
      hamiltonianVectorField_diskMaxHamiltonian_of_notMem (p0 := p0) hnotSig hF0d hF1d hF2d
    have hmax_G :=
      hamiltonianVectorField_diskMaxHamiltonian_of_notMem (p0 := p0) hode.1 hG0d hG1d hG2d
    have hd := eZ.symm.hasFDerivAt.comp_hasDerivAt t hode.2
    refine hd.congr_deriv ?_
    rw [hmax_F, hmax_G, hPhi_eZ, heZ_ext hF0d hF1d hF2d, heZ_lh F₁, heZ_lh F₂]
    rfl

/-- Derivative of a `C^1` separatrix map `Φ (z, t)` at `(zBar, 0)` where `Φ (z, 0) = z` near `zBar`
and `d/dt Φ (zBar, 0) = X₀`: `DΦ_{(zBar, 0)}(dz, dt) = dz + dt • X₀`. -/
private lemma hasFDerivAt_separatrix_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : Z × ℝ → Z} {U : Set Z} {zBar X₀ : Z}
    (hU : IsOpen U) (hzBar : zBar ∈ U)
    (hdiff : DifferentiableAt ℝ Φ (zBar, 0)) (h0 : ∀ z ∈ U, Φ (z, 0) = z)
    (ht : HasDerivAt (fun t ↦ Φ (zBar, t)) X₀ 0) :
    HasFDerivAt Φ
      (ContinuousLinearMap.fst ℝ Z ℝ +
        (ContinuousLinearMap.snd ℝ Z ℝ).smulRight X₀) (zBar, 0) := by
  have hfst : fderiv ℝ Φ (zBar, 0) ∘L ContinuousLinearMap.inl ℝ Z ℝ =
      ContinuousLinearMap.id ℝ Z := by
    have hd1 := hdiff.hasFDerivAt.comp zBar (hasFDerivAt_prodMk_left (𝕜 := ℝ) zBar (0 : ℝ))
    have hd2 : HasFDerivAt (fun z ↦ Φ (z, 0)) (ContinuousLinearMap.id ℝ Z) zBar :=
      (hasFDerivAt_id zBar).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hzBar) fun z hz ↦ h0 z hz)
    exact hd1.unique hd2
  have hsnd : fderiv ℝ Φ (zBar, 0) ∘L ContinuousLinearMap.inr ℝ Z ℝ =
      (ContinuousLinearMap.id ℝ ℝ).smulRight X₀ := by
    have hd1 := hdiff.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) zBar (0 : ℝ))
    have hd2 : HasFDerivAt (fun t : ℝ ↦ Φ (zBar, t))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight X₀) 0 := by
      refine ht.hasFDerivAt.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun r ↦ by simp
    exact hd1.unique hd2
  have heq : fderiv ℝ Φ (zBar, 0) = ContinuousLinearMap.fst ℝ Z ℝ +
      (ContinuousLinearMap.snd ℝ Z ℝ).smulRight X₀ := by
    refine ContinuousLinearMap.ext fun ⟨dz, dt⟩ ↦ ?_
    have hsplit : (dz, dt) = ContinuousLinearMap.inl ℝ Z ℝ dz +
        ContinuousLinearMap.inr ℝ Z ℝ dt := by ext <;> simp
    have h1 : fderiv ℝ Φ (zBar, 0) (ContinuousLinearMap.inl ℝ Z ℝ dz) = dz := by
      simpa using DFunLike.congr_fun hfst dz
    have h2 : fderiv ℝ Φ (zBar, 0) (ContinuousLinearMap.inr ℝ Z ℝ dt) = dt • X₀ := by
      simpa using DFunLike.congr_fun hsnd dt
    calc fderiv ℝ Φ (zBar, 0) (dz, dt)
        = fderiv ℝ Φ (zBar, 0) (ContinuousLinearMap.inl ℝ Z ℝ dz) +
            fderiv ℝ Φ (zBar, 0) (ContinuousLinearMap.inr ℝ Z ℝ dt) := by rw [hsplit, map_add]
      _ = dz + dt • X₀ := by rw [h1, h2]
      _ = (ContinuousLinearMap.fst ℝ Z ℝ +
            (ContinuousLinearMap.snd ℝ Z ℝ).smulRight X₀) (dz, dt) := by simp
  exact heq ▸ hdiff.hasFDerivAt

/-- Injectivity of the linearized separatrix chart map
`D(dw) = k(dw) + (-s * τ(dw)) • X₀ + β(dw) • vPerp` at a hyperbolic singular point. -/
private lemma separatrixDiff_injective {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F₀ F₁ F₂ : E → E} {s : ℝ} (hs : s ^ 2 = 1)
    {zBar : E × StrongDual ℝ E} (hzBar : zBar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    (hF1_d : DifferentiableAt ℝ F₁ zBar.1) (hF2_d : DifferentiableAt ℝ F₂ zBar.1)
    {g' : (E × StrongDual ℝ E) →L[ℝ] ℝ × ℝ}
    (hg'_def : g' = fderiv ℝ (fun w ↦ (linearHamiltonian F₁ w, linearHamiltonian F₂ w)) zBar)
    {hg'_range : g'.range = ⊤} {hker : g'.ker.ClosedComplemented}
    {vPerp : E × StrongDual ℝ E}
    (hvPerp : g' vPerp = (-(diskLimitControl s
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) zBar)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) zBar)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) zBar)).2,
      (diskLimitControl s
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) zBar)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) zBar)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) zBar)).1)) :
    let Z := E × StrongDual ℝ E
    let J : Z ≃L[ℝ] (ℝ × ℝ) × g'.ker := g'.implicitCoordEquiv hg'_range hker
    let τL : Z →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) g'.ker).comp (J : Z →L[ℝ] (ℝ × ℝ) × g'.ker))
    let βL : Z →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) g'.ker).comp (J : Z →L[ℝ] (ℝ × ℝ) × g'.ker))
    let kL : Z →L[ℝ] g'.ker :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) g'.ker).comp (J : Z →L[ℝ] (ℝ × ℝ) × g'.ker)
    let u₀ := diskLimitControl s
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) zBar)
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) zBar)
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) zBar)
    let X₀ := diskExtremalField F₀ F₁ F₂ zBar u₀
    Function.Injective (g'.ker.subtypeL.comp kL + ((-s) • τL).smulRight X₀ +
      βL.smulRight vPerp) := by
  intro Z J τL βL kL u₀ X₀
  let a := strongDualCotangentSymplecticForm.poissonBracket
    (linearHamiltonian F₀) (linearHamiltonian F₁) zBar
  let b := strongDualCotangentSymplecticForm.poissonBracket
    (linearHamiltonian F₀) (linearHamiltonian F₂) zBar
  let h := strongDualCotangentSymplecticForm.poissonBracket
    (linearHamiltonian F₁) (linearHamiltonian F₂) zBar
  let D : Z →L[ℝ] Z := g'.ker.subtypeL.comp kL + ((-s) • τL).smulRight X₀ + βL.smulRight vPerp
  rw [injective_iff_map_eq_zero]
  intro dw hdw
  have hgX : g' X₀ = (-a + u₀.2 * h, -b - u₀.1 * h) := by
    have hd1 := (differentiableAt_linearHamiltonian hF1_d).hasFDerivAt
    have hd2 := (differentiableAt_linearHamiltonian hF2_d).hasFDerivAt
    have hg'_eq : g' = (fderiv ℝ (linearHamiltonian F₁) zBar).prod
        (fderiv ℝ (linearHamiltonian F₂) zBar) := hg'_def.trans (hd1.prodMk hd2).fderiv
    rw [hg'_eq]
    dsimp only [X₀]
    rw [diskExtremalField_def, map_add, map_add, map_smul, map_smul]
    simp only [ContinuousLinearMap.prod_apply, ← SymplecticForm.poissonBracket_eq_fderiv,
      SymplecticForm.poissonBracket_self]
    have h01 := SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
      (linearHamiltonian F₀) (linearHamiltonian F₁) zBar
    have h02 := SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
      (linearHamiltonian F₀) (linearHamiltonian F₂) zBar
    have h12 := SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
      (linearHamiltonian F₁) (linearHamiltonian F₂) zBar
    ext
    · change strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₀) zBar +
        u₀.1 * 0 + u₀.2 * h = -a + u₀.2 * h
      dsimp only [a]; linarith
    · change strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₂) (linearHamiltonian F₀) zBar +
        u₀.1 * strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₂) (linearHamiltonian F₁) zBar +
        u₀.2 * 0 = -b - u₀.1 * h
      dsimp only [b, h]; rw [← h02, ← h12]; ring
  have hgD : g' (D dw) = (-s * τL dw) • g' X₀ + (βL dw) • (-u₀.2, u₀.1) := by
    have hDdw : D dw = (kL dw : Z) + (-s * τL dw) • X₀ + (βL dw) • vPerp := by
      simp [D, smul_eq_mul]
    rw [hDdw, map_add, map_add, map_smul, map_smul, hvPerp,
      show g' (kL dw : Z) = 0 from (kL dw).2, zero_add]
  rw [hdw, map_zero] at hgD
  have hspec := diskLimitControl_spec_cotangent (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) hs hzBar.2
  have hpar_eq : u₀.1 * (g' X₀).1 + u₀.2 * (g' X₀).2 =
      -s * Real.sqrt (a ^ 2 + b ^ 2 - h ^ 2) := by
    rw [hgX]; have h3 := hspec.2.2; dsimp only [u₀, a, b, h] at h3 ⊢; linarith
  have hperp_eq : (-u₀.2) * (g' X₀).1 + u₀.1 * (g' X₀).2 = 0 := by
    rw [hgX]; have h1 := hspec.1; have h2 := hspec.2.1; dsimp only [u₀, a, b, h] at h1 h2 ⊢
    calc (-u₀.2) * (-a + u₀.2 * h) + u₀.1 * (-b - u₀.1 * h)
        = (a * u₀.2 - b * u₀.1) - (u₀.1 ^ 2 + u₀.2 ^ 2) * h := by ring
      _ = 0 := by rw [h2, h1]; ring
  have h1 := congrArg Prod.fst hgD; have h2 := congrArg Prod.snd hgD
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h1 h2
  set gpar := -s * Real.sqrt (a ^ 2 + b ^ 2 - h ^ 2)
  have hpar0 : (-s * τL dw) * gpar = 0 := by
    calc (-s * τL dw) * gpar
        = (-s * τL dw) * (u₀.1 * (g' X₀).1 + u₀.2 * (g' X₀).2) := by rw [hpar_eq]
      _ = u₀.1 * ((-s * τL dw) * (g' X₀).1 + βL dw * (-u₀.2)) +
            u₀.2 * ((-s * τL dw) * (g' X₀).2 + βL dw * u₀.1) := by ring
      _ = 0 := by rw [← h1, ← h2]; ring
  have hgpar_ne : gpar ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr fun h0 ↦ by rw [h0] at hs; norm_num at hs)
      (Real.sqrt_pos.mpr (by dsimp only [a, b, h]; linarith [hzBar.2])).ne'
  have hτ0 : τL dw = 0 := by
    rcases mul_eq_zero.mp hpar0 with hst | hgp
    · rcases mul_eq_zero.mp hst with hs0 | hτ
      · exfalso; rw [neg_eq_zero.mp hs0] at hs; norm_num at hs
      · exact hτ
    · exact absurd hgp hgpar_ne
  have hβ0 : βL dw = 0 := by
    have hperp0 : βL dw * (u₀.1 ^ 2 + u₀.2 ^ 2) = 0 := by
      calc βL dw * (u₀.1 ^ 2 + u₀.2 ^ 2)
          = (-u₀.2) * ((-s * τL dw) * (g' X₀).1 + βL dw * (-u₀.2)) +
              u₀.1 * ((-s * τL dw) * (g' X₀).2 + βL dw * u₀.1) -
              (-s * τL dw) * ((-u₀.2) * (g' X₀).1 + u₀.1 * (g' X₀).2) := by ring
        _ = 0 := by rw [← h1, ← h2, hperp_eq]; ring
    rw [hspec.1, mul_one] at hperp0; exact hperp0
  have hk0 : kL dw = 0 := Subtype.ext (by simpa [D, hτ0, hβ0] using hdw)
  exact J.injective (by rw [map_zero]; exact Prod.ext (Prod.ext hτ0 hβ0) hk0)

/-- Construction of a `C^(n+1)` local slice chart for the incoming (`s = 1`) or outgoing (`s = -1`)
switching submanifold `S_s` generated by a separatrix `Φ` around a hyperbolic singular point `zBar`
where `F₁(zBar.1)` and `F₂(zBar.1)` are linearly independent, returning the chart `e`, its
codimension-one model hyperplane `L` of dimension `2 * Module.finrank ℝ E - 1`, the submanifold
`S_s`, and the coordinate projections `(τL, kL)` reading off switching time `t = τL (e z)` and
singular contact parameter `k = kL (e z)`. -/
private lemma exists_separatrixSliceChart {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} {F₀ F₁ F₂ : E → E} {s : ℝ} (hs : s ^ 2 = 1)
    {zBar : E × StrongDual ℝ E} (hzBar : zBar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    (hli : LinearIndependent ℝ ![F₁ zBar.1, F₂ zBar.1])
    {U_E : Set E} (hU_E : IsOpen U_E) (hzBar_E : zBar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E)
    {Φ : (E × StrongDual ℝ E) × ℝ → E × StrongDual ℝ E}
    {U : Set (E × StrongDual ℝ E)} {ε : ℝ}
    (hUopen : IsOpen U) (hzBarU : zBar ∈ U) (hεpos : 0 < ε)
    (hΦ_cd : ContDiffOn ℝ (n + 1 : ℕ∞ω) Φ (U ×ˢ Ioo (-ε) ε))
    (hΦ0 : ∀ z₀ ∈ U, Φ (z₀, 0) = z₀)
    (hΦderiv : ∀ z₀ ∈ U, HasDerivAt (fun t ↦ Φ (z₀, t))
      (diskExtremalField F₀ F₁ F₂ z₀
        (diskLimitControl s
          (strongDualCotangentSymplecticForm.poissonBracket
            (linearHamiltonian F₀) (linearHamiltonian F₁) z₀)
          (strongDualCotangentSymplecticForm.poissonBracket
            (linearHamiltonian F₀) (linearHamiltonian F₂) z₀)
          (strongDualCotangentSymplecticForm.poissonBracket
            (linearHamiltonian F₁) (linearHamiltonian F₂) z₀))) 0)
    (hTmax : ℝ) (hTpos : 0 < hTmax) (hTle : hTmax ≤ ε) :
    let Z := E × StrongDual ℝ E
    let g : Z → ℝ × ℝ := fun w ↦ (linearHamiltonian F₁ w, linearHamiltonian F₂ w)
    let g' : Z →L[ℝ] ℝ × ℝ := fderiv ℝ g zBar
    ∃ (hg_strict : HasStrictFDerivAt g g' zBar) (hg' : g'.range = ⊤)
      (hker : g'.ker.ClosedComplemented) (e : OpenPartialHomeomorph Z Z)
      (L : Submodule ℝ Z) (S_s : Set Z) (τL βL : Z →L[ℝ] ℝ) (kL : Z →L[ℝ] g'.ker)
      (W_all : Set Z),
      let ι : g'.ker → Z := fun k ↦
        (hg_strict.implicitToOpenPartialHomeomorphOfComplemented g g' hg' hker).symm (0, k)
      let J : Z ≃L[ℝ] (ℝ × ℝ) × g'.ker := g'.implicitCoordEquiv hg' hker
      (∀ w, τL w = (J w).1.1 ∧ βL w = (J w).1.2 ∧ kL w = (J w).2) ∧
      Module.finrank ℝ L = 2 * Module.finrank ℝ E - 1 ∧ (∀ w, w ∈ L ↔ βL w = 0) ∧
      IsOpen W_all ∧ 0 ∈ W_all ∧ e.target ⊆ W_all ∧
      (∀ w ∈ W_all, ι (kL w) ∈ U ∩ diskHyperbolicLocus F₀ F₁ F₂ ∧
        |τL w| < hTmax ∧ (-s) * τL w ∈ Ioo (-ε) ε) ∧
      (∀ z ∈ e.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) e z) ∧
      (∀ w ∈ e.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) e.symm w) ∧
      (∀ w ∈ W_all, ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun q ↦ ι (kL q)) w) ∧
      (∀ z ∈ e.source, 0 < τL (e z) ∧ τL (e z) < hTmax) ∧
      (∀ z ∈ S_s, z ∈ e.source) ∧ S_s.Nonempty ∧ zBar ∈ closure S_s ∧
      IsSliceChart e (L : Set Z) S_s ∧
      (∀ z ∈ S_s, Φ (ι (kL (e z)), -s * τL (e z)) = z) ∧
      (∀ w ∈ e.target, βL w = 0 → e.symm w ∈ S_s ∧ Φ (ι (kL w), -s * τL w) = e.symm w) ∧
      (∀ w ∈ W_all, 0 < τL w → τL w < hTmax → w ∈ e.target) ∧
      (∀ V0 : Set Z, IsOpen V0 → (0 : Z) ∈ V0 →
        zBar ∈ closure (S_s ∩ (e.source ∩ e ⁻¹' V0))) ∧
      ∃ Θ : OpenPartialHomeomorph Z Z,
        Θ.source = W_all ∧ Θ 0 = zBar ∧
        (∀ z ∈ Θ.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) Θ.symm z) ∧
        (∀ w ∈ Θ.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) Θ w) ∧
        (∀ z ∈ e.source, e z = Θ.symm z) ∧ (∀ w ∈ e.target, e.symm w = Θ w) ∧
        (∀ z ∈ Θ.target, βL (Θ.symm z) = 0 → τL (Θ.symm z) = 0 → z ∈ diskSingularLocus F₁ F₂) ∧
        (∃ W_sig : Set Z, IsOpen W_sig ∧ zBar ∈ W_sig ∧ ∃ δ_sig > 0,
          ∀ z ∈ W_sig ∩ diskSingularLocus F₁ F₂, ∀ r ∈ Ioo 0 δ_sig,
            Φ (z, -s * r) ∈ S_s ∧ Φ (z, -s * r) ∈ Θ.target ∧ τL (Θ.symm (Φ (z, -s * r))) = r) := by
  intro Z g g'
  have h1le2 : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 :=
    le_trans (by norm_num) (le_add_left le_rfl)
  have h1le1 : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 1 := le_add_left le_rfl
  have hle_n1 : ((n : ℕ∞ω) + 1) ≤ (n : ℕ∞ω) + 2 :=
    add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) (n : ℕ∞ω)
  have hn1_ne : ((n : ℕ∞ω) + 1) ≠ 0 := by simp
  have hF0_at := hF₀.contDiffAt (hU_E.mem_nhds hzBar_E)
  have hF1_at := hF₁.contDiffAt (hU_E.mem_nhds hzBar_E)
  have hF2_at := hF₂.contDiffAt (hU_E.mem_nhds hzBar_E)
  have hF1_d := (hF1_at.of_le h1le2).differentiableAt one_ne_zero
  have hF2_d := (hF2_at.of_le h1le2).differentiableAt one_ne_zero
  have hg_cd : ∀ z ∈ (Prod.fst ⁻¹' U_E : Set Z), ContDiffAt ℝ (n + 2) g z := fun z hz ↦
    (contDiffAt_linearHamiltonian (hF₁.contDiffAt (hU_E.mem_nhds hz))).prodMk
      (contDiffAt_linearHamiltonian (hF₂.contDiffAt (hU_E.mem_nhds hz)))
  have hg_strict : HasStrictFDerivAt g g' zBar :=
    (hg_cd zBar hzBar_E).hasStrictFDerivAt_fderiv (by simp)
  have hg'_surj : Function.Surjective g' :=
    surjective_fderiv_switchingPair_of_linearIndependent hli hF1_d hF2_d
  have hg'_range : g'.range = ⊤ := LinearMap.range_eq_top.mpr hg'_surj
  have hker : g'.ker.ClosedComplemented := g'.ker_closedComplemented_of_finiteDimensional_range
  let ΦSig := hg_strict.implicitToOpenPartialHomeomorphOfComplemented g g' hg'_range hker
  let J : Z ≃L[ℝ] (ℝ × ℝ) × g'.ker := g'.implicitCoordEquiv hg'_range hker
  let ι : g'.ker → Z := fun k ↦ ΦSig.symm (0, k)
  have hg0 : g zBar = (0 : ℝ × ℝ) := Prod.ext hzBar.1.1 hzBar.1.2
  have hι0 : ι 0 = zBar := by
    change ΦSig.symm (0, 0) = zBar
    rw [← hg0]
    exact hg_strict.implicitToOpenPartialHomeomorphOfComplemented_symm_self hg'_range hker
  have hι_fderiv : HasStrictFDerivAt ι g'.ker.subtypeL 0 := by
    have himpl := hg_strict.to_implicitFunctionOfComplemented hg'_range hker
    have hev := hg_strict.eventually_implicitFunctionOfComplemented_eq hg'_range hker
    rw [hg0] at himpl hev
    exact himpl.congr_of_eventuallyEq hev
  set u₀ := diskLimitControl s
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) zBar)
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) zBar)
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) zBar)
  obtain ⟨vPerp, hvPerp⟩ := hg'_surj (-u₀.2, u₀.1)
  let τL : Z →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) g'.ker).comp (J : Z →L[ℝ] (ℝ × ℝ) × g'.ker))
  let βL : Z →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) g'.ker).comp (J : Z →L[ℝ] (ℝ × ℝ) × g'.ker))
  let kL : Z →L[ℝ] g'.ker :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) g'.ker).comp (J : Z →L[ℝ] (ℝ × ℝ) × g'.ker)
  have hJ_coords (w : Z) : τL w = (J w).1.1 ∧ βL w = (J w).1.2 ∧ kL w = (J w).2 :=
    ⟨rfl, rfl, rfl⟩
  let F : Z → Z := fun w ↦ Φ (ι (kL w), -s * τL w) + (βL w) • vPerp
  set X₀ := diskExtremalField F₀ F₁ F₂ zBar u₀
  have hΦ_sd0 : HasFDerivAt Φ (ContinuousLinearMap.fst ℝ Z ℝ +
      (ContinuousLinearMap.snd ℝ Z ℝ).smulRight X₀) (zBar, 0) :=
    hasFDerivAt_separatrix_zero hUopen hzBarU
      ((hΦ_cd.contDiffAt ((hUopen.prod isOpen_Ioo).mem_nhds ⟨hzBarU, by simp [hεpos]⟩)
        ).differentiableAt hn1_ne) hΦ0 (hΦderiv zBar hzBarU)
  let D : Z →L[ℝ] Z :=
    g'.ker.subtypeL.comp kL + ((-s) • τL).smulRight X₀ + βL.smulRight vPerp
  have hF_fd0 : HasFDerivAt F D 0 := by
    have h1a : HasFDerivAt (fun w : Z ↦ ι (kL w)) (g'.ker.subtypeL.comp kL) 0 := by
      have hk0 : kL 0 = 0 := map_zero kL
      exact (hk0 ▸ hι_fderiv.hasFDerivAt).comp (0 : Z) kL.hasFDerivAt
    have h1b : HasFDerivAt (fun w : Z ↦ -s * τL w) ((-s) • τL) 0 := by
      rw [show (fun w : Z ↦ -s * τL w) = ⇑((-s) • τL) from funext fun w ↦ by simp [smul_eq_mul]]
      exact ((-s) • τL).hasFDerivAt
    have hpt : (ι (kL 0), -s * τL 0) = (zBar, (0 : ℝ)) := by simp [hι0]
    have h2 : HasFDerivAt (fun w ↦ Φ (ι (kL w), -s * τL w))
        (g'.ker.subtypeL.comp kL + ((-s) • τL).smulRight X₀) 0 :=
      ((hpt ▸ hΦ_sd0).comp (0 : Z) (h1a.prodMk h1b)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    exact h2.add (βL.smulRight vPerp).hasFDerivAt
  have hD_inj : Function.Injective D :=
    separatrixDiff_injective hs hzBar hF1_d hF2_d rfl hvPerp
  let eD : Z ≃L[ℝ] Z :=
    (LinearEquiv.ofBijective (D : Z →ₗ[ℝ] Z)
      ⟨hD_inj, LinearMap.injective_iff_surjective.mp hD_inj⟩).toContinuousLinearEquiv
  have hhyp_open : ∀ᶠ z : Z in 𝓝 zBar,
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 := by
    have ha := (contDiffAt_poissonBracket_linearHamiltonian (n := 0)
      (hF0_at.of_le h1le2) (hF1_at.of_le h1le2)).continuousAt
    have hb := (contDiffAt_poissonBracket_linearHamiltonian (n := 0)
      (hF0_at.of_le h1le2) (hF2_at.of_le h1le2)).continuousAt
    have hh := (contDiffAt_poissonBracket_linearHamiltonian (n := 0)
      (hF1_at.of_le h1le2) (hF2_at.of_le h1le2)).continuousAt
    have hpos : 0 < (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) zBar) ^ 2 +
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) zBar) ^ 2 -
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) zBar) ^ 2 := by
      linarith [hzBar.2]
    filter_upwards [(((ha.pow 2).add (hb.pow 2)).sub (hh.pow 2)).eventually
      (Ioi_mem_nhds hpos)] with z hz
    have hz' : 0 < (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 -
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 := hz
    linarith
  have hι_cont : ContinuousAt (fun w : Z ↦ ι (kL w)) 0 := by
    have hk0 : kL 0 = 0 := map_zero kL
    exact (hk0 ▸ hι_fderiv.continuousAt).comp kL.continuous.continuousAt
  have hιk0 : ι (kL 0) = zBar := by simp [hι0]
  have hSig_mem : ∀ᶠ w : Z in 𝓝 0, (0, kL w) ∈ ΦSig.target ∧
      ι (kL w) ∈ (Prod.fst ⁻¹' U_E : Set Z) ∩ hg_strict.implicitCoordSource hg'_range hker ∧
      ι (kL w) ∈ U ∧
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) (ι (kL w))) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) (ι (kL w))) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) (ι (kL w))) ^ 2 ∧
      |τL w| < hTmax := by
    have h1 : ∀ᶠ w : Z in 𝓝 0, (0, kL w) ∈ ΦSig.target := by
      have ht := hg_strict.mem_implicitToOpenPartialHomeomorphOfComplemented_target hg'_range hker
      rw [hg0] at ht
      exact (continuousAt_const.prodMk kL.continuous.continuousAt).eventually
        (ΦSig.open_target.mem_nhds (by simpa using ht))
    have h2 : ∀ᶠ w : Z in 𝓝 0,
        ι (kL w) ∈ (Prod.fst ⁻¹' U_E : Set Z) ∩ hg_strict.implicitCoordSource hg'_range hker :=
      hι_cont.eventually (by
        change _ ∈ 𝓝 (ι (kL 0)); rw [hιk0]
        exact ((hU_E.preimage continuous_fst).inter
          (hg_strict.isOpen_implicitCoordSource hg'_range hker)).mem_nhds
          ⟨hzBar_E, hg_strict.mem_implicitCoordSource hg'_range hker⟩)
    have h3 : ∀ᶠ w : Z in 𝓝 0, ι (kL w) ∈ U :=
      hι_cont.eventually (by change _ ∈ 𝓝 (ι (kL 0)); rw [hιk0]; exact hUopen.mem_nhds hzBarU)
    have h4 : ∀ᶠ w : Z in 𝓝 0,
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) (ι (kL w))) ^ 2 <
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) (ι (kL w))) ^ 2 +
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) (ι (kL w))) ^ 2 :=
      hι_cont.eventually (by change _ ∈ 𝓝 (ι (kL 0)); rw [hιk0]; exact hhyp_open)
    have h5 : ∀ᶠ w : Z in 𝓝 0, |τL w| < hTmax := by
      have h0 : |τL 0| = 0 := by simp
      exact (τL.continuous.continuousAt.abs).eventually
        (by change Iio hTmax ∈ 𝓝 |τL 0|; rw [h0]; exact Iio_mem_nhds hTpos)
    exact h1.and (h2.and (h3.and (h4.and h5)))
  obtain ⟨W_all, hWall_sub, hWall_open, h0_Wall⟩ := mem_nhds_iff.mp hSig_mem
  have hWall_prop (w) (hw : w ∈ W_all) :
      ι (kL w) ∈ U ∩ diskHyperbolicLocus F₀ F₁ F₂ ∧ |τL w| < hTmax ∧
        (-s) * τL w ∈ Ioo (-ε) ε := by
    have h := hWall_sub hw
    have hSig : ι (kL w) ∈ diskSingularLocus F₁ F₂ := by
      have hr := ΦSig.right_inv h.1
      have hfst := hg_strict.implicitToOpenPartialHomeomorphOfComplemented_fst
        hg'_range hker (ι (kL w))
      have hg_eq : g (ι (kL w)) = (0 : ℝ × ℝ) := by
        simpa [ι, ΦSig, hfst] using congrArg Prod.fst hr
      exact ⟨congrArg Prod.fst hg_eq, congrArg Prod.snd hg_eq⟩
    have hs_abs : |-s| = 1 := by
      rw [abs_neg, ← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
    have hst_abs : |-s * τL w| < ε := by
      rw [abs_mul, hs_abs, one_mul]; exact lt_of_lt_of_le h.2.2.2.2 hTle
    exact ⟨⟨h.2.2.1, hSig, h.2.2.2.1⟩, h.2.2.2.2, abs_lt.mp hst_abs⟩
  have hι_cd (w) (hw : w ∈ W_all) : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun q ↦ ι (kL q)) w := by
    have h := hWall_sub hw
    have hcd := hg_strict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem
      hg'_range hker h.1 h.2.1.2 ((hg_cd _ h.2.1.1).of_le hle_n1)
    exact hcd.comp w (contDiffAt_const.prodMk kL.contDiff.contDiffAt)
  have hF_cd : ContDiffOn ℝ (n + 1 : ℕ∞ω) F W_all := fun w hw ↦ by
    have hp := hWall_prop w hw
    have hmem : (ι (kL w), -s * τL w) ∈ U ×ˢ Ioo (-ε) ε := ⟨hp.1.1, hp.2.2⟩
    have hΦat := hΦ_cd.contDiffAt ((hUopen.prod isOpen_Ioo).mem_nhds hmem)
    have hcomp := hΦat.comp w ((hι_cd w hw).prodMk (contDiffAt_const.mul τL.contDiff.contDiffAt))
    exact (hcomp.add (βL.smulRight vPerp).contDiff.contDiffAt).contDiffWithinAt
  obtain ⟨Θ, hΘ_coe, h0Θ, hΘsub, hΘsymm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hF_cd hWall_open h0_Wall h1le1
      (e := eD) (by change D = fderiv ℝ F 0; exact hF_fd0.fderiv.symm)
  let W_all' : Set Z := Θ.source
  let W_pos : Set Z := W_all' ∩ {w | 0 < τL w ∧ τL w < hTmax}
  have hWpos_open : IsOpen W_pos := Θ.open_source.inter
    ((isOpen_Ioi.preimage τL.continuous).inter (isOpen_Iio.preimage τL.continuous))
  let e : OpenPartialHomeomorph Z Z := (Θ.restrOpen W_pos hWpos_open).symm
  let L : Submodule ℝ Z := LinearMap.ker (βL : Z →ₗ[ℝ] ℝ)
  let S_s : Set Z := e.symm '' (e.target ∩ (L : Set Z))
  have hL_dim : Module.finrank ℝ L = 2 * Module.finrank ℝ E - 1 := by
    have hdual : Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E := by
      rw [← (LinearMap.toContinuousLinearMap :
          Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq, Subspace.dual_finrank_eq]
    have hfin_Z : Module.finrank ℝ Z = 2 * Module.finrank ℝ E := by
      rw [Module.finrank_prod, hdual, two_mul]
    have h2 : 2 ≤ Module.finrank ℝ E := by
      have hs := Submodule.finrank_le (Submodule.span ℝ (Set.range ![F₁ zBar.1, F₂ zBar.1]))
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hs
      exact hs
    have hsurj : Function.Surjective (βL : Z →ₗ[ℝ] ℝ) := fun r ↦
      ⟨J.symm ((0, r), 0), by simp [βL]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker (βL : Z →ₗ[ℝ] ℝ)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hfin_Z] at hrk
    change 1 + Module.finrank ℝ L = 2 * Module.finrank ℝ E at hrk
    omega
  have he_target : e.target = W_pos := by simp [e, W_pos, W_all']
  have he_symm_coe : ⇑e.symm = F := by
    change ⇑(Θ.restrOpen W_pos hWpos_open) = F
    simpa [OpenPartialHomeomorph.coe_restrOpen] using hΘ_coe
  have hSs_sub : ∀ z ∈ S_s, z ∈ e.source := by rintro z ⟨w, hw, rfl⟩; exact e.map_target hw.1
  have hSlice : IsSliceChart e (L : Set Z) S_s := isSliceChart_iff.mpr fun z hz ↦ by
    constructor
    · rintro ⟨w, hw, hEq⟩
      have : e z = w := by rw [← hEq]; exact e.right_inv hw.1
      rw [this]; exact hw.2
    · intro hL; exact ⟨e z, ⟨e.map_source hz, hL⟩, e.left_inv hz⟩
  have hF_zero (w : Z) (hβ : βL w = 0) : F w = Φ (ι (kL w), -s * τL w) := by
    have hdef : F w = Φ (ι (kL w), -s * τL w) + (βL w) • vPerp := rfl
    rw [hdef, hβ, zero_smul, add_zero]
  have hray_cl (V0 : Set Z) (hV0open : IsOpen V0) (h0V0 : (0 : Z) ∈ V0) :
      zBar ∈ closure (S_s ∩ (e.source ∩ e ⁻¹' V0)) := by
    rw [mem_closure_iff_nhds]; intro N hN
    let ray : ℝ → Z := fun δ ↦ J.symm ((δ, 0), 0)
    have hray0 : ray 0 = 0 := map_zero J.symm
    have hcont : ContinuousAt ray 0 := J.symm.continuous.continuousAt.comp
      ((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const)
    have hF0 : F 0 = zBar := by
      rw [hF_zero 0 (map_zero βL), map_zero, map_zero, mul_zero, hι0, hΦ0 zBar hzBarU]
    have hFcont : ContinuousAt (fun δ : ℝ ↦ F (ray δ)) 0 :=
      (hray0.symm ▸ (hF_cd.contDiffAt (hWall_open.mem_nhds h0_Wall)).continuousAt).comp hcont
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ray δ ∈ Θ.source ∩ V0 :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (by rw [hray0]; exact (Θ.open_source.inter hV0open).mem_nhds ⟨h0Θ, h0V0⟩)
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < hTmax :=
      Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ)
        (nhdsWithin_le_nhds (Iio_mem_nhds hTpos))
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, F (ray δ) ∈ N :=
      (hFcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (by change N ∈ 𝓝 (F (ray 0)); rw [hray0, hF0]; exact hN)
    obtain ⟨δ, h1δ, h2δ, h3δ⟩ := (h1.and (h2.and h3)).exists
    set w := ray δ
    have hJw : J w = ((δ, 0), 0) := J.apply_symm_apply ((δ, 0), 0)
    have hw_τ : τL w = δ := by rw [(hJ_coords w).1, hJw]
    have hw_β : βL w = 0 := by rw [(hJ_coords w).2.1, hJw]
    have hw_t : w ∈ e.target := he_target.symm ▸ ⟨h1δ.1, hw_τ.symm ▸ h2δ.1, hw_τ.symm ▸ h2δ.2⟩
    refine ⟨e.symm w, (by rw [he_symm_coe] : e.symm w = F w) ▸ h3δ, ⟨w, ⟨hw_t, hw_β⟩, rfl⟩,
      e.map_target hw_t, by rw [mem_preimage, e.right_inv hw_t]; exact h1δ.2⟩
  have hzBar_cl : zBar ∈ closure S_s :=
    closure_mono inter_subset_left (hray_cl univ isOpen_univ (mem_univ 0))
  have hSs_ne : S_s.Nonempty :=
    ((mem_closure_iff_nhds.mp hzBar_cl) univ univ_mem).imp fun _ hz ↦ hz.2
  have hΘ_0 : Θ 0 = zBar := by
    rw [hΘ_coe, hF_zero 0 (map_zero βL), map_zero, map_zero, mul_zero, hι0, hΦ0 zBar hzBarU]
  have hΘ_symm_cd : ∀ z ∈ Θ.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) Θ.symm z := fun z hz ↦
    hΘsymm_cd.contDiffAt (Θ.open_target.mem_nhds hz)
  have hΘ_cd : ∀ w ∈ Θ.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) Θ w := fun w hw ↦ by
    rw [hΘ_coe]; exact hF_cd.contDiffAt (hWall_open.mem_nhds (hΘsub hw))
  have hSs_symm : ∀ w ∈ e.target, βL w = 0 →
      e.symm w ∈ S_s ∧ Φ (ι (kL w), -s * τL w) = e.symm w := fun w hw hβ ↦
    ⟨⟨w, ⟨hw, hβ⟩, rfl⟩, by rw [← hF_zero w hβ, ← he_symm_coe]⟩
  have hSig_mem_Ss : ∃ W_sig : Set Z, IsOpen W_sig ∧ zBar ∈ W_sig ∧ ∃ δ_sig > 0,
      ∀ z ∈ W_sig ∩ diskSingularLocus F₁ F₂, ∀ r ∈ Ioo 0 δ_sig,
        Φ (z, -s * r) ∈ S_s ∧ Φ (z, -s * r) ∈ Θ.target ∧ τL (Θ.symm (Φ (z, -s * r))) = r := by
    have hsrc_mem : zBar ∈ ΦSig.source :=
      hg_strict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hg'_range hker
    have hΦ0_2 : (ΦSig zBar).2 = 0 := congrArg Prod.snd
      (hg_strict.implicitToOpenPartialHomeomorphOfComplemented_self hg'_range hker)
    have hjoint : ContinuousAt (fun p : Z × ℝ ↦ J.symm ((p.2, 0), (ΦSig p.1).2)) (zBar, 0) :=
      J.symm.continuous.continuousAt.comp
        ((continuousAt_snd.prodMk continuousAt_const).prodMk
          (continuousAt_snd.comp ((ΦSig.continuousAt hsrc_mem).comp continuousAt_fst)))
    have h0_eq : J.symm (((zBar, (0 : ℝ)).2, 0), (ΦSig (zBar, (0 : ℝ)).1).2) = 0 := by
      simp only [hΦ0_2]; exact map_zero J.symm
    have hnhds := hjoint.eventually
      (by change Θ.source ∈ 𝓝 (J.symm (((zBar, (0 : ℝ)).2, 0), (ΦSig (zBar, (0 : ℝ)).1).2))
          rw [h0_eq]; exact Θ.open_source.mem_nhds h0Θ)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
    obtain ⟨p, hp, q, hq, hpq⟩ := hnhds
    obtain ⟨W1, hW1_sub, hW1_open, hzBar_W1⟩ := mem_nhds_iff.mp hp
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.mem_nhds_iff.mp hq
    refine ⟨W1 ∩ ΦSig.source, hW1_open.inter ΦSig.open_source, ⟨hzBar_W1, hsrc_mem⟩,
      min δ1 hTmax, lt_min hδ1_pos hTpos, fun z hz r hr ↦ ?_⟩
    have hr_src : J.symm ((r, 0), (ΦSig z).2) ∈ Θ.source := hpq (hW1_sub hz.1.1) (hδ1 (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact lt_of_lt_of_le hr.2 (min_le_left _ _)))
    have hΦSig_z : ΦSig z = (0, (ΦSig z).2) := Prod.ext (by
      change (ΦSig z).1 = 0
      rw [show (ΦSig z).1 = g z from
        hg_strict.implicitToOpenPartialHomeomorphOfComplemented_fst hg'_range hker z]
      exact Prod.ext hz.2.1 hz.2.2) rfl
    have hιz : ι (ΦSig z).2 = z := by
      change ΦSig.symm (0, (ΦSig z).2) = z; rw [← hΦSig_z]; exact ΦSig.left_inv hz.1.2
    set w := J.symm ((r, 0), (ΦSig z).2)
    have hJw : J w = ((r, 0), (ΦSig z).2) := J.apply_symm_apply _
    have hw_τ : τL w = r := by rw [(hJ_coords w).1, hJw]
    have hw_β : βL w = 0 := by rw [(hJ_coords w).2.1, hJw]
    have hw_k : kL w = (ΦSig z).2 := by rw [(hJ_coords w).2.2, hJw]
    have hΦ_eq : Φ (z, -s * r) = Θ w := by
      rw [hΘ_coe, hF_zero w hw_β, hw_k, hιz, hw_τ]
    have hw_t : w ∈ e.target := he_target.symm ▸ ⟨hr_src, hw_τ.symm ▸ hr.1,
      hw_τ.symm ▸ lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
    exact ⟨hΦ_eq ▸ (hSs_symm w hw_t hw_β).1, hΦ_eq ▸ Θ.map_source hr_src,
      hΦ_eq ▸ (by rw [Θ.left_inv hr_src, hw_τ])⟩
  refine ⟨hg_strict, hg'_range, hker, e, L, S_s, τL, βL, kL, W_all', hJ_coords, hL_dim,
    fun _ ↦ Iff.rfl, Θ.open_source, h0Θ, fun w hw ↦ (he_target ▸ hw).1,
    fun w hw ↦ hWall_prop w (hΘsub hw), fun z hz ↦ hΘ_symm_cd z hz.1,
    fun w hw ↦ hΘ_cd w (he_target ▸ hw).1, fun w hw ↦ hι_cd w (hΘsub hw),
    fun z hz ↦ (he_target ▸ e.map_source hz).2, hSs_sub, hSs_ne, hzBar_cl, hSlice,
    fun z hz ↦ (hF_zero (e z) ((hSlice.mem_iff (hSs_sub z hz)).mp hz)).symm.trans
      (by rw [← he_symm_coe]; exact e.left_inv (hSs_sub z hz)),
    hSs_symm, fun w hw h1 h2 ↦ he_target.symm ▸ ⟨hw, h1, h2⟩, hray_cl, Θ, rfl, hΘ_0,
    hΘ_symm_cd, hΘ_cd, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun z hz hβ hτ ↦ ?_, hSig_mem_Ss⟩
  have hw : Θ.symm z ∈ Θ.source := Θ.map_target hz
  have hinv : F (Θ.symm z) = z := by rw [← hΘ_coe]; exact Θ.right_inv hz
  rw [hF_zero (Θ.symm z) hβ, hτ, mul_zero, hΦ0 _ (hWall_prop _ (hΘsub hw)).1.1] at hinv
  exact hinv ▸ (hWall_prop _ (hΘsub hw)).1.2.1

/-- **Full-neighborhood incoming and outgoing separatrix charts around `zBar ∈ Σ_-`.**
Produces a genuine open neighborhood containing `zBar`, common separatrix maps `Φ_in, Φ_out`
on `U × (-ε, ε)`, and `C^(n+1)` local slice charts `chart_s, chart_u` for the codimension-1
(`2 * dim E - 1`)-dimensional embedded incoming/outgoing switching manifolds `S_s, S_u` together
with a `C^(n+1)` ambient diffeomorphism `Θ_s` with `zBar ∈ Θ_s.target` whose coordinates flatten
`S_s` (`β = 0, τ > 0`) and `Σ` locally (`β = 0, τ = 0`). -/
theorem exists_fullNeighborhood_diskSeparatrices {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {zBar : E × StrongDual ℝ E} (hzBar : zBar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    (hli : LinearIndependent ℝ ![F₁ zBar.1, F₂ zBar.1])
    {U_E : Set E} (hU_E : IsOpen U_E) (hzBar_E : zBar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E) :
    let Z := E × StrongDual ℝ E
    ∃ (Φ_in Φ_out : (Z × ℝ) → Z) (U : Set Z) (ε T : ℝ)
      (chart_s chart_u : OpenPartialHomeomorph Z Z)
      (L_s L_u : Submodule ℝ Z) (S_s S_u : Set Z) (Θ_s : OpenPartialHomeomorph Z Z)
      (τL_s βL_s : Z →L[ℝ] ℝ) (zContact_s : Z → Z),
      IsOpen U ∧ zBar ∈ U ∧ 0 < ε ∧ 0 < T ∧ 2 * T = ε ∧
      ContDiffOn ℝ (n + 1 : ℕ∞ω) Φ_in (U ×ˢ Ioo (-ε) ε) ∧
      ContDiffOn ℝ (n + 1 : ℕ∞ω) Φ_out (U ×ˢ Ioo (-ε) ε) ∧
      (∀ z₀ ∈ U, Φ_in (z₀, 0) = z₀ ∧ Φ_out (z₀, 0) = z₀) ∧
      (∀ z₀ ∈ U, HasDerivAt (fun t ↦ Φ_in (z₀, t))
        (diskExtremalField F₀ F₁ F₂ z₀ (diskIncomingControl F₀ F₁ F₂ z₀)) 0 ∧
        HasDerivAt (fun t ↦ Φ_out (z₀, t))
          (diskExtremalField F₀ F₁ F₂ z₀ (diskOutgoingControl F₀ F₁ F₂ z₀)) 0) ∧
      (∀ z₀ ∈ U ∩ diskSingularLocus F₁ F₂, ∀ t ∈ Ioo (-ε) ε, t < 0 →
        Φ_in (z₀, t) ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ Φ_in (z₀, r))
          (strongDualCotangentSymplecticForm.hamiltonianVectorField
            (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ_in (z₀, t))) t) ∧
      (∀ z₀ ∈ U ∩ diskSingularLocus F₁ F₂, ∀ t ∈ Ioo (-ε) ε, 0 < t →
        Φ_out (z₀, t) ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ Φ_out (z₀, r))
          (strongDualCotangentSymplecticForm.hamiltonianVectorField
            (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ_out (z₀, t))) t) ∧
      (0 : Z) ∈ Θ_s.source ∧ zBar ∈ Θ_s.target ∧ Θ_s 0 = zBar ∧
      (∀ z ∈ Θ_s.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) Θ_s.symm z) ∧
      (∀ w ∈ Θ_s.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) Θ_s w) ∧
      (∀ z ∈ Θ_s.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) zContact_s z ∧
        zContact_s z ∈ U ∩ diskHyperbolicLocus F₀ F₁ F₂ ∧ |τL_s (Θ_s.symm z)| < T) ∧
      Module.finrank ℝ L_s = 2 * Module.finrank ℝ E - 1 ∧
      Module.finrank ℝ L_u = 2 * Module.finrank ℝ E - 1 ∧
      (∀ w, w ∈ L_s ↔ βL_s w = 0) ∧
      (∀ z ∈ chart_s.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_s z) ∧
      (∀ w ∈ chart_s.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_s.symm w) ∧
      (∀ z ∈ chart_u.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_u z) ∧
      (∀ w ∈ chart_u.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_u.symm w) ∧
      IsSliceChart chart_s (L_s : Set Z) S_s ∧ IsSliceChart chart_u (L_u : Set Z) S_u ∧
      chart_s.source ⊆ Θ_s.target ∧
      (∀ z ∈ chart_s.source, chart_s z = Θ_s.symm z ∧ 0 < τL_s (Θ_s.symm z)) ∧
      (∀ z ∈ Θ_s.target, z ∈ S_s ↔ βL_s (Θ_s.symm z) = 0 ∧ 0 < τL_s (Θ_s.symm z)) ∧
      (∀ z ∈ Θ_s.target, z ∈ S_s → Φ_in (zContact_s z, -τL_s (Θ_s.symm z)) = z) ∧
      (∀ z ∈ S_s, z ∈ chart_s.source) ∧ (∀ z ∈ S_u, z ∈ chart_u.source) ∧
      S_s.Nonempty ∧ S_u.Nonempty ∧ zBar ∈ closure S_s ∧ zBar ∈ closure S_u ∧
      Disjoint S_s (diskSingularLocus F₁ F₂) ∧ Disjoint S_u (diskSingularLocus F₁ F₂) ∧
      (∀ z ∈ S_u, ∃ zc ∈ U ∩ diskHyperbolicLocus F₀ F₁ F₂, ∃ r ∈ Ioo 0 T, Φ_out (zc, r) = z) ∧
      (∀ z₀ ∈ S_s, ∃ δ > 0, ∀ t ∈ Ioo (τL_s (Θ_s.symm z₀)) (τL_s (Θ_s.symm z₀) + δ),
        Φ_out (zContact_s z₀, t - τL_s (Θ_s.symm z₀)) ∈ S_u) ∧
      (∃ W_sig : Set Z, IsOpen W_sig ∧ zBar ∈ W_sig ∧ ∃ δ_sig > 0,
        ∀ z ∈ W_sig ∩ diskSingularLocus F₁ F₂, ∀ r ∈ Ioo 0 δ_sig,
          Φ_in (z, -r) ∈ S_s ∧ Φ_in (z, -r) ∈ Θ_s.target ∧
            τL_s (Θ_s.symm (Φ_in (z, -r))) = r) := by
  dsimp only
  let Z := E × StrongDual ℝ E
  obtain ⟨Φ_in, U_in, ε_in, hUin_open, hzBar_in, hεin_pos, hΦin_cd, hΦin0, hΦin_d, hΦin_ode⟩ :=
    exists_contDiffOn_diskSeparatrix_univ (n := n) (p0 := p0) (s := 1) (by norm_num) hzBar
      hU_E hzBar_E hF₀ hF₁ hF₂
  obtain ⟨Φ_out, U_out, ε_out, hUout_open, hzBar_out, hεout_pos, hΦout_cd, hΦout0, hΦout_d,
      hΦout_ode⟩ :=
    exists_contDiffOn_diskSeparatrix_univ (n := n) (p0 := p0) (s := -1) (by norm_num) hzBar
      hU_E hzBar_E hF₀ hF₁ hF₂
  let U := U_in ∩ U_out
  have hU_open : IsOpen U := hUin_open.inter hUout_open
  have hzBar_U : zBar ∈ U := ⟨hzBar_in, hzBar_out⟩
  let ε := min ε_in ε_out
  have hε_pos : 0 < ε := lt_min hεin_pos hεout_pos
  have hIoo_in : Ioo (-ε) ε ⊆ Ioo (-ε_in) ε_in :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hIoo_out : Ioo (-ε) ε ⊆ Ioo (-ε_out) ε_out :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  let T := ε / 2
  have hT_pos : 0 < T := by positivity
  have hT_le : T ≤ ε := by dsimp only [T]; linarith
  have h2T : 2 * T = ε := by dsimp only [T]; ring
  obtain ⟨hg_s, hg'_s, hker_s, chart_s0, L_s, S_s0, τL_s, βL_s, kL_s, Ws_all, _, hLs_dim, hLs_ker,
      hWs_open, h0Ws, hcs_sub, hWs_prop, hcs_cd, hcs_symm_cd, hιs_cd, hcs_τ, hSs0_sub,
      _, _, hSlice_s0, hSs0_Φ, _, hWs_pos, hray_s, Θ_s0, hΘs0_src, hΘs0_0,
      hΘs0_symm_cd, hΘs0_cd, hcs0_eq_Θ, hcs0_symm_eq_Θ, _, hSig0_mem⟩ :=
    exists_separatrixSliceChart (n := n) (s := 1) (by norm_num) hzBar hli hU_E hzBar_E hF₀ hF₁ hF₂
      hU_open hzBar_U hε_pos (hΦin_cd.mono (prod_mono inter_subset_left hIoo_in))
      (fun z hz ↦ hΦin0 z hz.1) (fun z hz ↦ hΦin_d z hz.1) T hT_pos hT_le
  obtain ⟨hg_u, hg'_u, hker_u, chart_u, L_u, S_u, τL_u, βL_u, kL_u, Wu_all, hJu_coords, hLu_dim, _,
      hWu_open, h0Wu, hcu_sub, hWu_prop, hcu_cd, hcu_symm_cd, _, hcu_τ, hSu_sub,
      hSu_ne, hzBar_cl_u, hSlice_u, hSu_Φ, hSu_symm, hWu_pos, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_separatrixSliceChart (n := n) (s := -1) (by norm_num) hzBar hli hU_E hzBar_E
      hF₀ hF₁ hF₂ hU_open hzBar_U hε_pos (hΦout_cd.mono (prod_mono inter_subset_right hIoo_out))
      (fun z hz ↦ hΦout0 z hz.2) (fun z hz ↦ hΦout_d z hz.2) T hT_pos hT_le
  let g : Z → ℝ × ℝ := fun w ↦ (linearHamiltonian F₁ w, linearHamiltonian F₂ w)
  let g' : Z →L[ℝ] ℝ × ℝ := fderiv ℝ g zBar
  let J_u : Z ≃L[ℝ] (ℝ × ℝ) × g'.ker := g'.implicitCoordEquiv hg'_u hker_u
  let ι_s : g'.ker → Z := fun k ↦
    (hg_s.implicitToOpenPartialHomeomorphOfComplemented g g' hg'_s hker_s).symm (0, k)
  let ι_u : g'.ker → Z := fun k ↦
    (hg_u.implicitToOpenPartialHomeomorphOfComplemented g g' hg'_u hker_u).symm (0, k)
  have hι_eq : ι_s = ι_u := rfl
  have hJu0 : J_u.symm ((0, 0), kL_s 0) = 0 := by rw [map_zero]; exact map_zero J_u.symm
  have hWu_nhds : ∀ᶠ w : Z in 𝓝 0, J_u.symm ((0, 0), kL_s w) ∈ Wu_all :=
    (J_u.symm.continuous.continuousAt.comp
      (continuousAt_const.prodMk kL_s.continuous.continuousAt)).eventually
        (by change Wu_all ∈ 𝓝 (J_u.symm ((0, 0), kL_s 0)); rw [hJu0]; exact hWu_open.mem_nhds h0Wu)
  obtain ⟨V0, hV0_sub, hV0_open, h0V0⟩ := mem_nhds_iff.mp hWu_nhds
  let W_r : Set Z := Θ_s0.source ∩ V0
  have hWr_open : IsOpen W_r := Θ_s0.open_source.inter hV0_open
  let Θ_s : OpenPartialHomeomorph Z Z := Θ_s0.restrOpen W_r hWr_open
  have h0_Θs : (0 : Z) ∈ Θ_s.source :=
    ⟨hΘs0_src.symm ▸ h0Ws, hΘs0_src.symm ▸ h0Ws, h0V0⟩
  have hΘs_0 : Θ_s 0 = zBar := hΘs0_0
  have hzBar_Θs : zBar ∈ Θ_s.target := hΘs_0 ▸ Θ_s.map_source h0_Θs
  let V_s : Set Z := chart_s0.source ∩ chart_s0 ⁻¹' V0
  have hVs_open : IsOpen V_s :=
    chart_s0.continuousOn.isOpen_inter_preimage chart_s0.open_source hV0_open
  let chart_s : OpenPartialHomeomorph Z Z := chart_s0.restrOpen V_s hVs_open
  let S_s : Set Z := S_s0 ∩ V_s
  let zContact_s : Z → Z := fun z ↦ ι_s (kL_s (Θ_s.symm z))
  have hcs_src : chart_s.source = V_s := by simp [chart_s, V_s]
  have hcs_coe (z) : chart_s z = chart_s0 z := rfl
  have hcs_sub_Θs : chart_s.source ⊆ Θ_s.target := fun z hz ↦ by
    have hz0 : z ∈ chart_s0.source := (hcs_src ▸ hz).1
    have hw_t : chart_s0 z ∈ chart_s0.target := chart_s0.map_source hz0
    have hw_Ws : chart_s0 z ∈ Ws_all := hcs_sub hw_t
    have hw_eq : chart_s0 z = Θ_s0.symm z := hcs0_eq_Θ z hz0
    have hw_Wr : Θ_s0.symm z ∈ W_r := ⟨hΘs0_src.symm ▸ (hw_eq ▸ hw_Ws), hw_eq ▸ (hcs_src ▸ hz).2⟩
    have hz_t0 : z ∈ Θ_s0.target := by
      have hleft : Θ_s0 (Θ_s0.symm z) = z := by
        rw [← hw_eq, ← hcs0_symm_eq_Θ _ hw_t]; exact chart_s0.left_inv hz0
      exact hleft ▸ Θ_s0.map_source hw_Wr.1
    exact ⟨hz_t0, hw_Wr⟩
  have hSlice_s : IsSliceChart chart_s (L_s : Set Z) S_s := isSliceChart_iff.mpr fun z hz ↦ by
    have hz0 : z ∈ chart_s0.source := (hcs_src ▸ hz).1
    simp only [S_s, mem_inter_iff, hcs_src ▸ hz, and_true, hcs_coe]
    exact hSlice_s0.mem_iff hz0
  have hzBar_cl_s : zBar ∈ closure S_s := hray_s V0 hV0_open h0V0
  have hSs_ne : S_s.Nonempty :=
    (mem_closure_iff_nhds.mp hzBar_cl_s univ univ_mem).imp fun _ hz ↦ hz.2
  have hDisj_s : Disjoint S_s (diskSingularLocus F₁ F₂) := Set.disjoint_left.mpr fun z hz hSig ↦ by
    have hz0 : z ∈ chart_s0.source := hz.2.1
    have hτ := hcs_τ z hz0
    have hcontact := (hWs_prop _ (hcs_sub (chart_s0.map_source hz0))).1
    have hode := hΦin_ode (ι_s (kL_s (chart_s0 z))) ⟨hcontact.1.1, hcontact.2.1⟩
      (-(τL_s (chart_s0 z))) (hIoo_in ⟨by linarith [hτ.2, hT_le], by linarith [hτ.1, hε_pos]⟩)
      (by linarith [hτ.1])
    have heq := hSs0_Φ z hz.1
    simp only [neg_mul, one_mul] at heq
    exact hode.1 (heq.symm ▸ hSig)
  have hDisj_u : Disjoint S_u (diskSingularLocus F₁ F₂) := Set.disjoint_left.mpr fun z hz hSig ↦ by
    have hz0 : z ∈ chart_u.source := hSu_sub z hz
    have hτ := hcu_τ z hz0
    have hcontact := (hWu_prop _ (hcu_sub (chart_u.map_source hz0))).1
    have hode := hΦout_ode (ι_u (kL_u (chart_u z))) ⟨hcontact.1.2, hcontact.2.1⟩
      (τL_u (chart_u z)) (hIoo_out ⟨by linarith [hτ.1, hε_pos], by linarith [hτ.2, hT_le]⟩)
      (by linarith [hτ.1])
    have heq := hSu_Φ z hz
    simp only [neg_neg, one_mul] at heq
    exact hode.1 (heq.symm ▸ hSig)
  have hSig_mem_Ss : ∃ W_sig : Set Z, IsOpen W_sig ∧ zBar ∈ W_sig ∧ ∃ δ_sig > 0,
      ∀ z ∈ W_sig ∩ diskSingularLocus F₁ F₂, ∀ r ∈ Ioo 0 δ_sig,
        Φ_in (z, -r) ∈ S_s ∧ Φ_in (z, -r) ∈ Θ_s.target ∧ τL_s (Θ_s.symm (Φ_in (z, -r))) = r := by
    obtain ⟨W0, hW0_open, hzBar_W0, δ0, hδ0_pos, hW0⟩ := hSig0_mem
    have hΦin_cont : ContinuousAt (fun p : Z × ℝ ↦ Φ_in (p.1, -p.2)) (zBar, 0) :=
      (hΦin_cd.contDiffAt ((hUin_open.prod isOpen_Ioo).mem_nhds
        ⟨hzBar_in, by simp [hεin_pos]⟩)).continuousAt.comp
        (continuousAt_fst.prodMk continuousAt_snd.neg)
    have hnhds := hΦin_cont.eventually (by
      change Θ_s.target ∈ 𝓝 (Φ_in (zBar, -(0 : ℝ)))
      rw [neg_zero, hΦin0 zBar hzBar_in]; exact Θ_s.open_target.mem_nhds hzBar_Θs)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
    obtain ⟨p, hp, q, hq, hpq⟩ := hnhds
    obtain ⟨W1, hW1_sub, hW1_open, hzBar_W1⟩ := mem_nhds_iff.mp hp
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.mem_nhds_iff.mp hq
    refine ⟨W0 ∩ W1, hW0_open.inter hW1_open, ⟨hzBar_W0, hzBar_W1⟩,
      min δ0 δ1, lt_min hδ0_pos hδ1_pos, fun z hz r hr ↦ ?_⟩
    have hr0 : r ∈ Ioo 0 δ0 := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
    have h0 := hW0 z ⟨hz.1.1, hz.2⟩ r hr0
    simp only [neg_mul, one_mul] at h0
    have hΘt : Φ_in (z, -r) ∈ Θ_s.target := hpq (hW1_sub hz.1.2) (hδ1 (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact lt_of_lt_of_le hr.2 (min_le_right _ _)))
    have hcs0 : Φ_in (z, -r) ∈ chart_s0.source := hSs0_sub _ h0.1
    have hV0 : Φ_in (z, -r) ∈ chart_s0 ⁻¹' V0 := by
      rw [mem_preimage, hcs0_eq_Θ _ hcs0]; exact hΘt.2.2
    exact ⟨⟨h0.1, hcs0, hV0⟩, hΘt, h0.2.2⟩
  refine ⟨Φ_in, Φ_out, U, ε, T, chart_s, chart_u, L_s, L_u, S_s, S_u, Θ_s, τL_s, βL_s,
    zContact_s, hU_open, hzBar_U, hε_pos, hT_pos, h2T,
    hΦin_cd.mono (prod_mono inter_subset_left hIoo_in),
    hΦout_cd.mono (prod_mono inter_subset_right hIoo_out),
    fun z₀ hz₀ ↦ ⟨hΦin0 z₀ hz₀.1, hΦout0 z₀ hz₀.2⟩,
    fun z₀ hz₀ ↦ ⟨by simpa [diskIncomingControl_def] using hΦin_d z₀ hz₀.1,
      by simpa [diskOutgoingControl_def] using hΦout_d z₀ hz₀.2⟩,
    fun z₀ hz₀ t ht hlt ↦ hΦin_ode z₀ ⟨hz₀.1.1, hz₀.2⟩ t (hIoo_in ht) (by linarith),
    fun z₀ hz₀ t ht hgt ↦ hΦout_ode z₀ ⟨hz₀.1.2, hz₀.2⟩ t (hIoo_out ht) (by linarith),
    h0_Θs, hzBar_Θs, hΘs_0, fun z hz ↦ hΘs0_symm_cd z hz.1, fun w hw ↦ hΘs0_cd w hw.1,
    fun z hz ↦ ?_, hLs_dim, hLu_dim, hLs_ker,
    fun z hz ↦ hcs_cd z (hcs_src ▸ hz).1,
    fun w hw ↦ hcs_symm_cd w (by simpa [chart_s] using hw.1),
    hcu_cd, hcu_symm_cd, hSlice_s, hSlice_u, hcs_sub_Θs,
    fun z hz ↦ ⟨hcs0_eq_Θ z (hcs_src ▸ hz).1,
      by change 0 < τL_s (Θ_s0.symm z)
         rw [← hcs0_eq_Θ z (hcs_src ▸ hz).1]; exact (hcs_τ z (hcs_src ▸ hz).1).1⟩,
    fun z hz ↦ ?_, fun z hz hzSs ↦ ?_,
    fun z hz ↦ hcs_src.symm ▸ hz.2, hSu_sub, hSs_ne, hSu_ne, hzBar_cl_s, hzBar_cl_u,
    hDisj_s, hDisj_u, ?_, ?_, hSig_mem_Ss⟩
  · have hw : Θ_s.symm z ∈ Ws_all := hΘs0_src ▸ (Θ_s.map_target hz).1
    exact ⟨(hιs_cd _ hw).comp z (hΘs0_symm_cd z hz.1), (hWs_prop _ hw).1, (hWs_prop _ hw).2.1⟩
  · constructor
    · intro hzSs
      have hz_cs : z ∈ chart_s.source := hcs_src.symm ▸ hzSs.2
      have hβ : βL_s (chart_s z) = 0 := (hLs_ker _).mp ((hSlice_s.mem_iff hz_cs).mp hzSs)
      change βL_s (Θ_s0.symm z) = 0 ∧ 0 < τL_s (Θ_s0.symm z)
      rw [← hcs0_eq_Θ z (hcs_src ▸ hz_cs).1]
      exact ⟨hβ, (hcs_τ z (hcs_src ▸ hz_cs).1).1⟩
    · rintro ⟨hβ, hτpos⟩
      have hw_Wr : Θ_s.symm z ∈ W_r := (Θ_s.map_target hz).2
      have hw_Ws : Θ_s.symm z ∈ Ws_all := hΘs0_src ▸ hw_Wr.1
      have hw_t : Θ_s.symm z ∈ chart_s0.target :=
        hWs_pos _ hw_Ws hτpos (abs_lt.mp (hWs_prop _ hw_Ws).2.1).2
      have hz_eq : chart_s0.symm (Θ_s.symm z) = z := by
        rw [hcs0_symm_eq_Θ _ hw_t]; exact Θ_s.right_inv hz
      have hz_cs0 : z ∈ chart_s0.source := hz_eq ▸ chart_s0.map_target hw_t
      have hcs0_z : chart_s0 z = Θ_s.symm z := hcs0_eq_Θ z hz_cs0
      exact ⟨(hSlice_s0.mem_iff hz_cs0).mpr ((hLs_ker _).mpr (hcs0_z.symm ▸ hβ)), hz_cs0,
        by rw [mem_preimage, hcs0_z]; exact hw_Wr.2⟩
  · have hcs0_z : chart_s0 z = Θ_s.symm z := hcs0_eq_Θ z hzSs.2.1
    simpa [zContact_s, hcs0_z] using hSs0_Φ z hzSs.1
  · intro z hz
    have hz_cu : z ∈ chart_u.source := hSu_sub z hz
    have heq := hSu_Φ z hz
    simp only [neg_neg, one_mul] at heq
    exact ⟨ι_u (kL_u (chart_u z)), (hWu_prop _ (hcu_sub (chart_u.map_source hz_cu))).1,
      τL_u (chart_u z), hcu_τ z hz_cu, heq⟩
  · intro z₀ hz₀
    have hkmem : J_u.symm ((0, 0), kL_s (Θ_s.symm z₀)) ∈ Wu_all :=
      hV0_sub (hcs0_eq_Θ z₀ hz₀.2.1 ▸ hz₀.2.2)
    have hcont : ContinuousAt (fun r : ℝ ↦ J_u.symm ((r, 0), kL_s (Θ_s.symm z₀))) 0 :=
      J_u.symm.continuous.continuousAt.comp
        ((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const)
    obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp
      (hcont.eventually (hWu_open.mem_nhds hkmem))
    refine ⟨min δ T, lt_min hδpos hT_pos, fun t ht ↦ ?_⟩
    set r := t - τL_s (Θ_s.symm z₀)
    have hr_pos : 0 < r := sub_pos.mpr ht.1
    set w := J_u.symm ((r, 0), kL_s (Θ_s.symm z₀))
    have hw_Wu : w ∈ Wu_all := hδball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact lt_of_lt_of_le (by linarith [ht.2]) (min_le_left _ _))
    have hJw : J_u w = ((r, 0), kL_s (Θ_s.symm z₀)) := J_u.apply_symm_apply _
    have hτ_eq : τL_u w = r := by rw [(hJu_coords w).1, hJw]
    have hw_β : βL_u w = 0 := by rw [(hJu_coords w).2.1, hJw]
    have hk_eq : kL_u w = kL_s (Θ_s.symm z₀) := by rw [(hJu_coords w).2.2, hJw]
    have hw_t : w ∈ chart_u.target := hWu_pos w hw_Wu (hτ_eq.symm ▸ hr_pos)
      (hτ_eq.symm ▸ lt_of_lt_of_le (by linarith [ht.2]) (min_le_right _ _))
    have ⟨hmem_Su, hEq_u⟩ := hSu_symm w hw_t hw_β
    have hEq_flow : Φ_out (zContact_s z₀, r) = chart_u.symm w := by
      simpa [zContact_s, hι_eq, hk_eq, hτ_eq] using hEq_u
    rw [hEq_flow]; exact hmem_Su

/-- **Local hyperbolic stratification and contact-point regularity.**
For any `C^(n+2)` control-affine disk system (`n : ℕ∞`, including `n = ⊤`) on a
finite-dimensional real normed space `E` at a hyperbolic singular point `z̄ ∈ Σ₋` where the two
control vector fields `F₁(z̄.1)` and `F₂(z̄.1)` are linearly independent over `ℝ`, there exist:
- `C^(n+1)` embedded codimension-1 incoming and outgoing switching submanifolds `S^s, S^u ⊆ T^* E`,
  each flattened by a `C^(n+1)` `OpenPartialHomeomorph` slice chart (`TauCeti.IsSliceChart`) onto a
  hyperplane of dimension `2 * Module.finrank ℝ E - 1`, both nonempty, disjoint from `Σ`, and
  accumulating at `z̄` (`z̄ ∈ closure S^s`, `z̄ ∈ closure S^u`);
- a uniform horizon `T > 0`, a `C^(n+1)` switching-time map `t̄ : Z → ℝ` on `chart_s.source` with
  `0 < t̄ z₀ < T`, and a `C^(n+1)` singular contact map `z_* : Z → Z` on `chart_s.source` with
  `z_* z₀ ∈ Σ₋`;
- a concatenated extremal flow `flow : ℝ → Z → Z` on `[0, T] × chart_s.source` that is continuous
  on `[0, T] × chart_s.source`, `C^(n+1)` at every `(t, z₀) ∈ (-T/2, T) × chart_s.source` with
  `t ≠ t̄ z₀`, satisfies `flow 0 z₀ = z₀` and `flow (t̄ z₀) z₀ = z_* z₀` for all `z₀ ∈ S^s`, avoids
  `Σ` and solves `d/dt flow t z₀ = X_{H^{max}}(flow t z₀)` for every `z₀ ∈ S^s` and
  `t ∈ (-T/2, T) \ {t̄ z₀}`, maps `(t̄ z₀, t̄ z₀ + δ) × S^s` into `S^u` (for some `δ > 0`), and
  admits explicit left and right velocity derivatives at `t = t̄ z₀` equal to
  `diskExtremalField F₀ F₁ F₂ (z_* z₀) (diskIncomingControl F₀ F₁ F₂ (z_* z₀))` and
  `diskExtremalField F₀ F₁ F₂ (z_* z₀) (diskOutgoingControl F₀ F₁ F₂ (z_* z₀))`. -/
theorem exists_diskSwitchingStratification {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {zBar : E × StrongDual ℝ E} (hzBar : zBar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    (hli : LinearIndependent ℝ ![F₁ zBar.1, F₂ zBar.1])
    {U_E : Set E} (hU_E : IsOpen U_E) (hzBar_E : zBar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E) :
    let Z := E × StrongDual ℝ E
    ∃ (chart_s chart_u : OpenPartialHomeomorph Z Z) (L_s L_u : Submodule ℝ Z)
      (S_s S_u : Set Z) (T : ℝ) (tBar : Z → ℝ) (zContact : Z → Z) (flow : ℝ → Z → Z),
      0 < T ∧ Module.finrank ℝ L_s = 2 * Module.finrank ℝ E - 1 ∧
      Module.finrank ℝ L_u = 2 * Module.finrank ℝ E - 1 ∧
      (∀ z ∈ chart_s.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_s z) ∧
      (∀ w ∈ chart_s.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_s.symm w) ∧
      (∀ z ∈ chart_u.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_u z) ∧
      (∀ w ∈ chart_u.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_u.symm w) ∧
      IsSliceChart chart_s (L_s : Set Z) S_s ∧ IsSliceChart chart_u (L_u : Set Z) S_u ∧
      (∀ z ∈ S_s, z ∈ chart_s.source) ∧ (∀ z ∈ S_u, z ∈ chart_u.source) ∧
      S_s.Nonempty ∧ S_u.Nonempty ∧ zBar ∈ closure S_s ∧ zBar ∈ closure S_u ∧
      Disjoint S_s (diskSingularLocus F₁ F₂) ∧ Disjoint S_u (diskSingularLocus F₁ F₂) ∧
      (∀ z₀ ∈ chart_s.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) tBar z₀ ∧ 0 < tBar z₀ ∧ tBar z₀ < T) ∧
      (∀ z₀ ∈ chart_s.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) zContact z₀ ∧
        zContact z₀ ∈ diskHyperbolicLocus F₀ F₁ F₂) ∧
      ContinuousOn (fun p : ℝ × Z ↦ flow p.1 p.2) (Icc 0 T ×ˢ chart_s.source) ∧
      (∀ t ∈ Ioo (-T / 2) T, ∀ z₀ ∈ chart_s.source, t ≠ tBar z₀ →
        ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z ↦ flow p.1 p.2) (t, z₀)) ∧
      (∀ z₀ ∈ S_s, flow 0 z₀ = z₀ ∧ flow (tBar z₀) z₀ = zContact z₀ ∧
        (∀ t ∈ Ioo (-T / 2) T, t ≠ tBar z₀ →
          flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
          HasDerivAt (fun r ↦ flow r z₀)
            (strongDualCotangentSymplecticForm.hamiltonianVectorField
              (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t) ∧
        HasDerivWithinAt (fun r ↦ flow r z₀)
          (diskExtremalField F₀ F₁ F₂ (zContact z₀)
            (diskIncomingControl F₀ F₁ F₂ (zContact z₀))) (Iic (tBar z₀)) (tBar z₀) ∧
        HasDerivWithinAt (fun r ↦ flow r z₀)
          (diskExtremalField F₀ F₁ F₂ (zContact z₀)
            (diskOutgoingControl F₀ F₁ F₂ (zContact z₀))) (Ici (tBar z₀)) (tBar z₀)) ∧
      (∀ z₀ ∈ S_s, ∃ δ > 0, ∀ t ∈ Ioo (tBar z₀) (tBar z₀ + δ), flow t z₀ ∈ S_u) := by
  dsimp only
  let Z := E × StrongDual ℝ E
  obtain ⟨Φ_in, Φ_out, U, ε, T, chart_s, chart_u, L_s, L_u, S_s, S_u, Θ_s, τL_s, _, zContact,
    hU_open, _, hε_pos, hT_pos, h2T, hΦin_cd, hΦout_cd, hΦ0, hΦ_d, hΦin_ode, hΦout_ode,
    _, _, _, hΘs_symm_cd, _, hzC_Θ, hLs_dim, hLu_dim, _, hcs_cd, hcs_symm_cd, hcu_cd, hcu_symm_cd,
    hSlice_s, hSlice_u, hcs_sub_Θ, hcs_eq_Θ, _, hSs_Φ, hSs_sub, hSu_sub, hSs_ne, hSu_ne,
    hzBar_cl_s, hzBar_cl_u, hDisj_s, hDisj_u, _, hSu_after, _⟩ :=
    exists_fullNeighborhood_diskSeparatrices (n := n) (p0 := p0)
      hzBar hli hU_E hzBar_E hF₀ hF₁ hF₂
  let tBar : Z → ℝ := fun z₀ ↦ τL_s (Θ_s.symm z₀)
  let flow : ℝ → Z → Z := fun t z₀ ↦
    if t ≤ tBar z₀ then Φ_in (zContact z₀, t - tBar z₀) else Φ_out (zContact z₀, t - tBar z₀)
  have hT_le : T ≤ ε := by linarith
  have htBar_prop (z₀) (hz₀ : z₀ ∈ chart_s.source) :
      ContDiffAt ℝ (n + 1 : ℕ∞ω) tBar z₀ ∧ 0 < tBar z₀ ∧ tBar z₀ < T :=
    ⟨τL_s.contDiff.contDiffAt.comp z₀ (hΘs_symm_cd z₀ (hcs_sub_Θ hz₀)),
      (hcs_eq_Θ z₀ hz₀).2, (abs_lt.mp (hzC_Θ z₀ (hcs_sub_Θ hz₀)).2.2).2⟩
  have hzC_prop (z₀) (hz₀ : z₀ ∈ chart_s.source) :
      ContDiffAt ℝ (n + 1 : ℕ∞ω) zContact z₀ ∧ zContact z₀ ∈ U ∩ diskHyperbolicLocus F₀ F₁ F₂ :=
    ⟨(hzC_Θ z₀ (hcs_sub_Θ hz₀)).1, (hzC_Θ z₀ (hcs_sub_Θ hz₀)).2.1⟩
  have hdiff_cont (t : ℝ) (z₀ : Z) (hz₀ : z₀ ∈ chart_s.source) :
      ContinuousAt (fun p : ℝ × Z ↦ p.1 - tBar p.2) (t, z₀) := by
    have ht_c : ContinuousAt (fun p : ℝ × Z ↦ tBar p.2) (t, z₀) :=
      ContinuousAt.comp (g := tBar) (f := Prod.snd) (htBar_prop z₀ hz₀).1.continuousAt
        continuousAt_snd
    exact continuousAt_fst.sub ht_c
  have hdt_mem (t : ℝ) (z₀ : Z) (hz₀ : z₀ ∈ chart_s.source) (ht : t ∈ Ioo (-T / 2) T) :
      t - tBar z₀ ∈ Ioo (-ε) ε :=
    ⟨by linarith [ht.1, (htBar_prop z₀ hz₀).2.2, h2T, hT_pos],
      by linarith [ht.2, (htBar_prop z₀ hz₀).2.1, hT_le]⟩
  have hflow_cont : ContinuousOn (fun p : ℝ × Z ↦ flow p.1 p.2) (Icc 0 T ×ˢ chart_s.source) := by
    intro ⟨t, z₀⟩ ⟨ht, hz₀⟩
    have hτ := (htBar_prop z₀ hz₀).2; have hU := (hzC_prop z₀ hz₀).2.1
    have hdt : t - tBar z₀ ∈ Ioo (-ε) ε :=
      ⟨by linarith [ht.1, hτ.2, h2T, hT_pos], by linarith [ht.2, hτ.1, hT_le]⟩
    have hz_c : ContinuousAt (fun p : ℝ × Z ↦ zContact p.2) (t, z₀) :=
      ContinuousAt.comp (g := zContact) (f := Prod.snd) (hzC_prop z₀ hz₀).1.continuousAt
        continuousAt_snd
    have harg_c : ContinuousAt (fun p : ℝ × Z ↦ (zContact p.2, p.1 - tBar p.2)) (t, z₀) :=
      hz_c.prodMk (hdiff_cont t z₀ hz₀)
    have hin_c :=
      (hΦin_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds ⟨hU, hdt⟩)).continuousAt.comp harg_c
    have hout_c :=
      (hΦout_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds ⟨hU, hdt⟩)).continuousAt.comp harg_c
    have hEq0 : Φ_in (zContact z₀, 0) = Φ_out (zContact z₀, 0) := by
      rw [(hΦ0 _ hU).1, (hΦ0 _ hU).2]
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy t (tBar z₀) with hlt | heq | hgt
    · refine hin_c.congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [(hdiff_cont t z₀ hz₀).eventually (Iio_mem_nhds (sub_neg.mpr hlt))] with p hp
      exact ite_eq_left (by linarith [show p.1 - tBar p.2 < 0 from hp])
    · rw [ContinuousAt, tendsto_nhds]; intro W hWopen hWmem
      have hW_in : Φ_in (zContact z₀, t - tBar z₀) ∈ W := by simpa [flow, heq] using hWmem
      have hW_out : Φ_out (zContact z₀, t - tBar z₀) ∈ W := by simpa [heq, hEq0] using hW_in
      filter_upwards [hin_c.eventually (hWopen.mem_nhds hW_in),
        hout_c.eventually (hWopen.mem_nhds hW_out)] with p hp1 hp2
      simp only [mem_preimage, flow]; split_ifs <;> assumption
    · refine hout_c.congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [(hdiff_cont t z₀ hz₀).eventually (Ioi_mem_nhds (sub_pos.mpr hgt))] with p hp
      exact ite_eq_right (by linarith [show 0 < p.1 - tBar p.2 from hp])
  refine ⟨chart_s, chart_u, L_s, L_u, S_s, S_u, T, tBar, zContact, flow, hT_pos, hLs_dim, hLu_dim,
    hcs_cd, hcs_symm_cd, hcu_cd, hcu_symm_cd, hSlice_s, hSlice_u, hSs_sub, hSu_sub, hSs_ne,
    hSu_ne, hzBar_cl_s, hzBar_cl_u, hDisj_s, hDisj_u, htBar_prop,
    fun z₀ hz₀ ↦ ⟨(hzC_prop z₀ hz₀).1, (hzC_prop z₀ hz₀).2.2⟩, hflow_cont, ?_, ?_, ?_⟩
  · intro t ht z₀ hz₀ hne
    have hdt := hdt_mem t z₀ hz₀ ht; have hU := (hzC_prop z₀ hz₀).2.1
    have ht_cd : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z ↦ tBar p.2) (t, z₀) :=
      ((htBar_prop z₀ hz₀).1.comp (t, z₀)
        (contDiffAt_snd : ContDiffAt ℝ _ Prod.snd (t, z₀)) :
          ContDiffAt ℝ (n + 1 : ℕ∞ω) (tBar ∘ Prod.snd) (t, z₀))
    have hz_cd : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z ↦ zContact p.2) (t, z₀) :=
      ((hzC_prop z₀ hz₀).1.comp (t, z₀)
        (contDiffAt_snd : ContDiffAt ℝ _ Prod.snd (t, z₀)) :
          ContDiffAt ℝ (n + 1 : ℕ∞ω) (zContact ∘ Prod.snd) (t, z₀))
    have harg_cd : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z ↦ (zContact p.2, p.1 - tBar p.2))
        (t, z₀) :=
      hz_cd.prodMk (contDiffAt_fst.sub ht_cd)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ((hΦin_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds ⟨hU, hdt⟩)).comp (t, z₀)
        harg_cd).congr_of_eventuallyEq ?_
      filter_upwards [(hdiff_cont t z₀ hz₀).eventually (Iio_mem_nhds (sub_neg.mpr hlt))] with p hp
      exact ite_eq_left (by linarith [show p.1 - tBar p.2 < 0 from hp])
    · refine ((hΦout_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds ⟨hU, hdt⟩)).comp (t, z₀)
        harg_cd).congr_of_eventuallyEq ?_
      filter_upwards [(hdiff_cont t z₀ hz₀).eventually (Ioi_mem_nhds (sub_pos.mpr hgt))] with p hp
      exact ite_eq_right (by linarith [show 0 < p.1 - tBar p.2 from hp])
  · intro z₀ hz₀
    have hz₀src := hSs_sub z₀ hz₀
    have hτ := (htBar_prop z₀ hz₀src).2; have hU := (hzC_prop z₀ hz₀src).2
    refine ⟨by
        simp only [flow, ite_eq_left hτ.1.le, zero_sub]
        exact hSs_Φ z₀ (hcs_sub_Θ hz₀src) hz₀,
      by simp only [flow, ite_eq_left le_rfl, sub_self]; exact (hΦ0 _ hU.1).1, ?_, ?_, ?_⟩
    · intro t ht hne
      have hdt := hdt_mem t z₀ hz₀src ht
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hode := hΦin_ode (zContact z₀) ⟨hU.1, hU.2.1⟩ (t - tBar z₀) hdt (by linarith)
        have hval : flow t z₀ = Φ_in (zContact z₀, t - tBar z₀) := ite_eq_left hlt.le
        refine ⟨hval.symm ▸ hode.1, ?_⟩
        rw [hval]
        exact (hode.2.comp_sub_const t (tBar z₀)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun r hr ↦ ite_eq_left hr.le)
      · have hode := hΦout_ode (zContact z₀) ⟨hU.1, hU.2.1⟩ (t - tBar z₀) hdt (by linarith)
        have hval : flow t z₀ = Φ_out (zContact z₀, t - tBar z₀) := ite_eq_right (not_le.mpr hgt)
        refine ⟨hval.symm ▸ hode.1, ?_⟩
        rw [hval]
        exact (hode.2.comp_sub_const t (tBar z₀)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun r hr ↦ ite_eq_right (not_le.mpr hr))
    · have hd : HasDerivAt (fun r ↦ Φ_in (zContact z₀, r - tBar z₀))
          (diskExtremalField F₀ F₁ F₂ (zContact z₀)
            (diskIncomingControl F₀ F₁ F₂ (zContact z₀))) (tBar z₀) := by
        simpa only [sub_self] using
          (show HasDerivAt (fun r ↦ Φ_in (zContact z₀, r)) _ (tBar z₀ - tBar z₀) from
            (sub_self (tBar z₀)).symm ▸ (hΦ_d (zContact z₀) hU.1).1).comp_sub_const (tBar z₀) _
      exact (hd.hasDerivWithinAt (s := Iic (tBar z₀))).congr (fun _ hr ↦ ite_eq_left hr)
        (by simp [flow])
    · have hd : HasDerivAt (fun r ↦ Φ_out (zContact z₀, r - tBar z₀))
          (diskExtremalField F₀ F₁ F₂ (zContact z₀)
            (diskOutgoingControl F₀ F₁ F₂ (zContact z₀))) (tBar z₀) := by
        simpa only [sub_self] using
          (show HasDerivAt (fun r ↦ Φ_out (zContact z₀, r)) _ (tBar z₀ - tBar z₀) from
            (sub_self (tBar z₀)).symm ▸ (hΦ_d (zContact z₀) hU.1).2).comp_sub_const (tBar z₀) _
      refine (hd.hasDerivWithinAt (s := Ici (tBar z₀))).congr (fun r hr ↦ ?_)
        (by simp [flow, (hΦ0 _ hU.1).1, (hΦ0 _ hU.1).2])
      rcases eq_or_lt_of_le hr with rfl | hlt
      · simp [flow, (hΦ0 _ hU.1).1, (hΦ0 _ hU.1).2]
      · exact ite_eq_right (not_le.mpr hlt)
  · intro z₀ hz₀
    obtain ⟨δ, hδpos, hδ⟩ := hSu_after z₀ hz₀
    exact ⟨δ, hδpos, fun t ht ↦ by
      rw [show flow t z₀ = _ from ite_eq_right (not_le.mpr ht.1)]; exact hδ t ht⟩

end Stratification

end PaperLib.Optimization.Control

end
