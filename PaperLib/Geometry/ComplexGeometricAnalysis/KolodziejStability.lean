/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPositivity

import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.Riemannian.Poincare

/-!
# Błocki's $L^2$ Stability Inequality for Smooth Kähler Potentials

This module proves Błocki's (2003) (under standard Lean axioms) $L^2$ stability inequality on a
compact connected
Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`: for smooth Kähler potentials
`φ₁, φ₂` bounded by `M₀`, the $L^2$-variance of `w = φ₁ - φ₂` is controlled by
`C(M₀) * max I (I ^ (1 / 2^(n - 1)))`, where `I = ∫ w dμ₂ - ∫ w dμ₁ ≥ 0`.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 3: Błocki's $L^2$ stability inequality -/

section BlockiStability

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a compact complex manifold, every exact top-degree smooth form has integral zero. -/
private theorem integralTopForm_eq_zero_of_mem_exactForms [CompactSpace M] [T2Space M]
    {m : ℕ} (hm : 0 < m) (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
    {α : SmoothForm 𝓘(ℝ, E) M ℝ m} (hα : α ∈ exactForms 𝓘(ℝ, E) M m) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    integralTopForm o α.1 = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [exactForms_succ, LinearMap.mem_range] at hα
  obtain ⟨β, rfl⟩ := hα
  rw [mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o (β.isSmoothForm.of_le (by simp))
    isClosed_closure.isCompact

/-- The Dirichlet-type energy pairing `∫_M (du ∧ realHalfDC E v) ∧ Θ`. -/
private def energyPairing {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (n - 1)))
    (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
    (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 2 + 2 * (n - 1) = 2 * n)
      (SmoothForm.wedge (dWedgeRealHalfDC u v) Θ)).1

/-- Integration by parts: `energyPairing hn hn0 Θ u v = -∫_M u (i ∂ ∂bar v) ∧ Θ` for closed `Θ`. -/
private theorem energyPairing_eq_neg_integralTopForm [CompactSpace M] [T2Space M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (n - 1))} (hΘ : Θ.IsClosed)
    (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    energyPairing hn hn0 Θ u v =
      -integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 1) = 2 * n)
          (SmoothForm.wedge (SmoothForm.funSMulₗ u (realIDelDelBar E v)) Θ)).1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * (n - 1) = 2 * n)
  let A := SmoothForm.wedge (dWedgeRealHalfDC u v) Θ
  let B := SmoothForm.wedge (SmoothForm.funSMulₗ u (realIDelDelBar E v)) Θ
  have hex : A + B ∈ exactForms 𝓘(ℝ, E) M (2 + 2 * (n - 1)) := by
    dsimp only [A, B]
    rw [dWedgeRealHalfDC_def, ← LinearMap.map_add₂, ← funSMul_realHalfDC_mextDeriv u v]
    exact SmoothForm.wedge_mem_exactForms_of_left_mem
      (by rw [exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩)
      ((mem_closedForms 𝓘(ℝ, E) Θ).mpr (Θ.isClosed_def.mp hΘ))
  have hint0 : integralTopForm o (L (A + B)).1 = 0 :=
    integralTopForm_eq_zero_of_mem_exactForms (by omega) o (cast_mem_exactForms _ hex)
  have hsum : integralTopForm o (L A).1 + integralTopForm o (L B).1 = 0 := by
    rw [← integralTopForm_add_of_compactSpace o ((L A).isSmoothForm.of_le bot_le)
      ((L B).isSmoothForm.of_le bot_le), ← Submodule.coe_add, ← map_add, hint0]
  change integralTopForm o (L A).1 = -integralTopForm o (L B).1
  linarith

/-- Symmetry of `energyPairing` when `Θ = wedgeProd τ` with closed `J`-invariant `2`-forms `τ`. -/
private theorem energyPairing_symm [CompactSpace M] [T2Space M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {τ : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M}
    (hclosed : ∀ i, (τ i).IsClosed)
    (hinv : ∀ i, (τ i).Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ) u v =
      energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ) v u := by
  have hΘ_closed := SmoothTwoForm.wedgeProd_isClosed hclosed
  have hΘ_type := SmoothTwoForm.wedgeProd_isOfType hinv
  rw [energyPairing_eq_neg_integralTopForm hn hn0 hΘ_closed u v,
    energyPairing_eq_neg_integralTopForm hn hn0 hΘ_closed v u]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact integralTopForm_funSMul_realIDelDelBar_wedge_eq_succ hn u v hΘ_closed hΘ_type

/-- Nonnegativity of `energyPairing hn hn0 (wedgeProd τ) u u` when each `τ i` is nonnegative. -/
private theorem energyPairing_self_nonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {τ : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M} (hτ : ∀ i, (τ i).IsNonneg)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    0 ≤ energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ) u u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcons := SmoothTwoForm.wedgeProd_cons (dWedgeRealHalfDC u u) τ
  have hcast :
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (m + 1 - 1) = 2 * (m + 1))
        (SmoothForm.wedge (dWedgeRealHalfDC u u) (SmoothTwoForm.wedgeProd τ)) =
      SmoothTwoForm.wedgeProd (Fin.cons (dWedgeRealHalfDC u u) τ) := hcons.symm
  rw [energyPairing, hcast]
  refine integralTopForm_wedgeProd_nonneg hσ hn hn0 _ fun i ↦ ?_
  refine Fin.cases (dWedgeRealHalfDC_self_isNonneg u) (fun j ↦ hτ j) i

/-- Cauchy–Schwarz inequality for `energyPairing` with a closed nonnegative `(n-1,n-1)`-form. -/
private theorem abs_energyPairing_le [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {τ : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M}
    (hclosed : ∀ i, (τ i).IsClosed) (hτ : ∀ i, (τ i).IsNonneg)
    (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    |energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ) u v| ≤
      Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ) u u) *
        Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ) v v) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  set Θ := SmoothTwoForm.wedgeProd τ
  set a := energyPairing hn hn0 Θ u u
  set b := energyPairing hn hn0 Θ u v
  set c := energyPairing hn hn0 Θ v v
  have ha : 0 ≤ a := energyPairing_self_nonneg hσ hn hn0 hτ u
  have hc : 0 ≤ c := energyPairing_self_nonneg hσ hn hn0 hτ v
  have hsym : energyPairing hn hn0 Θ v u = b :=
    (energyPairing_symm hn hn0 hclosed (fun i ↦ (hτ i).1) u v).symm
  -- Quadratic expansion `energyPairing (u + t • v) (u + t • v) = a + 2 t b + t^2 c ≥ 0`.
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t ↦ by
    have hnn := energyPairing_self_nonneg hσ hn hn0 hτ (u + t • v)
    have hadd_smul : dWedgeRealHalfDC (u + t • v) (u + t • v) =
        dWedgeRealHalfDC u u + t • dWedgeRealHalfDC u v +
        t • dWedgeRealHalfDC v u + (t ^ 2) • dWedgeRealHalfDC v v := by
      ext x w
      have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
      rw [hw]
      simp only [Submodule.coe_add, SmoothForm.smul_toRoughForm, Pi.add_apply, Pi.smul_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        dWedgeRealHalfDC_apply]
      have hd (z : TangentSpace 𝓘(ℝ, E) x) :
          mvfderiv 𝓘(ℝ, E) (⇑(u + t • v)) x z =
            mvfderiv 𝓘(ℝ, E) u x z + t * mvfderiv 𝓘(ℝ, E) v x z := by
        have hu := u.contMDiff.mdifferentiable (by simp) x
        have hv := v.contMDiff.mdifferentiable (by simp) x
        change mvfderiv 𝓘(ℝ, E) (⇑u + t • ⇑v) x z = _
        rw [mvfderiv_add hu (hv.const_smul t)]
        change (mvfderiv 𝓘(ℝ, E) u x + mvfderiv 𝓘(ℝ, E) (fun y ↦ t • v y) x) z = _
        rw [mvfderiv_const_smul hv]
        simp only [add_apply, smul_apply]
        rfl
      rw [hd (w 0), hd (w 1), hd (SmoothAlmostComplexStructure.ofComplexManifold E M x (w 0)),
        hd (SmoothAlmostComplexStructure.ofComplexManifold E M x (w 1))]
      ring
    set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 2 + 2 * (n - 1) = 2 * n)
    have hexp : energyPairing hn hn0 Θ (u + t • v) (u + t • v) = a + 2 * t * b + t ^ 2 * c := by
      unfold energyPairing
      rw [hadd_smul, LinearMap.map_add₂, LinearMap.map_add₂, LinearMap.map_add₂,
        LinearMap.map_smul₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
        map_add, map_add, map_add, map_smul, map_smul, map_smul]
      set A1 := L (SmoothForm.wedge (dWedgeRealHalfDC u u) Θ)
      set A2 := L (SmoothForm.wedge (dWedgeRealHalfDC u v) Θ)
      set A3 := L (SmoothForm.wedge (dWedgeRealHalfDC v u) Θ)
      set A4 := L (SmoothForm.wedge (dWedgeRealHalfDC v v) Θ)
      change integralTopForm o (A1 + t • A2 + t • A3 + (t ^ 2) • A4).1 = _
      rw [Submodule.coe_add, integralTopForm_add_of_compactSpace o
          ((A1 + t • A2 + t • A3).isSmoothForm.of_le bot_le)
          (((t ^ 2) • A4).isSmoothForm.of_le bot_le),
        Submodule.coe_add, integralTopForm_add_of_compactSpace o
          ((A1 + t • A2).isSmoothForm.of_le bot_le)
          ((t • A3).isSmoothForm.of_le bot_le),
        Submodule.coe_add, integralTopForm_add_of_compactSpace o
          (A1.isSmoothForm.of_le bot_le)
          ((t • A2).isSmoothForm.of_le bot_le),
        SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm,
        integralTopForm_smul, integralTopForm_smul, integralTopForm_smul]
      change a + t * b + t * energyPairing hn hn0 Θ v u + t ^ 2 * c = _
      rw [hsym]; ring
    linarith
  have hsq : b ^ 2 ≤ a * c := by
    by_cases hc0 : c = 0
    · have hb0 : b = 0 := by
        by_contra hne
        have h1 := hquad (-(a + 1) / (2 * b))
        rw [hc0, mul_zero, add_zero] at h1
        have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
        linarith
      rw [hb0, hc0]; norm_num
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have h1 := hquad (-b / c)
      have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
        field_simp [hc0]; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> linarith
  rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

omit [FiniteDimensional ℂ E] in
private theorem wedge_cast_right_apply {k l l' : ℕ} (hl : l = l')
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ l)
    (x : M) (v : Fin (k + l') → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedge α (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hl β)).1 x v =
      (SmoothForm.wedge α β).1 x (v ∘ Fin.cast (by omega : k + l = k + l')) := by
  subst hl; rfl

omit [FiniteDimensional ℂ E] in
private theorem wedge_cast_left_apply {k k' l : ℕ} (hk : k = k')
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ l)
    (x : M) (v : Fin (k' + l) → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedge (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hk α) β).1 x v =
      (SmoothForm.wedge α β).1 x (v ∘ Fin.cast (by omega : k + l = k' + l)) := by
  subst hk; rfl

omit [FiniteDimensional ℂ E] in
/-- Pointwise permutation identity `(dw ∧ i∂∂̄w) ∧ (dᶜψ ∧ Θ) = (dw ∧ dᶜψ) ∧ (i∂∂̄w ∧ Θ)`. -/
private theorem wedge_blocki_swap_apply {m : ℕ}
    (dw dCψ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (ddw : SmoothTwoForm 𝓘(ℝ, E) M)
    (Θ : SmoothForm 𝓘(ℝ, E) M ℝ m) (x : M)
    (v : Fin (2 + 1 + (1 + m)) → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedge (SmoothForm.wedge dw ddw) (SmoothForm.wedge dCψ Θ)).1 x v =
      (SmoothForm.wedge (SmoothForm.wedge dw dCψ) (SmoothForm.wedge ddw Θ)).1 x
        (v ∘ Fin.cast (by omega : 2 + (2 + m) = 2 + 1 + (1 + m))) := by
  have hcomm : SmoothForm.wedge ddw dCψ =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 1 + 2 = 2 + 1)
        (SmoothForm.wedge dCψ ddw) := by
    ext y u
    rw [SmoothForm.cast_apply, SmoothForm.wedge_comm ddw dCψ y u]
    simp only [Even.neg_one_pow (by decide : Even (2 * 1)), one_smul]
  have h3 : SmoothForm.wedge (SmoothForm.wedge dw ddw) dCψ =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 1 + 1 + 2 = 1 + 2 + 1)
        (SmoothForm.wedge (SmoothForm.wedge dw dCψ) ddw) := by
    ext y u
    rw [SmoothForm.cast_apply, SmoothForm.wedge_assoc_apply, SmoothForm.wedge_assoc_apply,
      hcomm, wedge_cast_right_apply]
  have hL : (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge dw ddw) dCψ) Θ).1 x
      (v ∘ Fin.cast (by omega : 1 + 2 + 1 + m = 2 + 1 + (1 + m))) =
      (SmoothForm.wedge (SmoothForm.wedge dw ddw) (SmoothForm.wedge dCψ Θ)).1 x v := by
    rw [SmoothForm.wedge_assoc_apply]; rfl
  have hR : (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge dw dCψ) ddw) Θ).1 x
      (v ∘ Fin.cast (by omega : 1 + 1 + 2 + m = 2 + 1 + (1 + m))) =
      (SmoothForm.wedge (SmoothForm.wedge dw dCψ) (SmoothForm.wedge ddw Θ)).1 x
        (v ∘ Fin.cast (by omega : 2 + (2 + m) = 2 + 1 + (1 + m))) := by
    rw [SmoothForm.wedge_assoc_apply]; rfl
  rw [← hL, ← hR, h3, wedge_cast_left_apply]; rfl

private theorem comp_fin_cast {α : Type*} {a b c : ℕ}
    (v : Fin c → α) (h1 : b = c) (h2 : a = b) :
    (v ∘ Fin.cast h1) ∘ Fin.cast h2 = v ∘ Fin.cast (h2.trans h1) := rfl

private theorem integralTopForm_eq_of_sub_exact [CompactSpace M] [T2Space M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {a b : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)}
    (h : a - b ∈ exactForms 𝓘(ℝ, E) M (2 * n)) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      a.1 =
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      b.1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have h0 := integralTopForm_eq_zero_of_mem_exactForms (by omega) o h
  have hsplit : a.1 = b.1 + (a - b).1 := by rw [Submodule.coe_sub, add_sub_cancel]
  rw [hsplit, integralTopForm_add_of_compactSpace o (b.isSmoothForm.of_le bot_le)
    ((a - b).isSmoothForm.of_le bot_le), h0, add_zero]

/-- Exactness identity for the Błocki step: for closed `Θ` of degree `2 * (n - 2)`,
`∫_M (dw ∧ realHalfDC E w) ∧ (i ∂ ∂bar ψ) ∧ Θ = ∫_M (dw ∧ realHalfDC E ψ) ∧ (i ∂ ∂bar w) ∧ Θ`. -/
private theorem blocki_stokes_step [CompactSpace M] [T2Space M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn2 : 2 ≤ n)
    (w ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (n - 2))} (hΘ : Θ.IsClosed) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + (2 + 2 * (n - 2)) = 2 * n)
          (SmoothForm.wedge (dWedgeRealHalfDC w w)
            (SmoothForm.wedge (realIDelDelBar E ψ) Θ))).1 =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + (2 + 2 * (n - 2)) = 2 * n)
          (SmoothForm.wedge (dWedgeRealHalfDC w ψ)
            (SmoothForm.wedge (realIDelDelBar E w) Θ))).1 := by
  refine integralTopForm_eq_of_sub_exact hn (by omega) ?_
  let dw : SmoothForm 𝓘(ℝ, E) M ℝ 1 := mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction w)
  let dCw : SmoothForm 𝓘(ℝ, E) M ℝ 1 := realHalfDC E w
  let dCψ : SmoothForm 𝓘(ℝ, E) M ℝ 1 := realHalfDC E ψ
  have hddw : mextDerivₗ 𝓘(ℝ, E) 1 dw = 0 := by
    ext x v
    simp only [dw, mextDerivₗ_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    rw [SmoothForm.mextDeriv_mextDeriv (SmoothForm.ofFunction w)]; rfl
  have hd_dCw : mextDerivₗ 𝓘(ℝ, E) 1 dCw = realIDelDelBar E w :=
    Subtype.ext (by rw [mextDerivₗ_apply, coe_realIDelDelBar])
  have hd_dCψ : mextDerivₗ 𝓘(ℝ, E) 1 dCψ = realIDelDelBar E ψ :=
    Subtype.ext (by rw [mextDerivₗ_apply, coe_realIDelDelBar])
  have hd_dW : mextDerivₗ 𝓘(ℝ, E) 2 (dWedgeRealHalfDC w w) =
      -(SmoothForm.wedge dw (realIDelDelBar E w)) := by
    rw [dWedgeRealHalfDC_def, SmoothForm.mextDerivₗ_wedge dw dCw, hddw, hd_dCw,
      map_zero, LinearMap.zero_apply, map_zero, zero_add]
    ext x v; simp
  have hd_tail : mextDerivₗ 𝓘(ℝ, E) (1 + 2 * (n - 2)) (SmoothForm.wedge dCψ Θ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (n - 2) = 1 + 2 * (n - 2) + 1)
        (SmoothForm.wedge (realIDelDelBar E ψ) Θ) := by
    have hΘ0 : mextDerivₗ 𝓘(ℝ, E) (2 * (n - 2)) Θ = 0 :=
      Subtype.ext (by rw [mextDerivₗ_apply]; exact Θ.isClosed_def.mp hΘ)
    rw [SmoothForm.mextDerivₗ_wedge dCψ Θ, hd_dCψ, hΘ0, map_zero, map_zero, smul_zero, add_zero]
  let α : SmoothForm 𝓘(ℝ, E) M ℝ (2 + (1 + 2 * (n - 2))) :=
    SmoothForm.wedge (dWedgeRealHalfDC w w) (SmoothForm.wedge dCψ Θ)
  have hex : mextDerivₗ 𝓘(ℝ, E) _ α ∈ exactForms 𝓘(ℝ, E) M _ := by
    rw [exactForms_succ, LinearMap.mem_range]; exact ⟨α, rfl⟩
  have hdα_eq :
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + (1 + 2 * (n - 2)) + 1 = 2 * n) (mextDerivₗ 𝓘(ℝ, E) _ α) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + (2 + 2 * (n - 2)) = 2 * n)
        (SmoothForm.wedge (dWedgeRealHalfDC w w) (SmoothForm.wedge (realIDelDelBar E ψ) Θ)) -
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + (2 + 2 * (n - 2)) = 2 * n)
        (SmoothForm.wedge (dWedgeRealHalfDC w ψ) (SmoothForm.wedge (realIDelDelBar E w) Θ)) := by
    ext x v
    rw [SmoothForm.cast_apply,
      SmoothForm.mextDerivₗ_wedge (dWedgeRealHalfDC w w) (SmoothForm.wedge dCψ Θ),
      hd_dW, hd_tail]
    simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      Even.neg_one_pow (by decide : Even 2), one_smul, SmoothForm.cast_apply,
      map_neg, LinearMap.neg_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
      ContinuousAlternatingMap.neg_apply, wedge_cast_right_apply]
    rw [wedge_blocki_swap_apply dw dCψ (realIDelDelBar E w) Θ x]
    have hdwψ : SmoothForm.wedge dw dCψ = dWedgeRealHalfDC w ψ := (dWedgeRealHalfDC_def w ψ).symm
    simp only [comp_fin_cast]
    rw [hdwψ]
    ring
  rw [← hdα_eq]
  exact cast_mem_exactForms (by omega : 2 + (1 + 2 * (n - 2)) + 1 = 2 * n) hex

/-- Recurrence multiplier for Błocki's iteration `E (k + 1) ≤ E k + B * √(E k)`. -/
private def blockiCoeff (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => blockiCoeff B k + B * Real.sqrt (blockiCoeff B k)

private theorem blockiCoeff_nonneg {B : ℝ} (hB : 0 ≤ B) : ∀ k, 0 ≤ blockiCoeff B k
  | 0 => zero_le_one
  | k + 1 => add_nonneg (blockiCoeff_nonneg hB k) (mul_nonneg hB (Real.sqrt_nonneg _))

/-- Elementary recurrence lemma for Błocki's iteration `E (k + 1) ≤ E k + B * √(E k)`. -/
private theorem blocki_recurrence {E : ℕ → ℝ} {a B : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hE0 : E 0 ≤ a)
    (hstep : ∀ k, E (k + 1) ≤ E k + B * Real.sqrt (E k)) :
    ∀ k, E k ≤ blockiCoeff B k * max a (a ^ (1 / (2 : ℝ) ^ k)) := by
  intro k
  induction k with
  | zero =>
    rw [blockiCoeff, one_mul]
    exact hE0.trans (le_max_left _ _)
  | succ k ih =>
    set C := blockiCoeff B k
    have hC : 0 ≤ C := blockiCoeff_nonneg hB k
    set Mk := max a (a ^ (1 / (2 : ℝ) ^ k))
    set Mk1 := max a (a ^ (1 / (2 : ℝ) ^ (k + 1)))
    have hMk_le : Mk ≤ Mk1 := by
      refine max_le (le_max_left _ _) ?_
      by_cases ha1 : 1 ≤ a
      · have hle1 : a ^ (1 / (2 : ℝ) ^ k) ≤ a := by
          calc a ^ (1 / (2 : ℝ) ^ k) ≤ a ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le ha1
                  (div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity))
            _ = a := Real.rpow_one a
        exact hle1.trans (le_max_left _ _)
      · have hle_exp : 1 / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ k :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))
        exact (Real.rpow_le_rpow_of_exponent_ge' ha (le_of_not_ge ha1)
          (by positivity) hle_exp).trans (le_max_right _ _)
    have hsqrt_le : Real.sqrt Mk ≤ Mk1 := by
      rw [Real.sqrt_eq_rpow]
      by_cases ha1 : 1 ≤ a
      · have hMk_eq : Mk = a := max_eq_left <| by
          calc a ^ (1 / (2 : ℝ) ^ k) ≤ a ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le ha1
                  (div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity))
            _ = a := Real.rpow_one a
        rw [hMk_eq]
        calc a ^ (1 / 2 : ℝ) ≤ a ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
          _ = a := Real.rpow_one a
          _ ≤ Mk1 := le_max_left _ _
      · have ha_lt1 : a ≤ 1 := le_of_not_ge ha1
        have hMk_eq : Mk = a ^ (1 / (2 : ℝ) ^ k) := max_eq_right <| by
          calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
            _ ≤ a ^ (1 / (2 : ℝ) ^ k) :=
                Real.rpow_le_rpow_of_exponent_ge' ha ha_lt1 (by positivity)
                  (div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity))
        rw [hMk_eq, ← Real.rpow_mul ha]
        have hexp : 1 / (2 : ℝ) ^ k * (1 / 2) = 1 / (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; field_simp
        rw [hexp]
        exact le_max_right _ _
    have hsqrt_Ek : Real.sqrt (E k) ≤ Real.sqrt C * Mk1 := by
      calc Real.sqrt (E k) ≤ Real.sqrt (C * Mk) := Real.sqrt_le_sqrt ih
        _ = Real.sqrt C * Real.sqrt Mk := Real.sqrt_mul hC Mk
        _ ≤ Real.sqrt C * Mk1 := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
    calc E (k + 1) ≤ E k + B * Real.sqrt (E k) := hstep k
      _ ≤ C * Mk + B * (Real.sqrt C * Mk1) :=
          add_le_add ih (mul_le_mul_of_nonneg_left hsqrt_Ek hB)
      _ ≤ C * Mk1 + B * (Real.sqrt C * Mk1) :=
          add_le_add (mul_le_mul_of_nonneg_left hMk_le hC) le_rfl
      _ = blockiCoeff B (k + 1) * Mk1 := by rw [blockiCoeff]; ring

/-- Exact cohomology mass identity: if `ωSum = 2 • σ + i ∂ ∂bar g`, then
`∫_M σ^a ∧ ωSum^b = 2^b * ∫_M σ^n`. -/
private theorem integralTopForm_wedgeProd_two_smul_add_ddbar [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_closed : σ.IsClosed)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (a b : ℕ) (hab : a + b = n) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothTwoForm.wedgeProd (fun i : Fin n ↦
          if i.val < a then σ else (2 : ℝ) • σ + realIDelDelBar E g)).1 =
      (2 : ℝ) ^ b *
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (σ.wedgePow n).1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  induction b generalizing a with
  | zero =>
    have ha : a = n := by omega
    subst a
    have hfn : (fun i : Fin n ↦ if i.val < n then σ else (2 : ℝ) • σ + realIDelDelBar E g) =
        fun _ ↦ σ := funext fun i ↦ by simp [i.isLt]
    rw [hfn, SmoothTwoForm.wedgeProd_const, pow_zero, one_mul]
  | succ b ih =>
    let idx : Fin n := ⟨a, by omega⟩
    let τ : Fin n → SmoothTwoForm 𝓘(ℝ, E) M :=
      fun i ↦ if i.val < a then σ else (2 : ℝ) • σ + realIDelDelBar E g
    have hτ_eq : τ = Function.update τ idx ((2 : ℝ) • σ + realIDelDelBar E g) :=
      (Function.update_eq_self_iff.mpr (by simp [τ, idx])).symm
    have hsplit : SmoothTwoForm.wedgeProd τ =
        (2 : ℝ) • SmoothTwoForm.wedgeProd (Function.update τ idx σ) +
        SmoothTwoForm.wedgeProd (Function.update τ idx (realIDelDelBar E g)) := by
      conv_lhs => rw [hτ_eq]
      rw [SmoothTwoForm.wedgeProd_update_add, SmoothTwoForm.wedgeProd_update_smul]
    -- The `realIDelDelBar E g` term is exact, hence has integral `0`.
    have hex_zero : integralTopForm o
        (SmoothTwoForm.wedgeProd (Function.update τ idx (realIDelDelBar E g))).1 = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      subst hm
      let perm : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 idx
      rw [← SmoothTwoForm.wedgeProd_comp_perm _ perm]
      let rest : Fin m → SmoothTwoForm 𝓘(ℝ, E) M :=
        fun j ↦ (Function.update τ idx (realIDelDelBar E g) ∘ perm) j.succ
      have hcons_eq : Function.update τ idx (realIDelDelBar E g) ∘ perm =
          Fin.cons (realIDelDelBar E g) rest := by
        funext i
        refine Fin.cases ?_ (fun j ↦ rfl) i
        simp [perm]
      rw [hcons_eq, SmoothTwoForm.wedgeProd_cons]
      have hrest_closed : (SmoothTwoForm.wedgeProd rest).IsClosed := by
        refine SmoothTwoForm.wedgeProd_isClosed fun j ↦ ?_
        dsimp only [rest, Function.comp_apply]
        have hne : perm j.succ ≠ idx := by
          intro h
          have h0 : perm 0 = idx := by simp [perm]
          exact (Fin.succ_ne_zero j) (perm.injective (h.trans h0.symm))
        rw [Function.update_of_ne hne]
        dsimp only [τ]
        split_ifs
        · exact hσ_closed
        · exact (hσ_closed.smul 2).add (isClosed_realIDelDelBar g)
      have hmem : SmoothForm.wedge (realIDelDelBar E g) (SmoothTwoForm.wedgeProd rest) ∈
          exactForms 𝓘(ℝ, E) M (2 + 2 * m) :=
        SmoothForm.wedge_mem_exactForms_of_left_mem
          (realIDelDelBar_mem_exactForms g)
          ((mem_closedForms 𝓘(ℝ, E) _).mpr
            ((SmoothTwoForm.wedgeProd rest).isClosed_def.mp hrest_closed))
      exact integralTopForm_eq_zero_of_mem_exactForms (by omega) o (cast_mem_exactForms _ hmem)
    -- And `Function.update τ idx σ` has `a + 1` copies of `σ` and `b` copies of `2σ + dd^c g`.
    have hupd_eq : Function.update τ idx σ =
        fun i : Fin n ↦ if i.val < a + 1 then σ else (2 : ℝ) • σ + realIDelDelBar E g := by
      funext i
      by_cases h : i = idx
      · subst h; simp [idx]
      · rw [Function.update_of_ne h]
        have hne : i.val ≠ a := fun heq ↦ h (Fin.ext heq)
        dsimp only [τ]
        have hiff : i.val < a ↔ i.val < a + 1 := by omega
        simp only [hiff]
    rw [hsplit, Submodule.coe_add,
      integralTopForm_add_of_compactSpace o
        (((2 : ℝ) • SmoothTwoForm.wedgeProd (Function.update τ idx σ)).isSmoothForm.of_le bot_le)
        ((SmoothTwoForm.wedgeProd (Function.update τ idx (realIDelDelBar E g))).isSmoothForm.of_le
          bot_le),
      hex_zero, add_zero, SmoothForm.smul_toRoughForm, integralTopForm_smul, hupd_eq,
      ih (a + 1) (by omega), pow_succ']
    ring

/-- Pointwise bound `∫_M f • Ω ≤ C * ∫_M Ω` when `f ≤ C` and `Ω` is a wedge of nonnegative forms. -/
private theorem integralTopForm_funSMul_wedgeProd_le [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (τ : Fin n → SmoothTwoForm 𝓘(ℝ, E) M) (hτ : ∀ i, (τ i).IsNonneg)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {C : ℝ} (hC : ∀ x, f x ≤ C) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (fun x ↦ f x • (SmoothTwoForm.wedgeProd τ).1 x) ≤
      C * integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothTwoForm.wedgeProd τ).1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : NeZero (2 * n) := ⟨by omega⟩
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let Ω := SmoothTwoForm.wedgeProd τ
  let φ₁ : RoughForm 𝓘(ℝ, E) M ℝ (2 * n) := fun x ↦ f x • Ω.1 x
  let φ₂ : RoughForm 𝓘(ℝ, E) M ℝ (2 * n) := fun x ↦ (C - f x) • Ω.1 x
  have hsm1 : IsSmoothForm 𝓘(ℝ, E) 0 φ₁ :=
    (Ω.isSmoothForm.of_le bot_le).fun_smul (f.contMDiff.of_le bot_le)
  have hsm2 : IsSmoothForm 𝓘(ℝ, E) 0 φ₂ :=
    (Ω.isSmoothForm.of_le bot_le).fun_smul
      ((contMDiff_const.sub f.contMDiff).of_le bot_le)
  have hnn : 0 ≤ integralTopForm o φ₂ :=
    integralTopForm_nonneg o fun x c hc ↦ by
      simp only [φ₂, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (sub_nonneg.mpr (hC x))
        (wedgeProd_apply_nonneg_of_isNonneg hσ hn τ hτ x c hc)
  have hadd : φ₁ + φ₂ = C • Ω.1 := by
    funext x; ext v
    simp only [φ₁, φ₂, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have hsum := integralTopForm_add_of_compactSpace o hsm1 hsm2
  rw [hadd, integralTopForm_smul] at hsum
  linarith

/-- Base inequality for Błocki's recurrence: expanding `(ω₁ + ω₂)^{n-1}` into `2^{n-1}` mixed
monomials bounds `Q((ω₁ + ω₂)^{n-1}; w, w) ≤ 2^{n-1} * ∑_{j=0}^{n-1} Q(ω₁^j ∧ ω₂^{n-1-j}; w, w)`. -/
private theorem blocki_energy_zero_le {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) [CompactSpace M]
    {ω₁ ω₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hω₁ : ω₁.IsNonneg) (hω₂ : ω₂.IsNonneg)
    (wS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    let τMixed (j : ℕ) : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
      fun i ↦ if i.val < j then ω₁ else ω₂
    energyPairing hn hn0 (SmoothTwoForm.wedgeProd (fun _ : Fin (n - 1) ↦ ω₁ + ω₂)) wS wS ≤
      (2 : ℝ) ^ (n - 1) *
        ∑ j : Fin n, energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τMixed j.val)) wS wS := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let τMixed (j : ℕ) : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
    fun i ↦ if i.val < j then ω₁ else ω₂
  have hτMixed_nn (j : ℕ) : ∀ i, (τMixed j i).IsNonneg := fun i ↦ by
    dsimp [τMixed]; split_ifs
    · exact hω₁
    · exact hω₂
  set S_tot : ℝ := ∑ j : Fin n, energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τMixed j.val)) wS wS
  have hexpand : ∀ (r : ℕ) (hr : r ≤ n - 1) (η : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M),
      (∀ i : Fin (n - 1), i.val < r → η i = ω₁ + ω₂) →
      (∀ i : Fin (n - 1), r ≤ i.val → η i = ω₁ ∨ η i = ω₂) →
      energyPairing hn hn0 (SmoothTwoForm.wedgeProd η) wS wS ≤ (2 : ℝ) ^ r * S_tot := by
    intro r
    induction r with
    | zero =>
      intro _ η _ hrest
      classical
      rw [pow_zero, one_mul]
      let S : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ η i = ω₁
      have hScard : S.card < n := by
        have := Finset.card_le_univ S
        rw [Fintype.card_fin] at this; omega
      let eS : Fin S.card ≃ S := S.equivFin.symm
      let eSc : Fin (n - 1 - S.card) ≃ (Sᶜ : Finset (Fin (n - 1))) :=
        (finCongr (by rw [Finset.card_compl, Fintype.card_fin])).trans
          (Sᶜ : Finset (Fin (n - 1))).equivFin.symm
      let fPerm : Fin (n - 1) → Fin (n - 1) := fun i ↦
        if h : i.val < S.card then (eS ⟨i.val, h⟩).1
        else (eSc ⟨i.val - S.card, by omega⟩).1
      have hf_inj : Function.Injective fPerm := by
        intro i j hij
        dsimp only [fPerm] at hij
        split_ifs at hij with hi hj hj
        · have := eS.injective (Subtype.ext hij)
          exact Fin.ext (by simpa using congrArg Fin.val this)
        · exfalso
          have h1 := (eS ⟨i.val, hi⟩).2
          have h2 := Finset.mem_compl.mp (eSc ⟨j.val - S.card, by omega⟩).2
          exact h2 (hij ▸ h1)
        · exfalso
          have h1 := (eS ⟨j.val, hj⟩).2
          have h2 := Finset.mem_compl.mp (eSc ⟨i.val - S.card, by omega⟩).2
          exact h2 (hij.symm ▸ h1)
        · have := eSc.injective (Subtype.ext hij)
          have hval := congrArg Fin.val this
          dsimp at hval
          exact Fin.ext (by omega)
      let perm := Equiv.ofBijective fPerm (Finite.injective_iff_bijective.mp hf_inj)
      have hcomp : η ∘ perm = τMixed S.card := by
        funext i
        change η (fPerm i) = τMixed S.card i
        dsimp only [fPerm, τMixed]
        split_ifs with h
        · exact (Finset.mem_filter.mp (eS ⟨i.val, h⟩).2).2
        · have hnot : η (eSc ⟨i.val - S.card, by omega⟩).1 ≠ ω₁ := fun heq ↦
            Finset.mem_compl.mp (eSc ⟨i.val - S.card, by omega⟩).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          exact (hrest _ (Nat.zero_le _)).resolve_left hnot
      have heq_wp : SmoothTwoForm.wedgeProd η = SmoothTwoForm.wedgeProd (τMixed S.card) := by
        rw [← hcomp, SmoothTwoForm.wedgeProd_comp_perm]
      rw [heq_wp]
      exact Finset.single_le_sum
        (fun (j : Fin n) _ ↦ energyPairing_self_nonneg hσ hn hn0 (hτMixed_nn j.val) wS)
        (Finset.mem_univ (⟨S.card, hScard⟩ : Fin n))
    | succ r ih =>
      intro hr η hhead hrest
      let idx : Fin (n - 1) := ⟨r, hr⟩
      have hupd : η = Function.update η idx (ω₁ + ω₂) :=
        (Function.update_eq_self_iff.mpr (hhead idx (Nat.lt_succ_self r)).symm).symm
      have hwp : SmoothTwoForm.wedgeProd η =
          SmoothTwoForm.wedgeProd (Function.update η idx ω₁) +
          SmoothTwoForm.wedgeProd (Function.update η idx ω₂) := by
        conv_lhs => rw [hupd]
        exact SmoothTwoForm.wedgeProd_update_add η idx ω₁ ω₂
      have hsum_e : energyPairing hn hn0 (SmoothTwoForm.wedgeProd η) wS wS =
          energyPairing hn hn0 (SmoothTwoForm.wedgeProd (Function.update η idx ω₁)) wS wS +
          energyPairing hn hn0 (SmoothTwoForm.wedgeProd (Function.update η idx ω₂)) wS wS := by
        unfold energyPairing
        rw [hwp, map_add, map_add, Submodule.coe_add]
        exact integralTopForm_add_of_compactSpace o
          ((LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) _ _).isSmoothForm.of_le bot_le)
          ((LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) _ _).isSmoothForm.of_le bot_le)
      have h1 := ih (Nat.le_of_succ_le hr) (Function.update η idx ω₁)
        (fun i hi ↦ by
          have hne : i ≠ idx := fun h ↦ by
            have := congrArg Fin.val h; dsimp [idx] at this; omega
          rw [Function.update_of_ne hne]; exact hhead i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ by
          by_cases h : i = idx
          · subst h; left; simp
          · rw [Function.update_of_ne h]
            have : r + 1 ≤ i.val := by
              have hne : i.val ≠ r := fun heq ↦ h (Fin.ext heq)
              omega
            exact hrest i this)
      have h2 := ih (Nat.le_of_succ_le hr) (Function.update η idx ω₂)
        (fun i hi ↦ by
          have hne : i ≠ idx := fun h ↦ by
            have := congrArg Fin.val h; dsimp [idx] at this; omega
          rw [Function.update_of_ne hne]; exact hhead i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ by
          by_cases h : i = idx
          · subst h; right; simp
          · rw [Function.update_of_ne h]
            have : r + 1 ≤ i.val := by
              have hne : i.val ≠ r := fun heq ↦ h (Fin.ext heq)
              omega
            exact hrest i this)
      rw [hsum_e, pow_succ']
      linarith
  exact hexpand (n - 1) le_rfl (fun _ ↦ ω₁ + ω₂) (fun _ _ ↦ rfl)
    (fun i hi ↦ absurd i.isLt (not_lt.mpr hi))

/-- Algebraic Stokes identity for the Błocki step: for `2•σ - ωS = i∂∂̄ψS`, `ω₁ - ω₂ = i∂∂̄wS`,
and closed `Θ` of degree `2 * (n - 2)`,
`2 * Q(σ ∧ Θ; wS, wS) - Q(ωS ∧ Θ; wS, wS) = Q(ω₁ ∧ Θ; wS, ψS) - Q(ω₂ ∧ Θ; wS, ψS)`. -/
private theorem blocki_step_integral_identity [CompactSpace M] [T2Space M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn2 : 2 ≤ n)
    {σ ω₁ ω₂ ωS : SmoothTwoForm 𝓘(ℝ, E) M}
    {wS ψS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (h2σ_sub : (2 : ℝ) • σ - ωS = realIDelDelBar E ψS)
    (hω₁_dd : ω₁ - ω₂ = realIDelDelBar E wS)
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (n - 2))} (hΘ : Θ.IsClosed) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    let I (α β : SmoothTwoForm 𝓘(ℝ, E) M) : ℝ :=
      integralTopForm o (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + (2 + 2 * (n - 2)) = 2 * n)
        (SmoothForm.wedge α (SmoothForm.wedge β Θ))).1
    2 * I (dWedgeRealHalfDC wS wS) σ - I (dWedgeRealHalfDC wS wS) ωS =
      I (dWedgeRealHalfDC wS ψS) ω₁ - I (dWedgeRealHalfDC wS ψS) ω₂ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  dsimp only
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + (2 + 2 * (n - 2)) = 2 * n)
  have hst := blocki_stokes_step hn hn2 wS ψS hΘ
  rw [← h2σ_sub, ← hω₁_dd] at hst
  have hint_sub (A B : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
      integralTopForm o (A - B).1 = integralTopForm o A.1 - integralTopForm o B.1 := by
    have h := integralTopForm_add_of_compactSpace o
      (B.isSmoothForm.of_le bot_le) ((A - B).isSmoothForm.of_le bot_le)
    rw [← Submodule.coe_add, add_sub_cancel] at h; linarith
  have hsub (α β γ : SmoothTwoForm 𝓘(ℝ, E) M) :
      integralTopForm o (L (SmoothForm.wedge α (SmoothForm.wedge (β - γ) Θ))).1 =
        integralTopForm o (L (SmoothForm.wedge α (SmoothForm.wedge β Θ))).1 -
        integralTopForm o (L (SmoothForm.wedge α (SmoothForm.wedge γ Θ))).1 := by
    have heq : L (SmoothForm.wedge α (SmoothForm.wedge (β - γ) Θ)) =
        L (SmoothForm.wedge α (SmoothForm.wedge β Θ)) -
        L (SmoothForm.wedge α (SmoothForm.wedge γ Θ)) := by
      rw [LinearMap.map_sub₂, map_sub, map_sub]
    rw [heq, hint_sub]
  have hsm :
      integralTopForm o (L (SmoothForm.wedge (dWedgeRealHalfDC wS wS)
          (SmoothForm.wedge ((2 : ℝ) • σ) Θ))).1 =
        2 * integralTopForm o (L (SmoothForm.wedge (dWedgeRealHalfDC wS wS)
          (SmoothForm.wedge σ Θ))).1 := by
    have heq : L (SmoothForm.wedge (dWedgeRealHalfDC wS wS) (SmoothForm.wedge ((2 : ℝ) • σ) Θ)) =
        (2 : ℝ) • L (SmoothForm.wedge (dWedgeRealHalfDC wS wS) (SmoothForm.wedge σ Θ)) := by
      rw [LinearMap.map_smul₂, map_smul, map_smul]
    rw [heq, SmoothForm.smul_toRoughForm, integralTopForm_smul]
  change integralTopForm o (L (SmoothForm.wedge (dWedgeRealHalfDC wS wS)
      (SmoothForm.wedge ((2 : ℝ) • σ - ωS) Θ))).1 =
    integralTopForm o (L (SmoothForm.wedge (dWedgeRealHalfDC wS ψS)
      (SmoothForm.wedge (ω₁ - ω₂) Θ))).1 at hst
  rw [hsub (dWedgeRealHalfDC wS wS) ((2 : ℝ) • σ) ωS,
    hsub (dWedgeRealHalfDC wS ψS) ω₁ ω₂, hsm] at hst
  exact hst

omit [FiniteDimensional ℂ E] in
private theorem wedgeProd_cons_cast {n : ℕ} (hn : 0 < n)
    (η : SmoothTwoForm 𝓘(ℝ, E) M) (τ : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M) :
    SmoothTwoForm.wedgeProd
        (Fin.cons (α := fun _ ↦ SmoothTwoForm 𝓘(ℝ, E) M) η τ ∘
          finCongr (by omega : n = (n - 1) + 1)) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (n - 1) = 2 * n) (SmoothForm.wedge η (SmoothTwoForm.wedgeProd τ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← SmoothTwoForm.wedgeProd_cons η τ]
  ext x v; simp

omit [FiniteDimensional ℂ E] in
private theorem wedgeProd_cons_ite_left {n m k : ℕ} (hnm : n = m + 1)
    (α β : SmoothTwoForm 𝓘(ℝ, E) M) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * n)
        (SmoothForm.wedge α (SmoothTwoForm.wedgeProd
          (fun i : Fin m ↦ if i.val < k then α else β))) =
      SmoothTwoForm.wedgeProd (fun i : Fin n ↦ if i.val < k + 1 then α else β) := by
  subst hnm
  rw [← SmoothTwoForm.wedgeProd_cons α (fun i : Fin m ↦ if i.val < k then α else β)]
  congr 1; funext i
  refine Fin.cases (by simp) (fun j ↦ ?_) i
  simp only [Fin.cons_succ, Fin.val_succ, Nat.succ_lt_succ_iff]

omit [FiniteDimensional ℂ E] in
private theorem wedgeProd_cons_ite_right {n m k : ℕ} (hnm : n = m + 1) (hk : k ≤ m)
    (α β : SmoothTwoForm 𝓘(ℝ, E) M) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * n)
        (SmoothForm.wedge β (SmoothTwoForm.wedgeProd
          (fun i : Fin m ↦ if i.val < k then α else β))) =
      SmoothTwoForm.wedgeProd (fun i : Fin n ↦ if i.val < k then α else β) := by
  subst hnm
  rw [← SmoothTwoForm.wedgeProd_cons β (fun i : Fin m ↦ if i.val < k then α else β)]
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap (0 : Fin (m + 1)) ⟨k, by omega⟩
  rw [← SmoothTwoForm.wedgeProd_comp_perm _ e]
  congr 1; funext i
  dsimp only [Function.comp_apply, e]
  by_cases hk0 : k = 0
  · subst hk0
    have he0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
    rw [he0, Equiv.swap_self, Equiv.refl_apply]
    refine Fin.cases (by simp) (fun j ↦ by simp) i
  · by_cases hi0 : i = 0
    · subst hi0
      rw [Equiv.swap_apply_left]
      have hsucc : (⟨k, by omega⟩ : Fin (m + 1)) = (⟨k - 1, by omega⟩ : Fin m).succ :=
        Fin.ext (by simp; omega)
      rw [hsucc, Fin.cons_succ]
      simp only [Fin.val_zero, Nat.pos_of_ne_zero hk0, ↓reduceIte, show k - 1 < k by omega]
    · by_cases hik : i = ⟨k, by omega⟩
      · subst hik
        rw [Equiv.swap_apply_right, Fin.cons_zero]
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hik]
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        rw [Fin.cons_succ]
        have hjk : j.val ≠ k - 1 := fun h ↦ hik (Fin.ext (by simp; omega))
        by_cases hj : j.val < k
        · have hj1 : j.val + 1 < k := by omega
          simp [hj, hj1]
        · have hj1 : ¬(j.val + 1 < k) := by omega
          simp [hj, hj1]

/-- Uniform bound `Q(σ^k ∧ (ω₁ + ω₂)^{n-1-k}; ψ, ψ) ≤ B²` for `ψ = -(φ₁ + φ₂)`. -/
private theorem blocki_psi_energy_le [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials)
    (hbd₁ : ∀ x, |φ₁ x| ≤ M₀) (hbd₂ : ∀ x, |φ₂ x| ≤ M₀)
    {k : ℕ} (hk : k + 1 ≤ n - 1) :
    let ωS := σ.perturbedForm φ₁ + σ.perturbedForm φ₂
    let τE : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M := fun i ↦ if i.val < k then σ else ωS
    let ψS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := -(φ₁ + φ₂)
    let V : ℝ := (hσ.kahlerVolMeasure Set.univ).toReal
    energyPairing hn hn0 (SmoothTwoForm.wedgeProd τE) ψS ψS ≤
      8 * (2 : ℝ) ^ n * M₀ * (n.factorial : ℝ) * V := by
  intro ωS τE ψS V
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hσ_mass : integralTopForm o (σ.wedgePow n).1 = (n.factorial : ℝ) * V := by
    have h1 := hσ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0
      (f := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [one_smul, integral_const, Measure.real, smul_eq_mul, mul_one] at h1
    have hvol : (σ.volumeForm n).1 = ((n.factorial : ℝ)⁻¹) • (σ.wedgePow n).1 := by
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.wedgePow_apply]
    rw [hvol, integralTopForm_smul] at h1
    have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have : (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * integralTopForm o (σ.wedgePow n).1) =
        integralTopForm o (σ.wedgePow n).1 := by field_simp [hfac]
    rw [← this, ← h1]
  let hω₁ := hσ.isKahler_perturbedForm_of_mem hφ₁
  let hω₂ := hσ.isKahler_perturbedForm_of_mem hφ₂
  have hω_dd : ωS = (2 : ℝ) • σ + realIDelDelBar E (φ₁ + φ₂) := by
    simp only [ωS, SmoothTwoForm.perturbedForm_def, map_add, two_smul]; abel
  have hneg_dd : -realIDelDelBar E ψS = ωS - (2 : ℝ) • σ := by
    have hψ : realIDelDelBar E ψS = -realIDelDelBar E (φ₁ + φ₂) := map_neg _ _
    rw [hψ, hω_dd]; abel
  have hω_nn : ωS.IsNonneg := hω₁.isNonneg.add hω₂.isNonneg
  have hω_closed : ωS.IsClosed := hω₁.isClosed.add hω₂.isClosed
  have hτE_closed : ∀ i, (τE i).IsClosed := fun i ↦ by
    dsimp [τE]; split_ifs
    · exact hσ.isClosed
    · exact hω_closed
  rw [energyPairing_eq_neg_integralTopForm hn hn0 (SmoothTwoForm.wedgeProd_isClosed hτE_closed)
    ψS ψS]
  let τA : Fin n → SmoothTwoForm 𝓘(ℝ, E) M := fun i ↦ if i.val < k then σ else ωS
  let τB : Fin n → SmoothTwoForm 𝓘(ℝ, E) M := fun i ↦ if i.val < k + 1 then σ else ωS
  have hτA_nn : ∀ i, (τA i).IsNonneg := fun i ↦ by
    dsimp [τA]; split_ifs
    · exact hσ.isNonneg
    · exact hω_nn
  have hτB_nn : ∀ i, (τB i).IsNonneg := fun i ↦ by
    dsimp [τB]; split_ifs
    · exact hσ.isNonneg
    · exact hω_nn
  have hcons_A := wedgeProd_cons_ite_right (by omega : n = (n - 1) + 1) (by omega : k ≤ n - 1) σ ωS
  have hcons_B := wedgeProd_cons_ite_left (k := k) (by omega : n = (n - 1) + 1) σ ωS
  have hsplit_ψ :
      -(LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (n - 1) = 2 * n)
        (SmoothForm.wedge (SmoothForm.funSMulₗ ψS (realIDelDelBar E ψS))
          (SmoothTwoForm.wedgeProd τE))).1 =
      (fun x ↦ ψS x • (SmoothTwoForm.wedgeProd τA).1 x) +
      (fun x ↦ ((-2 : ℝ) * ψS x) • (SmoothTwoForm.wedgeProd τB).1 x) := by
    funext x
    have h1 :
        -(LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 1) = 2 * n)
          (SmoothForm.wedge (SmoothForm.funSMulₗ ψS (realIDelDelBar E ψS))
            (SmoothTwoForm.wedgeProd τE))).1 x =
        ψS x • (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 1) = 2 * n)
          (SmoothForm.wedge (ωS - (2 : ℝ) • σ) (SmoothTwoForm.wedgeProd τE))).1 x := by
      ext v
      simp only [SmoothForm.cast_apply, SmoothForm.coe_wedge,
        SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.neg_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        RoughForm.wedge_def, RoughForm.wedgeWith_apply']
      rw [← hneg_dd, ContinuousAlternatingMap.pairedWedge_smul_left]
      simp only [SmoothForm.neg_toRoughForm, Pi.neg_apply]
      rw [← neg_one_smul ℝ ((realIDelDelBar E ψS).1 x),
        ContinuousAlternatingMap.pairedWedge_smul_left]
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring
    rw [Pi.neg_apply, h1, LinearMap.map_sub₂, LinearMap.map_smul₂, map_sub, map_smul,
      hcons_A, hcons_B]
    ext v
    simp only [Submodule.coe_sub, SmoothForm.smul_toRoughForm, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have hneg_int : -integralTopForm o (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 2 + 2 * (n - 1) = 2 * n)
      (SmoothForm.wedge (SmoothForm.funSMulₗ ψS (realIDelDelBar E ψS))
        (SmoothTwoForm.wedgeProd τE))).1 =
    integralTopForm o (-(LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 2 + 2 * (n - 1) = 2 * n)
      (SmoothForm.wedge (SmoothForm.funSMulₗ ψS (realIDelDelBar E ψS))
        (SmoothTwoForm.wedgeProd τE))).1) := by
    conv_rhs => rw [← neg_one_smul ℝ]
    rw [integralTopForm_smul]; ring
  rw [hneg_int, hsplit_ψ]
  let fA : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ψS
  let fB : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := (-2 : ℝ) • ψS
  have hsmA : IsSmoothForm 𝓘(ℝ, E) 0 (fun x ↦ fA x • (SmoothTwoForm.wedgeProd τA).1 x) :=
    ((SmoothTwoForm.wedgeProd τA).isSmoothForm.of_le bot_le).fun_smul
      (fA.contMDiff.of_le bot_le)
  have hsmB : IsSmoothForm 𝓘(ℝ, E) 0 (fun x ↦ fB x • (SmoothTwoForm.wedgeProd τB).1 x) :=
    ((SmoothTwoForm.wedgeProd τB).isSmoothForm.of_le bot_le).fun_smul
      (fB.contMDiff.of_le bot_le)
  change integralTopForm o ((fun x ↦ fA x • (SmoothTwoForm.wedgeProd τA).1 x) +
      (fun x ↦ fB x • (SmoothTwoForm.wedgeProd τB).1 x)) ≤ _
  rw [integralTopForm_add_of_compactSpace o hsmA hsmB]
  have hψ_bd : ∀ x, |ψS x| ≤ 2 * M₀ := fun x ↦ by
    change |-(φ₁ x + φ₂ x)| ≤ 2 * M₀
    rw [abs_neg]
    calc |φ₁ x + φ₂ x| ≤ |φ₁ x| + |φ₂ x| := abs_add_le _ _
      _ ≤ M₀ + M₀ := add_le_add (hbd₁ x) (hbd₂ x)
      _ = 2 * M₀ := by ring
  have hA_le := integralTopForm_funSMul_wedgeProd_le hσ hn hn0 τA hτA_nn fA
    (C := 2 * M₀) (fun x ↦ (le_abs_self (ψS x)).trans (hψ_bd x))
  have hB_le := integralTopForm_funSMul_wedgeProd_le hσ hn hn0 τB hτB_nn fB
    (C := 4 * M₀) (fun x ↦ by
      change (-2 : ℝ) * ψS x ≤ 4 * M₀
      linarith [(neg_le_abs (ψS x)).trans (hψ_bd x)])
  have hmassA : integralTopForm o (SmoothTwoForm.wedgeProd τA).1 =
      (2 : ℝ) ^ (n - k) * ((n.factorial : ℝ) * V) := by
    rw [← hσ_mass]
    simpa [τA, hω_dd] using integralTopForm_wedgeProd_two_smul_add_ddbar
      hσ.isClosed hn hn0 (φ₁ + φ₂) k (n - k) (by omega)
  have hmassB : integralTopForm o (SmoothTwoForm.wedgeProd τB).1 =
      (2 : ℝ) ^ (n - (k + 1)) * ((n.factorial : ℝ) * V) := by
    rw [← hσ_mass]
    simpa [τB, hω_dd] using integralTopForm_wedgeProd_two_smul_add_ddbar
      hσ.isClosed hn hn0 (φ₁ + φ₂) (k + 1) (n - (k + 1)) (by omega)
  have hpowA : (2 : ℝ) ^ (n - k) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le n k)
  have hpowB : (2 : ℝ) ^ (n - (k + 1)) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le n (k + 1))
  have hfacV_nn : 0 ≤ (n.factorial : ℝ) * V := by positivity
  calc integralTopForm o (fun x ↦ fA x • (SmoothTwoForm.wedgeProd τA).1 x) +
        integralTopForm o (fun x ↦ fB x • (SmoothTwoForm.wedgeProd τB).1 x)
      ≤ 2 * M₀ * ((2 : ℝ) ^ (n - k) * ((n.factorial : ℝ) * V)) +
        4 * M₀ * ((2 : ℝ) ^ (n - (k + 1)) * ((n.factorial : ℝ) * V)) := by
          rw [← hmassA, ← hmassB]; exact add_le_add hA_le hB_le
    _ ≤ 2 * M₀ * ((2 : ℝ) ^ n * ((n.factorial : ℝ) * V)) +
        4 * M₀ * ((2 : ℝ) ^ n * ((n.factorial : ℝ) * V)) := by gcongr
    _ = 6 * (2 : ℝ) ^ n * M₀ * (n.factorial : ℝ) * V := by ring
    _ ≤ 8 * (2 : ℝ) ^ n * M₀ * (n.factorial : ℝ) * V := by
        have : 0 ≤ (2 : ℝ) ^ n * M₀ * (n.factorial : ℝ) * V := by positivity
        linarith

/-- Inductive step for Błocki's recurrence: trading one factor of `ω₁ + ω₂` for `σ` increases
`E(k) := Q(σ^k ∧ (ω₁ + ω₂)^{n-1-k}; w, w)` by at most `B * √(E(k))`. -/
private theorem blocki_energy_step [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials)
    (hbd₁ : ∀ x, |φ₁ x| ≤ M₀) (hbd₂ : ∀ x, |φ₂ x| ≤ M₀)
    {k : ℕ} (hk : k + 1 ≤ n - 1) :
    let ωS := σ.perturbedForm φ₁ + σ.perturbedForm φ₂
    let τE (j : ℕ) : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
      fun i ↦ if i.val < j then σ else ωS
    let wS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₁ - φ₂
    let V : ℝ := (hσ.kahlerVolMeasure Set.univ).toReal
    let B : ℝ := Real.sqrt (8 * (2 : ℝ) ^ n * M₀ * (n.factorial : ℝ) * V)
    energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE (k + 1))) wS wS ≤
      energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS +
        B * Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hn2 : 2 ≤ n := by omega
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  set V : ℝ := (hσ.kahlerVolMeasure Set.univ).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  set B : ℝ := Real.sqrt (8 * (2 : ℝ) ^ n * M₀ * (n.factorial : ℝ) * V)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  let hω₁ := hσ.isKahler_perturbedForm_of_mem hφ₁
  let hω₂ := hσ.isKahler_perturbedForm_of_mem hφ₂
  set ω₁ := σ.perturbedForm φ₁
  set ω₂ := σ.perturbedForm φ₂
  set ωS := ω₁ + ω₂
  let wS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₁ - φ₂
  let ψS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := -(φ₁ + φ₂)
  have hω₁_dd : ω₁ - ω₂ = realIDelDelBar E wS := by
    simp only [ω₁, ω₂, wS, SmoothTwoForm.perturbedForm_def, map_sub]; abel
  have h2σ_sub : (2 : ℝ) • σ - ωS = realIDelDelBar E ψS := by
    have hψ : realIDelDelBar E ψS = -realIDelDelBar E (φ₁ + φ₂) := map_neg _ _
    simp only [ωS, ω₁, ω₂, SmoothTwoForm.perturbedForm_def, map_add, two_smul, hψ]; abel
  have hω_nn : ωS.IsNonneg := hω₁.isNonneg.add hω₂.isNonneg
  have hω_closed : ωS.IsClosed := hω₁.isClosed.add hω₂.isClosed
  let τE (j : ℕ) : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
    fun i ↦ if i.val < j then σ else ωS
  let τΘ : Fin (n - 2) → SmoothTwoForm 𝓘(ℝ, E) M :=
    fun i ↦ if i.val < k then σ else ωS
  have hτΘ_closed : ∀ i, (τΘ i).IsClosed := fun i ↦ by
    dsimp [τΘ]; split_ifs
    · exact hσ.isClosed
    · exact hω_closed
  have hτΘ_nn : ∀ i, (τΘ i).IsNonneg := fun i ↦ by
    dsimp [τΘ]; split_ifs
    · exact hσ.isNonneg
    · exact hω_nn
  let Θ := SmoothTwoForm.wedgeProd τΘ
  have hΘ_closed : Θ.IsClosed := SmoothTwoForm.wedgeProd_isClosed hτΘ_closed
  have hτE_succ : SmoothTwoForm.wedgeProd (τE (k + 1)) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (n - 2) = 2 * (n - 1)) (SmoothForm.wedge σ Θ) :=
    (wedgeProd_cons_ite_left (by omega : n - 1 = (n - 2) + 1) σ ωS).symm
  have hτE_curr : SmoothTwoForm.wedgeProd (τE k) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (n - 2) = 2 * (n - 1)) (SmoothForm.wedge ωS Θ) :=
    (wedgeProd_cons_ite_right (by omega : n - 1 = (n - 2) + 1) (by omega) σ ωS).symm
  have hpair_eq (η : SmoothTwoForm 𝓘(ℝ, E) M) (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
      energyPairing hn hn0
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 2) = 2 * (n - 1)) (SmoothForm.wedge η Θ)) u v =
      integralTopForm o (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + (2 + 2 * (n - 2)) = 2 * n)
        (SmoothForm.wedge (dWedgeRealHalfDC u v) (SmoothForm.wedge η Θ))).1 := by
    unfold energyPairing; congr 1; ext x w
    rw [SmoothForm.cast_apply, SmoothForm.cast_apply, wedge_cast_right_apply]
    rfl
  let τ1 : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
    Fin.cons (α := fun _ ↦ SmoothTwoForm 𝓘(ℝ, E) M) ω₁ τΘ ∘
      finCongr (by omega : n - 1 = (n - 2) + 1)
  let τ2 : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
    Fin.cons (α := fun _ ↦ SmoothTwoForm 𝓘(ℝ, E) M) ω₂ τΘ ∘
      finCongr (by omega : n - 1 = (n - 2) + 1)
  have hτ1_closed : ∀ i, (τ1 i).IsClosed := fun i ↦
    Fin.cases (motive := fun j ↦
        (Fin.cons (α := fun _ ↦ SmoothTwoForm 𝓘(ℝ, E) M) ω₁ τΘ j).IsClosed)
      hω₁.isClosed hτΘ_closed _
  have hτ2_closed : ∀ i, (τ2 i).IsClosed := fun i ↦
    Fin.cases (motive := fun j ↦
        (Fin.cons (α := fun _ ↦ SmoothTwoForm 𝓘(ℝ, E) M) ω₂ τΘ j).IsClosed)
      hω₂.isClosed hτΘ_closed _
  have hτ1_nn : ∀ i, (τ1 i).IsNonneg := fun i ↦
    Fin.cases (motive := fun j ↦
        (Fin.cons (α := fun _ ↦ SmoothTwoForm 𝓘(ℝ, E) M) ω₁ τΘ j).IsNonneg)
      hω₁.isNonneg hτΘ_nn _
  have hτ2_nn : ∀ i, (τ2 i).IsNonneg := fun i ↦
    Fin.cases (motive := fun j ↦
        (Fin.cons (α := fun _ ↦ SmoothTwoForm 𝓘(ℝ, E) M) ω₂ τΘ j).IsNonneg)
      hω₂.isNonneg hτΘ_nn _
  have hwp1 : SmoothTwoForm.wedgeProd τ1 =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (n - 2) = 2 * (n - 1)) (SmoothForm.wedge ω₁ Θ) := by
    simpa only [τ1, Θ, Nat.sub_sub] using wedgeProd_cons_cast (n := n - 1) (by omega) ω₁ τΘ
  have hwp2 : SmoothTwoForm.wedgeProd τ2 =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (n - 2) = 2 * (n - 1)) (SmoothForm.wedge ω₂ Θ) := by
    simpa only [τ2, Θ, Nat.sub_sub] using wedgeProd_cons_cast (n := n - 1) (by omega) ω₂ τΘ
  have hstep_id :
      2 * energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE (k + 1))) wS wS -
        energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS =
      energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ1) wS ψS -
        energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ2) wS ψS := by
    rw [hτE_succ, hτE_curr, hwp1, hwp2, hpair_eq σ, hpair_eq ωS, hpair_eq ω₁, hpair_eq ω₂]
    exact blocki_step_integral_identity hn hn2 h2σ_sub hω₁_dd hΘ_closed
  have hsplit_u (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
      energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) u u =
        energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ1) u u +
        energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ2) u u := by
    rw [hτE_curr, hwp1, hwp2]
    unfold energyPairing
    have hadd :
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 2) = 2 * (n - 1)) (SmoothForm.wedge ωS Θ) =
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 2) = 2 * (n - 1)) (SmoothForm.wedge ω₁ Θ) +
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 2) = 2 * (n - 1)) (SmoothForm.wedge ω₂ Θ) := by
      dsimp only [ωS]; rw [LinearMap.map_add₂, map_add]
    rw [hadd, map_add, map_add, Submodule.coe_add]
    exact integralTopForm_add_of_compactSpace o
      ((LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) _ _).isSmoothForm.of_le bot_le)
      ((LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) _ _).isSmoothForm.of_le bot_le)
  have hFk_le : energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) ψS ψS ≤ B ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact blocki_psi_energy_le hσ hn hn0 hM₀ hφ₁ hφ₂ hbd₁ hbd₂ hk
  have hcs1 := abs_energyPairing_le hσ hn hn0 hτ1_closed hτ1_nn wS ψS
  have hcs2 := abs_energyPairing_le hσ hn hn0 hτ2_closed hτ2_nn wS ψS
  have h1w : energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ1) wS wS ≤
      energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS := by
    rw [hsplit_u wS]
    linarith [energyPairing_self_nonneg hσ hn hn0 hτ2_nn wS]
  have h2w : energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ2) wS wS ≤
      energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS := by
    rw [hsplit_u wS]
    linarith [energyPairing_self_nonneg hσ hn hn0 hτ1_nn wS]
  have h1ψ : energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ1) ψS ψS ≤ B ^ 2 :=
    le_trans (by rw [hsplit_u ψS]; linarith [energyPairing_self_nonneg hσ hn hn0 hτ2_nn ψS])
      hFk_le
  have h2ψ : energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ2) ψS ψS ≤ B ^ 2 :=
    le_trans (by rw [hsplit_u ψS]; linarith [energyPairing_self_nonneg hσ hn hn0 hτ1_nn ψS])
      hFk_le
  have hbound1 : |energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ1) wS ψS| ≤
      Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS) * B := by
    calc _ ≤ Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ1) wS wS) *
            Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ1) ψS ψS) := hcs1
      _ ≤ Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS) *
            Real.sqrt (B ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt h1w) (Real.sqrt_le_sqrt h1ψ)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_sq hB_nn]
  have hbound2 : |energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ2) wS ψS| ≤
      Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS) * B := by
    calc _ ≤ Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ2) wS wS) *
            Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ2) ψS ψS) := hcs2
      _ ≤ Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS) *
            Real.sqrt (B ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt h2w) (Real.sqrt_le_sqrt h2ψ)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_sq hB_nn]
  have hdiff_le :
      energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ1) wS ψS -
        energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ2) wS ψS ≤
      2 * (Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS) * B) := by
    linarith [le_abs_self (energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ1) wS ψS),
      neg_le_abs (energyPairing hn hn0 (SmoothTwoForm.wedgeProd τ2) wS ψS)]
  have hEk_nn : 0 ≤ energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS := by
    rw [hsplit_u wS]
    exact add_nonneg (energyPairing_self_nonneg hσ hn hn0 hτ1_nn wS)
      (energyPairing_self_nonneg hσ hn hn0 hτ2_nn wS)
  change energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE (k + 1))) wS wS ≤
    energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS +
      B * Real.sqrt (energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS)
  linarith

/-- **Błocki's (2003) $L^2$ stability inequality**: on a compact connected Hausdorff Kähler
manifold `(M, σ)` of complex dimension `n ≥ 1`, for any `L^∞` bound `M₀ ≥ 0`, there is a constant
`C ≥ 0` such that for all smooth Kähler potentials `φ₁, φ₂ ∈ σ.kahlerPotentials` with
`|φ₁|, |φ₂| ≤ M₀`, letting `w = φ₁ - φ₂` and `I = ∫ w dμ₂ - ∫ w dμ₁`, we have `0 ≤ I` and
`∫ (w - ⨍ w)^2 dμ_σ ≤ C * max I (I ^ (1 / 2^(n - 1)))`. -/
theorem SmoothTwoForm.IsKahler.blocki_l2_stability [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] [PreconnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
        (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials),
        (∀ x, |φ₁ x| ≤ M₀) → (∀ x, |φ₂ x| ≤ M₀) →
        let w : M → ℝ := fun x ↦ φ₁ x - φ₂ x
        let I : ℝ :=
          ∫ x, w x ∂(hσ.isKahler_perturbedForm_of_mem hφ₂).kahlerVolMeasure -
          ∫ x, w x ∂(hσ.isKahler_perturbedForm_of_mem hφ₁).kahlerVolMeasure
        0 ≤ I ∧
          ∫ x, (w x - ⨍ y, w y ∂hσ.kahlerVolMeasure) ^ 2 ∂hσ.kahlerVolMeasure ≤
            C * max I (I ^ (1 / (2 : ℝ) ^ (n - 1))) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let gσ := hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨gσ.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle gσ
  -- Obtain the L² Poincaré constant for `(M, g_σ)`.
  obtain ⟨Cp, hCp⟩ :=
    Manifold.exists_integral_sq_sub_average_le_mul_integral_norm_sq_mgradient
      (I := 𝓘(ℝ, E)) (M := M)
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  set V : ℝ := (hσ.kahlerVolMeasure Set.univ).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hσ_mass : integralTopForm o (σ.wedgePow n).1 = (n.factorial : ℝ) * V := by
    have h1 := hσ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0
      (f := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [one_smul, integral_const, Measure.real, smul_eq_mul, mul_one] at h1
    have hvol : (σ.volumeForm n).1 = ((n.factorial : ℝ)⁻¹) • (σ.wedgePow n).1 := by
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.wedgePow_apply]
    rw [hvol, integralTopForm_smul] at h1
    have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 := congrArg ((n.factorial : ℝ) * ·) h1
    dsimp only [V]
    rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul] at h2
    exact h2.symm
  -- Pre-compute the recurrence multiplier `Crec` independent of `φ₁, φ₂`.
  set B : ℝ := Real.sqrt (8 * (2 : ℝ) ^ n * M₀ * (n.factorial : ℝ) * V)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  let Cseq : ℕ → ℝ := blockiCoeff B
  have hCseq_nn : ∀ k, 0 ≤ Cseq k := blockiCoeff_nonneg hB_nn
  set αfac : ℝ := (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)
  have hα_pos : 0 < αfac := by positivity
  set Cgrad : ℝ := (2 : ℝ) / ((n - 1).factorial : ℝ)
  have hCgrad_nn : 0 ≤ Cgrad := by positivity
  set Ctot : ℝ := (Cp : ℝ) * Cgrad * Cseq (n - 1) * max αfac (αfac ^ (1 / (2 : ℝ) ^ (n - 1)))
  have hCtot_nn : 0 ≤ Ctot := by
    have hmax_nn : 0 ≤ max αfac (αfac ^ (1 / (2 : ℝ) ^ (n - 1))) :=
      le_trans hα_pos.le (le_max_left _ _)
    exact mul_nonneg (mul_nonneg (mul_nonneg Cp.coe_nonneg hCgrad_nn) (hCseq_nn _)) hmax_nn
  refine ⟨Ctot, hCtot_nn, fun φ₁ φ₂ hφ₁ hφ₂ hbd₁ hbd₂ ↦ ?_⟩
  let hω₁ := hσ.isKahler_perturbedForm_of_mem hφ₁
  let hω₂ := hσ.isKahler_perturbedForm_of_mem hφ₂
  set ω₁ := σ.perturbedForm φ₁
  set ω₂ := σ.perturbedForm φ₂
  set ωS := ω₁ + ω₂
  let wS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₁ - φ₂
  let ψS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := -(φ₁ + φ₂)
  set I : ℝ := ∫ x, wS x ∂hω₂.kahlerVolMeasure - ∫ x, wS x ∂hω₁.kahlerVolMeasure
  have hω₁_dd : ω₁ - ω₂ = realIDelDelBar E wS := by
    simp only [ω₁, ω₂, wS, SmoothTwoForm.perturbedForm_def, map_sub]
    abel
  have hω_dd : ωS = (2 : ℝ) • σ + realIDelDelBar E (φ₁ + φ₂) := by
    simp only [ωS, ω₁, ω₂, SmoothTwoForm.perturbedForm_def, map_add, two_smul]
    abel
  have h2σ_sub : (2 : ℝ) • σ - ωS = realIDelDelBar E ψS := by
    have hψ : realIDelDelBar E ψS = -realIDelDelBar E (φ₁ + φ₂) := map_neg _ _
    rw [hψ, hω_dd]; abel
  have hω_nn : ωS.IsNonneg := hω₁.isNonneg.add hω₂.isNonneg
  have hω_closed : ωS.IsClosed := hω₁.isClosed.add hω₂.isClosed
  -- Step 1: Identify `n! * I = ∑_{j=0}^{n-1} Q(ω₁^j ∧ ω₂^{n-1-j}; wS, wS)`.
  let τMixed (j : ℕ) : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
    fun i ↦ if i.val < j then ω₁ else ω₂
  have hτMixed_closed (j : ℕ) : ∀ i, (τMixed j i).IsClosed := fun i ↦ by
    dsimp [τMixed]; split_ifs
    · exact hω₁.isClosed
    · exact hω₂.isClosed
  have hτMixed_nn (j : ℕ) : ∀ i, (τMixed j i).IsNonneg := fun i ↦ by
    dsimp [τMixed]; split_ifs
    · exact hω₁.isNonneg
    · exact hω₂.isNonneg
  -- Telescoping `ω₁^n - ω₂^n = (ω₁ - ω₂) ∧ ∑_{j=0}^{n-1} ω₁^j ∧ ω₂^{n-1-j}`.
  have htelescope :
      ω₁.wedgePow n - ω₂.wedgePow n =
        ∑ j : Fin n,
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + 2 * (n - 1) = 2 * n)
            (SmoothForm.wedge (ω₁ - ω₂) (SmoothTwoForm.wedgeProd (τMixed j.val))) := by
    let P (k : ℕ) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) :=
      SmoothTwoForm.wedgeProd (fun i : Fin n ↦ if i.val < k then ω₁ else ω₂)
    have hP0 : P 0 = ω₂.wedgePow n := by
      simp [P, SmoothTwoForm.wedgeProd_const]
    have hPn : P n = ω₁.wedgePow n := by
      have hfn : (fun i : Fin n ↦ if i.val < n then ω₁ else ω₂) = fun _ ↦ ω₁ :=
        funext fun i ↦ ite_eq_left i.isLt
      dsimp only [P]
      rw [hfn, SmoothTwoForm.wedgeProd_const]
    have hstepP (j : Fin n) :
        P (j.val + 1) - P j.val =
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + 2 * (n - 1) = 2 * n)
            (SmoothForm.wedge (ω₁ - ω₂) (SmoothTwoForm.wedgeProd (τMixed j.val))) := by
      let η : Fin n → SmoothTwoForm 𝓘(ℝ, E) M := fun i ↦ if i.val < j.val then ω₁ else ω₂
      have h1 : (fun i : Fin n ↦ if i.val < j.val + 1 then ω₁ else ω₂) =
          Function.update η j ω₁ := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [η]
        · rw [Function.update_of_ne hij]
          have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
          simp [η, hiff]
      have h2 : η = Function.update η j ω₂ :=
        (Function.update_eq_self_iff.mpr (by simp [η])).symm
      have hdiff : P (j.val + 1) - P j.val =
          SmoothTwoForm.wedgeProd (Function.update η j (ω₁ - ω₂)) := by
        change SmoothTwoForm.wedgeProd (fun i : Fin n ↦ if i.val < j.val + 1 then ω₁ else ω₂) -
            SmoothTwoForm.wedgeProd η = _
        rw [h1]
        conv_lhs => rhs; rw [h2]
        have hadd := SmoothTwoForm.wedgeProd_update_add η j (ω₁ - ω₂) ω₂
        rw [sub_add_cancel] at hadd
        exact (eq_sub_of_add_eq hadd.symm).symm
      rw [hdiff]
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      subst hm
      -- Move index `j` to index `0` and preserve order of the remaining `m` entries!
      let fPerm : Fin (m + 1) → Fin (m + 1) :=
        Fin.cases (motive := fun _ ↦ Fin (m + 1)) j (fun k ↦ j.succAbove k)
      have hfPerm_inj : Function.Injective fPerm := by
        intro a b
        refine Fin.cases ?_ (fun k₁ ↦ ?_) a <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) b <;> intro hab
        · rfl
        · exact absurd hab.symm (Fin.succAbove_ne j k₂)
        · exact absurd hab (Fin.succAbove_ne j k₁)
        · exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
      let perm : Equiv.Perm (Fin (m + 1)) :=
        Equiv.ofBijective fPerm (Finite.injective_iff_bijective.mp hfPerm_inj)
      rw [← SmoothTwoForm.wedgeProd_comp_perm _ perm]
      have hcons : Function.update η j (ω₁ - ω₂) ∘ perm =
          Fin.cons (ω₁ - ω₂) (τMixed j.val) := by
        funext i
        refine Fin.cases (by simp [perm, fPerm]) (fun k ↦ ?_) i
        have hp : perm k.succ = j.succAbove k := by
          simp only [perm, Equiv.ofBijective_apply, fPerm, Fin.cases_succ]
        simp only [Function.comp_apply, hp, Fin.cons_succ]
        rw [Function.update_of_ne (Fin.succAbove_ne j k)]
        dsimp only [η, τMixed]
        have hiff : (j.succAbove k).val < j.val ↔ k.val < j.val := by
          by_cases hk : k.castSucc < j
          · rw [Fin.succAbove_of_castSucc_lt j k hk]
            rfl
          · rw [Fin.succAbove_of_le_castSucc j k (le_of_not_gt hk)]
            simp only [Fin.val_succ]
            have : j.val ≤ k.val := by simpa [Fin.le_iff_val_le_val] using le_of_not_gt hk
            omega
        simp only [hiff]
      rw [hcons, SmoothTwoForm.wedgeProd_cons]
    -- `∑ j : Fin n, (P (j+1) - P j) = P n - P 0`.
    have htele : ∑ j : Fin n, (P (j.val + 1) - P j.val) = P n - P 0 := by
      have hfin : ∑ j ∈ Finset.range n, (P (j + 1) - P j) = P n - P 0 :=
        Finset.sum_range_sub P n
      rw [← hfin, Fin.sum_univ_eq_sum_range (fun j ↦ P (j + 1) - P j) n]
    rw [← hPn, ← hP0, ← htele]
    exact Finset.sum_congr rfl fun j _ ↦ hstepP j
  have hI_eq :
      (n.factorial : ℝ) * I =
        ∑ j : Fin n, energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τMixed j.val)) wS wS := by
    have h1 := hω₁.integral_kahlerVolMeasure_eq_integralTopForm hn hn0 wS.contMDiff.continuous
    have h2 := hω₂.integral_kahlerVolMeasure_eq_integralTopForm hn hn0 wS.contMDiff.continuous
    have hvol (τ : SmoothTwoForm 𝓘(ℝ, E) M) :
        (fun x ↦ wS x • (τ.volumeForm n).1 x) =
          ((n.factorial : ℝ)⁻¹) • (SmoothForm.funSMulₗ wS (τ.wedgePow n)).1 := by
      funext x
      simp only [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.coe_funSMulₗ,
        SmoothForm.wedgePow_apply, smul_comm (wS x)]
    rw [hvol ω₁, integralTopForm_smul] at h1
    rw [hvol ω₂, integralTopForm_smul] at h2
    have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hdiff_int : (n.factorial : ℝ) * I =
        -integralTopForm o (SmoothForm.funSMulₗ wS (ω₁.wedgePow n - ω₂.wedgePow n)).1 := by
      have hsub : SmoothForm.funSMulₗ wS (ω₁.wedgePow n - ω₂.wedgePow n) =
          SmoothForm.funSMulₗ wS (ω₁.wedgePow n) - SmoothForm.funSMulₗ wS (ω₂.wedgePow n) :=
        map_sub _ _ _
      have hsplit : (SmoothForm.funSMulₗ wS (ω₁.wedgePow n)).1 =
          (SmoothForm.funSMulₗ wS (ω₂.wedgePow n)).1 +
            (SmoothForm.funSMulₗ wS (ω₁.wedgePow n - ω₂.wedgePow n)).1 := by
        rw [hsub, Submodule.coe_sub, add_sub_cancel]
      have hadd := integralTopForm_add_of_compactSpace o
        ((SmoothForm.funSMulₗ wS (ω₂.wedgePow n)).isSmoothForm.of_le bot_le)
        ((SmoothForm.funSMulₗ wS (ω₁.wedgePow n - ω₂.wedgePow n)).isSmoothForm.of_le bot_le)
      rw [← hsplit] at hadd
      dsimp only [I]
      rw [h1, h2]
      have : (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ *
          integralTopForm o (SmoothForm.funSMulₗ wS (ω₂.wedgePow n)).1 -
        (n.factorial : ℝ)⁻¹ *
          integralTopForm o (SmoothForm.funSMulₗ wS (ω₁.wedgePow n)).1) =
        integralTopForm o (SmoothForm.funSMulₗ wS (ω₂.wedgePow n)).1 -
        integralTopForm o (SmoothForm.funSMulₗ wS (ω₁.wedgePow n)).1 := by
        field_simp [hfac]
      linarith
    rw [hdiff_int, htelescope, map_sum]
    have hsum_int :
        integralTopForm o (∑ j : Fin n, SmoothForm.funSMulₗ wS
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + 2 * (n - 1) = 2 * n)
            (SmoothForm.wedge (ω₁ - ω₂) (SmoothTwoForm.wedgeProd (τMixed j.val))))).1 =
        ∑ j : Fin n, integralTopForm o (SmoothForm.funSMulₗ wS
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + 2 * (n - 1) = 2 * n)
            (SmoothForm.wedge (ω₁ - ω₂) (SmoothTwoForm.wedgeProd (τMixed j.val))))).1 := by
      let F : Fin n → SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) := fun j ↦
        SmoothForm.funSMulₗ wS (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 1) = 2 * n)
          (SmoothForm.wedge (ω₁ - ω₂) (SmoothTwoForm.wedgeProd (τMixed j.val))))
      change integralTopForm o (∑ j : Fin n, F j).1 = ∑ j : Fin n, integralTopForm o (F j).1
      suffices ∀ s : Finset (Fin n),
          integralTopForm o (∑ j ∈ s, F j).1 = ∑ j ∈ s, integralTopForm o (F j).1 from
        this Finset.univ
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [integralTopForm_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Submodule.coe_add,
          integralTopForm_add_of_compactSpace o ((F a).isSmoothForm.of_le bot_le)
            ((∑ j ∈ s, F j).isSmoothForm.of_le bot_le), ih, Finset.sum_insert ha]
    rw [hsum_int, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [energyPairing_eq_neg_integralTopForm hn hn0
      (SmoothTwoForm.wedgeProd_isClosed (hτMixed_closed j.val)) wS wS]
    congr 1
    congr 1
    ext x v
    simp only [SmoothForm.coe_funSMulₗ, SmoothForm.cast_apply, SmoothForm.coe_wedge,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, hω₁_dd, RoughForm.wedge_apply]
    rw [← mul_assoc, mul_comm (wS x), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun perm _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  have hI_nn : 0 ≤ I := by
    have hsum_nn : 0 ≤ ∑ j : Fin n,
        energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τMixed j.val)) wS wS :=
      Finset.sum_nonneg fun j _ ↦ energyPairing_self_nonneg hσ hn hn0 (hτMixed_nn j.val) wS
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    nlinarith
  -- Step 2: Define the Błocki energies `E k := energyPairing (σ^k ∧ ωS^{n-1-k}) wS wS`.
  let τE (k : ℕ) : Fin (n - 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
    fun i ↦ if i.val < k then σ else ωS
  have hτE_nn (k : ℕ) : ∀ i, (τE k i).IsNonneg := fun i ↦ by
    dsimp [τE]; split_ifs
    · exact hσ.isNonneg
    · exact hω_nn
  let Eseq (k : ℕ) : ℝ :=
    if k ≤ n - 1 then energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE k)) wS wS
    else energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE (n - 1))) wS wS
  -- Base bound `Eseq 0 ≤ 2^(n - 1) * n! * I`.
  have hE0 : Eseq 0 ≤ αfac * I := by
    simp only [Eseq, Nat.zero_le, ↓reduceIte]
    have hτE0 : τE 0 = fun _ ↦ ω₁ + ω₂ := funext fun _ ↦ by simp [τE, ωS]
    rw [hτE0]
    have h0 := blocki_energy_zero_le hσ hn hn0 hω₁.isNonneg hω₂.isNonneg wS
    dsimp only at h0
    rw [← hI_eq] at h0
    simpa [αfac, mul_assoc] using h0
  -- Step 3: Recurrence step `Eseq (k + 1) ≤ Eseq k + B * √(Eseq k)`.
  have hEstep : ∀ k, Eseq (k + 1) ≤ Eseq k + B * Real.sqrt (Eseq k) := fun k ↦ by
    by_cases hk : k + 1 ≤ n - 1
    · have hk' : k ≤ n - 1 := Nat.le_of_succ_le hk
      simp only [Eseq, hk, hk', ↓reduceIte]
      exact blocki_energy_step hσ hn hn0 hM₀ hφ₁ hφ₂ hbd₁ hbd₂ hk
    · have hnn := mul_nonneg hB_nn
        (Real.sqrt_nonneg (energyPairing hn hn0 (SmoothTwoForm.wedgeProd (τE (n - 1))) wS wS))
      by_cases hk0 : k ≤ n - 1
      · have hkeq : k = n - 1 := by omega
        subst hkeq; simp only [Eseq, hk, le_refl, ↓reduceIte]; linarith
      · simp only [Eseq, hk, hk0, ↓reduceIte]; linarith
  have hrec := blocki_recurrence (mul_nonneg hα_pos.le hI_nn) hB_nn hE0 hEstep
  have hEn : Eseq (n - 1) = ((n - 1).factorial / 2 : ℝ) *
      ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) wS x‖ ^ 2 ∂hσ.kahlerVolMeasure := by
    simp only [Eseq, le_refl, ↓reduceIte]
    have hτEn : τE (n - 1) = fun _ ↦ σ := funext fun i ↦ ite_eq_left i.isLt
    rw [hτEn, SmoothTwoForm.wedgeProd_const]
    exact integralTopForm_du_wedge_realHalfDC_wedge_pow hσ hn hn0 wS
  have hpoinc :
      ∫ x, (wS x - ⨍ y, wS y ∂hσ.kahlerVolMeasure) ^ 2 ∂hσ.kahlerVolMeasure ≤
        (Cp : ℝ) * ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) wS x‖ ^ 2 ∂hσ.kahlerVolMeasure := by
    rw [hσ.kahlerVolMeasure_eq_riemannianVolume]
    exact hCp wS (wS.contMDiff.of_le (by simp))
  have hgrad_le :
      ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) wS x‖ ^ 2 ∂hσ.kahlerVolMeasure ≤ Cgrad * Eseq (n - 1) := by
    rw [hEn]
    have hfac : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have heq : Cgrad * (((n - 1).factorial / 2 : ℝ) *
        ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) wS x‖ ^ 2 ∂hσ.kahlerVolMeasure) =
      ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) wS x‖ ^ 2 ∂hσ.kahlerVolMeasure := by
      dsimp only [Cgrad]; field_simp [hfac]
    linarith
  have hmax_split :
      max (αfac * I) ((αfac * I) ^ (1 / (2 : ℝ) ^ (n - 1))) ≤
        max αfac (αfac ^ (1 / (2 : ℝ) ^ (n - 1))) * max I (I ^ (1 / (2 : ℝ) ^ (n - 1))) :=
    max_le
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) hI_nn (hα_pos.le.trans (le_max_left _ _)))
      (by rw [Real.mul_rpow hα_pos.le hI_nn]
          exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity)
            (hα_pos.le.trans (le_max_left _ _)))
  refine ⟨hI_nn, ?_⟩
  calc ∫ x, (wS x - ⨍ y, wS y ∂hσ.kahlerVolMeasure) ^ 2 ∂hσ.kahlerVolMeasure
      ≤ (Cp : ℝ) * (Cgrad * Eseq (n - 1)) :=
          hpoinc.trans (mul_le_mul_of_nonneg_left hgrad_le Cp.coe_nonneg)
    _ ≤ (Cp : ℝ) * (Cgrad * (Cseq (n - 1) *
          (max αfac (αfac ^ (1 / (2 : ℝ) ^ (n - 1))) *
            max I (I ^ (1 / (2 : ℝ) ^ (n - 1)))))) := by
          have hCnn : 0 ≤ Cseq (n - 1) := hCseq_nn (n - 1)
          gcongr
          exact (hrec (n - 1)).trans (mul_le_mul_of_nonneg_left hmax_split hCnn)
    _ = Ctot * max I (I ^ (1 / (2 : ℝ) ^ (n - 1))) := by dsimp only [Ctot]; ring

end BlockiStability

end TauCeti
end
