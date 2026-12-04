/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerDDbar
public import PaperLib.Geometry.Hodge.DdbarDecomposition
public import PaperLib.Geometry.Kahler.KahlerIdentities

import PaperLib.Geometry.Riemannian.HodgeDecomposition
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Geometry.Manifold.Riemannian.Codifferential

/-!
# Kähler Laplacian Identities and the Compact Kähler $\partial\bar{\partial}$-Lemma

This module proves the Kähler Laplacian identities $\Delta_d = 2\Delta_\partial =
2\Delta_{\bar{\partial}}$ from the first-order Kähler commutator identities of
`PaperLib.Geometry.Kahler.KahlerIdentities`, establishes the complex Hodge decomposition and
Dolbeault $L^2$-adjointness on compact Hausdorff Kähler manifolds, and proves the compact Kähler
$\partial\bar{\partial}$-lemma (`IsDdbarManifold`) directly under standard Lean axioms.

## Main declarations

- `PaperLib.Geometry.Kahler.delLaplacian_eq_delBarLaplacian`: $\Delta_\partial =
  \Delta_{\bar{\partial}}$ on every Hausdorff Kähler manifold.
- `PaperLib.Geometry.Kahler.complexHodgeLaplacian_eq_two_mul_delBarLaplacian`:
  $\Delta_d = 2\Delta_{\bar{\partial}}$ on every Hausdorff Kähler manifold.
- `PaperLib.Geometry.Kahler.complexHodgeLaplacian_eq_two_mul_delLaplacian`:
  $\Delta_d = 2\Delta_\partial$ on every Hausdorff Kähler manifold.
- `PaperLib.Geometry.Kahler.isDdbarManifold_of_isKahler`: every compact Hausdorff Kähler manifold
  satisfies `TauCeti.IsDdbarManifold E M`.

## References

- P. Deligne, P. Griffiths, J. Morgan, and D. Sullivan, *Real homotopy theory of Kähler manifolds*,
  *Invent. Math.* **29** (1975), no. 3, 245–274, Lemma 5.11.
- C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge Studies in Advanced
  Mathematics **76**, Cambridge University Press, 2002, Propositions 6.8 and 6.17.
- P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1994, Chapter 0, §7.
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Module RealInnerProductSpace Set Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler

open TauCeti
open TauCeti.SmoothAlmostComplexStructure

universe u v

/-! ### Part 1: Kähler Laplacian Equalities -/

section LaplacianIdentities

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Kähler Laplacian equality**: on every Hausdorff Kähler manifold `(M, σ)`, the holomorphic and
antiholomorphic Dolbeault Laplacians coincide: `Δ_∂ = Δ_∂̄`. -/
theorem delLaplacian_eq_delBarLaplacian [T2Space M] (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    delLaplacian hσ hn k φ = delBarLaplacian hσ hn k φ := by
  have hdel0 : ∀ ψ : SmoothForm 𝓘(ℝ, E) M ℂ 0,
      (ofComplexManifold E M).del ψ =
        Complex.I • (-delBarStar hσ hn 1 (kahlerLefschetz σ 0 ψ)) := fun ψ ↦ by
    have h := congrArg (Complex.I • ·) (kahler_commutator_lefschetz_delBarStar_zero hσ hn ψ)
    rw [smul_smul, mul_neg, Complex.I_mul_I, _root_.neg_neg, one_smul] at h; exact h.symm
  have hdelS : ∀ (m : ℕ) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (m + 1)),
      (ofComplexManifold E M).del ψ =
        Complex.I • (kahlerLefschetz σ m (delBarStar hσ hn m ψ) -
          delBarStar hσ hn (m + 2) (kahlerLefschetz σ (m + 1) ψ)) := fun m ψ ↦ by
    have h := congrArg (Complex.I • ·) (kahler_commutator_lefschetz_delBarStar hσ hn m ψ)
    rw [smul_smul, mul_neg, Complex.I_mul_I, _root_.neg_neg, one_smul] at h; exact h.symm
  have hdelBar0 : ∀ ψ : SmoothForm 𝓘(ℝ, E) M ℂ 0,
      (ofComplexManifold E M).delBar ψ =
        (-Complex.I) • (-delStar hσ hn 1 (kahlerLefschetz σ 0 ψ)) := fun ψ ↦ by
    have h := congrArg ((-Complex.I) • ·) (kahler_commutator_lefschetz_delStar_zero hσ hn ψ)
    rw [smul_smul, neg_mul, Complex.I_mul_I, _root_.neg_neg, one_smul] at h; exact h.symm
  have hdelBarS : ∀ (m : ℕ) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (m + 1)),
      (ofComplexManifold E M).delBar ψ =
        (-Complex.I) • (kahlerLefschetz σ m (delStar hσ hn m ψ) -
          delStar hσ hn (m + 2) (kahlerLefschetz σ (m + 1) ψ)) := fun m ψ ↦ by
    have h := congrArg ((-Complex.I) • ·) (kahler_commutator_lefschetz_delStar hσ hn m ψ)
    rw [smul_smul, neg_mul, Complex.I_mul_I, _root_.neg_neg, one_smul] at h; exact h.symm
  have hanti : ∀ (m : ℕ) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (m + 2)),
      delStar hσ hn m (delBarStar hσ hn (m + 1) ψ) =
        -delBarStar hσ hn m (delStar hσ hn (m + 1) ψ) := fun m ψ ↦
    eq_neg_of_add_eq_zero_left (delStar_delBarStar_add_delBarStar_delStar hσ hn m ψ)
  cases k with
  | zero =>
    rw [delLaplacian_zero, delBarLaplacian_zero, hdel0, hdelBar0, map_smul, map_neg,
      map_smul, map_neg, hanti 0, _root_.neg_neg, neg_smul, smul_neg, _root_.neg_neg]
  | succ k' =>
    cases k' with
    | zero =>
      rw [delLaplacian_succ, delBarLaplacian_succ, hdel0, hdelS 0, hdelBar0, hdelBarS 0,
        map_smul, map_sub, map_smul, map_sub, hanti 1]
      simp only [smul_neg, neg_smul, smul_sub, smul_add, _root_.neg_neg, sub_neg_eq_add]
      abel
    | succ k'' =>
      rw [delLaplacian_succ, delBarLaplacian_succ, hdelS k'', hdelS (k'' + 1),
        hdelBarS k'', hdelBarS (k'' + 1), map_smul, map_sub, map_smul, map_sub,
        hanti k'', hanti (k'' + 2), map_neg]
      simp only [smul_neg, neg_smul, smul_sub, smul_add, _root_.neg_neg, sub_neg_eq_add]
      abel

/-- **Kähler de Rham–Dolbeault Laplacian identity**: `Δ_d = 2 Δ_∂̄` on every Hausdorff Kähler
manifold `(M, σ)`. -/
theorem complexHodgeLaplacian_eq_two_mul_delBarLaplacian [T2Space M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexHodgeLaplacian hσ hn k φ = (2 : ℂ) • delBarLaplacian hσ hn k φ := by
  have hEq := delLaplacian_eq_delBarLaplacian hσ hn k φ
  cases k with
  | zero =>
    rw [complexHodgeLaplacian_zero, complexCodifferential_eq_delStar_add_delBarStar, map_add,
      map_add, delStar_delBar_zero hσ hn φ, delBarStar_del_zero hσ hn φ]
    simp only [add_zero, zero_add]
    rw [← delLaplacian_zero hσ hn φ, ← delBarLaplacian_zero hσ hn φ, hEq, two_smul]
  | succ k' =>
    rw [complexHodgeLaplacian_succ, complexCodifferential_eq_delStar_add_delBarStar,
      complexCodifferential_eq_delStar_add_delBarStar, map_add, map_add, map_add, map_add]
    have h1 := del_delBarStar_add_delBarStar_del hσ hn k' φ
    have h2 := delBar_delStar_add_delStar_delBar hσ hn k' φ
    have hsum :
        ((ofComplexManifold E M).del (delStar hσ hn k' φ) +
            (ofComplexManifold E M).del (delBarStar hσ hn k' φ)) +
          ((ofComplexManifold E M).delBar (delStar hσ hn k' φ) +
            (ofComplexManifold E M).delBar (delBarStar hσ hn k' φ)) +
          ((delStar hσ hn (k' + 1) ((ofComplexManifold E M).del φ) +
              delStar hσ hn (k' + 1) ((ofComplexManifold E M).delBar φ)) +
            (delBarStar hσ hn (k' + 1) ((ofComplexManifold E M).del φ) +
              delBarStar hσ hn (k' + 1) ((ofComplexManifold E M).delBar φ))) =
        delLaplacian hσ hn (k' + 1) φ + delBarLaplacian hσ hn (k' + 1) φ +
          ((ofComplexManifold E M).del (delBarStar hσ hn k' φ) +
            delBarStar hσ hn (k' + 1) ((ofComplexManifold E M).del φ)) +
          ((ofComplexManifold E M).delBar (delStar hσ hn k' φ) +
            delStar hσ hn (k' + 1) ((ofComplexManifold E M).delBar φ)) := by
      rw [delLaplacian_succ, delBarLaplacian_succ]; abel
    rw [hsum, h1, h2, add_zero, add_zero, hEq, two_smul]

/-- **Kähler de Rham–Dolbeault Laplacian identity**: `Δ_d = 2 Δ_∂` on every Hausdorff Kähler
manifold `(M, σ)`. -/
theorem complexHodgeLaplacian_eq_two_mul_delLaplacian [T2Space M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexHodgeLaplacian hσ hn k φ = (2 : ℂ) • delLaplacian hσ hn k φ := by
  rw [complexHodgeLaplacian_eq_two_mul_delBarLaplacian, delLaplacian_eq_delBarLaplacian]

end LaplacianIdentities

/-! ### Part 2: Complex Hodge Decomposition, `L²`-Pairing, and Dolbeault Adjointness -/

section ComplexHodgeTheory

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private def reForm {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) : SmoothForm 𝓘(ℝ, E) M ℝ k :=
  SmoothForm.mapCoeff Complex.reCLM φ

private def imForm {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) : SmoothForm 𝓘(ℝ, E) M ℝ k :=
  SmoothForm.mapCoeff Complex.imCLM φ

omit [FiniteDimensional ℂ E] in
private lemma smoothForm_eq_ofReal_re_add_I_smul_im {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    φ = SmoothForm.mapCoeff Complex.ofRealCLM (reForm φ) +
      Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM (imForm φ) := by
  ext x v
  simp [reForm, imForm]

omit [FiniteDimensional ℂ E] in
private lemma reForm_add {k : ℕ} (φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    reForm (φ + ψ) = reForm φ + reForm ψ := map_add _ _ _

omit [FiniteDimensional ℂ E] in
private lemma imForm_add {k : ℕ} (φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    imForm (φ + ψ) = imForm φ + imForm ψ := map_add _ _ _

omit [FiniteDimensional ℂ E] in
private lemma reForm_smul_complex {k : ℕ} (c : ℂ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    reForm (c • φ) = c.re • reForm φ - c.im • imForm φ := by
  ext x v
  simp [reForm, imForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.mul_re,
    sub_eq_add_neg]

omit [FiniteDimensional ℂ E] in
private lemma imForm_smul_complex {k : ℕ} (c : ℂ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    imForm (c • φ) = c.re • imForm φ + c.im • reForm φ := by
  ext x v
  simp [reForm, imForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.mul_im]

omit [FiniteDimensional ℂ E] in
private lemma mextDerivₗ_reForm {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    mextDerivₗ 𝓘(ℝ, E) k (reForm φ) = reForm (mextDerivₗ 𝓘(ℝ, E) k φ) := by
  simp [reForm]

omit [FiniteDimensional ℂ E] in
private lemma mextDerivₗ_imForm {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    mextDerivₗ 𝓘(ℝ, E) k (imForm φ) = imForm (mextDerivₗ 𝓘(ℝ, E) k φ) := by
  simp [imForm]

omit [FiniteDimensional ℂ E] in
private lemma reForm_mapCoeff_ofReal {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    reForm (SmoothForm.mapCoeff Complex.ofRealCLM α) = α := by
  ext x v; simp [reForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

omit [FiniteDimensional ℂ E] in
private lemma imForm_mapCoeff_ofReal {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    imForm (SmoothForm.mapCoeff Complex.ofRealCLM α) = 0 := by
  ext x v; simp [imForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

private lemma reForm_complexCodifferential (hσ : σ.IsKahler E) {n k l : ℕ}
    (hn : Module.finrank ℂ E = n) (hkl : k + 1 + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    let _ := TauCeti.kahlerRiemannianBundle hσ
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    reForm (complexCodifferential hσ hn k φ) =
      SmoothForm.codifferential (kahlerOrientation (M := M) hn) hkl (reForm φ) := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  dsimp only
  conv_lhs => rw [smoothForm_eq_ofReal_re_add_I_smul_im φ]
  rw [map_add, map_smul, complexCodifferential_mapCoeff_ofReal hσ hn hkl,
    complexCodifferential_mapCoeff_ofReal hσ hn hkl, reForm_add, reForm_smul_complex,
    reForm_mapCoeff_ofReal, reForm_mapCoeff_ofReal, imForm_mapCoeff_ofReal]
  simp

private lemma imForm_complexCodifferential (hσ : σ.IsKahler E) {n k l : ℕ}
    (hn : Module.finrank ℂ E = n) (hkl : k + 1 + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    let _ := TauCeti.kahlerRiemannianBundle hσ
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    imForm (complexCodifferential hσ hn k φ) =
      SmoothForm.codifferential (kahlerOrientation (M := M) hn) hkl (imForm φ) := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  dsimp only
  conv_lhs => rw [smoothForm_eq_ofReal_re_add_I_smul_im φ]
  rw [map_add, map_smul, complexCodifferential_mapCoeff_ofReal hσ hn hkl,
    complexCodifferential_mapCoeff_ofReal hσ hn hkl, imForm_add, imForm_smul_complex,
    reForm_mapCoeff_ofReal, imForm_mapCoeff_ofReal, imForm_mapCoeff_ofReal]
  simp

/-- **Complex Hodge decomposition** on a compact Hausdorff Kähler manifold of positive dimension:
every smooth complex `k`-form splits as `φ = h + Δ_d η` with `Δ_d h = 0`. -/
private lemma exists_complexHodgeDecomposition [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hk : k ≤ 2 * n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    ∃ h η : SmoothForm 𝓘(ℝ, E) M ℂ k,
      complexHodgeLaplacian hσ hn k h = 0 ∧ φ = h + complexHodgeLaplacian hσ hn k η := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : NeZero (2 * n) := ⟨by omega⟩
  have hkl : k + (2 * n - k) = 2 * n := by omega
  let o := kahlerOrientation (M := M) hn
  have hcompl := TauCeti.isCompl_harmonicForms_range_hodgeLaplacian o hkl
  have hdecomp : ∀ α : SmoothForm 𝓘(ℝ, E) M ℝ k,
      ∃ hR ηR : SmoothForm 𝓘(ℝ, E) M ℝ k,
        SmoothForm.hodgeLaplacian o hkl hR = 0 ∧ α = hR + SmoothForm.hodgeLaplacian o hkl ηR := by
    intro α
    have hmem : α ∈ harmonicForms o hkl ⊔ LinearMap.range (SmoothForm.hodgeLaplacian o hkl) := by
      rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨hR, hhR, _, ⟨ηR, rfl⟩, hsum⟩
    exact ⟨hR, ηR, (mem_harmonicForms o hkl hR).mp hhR, hsum.symm⟩
  obtain ⟨hR, ηR, hhR, hαR⟩ := hdecomp (reForm φ)
  obtain ⟨hI, ηI, hhI, hαI⟩ := hdecomp (imForm φ)
  refine ⟨SmoothForm.mapCoeff Complex.ofRealCLM hR +
      Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM hI,
    SmoothForm.mapCoeff Complex.ofRealCLM ηR +
      Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM ηI, ?_, ?_⟩
  · rw [map_add, map_smul, complexHodgeLaplacian_mapCoeff_ofReal hσ hn hkl,
      complexHodgeLaplacian_mapCoeff_ofReal hσ hn hkl, hhR, hhI, map_zero, smul_zero, add_zero]
  · rw [map_add, map_smul, complexHodgeLaplacian_mapCoeff_ofReal hσ hn hkl,
      complexHodgeLaplacian_mapCoeff_ofReal hσ hn hkl]
    conv_lhs => rw [smoothForm_eq_ofReal_re_add_I_smul_im φ, hαR, hαI]
    rw [map_add, map_add, smul_add]; abel

/-- Real `L²` inner product of smooth real `k`-forms on a Kähler manifold. -/
private def realL2Inner (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (α β : SmoothForm 𝓘(ℝ, E) M ℝ k) : ℝ :=
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  integralTopForm (kahlerOrientation (M := M) hn) fun x ↦
    alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.1 x) (β.1 x) •
      riemannianVolumeForm (kahlerOrientation (M := M) hn) x

/-- Hermitian `L²` inner product of smooth complex `k`-forms (complex-linear in the first slot,
conjugate-linear in the second slot). -/
private def complexL2Inner (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) : ℂ :=
  ⟨realL2Inner hσ hn (reForm φ) (reForm ψ) + realL2Inner hσ hn (imForm φ) (imForm ψ),
    realL2Inner hσ hn (imForm φ) (reForm ψ) - realL2Inner hσ hn (reForm φ) (imForm ψ)⟩

private lemma realL2Inner_comm (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (α β : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    realL2Inner hσ hn α β = realL2Inner hσ hn β α := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm
    (kahlerOrientation (M := M) hn) α.1 β.1

private lemma realL2Inner_zero_left (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (β : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    realL2Inner hσ hn 0 β = 0 := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact SmoothForm.integralTopForm_inner_zero_left (kahlerOrientation (M := M) hn) β

private lemma realL2Inner_smul_left (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (c : ℝ) (α β : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    realL2Inner hσ hn (c • α) β = c * realL2Inner hσ hn α β := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact SmoothForm.integralTopForm_inner_smul_left (kahlerOrientation (M := M) hn) c α β

private lemma realL2Inner_add_left [CompactSpace M] (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (α β γ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    realL2Inner hσ hn (α + β) γ = realL2Inner hσ hn α γ + realL2Inner hσ hn β γ := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  by_cases hk : k ≤ 2 * n
  · exact SmoothForm.integralTopForm_inner_add_left (kahlerOrientation (M := M) hn)
      (show k + (2 * n - k) = 2 * n by omega) α β γ
      (.inr (by simp [compactlySupportedForms_eq_top]))
  · have hfr : Module.finrank ℝ E < k := by
      rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hn]; omega
    rw [SmoothForm.eq_zero_of_finrank_lt hfr α, SmoothForm.eq_zero_of_finrank_lt hfr β, zero_add,
      realL2Inner_zero_left, add_zero]

private lemma realL2Inner_sub_left [CompactSpace M] (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (α β γ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    realL2Inner hσ hn (α - β) γ = realL2Inner hσ hn α γ - realL2Inner hσ hn β γ := by
  rw [sub_eq_add_neg, realL2Inner_add_left, ← neg_one_smul ℝ β, realL2Inner_smul_left]; ring

private lemma realL2Inner_self_nonneg (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    0 ≤ realL2Inner hσ hn α α := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : NeZero (2 * n) := ⟨by omega⟩
  exact RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg
    (kahlerOrientation (M := M) hn) α.1

private lemma realL2Inner_self_eq_zero_iff [CompactSpace M] (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    realL2Inner hσ hn α α = 0 ↔ α = 0 := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : NeZero (2 * n) := ⟨by omega⟩
  by_cases hk : k ≤ 2 * n
  · exact SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff
      (kahlerOrientation (M := M) hn) (show k + (2 * n - k) = 2 * n by omega)
      (by simp [compactlySupportedForms_eq_top])
  · have hfr : Module.finrank ℝ E < k := by
      rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hn]; omega
    have h0 := SmoothForm.eq_zero_of_finrank_lt hfr α
    rw [h0, realL2Inner_zero_left]; simp

private lemma complexL2Inner_conj_symm (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    star (complexL2Inner hσ hn φ ψ) = complexL2Inner hσ hn ψ φ := by
  apply Complex.ext
  · simp [complexL2Inner, realL2Inner_comm]
  · simp [complexL2Inner, realL2Inner_comm]

private lemma complexL2Inner_zero_left (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexL2Inner hσ hn 0 ψ = 0 := by
  apply Complex.ext <;> simp [complexL2Inner, reForm, imForm, realL2Inner_zero_left]

private lemma complexL2Inner_zero_right (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexL2Inner hσ hn φ 0 = 0 := by
  rw [← complexL2Inner_conj_symm, complexL2Inner_zero_left, star_zero]

private lemma complexL2Inner_add_left [CompactSpace M] (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (φ₁ φ₂ ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexL2Inner hσ hn (φ₁ + φ₂) ψ =
      complexL2Inner hσ hn φ₁ ψ + complexL2Inner hσ hn φ₂ ψ := by
  apply Complex.ext <;>
    simp [complexL2Inner, reForm_add, imForm_add, realL2Inner_add_left] <;> ring

private lemma complexL2Inner_add_right [CompactSpace M] (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (φ ψ₁ ψ₂ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexL2Inner hσ hn φ (ψ₁ + ψ₂) =
      complexL2Inner hσ hn φ ψ₁ + complexL2Inner hσ hn φ ψ₂ := by
  rw [← complexL2Inner_conj_symm, complexL2Inner_add_left, star_add, complexL2Inner_conj_symm,
    complexL2Inner_conj_symm]

private lemma complexL2Inner_smul_left [CompactSpace M] (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (c : ℂ) (φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexL2Inner hσ hn (c • φ) ψ = c * complexL2Inner hσ hn φ ψ := by
  apply Complex.ext <;>
    simp [complexL2Inner, reForm_smul_complex, imForm_smul_complex, realL2Inner_add_left,
      realL2Inner_sub_left, realL2Inner_smul_left] <;> ring

private lemma complexL2Inner_smul_right [CompactSpace M] (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (c : ℂ) (φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexL2Inner hσ hn φ (c • ψ) = star c * complexL2Inner hσ hn φ ψ := by
  rw [← complexL2Inner_conj_symm, complexL2Inner_smul_left, star_mul', complexL2Inner_conj_symm,
    mul_comm]

private lemma complexL2Inner_self_re_nonneg (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    0 ≤ (complexL2Inner hσ hn φ φ).re :=
  add_nonneg (realL2Inner_self_nonneg hσ hn hn1 (reForm φ))
    (realL2Inner_self_nonneg hσ hn hn1 (imForm φ))

private lemma complexL2Inner_self_eq_zero_iff [CompactSpace M] (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexL2Inner hσ hn φ φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, complexL2Inner_zero_left]⟩
  have hre : realL2Inner hσ hn (reForm φ) (reForm φ) +
      realL2Inner hσ hn (imForm φ) (imForm φ) = 0 := congrArg Complex.re h
  have h1 := realL2Inner_self_nonneg hσ hn hn1 (reForm φ)
  have h2 := realL2Inner_self_nonneg hσ hn hn1 (imForm φ)
  have hr0 : reForm φ = 0 := (realL2Inner_self_eq_zero_iff hσ hn hn1 _).mp (by linarith)
  have hi0 : imForm φ = 0 := (realL2Inner_self_eq_zero_iff hσ hn hn1 _).mp (by linarith)
  rw [smoothForm_eq_ofReal_re_add_I_smul_im φ, hr0, hi0, map_zero, smul_zero, add_zero]

private lemma complexL2Inner_self_re_eq_zero_iff [CompactSpace M] (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (complexL2Inner hσ hn φ φ).re = 0 ↔ φ = 0 := by
  refine ⟨fun hre ↦ ?_, fun h ↦ by rw [h, complexL2Inner_zero_left]; rfl⟩
  have him : (complexL2Inner hσ hn φ φ).im = 0 := by
    simp [complexL2Inner, realL2Inner_comm]
  exact (complexL2Inner_self_eq_zero_iff hσ hn hn1 φ).mp (Complex.ext hre him)

/-- Real alternating derivation along a linear endomorphism `A`. -/
private def realAltDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (A : V →L[ℝ] V) (α : V [⋀^Fin k]→L[ℝ] ℝ) : V [⋀^Fin k]→L[ℝ] ℝ :=
  Complex.reCLM.compContinuousAlternatingMap
    (A.alternatingDerivation (Complex.ofRealCLM.compContinuousAlternatingMap α))

private lemma realAltDeriv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (A : V →L[ℝ] V) (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → V) :
    realAltDeriv A α v = ∑ i, α (Function.update v i (A (v i))) := by
  simp [realAltDeriv, ContinuousLinearMap.alternatingDerivation_apply, map_sum]

private lemma alternatingFormInner_realAltDeriv_left {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {A : V →L[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (realAltDeriv A α) β =
      -alternatingFormInner V k α (realAltDeriv A β) := by
  have heq : ∀ x : ⋀[ℝ]^k V, realAltDeriv A (alternatingFormEquiv V k x) =
      -(alternatingFormEquiv V k (exteriorPower.lieMap k A.toLinearMap x)) := fun x ↦ by
    ext v
    rw [realAltDeriv_apply, ContinuousAlternatingMap.neg_apply, alternatingFormEquiv_apply,
      exteriorPower.inner_lieMap_left hA, _root_.neg_neg, exteriorPower.lieMap_apply_ιMulti,
      inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [alternatingFormEquiv_apply]; rfl
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨y, rfl⟩ := (alternatingFormEquiv V k).surjective β
  rw [heq x, heq y, map_neg, LinearMap.neg_apply, map_neg, _root_.neg_neg,
    alternatingFormInner_alternatingFormEquiv, alternatingFormInner_alternatingFormEquiv,
    exteriorPower.inner_lieMap_left hA, _root_.neg_neg]

/-- Pointwise (and hence `L²`) orthogonality of forms of distinct `(p, q)`-types. -/
private lemma complexL2Inner_eq_zero_of_isOfType_ne (hσ : σ.IsKahler E) {n k p₁ q₁ p₂ q₂ : ℕ}
    (hn : Module.finrank ℂ E = n) {φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold E M) p₁ q₁)
    (hψ : ψ.IsOfType (ofComplexManifold E M) p₂ q₂) (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    complexL2Inner hσ hn φ ψ = 0 := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let J := ofComplexManifold E M
  have hpt : ∀ x : M,
      (⟨alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k ((reForm φ).1 x) ((reForm ψ).1 x) +
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k ((imForm φ).1 x) ((imForm ψ).1 x),
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k ((imForm φ).1 x) ((reForm ψ).1 x) -
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k ((reForm φ).1 x) ((imForm ψ).1 x)⟩ : ℂ) =
        0 := by
    intro x
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
    let V := TangentSpace 𝓘(ℝ, E) x
    let A : V →L[ℝ] V := J.toEndomorphism x
    have hA : ∀ u w : V, ⟪A u, w⟫ = -⟪u, A w⟫ := fun u w ↦ by
      have h1 := hσ.toContMDiffRiemannianMetric_inner x (J x u) w
      have h2 := hσ.toContMDiffRiemannianMetric_inner x u (J x w)
      have h3 := hσ.compatible.invariant.apply x u w
      rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at h2
      change ⟪A u, w⟫ = σ.eval₂ x (J x u) (J x w) at h1
      change ⟪u, A w⟫ = -σ.eval₂ x u w at h2
      change σ.eval₂ x (J x u) (J x w) = σ.eval₂ x u w at h3
      linarith
    have hreD : ∀ η : SmoothForm 𝓘(ℝ, E) M ℂ k,
        (reForm (J.toEndomorphism.alternatingDerivation η)).1 x =
          realAltDeriv A ((reForm η).1 x) := fun η ↦ by
      ext v
      simp only [reForm, realAltDeriv_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        ContMDiffSection.coe_alternatingDerivation, ContinuousLinearMap.alternatingDerivation_apply,
        Complex.reCLM_apply, map_sum, A]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (RoughForm.mapCoeff_apply Complex.reCLM η.1 x _).symm
    have himD : ∀ η : SmoothForm 𝓘(ℝ, E) M ℂ k,
        (imForm (J.toEndomorphism.alternatingDerivation η)).1 x =
          realAltDeriv A ((imForm η).1 x) := fun η ↦ by
      ext v
      simp only [imForm, realAltDeriv_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        ContMDiffSection.coe_alternatingDerivation, ContinuousLinearMap.alternatingDerivation_apply,
        Complex.imCLM_apply, map_sum, A]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (RoughForm.mapCoeff_apply Complex.imCLM η.1 x _).symm
    let pair (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) : ℂ :=
      ⟨alternatingFormInner V k ((reForm α).1 x) ((reForm β).1 x) +
          alternatingFormInner V k ((imForm α).1 x) ((imForm β).1 x),
        alternatingFormInner V k ((imForm α).1 x) ((reForm β).1 x) -
          alternatingFormInner V k ((reForm α).1 x) ((imForm β).1 x)⟩
    have hskew : pair (J.toEndomorphism.alternatingDerivation φ) ψ =
        -pair φ (J.toEndomorphism.alternatingDerivation ψ) := by
      apply Complex.ext <;>
        simp [pair, hreD, himD, alternatingFormInner_realAltDeriv_left hA] <;> ring
    have hsmulL : ∀ (c : ℂ) (α β : SmoothForm 𝓘(ℝ, E) M ℂ k),
        pair (c • α) β = c * pair α β := fun c α β ↦ by
      apply Complex.ext <;>
        simp [pair, reForm_smul_complex, imForm_smul_complex, map_add, map_sub, map_smul] <;> ring
    have hsmulR : ∀ (c : ℂ) (α β : SmoothForm 𝓘(ℝ, E) M ℂ k),
        pair α (c • β) = star c * pair α β := fun c α β ↦ by
      apply Complex.ext <;>
        simp [pair, reForm_smul_complex, imForm_smul_complex, map_add, map_sub, map_smul] <;> ring
    have hφ' := (SmoothForm.isOfType_iff.mp hφ).2
    have hψ' := (SmoothForm.isOfType_iff.mp hψ).2
    rw [hφ', hψ', hsmulL, hsmulR] at hskew
    have hstar : star (((p₂ : ℂ) - (q₂ : ℂ)) * Complex.I) =
        -(((p₂ : ℂ) - (q₂ : ℂ)) * Complex.I) := by
      simp [mul_comm]
    rw [hstar, neg_mul, _root_.neg_neg] at hskew
    have hdiff : (((p₁ : ℂ) - (q₁ : ℂ)) - ((p₂ : ℂ) - (q₂ : ℂ))) * Complex.I * pair φ ψ = 0 := by
      calc (((p₁ : ℂ) - (q₁ : ℂ)) - ((p₂ : ℂ) - (q₂ : ℂ))) * Complex.I * pair φ ψ
          = (((p₁ : ℂ) - (q₁ : ℂ)) * Complex.I) * pair φ ψ -
              (((p₂ : ℂ) - (q₂ : ℂ)) * Complex.I) * pair φ ψ := by ring
        _ = 0 := sub_eq_zero.mpr hskew
    have hneC : (((p₁ : ℂ) - (q₁ : ℂ)) - ((p₂ : ℂ) - (q₂ : ℂ))) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      intro heq
      have h1 : p₁ + q₁ = k := (SmoothForm.isOfType_iff.mp hφ).1
      have h2 : p₂ + q₂ = k := (SmoothForm.isOfType_iff.mp hψ).1
      have hre := congrArg Complex.re heq
      simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
      have hp : p₁ = p₂ := by
        have hnat : (p₁ : ℝ) + (q₂ : ℝ) = (p₂ : ℝ) + (q₁ : ℝ) := by linarith
        have hnat' : p₁ + q₂ = p₂ + q₁ := by exact_mod_cast hnat
        omega
      have hq : q₁ = q₂ := by omega
      exact hne (Prod.ext hp hq)
    exact (mul_eq_zero.mp hdiff).resolve_left hneC
  apply Complex.ext
  · have hre : ∀ x : M,
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k ((reForm φ).1 x) ((reForm ψ).1 x) +
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k ((imForm φ).1 x) ((imForm ψ).1 x) = 0 :=
      fun x ↦ congrArg Complex.re (hpt x)
    simp only [complexL2Inner, realL2Inner, Complex.zero_re]
    have hneg : (fun x : M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
          ((reForm φ).1 x) ((reForm ψ).1 x) • riemannianVolumeForm (kahlerOrientation hn) x) =
        (-1 : ℝ) • (fun x : M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
          ((imForm φ).1 x) ((imForm ψ).1 x) • riemannianVolumeForm (kahlerOrientation hn) x) := by
      funext x; simp only [Pi.smul_apply, smul_smul]
      congr 1; linarith [hre x]
    rw [hneg, integralTopForm_smul]; ring
  · have him : ∀ x : M,
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k ((imForm φ).1 x) ((reForm ψ).1 x) -
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k ((reForm φ).1 x) ((imForm ψ).1 x) = 0 :=
      fun x ↦ congrArg Complex.im (hpt x)
    simp only [complexL2Inner, realL2Inner, Complex.zero_im]
    have heq : (fun x : M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
          ((imForm φ).1 x) ((reForm ψ).1 x) • riemannianVolumeForm (kahlerOrientation hn) x) =
        fun x : M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
          ((reForm φ).1 x) ((imForm ψ).1 x) • riemannianVolumeForm (kahlerOrientation hn) x := by
      funext x; congr 1; linarith [him x]
    rw [heq, sub_self]

/-- Complex `L²`-adjointness of `d` and `d*` on a compact Hausdorff Kähler manifold. -/
private lemma complexL2Inner_mextDeriv_eq_codifferential [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    complexL2Inner hσ hn (mextDerivₗ 𝓘(ℝ, E) k φ) ψ =
      complexL2Inner hσ hn φ (complexCodifferential hσ hn k ψ) := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  by_cases hk : k + 1 ≤ 2 * n
  · have hkl : k + 1 + (2 * n - (k + 1)) = 2 * n := by omega
    have hreal : ∀ (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1)),
        realL2Inner hσ hn (mextDerivₗ 𝓘(ℝ, E) k α) β =
          realL2Inner hσ hn α (SmoothForm.codifferential (kahlerOrientation (M := M) hn) hkl β) :=
      fun α β ↦ SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential
        (kahlerOrientation (M := M) hn) hkl α β (.inl (by simp [compactlySupportedForms_eq_top]))
    apply Complex.ext
    · simp only [complexL2Inner, ← mextDerivₗ_reForm, ← mextDerivₗ_imForm,
        reForm_complexCodifferential hσ hn hkl, imForm_complexCodifferential hσ hn hkl, hreal]
    · simp only [complexL2Inner, ← mextDerivₗ_reForm, ← mextDerivₗ_imForm,
        reForm_complexCodifferential hσ hn hkl, imForm_complexCodifferential hσ hn hkl, hreal]
  · have hfr : Module.finrank ℝ E < k + 1 := by
      rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hn]; omega
    rw [SmoothForm.eq_zero_of_finrank_lt hfr ψ, map_zero, complexL2Inner_zero_right,
      complexL2Inner_zero_right]

/-- Complex `L²`-adjointness of `∂` and `∂*` on a compact Hausdorff Kähler manifold. -/
private lemma complexL2Inner_del_eq_delStar [CompactSpace M] [T2Space M] (hσ : σ.IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    complexL2Inner hσ hn ((ofComplexManifold E M).del φ) ψ =
      complexL2Inner hσ hn φ (delStar hσ hn k ψ) := by
  let J := ofComplexManifold E M
  have htype : ∀ {p q r s : ℕ} {α : SmoothForm 𝓘(ℝ, E) M ℂ k}
      {β : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)},
      α.IsOfType J p q → β.IsOfType J r s →
      complexL2Inner hσ hn (J.del α) β = complexL2Inner hσ hn α (delStar hσ hn k β) := by
    intro p q r s α β hα hβ
    by_cases hrs : (r, s) = (p + 1, q)
    · rcases Prod.mk.inj hrs with ⟨rfl, rfl⟩
      have hd := complexL2Inner_mextDeriv_eq_codifferential hσ hn α β
      rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
        complexCodifferential_eq_delStar_add_delBarStar,
        complexL2Inner_add_left, complexL2Inner_add_right] at hd
      have h1 : complexL2Inner hσ hn (J.delBar α) β = 0 :=
        complexL2Inner_eq_zero_of_isOfType_ne hσ hn hα.delBar hβ (by simp)
      have h2 : complexL2Inner hσ hn α (delBarStar hσ hn k β) = 0 := by
        cases s with
        | zero =>
          rw [delBarStar_eq_zero_of_isOfType_zero hσ hn hβ, complexL2Inner_zero_right]
        | succ s' =>
          exact complexL2Inner_eq_zero_of_isOfType_ne hσ hn hα (isOfType_delBarStar hσ hn hβ)
            (by simp)
      rw [h1, h2, add_zero, add_zero] at hd; exact hd
    · have h1 : complexL2Inner hσ hn (J.del α) β = 0 :=
        complexL2Inner_eq_zero_of_isOfType_ne hσ hn hα.del hβ (fun h ↦ hrs h.symm)
      have h2 : complexL2Inner hσ hn α (delStar hσ hn k β) = 0 := by
        cases r with
        | zero =>
          rw [delStar_eq_zero_of_isOfType_zero hσ hn hβ, complexL2Inner_zero_right]
        | succ r' =>
          refine complexL2Inner_eq_zero_of_isOfType_ne hσ hn hα (isOfType_delStar hσ hn hβ) ?_
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hrs rfl
      rw [h1, h2]
  rw [← J.sum_typeProjection φ, map_sum]
  have hL : ∀ s : Finset (ℕ × ℕ),
      complexL2Inner hσ hn (∑ pq ∈ s, J.del (J.typeProjection pq.1 pq.2 φ)) ψ =
        ∑ pq ∈ s, complexL2Inner hσ hn (J.del (J.typeProjection pq.1 pq.2 φ)) ψ := fun s ↦
    map_sum (AddMonoidHom.mk' (fun x ↦ complexL2Inner hσ hn x ψ)
      (fun x y ↦ complexL2Inner_add_left hσ hn x y ψ)) _ s
  have hR : ∀ s : Finset (ℕ × ℕ),
      complexL2Inner hσ hn (∑ pq ∈ s, J.typeProjection pq.1 pq.2 φ) (delStar hσ hn k ψ) =
        ∑ pq ∈ s, complexL2Inner hσ hn (J.typeProjection pq.1 pq.2 φ) (delStar hσ hn k ψ) :=
    fun s ↦ map_sum (AddMonoidHom.mk' (fun x ↦ complexL2Inner hσ hn x (delStar hσ hn k ψ))
      (fun x y ↦ complexL2Inner_add_left hσ hn x y _)) _ s
  rw [hL, hR]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hα := J.isOfType_typeProjection (Finset.mem_antidiagonal.mp hpq) φ
  rw [← J.sum_typeProjection ψ, map_sum]
  have hL2 : ∀ s : Finset (ℕ × ℕ),
      complexL2Inner hσ hn (J.del (J.typeProjection pq.1 pq.2 φ))
          (∑ rs ∈ s, J.typeProjection rs.1 rs.2 ψ) =
        ∑ rs ∈ s, complexL2Inner hσ hn (J.del (J.typeProjection pq.1 pq.2 φ))
          (J.typeProjection rs.1 rs.2 ψ) := fun s ↦
    map_sum (AddMonoidHom.mk' (fun y ↦ complexL2Inner hσ hn _ y)
      (fun y₁ y₂ ↦ complexL2Inner_add_right hσ hn _ y₁ y₂)) _ s
  have hR2 : ∀ s : Finset (ℕ × ℕ),
      complexL2Inner hσ hn (J.typeProjection pq.1 pq.2 φ)
          (∑ rs ∈ s, delStar hσ hn k (J.typeProjection rs.1 rs.2 ψ)) =
        ∑ rs ∈ s, complexL2Inner hσ hn (J.typeProjection pq.1 pq.2 φ)
          (delStar hσ hn k (J.typeProjection rs.1 rs.2 ψ)) := fun s ↦
    map_sum (AddMonoidHom.mk' (fun y ↦ complexL2Inner hσ hn _ y)
      (fun y₁ y₂ ↦ complexL2Inner_add_right hσ hn _ y₁ y₂)) _ s
  rw [hL2, hR2]
  exact Finset.sum_congr rfl fun rs hrs ↦
    htype hα (J.isOfType_typeProjection (Finset.mem_antidiagonal.mp hrs) ψ)

/-- Complex `L²`-adjointness of `∂̄` and `∂̄*` on a compact Hausdorff Kähler manifold. -/
private lemma complexL2Inner_delBar_eq_delBarStar [CompactSpace M] [T2Space M] (hσ : σ.IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    complexL2Inner hσ hn ((ofComplexManifold E M).delBar φ) ψ =
      complexL2Inner hσ hn φ (delBarStar hσ hn k ψ) := by
  have hd := complexL2Inner_mextDeriv_eq_codifferential hσ hn φ ψ
  have hdel := complexL2Inner_del_eq_delStar hσ hn φ ψ
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
    complexCodifferential_eq_delStar_add_delBarStar,
    complexL2Inner_add_left, complexL2Inner_add_right, hdel] at hd
  exact add_left_cancel hd

private lemma complexL2Inner_delStar_left [CompactSpace M] [T2Space M] (hσ : σ.IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1))
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexL2Inner hσ hn (delStar hσ hn k ψ) φ =
      complexL2Inner hσ hn ψ ((ofComplexManifold E M).del φ) := by
  rw [← complexL2Inner_conj_symm, ← complexL2Inner_del_eq_delStar, complexL2Inner_conj_symm]

private lemma complexL2Inner_delBarStar_left [CompactSpace M] [T2Space M] (hσ : σ.IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1))
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexL2Inner hσ hn (delBarStar hσ hn k ψ) φ =
      complexL2Inner hσ hn ψ ((ofComplexManifold E M).delBar φ) := by
  rw [← complexL2Inner_conj_symm, ← complexL2Inner_delBar_eq_delBarStar, complexL2Inner_conj_symm]

/-- On a compact Hausdorff Kähler manifold of positive dimension, every `Δ_d`-harmonic form is
`∂`-closed and `∂̄`-closed. -/
private lemma del_and_delBar_eq_zero_of_harmonic [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {h : SmoothForm 𝓘(ℝ, E) M ℂ k} (hh : complexHodgeLaplacian hσ hn k h = 0) :
    (ofComplexManifold E M).del h = 0 ∧ (ofComplexManifold E M).delBar h = 0 := by
  have hdel : delLaplacian hσ hn k h = 0 := by
    rw [complexHodgeLaplacian_eq_two_mul_delLaplacian] at hh
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
  have hbar : delBarLaplacian hσ hn k h = 0 := by
    rw [← delLaplacian_eq_delBarLaplacian]; exact hdel
  constructor
  · have hip : complexL2Inner hσ hn (delLaplacian hσ hn k h) h = 0 := by
      rw [hdel, complexL2Inner_zero_left]
    cases k with
    | zero =>
      rw [delLaplacian_zero, complexL2Inner_delStar_left] at hip
      exact (complexL2Inner_self_eq_zero_iff hσ hn hn1 _).mp hip
    | succ k' =>
      rw [delLaplacian_succ, complexL2Inner_add_left, complexL2Inner_delStar_left,
        complexL2Inner_del_eq_delStar] at hip
      have hre : (complexL2Inner hσ hn (delStar hσ hn k' h) (delStar hσ hn k' h)).re +
          (complexL2Inner hσ hn ((ofComplexManifold E M).del h)
            ((ofComplexManifold E M).del h)).re = 0 := by
        simpa using congrArg Complex.re hip
      have h1 := complexL2Inner_self_re_nonneg hσ hn hn1 (delStar hσ hn k' h)
      have h2 := complexL2Inner_self_re_nonneg hσ hn hn1 ((ofComplexManifold E M).del h)
      exact (complexL2Inner_self_re_eq_zero_iff hσ hn hn1 _).mp (by linarith)
  · have hip : complexL2Inner hσ hn (delBarLaplacian hσ hn k h) h = 0 := by
      rw [hbar, complexL2Inner_zero_left]
    cases k with
    | zero =>
      rw [delBarLaplacian_zero, complexL2Inner_delBarStar_left] at hip
      exact (complexL2Inner_self_eq_zero_iff hσ hn hn1 _).mp hip
    | succ k' =>
      rw [delBarLaplacian_succ, complexL2Inner_add_left, complexL2Inner_delBarStar_left,
        complexL2Inner_delBar_eq_delBarStar] at hip
      have hre : (complexL2Inner hσ hn (delBarStar hσ hn k' h) (delBarStar hσ hn k' h)).re +
          (complexL2Inner hσ hn ((ofComplexManifold E M).delBar h)
            ((ofComplexManifold E M).delBar h)).re = 0 := by
        simpa using congrArg Complex.re hip
      have h1 := complexL2Inner_self_re_nonneg hσ hn hn1 (delBarStar hσ hn k' h)
      have h2 := complexL2Inner_self_re_nonneg hσ hn hn1 ((ofComplexManifold E M).delBar h)
      exact (complexL2Inner_self_re_eq_zero_iff hσ hn hn1 _).mp (by linarith)

/-- On a compact Hausdorff Kähler manifold of positive dimension, every `Δ_d`-harmonic
`(k + 1)`-form is `∂*`-closed and `∂̄*`-closed. -/
private lemma delStar_and_delBarStar_eq_zero_of_harmonic [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {h : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)} (hh : complexHodgeLaplacian hσ hn (k + 1) h = 0) :
    delStar hσ hn k h = 0 ∧ delBarStar hσ hn k h = 0 := by
  have hdel : delLaplacian hσ hn (k + 1) h = 0 := by
    rw [complexHodgeLaplacian_eq_two_mul_delLaplacian] at hh
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
  have hbar : delBarLaplacian hσ hn (k + 1) h = 0 := by
    rw [← delLaplacian_eq_delBarLaplacian]; exact hdel
  constructor
  · have hip : complexL2Inner hσ hn (delLaplacian hσ hn (k + 1) h) h = 0 := by
      rw [hdel, complexL2Inner_zero_left]
    rw [delLaplacian_succ, complexL2Inner_add_left, complexL2Inner_delStar_left,
      complexL2Inner_del_eq_delStar] at hip
    have hre : (complexL2Inner hσ hn (delStar hσ hn k h) (delStar hσ hn k h)).re +
        (complexL2Inner hσ hn ((ofComplexManifold E M).del h)
          ((ofComplexManifold E M).del h)).re = 0 := by
      simpa using congrArg Complex.re hip
    have h1 := complexL2Inner_self_re_nonneg hσ hn hn1 (delStar hσ hn k h)
    have h2 := complexL2Inner_self_re_nonneg hσ hn hn1 ((ofComplexManifold E M).del h)
    exact (complexL2Inner_self_re_eq_zero_iff hσ hn hn1 _).mp (by linarith)
  · have hip : complexL2Inner hσ hn (delBarLaplacian hσ hn (k + 1) h) h = 0 := by
      rw [hbar, complexL2Inner_zero_left]
    rw [delBarLaplacian_succ, complexL2Inner_add_left, complexL2Inner_delBarStar_left,
      complexL2Inner_delBar_eq_delBarStar] at hip
    have hre : (complexL2Inner hσ hn (delBarStar hσ hn k h) (delBarStar hσ hn k h)).re +
        (complexL2Inner hσ hn ((ofComplexManifold E M).delBar h)
          ((ofComplexManifold E M).delBar h)).re = 0 := by
      simpa using congrArg Complex.re hip
    have h1 := complexL2Inner_self_re_nonneg hσ hn hn1 (delBarStar hσ hn k h)
    have h2 := complexL2Inner_self_re_nonneg hσ hn hn1 ((ofComplexManifold E M).delBar h)
    exact (complexL2Inner_self_re_eq_zero_iff hσ hn hn1 _).mp (by linarith)

end ComplexHodgeTheory

/-! ### Part 3: Compact Kähler $\partial\bar{\partial}$-Lemma -/

section DdbarLemma

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

omit [FiniteDimensional ℂ E] in
/-- Extracting the `(p, 0)`-projection kills every `∂̄`-exact form. -/
private lemma typeProjection_zero_right_delBar {p k : ℕ}
    (β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (ofComplexManifold E M).typeProjection p 0 ((ofComplexManifold E M).delBar β) = 0 := by
  let J := ofComplexManifold E M
  rw [← J.sum_typeProjection β, map_sum, map_sum]
  refine Finset.sum_eq_zero fun rs hrs ↦ ?_
  exact (J.isOfType_typeProjection (Finset.mem_antidiagonal.mp hrs) β).delBar.typeProjection_of_ne
    (by simp)

omit [FiniteDimensional ℂ E] in
/-- Extracting the `(0, q)`-projection kills every `∂`-exact form. -/
private lemma typeProjection_zero_left_del {q k : ℕ}
    (β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (ofComplexManifold E M).typeProjection 0 q ((ofComplexManifold E M).del β) = 0 := by
  let J := ofComplexManifold E M
  rw [← J.sum_typeProjection β, map_sum, map_sum]
  refine Finset.sum_eq_zero fun rs hrs ↦ ?_
  exact (J.isOfType_typeProjection (Finset.mem_antidiagonal.mp hrs) β).del.typeProjection_of_ne
    (by simp)

omit [FiniteDimensional ℂ E] in
/-- Projecting `∂(∂̄ γ)` onto bidegree `(p + 1, q + 1)` equals `∂(∂̄ (π_{p, q} γ))`. -/
private lemma typeProjection_del_delBar {p q : ℕ}
    (γ : SmoothForm 𝓘(ℝ, E) M ℂ (p + q)) :
    (ofComplexManifold E M).typeProjection (p + 1) (q + 1)
        ((ofComplexManifold E M).del ((ofComplexManifold E M).delBar γ)) =
      (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar ((ofComplexManifold E M).typeProjection p q γ)) := by
  let J := ofComplexManifold E M
  conv_lhs => rw [← J.sum_typeProjection γ]
  rw [map_sum, map_sum, map_sum]
  have hmem : (p, q) ∈ Finset.antidiagonal (p + q) := Finset.mem_antidiagonal.mpr rfl
  rw [Finset.sum_eq_single (p, q)]
  · exact (J.isOfType_typeProjection rfl γ).delBar.del.typeProjection_self
  · intro rs hrs hne
    have htype := (J.isOfType_typeProjection (Finset.mem_antidiagonal.mp hrs) γ).delBar.del
    refine htype.typeProjection_of_ne ?_
    intro heq
    rcases Prod.mk.inj heq with ⟨hp, hq⟩
    exact hne (Prod.ext (Nat.succ.inj hp).symm (Nat.succ.inj hq).symm)
  · intro hnot; exact (hnot hmem).elim

/-- **Pure-form `∂`-exact + `∂̄`-closed step**: on a compact Hausdorff Kähler manifold of dimension
`n ≥ 1`, any `∂̄`-closed `∂`-exact `(k + 1)`-form is `∂̄`-exact; moreover, when `k = m + 1`, it lies
in the image of `∂ ∘ ∂̄`. -/
private lemma delBar_exact_of_del_exact_of_delBar_closed [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hk : k + 1 ≤ 2 * n) {φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    {α : SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ = (ofComplexManifold E M).del α)
    (hbar : (ofComplexManifold E M).delBar φ = 0) :
    ∃ β : SmoothForm 𝓘(ℝ, E) M ℂ k, φ = (ofComplexManifold E M).delBar β := by
  let J := ofComplexManifold E M
  obtain ⟨h, η, hh, hdecomp⟩ := exists_complexHodgeDecomposition hσ hn hn1 hk φ
  have hhh : complexL2Inner hσ hn h h = 0 := by
    have h1 : complexL2Inner hσ hn h φ = 0 := by
      rw [hφ, ← complexL2Inner_delStar_left,
        (delStar_and_delBarStar_eq_zero_of_harmonic hσ hn hn1 hh).1, complexL2Inner_zero_left]
    have h2 : complexL2Inner hσ hn h (complexHodgeLaplacian hσ hn (k + 1) η) = 0 := by
      rw [complexHodgeLaplacian_eq_two_mul_delBarLaplacian, complexL2Inner_smul_right,
        delBarLaplacian_succ, complexL2Inner_add_right, ← complexL2Inner_delBar_eq_delBarStar,
        ← complexL2Inner_delBarStar_left,
        (delStar_and_delBarStar_eq_zero_of_harmonic hσ hn hn1 hh).2,
        (del_and_delBar_eq_zero_of_harmonic hσ hn hn1 hh).2,
        complexL2Inner_zero_left, complexL2Inner_zero_left, add_zero, mul_zero]
    rw [hdecomp, complexL2Inner_add_right, h2, add_zero] at h1; exact h1
  have hh0 : h = 0 := (complexL2Inner_self_eq_zero_iff hσ hn hn1 h).mp hhh
  rw [hh0, zero_add, complexHodgeLaplacian_eq_two_mul_delBarLaplacian, ← map_smul,
    delBarLaplacian_succ] at hdecomp
  set η2 := (2 : ℂ) • η
  have hbar_rest : J.delBar (delBarStar hσ hn (k + 1) (J.delBar η2)) = 0 := by
    rw [hdecomp, map_add, delBar_delBar_ofComplexManifold, zero_add] at hbar; exact hbar
  have hrest0 : delBarStar hσ hn (k + 1) (J.delBar η2) = 0 := by
    refine (complexL2Inner_self_eq_zero_iff hσ hn hn1 _).mp ?_
    rw [← complexL2Inner_delBar_eq_delBarStar, hbar_rest, complexL2Inner_zero_left]
  rw [hrest0, add_zero] at hdecomp
  exact ⟨delBarStar hσ hn k η2, hdecomp⟩

/-- **Pure-form `∂∂̄`-exactness from `∂`-exact + `∂̄`-closed** in degree `m + 2`. -/
private lemma del_delBar_exact_of_del_exact_of_delBar_closed [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n m : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hm : m + 2 ≤ 2 * n) {φ : SmoothForm 𝓘(ℝ, E) M ℂ (m + 2)}
    {α : SmoothForm 𝓘(ℝ, E) M ℂ (m + 1)} (hφ : φ = (ofComplexManifold E M).del α)
    (hbar : (ofComplexManifold E M).delBar φ = 0) :
    ∃ γ : SmoothForm 𝓘(ℝ, E) M ℂ m,
      φ = (ofComplexManifold E M).del ((ofComplexManifold E M).delBar γ) := by
  let J := ofComplexManifold E M
  obtain ⟨β, hβ⟩ := delBar_exact_of_del_exact_of_delBar_closed hσ hn hn1 hm hφ hbar
  obtain ⟨h', ξ, hh', hdecomp⟩ :=
    exists_complexHodgeDecomposition hσ hn hn1 (by omega : m + 1 ≤ 2 * n) β
  rw [complexHodgeLaplacian_eq_two_mul_delLaplacian, ← map_smul, delLaplacian_succ] at hdecomp
  set ξ2 := (2 : ℂ) • ξ
  have hφ_eq : φ = J.delBar (J.del (delStar hσ hn m ξ2)) +
      J.delBar (delStar hσ hn (m + 1) (J.del ξ2)) := by
    rw [hβ, hdecomp, map_add, map_add, (del_and_delBar_eq_zero_of_harmonic hσ hn hn1 hh').2,
      zero_add]
  have hanti : J.delBar (delStar hσ hn (m + 1) (J.del ξ2)) =
      -delStar hσ hn (m + 2) (J.delBar (J.del ξ2)) :=
    eq_neg_of_add_eq_zero_left (delBar_delStar_add_delStar_delBar hσ hn (m + 1) (J.del ξ2))
  have hcomm : J.delBar (J.del (delStar hσ hn m ξ2)) =
      -J.del (J.delBar (delStar hσ hn m ξ2)) := delBar_del_ofComplexManifold _
  have hterm_exact : delStar hσ hn (m + 2) (J.delBar (J.del ξ2)) =
      J.del (-α - J.delBar (delStar hσ hn m ξ2)) := by
    rw [hanti, hcomm] at hφ_eq
    rw [map_sub, map_neg, ← hφ]
    rw [hφ_eq]; abel
  have hterm0 : delStar hσ hn (m + 2) (J.delBar (J.del ξ2)) = 0 := by
    refine (complexL2Inner_self_eq_zero_iff hσ hn hn1 _).mp ?_
    calc complexL2Inner hσ hn (delStar hσ hn (m + 2) (J.delBar (J.del ξ2)))
          (delStar hσ hn (m + 2) (J.delBar (J.del ξ2)))
        = complexL2Inner hσ hn (J.del (-α - J.delBar (delStar hσ hn m ξ2)))
            (delStar hσ hn (m + 2) (J.delBar (J.del ξ2))) := by rw [hterm_exact]
      _ = complexL2Inner hσ hn (-α - J.delBar (delStar hσ hn m ξ2))
            (delStar hσ hn (m + 1) (delStar hσ hn (m + 2) (J.delBar (J.del ξ2)))) :=
          complexL2Inner_del_eq_delStar hσ hn _ _
      _ = 0 := by rw [delStar_delStar, complexL2Inner_zero_right]
  rw [hanti, hterm0, neg_zero, add_zero, hcomm] at hφ_eq
  refine ⟨-delStar hσ hn m ξ2, ?_⟩
  rw [map_neg, map_neg]; exact hφ_eq

/-- **Pure-form `∂`-exactness from `∂̄`-exact + `∂`-closed** in degree `k + 1`. -/
private lemma del_exact_of_delBar_exact_of_del_closed [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hk : k + 1 ≤ 2 * n) {φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    {α : SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ = (ofComplexManifold E M).delBar α)
    (hdel : (ofComplexManifold E M).del φ = 0) :
    ∃ β : SmoothForm 𝓘(ℝ, E) M ℂ k, φ = (ofComplexManifold E M).del β := by
  let J := ofComplexManifold E M
  obtain ⟨h, η, hh, hdecomp⟩ := exists_complexHodgeDecomposition hσ hn hn1 hk φ
  have hhh : complexL2Inner hσ hn h h = 0 := by
    have h1 : complexL2Inner hσ hn h φ = 0 := by
      rw [hφ, ← complexL2Inner_delBarStar_left,
        (delStar_and_delBarStar_eq_zero_of_harmonic hσ hn hn1 hh).2, complexL2Inner_zero_left]
    have h2 : complexL2Inner hσ hn h (complexHodgeLaplacian hσ hn (k + 1) η) = 0 := by
      rw [complexHodgeLaplacian_eq_two_mul_delLaplacian, complexL2Inner_smul_right,
        delLaplacian_succ, complexL2Inner_add_right, ← complexL2Inner_del_eq_delStar,
        ← complexL2Inner_delStar_left,
        (delStar_and_delBarStar_eq_zero_of_harmonic hσ hn hn1 hh).1,
        (del_and_delBar_eq_zero_of_harmonic hσ hn hn1 hh).1,
        complexL2Inner_zero_left, complexL2Inner_zero_left, add_zero, mul_zero]
    rw [hdecomp, complexL2Inner_add_right, h2, add_zero] at h1; exact h1
  have hh0 : h = 0 := (complexL2Inner_self_eq_zero_iff hσ hn hn1 h).mp hhh
  rw [hh0, zero_add, complexHodgeLaplacian_eq_two_mul_delLaplacian, ← map_smul,
    delLaplacian_succ] at hdecomp
  set η2 := (2 : ℂ) • η
  have hdel_rest : J.del (delStar hσ hn (k + 1) (J.del η2)) = 0 := by
    rw [hdecomp, map_add, del_del_ofComplexManifold, zero_add] at hdel; exact hdel
  have hrest0 : delStar hσ hn (k + 1) (J.del η2) = 0 := by
    refine (complexL2Inner_self_eq_zero_iff hσ hn hn1 _).mp ?_
    rw [← complexL2Inner_del_eq_delStar, hdel_rest, complexL2Inner_zero_left]
  rw [hrest0, add_zero] at hdecomp
  exact ⟨delStar hσ hn k η2, hdecomp⟩

/-- **Pure-form `∂∂̄`-exactness from `∂̄`-exact + `∂`-closed** in degree `m + 2`. -/
private lemma del_delBar_exact_of_delBar_exact_of_del_closed [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n m : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hm : m + 2 ≤ 2 * n) {φ : SmoothForm 𝓘(ℝ, E) M ℂ (m + 2)}
    {α : SmoothForm 𝓘(ℝ, E) M ℂ (m + 1)} (hφ : φ = (ofComplexManifold E M).delBar α)
    (hdel : (ofComplexManifold E M).del φ = 0) :
    ∃ γ : SmoothForm 𝓘(ℝ, E) M ℂ m,
      φ = (ofComplexManifold E M).del ((ofComplexManifold E M).delBar γ) := by
  let J := ofComplexManifold E M
  obtain ⟨β, hβ⟩ := del_exact_of_delBar_exact_of_del_closed hσ hn hn1 hm hφ hdel
  obtain ⟨h', ξ, hh', hdecomp⟩ :=
    exists_complexHodgeDecomposition hσ hn hn1 (by omega : m + 1 ≤ 2 * n) β
  rw [complexHodgeLaplacian_eq_two_mul_delBarLaplacian, ← map_smul, delBarLaplacian_succ] at hdecomp
  set ξ2 := (2 : ℂ) • ξ
  have hφ_eq : φ = J.del (J.delBar (delBarStar hσ hn m ξ2)) +
      J.del (delBarStar hσ hn (m + 1) (J.delBar ξ2)) := by
    rw [hβ, hdecomp, map_add, map_add, (del_and_delBar_eq_zero_of_harmonic hσ hn hn1 hh').1,
      zero_add]
  have hanti : J.del (delBarStar hσ hn (m + 1) (J.delBar ξ2)) =
      -delBarStar hσ hn (m + 2) (J.del (J.delBar ξ2)) :=
    eq_neg_of_add_eq_zero_left (del_delBarStar_add_delBarStar_del hσ hn (m + 1) (J.delBar ξ2))
  have hcomm : J.del (J.delBar (delBarStar hσ hn m ξ2)) =
      -J.delBar (J.del (delBarStar hσ hn m ξ2)) := by
    rw [delBar_del_ofComplexManifold, _root_.neg_neg]
  have hterm_exact : delBarStar hσ hn (m + 2) (J.del (J.delBar ξ2)) =
      J.delBar (-α - J.del (delBarStar hσ hn m ξ2)) := by
    rw [hanti, hcomm] at hφ_eq
    rw [map_sub, map_neg, ← hφ]
    rw [hφ_eq]; abel
  have hterm0 : delBarStar hσ hn (m + 2) (J.del (J.delBar ξ2)) = 0 := by
    refine (complexL2Inner_self_eq_zero_iff hσ hn hn1 _).mp ?_
    calc complexL2Inner hσ hn (delBarStar hσ hn (m + 2) (J.del (J.delBar ξ2)))
          (delBarStar hσ hn (m + 2) (J.del (J.delBar ξ2)))
        = complexL2Inner hσ hn (J.delBar (-α - J.del (delBarStar hσ hn m ξ2)))
            (delBarStar hσ hn (m + 2) (J.del (J.delBar ξ2))) := by rw [hterm_exact]
      _ = complexL2Inner hσ hn (-α - J.del (delBarStar hσ hn m ξ2))
            (delBarStar hσ hn (m + 1) (delBarStar hσ hn (m + 2) (J.del (J.delBar ξ2)))) :=
          complexL2Inner_delBar_eq_delBarStar hσ hn _ _
      _ = 0 := by rw [delBarStar_delBarStar, complexL2Inner_zero_right]
  rw [hanti, hterm0, neg_zero, add_zero] at hφ_eq
  exact ⟨delBarStar hσ hn m ξ2, hφ_eq⟩

/-- **Compact Kähler $\partial\bar{\partial}$-Lemma** (Deligne–Griffiths–Morgan–Sullivan 1975,
Lemma 5.11; Voisin 2002, Proposition 6.17): every compact Hausdorff complex manifold admitting a
smooth Kähler form satisfies the global $\partial\bar{\partial}$-lemma `IsDdbarManifold E M`. -/
theorem isDdbarManifold_of_isKahler [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) : TauCeti.IsDdbarManifold E M := by
  let n := Module.finrank ℂ E
  have hn : Module.finrank ℂ E = n := rfl
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have : Subsingleton E := Module.finrank_zero_iff.mp (hn.trans hn0)
    exact TauCeti.isDdbarManifold_of_subsingleton
  have hn1 : 1 ≤ n := hn_pos
  have hfr : Module.finrank ℝ E = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hn]
  let J := ofComplexManifold E M
  refine TauCeti.IsDdbarManifold.of_delExact_delBarExact (fun p q ↦ ?_) (fun p q ↦ ?_)
  · refine le_antisymm (fun φ hφ ↦ ?_)
      (le_inf (BottChern.exactForms_le_closedForms p q)
        (BottChern.exactForms_le_delExactForms p q))
    rw [Submodule.mem_inf] at hφ
    cases p with
    | zero =>
      rw [Aeppli.delExactForms_zero, Submodule.mem_bot] at hφ; rw [hφ.2]; exact zero_mem _
    | succ p' =>
      by_cases hdeg : p' + 1 + q ≤ 2 * n
      · rcases (Aeppli.mem_delExactForms_succ p' q φ).mp hφ.2 with ⟨α, hα⟩
        have hbar : J.delBar φ.1 = 0 := ((BottChern.mem_closedForms (p' + 1) q φ).mp hφ.1).2
        have hcast : p' + 1 + q = (p' + q) + 1 := by omega
        let φ' := LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) hcast φ.1
        have hφ'_del : φ' = J.del α.1 := by
          have h1 := congrArg Subtype.val hα
          rw [SmoothAlmostComplexStructure.coe_delType] at h1
          dsimp only [φ']; rw [← h1, SmoothForm.cast_cast]; rfl
        have hφ'_bar : J.delBar φ' = 0 := by
          dsimp only [φ']; rw [J.delBar_cast, hbar, LinearEquiv.map_zero]
        cases q with
        | zero =>
          obtain ⟨β, hβ⟩ := delBar_exact_of_del_exact_of_delBar_closed hσ hn hn1 (by omega)
            hφ'_del hφ'_bar
          have hφ0 : φ.1 = 0 := by
            have htype := (J.mem_typeForms (p' + 1) 0 φ.1).mp φ.2
            have hφ_eq : φ.1 = J.delBar (LinearEquiv.cast (R := ℝ)
                (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) (by omega) β) := by
              rw [J.delBar_cast, ← hβ]
              dsimp only [φ']; rw [SmoothForm.cast_cast]; rfl
            rw [← htype.typeProjection_self, hφ_eq, typeProjection_zero_right_delBar]
          rw [show φ = 0 from Subtype.ext hφ0]; exact zero_mem _
        | succ q' =>
          have hcast2 : p' + 1 + (q' + 1) = (p' + q') + 2 := by omega
          let φ'' := LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) hcast2 φ.1
          let α'' := LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d)
            (by omega : p' + (q' + 1) = (p' + q') + 1) α.1
          have hφ''_del : φ'' = J.del α'' := by
            have h1 := congrArg Subtype.val hα
            rw [SmoothAlmostComplexStructure.coe_delType] at h1
            dsimp only [φ'', α'']
            rw [J.del_cast, ← h1, SmoothForm.cast_cast]
          have hφ''_bar : J.delBar φ'' = 0 := by
            dsimp only [φ'']; rw [J.delBar_cast, hbar, LinearEquiv.map_zero]
          obtain ⟨γ, hγ⟩ := del_delBar_exact_of_del_exact_of_delBar_closed hσ hn hn1 (by omega)
            hφ''_del hφ''_bar
          refine (BottChern.mem_exactForms_succ_succ p' q' φ).mpr
            ⟨⟨J.typeProjection p' q' γ, (J.mem_typeForms p' q' _).mpr
              (J.isOfType_typeProjection rfl γ)⟩, ?_⟩
          apply Subtype.ext
          rw [coe_delDelBarType]
          have hφ''_type : φ''.IsOfType J (p' + 1) (q' + 1) :=
            ((J.mem_typeForms (p' + 1) (q' + 1) φ.1).mp φ.2).cast hcast2
          have hproj : φ'' = J.del (J.delBar (J.typeProjection p' q' γ)) := by
            rw [← hφ''_type.typeProjection_self, hγ, typeProjection_del_delBar]
          rw [← hproj]; dsimp only [φ'']; rw [SmoothForm.cast_cast]; rfl
      · have h0 : φ = 0 := Subtype.ext (SmoothForm.eq_zero_of_finrank_lt (by omega) φ.1)
        rw [h0]; exact zero_mem _
  · refine le_antisymm (fun φ hφ ↦ ?_)
      (le_inf (BottChern.exactForms_le_closedForms p q)
        (BottChern.exactForms_le_delBarExactForms p q))
    rw [Submodule.mem_inf] at hφ
    cases q with
    | zero =>
      rw [Aeppli.delBarExactForms_zero, Submodule.mem_bot] at hφ; rw [hφ.2]; exact zero_mem _
    | succ q' =>
      by_cases hdeg : p + (q' + 1) ≤ 2 * n
      · rcases (Aeppli.mem_delBarExactForms_succ p q' φ).mp hφ.2 with ⟨α, hα⟩
        have hdel : J.del φ.1 = 0 := ((BottChern.mem_closedForms p (q' + 1) φ).mp hφ.1).1
        have hφ_bar : φ.1 = J.delBar α.1 := by
          have h1 := congrArg Subtype.val hα
          rw [SmoothAlmostComplexStructure.coe_delBarType] at h1; exact h1.symm
        cases p with
        | zero =>
          obtain ⟨β, hβ⟩ := del_exact_of_delBar_exact_of_del_closed hσ hn hn1 (by omega)
            hφ_bar hdel
          have hφ0 : φ.1 = 0 := by
            have htype := (J.mem_typeForms 0 (q' + 1) φ.1).mp φ.2
            rw [← htype.typeProjection_self, hβ, typeProjection_zero_left_del]
          rw [show φ = 0 from Subtype.ext hφ0]; exact zero_mem _
        | succ p' =>
          have hcast2 : p' + 1 + (q' + 1) = (p' + q') + 2 := by omega
          let φ'' := LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) hcast2 φ.1
          let α'' := LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d)
            (by omega : p' + 1 + q' = (p' + q') + 1) α.1
          have hφ''_bar : φ'' = J.delBar α'' := by
            dsimp only [φ'', α'']; rw [J.delBar_cast, ← hφ_bar]
          have hφ''_del : J.del φ'' = 0 := by
            dsimp only [φ'']; rw [J.del_cast, hdel, LinearEquiv.map_zero]
          obtain ⟨γ, hγ⟩ := del_delBar_exact_of_delBar_exact_of_del_closed hσ hn hn1 (by omega)
            hφ''_bar hφ''_del
          refine (BottChern.mem_exactForms_succ_succ p' q' φ).mpr
            ⟨⟨J.typeProjection p' q' γ, (J.mem_typeForms p' q' _).mpr
              (J.isOfType_typeProjection rfl γ)⟩, ?_⟩
          apply Subtype.ext
          rw [coe_delDelBarType]
          have hφ''_type : φ''.IsOfType J (p' + 1) (q' + 1) :=
            ((J.mem_typeForms (p' + 1) (q' + 1) φ.1).mp φ.2).cast hcast2
          have hproj : φ'' = J.del (J.delBar (J.typeProjection p' q' γ)) := by
            rw [← hφ''_type.typeProjection_self, hγ, typeProjection_del_delBar]
          rw [← hproj]; dsimp only [φ'']; rw [SmoothForm.cast_cast]; rfl
      · have h0 : φ = 0 := Subtype.ext (SmoothForm.eq_zero_of_finrank_lt (by omega) φ.1)
        rw [h0]; exact zero_mem _

end DdbarLemma

end PaperLib.Geometry.Kahler
