/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Kahler.KahlerOperators

import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.DifferentialForm.CovariantDerivative
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coframe
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.EndomorphismFrame

/-!
# Kähler Identities and Anticommutation Relations

Under standard Lean axioms, this module proves the first-order Kähler commutator identities and
second-order anticommutation relations on any Hausdorff Kähler manifold `(M, σ)`:

1. **First-order Kähler commutator identities**:
   `[L_σ, d*] = d^c`, `[L_σ, ∂̄*] = -i ∂`, and `[L_σ, ∂*] = i ∂̄`, proved via
   `C^∞(M, ℝ)`-linearity, locality, and geodesic normal coframes (`∇ J = 0`).
2. **Second-order anticommutation relations**:
   `∂ ∂̄* + ∂̄* ∂ = 0` and `∂̄ ∂* + ∂* ∂̄ = 0`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley-Interscience, 1978,
  Chapter 0, Section 7, pp. 111–115.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge Studies in Advanced
  Mathematics 76, Cambridge University Press, 2002, Section 6.1, Propositions 6.5 and 6.7.
-/

public section

noncomputable section

open Bundle CovariantDerivative exteriorPower Filter Finset Module Set TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
  TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler

universe u v

/-! ### Part 1: First-Order Kähler Commutator Defect, `C^∞`-Linearity, and Locality -/

section KahlerCommutator

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

omit [FiniteDimensional ℂ E] in
private lemma coe_smul_complex {k : ℕ} (c : ℂ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (x : M) (v : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    (c • φ).1 x v = c * φ.1 x v := by
  rw [SmoothForm.smul_eq_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  simp

omit [FiniteDimensional ℂ E] in
private lemma smoothForm_eq_ofReal_re_add_I_smul_im {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    φ = SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.mapCoeff Complex.reCLM φ) +
      Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.mapCoeff Complex.imCLM φ) := by
  ext x v
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    coe_smul_complex, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  simpa [mul_comm] using (Complex.re_add_im (φ.1 x v)).symm

omit [FiniteDimensional ℂ E] in
private lemma dC_wedgeWith {k l : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, E) M ℂ l) :
    (ofComplexManifold E M).dC (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d)
          (show k + 1 + l = k + l + 1 by omega)
          (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            ((ofComplexManifold E M).dC φ) ψ) +
        (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d)
          (show k + (l + 1) = k + l + 1 by omega)
          (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            φ ((ofComplexManifold E M).dC ψ)) := by
  let J := ofComplexManifold E M
  have hμ₁ : ∀ (c : ℂ) (x y : ℂ),
      (ContinuousLinearMap.mul ℝ ℂ) (c • x) y = c • (ContinuousLinearMap.mul ℝ ℂ) x y := by
    intro c x y; simp [smul_eq_mul, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) (x y : ℂ),
      (ContinuousLinearMap.mul ℝ ℂ) x (c • y) = c • (ContinuousLinearMap.mul ℝ ℂ) x y := by
    intro c x y; simp [smul_eq_mul]; ring
  have hdel := J.del_wedgeWith (μ := ContinuousLinearMap.mul ℝ ℂ) hμ₁ hμ₂ φ ψ
  have hdelBar := J.delBar_wedgeWith (μ := ContinuousLinearMap.mul ℝ ℂ) hμ₁ hμ₂ φ ψ
  have hwsmul₁ : ∀ {a b : ℕ} (c : ℂ) (α : SmoothForm 𝓘(ℝ, E) M ℂ a)
      (β : SmoothForm 𝓘(ℝ, E) M ℂ b),
      SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) (c • α) β =
        c • SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α β := by
    intro a b c α β
    ext x v
    simp only [SmoothForm.wedgeWith_apply, coe_smul_complex, ContinuousLinearMap.mul_apply',
      Complex.real_smul]
    have hmul : ∀ τ : Equiv.Perm (Fin (a + b)),
        (Equiv.Perm.sign τ • (c * α.1 x (fun i ↦ v (τ (Fin.castAdd b i))) *
          β.1 x (fun j ↦ v (τ (Fin.natAdd a j)))) : ℂ) =
        c * (Equiv.Perm.sign τ • (α.1 x (fun i ↦ v (τ (Fin.castAdd b i))) *
          β.1 x (fun j ↦ v (τ (Fin.natAdd a j))))) := by
      intro τ; simp only [Units.smul_def, zsmul_eq_mul]; ring
    simp_rw [hmul, ← Finset.mul_sum]; ring
  have hwsmul₂ : ∀ {a b : ℕ} (c : ℂ) (α : SmoothForm 𝓘(ℝ, E) M ℂ a)
      (β : SmoothForm 𝓘(ℝ, E) M ℂ b),
      SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (c • β) =
        c • SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α β := by
    intro a b c α β
    ext x v
    simp only [SmoothForm.wedgeWith_apply, coe_smul_complex, ContinuousLinearMap.mul_apply',
      Complex.real_smul]
    have hmul : ∀ τ : Equiv.Perm (Fin (a + b)),
        (Equiv.Perm.sign τ • (α.1 x (fun i ↦ v (τ (Fin.castAdd b i))) *
          (c * β.1 x (fun j ↦ v (τ (Fin.natAdd a j))))) : ℂ) =
        c * (Equiv.Perm.sign τ • (α.1 x (fun i ↦ v (τ (Fin.castAdd b i))) *
          β.1 x (fun j ↦ v (τ (Fin.natAdd a j))))) := by
      intro τ; simp only [Units.smul_def, zsmul_eq_mul]; ring
    simp_rw [hmul, ← Finset.mul_sum]; ring
  have hcast_smul : ∀ {a b : ℕ} (h : a = b) (c : ℂ) (α : SmoothForm 𝓘(ℝ, E) M ℂ a),
      LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) h (c • α) =
        c • LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) h α := by
    intro a b h c α; subst h; rfl
  have hcast_sub : ∀ {a b : ℕ} (h : a = b) (α β : SmoothForm 𝓘(ℝ, E) M ℂ a),
      LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) h (α - β) =
        LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) h α -
          LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) h β := by
    intro a b h α β; subst h; rfl
  rw [SmoothAlmostComplexStructure.dC_apply, SmoothAlmostComplexStructure.dC_apply,
    SmoothAlmostComplexStructure.dC_apply, hdelBar, hdel, hwsmul₁, hwsmul₂,
    hcast_smul, hcast_smul, map_sub, LinearMap.sub_apply, hcast_sub, map_sub, hcast_sub]
  ext x v
  simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, coe_smul_complex, Complex.real_smul]
  ring

omit [FiniteDimensional ℂ E] in
private lemma wedgeWith_ofFunction_left (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) (zero_add k)
        (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f)) φ) =
      SmoothForm.funSMulₗ f φ := by
  ext x v
  simp only [SmoothForm.cast_apply, SmoothForm.wedgeWith_apply, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.mul_apply', SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, Complex.real_smul, Nat.factorial_zero]
  have hsum : (∑ τ : Equiv.Perm (Fin (0 + k)),
      Equiv.Perm.sign τ • ((f x : ℂ) * φ.1 x
        (fun j ↦ (v ∘ Fin.cast (zero_add k)) (τ (Fin.natAdd 0 j))))) =
      ((k.factorial : ℂ) * ((f x : ℂ) * φ.1 x v)) := by
    have hterm : ∀ τ : Equiv.Perm (Fin (0 + k)),
        (Equiv.Perm.sign τ • ((f x : ℂ) * φ.1 x
          (fun j ↦ (v ∘ Fin.cast (zero_add k)) (τ (Fin.natAdd 0 j)))) : ℂ) =
        (f x : ℂ) * φ.1 x v := by
      intro τ
      have hcomp : (fun j : Fin k ↦ (v ∘ Fin.cast (zero_add k)) (τ (Fin.natAdd 0 j))) =
          v ∘ Equiv.permCongr (finCongr (zero_add k)) τ := by
        ext j
        simp [Equiv.permCongr_apply, finCongr_apply]
      rw [hcomp]
      have hperm : φ.1 x (v ∘ Equiv.permCongr (finCongr (zero_add k)) τ) =
          Equiv.Perm.sign (Equiv.permCongr (finCongr (zero_add k)) τ) • φ.1 x v :=
        (φ.1 x).toAlternatingMap.map_perm v _
      rw [hperm]
      simp only [Equiv.Perm.sign_permCongr, Units.smul_def, zsmul_eq_mul]
      have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      calc ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((f x : ℂ) * (((Equiv.Perm.sign τ : ℤ) : ℂ) * φ.1 x v))
          = (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              ((f x : ℂ) * φ.1 x v) := by ring
        _ = (f x : ℂ) * φ.1 x v := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, zero_add, nsmul_eq_mul]
  rw [hsum]
  have hk : ((k.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Complex.ofReal_inv, Complex.ofReal_mul, Nat.cast_one,
    Complex.ofReal_one, Complex.ofReal_natCast]
  field_simp [hk]

omit [FiniteDimensional ℂ E] in
private lemma dC_cast {k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (ofComplexManifold E M).dC
        (LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) (congrArg (· + 1) h)
        ((ofComplexManifold E M).dC φ) := by
  subst h; rfl

omit [FiniteDimensional ℂ E] in
private lemma dC_funSMulₗ (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (ofComplexManifold E M).dC (SmoothForm.funSMulₗ f φ) =
      LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d)
          (show 1 + k = k + 1 by omega)
          (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            ((ofComplexManifold E M).dC
              (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f))) φ) +
        SmoothForm.funSMulₗ f ((ofComplexManifold E M).dC φ) := by
  rw [← wedgeWith_ofFunction_left f φ, dC_cast, dC_wedgeWith]
  simp only [pow_zero, one_smul, LinearEquiv.map_add]
  congr 1
  · ext x v
    simp only [SmoothForm.cast_apply]
    congr 1
  · rw [← wedgeWith_ofFunction_left f ((ofComplexManifold E M).dC φ)]
    ext x v
    simp only [SmoothForm.cast_apply]
    congr 1

private lemma dC_ofFunction_apply (hσ : σ.IsKahler E) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    let _ := TauCeti.kahlerRiemannianBundle hσ
    ((ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f))).1 x ![v] =
      ((RoughForm.interior (Manifold.mgradient 𝓘(ℝ, E) f) σ.1 x ![v] : ℝ) : ℂ) := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  dsimp only
  let J := ofComplexManifold E M
  have h1 := J.delBar_apply_apply
    (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f)) x v
  have h2 := J.del_apply_apply
    (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f)) x v
  have hmvf : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E)
        (fun y ↦ (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f)).1 y 0) x w =
      (mvfderiv 𝓘(ℝ, E) f x w : ℂ) := by
    intro w
    have hmc := congrArg (fun (η : SmoothForm 𝓘(ℝ, E) M ℂ 1) ↦ η.1 x ![w])
      (SmoothForm.mextDerivₗ_mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f))
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      mextDerivₗ_zero_apply, mextDerivₗ_zero_apply] at hmc
    simpa [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] using hmc
  rw [hmvf, hmvf] at h1 h2
  have hdC : (J.dC (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f))).1 x ![v] =
      -(mvfderiv 𝓘(ℝ, E) f x (J x v) : ℂ) := by
    rw [SmoothAlmostComplexStructure.dC_apply, coe_smul_complex, Submodule.coe_sub, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, h1, h2]
    simp only [smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hdC]
  have hσ_inner : ∀ u w : TangentSpace 𝓘(ℝ, E) x, σ.1 x ![u, w] = -⟪u, J x w⟫ := by
    intro u w
    have h := hσ.toContMDiffRiemannianMetric_inner x u (J x w)
    rw [SmoothBundleForm.eval₂_apply, SmoothAlmostComplexStructure.apply_apply] at h
    have hneg : σ.1 x ![u, -w] = -σ.1 x ![u, w] := by
      rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply]
      exact SmoothBundleForm.eval₂_neg_right σ x u w
    rw [hneg] at h
    change ⟪u, J x w⟫ = -σ.1 x ![u, w] at h
    linarith
  rw [RoughForm.interior_apply, hσ_inner, Manifold.inner_mgradient, Complex.ofReal_neg]

/-- Unified `L_σ ∘ d*` operator (`0` in degree `0`, `L_σ ∘ d*` in degree `k + 1`). -/
private def lefschetzCodiff (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    (k : ℕ) → SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)
  | 0 => 0
  | k + 1 => kahlerLefschetz σ k ∘ₗ complexCodifferential hσ hn k

/-- The first-order Kähler defect `[L_σ, d*] - d^c : Ω^k(M; ℂ) →ₗ[ℂ] Ω^{k+1}(M; ℂ)`. -/
private def kahlerDefect (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) :=
  lefschetzCodiff hσ hn k - complexCodifferential hσ hn (k + 1) ∘ₗ kahlerLefschetz σ k -
    (ofComplexManifold E M).dC

omit [FiniteDimensional ℂ E] in
private lemma kahlerLefschetz_ofReal {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    kahlerLefschetz σ k (SmoothForm.mapCoeff Complex.ofRealCLM α) =
      SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge α σ) := by
  ext x v
  simp only [kahlerLefschetz_apply, SmoothForm.wedgeWith_apply, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply,
    ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply]
  simp [Units.smul_def, zsmul_eq_mul, Finset.mul_sum]

private lemma complexCodifferential_funSMulₗ_ofReal (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1)) (x : M) :
    let _ := TauCeti.kahlerRiemannianBundle hσ
    (complexCodifferential hσ hn k
        (SmoothForm.funSMulₗ f (SmoothForm.mapCoeff Complex.ofRealCLM α))).1 x =
      f x • (complexCodifferential hσ hn k (SmoothForm.mapCoeff Complex.ofRealCLM α)).1 x -
        Complex.ofRealCLM.compContinuousAlternatingMap
          (RoughForm.interior (Manifold.mgradient 𝓘(ℝ, E) f) α.1 x) := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  dsimp only
  have hfun : SmoothForm.funSMulₗ f (SmoothForm.mapCoeff Complex.ofRealCLM α) =
      SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ f α) := by
    ext y v
    simp [SmoothForm.coe_funSMulₗ, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rw [hfun]
  by_cases hk : k + 1 ≤ 2 * n
  · have hsum : k + 1 + (2 * n - (k + 1)) = 2 * n := by omega
    rw [complexCodifferential_mapCoeff_ofReal hσ hn hsum,
      complexCodifferential_mapCoeff_ofReal hσ hn hsum]
    have hleib := SmoothForm.coe_codifferential_funSMulₗ (kahlerOrientation (M := M) hn) hsum f α
    ext v
    have hx := congrArg (fun (η : RoughForm 𝓘(ℝ, E) M ℝ k) ↦ η x v) hleib
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      Complex.ofRealCLM_apply] at hx ⊢
    rw [hx]
    simp [Complex.real_smul]
  · have hdim : Module.finrank ℝ E < k + 1 := by
      have hfr : Module.finrank ℝ E = 2 * n := by
        rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hn]
      omega
    have hα0 : α = 0 := SmoothForm.eq_zero_of_finrank_lt hdim α
    subst hα0
    ext v
    simp [complexCodifferential_eq_zero_of_lt hσ hn hk]

/-- `kahlerDefect` is `C^∞(M, ℝ)`-linear on every smooth complex `k`-form. -/
private lemma kahlerDefect_funSMulₗ (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (k : ℕ) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    kahlerDefect hσ hn k (SmoothForm.funSMulₗ f φ) =
      SmoothForm.funSMulₗ f (kahlerDefect hσ hn k φ) := by
  -- Reduce to real forms by `ℂ`-linearity of `kahlerDefect` and `funSMulₗ`.
  suffices hreal : ∀ α : SmoothForm 𝓘(ℝ, E) M ℝ k,
      kahlerDefect hσ hn k (SmoothForm.funSMulₗ f (SmoothForm.mapCoeff Complex.ofRealCLM α)) =
        SmoothForm.funSMulₗ f (kahlerDefect hσ hn k (SmoothForm.mapCoeff Complex.ofRealCLM α)) by
    have hsmul_comm : ∀ (c : ℂ) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ k),
        SmoothForm.funSMulₗ f (c • ψ) = c • SmoothForm.funSMulₗ f ψ := by
      intro c ψ; ext x v
      simp [SmoothForm.coe_funSMulₗ, Complex.real_smul]; ring
    have hsmul_comm' : ∀ (c : ℂ) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)),
        SmoothForm.funSMulₗ f (c • ψ) = c • SmoothForm.funSMulₗ f ψ := by
      intro c ψ; ext x v
      simp [SmoothForm.coe_funSMulₗ, Complex.real_smul]; ring
    conv_lhs => rw [smoothForm_eq_ofReal_re_add_I_smul_im φ]
    conv_rhs => rw [smoothForm_eq_ofReal_re_add_I_smul_im φ]
    rw [map_add, hsmul_comm, map_add, map_smul, map_add, map_smul, map_add, hsmul_comm',
      hreal, hreal]
  intro α
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let X : Π x : M, TangentSpace 𝓘(ℝ, E) x := Manifold.mgradient 𝓘(ℝ, E) f
  let fC := SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f)
  have hL_fun : kahlerLefschetz σ k
      (SmoothForm.funSMulₗ f (SmoothForm.mapCoeff Complex.ofRealCLM α)) =
      SmoothForm.funSMulₗ f (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge α σ)) := by
    rw [← kahlerLefschetz_ofReal]
    ext x v
    simp only [kahlerLefschetz_apply, SmoothForm.wedgeWith_apply, SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.mul_apply', Complex.real_smul]
    have hmul : ∀ τ : Equiv.Perm (Fin (k + 2)),
        (Equiv.Perm.sign τ • ((f x : ℂ) * (SmoothForm.mapCoeff Complex.ofRealCLM α).1 x
          (fun i ↦ v (τ (Fin.castAdd 2 i))) *
          (SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x (fun j ↦ v (τ (Fin.natAdd k j)))) : ℂ) =
        (f x : ℂ) * (Equiv.Perm.sign τ • ((SmoothForm.mapCoeff Complex.ofRealCLM α).1 x
          (fun i ↦ v (τ (Fin.castAdd 2 i))) *
          (SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x (fun j ↦ v (τ (Fin.natAdd k j))))) := by
      intro τ; simp only [Units.smul_def, zsmul_eq_mul]; ring
    simp_rw [hmul, ← Finset.mul_sum]; ring
  ext x v
  -- Evaluate the three pieces of `kahlerDefect` at `(x, v)`.
  simp only [kahlerDefect, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_sub,
    Pi.sub_apply, ContinuousAlternatingMap.sub_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply]
  rw [hL_fun, complexCodifferential_funSMulₗ_ofReal hσ hn (k + 1) f (SmoothForm.wedge α σ) x,
    dC_funSMulₗ f, ← kahlerLefschetz_ofReal]
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Complex.ofRealCLM_apply, SmoothForm.coe_funSMulₗ, SmoothForm.cast_apply]
  -- Compute the wedge of `d^c f` with `α` using `d^c f = ι_{∇f} σ`.
  have hdC_wedge : (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
      ((ofComplexManifold E M).dC fC) (SmoothForm.mapCoeff Complex.ofRealCLM α)).1 x
      (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) =
      (((RoughForm.interior X σ.1).wedge α.1 x
        (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) : ℝ) : ℂ) := by
    simp only [SmoothForm.wedgeWith_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.mul_apply', Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hvec : (fun i : Fin 1 ↦ (v ∘ Fin.cast (show 1 + k = k + 1 by omega))
        (τ (Fin.castAdd k i))) =
        ![(v ∘ Fin.cast (show 1 + k = k + 1 by omega)) (τ (Fin.castAdd k 0))] := by
      ext i; fin_cases i; rfl
    rw [hvec, dC_ofFunction_apply hσ f x]
    simp [Units.smul_def, zsmul_eq_mul, X]
  rw [hdC_wedge]
  -- Now split `k = 0` vs `k = k' + 1` to match `lefschetzCodiff` and `interior_wedge_apply`.
  cases k with
  | zero =>
    have hzero_int : RoughForm.interior X (SmoothForm.wedge α σ).1 x v =
        (RoughForm.interior X σ.1).wedge α.1 x (v ∘ Fin.cast (show 1 + 0 = 0 + 1 by omega)) := by
      have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv, RoughForm.interior_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
        RoughForm.wedgeWith_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        ContinuousLinearMap.mul_apply', RoughForm.interior_apply]
      have h1 : (∑ τ : Equiv.Perm (Fin 2), Equiv.Perm.sign τ •
          (α.1 x (fun i : Fin 0 ↦ (![X x, v 0] : Fin 2 → TangentSpace 𝓘(ℝ, E) x)
              (τ (Fin.castAdd 2 i))) *
            σ.1 x (fun j : Fin 2 ↦ (![X x, v 0] : Fin 2 → TangentSpace 𝓘(ℝ, E) x)
              (τ (Fin.natAdd 0 j))))) = 2 * (α.1 x 0 * σ.1 x ![X x, v 0]) := by
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
        have heq0 : (fun i : Fin 0 ↦ (![X x, v 0] : Fin 2 → TangentSpace 𝓘(ℝ, E) x)
            (Fin.castAdd 2 i)) = 0 := Subsingleton.elim _ _
        have heq1 : (fun i : Fin 0 ↦ (![X x, v 0] : Fin 2 → TangentSpace 𝓘(ℝ, E) x)
            ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 2 i))) = 0 := Subsingleton.elim _ _
        have hv0 : (fun j : Fin 2 ↦ (![X x, v 0] : Fin 2 → TangentSpace 𝓘(ℝ, E) x)
            (Fin.natAdd 0 j)) = ![X x, v 0] := by ext j; fin_cases j <;> rfl
        have hv1 : (fun j : Fin 2 ↦ (![X x, v 0] : Fin 2 → TangentSpace 𝓘(ℝ, E) x)
            ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 0 j))) = ![v 0, X x] := by
          ext j; fin_cases j <;> rfl
        have hskew : σ.1 x ![v 0, X x] = -σ.1 x ![X x, v 0] := by
          rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply]
          exact SmoothBundleForm.eval₂_swap σ x (v 0) (X x)
        simp only [Equiv.Perm.coe_one, id_eq, heq0, heq1, hv0, hv1, hskew,
          map_one, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
          Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_smul]; ring
      have h2 : (∑ τ : Equiv.Perm (Fin 1), Equiv.Perm.sign τ •
          (σ.1 x (Matrix.vecCons (X x) fun i : Fin 1 ↦
              (![v 0] ∘ Fin.cast (show 1 + 0 = 0 + 1 by omega)) (τ (Fin.castAdd 0 i))) *
            α.1 x (fun j : Fin 0 ↦
              (![v 0] ∘ Fin.cast (show 1 + 0 = 0 + 1 by omega)) (τ (Fin.natAdd 1 j))))) =
          σ.1 x ![X x, v 0] * α.1 x 0 := by
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
        rw [huniv, Finset.sum_singleton]
        have hv' : Matrix.vecCons (X x) (fun i : Fin 1 ↦
            (![v 0] ∘ Fin.cast (show 1 + 0 = 0 + 1 by omega)) (Fin.castAdd 0 i)) = ![X x, v 0] := by
          ext j; fin_cases j <;> rfl
        have h0' : (fun j : Fin 0 ↦
            (![v 0] ∘ Fin.cast (show 1 + 0 = 0 + 1 by omega)) (Fin.natAdd 1 j)) = 0 :=
          Subsingleton.elim _ _
        simp only [Equiv.Perm.coe_one, id_eq, hv', h0', map_one, one_smul]
      rw [h1, h2]; norm_num; ring
    change 0 - (f x • _ - (RoughForm.interior X (SmoothForm.wedge α σ).1 x v : ℂ)) - _ =
      f x • (0 - _ - _)
    rw [hzero_int]; simp only [Complex.real_smul]; ring
  | succ k' =>
    have hL_codiff : (lefschetzCodiff hσ hn (k' + 1)
        (SmoothForm.funSMulₗ f (SmoothForm.mapCoeff Complex.ofRealCLM α))).1 x v =
        (f x : ℂ) * (lefschetzCodiff hσ hn (k' + 1)
          (SmoothForm.mapCoeff Complex.ofRealCLM α)).1 x v -
          (((RoughForm.interior X α.1).wedge σ.1 x
            (v ∘ Fin.cast (show k' + 2 = k' + 1 + 1 by omega)) : ℝ) : ℂ) := by
      simp only [lefschetzCodiff, LinearMap.comp_apply, kahlerLefschetz_apply,
        SmoothForm.wedgeWith_apply]
      rw [complexCodifferential_funSMulₗ_ofReal hσ hn k' f α x]
      simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
        Complex.ofRealCLM_apply, ContinuousLinearMap.mul_apply', SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply, Complex.real_smul, RoughForm.wedge_def, RoughForm.wedgeWith_apply]
      have hcast : ∀ τ : Equiv.Perm (Fin (k' + 2)),
          ((Equiv.Perm.sign τ • ((f x * (complexCodifferential hσ hn k'
              (SmoothForm.mapCoeff Complex.ofRealCLM α)).1 x
              (fun i ↦ v (τ (Fin.castAdd 2 i))) -
            (RoughForm.interior (Manifold.mgradient 𝓘(ℝ, E) f) α.1 x
              (fun i ↦ v (τ (Fin.castAdd 2 i))) : ℂ)) *
            (σ.1 x (fun j ↦ v (τ (Fin.natAdd k' j))) : ℂ))) : ℂ) =
          (f x : ℂ) * (Equiv.Perm.sign τ • ((complexCodifferential hσ hn k'
              (SmoothForm.mapCoeff Complex.ofRealCLM α)).1 x
              (fun i ↦ v (τ (Fin.castAdd 2 i))) *
            (σ.1 x (fun j ↦ v (τ (Fin.natAdd k' j))) : ℂ))) -
          ((Equiv.Perm.sign τ • (RoughForm.interior X α.1 x (fun i ↦ v (τ (Fin.castAdd 2 i))) *
            σ.1 x (fun j ↦ v (τ (Fin.natAdd k' j)))) : ℝ) : ℂ) := by
        intro τ
        simp only [Units.smul_def, zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast, X]
        ring
      rw [Finset.sum_congr rfl fun τ _ ↦ hcast τ, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Fin.cast_refl, id_eq, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]; ring
    have hint_wedge : RoughForm.interior X (SmoothForm.wedge α σ).1 x v =
        (RoughForm.interior X α.1).wedge σ.1 x
            (v ∘ Fin.cast (show k' + 2 = k' + 1 + 1 by omega)) +
          (RoughForm.interior X σ.1).wedge α.1 x
            (v ∘ Fin.cast (show 1 + (k' + 1) = k' + 1 + 1 by omega)) := by
      have h1 := RoughForm.interior_wedge_apply X α.1 σ.1 x v
      have hcomm := RoughForm.wedge_comm (RoughForm.interior X σ.1) α.1 x
        (v ∘ Fin.cast (show 1 + (k' + 1) = k' + 1 + 1 by omega))
      rw [SmoothForm.coe_wedge, h1]; congr 1; rw [hcomm]
      have hcomp : ((v ∘ Fin.cast (show 1 + (k' + 1) = k' + 1 + 1 by omega)) ∘
          Fin.cast (show k' + 1 + 1 = 1 + (k' + 1) by omega)) = v := by ext i; rfl
      rw [hcomp, one_mul]
    rw [hL_codiff]
    change _ - (f x • _ - (RoughForm.interior X (SmoothForm.wedge α σ).1 x v : ℂ)) - _ = _
    rw [hint_wedge]; push_cast; simp only [Complex.real_smul]; ring

/-- **Locality of `kahlerDefect`**: if a smooth complex `k`-form vanishes on a neighborhood of
`p`, then `(kahlerDefect hσ hn k φ).1 p = 0`. -/
private lemma kahlerDefect_apply_eq_zero_of_eventuallyEq_zero [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) {k : ℕ}
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ k} {p : M} (hφ : ∀ᶠ x in 𝓝 p, φ.1 x = 0) :
    (kahlerDefect hσ hn k φ).1 p = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.mp hφ
  let ρMap : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  have hprod : SmoothForm.funSMulₗ ρMap φ = 0 := by
    ext x v
    simp only [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, Submodule.coe_zero,
      Pi.zero_apply, ContinuousAlternatingMap.coe_zero]
    by_cases hx : x ∈ tsupport ρ
    · have h0 : φ.1 x = 0 := hρ hx; simp [h0]
    · simp [ρMap, image_eq_zero_of_notMem_tsupport hx]
  have heq := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) ↦ η.1 p)
    (kahlerDefect_funSMulₗ hσ hn k ρMap φ)
  rw [hprod, map_zero, Submodule.coe_zero, Pi.zero_apply, SmoothForm.coe_funSMulₗ] at heq
  simpa [ρMap, ρ.eq_one] using heq.symm

/-! ### Part 2: Normal Coframe Vanishing of the Commutator Defect -/

omit [FiniteDimensional ℂ E] in
/-- If a smooth real one-form `α` satisfies `d α = 0` and `d (J* α) = 0` at a point `p`, then
`d^c α = 0` at `p`. -/
private lemma dC_apply_eq_zero_of_mextDeriv_eq_zero {α : SmoothForm 𝓘(ℝ, E) M ℝ 1} {p : M}
    (hα : mextDeriv α.1 p = 0)
    (hJα : mextDeriv ((ofComplexManifold E M).covectorComplexStructure α).1 p = 0) :
    ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM α)).1 p = 0 := by
  let J := ofComplexManifold E M
  let αC := SmoothForm.mapCoeff Complex.ofRealCLM α
  let βC := SmoothForm.mapCoeff Complex.ofRealCLM (J.covectorComplexStructure α)
  let α10 := J.typeProjection 1 0 αC
  let α01 := J.typeProjection 0 1 αC
  have h10 : α10.IsOfType J 1 0 := J.isOfType_typeProjection (by omega) αC
  have h01 : α01.IsOfType J 0 1 := J.isOfType_typeProjection (by omega) αC
  have hsum : αC = α10 + α01 := by
    have hs := J.sum_typeProjection αC
    have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hant, Finset.sum_pair (by decide)] at hs; rw [← hs, add_comm]
  have hβ : βC = (-Complex.I) • α10 + Complex.I • α01 := by
    ext x v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    have hβx : βC.1 x ![v 0] = -αC.1 x ![J x (v 0)] := by
      simp [βC, αC, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        J.covectorComplexStructure_apply_vec]
    have hupd : Function.update (![v 0] : Fin 1 → TangentSpace 𝓘(ℝ, E) x) 0
        (J.toEndomorphism x (v 0)) = ![J x (v 0)] := by ext i; fin_cases i; rfl
    have h10x : α10.1 x ![J x (v 0)] = Complex.I * α10.1 x ![v 0] := by
      have hv0 := congrArg (fun (η : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) ↦ η ![v 0])
        (ContinuousAlternatingMap.isOfType_iff.mp (h10.apply x)).2
      simp only [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_one,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, Nat.cast_one, Nat.cast_zero,
        sub_zero, one_mul] at hv0
      simpa [hupd] using hv0
    have h01x : α01.1 x ![J x (v 0)] = -Complex.I * α01.1 x ![v 0] := by
      have hv0 := congrArg (fun (η : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) ↦ η ![v 0])
        (ContinuousAlternatingMap.isOfType_iff.mp (h01.apply x)).2
      simp only [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_one,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, Nat.cast_zero, Nat.cast_one,
        zero_sub] at hv0
      simpa [hupd] using hv0
    rw [hβx, hsum]; simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      coe_smul_complex, h10x, h01x]; ring
  have hdα : (mextDerivₗ 𝓘(ℝ, E) 1 αC).1 p = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff]; ext v
    simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, mextDerivₗ_apply, hα]
  have hdβ : (mextDerivₗ 𝓘(ℝ, E) 1 βC).1 p = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff]; ext v
    have hJα' : mextDeriv (J.covectorComplexStructure α).1 p = 0 := hJα
    simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, mextDerivₗ_apply, hJα']
  have hproj0 : ∀ (r s : ℕ) (η : SmoothForm 𝓘(ℝ, E) M ℂ 2),
      η.1 p = 0 → (J.typeProjection r s η).1 p = 0 := fun r s η hη ↦ by
    rw [congrFun (J.coe_typeProjection r s η) p, hη, map_zero]
  have hdα_exp : mextDerivₗ 𝓘(ℝ, E) 1 αC =
      J.del α10 + J.del α01 + J.delBar α10 + J.delBar α01 := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, hsum, map_add, map_add]; abel
  have hdβ_exp : mextDerivₗ 𝓘(ℝ, E) 1 βC =
      (-Complex.I) • J.del α10 + Complex.I • J.del α01 +
        (-Complex.I) • J.delBar α10 + Complex.I • J.delBar α01 := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, hβ, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul]; abel
  have hdel10 : (J.del α10).1 p = 0 := by
    have h := hproj0 2 0 _ hdα
    rw [hdα_exp, map_add, map_add, map_add, h10.del.typeProjection_self,
      h01.del.typeProjection_of_ne (by decide), h10.delBar.typeProjection_of_ne (by decide),
      h01.delBar.typeProjection_of_ne (by decide), add_zero, add_zero, add_zero] at h; exact h
  have hdelBar01 : (J.delBar α01).1 p = 0 := by
    have h := hproj0 0 2 _ hdα
    rw [hdα_exp, map_add, map_add, map_add, h10.del.typeProjection_of_ne (by decide),
      h01.del.typeProjection_of_ne (by decide), h10.delBar.typeProjection_of_ne (by decide),
      h01.delBar.typeProjection_self, zero_add, zero_add, zero_add] at h; exact h
  have h11_add : (J.del α01).1 p + (J.delBar α10).1 p = 0 := by
    have h := hproj0 1 1 _ hdα
    rw [hdα_exp, map_add, map_add, map_add, h10.del.typeProjection_of_ne (by decide),
      h01.del.typeProjection_self, h10.delBar.typeProjection_self,
      h01.delBar.typeProjection_of_ne (by decide), zero_add, add_zero] at h; exact h
  have h11_sub : Complex.I • (J.del α01).1 p + (-Complex.I) • (J.delBar α10).1 p = 0 := by
    have h := hproj0 1 1 _ hdβ
    rw [hdβ_exp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      h10.del.typeProjection_of_ne (by decide), h01.del.typeProjection_self,
      h10.delBar.typeProjection_self, h01.delBar.typeProjection_of_ne (by decide),
      smul_zero, zero_add, smul_zero, add_zero] at h
    ext v
    have hv := congrArg (fun (η : TangentSpace 𝓘(ℝ, E) p [⋀^Fin 2]→L[ℝ] ℂ) ↦ η v) h
    simpa [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      coe_smul_complex] using hv
  have hdel01 : (J.del α01).1 p = 0 := by
    ext v
    have h1 := congrArg (fun (η : TangentSpace 𝓘(ℝ, E) p [⋀^Fin 2]→L[ℝ] ℂ) ↦ η v) h11_add
    have h2 := congrArg (fun (η : TangentSpace 𝓘(ℝ, E) p [⋀^Fin 2]→L[ℝ] ℂ) ↦ η v) h11_sub
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
    have hmul : (2 * Complex.I) * (J.del α01).1 p v = 0 := by
      calc (2 * Complex.I) * (J.del α01).1 p v
          = Complex.I * ((J.del α01).1 p v + (J.delBar α10).1 p v) +
              (Complex.I * (J.del α01).1 p v + (-Complex.I) * (J.delBar α10).1 p v) := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hdelBar10 : (J.delBar α10).1 p = 0 := by rw [hdel01, zero_add] at h11_add; exact h11_add
  have hdel : (J.del αC).1 p = 0 := by
    rw [hsum, map_add, Submodule.coe_add, Pi.add_apply, hdel10, hdel01, add_zero]
  have hdelBar : (J.delBar αC).1 p = 0 := by
    rw [hsum, map_add, Submodule.coe_add, Pi.add_apply, hdelBar10, hdelBar01, add_zero]
  change (J.dC αC).1 p = 0; ext v
  rw [J.dC_apply, coe_smul_complex, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply, hdel, hdelBar]; simp

/-- Iterative wedge product of a tuple of smooth real one-forms. -/
private def wedgeTuple {ι : Type*} (θ : ι → SmoothForm 𝓘(ℝ, E) M ℝ 1) :
    ∀ (m : ℕ), (Fin m → ι) → SmoothForm 𝓘(ℝ, E) M ℝ m
  | 0, _ => SmoothForm.ofFunction (1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
  | m + 1, f => (wedgeTuple θ m (f ∘ Fin.castSucc)).wedge (θ (f (Fin.last m)))

private lemma wedgeTuple_apply_eq_alternatingFormEquiv {ι : Type*}
    {θ : ι → SmoothForm 𝓘(ℝ, E) M ℝ 1} (hσ : σ.IsKahler E) {q : M}
    (v : ι → TangentSpace 𝓘(ℝ, E) q)
    (hθ : ∀ i, let _ := TauCeti.kahlerRiemannianBundle hσ
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
      (θ i).1 q = alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) q) 1 (ιMulti ℝ 1 ![v i])) :
    ∀ (m : ℕ) (f : Fin m → ι),
      let _ := TauCeti.kahlerRiemannianBundle hσ
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
      (wedgeTuple θ m f).1 q =
        alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) q) m (ιMulti ℝ m (fun j ↦ v (f j))) := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
  intro m
  induction m with
  | zero =>
    intro f; ext w
    rw [wedgeTuple, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
      alternatingFormEquiv_ιMulti_apply]
    simp
  | succ m ih =>
    intro f
    dsimp only [wedgeTuple]
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ← ContinuousAlternatingMap.wedge_def, ih (f ∘ Fin.castSucc), hθ (f (Fin.last m)),
      ← alternatingFormEquiv_wedge, exteriorPower.wedge_ιMulti]
    congr 2; ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.append_right_eq_snoc]
    · intro i; simp [Fin.append_right_eq_snoc]

omit [FiniteDimensional ℂ E] in
private lemma mextDeriv_wedgeTuple_eq_zero {ι : Type*}
    {θ : ι → SmoothForm 𝓘(ℝ, E) M ℝ 1} {p : M} (hθ : ∀ i, mextDeriv (θ i).1 p = 0) :
    ∀ (m : ℕ) (f : Fin m → ι), mextDeriv (wedgeTuple θ m f).1 p = 0 := by
  intro m
  induction m with
  | zero =>
    intro f; ext v
    rw [wedgeTuple, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ : M ↦ (1 : ℝ)) p (v 0) = 0; rw [mfderiv_const]; rfl
  | succ m ih =>
    intro f; ext v
    rw [wedgeTuple, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
    simp [RoughForm.wedge_def, RoughForm.wedgeWith_apply,
      ih (f ∘ Fin.castSucc), hθ (f (Fin.last m))]

omit [FiniteDimensional ℂ E] in
private lemma dC_wedgeTuple_eq_zero {ι : Type*}
    {θ : ι → SmoothForm 𝓘(ℝ, E) M ℝ 1} {p : M}
    (hθ : ∀ i, ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM (θ i))).1 p = 0) :
    ∀ (m : ℕ) (f : Fin m → ι),
      ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM (wedgeTuple θ m f))).1 p =
        0 := by
  intro m
  induction m with
  | zero =>
    intro f
    let J := ofComplexManifold E M
    let oneC := SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.ofFunction (1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯))
    have hd0 : (mextDerivₗ 𝓘(ℝ, E) 0 oneC).1 p = 0 := by
      rw [SmoothForm.mextDerivₗ_mapCoeff]; ext w
      simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, mextDerivₗ_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      rw [SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply]
      change Complex.ofRealCLM (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ : M ↦ (1 : ℝ)) p (w 0)) = 0
      rw [mfderiv_const]; exact map_zero _
    have hsum : (J.del oneC).1 p + (J.delBar oneC).1 p = 0 := by
      have h := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℂ 1 ↦ η.1 p)
        (mextDerivₗ_eq_del_add_delBar_ofComplexManifold (E := E) (M := M) oneC)
      rw [hd0] at h; exact h.symm
    have hdel0 : (J.del oneC).1 p = 0 := by
      have h0 : oneC.IsOfType J 0 0 := SmoothForm.isOfType_zero_zero oneC J
      have hp : (J.typeProjection 1 0 (J.del oneC + J.delBar oneC)).1 p = 0 := by
        rw [congrFun (J.coe_typeProjection 1 0 _) p]
        change ((J.toEndomorphism p).typeProjection 1 0)
          ((J.del oneC).1 p + (J.delBar oneC).1 p) = 0
        rw [hsum, map_zero]
      rw [map_add, h0.del.typeProjection_self, h0.delBar.typeProjection_of_ne (by decide),
        add_zero] at hp; exact hp
    have hdelBar0 : (J.delBar oneC).1 p = 0 := by simpa [hdel0] using hsum
    change (J.dC oneC).1 p = 0; ext v
    rw [J.dC_apply, coe_smul_complex, Submodule.coe_sub, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, hdel0, hdelBar0]; simp
  | succ m ih =>
    intro f
    have hmap : SmoothForm.mapCoeff Complex.ofRealCLM (wedgeTuple θ (m + 1) f) =
        SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (SmoothForm.mapCoeff Complex.ofRealCLM (wedgeTuple θ m (f ∘ Fin.castSucc)))
          (SmoothForm.mapCoeff Complex.ofRealCLM (θ (f (Fin.last m)))) := by
      ext x v
      simp only [wedgeTuple, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        SmoothForm.coe_wedge, RoughForm.wedge_def, SmoothForm.wedgeWith_apply,
        RoughForm.wedgeWith_apply, ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply,
        Complex.ofReal_mul, Complex.ofReal_sum, Units.smul_def, zsmul_eq_mul, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_intCast]
    rw [hmap, dC_wedgeWith]; ext v
    have hcast : ∀ {a b : ℕ} (h : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a) (w : Fin b → _),
        (LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) h η).1 p w =
          η.1 p (w ∘ Fin.cast h) := by rintro a _ rfl η w; rfl
    simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, hcast,
      SmoothForm.wedgeWith_apply, ih (f ∘ Fin.castSucc), hθ (f (Fin.last m)),
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, map_zero, zero_apply, smul_zero,
      Finset.sum_const_zero, add_zero]

/-- At the center `p` of a normal neighborhood, the codifferential of any wedge product of normal
coframe 1-forms vanishes. -/
private lemma normalCoframe_codifferential_eq_zero
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) {p : M}
    {U : Set (TangentSpace 𝓘(ℝ, E) p)}
    (hU : let _ := TauCeti.kahlerRiemannianBundle hσ
      TauCeti.Manifold.IsNormalDomain 𝓘(ℝ, E) M p U)
    (b : let _ := TauCeti.kahlerRiemannianBundle hσ
      OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) p))
    (θ : Fin (2 * n) → SmoothForm 𝓘(ℝ, E) M ℝ 1) {ε : ℝ}
    (hV : let _ := TauCeti.kahlerRiemannianBundle hσ
      ∀ᶠ q in 𝓝 p, q ∈ Manifold.riemannianExp 𝓘(ℝ, E) M p '' U ∧
      ∀ i, have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
        have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
          VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
        (θ i).1 q = alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) q) 1
          (ιMulti ℝ 1 ![TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M p U b i q]))
    (hθ_d0 : ∀ i, mextDeriv (θ i).1 p = 0)
    (hvol_const : let _ := TauCeti.kahlerRiemannianBundle hσ
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      ∀ᶠ q in 𝓝 p, riemannianVolumeForm (kahlerOrientation (M := M) hn) q
        (fun i ↦ TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M p U b i q) = ε)
    {m l : ℕ} (hml : m + 1 + l = 2 * n) (f : Fin (m + 1) → Fin (2 * n)) :
    let _ := TauCeti.kahlerRiemannianBundle hσ
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    (SmoothForm.codifferential (kahlerOrientation (M := M) hn) hml
      (wedgeTuple θ (m + 1) f)).1 p = 0 := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let o := kahlerOrientation (M := M) hn
  let E_frame := fun i ↦ TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M p U b i
  have hstar_d0 : mextDeriv (SmoothForm.hodgeStar o hml (wedgeTuple θ (m + 1) f)).1 p = 0 := by
    by_cases hf : Function.Injective f
    · let s := powersetCard.ofFinEmb (m + 1) (Fin (2 * n)) ⟨f, hf⟩
      let e := powersetCard.ofFinEmbEquiv.symm s
      have hmem_range : ∀ j : Fin (m + 1), ∃ i : Fin (m + 1), e i = f j := fun j ↦
        (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (f j)).mpr
          ((powersetCard.mem_ofFinEmb_iff_mem_range (m + 1) (Fin (2 * n)) ⟨f, hf⟩ (f j)).mpr
            ⟨j, rfl⟩)
      let τ_fun := fun j ↦ Classical.choose (hmem_range j)
      have hτ_eq : ∀ j, e (τ_fun j) = f j := fun j ↦ Classical.choose_spec (hmem_range j)
      let τ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective τ_fun
        (Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ hf (by rw [← hτ_eq j₁, ← hτ_eq j₂, h]))
      let s' := powersetCard.compl (show l + (m + 1) = Fintype.card (Fin (2 * n)) by
        rw [Fintype.card_fin]; omega) s
      let c : ℝ := (Equiv.Perm.sign τ : ℝ) * (ε * (powersetCard.sign s : ℝ))
      have hev : ∀ᶠ q in 𝓝 p, (SmoothForm.hodgeStar o hml (wedgeTuple θ (m + 1) f)).1 q =
          (c • wedgeTuple θ l (powersetCard.ofFinEmbEquiv.symm s')).1 q := by
        filter_upwards [hV, hvol_const] with q hq hvolq
        let _ := o.fact_finrank_tangentSpace q
        have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
          VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
        let Bq : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) q) :=
          OrthonormalBasis.mk (hU.orthonormal_normalOrthonormalFrame b hq.1)
            ((hU.isLocalFrameOn_normalOrthonormalFrame b).generating hq.1)
        have hBq_apply : ∀ i, Bq i = E_frame i q := fun i ↦ by simp [Bq, E_frame]
        have hι : ιMulti ℝ (m + 1) (fun j ↦ E_frame (f j) q) =
            (Equiv.Perm.sign τ) • Bq.toBasis.exteriorPower (m + 1) s := by
          have hf' : (fun j ↦ E_frame (f j) q) = (fun i ↦ Bq (e i)) ∘ τ := by
            ext j; simp [τ, τ_fun, hBq_apply, hτ_eq]
          rw [hf', AlternatingMap.map_perm]
          congr 1; rw [Module.Basis.exteriorPower, Module.Basis.mk_apply]; rfl
        rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply,
          wedgeTuple_apply_eq_alternatingFormEquiv hσ (fun i ↦ E_frame i q) hq.2,
          hι, Units.smul_def, map_zsmul, map_zsmul, Orientation.formHodgeStar_alternatingFormEquiv,
          (o.orientationAt q).hodgeStar_orthonormalBasis Bq
            (hml.trans (o.fact_finrank_tangentSpace q).out.symm) s]
        have hvolBq : (o.orientationAt q).volumeForm Bq = ε := by
          have hfun : (⇑Bq : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) q) = fun i ↦ E_frame i q :=
            funext hBq_apply
          rw [hfun, ← riemannianVolumeForm_apply o q]; exact hvolq
        rw [hvolBq, map_smul, Units.smul_def, map_zsmul, Submodule.coe_smul, Pi.smul_apply,
          wedgeTuple_apply_eq_alternatingFormEquiv hσ (fun i ↦ E_frame i q) hq.2]
        have hs'_eq : Bq.toBasis.exteriorPower l s' =
            ιMulti ℝ l (fun j ↦ E_frame (powersetCard.ofFinEmbEquiv.symm s' j) q) := by
          rw [Module.Basis.exteriorPower, Module.Basis.mk_apply]
          change ιMulti ℝ l (fun j ↦ Bq (powersetCard.ofFinEmbEquiv.symm s' j)) = _
          congr 1; ext j; exact hBq_apply _
        rw [hs'_eq]; simp only [c, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      rw [mextDeriv_congr_of_eventuallyEq hev]
      have hsmul_d : mextDeriv (c • wedgeTuple θ l (powersetCard.ofFinEmbEquiv.symm s')).1 p =
          c • mextDeriv (wedgeTuple θ l (powersetCard.ofFinEmbEquiv.symm s')).1 p := by
        rw [← mextDerivₗ_apply, ← mextDerivₗ_apply, map_smul]; rfl
      rw [hsmul_d, mextDeriv_wedgeTuple_eq_zero hθ_d0, smul_zero]
    · have hpair : ∃ j₁ j₂, j₁ ≠ j₂ ∧ f j₁ = f j₂ := by
        by_contra h; push Not at h
        exact hf fun j₁ j₂ hfj ↦ by_contra fun hne ↦ h j₁ j₂ hne hfj
      obtain ⟨j₁, j₂, hne, hfj⟩ := hpair
      have hev : ∀ᶠ q in 𝓝 p,
          (SmoothForm.hodgeStar o hml (wedgeTuple θ (m + 1) f)).1 q =
            (0 : RoughForm 𝓘(ℝ, E) M ℝ l) q := by
        filter_upwards [hV] with q hq
        have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
          VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
        rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply,
          wedgeTuple_apply_eq_alternatingFormEquiv hσ (fun i ↦ E_frame i q) hq.2,
          (ιMulti ℝ (m + 1)).map_eq_zero_of_eq _ (by simp [hfj]) hne, map_zero, map_zero]; rfl
      rw [mextDeriv_congr_of_eventuallyEq hev, mextDeriv_zero, Pi.zero_apply]
  have hlk : l + 1 + m = 2 * n := by omega
  change (SmoothForm.codifferential o hml (wedgeTuple θ (m + 1) f)).1 p = 0
  rw [SmoothForm.codifferential_apply o hml hlk]
  simp only [Submodule.coe_smul, Pi.smul_apply, SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply,
    mextDerivₗ_apply]
  rw [← SmoothForm.coe_hodgeStar o hml, hstar_d0, map_zero, smul_zero]

/-- Local expansion of any smooth `m`-form in the normal coframe wedge basis. -/
private lemma normalCoframe_expand_form
    (hσ : σ.IsKahler E) {n : ℕ} (_hn : Module.finrank ℂ E = n) {p : M}
    {U : Set (TangentSpace 𝓘(ℝ, E) p)}
    (hU : let _ := TauCeti.kahlerRiemannianBundle hσ
      TauCeti.Manifold.IsNormalDomain 𝓘(ℝ, E) M p U)
    (b : let _ := TauCeti.kahlerRiemannianBundle hσ
      OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) p))
    (θ : Fin (2 * n) → SmoothForm 𝓘(ℝ, E) M ℝ 1)
    (hV : let _ := TauCeti.kahlerRiemannianBundle hσ
      ∀ᶠ q in 𝓝 p, q ∈ Manifold.riemannianExp 𝓘(ℝ, E) M p '' U ∧
      ∀ i, have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
        have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
          VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
        (θ i).1 q = alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) q) 1
          (ιMulti ℝ 1 ![TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M p U b i q]))
    (m : ℕ) (η : SmoothForm 𝓘(ℝ, E) M ℝ m) :
    let _ := TauCeti.kahlerRiemannianBundle hσ
    ∃ g : powersetCard (Fin (2 * n)) m → C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ s, ∀ᶠ q in 𝓝 p, g s q =
        η.1 q (fun j ↦ TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M p U b
          (powersetCard.ofFinEmbEquiv.symm s j) q)) ∧
      ∀ᶠ q in 𝓝 p, η.1 q =
        (∑ s : powersetCard (Fin (2 * n)) m,
          SmoothForm.funSMulₗ (g s) (wedgeTuple θ m (powersetCard.ofFinEmbEquiv.symm s))).1 q := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let E_frame := fun i ↦ TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M p U b i
  let g : powersetCard (Fin (2 * n)) m → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := fun s ↦
    ⟨fun q ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) q) m (η.1 q)
        ((wedgeTuple θ m (powersetCard.ofFinEmbEquiv.symm s)).1 q),
      η.isSmoothForm.contMDiff_alternatingFormInner
        (wedgeTuple θ m (powersetCard.ofFinEmbEquiv.symm s)).isSmoothForm⟩
  refine ⟨g, ?_, ?_⟩
  · intro s; filter_upwards [hV] with q hq
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
    change alternatingFormInner (TangentSpace 𝓘(ℝ, E) q) m (η.1 q)
        ((wedgeTuple θ m (powersetCard.ofFinEmbEquiv.symm s)).1 q) = _
    rw [wedgeTuple_apply_eq_alternatingFormEquiv hσ (fun i ↦ E_frame i q) hq.2,
      alternatingFormInner_apply, LinearEquiv.symm_apply_apply,
      inner_alternatingFormEquiv_symm_ιMulti]
  · filter_upwards [hV] with q hq
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
    let Bq : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) q) :=
      OrthonormalBasis.mk (hU.orthonormal_normalOrthonormalFrame b hq.1)
        ((hU.isLocalFrameOn_normalOrthonormalFrame b).generating hq.1)
    have hBq_apply : ∀ i, Bq i = E_frame i q := fun i ↦ by simp [Bq, E_frame]
    have hdual : LinearMap.BilinForm.dualBasis (innerₗ (TangentSpace 𝓘(ℝ, E) q))
        nondegenerate_inner Bq.toBasis = Bq.toBasis := by
      ext i; refine InnerProductSpace.ext_inner_left_basis Bq.toBasis fun j ↦ ?_
      rw [real_inner_comm, Module.Basis.inner_dualBasis_left, OrthonormalBasis.coe_toBasis,
        orthonormal_iff_ite.mp Bq.orthonormal, ← OrthonormalBasis.coe_toBasis,
        Bq.toBasis.repr_self, Finsupp.single_apply]
    have hsymm := Bq.toBasis.alternatingFormEquiv_symm_eq_sum (η.1 q)
    rw [hdual] at hsymm
    have heq := congrArg (alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) q) m) hsymm
    rw [LinearEquiv.apply_symm_apply, map_sum] at heq
    rw [heq, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, SmoothForm.coe_funSMulₗ]
    change _ = (alternatingFormInner (TangentSpace 𝓘(ℝ, E) q) m (η.1 q)
      ((wedgeTuple θ m (powersetCard.ofFinEmbEquiv.symm s)).1 q)) •
      (wedgeTuple θ m (powersetCard.ofFinEmbEquiv.symm s)).1 q
    rw [wedgeTuple_apply_eq_alternatingFormEquiv hσ (fun i ↦ E_frame i q) hq.2,
      alternatingFormInner_apply, LinearEquiv.symm_apply_apply,
      inner_alternatingFormEquiv_symm_ιMulti]
    congr 1
    · congr 1; ext j; simp [hBq_apply]
    · congr 2; ext j; simp [hBq_apply]

/-- On a normal coframe basis element `wedgeTuple θ k s`, the Kähler defect vanishes at `p`. -/
private lemma kahlerDefect_normalCoframe_basis
    (hσ : σ.IsKahler E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk_lt : k < 2 * n) {p : M}
    {U : Set (TangentSpace 𝓘(ℝ, E) p)}
    (b : let _ := TauCeti.kahlerRiemannianBundle hσ
      OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) p))
    (θ : Fin (2 * n) → SmoothForm 𝓘(ℝ, E) M ℝ 1)
    (hV_alt : let _ := TauCeti.kahlerRiemannianBundle hσ
      ∀ᶠ q in 𝓝 p, q ∈ Manifold.riemannianExp 𝓘(ℝ, E) M p '' U ∧
      ∀ i, have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
        have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
          VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
        (θ i).1 q = alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) q) 1
          (ιMulti ℝ 1 ![TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M p U b i q]))
    (hθ_dC0 : ∀ i,
      ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM (θ i))).1 p = 0)
    (hcodiff_tuple : let _ := TauCeti.kahlerRiemannianBundle hσ
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      ∀ {m l : ℕ} (hml : m + 1 + l = 2 * n) (f : Fin (m + 1) → Fin (2 * n)),
        (SmoothForm.codifferential (kahlerOrientation (M := M) hn) hml
          (wedgeTuple θ (m + 1) f)).1 p = 0)
    (cσ : powersetCard (Fin (2 * n)) 2 → C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hσ_exp : ∀ᶠ q in 𝓝 p, σ.1 q = (∑ s : powersetCard (Fin (2 * n)) 2,
      SmoothForm.funSMulₗ (cσ s) (wedgeTuple θ 2 (powersetCard.ofFinEmbEquiv.symm s))).1 q)
    (hcσ_grad : let _ := TauCeti.kahlerRiemannianBundle hσ
      ∀ t : powersetCard (Fin (2 * n)) 2, Manifold.mgradient 𝓘(ℝ, E) (cσ t) p = 0)
    (s : powersetCard (Fin (2 * n)) k) :
    (kahlerDefect hσ hn k (SmoothForm.mapCoeff Complex.ofRealCLM
      (wedgeTuple θ k (powersetCard.ofFinEmbEquiv.symm s)))).1 p = 0 := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let o := kahlerOrientation (M := M) hn
  let E_frame := fun i ↦ TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M p U b i
  let β := wedgeTuple θ k (powersetCard.ofFinEmbEquiv.symm s)
  have hterm1 : (lefschetzCodiff hσ hn k (SmoothForm.mapCoeff Complex.ofRealCLM β)).1 p = 0 := by
    cases k with
    | zero => rfl
    | succ k' =>
      have hsum : k' + 1 + (2 * n - (k' + 1)) = 2 * n := by omega
      have hcod0 : (complexCodifferential hσ hn k'
          (SmoothForm.mapCoeff Complex.ofRealCLM β)).1 p = 0 := by
        rw [complexCodifferential_mapCoeff_ofReal hσ hn hsum]; ext v
        have h0 := hcodiff_tuple hsum (powersetCard.ofFinEmbEquiv.symm s)
        simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
        change Complex.ofRealCLM ((SmoothForm.codifferential o hsum
          (wedgeTuple θ (k' + 1) (powersetCard.ofFinEmbEquiv.symm s))).1 p v) = 0
        rw [h0]; simp
      ext v
      simp only [lefschetzCodiff, LinearMap.comp_apply, kahlerLefschetz_apply,
        SmoothForm.wedgeWith_apply, hcod0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
        map_zero, zero_apply, smul_zero, Finset.sum_const_zero]
  have hterm2 : (complexCodifferential hσ hn (k + 1)
      (kahlerLefschetz σ k (SmoothForm.mapCoeff Complex.ofRealCLM β))).1 p = 0 := by
    rw [kahlerLefschetz_ofReal]
    by_cases hk2 : k + 2 ≤ 2 * n
    · have hsum2 : k + 1 + 1 + (2 * n - (k + 2)) = 2 * n := by omega
      rw [complexCodifferential_mapCoeff_ofReal hσ hn hsum2]
      let f_app (t : powersetCard (Fin (2 * n)) 2) : Fin (k + 2) → Fin (2 * n) :=
        Fin.append (⇑(powersetCard.ofFinEmbEquiv.symm s)) (⇑(powersetCard.ofFinEmbEquiv.symm t))
      let γ : SmoothForm 𝓘(ℝ, E) M ℝ (k + 2) := ∑ t : powersetCard (Fin (2 * n)) 2,
        SmoothForm.funSMulₗ (cσ t) (wedgeTuple θ (k + 2) (f_app t))
      have hev_wedge : ∀ᶠ q in 𝓝 p, (β.wedge σ).1 q = γ.1 q := by
        filter_upwards [hV_alt, hσ_exp] with q hq hσq
        have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
          VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
        let L : (TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
            (TangentSpace 𝓘(ℝ, E) q [⋀^Fin (k + 2)]→L[ℝ] ℝ) :=
          { toFun := (β.1 q).wedge
            map_add' := ContinuousAlternatingMap.wedge_add_right (β.1 q)
            map_smul' := fun c x ↦ ContinuousAlternatingMap.wedge_smul_right c (β.1 q) x }
        have hL : (β.wedge σ).1 q = L (σ.1 q) := by
          rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
            ← ContinuousAlternatingMap.wedge_def]; rfl
        rw [hL, hσq, Submodule.coe_sum, Finset.sum_apply, map_sum]
        simp only [γ, Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
        change (β.1 q).wedge ((cσ t q) • (wedgeTuple θ 2 (powersetCard.ofFinEmbEquiv.symm t)).1 q) =
          (cσ t q) • (wedgeTuple θ (k + 2) (f_app t)).1 q
        rw [ContinuousAlternatingMap.wedge_smul_right,
          wedgeTuple_apply_eq_alternatingFormEquiv hσ (fun i ↦ E_frame i q) hq.2,
          wedgeTuple_apply_eq_alternatingFormEquiv hσ (fun i ↦ E_frame i q) hq.2,
          wedgeTuple_apply_eq_alternatingFormEquiv hσ (fun i ↦ E_frame i q) hq.2,
          ← alternatingFormEquiv_wedge, exteriorPower.wedge_ιMulti]
        congr 3; ext j; refine Fin.addCases ?_ ?_ j <;> intro i <;> simp [f_app]
      have hcod_eq : (SmoothForm.codifferential o hsum2 (β.wedge σ)).1 p =
          (SmoothForm.codifferential o hsum2 γ).1 p := by
        have hlk : (2 * n - (k + 2)) + 1 + (k + 1) = 2 * n := by omega
        rw [SmoothForm.codifferential_apply o hsum2 hlk,
          SmoothForm.codifferential_apply o hsum2 hlk]
        have hstar_ev : ∀ᶠ q in 𝓝 p,
            (SmoothForm.hodgeStar o hsum2 (β.wedge σ)).1 q =
              (SmoothForm.hodgeStar o hsum2 γ).1 q :=
          hev_wedge.mono fun q hq ↦ by
            rw [SmoothForm.coe_hodgeStar, SmoothForm.coe_hodgeStar,
              RoughForm.hodgeStar_apply, RoughForm.hodgeStar_apply, hq]
        simp only [Submodule.coe_smul, Pi.smul_apply, SmoothForm.coe_hodgeStar,
          RoughForm.hodgeStar_apply, mextDerivₗ_apply]
        rw [← SmoothForm.coe_hodgeStar o hsum2, ← SmoothForm.coe_hodgeStar o hsum2,
          mextDeriv_congr_of_eventuallyEq hstar_ev]
      have hcod_γ : (SmoothForm.codifferential o hsum2 γ).1 p = 0 := by
        simp only [γ, map_sum, Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hleib := congrArg (fun (η : RoughForm 𝓘(ℝ, E) M ℝ (k + 1)) ↦ η p)
          (SmoothForm.coe_codifferential_funSMulₗ o hsum2 (cσ t) (wedgeTuple θ (k + 2) (f_app t)))
        rw [hleib, Pi.sub_apply]
        have h0 := hcodiff_tuple (m := k + 1) hsum2 (f_app t)
        rw [h0, smul_zero, zero_sub]
        ext v; simp only [ContinuousAlternatingMap.neg_apply, RoughForm.interior_apply,
          hcσ_grad t, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, neg_eq_zero]
        exact ((wedgeTuple θ (k + 2) (f_app t)).1 p).map_coord_zero 0 rfl
      ext v
      have h0 : (SmoothForm.codifferential o hsum2 (β.wedge σ)).1 p = 0 := hcod_eq.trans hcod_γ
      simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      rw [h0]; simp
    · simp [complexCodifferential_eq_zero_of_lt hσ hn hk2]
  have hterm3 : ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM β)).1 p = 0 :=
    dC_wedgeTuple_eq_zero hθ_dC0 k _
  change (lefschetzCodiff hσ hn k _).1 p - (complexCodifferential hσ hn (k + 1) _).1 p -
    ((ofComplexManifold E M).dC _).1 p = 0
  rw [hterm1, hterm2, hterm3, sub_zero, sub_zero]

/-- **Vanishing of the Kähler commutator defect**: `[L_σ, d*] = d^c` on every Hausdorff Kähler
manifold `(M, σ)`. -/
private lemma kahlerDefect_eq_zero [T2Space M] (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    kahlerDefect hσ hn k φ = 0 := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hfr : Module.finrank ℝ E = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hn]
  by_cases hk : 2 * n ≤ k
  · exact SmoothForm.eq_zero_of_finrank_lt (by omega) _
  have hk_lt : k < 2 * n := by omega
  suffices hreal : ∀ (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (p : M),
      (kahlerDefect hσ hn k (SmoothForm.mapCoeff Complex.ofRealCLM α)).1 p = 0 by
    rw [smoothForm_eq_ofReal_re_add_I_smul_im φ, map_add, map_smul]; ext p v; simp [hreal]
  intro α p
  let o := kahlerOrientation (M := M) hn
  let J := ofComplexManifold E M
  have hK : J.IsKahlerStructure := isKahlerStructure_ofComplexManifold hσ
  have ht : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E)).torsion
  obtain ⟨r, -, hU⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := 𝓘(ℝ, E)) p
  let U := Metric.ball (0 : TangentSpace 𝓘(ℝ, E) p) r
  let W := Manifold.riemannianExp 𝓘(ℝ, E) M p '' U
  have hWopen : IsOpen W := hU.isOpen_image
  have hpW : p ∈ W := hU.self_mem_image
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) p
  have hfrp : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) p) = 2 * n :=
    (o.fact_finrank_tangentSpace p).out
  let b : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) p)).reindex (finCongr hfrp)
  let E_frame : Fin (2 * n) → Π q : M, TangentSpace 𝓘(ℝ, E) q :=
    fun i ↦ TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M p U b i
  obtain ⟨ρ, -, hρ_supp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.mp
    (hWopen.mem_nhds hpW)
  have hV : ∀ᶠ q in 𝓝 p, q ∈ W ∧ ρ q = 1 :=
    Filter.Eventually.and (hWopen.mem_nhds hpW) ρ.eventuallyEq_one
  have hθ_smooth : ∀ i : Fin (2 * n), IsSmoothForm 𝓘(ℝ, E) ∞
      (fun q ↦ ρ q • ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) q) ℝ
        (0 : Fin 1) (TauCeti.Manifold.normalCoframe 𝓘(ℝ, E) M p U b i q)) := by
    intro i; rw [isSmoothForm_def]; intro q
    by_cases hq : q ∈ W
    · have hc : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x
            (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ (0 : Fin 1)
              (TauCeti.Manifold.normalCoframe 𝓘(ℝ, E) M p U b i x))) q :=
        contMDiffAt_ofSubsingleton_iff.mpr
          ((hU.contMDiffOn_normalCoframe b i).contMDiffAt (hWopen.mem_nhds hq))
      exact (ρ.contMDiff q).smul_section hc
    · refine ((IsSmoothForm.zero (I := 𝓘(ℝ, E)) (M := M) (F := ℝ) (k := 1) ∞).contMDiff q)
        |>.congr_of_eventuallyEq ?_
      have hq_not : q ∉ tsupport ρ := fun h ↦ hq (hρ_supp h)
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hq_not] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  let θ : Fin (2 * n) → SmoothForm 𝓘(ℝ, E) M ℝ 1 := fun i ↦
    ⟨fun q ↦ ρ q • ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) q) ℝ (0 : Fin 1)
      (TauCeti.Manifold.normalCoframe 𝓘(ℝ, E) M p U b i q),
      (hθ_smooth i).mem_smoothBundleForms⟩
  have hV_alt : ∀ᶠ q in 𝓝 p, q ∈ W ∧
      ∀ i, have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
          VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
        (θ i).1 q = alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) q) 1
          (ιMulti ℝ 1 ![E_frame i q]) := by
    filter_upwards [hV] with q hq
    refine ⟨hq.1, fun i ↦ ?_⟩
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
    ext w; rw [alternatingFormEquiv_ιMulti_apply]
    simp only [θ, hq.2, one_smul, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      TauCeti.Manifold.normalCoframe_apply, Matrix.det_fin_one, Matrix.of_apply,
      Matrix.cons_val_zero, E_frame]
  have hθ_d0 : ∀ i : Fin (2 * n), mextDeriv (θ i).1 p = 0 := by
    intro i
    refine ht.mextDeriv_eq_zero_of_isLocalFrameOn
      (n := ∞) (by simp) (hWopen.mem_nhds hpW) (hU.isLocalFrameOn_normalOrthonormalFrame b)
      (fun j ↦ hU.leviCivitaConnection_normalOrthonormalFrame_self b j)
      ((θ i).mdifferentiableAt p) fun j ↦ ?_
    have hev : (fun q ↦ (θ i).1 q ![E_frame j q]) =ᶠ[𝓝 p]
        fun _ ↦ if i = j then (1 : ℝ) else 0 := by
      filter_upwards [hV] with q hq
      simp only [θ, hq.2, one_smul, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        Matrix.cons_val_zero, E_frame]
      exact hU.normalCoframe_normalOrthonormalFrame b hq.1 i j
    rw [hev.mvfderiv_eq, mvfderiv_const]
  have hJ_inner_deriv : ∀ i j : Fin (2 * n),
      mvfderiv 𝓘(ℝ, E) (fun q ↦ ⟪E_frame i q, J q (E_frame j q)⟫) p = 0 := by
    intro i j; ext v
    have hJmd : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E))
        (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun q : M ↦ TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q)
          q (J.toEndomorphism q)) p :=
      J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)
    have h1 := hU.inner_hom_eq_mvfderiv_inner_normalOrthonormalFrame b hJmd v i j
    rw [hK.leviCivita_hom_eq_zero p v (b j), inner_zero_right] at h1; exact h1.symm
  have hθ_dC0 : ∀ i : Fin (2 * n),
      (J.dC (SmoothForm.mapCoeff Complex.ofRealCLM (θ i))).1 p = 0 := by
    intro i
    refine dC_apply_eq_zero_of_mextDeriv_eq_zero (hθ_d0 i) ?_
    refine ht.mextDeriv_eq_zero_of_isLocalFrameOn
      (n := ∞) (by simp) (hWopen.mem_nhds hpW) (hU.isLocalFrameOn_normalOrthonormalFrame b)
      (fun j ↦ hU.leviCivitaConnection_normalOrthonormalFrame_self b j)
      ((J.covectorComplexStructure (θ i)).mdifferentiableAt p) fun j ↦ ?_
    have hev : (fun q ↦ (J.covectorComplexStructure (θ i)).1 q ![E_frame j q]) =ᶠ[𝓝 p]
        -(fun q ↦ ⟪E_frame i q, J q (E_frame j q)⟫) := by
      filter_upwards [hV] with q hq
      rw [J.covectorComplexStructure_apply_vec]; simp [θ, hq.2, E_frame]
    rw [hev.mvfderiv_eq, mvfderiv_neg, hJ_inner_deriv i j, neg_zero]
  let ε : ℝ := riemannianVolumeForm o p b
  have hε_abs : |ε| = 1 := abs_riemannianVolumeForm_apply_orthonormal o p b
  have hvol_cont : Continuous (fun q ↦
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) q) (2 * n)
        (riemannianVolumeForm o q) ((wedgeTuple θ (2 * n) id).1 q)) :=
    ((isSmoothForm_riemannianVolumeForm o).contMDiff_alternatingFormInner
      (wedgeTuple θ (2 * n) id).isSmoothForm).continuous
  have hvol_eq : ∀ᶠ q in 𝓝 p,
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) q) (2 * n)
        (riemannianVolumeForm o q) ((wedgeTuple θ (2 * n) id).1 q) =
          riemannianVolumeForm o q (fun i ↦ E_frame i q) := by
    filter_upwards [hV_alt] with q hq
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) q) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) q
    rw [wedgeTuple_apply_eq_alternatingFormEquiv hσ (fun i ↦ E_frame i q) hq.2 (2 * n) id,
      alternatingFormInner_apply, LinearEquiv.symm_apply_apply,
      inner_alternatingFormEquiv_symm_ιMulti]; rfl
  have hvol_p : riemannianVolumeForm o p (fun i ↦ E_frame i p) = ε := by
    congr 1; ext i; exact hU.normalOrthonormalFrame_self b i
  have hvol_const : ∀ᶠ q in 𝓝 p, riemannianVolumeForm o q (fun i ↦ E_frame i q) = ε := by
    have hpos_p : 0 < ε * alternatingFormInner (TangentSpace 𝓘(ℝ, E) p) (2 * n)
        (riemannianVolumeForm o p) ((wedgeTuple θ (2 * n) id).1 p) := by
      rw [hvol_eq.self_of_nhds, hvol_p, ← sq, ← sq_abs, hε_abs]; norm_num
    have hpos_ev := (continuous_const.mul hvol_cont).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hpos_p)
    filter_upwards [hV, hvol_eq, hpos_ev] with q hq hve hpos
    simp only [Pi.mul_apply, hve] at hpos
    let Bq : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) q) :=
      OrthonormalBasis.mk (hU.orthonormal_normalOrthonormalFrame b hq.1)
        ((hU.isLocalFrameOn_normalOrthonormalFrame b).generating hq.1)
    have habsq : |riemannianVolumeForm o q (fun i ↦ E_frame i q)| = 1 := by
      simpa [Bq, E_frame] using abs_riemannianVolumeForm_apply_orthonormal o q Bq
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hε_abs with hε1 | hε1 <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habsq with hq1 | hq1 <;> nlinarith
  have hcodiff_tuple : ∀ {m l : ℕ} (hml : m + 1 + l = 2 * n) (f : Fin (m + 1) → Fin (2 * n)),
      (SmoothForm.codifferential o hml (wedgeTuple θ (m + 1) f)).1 p = 0 :=
    fun hml f ↦ normalCoframe_codifferential_eq_zero hσ hn hU b θ hV_alt hθ_d0 hvol_const hml f
  obtain ⟨cσ, hcσ_ev, hσ_exp⟩ := normalCoframe_expand_form hσ hn hU b θ hV_alt 2 σ
  have hcσ_grad : ∀ t : powersetCard (Fin (2 * n)) 2, Manifold.mgradient 𝓘(ℝ, E) (cσ t) p = 0 := by
    intro t; refine Manifold.mgradient_eq_zero_iff.2 ?_
    have hev : (cσ t : M → ℝ) =ᶠ[𝓝 p] -(fun q ↦
        ⟪E_frame (powersetCard.ofFinEmbEquiv.symm t 0) q,
          J q (E_frame (powersetCard.ofFinEmbEquiv.symm t 1) q)⟫) := by
      filter_upwards [hcσ_ev t] with q hq
      rw [hq]
      have hv2 : (fun j : Fin 2 ↦ E_frame (powersetCard.ofFinEmbEquiv.symm t j) q) =
          ![E_frame (powersetCard.ofFinEmbEquiv.symm t 0) q,
            E_frame (powersetCard.ofFinEmbEquiv.symm t 1) q] := by ext j; fin_cases j <;> rfl
      rw [hv2, ← SmoothBundleForm.eval₂_apply]
      have hinner := hσ.toContMDiffRiemannianMetric_inner q
        (E_frame (powersetCard.ofFinEmbEquiv.symm t 0) q)
        (J q (E_frame (powersetCard.ofFinEmbEquiv.symm t 1) q))
      rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at hinner
      have hinner' : ⟪E_frame (powersetCard.ofFinEmbEquiv.symm t 0) q,
          J q (E_frame (powersetCard.ofFinEmbEquiv.symm t 1) q)⟫ =
          -σ.eval₂ q (E_frame (powersetCard.ofFinEmbEquiv.symm t 0) q)
            (E_frame (powersetCard.ofFinEmbEquiv.symm t 1) q) := hinner
      change _ = -⟪_, _⟫; linarith
    rw [hev.mvfderiv_eq, mvfderiv_neg, hJ_inner_deriv, neg_zero]
  obtain ⟨g, -, hα_exp⟩ := normalCoframe_expand_form hσ hn hU b θ hV_alt k α
  let α' : SmoothForm 𝓘(ℝ, E) M ℝ k := ∑ s : powersetCard (Fin (2 * n)) k,
    SmoothForm.funSMulₗ (g s) (wedgeTuple θ k (powersetCard.ofFinEmbEquiv.symm s))
  have hdiff0 : ∀ᶠ q in 𝓝 p,
      (SmoothForm.mapCoeff Complex.ofRealCLM α - SmoothForm.mapCoeff Complex.ofRealCLM α').1 q =
        0 := by
    filter_upwards [hα_exp] with q hq
    ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, α', hq]
  have hloc := kahlerDefect_apply_eq_zero_of_eventuallyEq_zero hσ hn hdiff0
  rw [map_sub, Submodule.coe_sub, Pi.sub_apply, sub_eq_zero] at hloc; rw [hloc]
  have hmap_α' : SmoothForm.mapCoeff Complex.ofRealCLM α' = ∑ s : powersetCard (Fin (2 * n)) k,
      SmoothForm.funSMulₗ (g s) (SmoothForm.mapCoeff Complex.ofRealCLM
        (wedgeTuple θ k (powersetCard.ofFinEmbEquiv.symm s))) := by
    ext q v
    simp only [α', map_sum, Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_funSMulₗ]
  rw [hmap_α', map_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [kahlerDefect_funSMulₗ, SmoothForm.coe_funSMulₗ]
  change (g s) p • (kahlerDefect hσ hn k _).1 p = 0
  rw [kahlerDefect_normalCoframe_basis hσ hn hk_lt b θ hV_alt hθ_dC0 hcodiff_tuple cσ hσ_exp
    hcσ_grad s, smul_zero]

end KahlerCommutator

/-! ### Part 3: First-Order Kähler Identities and Anticommutation Relations -/

section MainIdentities

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Degree-zero Kähler commutator identity**: `-d* (L_σ φ) = d^c φ` for every smooth complex
`0`-form `φ` on a Hausdorff Kähler manifold `(M, σ)`. -/
theorem kahler_commutator_lefschetz_codifferential_zero [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    -complexCodifferential hσ hn 1 (kahlerLefschetz σ 0 φ) = (ofComplexManifold E M).dC φ := by
  have h := kahlerDefect_eq_zero hσ hn 0 φ
  change 0 - complexCodifferential hσ hn 1 (kahlerLefschetz σ 0 φ) -
    (ofComplexManifold E M).dC φ = 0 at h
  rw [zero_sub, sub_eq_zero] at h; exact h

/-- **First-order Kähler commutator identity**: `[L_σ, d*] = d^c` on smooth complex `(k + 1)`-forms
on any Hausdorff Kähler manifold `(M, σ)`. -/
theorem kahler_commutator_lefschetz_codifferential [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    kahlerLefschetz σ k (complexCodifferential hσ hn k φ) -
      complexCodifferential hσ hn (k + 2) (kahlerLefschetz σ (k + 1) φ) =
      (ofComplexManifold E M).dC φ := by
  have h := kahlerDefect_eq_zero hσ hn (k + 1) φ
  change kahlerLefschetz σ k (complexCodifferential hσ hn k φ) -
    complexCodifferential hσ hn (k + 2) (kahlerLefschetz σ (k + 1) φ) -
    (ofComplexManifold E M).dC φ = 0 at h
  exact sub_eq_zero.mp h

omit [FiniteDimensional ℂ E] in
/-- The complexified Kähler form `σ` has bidegree `(1, 1)`. -/
private lemma isOfType_kahlerForm (hσ : σ.IsKahler E) :
    (SmoothForm.mapCoeff Complex.ofRealCLM σ).IsOfType (ofComplexManifold E M) 1 1 := by
  refine SmoothForm.isOfType_iff.mpr ⟨rfl, ?_⟩; ext x v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hJ : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
      σ.1 x ![(ofComplexManifold E M) x u, w] + σ.1 x ![u, (ofComplexManifold E M) x w] = 0 := by
    intro u w; have h1 := hσ.compatible.invariant.apply x u ((ofComplexManifold E M) x w)
    rw [SmoothAlmostComplexStructure.apply_apply, SmoothBundleForm.eval₂_neg_right] at h1
    rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply]; linarith
  simp only [ContMDiffSection.coe_alternatingDerivation,
    ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_two,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Nat.cast_one, sub_self, zero_mul, zero_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hu0 : Function.update (![v 0, v 1] : Fin 2 → TangentSpace 𝓘(ℝ, E) x) 0
      ((ofComplexManifold E M).toEndomorphism x (v 0)) =
      ![(ofComplexManifold E M) x (v 0), v 1] := by ext i; fin_cases i <;> rfl
  have hu1 : Function.update (![v 0, v 1] : Fin 2 → TangentSpace 𝓘(ℝ, E) x) 1
      ((ofComplexManifold E M).toEndomorphism x (v 1)) =
      ![v 0, (ofComplexManifold E M) x (v 1)] := by ext i; fin_cases i <;> rfl
  rw [hu0, hu1, ← map_add, hJ (v 0) (v 1), map_zero]; rfl

omit [FiniteDimensional ℂ E] in
/-- The Lefschetz operator `L_σ` has bidegree `(1, 1)`. -/
theorem isOfType_kahlerLefschetz (hσ : σ.IsKahler E) {k p q : ℕ}
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    (kahlerLefschetz σ k φ).IsOfType (ofComplexManifold E M) (p + 1) (q + 1) := by
  rw [kahlerLefschetz_apply]
  exact hφ.wedgeWith (fun c a b ↦ by simp [mul_assoc]) (fun c a b ↦ by simp [mul_left_comm])
    (isOfType_kahlerForm hσ)

/-- **Degree-zero Dolbeault Kähler identity for `∂̄*`**: `-∂̄* (L_σ φ) = -i ∂ φ`. -/
theorem kahler_commutator_lefschetz_delBarStar_zero [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    -delBarStar hσ hn 1 (kahlerLefschetz σ 0 φ) = (-Complex.I) • (ofComplexManifold E M).del φ := by
  have h0 : φ.IsOfType (ofComplexManifold E M) 0 0 := SmoothForm.isOfType_zero_zero φ _
  have hL := isOfType_kahlerLefschetz hσ h0
  have h := kahler_commutator_lefschetz_codifferential_zero hσ hn φ
  rw [complexCodifferential_eq_delStar_add_delBarStar, neg_add,
    (ofComplexManifold E M).dC_apply, smul_sub] at h
  have hp := congrArg ((ofComplexManifold E M).typeProjection 1 0) h
  rw [map_add, map_neg, map_neg, map_sub, map_smul, map_smul,
    (isOfType_delStar hσ hn hL).typeProjection_of_ne (by decide),
    (isOfType_delBarStar hσ hn hL).typeProjection_self,
    h0.del.typeProjection_self, h0.delBar.typeProjection_of_ne (by decide)] at hp
  simpa [neg_smul] using hp

/-- **Degree-zero Dolbeault Kähler identity for `∂*`**: `-∂* (L_σ φ) = i ∂̄ φ`. -/
theorem kahler_commutator_lefschetz_delStar_zero [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    -delStar hσ hn 1 (kahlerLefschetz σ 0 φ) = Complex.I • (ofComplexManifold E M).delBar φ := by
  have h0 : φ.IsOfType (ofComplexManifold E M) 0 0 := SmoothForm.isOfType_zero_zero φ _
  have hL := isOfType_kahlerLefschetz hσ h0
  have h := kahler_commutator_lefschetz_codifferential_zero hσ hn φ
  rw [complexCodifferential_eq_delStar_add_delBarStar, neg_add,
    (ofComplexManifold E M).dC_apply, smul_sub] at h
  have hp := congrArg ((ofComplexManifold E M).typeProjection 0 1) h
  rw [map_add, map_neg, map_neg, map_sub, map_smul, map_smul,
    (isOfType_delStar hσ hn hL).typeProjection_self,
    (isOfType_delBarStar hσ hn hL).typeProjection_of_ne (by decide),
    h0.del.typeProjection_of_ne (by decide), h0.delBar.typeProjection_self] at hp
  simpa using hp

omit [FiniteDimensional ℂ E] in
private lemma isOfType_neg {k p q : ℕ} {α : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hα : α.IsOfType (ofComplexManifold E M) p q) : (-α).IsOfType (ofComplexManifold E M) p q := by
  rw [SmoothForm.isOfType_iff] at hα ⊢; exact ⟨hα.1, by rw [map_neg, smul_neg, hα.2]⟩

omit [FiniteDimensional ℂ E] in
private lemma isOfType_sub {k p q : ℕ} {α β : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hα : α.IsOfType (ofComplexManifold E M) p q) (hβ : β.IsOfType (ofComplexManifold E M) p q) :
    (α - β).IsOfType (ofComplexManifold E M) p q := by
  rw [SmoothForm.isOfType_iff] at hα hβ ⊢; exact ⟨hα.1, by rw [map_sub, smul_sub, hα.2, hβ.2]⟩

/-- **First-order Dolbeault Kähler identity for `∂̄*`**: `[L_σ, ∂̄*] = -i ∂`. -/
theorem kahler_commutator_lefschetz_delBarStar [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    kahlerLefschetz σ k (delBarStar hσ hn k φ) -
      delBarStar hσ hn (k + 2) (kahlerLefschetz σ (k + 1) φ) =
      (-Complex.I) • (ofComplexManifold E M).del φ := by
  refine (ofComplexManifold E M).map_eq_of_forall_isOfType
    (f := kahlerLefschetz σ k ∘ₗ delBarStar hσ hn k -
      delBarStar hσ hn (k + 2) ∘ₗ kahlerLefschetz σ (k + 1))
    (g := (-Complex.I) • (ofComplexManifold E M).del) ?_ φ
  intro p q hpq ψ hψ
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  have hLψ := isOfType_kahlerLefschetz hσ hψ
  have h1 : (kahlerLefschetz σ k (delStar hσ hn k ψ) -
      delStar hσ hn (k + 2) (kahlerLefschetz σ (k + 1) ψ)).IsOfType
        (ofComplexManifold E M) p (q + 1) := by
    cases p with
    | zero =>
      rw [delStar_eq_zero_of_isOfType_zero hσ hn hψ, map_zero, zero_sub]
      exact isOfType_neg (isOfType_delStar hσ hn hLψ)
    | succ p' =>
      exact isOfType_sub (isOfType_kahlerLefschetz hσ (isOfType_delStar hσ hn hψ))
        (isOfType_delStar hσ hn hLψ)
  have h2 : (kahlerLefschetz σ k (delBarStar hσ hn k ψ) -
      delBarStar hσ hn (k + 2) (kahlerLefschetz σ (k + 1) ψ)).IsOfType
        (ofComplexManifold E M) (p + 1) q := by
    cases q with
    | zero =>
      rw [delBarStar_eq_zero_of_isOfType_zero hσ hn hψ, map_zero, zero_sub]
      exact isOfType_neg (isOfType_delBarStar hσ hn hLψ)
    | succ q' =>
      exact isOfType_sub (isOfType_kahlerLefschetz hσ (isOfType_delBarStar hσ hn hψ))
        (isOfType_delBarStar hσ hn hLψ)
  have h := kahler_commutator_lefschetz_codifferential hσ hn k ψ
  rw [complexCodifferential_eq_delStar_add_delBarStar,
    complexCodifferential_eq_delStar_add_delBarStar, map_add,
    (ofComplexManifold E M).dC_apply, smul_sub] at h
  have hrearr :
      (kahlerLefschetz σ k (delStar hσ hn k ψ) -
        delStar hσ hn (k + 2) (kahlerLefschetz σ (k + 1) ψ)) +
      (kahlerLefschetz σ k (delBarStar hσ hn k ψ) -
        delBarStar hσ hn (k + 2) (kahlerLefschetz σ (k + 1) ψ)) =
      Complex.I • (ofComplexManifold E M).delBar ψ -
        Complex.I • (ofComplexManifold E M).del ψ := by rw [← h]; abel
  have hp := congrArg ((ofComplexManifold E M).typeProjection (p + 1) q) hrearr
  have hne : (p + 1, q) ≠ (p, q + 1) := by simp
  rw [map_add, h1.typeProjection_of_ne hne, h2.typeProjection_self, map_sub, map_smul, map_smul,
    hψ.delBar.typeProjection_of_ne hne, hψ.del.typeProjection_self] at hp
  simpa [neg_smul] using hp

/-- **First-order Dolbeault Kähler identity for `∂*`**: `[L_σ, ∂*] = i ∂̄`. -/
theorem kahler_commutator_lefschetz_delStar [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    kahlerLefschetz σ k (delStar hσ hn k φ) -
      delStar hσ hn (k + 2) (kahlerLefschetz σ (k + 1) φ) =
      Complex.I • (ofComplexManifold E M).delBar φ := by
  have h := kahler_commutator_lefschetz_codifferential hσ hn k φ
  have hbar := kahler_commutator_lefschetz_delBarStar hσ hn k φ
  rw [complexCodifferential_eq_delStar_add_delBarStar,
    complexCodifferential_eq_delStar_add_delBarStar, map_add,
    (ofComplexManifold E M).dC_apply, smul_sub] at h
  have h1 : (kahlerLefschetz σ k (delStar hσ hn k φ) -
      delStar hσ hn (k + 2) (kahlerLefschetz σ (k + 1) φ)) +
      (kahlerLefschetz σ k (delBarStar hσ hn k φ) -
        delBarStar hσ hn (k + 2) (kahlerLefschetz σ (k + 1) φ)) =
      Complex.I • (ofComplexManifold E M).delBar φ -
        Complex.I • (ofComplexManifold E M).del φ := by rw [← h]; abel
  rw [hbar, neg_smul] at h1; rw [eq_sub_of_add_eq h1]; abel

/-- **Degree-zero anticommutation**: `∂̄* (∂ φ) = 0` for every smooth complex `0`-form `φ`. -/
theorem delBarStar_del_zero [T2Space M] (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    delBarStar hσ hn 0 ((ofComplexManifold E M).del φ) = 0 := by
  have h := congrArg (Complex.I • ·) (kahler_commutator_lefschetz_delBarStar_zero hσ hn φ)
  rw [smul_smul, mul_neg, Complex.I_mul_I, _root_.neg_neg, one_smul] at h
  rw [← h, smul_neg, map_neg, map_smul, delBarStar_delBarStar, smul_zero, neg_zero]

/-- **Degree-zero anticommutation**: `∂* (∂̄ φ) = 0` for every smooth complex `0`-form `φ`. -/
theorem delStar_delBar_zero [T2Space M] (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    delStar hσ hn 0 ((ofComplexManifold E M).delBar φ) = 0 := by
  have h := congrArg ((-Complex.I) • ·) (kahler_commutator_lefschetz_delStar_zero hσ hn φ)
  rw [smul_smul, neg_mul, Complex.I_mul_I, _root_.neg_neg, one_smul] at h
  rw [← h, smul_neg, map_neg, map_smul, delStar_delStar, smul_zero, neg_zero]

/-- **Second-order Kähler anticommutation**: `∂ ∂̄* + ∂̄* ∂ = 0` on smooth `(k + 1)`-forms. -/
theorem del_delBarStar_add_delBarStar_del [T2Space M] (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    (ofComplexManifold E M).del (delBarStar hσ hn k φ) +
      delBarStar hσ hn (k + 1) ((ofComplexManifold E M).del φ) = 0 := by
  have hdel_pos : ∀ (m : ℕ) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (m + 1)),
      (ofComplexManifold E M).del ψ = Complex.I • (kahlerLefschetz σ m (delBarStar hσ hn m ψ) -
        delBarStar hσ hn (m + 2) (kahlerLefschetz σ (m + 1) ψ)) := fun m ψ ↦ by
    have h := congrArg (Complex.I • ·) (kahler_commutator_lefschetz_delBarStar hσ hn m ψ)
    rw [smul_smul, mul_neg, Complex.I_mul_I, _root_.neg_neg, one_smul] at h; exact h.symm
  have hdel_zero : ∀ (ψ : SmoothForm 𝓘(ℝ, E) M ℂ 0), (ofComplexManifold E M).del ψ =
      Complex.I • (-delBarStar hσ hn 1 (kahlerLefschetz σ 0 ψ)) := fun ψ ↦ by
    have h := congrArg (Complex.I • ·) (kahler_commutator_lefschetz_delBarStar_zero hσ hn ψ)
    rw [smul_smul, mul_neg, Complex.I_mul_I, _root_.neg_neg, one_smul] at h; exact h.symm
  cases k with
  | zero =>
    rw [hdel_zero, hdel_pos, map_smul, map_sub, delBarStar_delBarStar, sub_zero, smul_neg,
      neg_add_cancel]
  | succ k' =>
    rw [hdel_pos k', hdel_pos (k' + 1), delBarStar_delBarStar, map_zero, zero_sub,
      map_smul, map_sub, delBarStar_delBarStar, sub_zero, smul_neg, neg_add_cancel]

/-- **Second-order Kähler anticommutation**: `∂̄ ∂* + ∂* ∂̄ = 0` on smooth `(k + 1)`-forms. -/
theorem delBar_delStar_add_delStar_delBar [T2Space M] (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    (ofComplexManifold E M).delBar (delStar hσ hn k φ) +
      delStar hσ hn (k + 1) ((ofComplexManifold E M).delBar φ) = 0 := by
  have hdelBar_pos : ∀ (m : ℕ) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ (m + 1)),
      (ofComplexManifold E M).delBar ψ = (-Complex.I) • (kahlerLefschetz σ m (delStar hσ hn m ψ) -
        delStar hσ hn (m + 2) (kahlerLefschetz σ (m + 1) ψ)) := fun m ψ ↦ by
    have h := congrArg ((-Complex.I) • ·) (kahler_commutator_lefschetz_delStar hσ hn m ψ)
    rw [smul_smul, neg_mul, Complex.I_mul_I, _root_.neg_neg, one_smul] at h; exact h.symm
  have hdelBar_zero : ∀ (ψ : SmoothForm 𝓘(ℝ, E) M ℂ 0), (ofComplexManifold E M).delBar ψ =
      (-Complex.I) • (-delStar hσ hn 1 (kahlerLefschetz σ 0 ψ)) := fun ψ ↦ by
    have h := congrArg ((-Complex.I) • ·) (kahler_commutator_lefschetz_delStar_zero hσ hn ψ)
    rw [smul_smul, neg_mul, Complex.I_mul_I, _root_.neg_neg, one_smul] at h; exact h.symm
  cases k with
  | zero =>
    rw [hdelBar_zero, hdelBar_pos, map_smul, map_sub, delStar_delStar, sub_zero, smul_neg,
      neg_add_cancel]
  | succ k' =>
    rw [hdelBar_pos k', hdelBar_pos (k' + 1), delStar_delStar, map_zero, zero_sub,
      map_smul, map_sub, delStar_delStar, sub_zero, smul_neg, neg_add_cancel]

end MainIdentities

end PaperLib.Geometry.Kahler
