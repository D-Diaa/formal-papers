module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarKahlerFlat

import PaperLib.AlgebraicGeometry.Cohomology.KollarKahlerNormal
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Global Kähler Commutator Identities on Complex Manifolds

This module proves the global Kähler identities on an arbitrary Kähler `d`-manifold `(M, σ)`:
* `[Λ_σ, ∂] = i ∂̄^*` (`lefschetzLambdaSmooth_del_sub`, `lefschetzLambdaSmooth_del_one`),
* `[Λ_σ, ∂̄] = -i ∂^*` (`lefschetzLambdaSmooth_delBar_sub`, `lefschetzLambdaSmooth_delBar_one`),
* `[Λ_σ, d] = i (∂̄^* - ∂^*)` (`lefschetzLambdaSmooth_mextDeriv_sub`,
  `lefschetzLambdaSmooth_mextDeriv_one`).

Proof outline:
1. Smooth complex Gram–Schmidt at a Kähler normal point `0 ∈ W ⊆ ℂᵈ` gives `M(z)` with `M(0) = I`,
   `DM(0) = 0`, and `σ_z(M(z) u, M(z) v) = ω₀(u, v)` near `0`, proving first-order agreement of
   `⋆_σ`, `Λ_σ`, `∂^*`, `∂̄^*` with the flat metric `ω₀`.
2. `exists_kahlerNormalChart` invokes `kahler_normal_coordinates_of_closed` around any `x₀ : M`.
3. Pulling back along Kähler normal charts reduces global commutators to `KollarFlatKahler`.

## Main declarations

* `AlgebraicGeometry.Kollar.exists_kahlerNormalChart`
* `AlgebraicGeometry.Kollar.lefschetzLambdaSmooth_del_sub`
* `AlgebraicGeometry.Kollar.lefschetzLambdaSmooth_del_one`
* `AlgebraicGeometry.Kollar.lefschetzLambdaSmooth_delBar_sub`
* `AlgebraicGeometry.Kollar.lefschetzLambdaSmooth_delBar_one`
* `AlgebraicGeometry.Kollar.lefschetzLambdaSmooth_mextDeriv_sub`
* `AlgebraicGeometry.Kollar.lefschetzLambdaSmooth_mextDeriv_one`
-/

@[expose] public section

noncomputable section

open Bundle Complex Filter Finset Function Set TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate ComplexOrder Matrix

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexKC (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-! ### 1. First-Order Invariance of `⋆_ℂ`, `Λ_σ`, `∂^*`, and `∂̄^*` at a Kähler Normal Point -/

section FirstOrderInvariance

/-- The `ℝ`-linear map `u ↦ A *ᵥ u` on `Fin d → ℂ` associated to a complex matrix `A`. -/
private def matRealCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ((Matrix.toLin' A).restrictScalars ℝ).toContinuousLinearMap

private lemma matRealCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) :
    matRealCLM A u = A *ᵥ u := rfl

private lemma matRealCLM_one {d : ℕ} :
    matRealCLM (1 : Matrix (Fin d) (Fin d) ℂ) = ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
  ext u a; simp [matRealCLM_apply]

/-- Hermitian pairing `H_σ(z)(u, v) = σ_z(u, i v) + i σ_z(u, v)` on `ℂᵈ` (conjugate-linear in `u`,
`ℂ`-linear in `v`, matching `∑ conj(u_a) v_a` when `σ_z = ω₀`). -/
private def kahlerHermPair {d : ℕ} {W : Opens (Fin d → ℂ)}
    (σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W) (z u v : Fin d → ℂ) : ℂ :=
  (openRealFormVal σ z ![u, Complex.I • v] : ℂ) +
    Complex.I * (openRealFormVal σ z ![u, v] : ℂ)

private lemma stdRealVec_eq_single {d : ℕ} (a : Fin d) :
    stdRealVec d a = Pi.single a (1 : ℂ) := rfl

private lemma kahlerHermPair_zero {d : ℕ} {W : Opens (Fin d → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W} {h0 : (0 : Fin d → ℂ) ∈ W}
    (hflat : ∀ u v : Fin d → ℂ, (σ.1 ⟨0, h0⟩ ![u, v] : ℂ) = stdKahlerForm d ![u, v])
    (u v : Fin d → ℂ) :
    kahlerHermPair σ 0 u v = ∑ a : Fin d, conj (u a) * v a := by
  have hf (x y : Fin d → ℂ) : (openRealFormVal σ 0 ![x, y] : ℂ) = stdKahlerForm d ![x, y] := by
    rw [openRealFormVal_of_mem σ h0]; exact hflat x y
  rw [kahlerHermPair, hf, hf, stdKahlerForm_apply, stdKahlerForm_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  apply Complex.ext <;> simp [Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]

private lemma kahlerHermPair_props {d : ℕ} {W : Opens (Fin d → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W} (hσ : σ.IsKahler (Fin d → ℂ))
    {z : Fin d → ℂ} (hz : z ∈ W) :
    (∀ u v, kahlerHermPair σ z v u = conj (kahlerHermPair σ z u v)) ∧
    (∀ u v₁ v₂, kahlerHermPair σ z u (v₁ + v₂) =
      kahlerHermPair σ z u v₁ + kahlerHermPair σ z u v₂) ∧
    (∀ c u v, kahlerHermPair σ z u (c • v) = c * kahlerHermPair σ z u v) ∧
    (∀ u, u ≠ 0 → 0 < openRealFormVal σ z ![u, Complex.I • u]) := by
  obtain ⟨_, ⟨hcompat, htame⟩⟩ := (SmoothTwoForm.isKahler_iff (E := Fin d → ℂ)).mp hσ
  have hJ (w : Fin d → ℂ) :
      ((ofComplexManifold (Fin d → ℂ) W).toEndomorphism ⟨z, hz⟩ w : Fin d → ℂ) =
        Complex.I • w := by rw [toEndomorphism_ofComplexManifold]; rfl
  have hinv (u v : Fin d → ℂ) :
      openRealFormVal σ z ![Complex.I • u, Complex.I • v] = openRealFormVal σ z ![u, v] := by
    rw [openRealFormVal_of_mem σ hz]
    let u' : TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨z, hz⟩ : W) := u
    let v' : TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨z, hz⟩ : W) := v
    have h := (SmoothTwoForm.invariant_iff.mp hcompat) ⟨z, hz⟩ u' v'
    dsimp only at h
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply] at h
    have h' : (σ.1 ⟨z, hz⟩ : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
        ![((ofComplexManifold (Fin d → ℂ) W).toEndomorphism ⟨z, hz⟩ u : Fin d → ℂ),
          ((ofComplexManifold (Fin d → ℂ) W).toEndomorphism ⟨z, hz⟩ v : Fin d → ℂ)] =
        (σ.1 ⟨z, hz⟩ : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) ![u, v] := h
    rwa [hJ u, hJ v] at h'
  have halt (u v : Fin d → ℂ) :
      openRealFormVal σ z ![v, u] = -openRealFormVal σ z ![u, v] := by
    have h := (openRealFormVal σ z).map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
    have hsw : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by
      funext i; fin_cases i <;> simp
    rw [← hsw]; exact h
  have hu1 (x y : Fin d → ℂ) : Function.update ![x, 0] 1 y = ![x, y] := by
    funext i; fin_cases i <;> simp
  have hsym (u v : Fin d → ℂ) :
      openRealFormVal σ z ![v, Complex.I • u] = openRealFormVal σ z ![u, Complex.I • v] := by
    have hneg : openRealFormVal σ z ![Complex.I • v, -u] =
        -openRealFormVal σ z ![Complex.I • v, u] := by
      simpa [hu1] using (openRealFormVal σ z).map_update_neg ![Complex.I • v, 0] 1 u
    rw [← hinv v (Complex.I • u), smul_smul, Complex.I_mul_I, neg_one_smul, hneg, halt]; ring
  have hadd (u v₁ v₂ : Fin d → ℂ) :
      openRealFormVal σ z ![u, v₁ + v₂] =
        openRealFormVal σ z ![u, v₁] + openRealFormVal σ z ![u, v₂] := by
    simpa [hu1] using (openRealFormVal σ z).map_update_add ![u, 0] 1 v₁ v₂
  have hsmulR (r : ℝ) (u v : Fin d → ℂ) :
      openRealFormVal σ z ![u, (r : ℂ) • v] = r * openRealFormVal σ z ![u, v] := by
    simpa [hu1] using (openRealFormVal σ z).map_update_smul ![u, 0] 1 r v
  refine ⟨fun u v ↦ ?_, fun u v₁ v₂ ↦ ?_, fun c u v ↦ ?_, fun u hu ↦ ?_⟩
  · rw [kahlerHermPair, kahlerHermPair, hsym v u, halt v u]
    push_cast
    simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  · simp only [kahlerHermPair, smul_add, hadd]; push_cast; ring
  · have hc : c • v = (c.re : ℂ) • v + (c.im : ℂ) • (Complex.I • v) := by
      funext a; apply Complex.ext <;> simp [sub_eq_add_neg]
    have hIv : Complex.I • (c • v) = (c.re : ℂ) • (Complex.I • v) + ((-c.im : ℝ) : ℂ) • v := by
      funext a; apply Complex.ext <;> simp [sub_eq_add_neg]; ring
    rw [kahlerHermPair, kahlerHermPair, hIv, hc, hadd, hadd, hsmulR, hsmulR, hsmulR, hsmulR]
    apply Complex.ext <;> simp; ring
  · rw [openRealFormVal_of_mem σ hz]
    let u' : TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨z, hz⟩ : W) := u
    have ht := (SmoothTwoForm.tames_iff.mp htame) ⟨z, hz⟩ u' hu
    dsimp only at ht
    rw [SmoothBundleForm.eval₂_apply] at ht
    have ht' : 0 < (σ.1 ⟨z, hz⟩ : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
      ![u, ((ofComplexManifold (Fin d → ℂ) W).toEndomorphism ⟨z, hz⟩ u : Fin d → ℂ)] := ht
    rwa [hJ u] at ht'

private lemma kahlerHermPair_sum_right {d : ℕ} {W : Opens (Fin d → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W} (hσ : σ.IsKahler (Fin d → ℂ))
    {z : Fin d → ℂ} (hz : z ∈ W) (x : Fin d → ℂ) {ι : Type*} (t : Finset ι)
    (f : ι → Fin d → ℂ) :
    kahlerHermPair σ z x (∑ i ∈ t, f i) = ∑ i ∈ t, kahlerHermPair σ z x (f i) := by
  classical
  obtain ⟨_, hadd, hsmul, _⟩ := kahlerHermPair_props hσ hz
  induction t using Finset.induction with
  | empty =>
    have h0' := hsmul 0 x 0; simp only [zero_smul, zero_mul] at h0'; simpa using h0'
  | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ihs]

private lemma kahlerHermPair_sum_left {d : ℕ} {W : Opens (Fin d → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W} (hσ : σ.IsKahler (Fin d → ℂ))
    {z : Fin d → ℂ} (hz : z ∈ W) {ι : Type*} (t : Finset ι) (f : ι → Fin d → ℂ)
    (y : Fin d → ℂ) :
    kahlerHermPair σ z (∑ i ∈ t, f i) y = ∑ i ∈ t, kahlerHermPair σ z (f i) y := by
  obtain ⟨hsym, _, _, _⟩ := kahlerHermPair_props hσ hz
  rw [hsym, kahlerHermPair_sum_right hσ hz, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hsym _ _).symm

private lemma hasFDerivAt_congr_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f' x) (heq : f' = g') : HasFDerivAt f g' x := heq ▸ h

private lemma hasFDerivAt_openRealFormVal_eval {d : ℕ} {W : Opens (Fin d → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W}
    (hderiv : HasFDerivAt (openRealFormVal σ)
      (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0)
    {u v : (Fin d → ℂ) → (Fin d → ℂ)}
    (hu : HasFDerivAt u (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0)
    (hv : HasFDerivAt v (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0) :
    HasFDerivAt (fun z ↦ openRealFormVal σ z ![u z, v z]) (0 : (Fin d → ℂ) →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO]
  have hσ_o : (fun z ↦ openRealFormVal σ z - openRealFormVal σ 0) =o[𝓝 0]
      (fun z : Fin d → ℂ ↦ z) := by simpa only [zero_apply, sub_zero] using hderiv.isLittleO
  have hu_o : (fun z ↦ u z - u 0) =o[𝓝 0] (fun z : Fin d → ℂ ↦ z) := by
    simpa only [zero_apply, sub_zero] using hu.isLittleO
  have hv_o : (fun z ↦ v z - v 0) =o[𝓝 0] (fun z : Fin d → ℂ ↦ z) := by
    simpa only [zero_apply, sub_zero] using hv.isLittleO
  have hu_bd : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), ‖u z‖ ≤ ‖u 0‖ + 1 :=
    (hu.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hv_bd : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), ‖v z‖ ≤ ‖v 0‖ + 1 :=
    (hv.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hbd2 (α : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (x y : Fin d → ℂ) :
      ‖α ![x, y]‖ ≤ ‖α‖ * ‖x‖ * ‖y‖ := by
    simpa [Fin.prod_univ_two, mul_assoc] using α.le_opNorm ![x, y]
  have hsplit (z : Fin d → ℂ) :
      openRealFormVal σ z ![u z, v z] - openRealFormVal σ 0 ![u 0, v 0] =
        (openRealFormVal σ z - openRealFormVal σ 0) ![u z, v z] +
        openRealFormVal σ 0 ![u z - u 0, v z] + openRealFormVal σ 0 ![u 0, v z - v 0] := by
    have h1 : openRealFormVal σ 0 ![u z, v z] - openRealFormVal σ 0 ![u 0, v z] =
        openRealFormVal σ 0 ![u z - u 0, v z] := by
      have hu0 (x : Fin d → ℂ) : Function.update ![0, v z] 0 x = ![x, v z] := by
        funext i; fin_cases i <;> simp
      have hsub := ((openRealFormVal σ 0).map_update_sub ![0, v z] 0 (u z) (u 0)).symm
      rw [hu0, hu0, hu0] at hsub; exact hsub
    have h2 : openRealFormVal σ 0 ![u 0, v z] - openRealFormVal σ 0 ![u 0, v 0] =
        openRealFormVal σ 0 ![u 0, v z - v 0] := by
      have hu1 (y : Fin d → ℂ) : Function.update ![u 0, 0] 1 y = ![u 0, y] := by
        funext i; fin_cases i <;> simp
      simpa [hu1] using ((openRealFormVal σ 0).map_update_sub ![u 0, 0] 1 (v z) (v 0)).symm
    have h0 : (openRealFormVal σ z - openRealFormVal σ 0) ![u z, v z] =
        openRealFormVal σ z ![u z, v z] - openRealFormVal σ 0 ![u z, v z] := rfl
    linarith
  have hA : (fun z ↦ (openRealFormVal σ z - openRealFormVal σ 0) ![u z, v z]) =o[𝓝 0]
      (fun z : Fin d → ℂ ↦ z) :=
    (Asymptotics.isBigO_iff.mpr ⟨(‖u 0‖ + 1) * (‖v 0‖ + 1), by
      filter_upwards [hu_bd, hv_bd] with z huz hvz
      calc ‖(openRealFormVal σ z - openRealFormVal σ 0) ![u z, v z]‖
          ≤ ‖openRealFormVal σ z - openRealFormVal σ 0‖ * ‖u z‖ * ‖v z‖ := hbd2 _ _ _
        _ ≤ ‖openRealFormVal σ z - openRealFormVal σ 0‖ * (‖u 0‖ + 1) * (‖v 0‖ + 1) := by gcongr
        _ = (‖u 0‖ + 1) * (‖v 0‖ + 1) * ‖openRealFormVal σ z - openRealFormVal σ 0‖ := by ring⟩
    ).trans_isLittleO hσ_o
  have hB : (fun z ↦ openRealFormVal σ 0 ![u z - u 0, v z]) =o[𝓝 0] (fun z : Fin d → ℂ ↦ z) :=
    (Asymptotics.isBigO_iff.mpr ⟨‖openRealFormVal σ 0‖ * (‖v 0‖ + 1), by
      filter_upwards [hv_bd] with z hvz
      calc ‖openRealFormVal σ 0 ![u z - u 0, v z]‖
          ≤ ‖openRealFormVal σ 0‖ * ‖u z - u 0‖ * ‖v z‖ := hbd2 _ _ _
        _ ≤ ‖openRealFormVal σ 0‖ * ‖u z - u 0‖ * (‖v 0‖ + 1) := by gcongr
        _ = ‖openRealFormVal σ 0‖ * (‖v 0‖ + 1) * ‖u z - u 0‖ := by ring⟩).trans_isLittleO hu_o
  have hC : (fun z ↦ openRealFormVal σ 0 ![u 0, v z - v 0]) =o[𝓝 0] (fun z : Fin d → ℂ ↦ z) :=
    (Asymptotics.isBigO_iff.mpr ⟨‖openRealFormVal σ 0‖ * ‖u 0‖,
      Filter.Eventually.of_forall fun z ↦ hbd2 _ _ _⟩).trans_isLittleO hv_o
  simpa only [zero_apply, sub_zero, hsplit] using (hA.add hB).add hC

private lemma hasFDerivAt_kahlerHermPair_zero {d : ℕ} {W : Opens (Fin d → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W}
    (hderiv : HasFDerivAt (openRealFormVal σ)
      (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0)
    {u v : (Fin d → ℂ) → (Fin d → ℂ)}
    (hu : HasFDerivAt u (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0)
    (hv : HasFDerivAt v (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0) :
    HasFDerivAt (fun z ↦ kahlerHermPair σ z (u z) (v z)) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
  let mulI : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    ((LinearMap.lsmul ℂ (Fin d → ℂ) Complex.I).restrictScalars ℝ).toContinuousLinearMap
  have hIv : HasFDerivAt (fun z ↦ Complex.I • v z) (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0 :=
    hasFDerivAt_congr_deriv (mulI.hasFDerivAt.comp 0 hv) (by ext w; simp)
  have hre := Complex.ofRealCLM.hasFDerivAt.comp 0
    (hasFDerivAt_openRealFormVal_eval hderiv hu hIv)
  have him := (Complex.ofRealCLM.hasFDerivAt.comp 0
    (hasFDerivAt_openRealFormVal_eval hderiv hu hv)).const_mul Complex.I
  exact hasFDerivAt_congr_deriv (hre.add him) (by ext w; simp)

/-- Gram–Schmidt orthonormalization sequence for `kahlerHermPair σ`. -/
private noncomputable def gramSchmidtVec {d : ℕ} {W : Opens (Fin d → ℂ)}
    (σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W) : ℕ → (Fin d → ℂ) → (Fin d → ℂ)
  | r => fun z ↦
    if hr : r < d then
      let w : Fin d → ℂ := stdRealVec d ⟨r, hr⟩ - ∑ j : Fin r,
        kahlerHermPair σ z (gramSchmidtVec σ j.1 z) (stdRealVec d ⟨r, hr⟩) •
          gramSchmidtVec σ j.1 z
      (((Real.sqrt (openRealFormVal σ z ![w, Complex.I • w]))⁻¹ : ℝ) : ℂ) • w
    else 0
termination_by r => r
decreasing_by exact j.2

/-- Smooth complex Gram–Schmidt orthonormalization around a Kähler normal point: produces a
matrix family `M` with `M 0 = 1`, `DM(0) = 0`, and `σ_z(M(z) u, M(z) v) = ω₀(u, v)` near `0`. -/
private lemma exists_hermitian_frame_firstOrder {d : ℕ} {W : Opens (Fin d → ℂ)}
    {h0 : (0 : Fin d → ℂ) ∈ W} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W}
    (hσ : σ.IsKahler (Fin d → ℂ))
    (hflat : ∀ u v : Fin d → ℂ, (σ.1 ⟨0, h0⟩ ![u, v] : ℂ) = stdKahlerForm d ![u, v])
    (hderiv : HasFDerivAt (openRealFormVal σ)
      (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0) :
    ∃ M : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ,
      M 0 = 1 ∧
      (∀ i j : Fin d, HasFDerivAt (fun z ↦ M z i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), (M z).det ≠ 0 ∧
        ∀ u v : Fin d → ℂ, (openRealFormVal σ z ![M z *ᵥ u, M z *ᵥ v] : ℂ) =
          stdKahlerForm d ![u, v]) := by
  let e := gramSchmidtVec σ
  have he_rec (r : ℕ) (hr : r < d) (z : Fin d → ℂ) :
      e r z = (((Real.sqrt (openRealFormVal σ z ![
          stdRealVec d ⟨r, hr⟩ - ∑ j : Fin r,
            kahlerHermPair σ z (e j.1 z) (stdRealVec d ⟨r, hr⟩) • e j.1 z,
          Complex.I • (stdRealVec d ⟨r, hr⟩ - ∑ j : Fin r,
            kahlerHermPair σ z (e j.1 z) (stdRealVec d ⟨r, hr⟩) • e j.1 z)]))⁻¹ : ℝ) : ℂ) •
        (stdRealVec d ⟨r, hr⟩ - ∑ j : Fin r,
          kahlerHermPair σ z (e j.1 z) (stdRealVec d ⟨r, hr⟩) • e j.1 z) := by
    change gramSchmidtVec σ r z = _; rw [gramSchmidtVec]; simp [hr, e]
  have hind : ∀ n (hn : n ≤ d),
      (∀ (r : ℕ) (hr : r < n), e r 0 = stdRealVec d ⟨r, lt_of_lt_of_le hr hn⟩) ∧
      (∀ r < n, HasFDerivAt (e r) (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), ∀ r < n, ∀ s < n,
        kahlerHermPair σ z (e r z) (e s z) = if r = s then 1 else 0) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
        fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
        Filter.Eventually.of_forall fun _ _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hmd
      obtain ⟨ih0, ihD, ihON⟩ := ih (by omega)
      have hm : m < d := by omega
      let w : (Fin d → ℂ) → (Fin d → ℂ) := fun z ↦
        stdRealVec d ⟨m, hm⟩ - ∑ j : Fin m,
          kahlerHermPair σ z (e j.1 z) (stdRealVec d ⟨m, hm⟩) • e j.1 z
      have hw0 : w 0 = stdRealVec d ⟨m, hm⟩ := by
        simp only [w]
        have hsum0 : ∑ j : Fin m,
            kahlerHermPair σ 0 (e j.1 0) (stdRealVec d ⟨m, hm⟩) • e j.1 0 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [ih0 j.1 j.2, kahlerHermPair_zero hflat]
            have h0j : ∑ a : Fin d, conj (stdRealVec d ⟨j.1, by omega⟩ a) *
                stdRealVec d ⟨m, hm⟩ a = 0 := Finset.sum_eq_zero fun a _ ↦ by
              simp only [stdRealVec_eq_single, Pi.single_apply]
              by_cases h1 : a = ⟨j.1, by omega⟩
              · subst h1
                have hne : (⟨j.1, by omega⟩ : Fin d) ≠ ⟨m, hm⟩ := by
                  intro hc; have := congrArg Fin.val hc; dsimp at this; omega
                simp [hne]
              · simp [h1]
            rw [h0j, zero_smul]
        rw [hsum0, sub_zero]
      have hwD : HasFDerivAt w (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0 := by
        have hterm (j : Fin m) : HasFDerivAt (fun z ↦
            kahlerHermPair σ z (e j.1 z) (stdRealVec d ⟨m, hm⟩) • e j.1 z)
            (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0 :=
          hasFDerivAt_congr_deriv ((hasFDerivAt_kahlerHermPair_zero hderiv (ihD j.1 j.2)
            (hasFDerivAt_const (𝕜 := ℝ) _ 0)).smul (ihD j.1 j.2)) (by ext v; simp)
        have hsumD : HasFDerivAt (fun z ↦ ∑ j : Fin m,
            kahlerHermPair σ z (e j.1 z) (stdRealVec d ⟨m, hm⟩) • e j.1 z)
            (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0 :=
          hasFDerivAt_congr_deriv (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j)
            (by ext v; simp)
        exact hasFDerivAt_congr_deriv ((hasFDerivAt_const (𝕜 := ℝ) (stdRealVec d ⟨m, hm⟩)
          (0 : Fin d → ℂ)).sub hsumD) (by ext v; simp)
      let nr : (Fin d → ℂ) → ℝ := fun z ↦ openRealFormVal σ z ![w z, Complex.I • w z]
      have hnr0 : nr 0 = 1 := by
        have h := congrArg Complex.re (kahlerHermPair_zero hflat (stdRealVec d ⟨m, hm⟩)
          (stdRealVec d ⟨m, hm⟩))
        have hL : (kahlerHermPair σ 0 (stdRealVec d ⟨m, hm⟩)
            (stdRealVec d ⟨m, hm⟩)).re = nr 0 := by
          simp only [nr, hw0, kahlerHermPair,
            (openRealFormVal σ 0).map_eq_zero_of_eq ![stdRealVec d ⟨m, hm⟩, stdRealVec d ⟨m, hm⟩]
              (i := 0) (j := 1) rfl (by decide),
            Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re]
        rw [hL] at h; rw [h, Complex.re_sum]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp [stdRealVec_eq_single]
        · intro a _ ha; simp [stdRealVec_eq_single, Pi.single_eq_of_ne ha]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hnrD : HasFDerivAt nr (0 : (Fin d → ℂ) →L[ℝ] ℝ) 0 := by
        let mulI : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
          ((LinearMap.lsmul ℂ (Fin d → ℂ) Complex.I).restrictScalars ℝ).toContinuousLinearMap
        have hIw : HasFDerivAt (fun z ↦ Complex.I • w z)
            (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0 :=
          hasFDerivAt_congr_deriv (mulI.hasFDerivAt.comp 0 hwD) (by ext v; simp)
        exact hasFDerivAt_openRealFormVal_eval hderiv hwD hIw
      let sc : (Fin d → ℂ) → ℂ := fun z ↦ (((Real.sqrt (nr z))⁻¹ : ℝ) : ℂ)
      have hsc0 : sc 0 = 1 := by simp [sc, hnr0]
      have hscD : HasFDerivAt sc (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
        have hsq := (Real.hasDerivAt_sqrt (by rw [hnr0]; norm_num)).hasFDerivAt.comp 0 hnrD
        have hinv := (hasDerivAt_inv (by rw [hnr0, Real.sqrt_one]; norm_num :
          Real.sqrt (nr 0) ≠ 0)).hasFDerivAt.comp 0 hsq
        exact hasFDerivAt_congr_deriv (Complex.ofRealCLM.hasFDerivAt.comp 0 hinv) (by ext v; simp)
      have hem_eq : e m = fun z ↦ sc z • w z := funext fun z ↦ he_rec m hm z
      have hem0 : e m 0 = stdRealVec d ⟨m, hm⟩ := by
        rw [hem_eq]; change sc 0 • w 0 = _; rw [hsc0, hw0, one_smul]
      have hemD : HasFDerivAt (e m) (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 0 := by
        rw [hem_eq]; exact hasFDerivAt_congr_deriv (hscD.smul hwD) (by ext v; simp)
      have hnr_pos : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), 0 < nr z :=
        hnrD.continuousAt.eventually (Ioi_mem_nhds (by rw [hnr0]; norm_num))
      have hem_ON : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), ∀ r < m + 1, ∀ s < m + 1,
          kahlerHermPair σ z (e r z) (e s z) = if r = s then 1 else 0 := by
        filter_upwards [W.isOpen.mem_nhds h0, ihON, hnr_pos] with z hzW hON hpos
        obtain ⟨hsym, hadd, hsmul, _⟩ := kahlerHermPair_props hσ hzW
        have hsub (u v₁ v₂ : Fin d → ℂ) : kahlerHermPair σ z u (v₁ - v₂) =
            kahlerHermPair σ z u v₁ - kahlerHermPair σ z u v₂ := by
          rw [sub_eq_add_neg, hadd, ← neg_one_smul ℂ v₂, hsmul]; ring
        have hsmul_l (c : ℂ) (u v : Fin d → ℂ) :
            kahlerHermPair σ z (c • u) v = conj c * kahlerHermPair σ z u v := by
          rw [hsym, hsmul, map_mul, ← hsym]
        have hw_orth (j : Fin m) : kahlerHermPair σ z (e j.1 z) (w z) = 0 := by
          simp only [w, hsub, kahlerHermPair_sum_right hσ hzW]
          rw [Finset.sum_eq_single j]
          · rw [hsmul, hON j.1 j.2 j.1 j.2]; simp
          · intro k _ hkj; rw [hsmul, hON j.1 j.2 k.1 k.2]
            have hne : j.1 ≠ k.1 := fun hc ↦ hkj (Fin.ext hc.symm)
            simp [hne]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hw_self : kahlerHermPair σ z (w z) (w z) = (nr z : ℂ) := by
          simp only [kahlerHermPair, nr,
            (openRealFormVal σ z).map_eq_zero_of_eq ![w z, w z] (i := 0) (j := 1) rfl (by decide),
            Complex.ofReal_zero, mul_zero, add_zero]
        intro r hr s hs
        by_cases hrm : r < m <;> by_cases hsm : s < m
        · exact hON r hrm s hsm
        · have hsm' : s = m := by omega
          rw [hsm', hem_eq, hsmul, hw_orth ⟨r, hrm⟩, mul_zero]
          simp [show r ≠ m by omega]
        · have hrm' : r = m := by omega
          rw [hrm', hsym, hem_eq, hsmul, hw_orth ⟨s, hsm⟩, mul_zero, map_zero]
          simp [show m ≠ s by omega]
        · have hrm' : r = m := by omega
          have hsm' : s = m := by omega
          rw [hrm', hsm', hem_eq, hsmul_l, hsmul, hw_self]
          simp only [sc, Complex.conj_ofReal, ↓reduceIte]
          have hsq : (Real.sqrt (nr z)) ^ 2 = nr z := Real.sq_sqrt hpos.le
          have hne : (Real.sqrt (nr z) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
          have hsqC : (Real.sqrt (nr z) : ℂ) * (Real.sqrt (nr z) : ℂ) = (nr z : ℂ) := by
            exact_mod_cast (by rw [← sq]; exact hsq)
          rw [← hsqC]; push_cast; field_simp [hne]
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, hem_ON⟩
      · by_cases hrm : r < m
        · exact ih0 r hrm
        · have hrm' : r = m := by omega
          rcases hrm' with rfl; exact hem0
      · by_cases hrm : r < m
        · exact ihD r hrm
        · have hrm' : r = m := by omega
          rcases hrm' with rfl; exact hemD
  obtain ⟨h0_all, hD_all, hON_all⟩ := hind d le_rfl
  let M : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ := fun z ↦ Matrix.of fun a b ↦ e b.1 z a
  have hM0 : M 0 = 1 := by
    ext a b
    simp only [M, Matrix.of_apply, Matrix.one_apply, h0_all b.1 b.2, stdRealVec_eq_single,
      Pi.single_apply]
  have hMD (i j : Fin d) : HasFDerivAt (fun z ↦ M z i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 :=
    hasFDerivAt_congr_deriv
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) i).hasFDerivAt.comp
        0 (hD_all j.1 j.2)) (by ext v; simp)
  have hdet_ne : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), (M z).det ≠ 0 := by
    have hcont : ContinuousAt (fun z ↦ (M z).det) 0 := (hasFDerivAt_det_zero hMD).continuousAt
    exact hcont.eventually (isOpen_ne.mem_nhds (show (M 0).det ≠ 0 by
      rw [hM0, Matrix.det_one]; exact one_ne_zero))
  refine ⟨M, hM0, hMD, ?_⟩
  filter_upwards [W.isOpen.mem_nhds h0, hdet_ne, hON_all] with z hzW hdet hON
  refine ⟨hdet, fun u v ↦ ?_⟩
  obtain ⟨hsym, _, hsmul, _⟩ := kahlerHermPair_props hσ hzW
  have hmulVec (w : Fin d → ℂ) : M z *ᵥ w = ∑ b : Fin d, w b • e b.1 z := by
    funext a; simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hH_eq : kahlerHermPair σ z (M z *ᵥ u) (M z *ᵥ v) = ∑ a : Fin d, conj (u a) * v a := by
    rw [hmulVec u, hmulVec v, kahlerHermPair_sum_left hσ hzW]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [kahlerHermPair_sum_right hσ hzW, Finset.sum_eq_single a]
    · rw [hsmul, hsym, hsmul, map_mul, ← hsym, hON a.1 a.2 a.1 a.2]; simp; ring
    · intro b _ hba
      rw [hsmul, hsym, hsmul, map_mul, ← hsym, hON a.1 a.2 b.1 b.2]
      have hne : a.1 ≠ b.1 := fun hc ↦ hba (Fin.ext hc.symm)
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have him := congrArg Complex.im hH_eq
  simp only [kahlerHermPair, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.im_sum] at him
  rw [him, stdKahlerForm_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  apply Complex.ext <;> simp [sub_eq_add_neg]

/-- Pulling back a differentiable form family `F` by a matrix family `A` with `A 0 = 1` and
`DA(0) = 0` preserves the Fréchet derivative at `0`. -/
private lemma hasFDerivAt_compMatRealCLM_of_zero {d m : ℕ}
    {A : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hA0 : A 0 = 1)
    (hAD : ∀ i j : Fin d, HasFDerivAt (fun z ↦ A z i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0)
    {F : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ)}
    {F' : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ)}
    (hF : HasFDerivAt F F' 0) :
    HasFDerivAt (fun z ↦ (F z).compContinuousLinearMap (matRealCLM (A z))) F' 0 := by
  let B : (Fin d → ℂ) → ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := fun z ↦ matRealCLM (A z)
  have hB0 : B 0 = ContinuousLinearMap.id ℝ (Fin d → ℂ) := by simp [B, hA0, matRealCLM_one]
  let Φ : (Fin d → Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
    (LinearMap.mk ⟨fun (M : Fin d → Fin d → ℂ) ↦ matRealCLM (Matrix.of M),
      fun _ _ ↦ by ext u; exact congrFun (Matrix.add_mulVec _ _ u) _⟩
      fun r _ ↦ by ext u a; simp [matRealCLM_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
        mul_assoc]).toContinuousLinearMap
  have hA_mat : HasFDerivAt (fun z : Fin d → ℂ ↦ fun i j ↦ A z i j)
      (0 : (Fin d → ℂ) →L[ℝ] (Fin d → Fin d → ℂ)) 0 :=
    hasFDerivAt_congr_deriv
      (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ hAD i j) (by ext v i j; simp)
  have hBD : HasFDerivAt B (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) 0 :=
    hasFDerivAt_congr_deriv (Φ.hasFDerivAt.comp 0 hA_mat) (by ext w; simp)
  have hB_o : (fun z ↦ B z - ContinuousLinearMap.id ℝ (Fin d → ℂ)) =o[𝓝 0]
      (fun z : Fin d → ℂ ↦ z) := by
    have h := hBD.isLittleO
    simpa only [hB0, zero_apply, sub_zero] using h
  have hB_bd : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), ‖B z‖ ≤ 2 := by
    have hle : ‖B 0‖ < 2 := by
      rw [hB0]; exact lt_of_le_of_lt ContinuousLinearMap.norm_id_le (by norm_num)
    exact (hBD.continuousAt.norm.eventually (Iio_mem_nhds hle)).mono fun z hz ↦ hz.le
  have hF_bd : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), ‖F z‖ ≤ ‖F 0‖ + 1 :=
    (hF.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun z hz ↦ hz.le
  have hdiff_le (α : (Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (hL : ‖L‖ ≤ 2) :
      ‖α.compContinuousLinearMap L - α‖ ≤
        ‖α‖ * (m * 2 ^ m) * ‖L - ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ := by
    let D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := L - ContinuousLinearMap.id ℝ (Fin d → ℂ)
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let w : ℕ → Fin m → Fin d → ℂ := fun j i ↦ if i.1 < j then L (v i) else v i
    have hw0 : w 0 = v := funext fun i ↦ by simp [w]
    have hwm : w m = fun i ↦ L (v i) := funext fun i ↦ by simp [w, i.2]
    have htel : α (w m) - α (w 0) = ∑ j : Fin m, (α (w (j.1 + 1)) - α (w j.1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ α (w (j + 1)) - α (w j)) m,
        Finset.sum_range_sub (fun j ↦ α (w j)) m]
    have hstep (j : Fin m) : ‖α (w (j.1 + 1)) - α (w j.1)‖ ≤
        ‖α‖ * 2 ^ m * ‖D‖ * ∏ i : Fin m, ‖v i‖ := by
      have hupd1 : w (j.1 + 1) = Function.update (w j.1) j (L (v j)) := by
        funext i; by_cases hij : i = j
        · subst hij; simp [w]
        · simp only [Function.update_of_ne hij, w]
          have : (i.1 < j.1 + 1) ↔ (i.1 < j.1) := by
            have hne : i.1 ≠ j.1 := fun hc ↦ hij (Fin.ext hc); omega
          simp [this]
      have hupd0 : w j.1 = Function.update (w j.1) j (v j) := by
        funext i; by_cases hij : i = j
        · subst hij; simp [w]
        · simp [Function.update_of_ne hij]
      have hsub_a : α (w (j.1 + 1)) - α (w j.1) = α (Function.update (w j.1) j (D (v j))) := by
        have h := α.map_update_sub (w j.1) j (L (v j)) (v j)
        rw [← hupd1, ← hupd0] at h; exact h.symm
      rw [hsub_a]
      calc ‖α (Function.update (w j.1) j (D (v j)))‖
          ≤ ‖α‖ * ∏ i : Fin m, ‖Function.update (w j.1) j (D (v j)) i‖ := α.le_opNorm _
        _ ≤ ‖α‖ * ∏ i : Fin m, (if i = j then ‖D‖ * ‖v i‖ else 2 * ‖v i‖) := by
            gcongr with i _
            by_cases hij : i = j
            · subst hij; simp [D.le_opNorm]
            · simp only [hij, ↓reduceIte, Function.update_of_ne hij, w]
              split_ifs
              · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
              · linarith [norm_nonneg (v i)]
        _ ≤ ‖α‖ * 2 ^ m * ‖D‖ * ∏ i : Fin m, ‖v i‖ := by
            have hprod : ∏ i : Fin m, (if i = j then ‖D‖ * ‖v i‖ else 2 * ‖v i‖) =
                (∏ i : Fin m, if i = j then ‖D‖ else (2 : ℝ)) *
                ∏ i : Fin m, ‖v i‖ := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
            rw [hprod]
            have hfac : (∏ i : Fin m, if i = j then ‖D‖ else (2 : ℝ)) ≤ 2 ^ m * ‖D‖ := by
              rw [Finset.prod_ite, Finset.filter_eq' Finset.univ j]
              simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_singleton,
                pow_one]
              have hcard : (Finset.univ.filter (fun i : Fin m ↦ i ≠ j)).card ≤ m :=
                (Finset.card_le_univ _).trans (by simp)
              have hpow : (2 : ℝ) ^ (Finset.univ.filter (fun i : Fin m ↦ i ≠ j)).card ≤ 2 ^ m :=
                pow_le_pow_right₀ (by norm_num) hcard
              nlinarith [norm_nonneg D]
            calc ‖α‖ * ((∏ i : Fin m, if i = j then ‖D‖ else (2 : ℝ)) * ∏ i : Fin m, ‖v i‖)
                = ‖α‖ * (∏ i : Fin m, if i = j then ‖D‖ else (2 : ℝ)) * ∏ i : Fin m, ‖v i‖ := by
                  ring
              _ ≤ ‖α‖ * (2 ^ m * ‖D‖) * ∏ i : Fin m, ‖v i‖ := by gcongr
              _ = ‖α‖ * 2 ^ m * ‖D‖ * ∏ i : Fin m, ‖v i‖ := by ring
    calc ‖(α.compContinuousLinearMap L - α) v‖
        = ‖α (w m) - α (w 0)‖ := by rw [hwm, hw0]; rfl
      _ = ‖∑ j : Fin m, (α (w (j.1 + 1)) - α (w j.1))‖ := by rw [htel]
      _ ≤ ∑ j : Fin m, ‖α (w (j.1 + 1)) - α (w j.1)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, (‖α‖ * 2 ^ m * ‖D‖ * ∏ i : Fin m, ‖v i‖) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = ‖α‖ * (m * 2 ^ m) * ‖D‖ * ∏ i : Fin m, ‖v i‖ := by
          simp; ring
  have hdiff_o : (fun z ↦ (F z).compContinuousLinearMap (B z) - F z) =o[𝓝 0]
      (fun z : Fin d → ℂ ↦ z) := by
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hB_o
    rw [Asymptotics.isBigO_iff]
    refine ⟨(‖F 0‖ + 1) * (m * 2 ^ m), ?_⟩
    filter_upwards [hB_bd, hF_bd] with z hBz hFz
    calc ‖(F z).compContinuousLinearMap (B z) - F z‖
        ≤ ‖F z‖ * (m * 2 ^ m) * ‖B z - ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ :=
          hdiff_le (F z) (B z) hBz
      _ ≤ (‖F 0‖ + 1) * (m * 2 ^ m) * ‖B z - ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ := by gcongr
  have hdiff_D : HasFDerivAt (fun z ↦ (F z).compContinuousLinearMap (B z) - F z)
      (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ)) 0 := by
    rw [hasFDerivAt_iff_isLittleO]
    have h0' : (F 0).compContinuousLinearMap (B 0) - F 0 = 0 := by rw [hB0]; ext v; simp
    simpa only [h0', sub_zero, zero_apply] using hdiff_o
  have hadd := hF.add hdiff_D
  have hfun : (F + fun z ↦ (F z).compContinuousLinearMap (B z) - F z) =
      fun z ↦ (F z).compContinuousLinearMap (matRealCLM (A z)) :=
    funext fun z ↦ by simp [B]
  rw [hfun, add_zero] at hadd; exact hadd

private lemma mfderiv_opens_map_complex {d : ℕ} {U W : Opens (Fin d → ℂ)}
    {L : (Fin d → ℂ) → (Fin d → ℂ)} (hmem : ∀ y : U, L y.1 ∈ W)
    (hf_cd : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (fun y : U ↦ (⟨L y.1, hmem y⟩ : W)))
    {y : U} {L' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hL : HasFDerivAt L L' y.1) :
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (fun y : U ↦ (⟨L y.1, hmem y⟩ : W)) y = L' := by
  let f : U → W := fun y ↦ ⟨L y.1, hmem y⟩
  have hcomp := mfderiv_comp (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ))
    (I'' := 𝓘(ℂ, Fin d → ℂ)) y
    ((contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (U := W)).mdifferentiableAt (by simp))
    (hf_cd.mdifferentiableAt (by simp))
  ext v
  have h1 := congrArg (fun T ↦ T v) hcomp
  have h2 : (Subtype.val ∘ f : U → Fin d → ℂ) = L ∘ Subtype.val := rfl
  rw [h2, ContinuousLinearMap.comp_apply, mfderiv_opens_val_complex_apply] at h1
  have h3 := mfderiv_comp (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ))
    (I'' := 𝓘(ℂ, Fin d → ℂ)) y hL.hasMFDerivAt.mdifferentiableAt
    ((contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (U := U)).mdifferentiableAt (by simp))
  rw [h3, ContinuousLinearMap.comp_apply, mfderiv_opens_val_complex_apply,
    hL.hasMFDerivAt.mfderiv] at h1
  exact h1.symm

private lemma mfderiv_opens_map_real {d : ℕ} {U W : Opens (Fin d → ℂ)}
    {L : (Fin d → ℂ) → (Fin d → ℂ)} (hmem : ∀ y : U, L y.1 ∈ W)
    (hf_cd : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun y : U ↦ (⟨L y.1, hmem y⟩ : W)))
    {y : U} {L' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : HasFDerivAt L L' y.1)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) y) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y : U ↦ (⟨L y.1, hmem y⟩ : W)) y v :
      Fin d → ℂ) = L' (v : Fin d → ℂ) := by
  let f : U → W := fun y ↦ ⟨L y.1, hmem y⟩
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
    (I'' := 𝓘(ℝ, Fin d → ℂ)) y
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := W)).mdifferentiableAt (by simp))
    (hf_cd.mdifferentiableAt (by simp))
  have h1 := congrArg (fun T ↦ T v) hcomp
  have h2 : (Subtype.val ∘ f : U → Fin d → ℂ) = L ∘ Subtype.val := rfl
  rw [h2, ContinuousLinearMap.comp_apply, mfderiv_opens_val_apply] at h1
  have h3 := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
    (I'' := 𝓘(ℝ, Fin d → ℂ)) y hL.hasMFDerivAt.mdifferentiableAt
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := U)).mdifferentiableAt (by simp))
  rw [h3, ContinuousLinearMap.comp_apply, mfderiv_opens_val_apply, hL.hasMFDerivAt.mfderiv] at h1
  exact h1.symm

/-- Affine biholomorphism `L(y) = z + M *ᵥ (y - z)` expressing `⋆_σ` and `Λ_σ` at `z` in terms
of `starFlat`, `lefschetzLambda`, `M`, and `M⁻¹`. -/
private lemma exists_pointwise_pullback_frame {d : ℕ} {W : Opens (Fin d → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W} (hσ : σ.IsKahler (Fin d → ℂ))
    {z : Fin d → ℂ} (hz : z ∈ W) {M : Matrix (Fin d) (Fin d) ℂ} (hdet : M.det ≠ 0)
    (hflatM : ∀ u v : Fin d → ℂ, (openRealFormVal σ z ![M *ᵥ u, M *ᵥ v] : ℂ) =
      stdKahlerForm d ![u, v]) :
    (∀ {m n : ℕ} (hmn : m + n = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ m),
      openFormVal (complexHodgeStar hσ hmn φ) z =
        (starFlat hmn ((openFormVal φ z).compContinuousLinearMap (matRealCLM M))
          ).compContinuousLinearMap (matRealCLM M⁻¹)) ∧
    (∀ {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ (k + 2)),
      openFormVal (lefschetzLambdaSmooth hσ k φ) z =
        (lefschetzLambda ((openFormVal φ z).compContinuousLinearMap (matRealCLM M))
          ).compContinuousLinearMap (matRealCLM M⁻¹)) := by
  let L : (Fin d → ℂ) → (Fin d → ℂ) := fun y ↦ z + M *ᵥ (y - z)
  let Mc : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := (Matrix.toLin' M).toContinuousLinearMap
  let Mci : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := (Matrix.toLin' M⁻¹).toContinuousLinearMap
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  let Me : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearEquiv.equivOfInverse Mc Mci
      (fun u ↦ by change M⁻¹ *ᵥ (M *ᵥ u) = u; rw [Matrix.mulVec_mulVec, hM'M, Matrix.one_mulVec])
      (fun u ↦ by change M *ᵥ (M⁻¹ *ᵥ u) = u; rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec])
  have hL_cont : Continuous L :=
    continuous_const.add (Mc.continuous.comp (continuous_id.sub continuous_const))
  let U : Opens (Fin d → ℂ) := ⟨L ⁻¹' W, W.isOpen.preimage hL_cont⟩
  have hzU : z ∈ U := by change L z ∈ W; simp [L, hz]
  let f : U → W := fun y ↦ ⟨L y.1, y.2⟩
  have hL_cd : ContDiff ℂ ∞ L :=
    contDiff_const.add (Mc.contDiff.comp (contDiff_id.sub contDiff_const))
  have hf_cd : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff W f).mp
      (hL_cd.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (U := U)))
  have hL_deriv (y : Fin d → ℂ) : HasFDerivAt L Mc y := by
    have h := (hasFDerivAt_const (𝕜 := ℂ) z y).add
      (Mc.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z))
    have hMc : (0 : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) + Mc.comp (ContinuousLinearMap.id ℂ _) = Mc := by
      ext u; simp
    exact hMc ▸ h
  have hf_loc : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f := fun y ↦
    isLocalDiffeomorphAt_of_mfderiv_eq hf_cd.contMDiffOn isOpen_univ (Set.mem_univ y)
      (opens_isInteriorPoint U y) (by simp) (e := Me)
      (mfderiv_opens_map_complex (fun w : U ↦ w.2) hf_cd (hL_deriv y.1)).symm
  have hmfR (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨z, hzU⟩ : U)) :
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f ⟨z, hzU⟩ v : Fin d → ℂ) =
        matRealCLM M (v : Fin d → ℂ) :=
    mfderiv_opens_map_real (fun w : U ↦ w.2) (hf_loc.restrictScalars ℝ).contMDiff
      ((hL_deriv z).restrictScalars ℝ) v
  have hfz : f ⟨z, hzU⟩ = ⟨z, hz⟩ := Subtype.ext (by simp [f, L])
  have hpb_apply {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) W F k) (v : Fin k → Fin d → ℂ) :
      ((SmoothForm.mpullback f (hf_loc.restrictScalars ℝ).contMDiff η).1 ⟨z, hzU⟩ :
        (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) v =
        (η.1 ⟨z, hz⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) (fun i ↦ matRealCLM M (v i)) := by
    let v' : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨z, hzU⟩ : U) := v
    have h := congrArg (fun γ : RoughForm 𝓘(ℝ, Fin d → ℂ) U F k ↦ γ ⟨z, hzU⟩ v')
      (SmoothForm.coe_mpullback f (hf_loc.restrictScalars ℝ).contMDiff η)
    rw [mpullback_apply] at h
    refine h.trans ?_
    have hm : (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f ⟨z, hzU⟩ (v' i) : Fin d → ℂ)) =
        fun i ↦ matRealCLM M (v i) := funext fun i ↦ hmfR (v' i)
    have hEq := congrArg (fun p : W ↦ (η.1 p : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F)
      (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f ⟨z, hzU⟩ (v' i) : Fin d → ℂ))) hfz
    exact hEq.trans (congrArg (η.1 ⟨z, hz⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) hm)
  have hfσ_flat (u v : Fin d → ℂ) :
      ((SmoothForm.mpullback f (hf_loc.restrictScalars ℝ).contMDiff σ).1 ⟨z, hzU⟩ ![u, v] : ℂ) =
        stdKahlerForm d ![u, v] := by
    have h1 := hpb_apply (F := ℝ) (k := 2) σ ![u, v]
    have hvec : (fun i : Fin 2 ↦ matRealCLM M (![u, v] i)) = ![M *ᵥ u, M *ᵥ v] := by
      funext i; fin_cases i <;> rfl
    rw [hvec, ← openRealFormVal_of_mem σ hz] at h1
    exact (congrArg (Complex.ofReal : ℝ → ℂ) h1).trans (hflatM u v)
  have hcancel_fun {k : ℕ} (v : Fin k → Fin d → ℂ) :
      (fun i ↦ matRealCLM M (matRealCLM M⁻¹ (v i))) = v :=
    funext fun i ↦ by
      change M *ᵥ (M⁻¹ *ᵥ (v i)) = v i; rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  constructor
  · intro m n hmn φ
    have hpb := complexHodgeStar_mpullback hσ hf_loc hmn φ
    have h1 := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ n ↦ η.1 ⟨z, hzU⟩) hpb
    rw [complexHodgeStar_eq_starFlat_of_flat (hσ.mpullback_of_isLocalDiffeomorph hf_loc) hmn _
      hfσ_flat] at h1
    have hφ_pb : ((SmoothForm.mpullback f (hf_loc.restrictScalars ℝ).contMDiff φ).1 ⟨z, hzU⟩ :
        (Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ) =
        (openFormVal φ z).compContinuousLinearMap (matRealCLM M) := by
      ext v; exact (hpb_apply φ v).trans (by rw [openFormVal_of_mem φ hz]; rfl)
    rw [hφ_pb] at h1
    rw [openFormVal_of_mem _ hz]
    ext v
    have h2 := congrArg (fun α : (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ ↦
      α (fun i ↦ matRealCLM M⁻¹ (v i))) h1
    have h2' := (hpb_apply (complexHodgeStar hσ hmn φ) (fun i ↦ matRealCLM M⁻¹ (v i))).symm.trans h2
    exact (congrArg ((complexHodgeStar hσ hmn φ).1 ⟨z, hz⟩ :
      (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ) (hcancel_fun v).symm).trans h2'
  · intro k φ
    have hpb := lefschetzLambdaSmooth_mpullback hσ hf_loc k φ
    have h1 := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k ↦ η.1 ⟨z, hzU⟩) hpb
    rw [lefschetzLambdaSmooth_eq_flat (hσ.mpullback_of_isLocalDiffeomorph hf_loc) k _ ⟨z, hzU⟩
      hfσ_flat] at h1
    have hφ_pb : ((SmoothForm.mpullback f (hf_loc.restrictScalars ℝ).contMDiff φ).1 ⟨z, hzU⟩ :
        (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) =
        (openFormVal φ z).compContinuousLinearMap (matRealCLM M) := by
      ext v; exact (hpb_apply φ v).trans (by rw [openFormVal_of_mem φ hz]; rfl)
    rw [hφ_pb] at h1
    rw [openFormVal_of_mem _ hz]
    ext v
    have h2 := congrArg (fun α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦
      α (fun i ↦ matRealCLM M⁻¹ (v i))) h1
    have h2' := (hpb_apply (lefschetzLambdaSmooth hσ k φ)
      (fun i ↦ matRealCLM M⁻¹ (v i))).symm.trans h2
    exact (congrArg ((lefschetzLambdaSmooth hσ k φ).1 ⟨z, hz⟩ :
      (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (hcancel_fun v).symm).trans h2'

/-- At a Kähler normal point `0 ∈ W`, `complexHodgeStar hσ` and `lefschetzLambdaSmooth hσ` agree
to first order with their flat-metric counterparts. -/
private lemma star_and_lambda_firstOrder_eq {d : ℕ} {W : Opens (Fin d → ℂ)}
    {h0 : (0 : Fin d → ℂ) ∈ W} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W}
    (hσ : σ.IsKahler (Fin d → ℂ))
    (hflat : ∀ u v : Fin d → ℂ, (σ.1 ⟨0, h0⟩ ![u, v] : ℂ) = stdKahlerForm d ![u, v])
    (hderiv : HasFDerivAt (openRealFormVal σ)
      (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0) :
    let hσ₀ := (isKahler_stdKahlerSmoothForm d).mpullback_of_isLocalDiffeomorph
      (isLocalDiffeomorph_opens_val W)
    (∀ {m n : ℕ} (hmn : m + n = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ m),
      (complexHodgeStar hσ hmn φ).1 ⟨0, h0⟩ = (complexHodgeStar hσ₀ hmn φ).1 ⟨0, h0⟩ ∧
      fderiv ℝ (openFormVal (complexHodgeStar hσ hmn φ)) 0 =
        fderiv ℝ (openFormVal (complexHodgeStar hσ₀ hmn φ)) 0) ∧
    (∀ {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ (k + 2)),
      (lefschetzLambdaSmooth hσ k φ).1 ⟨0, h0⟩ = (lefschetzLambdaSmooth hσ₀ k φ).1 ⟨0, h0⟩ ∧
      fderiv ℝ (openFormVal (lefschetzLambdaSmooth hσ k φ)) 0 =
        fderiv ℝ (openFormVal (lefschetzLambdaSmooth hσ₀ k φ)) 0) := by
  intro hσ₀
  obtain ⟨M, hM0, hMD, hMev⟩ := exists_hermitian_frame_firstOrder hσ hflat hderiv
  have hMinv0 : (M 0)⁻¹ = 1 := by
    rw [hM0]; exact Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin d) (Fin d) ℂ))
  have hMinvD : ∀ i j : Fin d, HasFDerivAt (fun z ↦ (M z)⁻¹ i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 :=
    hasFDerivAt_inv_entry_zero hM0 hMD
  constructor
  · intro m n hmn φ
    have hval0 : (complexHodgeStar hσ hmn φ).1 ⟨0, h0⟩ =
        (complexHodgeStar hσ₀ hmn φ).1 ⟨0, h0⟩ :=
      (complexHodgeStar_eq_starFlat_of_flat hσ hmn φ hflat).trans
        (complexHodgeStar_stdKahler_open_apply hmn φ ⟨0, h0⟩).symm
    refine ⟨hval0, ?_⟩
    have hφD := ((contDiffAt_openFormVal φ ⟨0, h0⟩).differentiableAt (by simp)).hasFDerivAt
    have h1 := hasFDerivAt_compMatRealCLM_of_zero hM0 hMD hφD
    let S : ((Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ) :=
      ((starFlat hmn).restrictScalars ℝ).toContinuousLinearMap
    have h2 : HasFDerivAt (fun z ↦ S ((openFormVal φ z).compContinuousLinearMap (matRealCLM (M z))))
        (S.comp (fderiv ℝ (openFormVal φ) 0)) 0 := S.hasFDerivAt.comp 0 h1
    have h3 := hasFDerivAt_compMatRealCLM_of_zero hMinv0 hMinvD h2
    have h0S : HasFDerivAt (fun z ↦ S (openFormVal φ z))
        (S.comp (fderiv ℝ (openFormVal φ) 0)) 0 := S.hasFDerivAt.comp 0 hφD
    have hev : openFormVal (complexHodgeStar hσ hmn φ) =ᶠ[𝓝 0]
        fun z ↦ (S ((openFormVal φ z).compContinuousLinearMap (matRealCLM (M z)))
          ).compContinuousLinearMap (matRealCLM (M z)⁻¹) := by
      filter_upwards [W.isOpen.mem_nhds h0, hMev] with z hz ⟨hdet, hflatM⟩
      exact (exists_pointwise_pullback_frame hσ hz hdet hflatM).1 hmn φ
    have hev0 : openFormVal (complexHodgeStar hσ₀ hmn φ) =ᶠ[𝓝 0]
        fun z ↦ S (openFormVal φ z) := by
      filter_upwards [W.isOpen.mem_nhds h0] with z hz
      rw [openFormVal_of_mem _ hz, openFormVal_of_mem _ hz]
      exact complexHodgeStar_stdKahler_open_apply hmn φ ⟨z, hz⟩
    rw [hev.fderiv_eq, hev0.fderiv_eq, h3.fderiv, h0S.fderiv]
  · intro k φ
    have hval0 : (lefschetzLambdaSmooth hσ k φ).1 ⟨0, h0⟩ =
        (lefschetzLambdaSmooth hσ₀ k φ).1 ⟨0, h0⟩ := by
      rw [lefschetzLambdaSmooth_eq_flat hσ k φ ⟨0, h0⟩ hflat,
        lefschetzLambdaSmooth_eq_flat hσ₀ k φ ⟨0, h0⟩ (fun u v ↦ by
          rw [mpullback_opens_val_apply]; exact stdKahlerSmoothForm_apply d 0 u v)]
    refine ⟨hval0, ?_⟩
    have hφD := ((contDiffAt_openFormVal φ ⟨0, h0⟩).differentiableAt (by simp)).hasFDerivAt
    have h1 := hasFDerivAt_compMatRealCLM_of_zero hM0 hMD hφD
    let Λc : ((Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
      ((lefschetzLambda (d := d) (k := k)).restrictScalars ℝ).toContinuousLinearMap
    have h2 : HasFDerivAt
        (fun z ↦ Λc ((openFormVal φ z).compContinuousLinearMap (matRealCLM (M z))))
        (Λc.comp (fderiv ℝ (openFormVal φ) 0)) 0 := Λc.hasFDerivAt.comp 0 h1
    have h3 := hasFDerivAt_compMatRealCLM_of_zero hMinv0 hMinvD h2
    have h0Λ : HasFDerivAt (fun z ↦ Λc (openFormVal φ z))
        (Λc.comp (fderiv ℝ (openFormVal φ) 0)) 0 := Λc.hasFDerivAt.comp 0 hφD
    have hev : openFormVal (lefschetzLambdaSmooth hσ k φ) =ᶠ[𝓝 0]
        fun z ↦ (Λc ((openFormVal φ z).compContinuousLinearMap (matRealCLM (M z)))
          ).compContinuousLinearMap (matRealCLM (M z)⁻¹) := by
      filter_upwards [W.isOpen.mem_nhds h0, hMev] with z hz ⟨hdet, hflatM⟩
      exact (exists_pointwise_pullback_frame hσ hz hdet hflatM).2 φ
    have hev0 : openFormVal (lefschetzLambdaSmooth hσ₀ k φ) =ᶠ[𝓝 0]
        fun z ↦ Λc (openFormVal φ z) := by
      filter_upwards [W.isOpen.mem_nhds h0] with z hz
      rw [openFormVal_of_mem _ hz, openFormVal_of_mem _ hz]
      exact lefschetzLambdaSmooth_eq_flat hσ₀ k φ ⟨z, hz⟩ (fun u v ↦ by
        rw [mpullback_opens_val_apply]; exact stdKahlerSmoothForm_apply d z u v)
    rw [hev.fderiv_eq, hev0.fderiv_eq, h3.fderiv, h0Λ.fderiv]

private lemma flatDel_congr_fderiv {d k : ℕ}
    {f g : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ} {z : Fin d → ℂ}
    (hfd : fderiv ℝ f z = fderiv ℝ g z) :
    flatDel f z = flatDel g z ∧ flatDelBar f z = flatDelBar g z :=
  ⟨by change ∑ a : Fin d, extDz a ((1 / 2 : ℂ) • (fderiv ℝ f z (stdRealVec d a) -
        Complex.I • fderiv ℝ f z (stdImagVec d a))) = _; rw [hfd]; rfl,
   by change ∑ a : Fin d, extDzBar a ((1 / 2 : ℂ) • (fderiv ℝ f z (stdRealVec d a) +
        Complex.I • fderiv ℝ f z (stdImagVec d a))) = _; rw [hfd]; rfl⟩

/-- At a Kähler normal point `0 ∈ W`, `delSmoothAdj hσ` and `delBarSmoothAdj hσ` agree with
`flatDelAdjoint` and `flatDelBarAdjoint`. -/
private lemma delSmoothAdj_eq_flat_of_kahlerNormal {d k : ℕ} {W : Opens (Fin d → ℂ)}
    {h0 : (0 : Fin d → ℂ) ∈ W} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W}
    (hσ : σ.IsKahler (Fin d → ℂ))
    (hflat : ∀ u v : Fin d → ℂ, (σ.1 ⟨0, h0⟩ ![u, v] : ℂ) = stdKahlerForm d ![u, v])
    (hderiv : HasFDerivAt (openRealFormVal σ)
      (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ (k + 1)) :
    (delSmoothAdj hσ k φ).1 ⟨0, h0⟩ = flatDelAdjoint (openFormVal φ) 0 ∧
      (delBarSmoothAdj hσ k φ).1 ⟨0, h0⟩ = flatDelBarAdjoint (openFormVal φ) 0 := by
  let hσ₀ := (isKahler_stdKahlerSmoothForm d).mpullback_of_isLocalDiffeomorph
    (isLocalDiffeomorph_opens_val W)
  obtain ⟨hflat_del, hflat_delBar⟩ := delSmoothAdj_stdKahler_open_eq_flat φ ⟨0, h0⟩
  rw [← hflat_del, ← hflat_delBar]
  by_cases hk : k + 1 ≤ 2 * d
  · set l := 2 * d - (k + 1)
    have hkl : (k + 1) + l = 2 * d := by omega
    have hlk1 : (l + 1) + k = 2 * d := by omega
    obtain ⟨_, hfd_star⟩ := (star_and_lambda_firstOrder_eq hσ hflat hderiv).1 hkl φ
    obtain ⟨hfd_d, hfd_db⟩ := flatDel_congr_fderiv hfd_star
    have hdel_eq : ((ofComplexManifold (Fin d → ℂ) W).del (complexHodgeStar hσ hkl φ)).1 ⟨0, h0⟩ =
        ((ofComplexManifold (Fin d → ℂ) W).del (complexHodgeStar hσ₀ hkl φ)).1 ⟨0, h0⟩ := by
      rw [(flatDel_and_flatDelBar_eq_open (complexHodgeStar hσ hkl φ) ⟨0, h0⟩).1,
        (flatDel_and_flatDelBar_eq_open (complexHodgeStar hσ₀ hkl φ) ⟨0, h0⟩).1, hfd_d]
    have hdelBar_eq :
        ((ofComplexManifold (Fin d → ℂ) W).delBar (complexHodgeStar hσ hkl φ)).1 ⟨0, h0⟩ =
        ((ofComplexManifold (Fin d → ℂ) W).delBar (complexHodgeStar hσ₀ hkl φ)).1 ⟨0, h0⟩ := by
      rw [(flatDel_and_flatDelBar_eq_open (complexHodgeStar hσ hkl φ) ⟨0, h0⟩).2,
        (flatDel_and_flatDelBar_eq_open (complexHodgeStar hσ₀ hkl φ) ⟨0, h0⟩).2, hfd_db]
    constructor
    · rw [delSmoothAdj_of_le hσ hkl, delSmoothAdj_of_le hσ₀ hkl]
      change -((complexHodgeStar hσ hlk1 _).1 ⟨0, h0⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) =
        -((complexHodgeStar hσ₀ hlk1 _).1 ⟨0, h0⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
      rw [complexHodgeStar_eq_starFlat_of_flat hσ hlk1 _ hflat,
        complexHodgeStar_stdKahler_open_apply hlk1, hdelBar_eq]
    · rw [delBarSmoothAdj_of_le hσ hkl, delBarSmoothAdj_of_le hσ₀ hkl]
      change -((complexHodgeStar hσ hlk1 _).1 ⟨0, h0⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) =
        -((complexHodgeStar hσ₀ hlk1 _).1 ⟨0, h0⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
      rw [complexHodgeStar_eq_starFlat_of_flat hσ hlk1 _ hflat,
        complexHodgeStar_stdKahler_open_apply hlk1, hdel_eq]
  · rw [delSmoothAdj_eq_zero_of_gt hσ (not_le.mp hk),
      delSmoothAdj_eq_zero_of_gt hσ₀ (not_le.mp hk),
      delBarSmoothAdj_eq_zero_of_gt hσ (not_le.mp hk),
      delBarSmoothAdj_eq_zero_of_gt hσ₀ (not_le.mp hk)]
    exact ⟨rfl, rfl⟩

/-- At a Kähler normal point `0 ∈ W`, `∂(Λ_σ φ)` and `∂̄(Λ_σ φ)` agree with the flat Dolbeault
derivatives of `z ↦ lefschetzLambda (openFormVal φ z)`. -/
private lemma del_lefschetzLambdaSmooth_eq_flat_of_kahlerNormal {d k : ℕ} {W : Opens (Fin d → ℂ)}
    {h0 : (0 : Fin d → ℂ) ∈ W} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W}
    (hσ : σ.IsKahler (Fin d → ℂ))
    (hflat : ∀ u v : Fin d → ℂ, (σ.1 ⟨0, h0⟩ ![u, v] : ℂ) = stdKahlerForm d ![u, v])
    (hderiv : HasFDerivAt (openRealFormVal σ)
      (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ (k + 2)) :
    ((ofComplexManifold (Fin d → ℂ) W).del (lefschetzLambdaSmooth hσ k φ)).1 ⟨0, h0⟩ =
        flatDel (fun z ↦ lefschetzLambda (openFormVal φ z)) 0 ∧
      ((ofComplexManifold (Fin d → ℂ) W).delBar (lefschetzLambdaSmooth hσ k φ)).1 ⟨0, h0⟩ =
        flatDelBar (fun z ↦ lefschetzLambda (openFormVal φ z)) 0 := by
  let hσ₀ := (isKahler_stdKahlerSmoothForm d).mpullback_of_isLocalDiffeomorph
    (isLocalDiffeomorph_opens_val W)
  obtain ⟨_, hfd_lam⟩ := (star_and_lambda_firstOrder_eq hσ hflat hderiv).2 φ
  have hev0 : openFormVal (lefschetzLambdaSmooth hσ₀ k φ) =ᶠ[𝓝 0]
      fun z ↦ lefschetzLambda (openFormVal φ z) := by
    filter_upwards [W.isOpen.mem_nhds h0] with z hz
    rw [openFormVal_of_mem _ hz, openFormVal_of_mem _ hz]
    exact lefschetzLambdaSmooth_eq_flat hσ₀ k φ ⟨z, hz⟩ fun u v ↦ by
      rw [mpullback_opens_val_apply]; exact stdKahlerSmoothForm_apply d z u v
  obtain ⟨h1, h2⟩ := flatDel_and_flatDelBar_eq_open (lefschetzLambdaSmooth hσ k φ) ⟨0, h0⟩
  obtain ⟨hd, hdb⟩ := flatDel_congr_fderiv (hfd_lam.trans hev0.fderiv_eq)
  exact ⟨h1.trans hd, h2.trans hdb⟩

end FirstOrderInvariance

/-! ### 2. Kähler Normal Charts on Complex Manifolds -/

section KahlerNormalCharts

private lemma isLocalDiffeomorph_addRight_kc {d : ℕ} (p : Fin d → ℂ) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (fun y : Fin d → ℂ ↦ y + p) := fun y ↦
  isLocalDiffeomorphAt_of_mfderiv_eq (((contDiff_id.add contDiff_const).contMDiff).of_le
      le_top).contMDiffOn isOpen_univ (Set.mem_univ y)
    ((ModelWithCorners.isInteriorPoint_iff (I := 𝓘(ℂ, Fin d → ℂ))).mpr (by simp)) (by simp)
    (e := ContinuousLinearEquiv.refl ℂ (Fin d → ℂ))
    ((hasFDerivAt_id y).add_const p).hasMFDerivAt.mfderiv.symm

private lemma extDeriv_openRealFormVal_zero_of_isClosed {d k : ℕ} {V : Opens (Fin d → ℂ)}
    {h0 : (0 : Fin d → ℂ) ∈ V} {η : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℝ k}
    (hclosed : η.IsClosed) :
    extDeriv (openRealFormVal η) 0 = 0 := by
  have hcz : chartAt (Fin d → ℂ) (⟨0, h0⟩ : V) =
      (chartAt (Fin d → ℂ) (0 : Fin d → ℂ)).subtypeRestr ⟨⟨0, h0⟩⟩ := rfl
  have htar : (extChartAt 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : V)).target = (V : Set (Fin d → ℂ)) := by
    ext y; simp [extChartAt, hcz, OpenPartialHomeomorph.subtypeRestr]
  have hmem : (0 : Fin d → ℂ) ∈ interior (extChartAt 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : V)).target := by
    rw [htar, V.isOpen.interior_eq]; exact h0
  have hin_eq : openRealFormVal η =ᶠ[𝓝 (0 : Fin d → ℂ)]
      RoughForm.inChartAt η.1 (⟨0, h0⟩ : V) := by
    filter_upwards [V.isOpen.mem_nhds h0] with y hy
    rw [openRealFormVal_of_mem η hy]
    have hext : (extChartAt 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : V)).symm y = (⟨y, hy⟩ : V) :=
      Subtype.ext (by simpa [extChartAt, hcz] using
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : V)).right_inv (by rwa [htar]))
    have hmf_symm : mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (extChartAt 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : V)).symm (Set.range (𝓘(ℝ, Fin d → ℂ))) y =
        ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
      rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
      have hcomp_ev : (Subtype.val ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : V)).symm :
          (Fin d → ℂ) → Fin d → ℂ) =ᶠ[𝓝 y] id := by
        filter_upwards [V.isOpen.mem_nhds hy] with x hx
        simpa [extChartAt, hcz] using
          (extChartAt 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : V)).right_inv (by rwa [htar])
      have hmd := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ))
        (x := (⟨0, h0⟩ : V)) (by rw [htar]; exact hy)).mdifferentiableAt
        (by rw [modelWithCornersSelf_coe, Set.range_id]; exact Filter.univ_mem)
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
        (I'' := 𝓘(ℝ, Fin d → ℂ)) y ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
        (U := V)).mdifferentiableAt (by simp)) hmd
      ext u; have h1 := congrArg (fun L ↦ L u) hcomp
      rw [ContinuousLinearMap.comp_apply, mfderiv_opens_val_apply] at h1
      have h2 : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (Subtype.val ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : V)).symm) y =
          ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
        rw [mfderiv_eq_fderiv, hcomp_ev.fderiv_eq, fderiv_id]; ext w; rfl
      rw [h2] at h1; exact h1.symm
    refine ContinuousAlternatingMap.ext fun (v : Fin k → Fin d → ℂ) ↦ ?_
    have hin := RoughForm.inChartAt_apply η.1 (⟨0, h0⟩ : V) y v
    rw [hmf_symm] at hin
    have hEq : (η.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : V)).symm y) :
          (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) (fun i ↦ ContinuousLinearMap.id ℝ (Fin d → ℂ) (v i)) =
        (η.1 ⟨y, hy⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) v :=
      congrArg (fun p : V ↦ (η.1 p : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) v) hext
    exact (hin.trans hEq).symm
  have hzero := hclosed.extDeriv_inChartAt_eq_zero ⟨0, h0⟩ hmem
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (openRealFormVal η) 0) = 0
  rw [hin_eq.fderiv_eq]; exact hzero

private lemma vec_eq_sum_stdRealVec {d : ℕ} (w : Fin d → ℂ) :
    w = ∑ a : Fin d, w a • stdRealVec d a := by
  funext b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdRealVec_eq_single, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma complexJacobian_mulVec {d : ℕ} (φ : (Fin d → ℂ) → (Fin d → ℂ))
    (w u : Fin d → ℂ) :
    complexJacobian φ w *ᵥ u = fderiv ℂ φ w u := by
  funext a
  have hdec : u = ∑ b : Fin d, u b • (Pi.single b (1 : ℂ) : Fin d → ℂ) := by
    funext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdec]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  change ∑ b : Fin d, fderiv ℂ φ w (Pi.single b (1 : ℂ)) a * u b =
    ∑ b : Fin d, u b * fderiv ℂ φ w (Pi.single b (1 : ℂ)) a
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- **Existence of Kähler normal coordinates** around any point `x₀` of a Kähler `d`-manifold
`(M, σ)`: there exists an open neighborhood `W ⊆ ℂᵈ` of `0` and a local biholomorphism
`f : W → M` sending `0 ↦ x₀` such that `(f^* σ)_0 = ω₀` and `D(f^* σ)(0) = 0`. -/
theorem exists_kahlerNormalChart {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (x₀ : M) :
    ∃ (W : Opens (Fin d → ℂ)) (h0 : (0 : Fin d → ℂ) ∈ W) (f : W → M)
      (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f),
      f ⟨0, h0⟩ = x₀ ∧
      (∀ u v : Fin d → ℂ,
        ((SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ).1 ⟨0, h0⟩ ![u, v] : ℂ) =
          stdKahlerForm d ![u, v]) ∧
      HasFDerivAt
        (openRealFormVal (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ))
        (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0 := by
  let e := chartAt (Fin d → ℂ) x₀
  let p₀ : Fin d → ℂ := e x₀
  let V : Opens (Fin d → ℂ) :=
    ⟨(fun z ↦ z + p₀) ⁻¹' e.target, e.open_target.preimage (continuous_id.add continuous_const)⟩
  have h0V : (0 : Fin d → ℂ) ∈ V := by
    change (0 : Fin d → ℂ) + p₀ ∈ e.target
    rw [zero_add]; exact e.map_source (mem_chart_source (Fin d → ℂ) x₀)
  let g : V → M := fun z ↦ e.symm (z.1 + p₀)
  have hg : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ g := fun z ↦ by
    have h1 := e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) x₀) z.2
    have h2 := (isLocalDiffeomorph_opens_val V z).comp
      (hg := isLocalDiffeomorph_addRight_kc p₀ z.1)
    exact h2.comp (hg := h1)
  have hg0 : g ⟨0, h0V⟩ = x₀ := by
    change e.symm (0 + e x₀) = x₀
    rw [zero_add]; exact e.left_inv (mem_chart_source (Fin d → ℂ) x₀)
  let σV : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) V :=
    SmoothForm.mpullback g (hg.restrictScalars ℝ).contMDiff σ
  have hσV : σV.IsKahler (Fin d → ℂ) := hσ.mpullback_of_isLocalDiffeomorph hg
  let h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ := fun z ↦
    Matrix.of fun a b ↦ kahlerHermPair σV z (stdRealVec d b) (stdRealVec d a)
  have hh_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun z ↦ h z i j) 0 := by
    intro i j
    have hσD := (contDiffAt_openRealFormVal σV ⟨0, h0V⟩).differentiableAt (by simp)
    let ev1 : ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (LinearMap.mk ⟨fun α ↦ α ![stdRealVec d j, Complex.I • stdRealVec d i],
        fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl).toContinuousLinearMap
    let ev2 : ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (LinearMap.mk ⟨fun α ↦ α ![stdRealVec d j, stdRealVec d i],
        fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl).toContinuousLinearMap
    have h1 := (Complex.ofRealCLM.differentiableAt.comp 0 (ev1.differentiableAt.comp 0 hσD))
    have h2 := (Complex.ofRealCLM.differentiableAt.comp 0 (ev2.differentiableAt.comp 0 hσD)
      ).const_mul Complex.I
    exact h1.add h2
  have hh_herm : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), (h z).IsHermitian := by
    filter_upwards [V.isOpen.mem_nhds h0V] with z hz
    ext a b
    simp only [Matrix.conjTranspose_apply, h, Matrix.of_apply, star_def]
    exact ((kahlerHermPair_props hσV hz).1 (stdRealVec d a) (stdRealVec d b)).symm
  have hh0_pos : (h 0).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hh_herm.self_of_nhds, fun x hx ↦ ?_⟩
    let y : Fin d → ℂ := fun a ↦ conj (x a)
    have hy : y ≠ 0 := by
      intro h0y; apply hx; funext a
      have h1 := congrArg (starRingEnd ℂ) (congrFun h0y a)
      simpa [y] using h1
    have hquad : star x ⬝ᵥ (h 0 *ᵥ x) = kahlerHermPair σV 0 y y := by
      obtain ⟨hsym, _, hsmul, _⟩ := kahlerHermPair_props hσV h0V
      have hHyy : kahlerHermPair σV 0 y y =
          ∑ a : Fin d, ∑ b : Fin d, conj (x a) * (h 0 a b * x b) := by
        conv_lhs => rw [vec_eq_sum_stdRealVec y]
        rw [kahlerHermPair_sum_left hσV h0V, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [kahlerHermPair_sum_right hσV h0V]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hsmul, hsym, hsmul, map_mul, ← hsym]
        simp only [y, h, Matrix.of_apply, starRingEnd_self_apply]; ring
      rw [hHyy]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_def, Finset.mul_sum]
    have hself : kahlerHermPair σV 0 y y = (openRealFormVal σV 0 ![y, Complex.I • y] : ℂ) := by
      simp only [kahlerHermPair,
        (openRealFormVal σV 0).map_eq_zero_of_eq ![y, y] (i := 0) (j := 1) rfl (by decide),
        Complex.ofReal_zero, mul_zero, add_zero]
    rw [hquad, hself]
    exact Complex.zero_lt_real.mpr ((kahlerHermPair_props hσV h0V).2.2.2 y hy)
  have hform_eq : ∀ z ∈ V, ∀ u v : Fin d → ℂ,
      hermitianKahlerForm h z ![u, v] = (openRealFormVal σV z ![u, v] : ℂ) := by
    intro z hz u v
    obtain ⟨hsym, _, hsmul, _⟩ := kahlerHermPair_props hσV hz
    have hpair (x y : Fin d → ℂ) :
        kahlerHermPair σV z y x = ∑ a : Fin d, ∑ b : Fin d, h z a b * (x a * conj (y b)) := by
      conv_lhs => rw [vec_eq_sum_stdRealVec y, vec_eq_sum_stdRealVec x]
      rw [kahlerHermPair_sum_left hσV hz, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [kahlerHermPair_sum_right hσV hz]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hsmul, hsym, hsmul, map_mul, ← hsym]
      simp only [h, Matrix.of_apply]; ring
    rw [hermitianKahlerForm_apply]
    have hsub_sum : ∑ a : Fin d, ∑ b : Fin d, h z a b * (u a * conj (v b) - v a * conj (u b)) =
        kahlerHermPair σV z v u - kahlerHermPair σV z u v := by
      rw [hpair u v, hpair v u, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    have hdiff : kahlerHermPair σV z v u - kahlerHermPair σV z u v =
        (-2 * Complex.I) * (openRealFormVal σV z ![u, v] : ℂ) := by
      have h1 := hsym u v
      rw [h1, kahlerHermPair]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hsub_sum, hdiff]; ring_nf; simp [Complex.I_sq]
  have hclosed_h : extDeriv (hermitianKahlerForm h) 0 = 0 := by
    let Φ : ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
      (LinearMap.mk ⟨fun α ↦ Complex.ofRealCLM.compContinuousAlternatingMap α,
        fun _ _ ↦ by ext; simp⟩ fun _ _ ↦ by ext; simp [Complex.real_smul]).toContinuousLinearMap
    have hev : hermitianKahlerForm h =ᶠ[𝓝 (0 : Fin d → ℂ)] fun z ↦ Φ (openRealFormVal σV z) := by
      filter_upwards [V.isOpen.mem_nhds h0V] with z hz
      ext v
      have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
      rw [hv]; exact hform_eq z hz (v 0) (v 1)
    have hσD := ((contDiffAt_openRealFormVal σV ⟨0, h0V⟩).differentiableAt (by simp)).hasFDerivAt
    have hfd_Φ : fderiv ℝ (hermitianKahlerForm h) 0 =
        Φ.comp (fderiv ℝ (openRealFormVal σV) 0) := by
      rw [hev.fderiv_eq]
      exact (Φ.hasFDerivAt.comp 0 hσD).fderiv
    have h0_re : extDeriv (openRealFormVal σV) 0 = 0 :=
      extDeriv_openRealFormVal_zero_of_isClosed (h0 := h0V) hσV.isClosed
    ext v
    change (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (hermitianKahlerForm h) 0)) v = 0
    rw [hfd_Φ, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have h0v : (ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (openRealFormVal σV) 0)) v = 0 :=
      congrArg (fun α : (Fin d → ℂ) [⋀^Fin 3]→L[ℝ] ℝ ↦ α v) h0_re
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h0v
    have hcast : ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
          ((Φ.comp (fderiv ℝ (openRealFormVal σV) 0)) (v i)) (i.removeNth v) =
        ((∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
          ((fderiv ℝ (openRealFormVal σV) 0) (v i)) (i.removeNth v) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Φ]
    rw [hcast, h0v, Complex.ofReal_zero]
  obtain ⟨φ, ψ, hφ_cd, hψ_cd, hφ0, _, hleft, _, hpb0, hpbD, _, _, _⟩ :=
    kahler_normal_coordinates_of_closed hh_diff hh_herm hh0_pos hclosed_h
  have hφ_diff (w : Fin d → ℂ) : DifferentiableAt ℂ φ w :=
    (hφ_cd.contDiffAt).differentiableAt (by simp)
  have hψ_diff0 : DifferentiableAt ℂ ψ 0 := hψ_cd.differentiableAt (by simp)
  have hL_id : (fderiv ℂ ψ 0).comp (fderiv ℂ φ 0) = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    have hψ_at : HasFDerivAt ψ (fderiv ℂ ψ 0) (φ 0) := by rw [hφ0]; exact hψ_diff0.hasFDerivAt
    have h1 := (hψ_at.comp (0 : Fin d → ℂ) (hφ_diff 0).hasFDerivAt).fderiv
    rw [show ψ ∘ φ = fun w ↦ ψ (φ w) from rfl, hleft.fderiv_eq, fderiv_id] at h1
    exact h1.symm
  have hdet0 : (complexJacobian φ 0).det ≠ 0 := by
    let J0 := complexJacobian φ 0
    let K0 := complexJacobian ψ 0
    have hKJ : K0 * J0 = 1 := by
      ext a b
      have h1 := congrFun (complexJacobian_mulVec ψ 0 (J0 *ᵥ Pi.single b (1 : ℂ))) a
      rw [Matrix.mulVec_mulVec, complexJacobian_mulVec φ 0] at h1
      have h2 := congrFun (congrArg (fun L ↦ L (Pi.single b (1 : ℂ))) hL_id) a
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
      rw [h2] at h1
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
    have hdet_mul := congrArg Matrix.det hKJ
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact right_ne_zero_of_mul_eq_one hdet_mul
  have hdet_cont : Continuous (fun w ↦ (complexJacobian φ w).det) := by
    have hfderiv_cont : Continuous (fderiv ℂ φ) := hφ_cd.continuous_fderiv (by simp)
    have hentry (a b : Fin d) : Continuous (fun w ↦ complexJacobian φ w a b) := by
      have hev : Continuous (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) ↦
          L (Pi.single b (1 : ℂ)) a) :=
        (continuous_apply a).comp
          (ContinuousLinearMap.apply ℂ (Fin d → ℂ) (Pi.single b (1 : ℂ) : Fin d → ℂ)).continuous
      exact hev.comp hfderiv_cont
    have hmat_cont : Continuous (complexJacobian φ) :=
      continuous_pi fun a ↦ continuous_pi fun b ↦ hentry a b
    exact Continuous.matrix_det hmat_cont
  let W : Opens (Fin d → ℂ) :=
    ⟨φ ⁻¹' V ∩ {w | (complexJacobian φ w).det ≠ 0},
      (V.isOpen.preimage hφ_cd.continuous).inter (isOpen_ne.preimage hdet_cont)⟩
  have h0W : (0 : Fin d → ℂ) ∈ W := ⟨by change φ 0 ∈ V; rwa [hφ0], hdet0⟩
  let φW : W → V := fun w ↦ ⟨φ w.1, w.2.1⟩
  have hφW_cd : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ φW :=
    (ContMDiff.subtypeVal_comp_iff V φW).mp
      (hφ_cd.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (U := W)))
  have hφW_loc : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ φW := by
    intro w
    let Jw := complexJacobian φ w.1
    have hdetw : Jw.det ≠ 0 := w.2.2
    have hJJ : Jw * Jw⁻¹ = 1 := Matrix.mul_nonsing_inv Jw (isUnit_iff_ne_zero.mpr hdetw)
    have hJ'J : Jw⁻¹ * Jw = 1 := Matrix.nonsing_inv_mul Jw (isUnit_iff_ne_zero.mpr hdetw)
    let Je : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
      ContinuousLinearEquiv.equivOfInverse (fderiv ℂ φ w.1)
        (Matrix.toLin' Jw⁻¹).toContinuousLinearMap
        (fun u ↦ by
          change Jw⁻¹ *ᵥ (fderiv ℂ φ w.1 u) = u
          rw [← complexJacobian_mulVec φ w.1, Matrix.mulVec_mulVec, hJ'J, Matrix.one_mulVec])
        (fun u ↦ by
          change fderiv ℂ φ w.1 (Jw⁻¹ *ᵥ u) = u
          rw [← complexJacobian_mulVec φ w.1, Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec])
    exact isLocalDiffeomorphAt_of_mfderiv_eq hφW_cd.contMDiffOn isOpen_univ (Set.mem_univ w)
      (opens_isInteriorPoint W w) (by simp) (e := Je)
      (mfderiv_opens_map_complex (fun y : W ↦ y.2.1) hφW_cd (hφ_diff w.1).hasFDerivAt).symm
  let f : W → M := g ∘ φW
  have hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f := fun w ↦
    (hφW_loc w).comp (hg := hg (φW w))
  have hf0 : f ⟨0, h0W⟩ = x₀ := by
    change g ⟨φ 0, _⟩ = x₀; simp only [hφ0]; exact hg0
  have hpb_eq : SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ =
      SmoothForm.mpullback φW (hφW_loc.restrictScalars ℝ).contMDiff σV := by
    change SmoothForm.mpullback (g ∘ φW) _ σ =
      ((SmoothForm.mpullback φW (hφW_loc.restrictScalars ℝ).contMDiff).comp
        (SmoothForm.mpullback g (hg.restrictScalars ℝ).contMDiff)) σ
    rw [← SmoothForm.mpullback_comp]
  have hmf_φW_R (w : W) (u : Fin d → ℂ) :
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φW w u : Fin d → ℂ) =
        complexJacobian φ w.1 *ᵥ u :=
    (mfderiv_opens_map_real (fun y : W ↦ y.2.1) (hφW_loc.restrictScalars ℝ).contMDiff
      ((hφ_diff w.1).hasFDerivAt.restrictScalars ℝ) u).trans
      (complexJacobian_mulVec φ w.1 u).symm
  have hfσ_eq (w : W) (u v : Fin d → ℂ) :
      ((SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ).1 w ![u, v] : ℂ) =
        hermitianKahlerForm (pullbackHermitianMetric h φ) w.1 ![u, v] := by
    rw [hpb_eq]
    let uv : Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) w := ![u, v]
    have hpb_w : ((SmoothForm.mpullback φW (hφW_loc.restrictScalars ℝ).contMDiff σV).1 w uv : ℂ) =
        ((σV.1 (φW w) : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
          (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φW w (uv i) : Fin d → ℂ)) : ℂ) := by
      rw [SmoothForm.coe_mpullback, mpullback_apply]
    have hvec : (fun i : Fin 2 ↦
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φW w (uv i) : Fin d → ℂ)) =
        ![complexJacobian φ w.1 *ᵥ u, complexJacobian φ w.1 *ᵥ v] := by
      funext i; fin_cases i <;> exact hmf_φW_R w _
    have hval : ((σV.1 (φW w) : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
        (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φW w (uv i) : Fin d → ℂ)) : ℂ) =
        (openRealFormVal σV (φ w.1) ![complexJacobian φ w.1 *ᵥ u,
          complexJacobian φ w.1 *ᵥ v] : ℂ) := by
      rw [openRealFormVal_of_mem σV w.2.1]
      exact congrArg (fun x : Fin 2 → Fin d → ℂ ↦
        ((σV.1 (φW w) : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) x : ℂ)) hvec
    refine (hpb_w.trans hval).trans ?_
    rw [← hform_eq (φ w.1) w.2.1, hermitianKahlerForm_apply, hermitianKahlerForm_apply]
    congr 1
    let J := complexJacobian φ w.1
    have hterm (x y : Fin d → ℂ) :
        ∑ a : Fin d, ∑ b : Fin d, h (φ w.1) a b * ((J *ᵥ x) a * conj ((J *ᵥ y) b)) =
        ∑ p : Fin d, ∑ q : Fin d,
          pullbackHermitianMetric h φ w.1 p q * (x p * conj (y q)) := by
      have hL : ∑ a : Fin d, ∑ b : Fin d, h (φ w.1) a b * ((J *ᵥ x) a * conj ((J *ᵥ y) b)) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            J a p * h (φ w.1) a b * conj (J b q) * (x p * conj (y q)) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      have hR : ∑ p : Fin d, ∑ q : Fin d,
            pullbackHermitianMetric h φ w.1 p q * (x p * conj (y q)) =
          ∑ p : Fin d, ∑ q : Fin d, ∑ a : Fin d, ∑ b : Fin d,
            J a p * h (φ w.1) a b * conj (J b q) * (x p * conj (y q)) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        change (((Jᵀ * h (φ w.1) * Jᵀᴴ) p q) * (x p * conj (y q))) = _
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, star_def,
          Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hL, hR]
      trans ∑ a : Fin d, ∑ p : Fin d, ∑ b : Fin d, ∑ q : Fin d,
          J a p * h (φ w.1) a b * conj (J b q) * (x p * conj (y q))
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    have h1 := hterm u v; have h2 := hterm v u
    simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [h1, h2]
  have hfσ_flat (u v : Fin d → ℂ) :
      ((SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ).1 ⟨0, h0W⟩ ![u, v] : ℂ) =
        stdKahlerForm d ![u, v] := by
    rw [hfσ_eq ⟨0, h0W⟩ u v, hermitianKahlerForm_apply, hpb0, stdKahlerForm_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.one_apply_eq, one_mul]
      apply Complex.ext <;> simp <;> ring
    · intro b _ hba; simp [Matrix.one_apply_ne (Ne.symm hba)]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hfσ_deriv : HasFDerivAt
      (openRealFormVal (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ))
      (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0 := by
    have hC_deriv : HasFDerivAt (hermitianKahlerForm (pullbackHermitianMetric h φ))
        (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)) 0 := by
      have hterm (a b : Fin d) : HasFDerivAt (fun w ↦
          (Complex.I / 2 * pullbackHermitianMetric h φ w a b) • dzWedgeDzBar d a b)
          (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)) 0 :=
        hasFDerivAt_congr_deriv (((ContinuousLinearMap.toSpanSingleton ℂ
          (dzWedgeDzBar d a b)).restrictScalars ℝ).hasFDerivAt.comp 0
          ((hpbD a b).const_mul (Complex.I / 2))) (by ext v; simp)
      exact hasFDerivAt_congr_deriv (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ hterm a b) (by ext v; simp)
    let ReMap : ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) :=
      (LinearMap.mk ⟨fun α ↦ Complex.reCLM.compContinuousAlternatingMap α,
        fun _ _ ↦ by ext; simp⟩ fun _ _ ↦ by ext; simp).toContinuousLinearMap
    have hRe_deriv : HasFDerivAt (fun w ↦ ReMap (hermitianKahlerForm
        (pullbackHermitianMetric h φ) w))
        (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0 :=
      hasFDerivAt_congr_deriv (ReMap.hasFDerivAt.comp 0 hC_deriv) (by ext v; simp)
    refine hRe_deriv.congr_of_eventuallyEq ?_
    filter_upwards [W.isOpen.mem_nhds h0W] with w hw
    rw [openRealFormVal_of_mem _ hw]
    ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv]
    change (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ).1 ⟨w, hw⟩ ![v 0, v 1] =
      (hermitianKahlerForm (pullbackHermitianMetric h φ) w ![v 0, v 1]).re
    rw [← hfσ_eq ⟨w, hw⟩ (v 0) (v 1), Complex.ofReal_re]
  exact ⟨W, h0W, f, hf, hf0, hfσ_flat, hfσ_deriv⟩

end KahlerNormalCharts

/-! ### 3. Global Kähler Commutator Identities -/

section GlobalKahlerCommutators

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

/-- Helper: two smooth forms on `M` agree at `x₀` if their pullbacks along a local
biholomorphism `f : W → M` sending `0 ↦ x₀` agree at `⟨0, h0⟩`. -/
private lemma eq_at_of_mpullback_eq_at {k : ℕ} {W : Opens (Fin d → ℂ)} {h0 : (0 : Fin d → ℂ) ∈ W}
    {f : W → M} (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f)
    {x₀ : M} (hf0 : f ⟨0, h0⟩ = x₀) {α β : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k}
    (hpb : (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff α).1 ⟨0, h0⟩ =
      (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff β).1 ⟨0, h0⟩) :
    α.1 x₀ = β.1 x₀ := by
  have hsurj := ((hf.restrictScalars ℝ ⟨0, h0⟩).isInvertible_mfderiv (by simp)).surjective
  ext v
  choose u hu using fun i : Fin k ↦ hsurj (hf0 ▸ v i)
  have h1 := congrArg (fun γ : TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : W) [⋀^Fin k]→L[ℝ] ℂ ↦
    γ u) hpb
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_apply, mpullback_apply] at h1
  subst hf0
  have hu' : (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f ⟨0, h0⟩ (u i)) = v :=
    funext hu
  rwa [hu'] at h1

/-- Pullback commutes with complex scalar multiplication on `ℂ`-valued smooth forms. -/
private lemma mpullback_smul_complex {k : ℕ} {W : Opens (Fin d → ℂ)} {f : W → M}
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f) (c : ℂ)
    (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) :
    SmoothForm.mpullback f hf (c • α) = c • SmoothForm.mpullback f hf α := by
  refine Subtype.ext (funext fun x ↦ ?_); ext v
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  change c * (α.1 (f x) (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (v i))) =
    c * ((SmoothForm.mpullback f hf α).1 x v)
  rw [SmoothForm.coe_mpullback, mpullback_apply]

/-- Two smooth forms on `(M, σ)` coincide if their pullbacks along every Kähler normal chart
agree at the origin. -/
private lemma eq_of_kahlerNormal_open {k : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {α β : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k}
    (h : ∀ (W : Opens (Fin d → ℂ)) (h0 : (0 : Fin d → ℂ) ∈ W) (f : W → M)
      (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f),
      IsPseudoholomorphic (ofComplexManifold (Fin d → ℂ) W)
        (ofComplexManifold (Fin d → ℂ) M) f →
      (∀ u v : Fin d → ℂ,
        ((SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ).1 ⟨0, h0⟩ ![u, v] : ℂ) =
          stdKahlerForm d ![u, v]) →
      HasFDerivAt
        (openRealFormVal (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ))
        (0 : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)) 0 →
      (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff α).1 ⟨0, h0⟩ =
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff β).1 ⟨0, h0⟩) :
    α = β := by
  refine Subtype.ext (funext fun x₀ ↦ ?_)
  obtain ⟨W, h0, f, hf, hf0, hflat, hderiv⟩ := exists_kahlerNormalChart hσ x₀
  have hfJ : IsPseudoholomorphic (ofComplexManifold (Fin d → ℂ) W)
      (ofComplexManifold (Fin d → ℂ) M) f :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  exact eq_at_of_mpullback_eq_at hf hf0 (h W h0 f hf hfJ hflat hderiv)

/-- **First global Kähler identity** `[Λ_σ, ∂] = i ∂̄^*` on smooth `(k + 2)`-forms over any
Kähler `d`-manifold `(M, σ)`. -/
theorem lefschetzLambdaSmooth_del_sub {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) :
    lefschetzLambdaSmooth hσ (k + 1) ((ofComplexManifold (Fin d → ℂ) M).del φ) -
        (ofComplexManifold (Fin d → ℂ) M).del (lefschetzLambdaSmooth hσ k φ) =
      Complex.I • delBarSmoothAdj hσ (k + 1) φ := by
  refine eq_of_kahlerNormal_open hσ fun W h0 f hf hfJ hflat hderiv ↦ ?_
  let hσW := hσ.mpullback_of_isLocalDiffeomorph hf
  let ψ := SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff φ
  rw [map_sub, mpullback_smul_complex, lefschetzLambdaSmooth_mpullback hσ hf (k + 1),
    (ofComplexManifold (Fin d → ℂ) W).mpullback_del _ hfJ φ,
    (ofComplexManifold (Fin d → ℂ) W).mpullback_del _ hfJ (lefschetzLambdaSmooth hσ k φ),
    lefschetzLambdaSmooth_mpullback hσ hf k φ, delBarSmoothAdj_mpullback hσ hf (k + 1) φ]
  change (lefschetzLambdaSmooth hσW (k + 1) ((ofComplexManifold (Fin d → ℂ) W).del ψ)).1 ⟨0, h0⟩ -
      ((ofComplexManifold (Fin d → ℂ) W).del (lefschetzLambdaSmooth hσW k ψ)).1 ⟨0, h0⟩ =
    Complex.I • (delBarSmoothAdj hσW (k + 1) ψ).1 ⟨0, h0⟩
  rw [lefschetzLambdaSmooth_eq_flat hσW (k + 1) _ ⟨0, h0⟩ hflat,
    (flatDel_and_flatDelBar_eq_open ψ ⟨0, h0⟩).1,
    (del_lefschetzLambdaSmooth_eq_flat_of_kahlerNormal hσW hflat hderiv ψ).1,
    (delSmoothAdj_eq_flat_of_kahlerNormal hσW hflat hderiv ψ).2]
  exact lefschetzLambda_flatDel_sub
    ((contDiffAt_openFormVal ψ ⟨0, h0⟩).differentiableAt (by simp))

/-- **First global Kähler identity in degree 1**: `Λ_σ(∂φ) = i ∂̄^* φ` on smooth `1`-forms. -/
theorem lefschetzLambdaSmooth_del_one {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ 1) :
    lefschetzLambdaSmooth hσ 0 ((ofComplexManifold (Fin d → ℂ) M).del φ) =
      Complex.I • delBarSmoothAdj hσ 0 φ := by
  refine eq_of_kahlerNormal_open hσ fun W h0 f hf hfJ hflat hderiv ↦ ?_
  let hσW := hσ.mpullback_of_isLocalDiffeomorph hf
  let ψ := SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff φ
  rw [mpullback_smul_complex, lefschetzLambdaSmooth_mpullback hσ hf 0,
    (ofComplexManifold (Fin d → ℂ) W).mpullback_del _ hfJ φ,
    delBarSmoothAdj_mpullback hσ hf 0 φ]
  change (lefschetzLambdaSmooth hσW 0 ((ofComplexManifold (Fin d → ℂ) W).del ψ)).1 ⟨0, h0⟩ =
    Complex.I • (delBarSmoothAdj hσW 0 ψ).1 ⟨0, h0⟩
  rw [lefschetzLambdaSmooth_eq_flat hσW 0 _ ⟨0, h0⟩ hflat,
    (flatDel_and_flatDelBar_eq_open ψ ⟨0, h0⟩).1,
    (delSmoothAdj_eq_flat_of_kahlerNormal hσW hflat hderiv ψ).2]
  exact lefschetzLambda_flatDel_one (openFormVal ψ) 0

/-- **Second global Kähler identity** `[Λ_σ, ∂̄] = -i ∂^*` on smooth `(k + 2)`-forms over any
Kähler `d`-manifold `(M, σ)`. -/
theorem lefschetzLambdaSmooth_delBar_sub {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) :
    lefschetzLambdaSmooth hσ (k + 1) ((ofComplexManifold (Fin d → ℂ) M).delBar φ) -
        (ofComplexManifold (Fin d → ℂ) M).delBar (lefschetzLambdaSmooth hσ k φ) =
      (-Complex.I) • delSmoothAdj hσ (k + 1) φ := by
  refine eq_of_kahlerNormal_open hσ fun W h0 f hf hfJ hflat hderiv ↦ ?_
  let hσW := hσ.mpullback_of_isLocalDiffeomorph hf
  let ψ := SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff φ
  rw [map_sub, mpullback_smul_complex, lefschetzLambdaSmooth_mpullback hσ hf (k + 1),
    (ofComplexManifold (Fin d → ℂ) W).mpullback_delBar _ hfJ φ,
    (ofComplexManifold (Fin d → ℂ) W).mpullback_delBar _ hfJ (lefschetzLambdaSmooth hσ k φ),
    lefschetzLambdaSmooth_mpullback hσ hf k φ, delSmoothAdj_mpullback hσ hf (k + 1) φ]
  change (lefschetzLambdaSmooth hσW (k + 1)
        ((ofComplexManifold (Fin d → ℂ) W).delBar ψ)).1 ⟨0, h0⟩ -
      ((ofComplexManifold (Fin d → ℂ) W).delBar (lefschetzLambdaSmooth hσW k ψ)).1 ⟨0, h0⟩ =
    (-Complex.I) • (delSmoothAdj hσW (k + 1) ψ).1 ⟨0, h0⟩
  rw [lefschetzLambdaSmooth_eq_flat hσW (k + 1) _ ⟨0, h0⟩ hflat,
    (flatDel_and_flatDelBar_eq_open ψ ⟨0, h0⟩).2,
    (del_lefschetzLambdaSmooth_eq_flat_of_kahlerNormal hσW hflat hderiv ψ).2,
    (delSmoothAdj_eq_flat_of_kahlerNormal hσW hflat hderiv ψ).1]
  exact lefschetzLambda_flatDelBar_sub
    ((contDiffAt_openFormVal ψ ⟨0, h0⟩).differentiableAt (by simp))

/-- **Second global Kähler identity in degree 1**: `Λ_σ(∂̄φ) = -i ∂^* φ` on smooth `1`-forms. -/
theorem lefschetzLambdaSmooth_delBar_one {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ 1) :
    lefschetzLambdaSmooth hσ 0 ((ofComplexManifold (Fin d → ℂ) M).delBar φ) =
      (-Complex.I) • delSmoothAdj hσ 0 φ := by
  refine eq_of_kahlerNormal_open hσ fun W h0 f hf hfJ hflat hderiv ↦ ?_
  let hσW := hσ.mpullback_of_isLocalDiffeomorph hf
  let ψ := SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff φ
  rw [mpullback_smul_complex, lefschetzLambdaSmooth_mpullback hσ hf 0,
    (ofComplexManifold (Fin d → ℂ) W).mpullback_delBar _ hfJ φ,
    delSmoothAdj_mpullback hσ hf 0 φ]
  change (lefschetzLambdaSmooth hσW 0 ((ofComplexManifold (Fin d → ℂ) W).delBar ψ)).1 ⟨0, h0⟩ =
    (-Complex.I) • (delSmoothAdj hσW 0 ψ).1 ⟨0, h0⟩
  rw [lefschetzLambdaSmooth_eq_flat hσW 0 _ ⟨0, h0⟩ hflat,
    (flatDel_and_flatDelBar_eq_open ψ ⟨0, h0⟩).2,
    (delSmoothAdj_eq_flat_of_kahlerNormal hσW hflat hderiv ψ).1]
  exact lefschetzLambda_flatDelBar_one (openFormVal ψ) 0

/-- **Total exterior derivative Kähler identity** `[Λ_σ, d] = i (∂̄^* - ∂^*)` on smooth
`(k + 2)`-forms over any Kähler `d`-manifold `(M, σ)`. -/
theorem lefschetzLambdaSmooth_mextDeriv_sub {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) :
    lefschetzLambdaSmooth hσ (k + 1) (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) (k + 2) φ) -
        mextDerivₗ 𝓘(ℝ, Fin d → ℂ) k (lefschetzLambdaSmooth hσ k φ) =
      Complex.I • (delBarSmoothAdj hσ (k + 1) φ - delSmoothAdj hσ (k + 1) φ) := by
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add, smul_sub]
  have h1 := lefschetzLambdaSmooth_del_sub hσ φ
  have h2 := lefschetzLambdaSmooth_delBar_sub hσ φ
  have hneg : (-Complex.I) • delSmoothAdj hσ (k + 1) φ =
      -(Complex.I • delSmoothAdj hσ (k + 1) φ) :=
    Subtype.ext (funext fun x ↦ by ext v; exact neg_mul Complex.I _)
  rw [hneg] at h2
  have hsum := congrArg₂ (· + ·) h1 h2
  calc _ = (lefschetzLambdaSmooth hσ (k + 1) ((ofComplexManifold (Fin d → ℂ) M).del φ) -
            (ofComplexManifold (Fin d → ℂ) M).del (lefschetzLambdaSmooth hσ k φ)) +
          (lefschetzLambdaSmooth hσ (k + 1) ((ofComplexManifold (Fin d → ℂ) M).delBar φ) -
            (ofComplexManifold (Fin d → ℂ) M).delBar (lefschetzLambdaSmooth hσ k φ)) := by abel
    _ = Complex.I • delBarSmoothAdj hσ (k + 1) φ + -(Complex.I • delSmoothAdj hσ (k + 1) φ) := hsum
    _ = Complex.I • delBarSmoothAdj hσ (k + 1) φ - Complex.I • delSmoothAdj hσ (k + 1) φ := by abel

/-- **Total exterior derivative Kähler identity in degree 1**: `Λ_σ(dφ) = i (∂̄^* φ - ∂^* φ)` on
smooth `1`-forms over any Kähler `d`-manifold `(M, σ)`. -/
theorem lefschetzLambdaSmooth_mextDeriv_one {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ 1) :
    lefschetzLambdaSmooth hσ 0 (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) 1 φ) =
      Complex.I • (delBarSmoothAdj hσ 0 φ - delSmoothAdj hσ 0 φ) := by
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add,
    lefschetzLambdaSmooth_del_one hσ φ, lefschetzLambdaSmooth_delBar_one hσ φ, smul_sub]
  have hneg : (-Complex.I) • delSmoothAdj hσ 0 φ = -(Complex.I • delSmoothAdj hσ 0 φ) :=
    Subtype.ext (funext fun x ↦ by ext v; exact neg_mul Complex.I _)
  rw [hneg]; abel

end GlobalKahlerCommutators

end AlgebraicGeometry.Kollar
