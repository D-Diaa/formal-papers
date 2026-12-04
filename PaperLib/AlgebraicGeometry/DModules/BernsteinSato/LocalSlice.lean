module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Local

import Mathlib.RingTheory.Derivation.MapCoeffs
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Smooth-Slice and Localized Triangular Shear Invariance for Local Bernstein–Sato Ideals

This module proves invariance of the pointwise local Bernstein–Sato ideal
`WeylAlgebra.localBernsteinSatoIdeal` and polynomial `WeylAlgebra.localBernsteinSatoPolynomial`
under localized triangular shears along a smooth base `Localization.Away h`, establishing part (5)
of the local Bernstein–Sato theorem:

- **Pointwise evaluation on `Localization.Away h`**: `WeylAlgebra.evalAway` lifts
  `MvPolynomial.eval y₀` to a `K`-algebra homomorphism `Localization.Away h →ₐ[K] K` whenever
  `MvPolynomial.eval y₀ h ≠ 0`.
- **Localized triangular shear**: given `h : MvPolynomial τ K` and
  `θ : σ → Localization.Away h`, `WeylAlgebra.localizedShearAlgHom h θ` is the `K`-algebra
  homomorphism `MvPolynomial (τ ⊕ σ) K →ₐ[K] MvPolynomial σ (Localization.Away h)` sending
  `X (Sum.inl i) ↦ C (algebraMap _ _ (X i))` and `X (Sum.inr a) ↦ X a + C (θ a)`.
- **Smooth-slice and localized-shear invariance**: whenever `MvPolynomial.eval y₀ h ≠ 0`,
  `u : (Localization.Away h)ˣ`, and
  `localizedShearAlgHom h θ F = C (u : _) * map (algebraMap K _) f`,
  setting `x₀ := Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ (θ a))`, we prove
  `localBernsteinSatoIdeal K (τ ⊕ σ) F x₀ = localBernsteinSatoIdeal K σ f s₀` and
  `localBernsteinSatoPolynomial K (τ ⊕ σ) F x₀ = localBernsteinSatoPolynomial K σ f s₀`,
  together with the product specialization `F = rename Sum.inl h * rename Sum.inr f` (`θ = 0`).

## Main declarations

- `WeylAlgebra.evalAway`, `WeylAlgebra.evalAway_def`, `WeylAlgebra.evalAway_algebraMap`.
- `WeylAlgebra.localizedShearAlgHom`, `WeylAlgebra.localizedShearAlgHom_def`,
  `WeylAlgebra.localizedShearAlgHom_X_inl`, `WeylAlgebra.localizedShearAlgHom_X_inr`,
  `WeylAlgebra.eval_evalAway_localizedShearAlgHom`.
- `WeylAlgebra.localBernsteinSatoIdeal_localizedShear`,
  `WeylAlgebra.localBernsteinSatoPolynomial_localizedShear`,
  `WeylAlgebra.localBernsteinSatoIdeal_mul_smooth`,
  `WeylAlgebra.localBernsteinSatoPolynomial_mul_smooth`,
  `WeylAlgebra.exists_nontrivial_localBernsteinSato_localizedShear_witness`.
-/

public section

open scoped Polynomial

namespace WeylAlgebra

section LocalizedShearDefs

/-- Pointwise evaluation `Localization.Away h →ₐ[K] K` lifting `MvPolynomial.eval y₀` when
`MvPolynomial.eval y₀ h ≠ 0`. -/
noncomputable def evalAway {K τ : Type*} [Field K] {h : MvPolynomial τ K} (y₀ : τ → K)
    (hy₀ : MvPolynomial.eval y₀ h ≠ 0) : Localization.Away h →ₐ[K] K :=
  IsLocalization.Away.liftAlgHom h (f := MvPolynomial.aeval y₀)
    (isUnit_iff_ne_zero.mpr (by simpa [MvPolynomial.aeval_def] using hy₀))

/-- Definitional expansion of `WeylAlgebra.evalAway`. -/
theorem evalAway_def {K τ : Type*} [Field K] {h : MvPolynomial τ K} (y₀ : τ → K)
    (hy₀ : MvPolynomial.eval y₀ h ≠ 0) :
    evalAway y₀ hy₀ = IsLocalization.Away.liftAlgHom h (f := MvPolynomial.aeval y₀)
      (isUnit_iff_ne_zero.mpr (by simpa [MvPolynomial.aeval_def] using hy₀)) := by rfl

/-- Evaluation of `evalAway y₀ hy₀` on a polynomial `p : MvPolynomial τ K`. -/
@[simp, grind =] theorem evalAway_algebraMap {K τ : Type*} [Field K] {h : MvPolynomial τ K}
    (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0) (p : MvPolynomial τ K) :
    evalAway y₀ hy₀ (algebraMap (MvPolynomial τ K) (Localization.Away h) p) =
      MvPolynomial.eval y₀ p := by
  have hu : IsUnit ((MvPolynomial.aeval y₀).toRingHom h) :=
    isUnit_iff_ne_zero.mpr (by simpa [MvPolynomial.aeval_def] using hy₀)
  change IsLocalization.Away.lift h (g := (MvPolynomial.aeval y₀).toRingHom) hu
    (algebraMap _ _ p) = MvPolynomial.eval y₀ p
  rw [IsLocalization.Away.lift_eq]; exact MvPolynomial.aeval_def y₀ p

/-- Localized triangular shear `K`-algebra homomorphism
`K[Y_τ, X_σ] →ₐ[K] (K[Y_τ]_h)[X_σ]` sending `Y_i ↦ Y_i` and `X_a ↦ X_a + θ_a`. -/
noncomputable def localizedShearAlgHom {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → Localization.Away h) :
    MvPolynomial (τ ⊕ σ) K →ₐ[K] MvPolynomial σ (Localization.Away h) :=
  MvPolynomial.aeval (Sum.elim
    (fun i ↦ MvPolynomial.C
      (algebraMap (MvPolynomial τ K) (Localization.Away h) (MvPolynomial.X i)))
    (fun a ↦ MvPolynomial.X a + MvPolynomial.C (θ a)))

/-- Definitional expansion of `WeylAlgebra.localizedShearAlgHom`. -/
theorem localizedShearAlgHom_def {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → Localization.Away h) :
    localizedShearAlgHom h θ = MvPolynomial.aeval (Sum.elim
      (fun i ↦ MvPolynomial.C
        (algebraMap (MvPolynomial τ K) (Localization.Away h) (MvPolynomial.X i)))
      (fun a ↦ MvPolynomial.X a + MvPolynomial.C (θ a))) := by rfl

/-- Action of `localizedShearAlgHom h θ` on a base variable `Sum.inl i`. -/
@[simp, grind =] theorem localizedShearAlgHom_X_inl {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) (θ : σ → Localization.Away h) (i : τ) :
    localizedShearAlgHom h θ (MvPolynomial.X (Sum.inl i)) =
      MvPolynomial.C (algebraMap (MvPolynomial τ K) (Localization.Away h) (MvPolynomial.X i)) :=
  MvPolynomial.aeval_X _ (Sum.inl i)

/-- Action of `localizedShearAlgHom h θ` on a fiber variable `Sum.inr a`. -/
@[simp, grind =] theorem localizedShearAlgHom_X_inr {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) (θ : σ → Localization.Away h) (a : σ) :
    localizedShearAlgHom h θ (MvPolynomial.X (Sum.inr a)) =
      MvPolynomial.X a + MvPolynomial.C (θ a) :=
  MvPolynomial.aeval_X _ (Sum.inr a)

/-- Specialization of `localizedShearAlgHom h θ p` at `y₀` followed by evaluation at `s₀` equals
evaluating `p` at `(y₀, s₀ + evalAway y₀ hy₀ ∘ θ)`. -/
@[grind =] theorem eval_evalAway_localizedShearAlgHom {K τ σ : Type*} [Field K]
    {h : MvPolynomial τ K} (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0)
    (θ : σ → Localization.Away h) (s₀ : σ → K) (p : MvPolynomial (τ ⊕ σ) K) :
    MvPolynomial.eval s₀ (MvPolynomial.map (evalAway y₀ hy₀).toRingHom
      (localizedShearAlgHom h θ p)) =
      MvPolynomial.eval (Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ (θ a))) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K (Localization.Away h), MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      MvPolynomial.eval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p v ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih]
    rcases v with i | a
    · rw [localizedShearAlgHom_X_inl, MvPolynomial.map_C, MvPolynomial.eval_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalAway_algebraMap, MvPolynomial.eval_X,
        MvPolynomial.eval_X, Sum.elim_inl]
    · rw [localizedShearAlgHom_X_inr, map_add, MvPolynomial.map_X, MvPolynomial.map_C, map_add,
        MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]; rfl

end LocalizedShearDefs

section LocalizedShearProof

private abbrev ShearLoc (K τ : Type*) [CommRing K] (h : MvPolynomial τ K) := Localization.Away h

private noncomputable abbrev shearTargetPoly {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (f : MvPolynomial σ K) : MvPolynomial σ (ShearLoc K τ h)[X] :=
  MvPolynomial.map Polynomial.C (MvPolynomial.map (algebraMap K (ShearLoc K τ h)) f)

local macro "ShearPoly " K:term:arg τ:term:arg σ:term:arg h:term:arg : term =>
  `(MvPolynomial $σ (ShearLoc $K $τ $h)[X])
local macro "ShearAway " K:term:arg τ:term:arg σ:term:arg h:term:arg f:term:arg : term =>
  `(Localization.Away (shearTargetPoly (K := $K) (τ := $τ) (σ := $σ) $h $f))
local macro "ShearTwisted " K:term:arg τ:term:arg σ:term:arg h:term:arg f:term:arg : term =>
  `(TwistedLoc (ShearLoc $K $τ $h)[X] $σ Polynomial.X
    (shearTargetPoly (K := $K) (τ := $τ) (σ := $σ) $h $f))

private lemma shearAway_algMap_eq {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (f : MvPolynomial σ K) (r : (ShearLoc K τ h)[X]) :
    algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f) r =
      algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f) (MvPolynomial.C r) := by
  rw [IsScalarTower.algebraMap_apply (ShearLoc K τ h)[X] (ShearPoly K τ σ h),
    MvPolynomial.algebraMap_eq]

private lemma localizedShearAlgHom_rename_inl {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (q : MvPolynomial τ K) :
    localizedShearAlgHom h θ (MvPolynomial.rename Sum.inl q) =
      MvPolynomial.C (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K (ShearLoc K τ h), MvPolynomial.algebraMap_eq]; congr 1
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X _ _ ih =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, ih, localizedShearAlgHom_X_inl, map_mul, map_mul]

private lemma localizedShearAlgHom_injective {K τ σ : Type*} [Field K]
    {h : MvPolynomial τ K} (hh : h ≠ 0) (θ : σ → ShearLoc K τ h) :
    Function.Injective (localizedShearAlgHom h θ) := by
  let unshift : MvPolynomial σ (ShearLoc K τ h) →ₐ[ShearLoc K τ h] _ :=
    MvPolynomial.aeval (fun a ↦ MvPolynomial.X a - MvPolynomial.C (θ a))
  let compHom := (unshift.restrictScalars K).comp (localizedShearAlgHom h θ)
  let swapSum : MvPolynomial (τ ⊕ σ) K ≃ₐ[K] MvPolynomial σ (MvPolynomial τ K) :=
    (MvPolynomial.renameEquiv K (Equiv.sumComm τ σ)).trans (MvPolynomial.sumAlgEquiv K σ τ)
  have hcomp : compHom = (MvPolynomial.mapAlgHom
      (IsScalarTower.toAlgHom K (MvPolynomial τ K) (ShearLoc K τ h))).comp swapSum.toAlgHom := by
    apply MvPolynomial.algHom_ext; rintro (i | a)
    · rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, localizedShearAlgHom_X_inl,
        AlgHom.comp_apply]
      have hs : swapSum.toAlgHom (MvPolynomial.X (Sum.inl i)) =
          MvPolynomial.C (MvPolynomial.X i) := by
        change swapSum _ = _; simp [swapSum, MvPolynomial.sumAlgEquiv_X_inr]
      rw [hs, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]; simp [unshift]
    · rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, localizedShearAlgHom_X_inr,
        AlgHom.comp_apply]
      have hs : swapSum.toAlgHom (MvPolynomial.X (Sum.inr a)) = MvPolynomial.X a := by
        change swapSum _ = _; simp [swapSum, MvPolynomial.sumAlgEquiv_X_inl]
      rw [hs, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]; simp [unshift]
  have hmap_inj : Function.Injective (MvPolynomial.mapAlgHom
      (IsScalarTower.toAlgHom K (MvPolynomial τ K) (ShearLoc K τ h)) :
      MvPolynomial σ (MvPolynomial τ K) → MvPolynomial σ (ShearLoc K τ h)) :=
    MvPolynomial.map_injective _ (IsLocalization.injective (ShearLoc K τ h)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hh)))
  exact Function.Injective.of_comp (f := unshift) (g := localizedShearAlgHom h θ)
    (show Function.Injective compHom by rw [hcomp]; exact hmap_inj.comp swapSum.injective)

private noncomputable def polyToLocPolyRingHom {K τ : Type*} [CommRing K] (h : MvPolynomial τ K) :
    K[X] →+* (ShearLoc K τ h)[X] := Polynomial.mapRingHom (algebraMap K (ShearLoc K τ h))

private noncomputable def evalAwayPolyRingHom {K τ : Type*} [Field K] {h : MvPolynomial τ K}
    (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0) : (ShearLoc K τ h)[X] →+* K[X] :=
  Polynomial.mapRingHom (evalAway y₀ hy₀).toRingHom

private lemma evalAway_algebraMap_K {K τ : Type*} [Field K] {h : MvPolynomial τ K}
    (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0) (c : K) :
    evalAway y₀ hy₀ (algebraMap K (ShearLoc K τ h) c) = c := by
  have hc := (evalAway y₀ hy₀).commutes c; rwa [Algebra.algebraMap_self, RingHom.id_apply] at hc

private lemma evalAwayPolyRingHom_C {K τ : Type*} [Field K] {h : MvPolynomial τ K}
    (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0) (r : ShearLoc K τ h) :
    evalAwayPolyRingHom y₀ hy₀ (Polynomial.C r) = Polynomial.C (evalAway y₀ hy₀ r) := by
  simp [evalAwayPolyRingHom]

private lemma evalAwayPolyRingHom_comp_polyToLoc {K τ : Type*} [Field K] {h : MvPolynomial τ K}
    (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0) :
    (evalAwayPolyRingHom y₀ hy₀).comp (polyToLocPolyRingHom h) = RingHom.id K[X] := by
  refine Polynomial.ringHom_ext (fun c ↦ ?_) (by simp [evalAwayPolyRingHom, polyToLocPolyRingHom])
  rw [RingHom.comp_apply, polyToLocPolyRingHom, Polynomial.coe_mapRingHom, Polynomial.map_C,
    evalAwayPolyRingHom_C, evalAway_algebraMap_K, RingHom.id_apply]

private lemma evalAwayPolyRingHom_X {K τ : Type*} [Field K] {h : MvPolynomial τ K}
    (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0) :
    evalAwayPolyRingHom y₀ hy₀ Polynomial.X = Polynomial.X := by simp [evalAwayPolyRingHom]

private noncomputable def locShearPolyHom {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) : MvPolynomial (τ ⊕ σ) K[X] →+* ShearPoly K τ σ h :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (polyToLocPolyRingHom h)) (Sum.elim
    (fun i ↦ MvPolynomial.C (Polynomial.C
      (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (MvPolynomial.X i))))
    (fun a ↦ MvPolynomial.X a + MvPolynomial.C (Polynomial.C (θ a))))

private lemma locShearPolyHom_C_poly {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (b : K[X]) :
    locShearPolyHom h θ (MvPolynomial.C b) = MvPolynomial.C (polyToLocPolyRingHom h b) :=
  MvPolynomial.eval₂Hom_C _ _ b

private lemma locShearPolyHom_X_inl {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (i : τ) :
    locShearPolyHom h θ (MvPolynomial.X (Sum.inl i)) =
      MvPolynomial.C (Polynomial.C
        (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (MvPolynomial.X i))) :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)

private lemma locShearPolyHom_X_inr {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (a : σ) :
    locShearPolyHom h θ (MvPolynomial.X (Sum.inr a)) =
      MvPolynomial.X a + MvPolynomial.C (Polynomial.C (θ a)) :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inr a)

private lemma locShearPolyHom_map_C {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (p : MvPolynomial (τ ⊕ σ) K) :
    locShearPolyHom h θ (MvPolynomial.map Polynomial.C p) =
      MvPolynomial.map Polynomial.C (localizedShearAlgHom h θ p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : localizedShearAlgHom h θ (MvPolynomial.C c) =
        MvPolynomial.C (algebraMap K (ShearLoc K τ h) c) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K (ShearLoc K τ h), MvPolynomial.algebraMap_eq]
    rw [MvPolynomial.map_C, locShearPolyHom_C_poly, polyToLocPolyRingHom,
      Polynomial.coe_mapRingHom, Polynomial.map_C, hc, MvPolynomial.map_C]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p v ih =>
    rw [map_mul, MvPolynomial.map_X, map_mul, ih, map_mul, map_mul]
    rcases v with i | a
    · rw [locShearPolyHom_X_inl, localizedShearAlgHom_X_inl, MvPolynomial.map_C]
    · rw [locShearPolyHom_X_inr, localizedShearAlgHom_X_inr, map_add, MvPolynomial.map_X,
        MvPolynomial.map_C]

private lemma locShearPolyHom_rename_inl_map_C {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (q : MvPolynomial τ K) :
    locShearPolyHom h θ (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inl q)) =
      MvPolynomial.C (Polynomial.C (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) q)) := by
  rw [locShearPolyHom_map_C, localizedShearAlgHom_rename_inl, MvPolynomial.map_C]

private lemma locShearPolyHom_injective {K τ σ : Type*} [Field K]
    {h : MvPolynomial τ K} (hh : h ≠ 0) (θ : σ → ShearLoc K τ h) :
    Function.Injective (locShearPolyHom h θ) := by
  let unshift : ShearPoly K τ σ h →+* ShearPoly K τ σ h :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun a ↦ MvPolynomial.X a - MvPolynomial.C (Polynomial.C (θ a)))
  let baseHom : MvPolynomial τ K[X] →+* (ShearLoc K τ h)[X] :=
    MvPolynomial.eval₂Hom (polyToLocPolyRingHom h)
      (fun i ↦ Polynomial.C (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (MvPolynomial.X i)))
  have hbase_inj : Function.Injective baseHom := by
    let toPoly : MvPolynomial τ K[X] →+* (MvPolynomial τ K)[X] :=
      MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
        (fun i ↦ Polynomial.C (MvPolynomial.X i))
    have hbase_eq : baseHom =
        (Polynomial.mapRingHom (algebraMap (MvPolynomial τ K) (ShearLoc K τ h))).comp toPoly := by
      refine MvPolynomial.ringHom_ext (fun b ↦ ?_) (fun i ↦ by simp [baseHom, toPoly])
      rw [RingHom.comp_apply,
        show baseHom (MvPolynomial.C b) = _ from MvPolynomial.eval₂Hom_C _ _ b,
        show toPoly (MvPolynomial.C b) = _ from MvPolynomial.eval₂Hom_C _ _ b,
        Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom, Polynomial.map_map,
        polyToLocPolyRingHom, Polynomial.coe_mapRingHom]; congr 1
    let back : (MvPolynomial τ K)[X] →+* MvPolynomial τ K[X] :=
      Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)
    have hleft : back.comp toPoly = RingHom.id _ := by
      refine MvPolynomial.ringHom_ext (fun b ↦ ?_) (fun i ↦ by simp [toPoly, back])
      induction b using Polynomial.induction_on' with
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | monomial n c =>
        rw [RingHom.comp_apply, RingHom.id_apply,
          show toPoly (MvPolynomial.C _) = _ from MvPolynomial.eval₂Hom_C _ _ _,
          Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_monomial, MvPolynomial.map_C, ← MvPolynomial.C_pow,
          ← MvPolynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hbase_eq]
    exact (Polynomial.map_injective _ (IsLocalization.injective (ShearLoc K τ h)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hh)))).comp
      (Function.LeftInverse.injective (RingHom.congr_fun hleft))
  let swapSum : MvPolynomial (τ ⊕ σ) K[X] ≃ₐ[K[X]] MvPolynomial σ (MvPolynomial τ K[X]) :=
    (MvPolynomial.renameEquiv K[X] (Equiv.sumComm τ σ)).trans (MvPolynomial.sumAlgEquiv K[X] σ τ)
  have hcomp : unshift.comp (locShearPolyHom h θ) =
      (MvPolynomial.map baseHom).comp swapSum.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b; rw [RingHom.comp_apply, locShearPolyHom_C_poly, RingHom.comp_apply]
      have hs : swapSum.toRingHom (MvPolynomial.C b) = MvPolynomial.C (MvPolynomial.C b) := by
        change swapSum (algebraMap K[X] _ b) = _; rw [AlgEquiv.commutes]; rfl
      rw [hs, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    · rintro (i | a)
      · rw [RingHom.comp_apply, locShearPolyHom_X_inl, RingHom.comp_apply]
        have hs : swapSum.toRingHom (MvPolynomial.X (Sum.inl i)) =
            MvPolynomial.C (MvPolynomial.X i) := by
          change swapSum _ = _; simp [swapSum, MvPolynomial.sumAlgEquiv_X_inr]
        rw [hs, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      · rw [RingHom.comp_apply, locShearPolyHom_X_inr, RingHom.comp_apply]
        have hs : swapSum.toRingHom (MvPolynomial.X (Sum.inr a)) = MvPolynomial.X a := by
          change swapSum _ = _; simp [swapSum, MvPolynomial.sumAlgEquiv_X_inl]
        rw [hs, MvPolynomial.map_X]; simp [unshift]
  have hcomp_inj : Function.Injective (unshift.comp (locShearPolyHom h θ)) := by
    rw [hcomp]; exact (MvPolynomial.map_injective baseHom hbase_inj).comp swapSum.injective
  exact Function.Injective.of_comp (f := unshift) (g := locShearPolyHom h θ) hcomp_inj

private noncomputable def locShearAwayHom {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ) {f : MvPolynomial σ K}
    {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f) :
    Localization.Away (MvPolynomial.map Polynomial.C F) →+* ShearAway K τ σ h f :=
  IsLocalization.Away.lift (MvPolynomial.map Polynomial.C F)
    (g := (algebraMap (ShearPoly K τ σ h) _).comp (locShearPolyHom h θ)) <| by
      change IsUnit (algebraMap (ShearPoly K τ σ h) _ (locShearPolyHom h θ _))
      rw [locShearPolyHom_map_C, hF, map_mul, MvPolynomial.map_C, map_mul]
      exact (((u.isUnit.map Polynomial.C).map MvPolynomial.C).map _).mul
        (IsLocalization.Away.algebraMap_isUnit _)

private lemma locShearAwayHom_algebraMap {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ) {f : MvPolynomial σ K}
    {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    (p : MvPolynomial (τ ⊕ σ) K[X]) :
    locShearAwayHom h θ u hF (algebraMap _ _ p) = algebraMap _ _ (locShearPolyHom h θ p) :=
  IsLocalization.Away.lift_eq _ _ p

private lemma locShearAwayHom_FP {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ) {f : MvPolynomial σ K}
    {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f) :
    locShearAwayHom h θ u hF (algebraMap (MvPolynomial (τ ⊕ σ) K[X]) _
        (MvPolynomial.map Polynomial.C F)) =
      algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
        (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h))) *
        algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f) (shearTargetPoly h f) := by
  rw [locShearAwayHom_algebraMap, locShearPolyHom_map_C, hF, map_mul, MvPolynomial.map_C, map_mul]

private lemma locShearAwayHom_X_scalar {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ) {f : MvPolynomial σ K}
    {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f) :
    locShearAwayHom h θ u hF
        (algebraMap K[X] (Localization.Away (MvPolynomial.map Polynomial.C F)) Polynomial.X) =
      algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f) Polynomial.X := by
  rw [IsScalarTower.algebraMap_apply K[X] (MvPolynomial (τ ⊕ σ) K[X]), MvPolynomial.algebraMap_eq,
    locShearAwayHom_algebraMap, locShearPolyHom_C_poly, polyToLocPolyRingHom,
    Polynomial.coe_mapRingHom, Polynomial.map_X, shearAway_algMap_eq]

private lemma locShearAwayHom_injective {K τ σ : Type*} [Field K] {h : MvPolynomial τ K}
    (hh : h ≠ 0) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} (hf : f ≠ 0) {F : MvPolynomial (τ ⊕ σ) K}
    (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f) :
    Function.Injective (locShearAwayHom h θ u hF) := by
  let FP := MvPolynomial.map Polynomial.C F
  have hfP_ne : shearTargetPoly h f ≠ 0 := fun h0 ↦ by
    have hfR0 : MvPolynomial.map (algebraMap K (ShearLoc K τ h)) f = 0 :=
      MvPolynomial.map_injective Polynomial.C Polynomial.C_injective (h0.trans (map_zero _).symm)
    have hKR_inj : Function.Injective (algebraMap K (ShearLoc K τ h)) := by
      rw [IsScalarTower.algebraMap_eq K (MvPolynomial τ K) (ShearLoc K τ h)]
      exact (IsLocalization.injective (ShearLoc K τ h)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hh))).comp
        (MvPolynomial.C_injective τ K)
    exact hf (MvPolynomial.map_injective _ hKR_inj (hfR0.trans (map_zero _).symm))
  have _ : IsDomain (ShearLoc K τ h) := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hh))
  have hcomp_inj : Function.Injective
      ((algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)).comp (locShearPolyHom h θ)) :=
    RingHom.coe_comp _ _ ▸ (IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hfP_ne))).comp
      (locShearPolyHom_injective hh θ)
  intro x y hxy
  obtain ⟨⟨p, s⟩, hpx⟩ := IsLocalization.surj (Submonoid.powers FP) x
  obtain ⟨⟨q, t⟩, hqy⟩ := IsLocalization.surj (Submonoid.powers FP) y
  have hp1 : locShearAwayHom h θ u hF x * locShearAwayHom h θ u hF (algebraMap _ _ s.1) =
      locShearAwayHom h θ u hF (algebraMap _ _ p) := by
    rw [← map_mul]; exact congrArg (locShearAwayHom h θ u hF) hpx
  have hq2 : locShearAwayHom h θ u hF y * locShearAwayHom h θ u hF (algebraMap _ _ t.1) =
      locShearAwayHom h θ u hF (algebraMap _ _ q) := by
    rw [← map_mul]; exact congrArg (locShearAwayHom h θ u hF) hqy
  have hmul : locShearAwayHom h θ u hF (algebraMap _ _ (t.1 * p)) =
      locShearAwayHom h θ u hF (algebraMap _ _ (s.1 * q)) := by
    rw [map_mul, map_mul, map_mul, map_mul, ← hp1, ← hq2, hxy]; ring
  rw [locShearAwayHom_algebraMap, locShearAwayHom_algebraMap] at hmul
  have hpq : t.1 * p = s.1 * q := hcomp_inj hmul
  apply (IsLocalization.map_units (Localization.Away FP) (s * t)).mul_right_inj.mp
  change algebraMap _ _ (s.1 * t.1) * x = algebraMap _ _ (s.1 * t.1) * y
  have hpx' : x * algebraMap _ _ s.1 = algebraMap _ _ p := hpx
  have hqy' : y * algebraMap _ _ t.1 = algebraMap _ _ q := hqy
  calc algebraMap _ _ (s.1 * t.1) * x
      = algebraMap _ _ t.1 * (x * algebraMap _ _ s.1) := by rw [map_mul]; ring
    _ = algebraMap _ _ s.1 * (y * algebraMap _ _ t.1) := by rw [hpx', ← map_mul, hpq, map_mul, hqy']
    _ = algebraMap _ _ (s.1 * t.1) * y := by rw [map_mul]; ring

private noncomputable def polyCoeffDeriv {K τ : Type*} [CommRing K] (h : MvPolynomial τ K) (i : τ) :
    Derivation K (ShearLoc K τ h)[X] (ShearLoc K τ h)[X] :=
  PolynomialModule.equivPolynomialSelf.compDer (locPderiv K h i).mapCoeffs

private lemma polyCoeffDeriv_coeff {K τ : Type*} [CommRing K] (h : MvPolynomial τ K) (i : τ)
    (a : (ShearLoc K τ h)[X]) (n : ℕ) :
    (polyCoeffDeriv h i a).coeff n = locPderiv K h i (a.coeff n) := rfl

private lemma polyCoeffDeriv_C {K τ : Type*} [CommRing K] (h : MvPolynomial τ K) (i : τ)
    (r : ShearLoc K τ h) :
    polyCoeffDeriv h i (Polynomial.C r) = Polynomial.C (locPderiv K h i r) := by
  ext n; rw [polyCoeffDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]; split_ifs <;> simp

private lemma polyCoeffDeriv_X {K τ : Type*} [CommRing K] (h : MvPolynomial τ K) (i : τ) :
    polyCoeffDeriv h i (Polynomial.X : (ShearLoc K τ h)[X]) = 0 := by
  ext n; rw [polyCoeffDeriv_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]; split_ifs <;> simp

private lemma polyCoeffDeriv_polyToLoc {K τ : Type*} [CommRing K] (h : MvPolynomial τ K) (i : τ)
    (b : K[X]) : polyCoeffDeriv h i (polyToLocPolyRingHom h b) = 0 := by
  ext n; rw [polyCoeffDeriv_coeff, polyToLocPolyRingHom, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, (locPderiv K h i).map_algebraMap, Polynomial.coeff_zero]

private noncomputable def mvPolyCoeffDerivLin {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) : ShearPoly K τ σ h →ₗ[K] ShearPoly K τ σ h :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv (ShearLoc K τ h)[X]).restrictScalars K
  e.symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap (polyCoeffDeriv h i).toLinearMap).comp e.toLinearMap)

private lemma mvPolyCoeffDerivLin_coeff {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (A : ShearPoly K τ σ h) (m : σ →₀ ℕ) :
    (mvPolyCoeffDerivLin h i A).coeff m = polyCoeffDeriv h i (A.coeff m) := rfl

private noncomputable def mvPolyCoeffDeriv {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) : Derivation K (ShearPoly K τ σ h) (ShearPoly K τ σ h) where
  toLinearMap := mvPolyCoeffDerivLin h i
  map_one_eq_zero' := by
    classical
    apply MvPolynomial.ext; intro m
    rw [mvPolyCoeffDerivLin_coeff, MvPolynomial.coeff_one]; split_ifs <;> simp
  leibniz' P Q := by
    classical
    apply MvPolynomial.ext; intro m
    have hadd : (P • mvPolyCoeffDerivLin h i Q + Q • mvPolyCoeffDerivLin h i P).coeff m =
        (P * mvPolyCoeffDerivLin h i Q).coeff m + (mvPolyCoeffDerivLin h i P * Q).coeff m := by
      rw [smul_eq_mul, smul_eq_mul, mul_comm Q]; rfl
    rw [mvPolyCoeffDerivLin_coeff, hadd, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun xy _ ↦ by
      rw [mvPolyCoeffDerivLin_coeff, mvPolyCoeffDerivLin_coeff, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, mul_comm (Q.coeff xy.2)]

private lemma mvPolyCoeffDeriv_coeff {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K) (i : τ)
    (A : ShearPoly K τ σ h) (m : σ →₀ ℕ) :
    (mvPolyCoeffDeriv h i A).coeff m = polyCoeffDeriv h i (A.coeff m) := rfl

private lemma mvPolyCoeffDeriv_C {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K) (i : τ)
    (c : (ShearLoc K τ h)[X]) :
    mvPolyCoeffDeriv (σ := σ) h i (MvPolynomial.C c) = MvPolynomial.C (polyCoeffDeriv h i c) := by
  classical
  apply MvPolynomial.ext; intro m
  rw [mvPolyCoeffDeriv_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]; split_ifs <;> simp

private lemma mvPolyCoeffDeriv_X {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K) (i : τ)
    (a : σ) : mvPolyCoeffDeriv h i (MvPolynomial.X a : ShearPoly K τ σ h) = 0 := by
  classical
  apply MvPolynomial.ext; intro m
  rw [mvPolyCoeffDeriv_coeff, MvPolynomial.coeff_X]; split_ifs <;> simp

private lemma mvPolyCoeffDeriv_map_C_map {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (f : MvPolynomial σ K) : mvPolyCoeffDeriv h i (shearTargetPoly h f) = 0 := by
  dsimp only [shearTargetPoly]; induction f using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.map_C, MvPolynomial.map_C, mvPolyCoeffDeriv_C, polyCoeffDeriv_C,
      (locPderiv K h i).map_algebraMap c, map_zero, map_zero]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂, add_zero]
  | mul_X p a ih => rw [map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
      Derivation.leibniz, mvPolyCoeffDeriv_X, ih, smul_zero, smul_zero, add_zero]

private lemma mvPolyCoeffDeriv_comm_pderiv {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (a : σ) (p : ShearPoly K τ σ h) :
    mvPolyCoeffDeriv h i (MvPolynomial.pderiv a p) =
      MvPolynomial.pderiv a (mvPolyCoeffDeriv h i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.pderiv_C, map_zero, mvPolyCoeffDeriv_C, MvPolynomial.pderiv_C]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p b ih =>
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mvPolyCoeffDeriv_X, mul_zero, zero_add, map_add, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mvPolyCoeffDeriv_X, ih,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; rw [MvPolynomial.pderiv_X_self, Derivation.map_one_eq_zero]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hab), map_zero]; ring

private lemma locShearPolyHom_chain_inl {K τ σ : Type*} [CommRing K] [Fintype σ]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (i : τ) (p : MvPolynomial (τ ⊕ σ) K[X]) :
    locShearPolyHom h θ (MvPolynomial.pderiv (Sum.inl i) p) =
      mvPolyCoeffDeriv h i (locShearPolyHom h θ p) -
        ∑ a : σ, MvPolynomial.C (Polynomial.C (locPderiv K h i (θ a))) *
          MvPolynomial.pderiv a (locShearPolyHom h θ p) := by
  classical induction p using MvPolynomial.induction_on with
  | C b => rw [MvPolynomial.pderiv_C, map_zero, locShearPolyHom_C_poly, mvPolyCoeffDeriv_C,
      polyCoeffDeriv_polyToLoc]; simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p v ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    rcases v with j | b
    · rw [locShearPolyHom_X_inl, mvPolyCoeffDeriv_C, polyCoeffDeriv_C, locPderiv_algebraMap]
      have hpderiv_b : ∀ a : σ, MvPolynomial.pderiv a
          (locShearPolyHom h θ p * MvPolynomial.C (Polynomial.C
            (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (MvPolynomial.X j)))) =
          MvPolynomial.pderiv a (locShearPolyHom h θ p) * MvPolynomial.C (Polynomial.C
            (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (MvPolynomial.X j))) := fun a ↦ by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero,
          zero_add, mul_comm]
      simp_rw [hpderiv_b, ← mul_assoc, ← Finset.sum_mul]
      by_cases hij : i = j
      · subst hij; rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_one, map_one,
          map_one, map_one]; ring
      · rw [MvPolynomial.pderiv_X_of_ne (by intro h'; exact hij (Sum.inl.inj h').symm),
          MvPolynomial.pderiv_X_of_ne (Ne.symm hij), map_zero, map_zero, map_zero, map_zero]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (by simp), map_zero, mul_zero, zero_add,
        locShearPolyHom_X_inr, map_add, mvPolyCoeffDeriv_X, mvPolyCoeffDeriv_C, polyCoeffDeriv_C,
        zero_add]
      have hpderiv_b : ∀ a : σ, MvPolynomial.pderiv a
          (locShearPolyHom h θ p * (MvPolynomial.X b + MvPolynomial.C (Polynomial.C (θ b)))) =
          MvPolynomial.pderiv a (locShearPolyHom h θ p) *
            (MvPolynomial.X b + MvPolynomial.C (Polynomial.C (θ b))) +
            if a = b then locShearPolyHom h θ p else 0 := fun a ↦ by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, MvPolynomial.pderiv_C, add_zero]
        by_cases hab : a = b
        · subst hab; rw [MvPolynomial.pderiv_X_self, mul_one, ite_eq_left rfl]; ring
        · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hab), mul_zero, zero_add, ite_eq_right hab]; ring
      simp_rw [hpderiv_b, mul_add, Finset.sum_add_distrib]
      have hdiag : (∑ a : σ, MvPolynomial.C (Polynomial.C (locPderiv K h i (θ a))) *
          (if a = b then locShearPolyHom h θ p else 0)) =
          MvPolynomial.C (Polynomial.C (locPderiv K h i (θ b))) * locShearPolyHom h θ p := by
        rw [Finset.sum_eq_single b (fun a _ hab ↦ by rw [ite_eq_right hab, mul_zero])
          (fun hb ↦ absurd (Finset.mem_univ b) hb), ite_eq_left rfl]
      rw [hdiag]; simp_rw [← mul_assoc, ← Finset.sum_mul]; ring

private lemma locShearPolyHom_chain_inr {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (a : σ) (p : MvPolynomial (τ ⊕ σ) K[X]) :
    locShearPolyHom h θ (MvPolynomial.pderiv (Sum.inr a) p) =
      MvPolynomial.pderiv a (locShearPolyHom h θ p) := by
  induction p using MvPolynomial.induction_on with
  | C b => rw [MvPolynomial.pderiv_C, map_zero, locShearPolyHom_C_poly, MvPolynomial.pderiv_C]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p v ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    rcases v with j | b
    · rw [locShearPolyHom_X_inl, MvPolynomial.pderiv_X_of_ne (by simp), MvPolynomial.pderiv_C]; simp
    · rw [locShearPolyHom_X_inr, map_add, MvPolynomial.pderiv_C, add_zero]
      by_cases hab : a = b
      · subst hab; simp [MvPolynomial.pderiv_X_self]
      · rw [MvPolynomial.pderiv_X_of_ne (fun h' ↦ hab (Sum.inr.inj h').symm),
          MvPolynomial.pderiv_X_of_ne (Ne.symm hab)]; simp

private noncomputable def locCoeffDeriv {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (f : MvPolynomial σ K) : Derivation K (ShearAway K τ σ h f) (ShearAway K τ σ h f) :=
  ((Algebra.linearMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)).compDer
    (mvPolyCoeffDeriv h i)).extendOfIsLocalization (Submonoid.powers (shearTargetPoly h f))

private lemma locCoeffDeriv_algebraMap {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (f : MvPolynomial σ K) (p : ShearPoly K τ σ h) :
    locCoeffDeriv h i f (algebraMap (ShearPoly K τ σ h) _ p) =
      algebraMap (ShearPoly K τ σ h) _ (mvPolyCoeffDeriv h i p) := by simp [locCoeffDeriv]

private lemma locCoeffDeriv_comm_locPderiv {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (f : MvPolynomial σ K) (a : σ) (z : ShearAway K τ σ h f) :
    locCoeffDeriv h i f (locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a z) =
      locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a (locCoeffDeriv h i f z) := by
  let d1 : ShearAway K τ σ h f → ShearAway K τ σ h f := fun w ↦
    locCoeffDeriv h i f (locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a w) -
      locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a (locCoeffDeriv h i f w)
  exact sub_eq_zero.mp (congrFun
    (IsLocalization.eq_of_leibniz (Submonoid.powers (shearTargetPoly h f)) (δ₁ := d1) (δ₂ := 0)
      (fun x y ↦ by simp only [d1, Derivation.leibniz, map_add, smul_eq_mul]; ring)
      (fun _ _ ↦ by simp)
      (fun p ↦ by
        change locCoeffDeriv h i f (locPderiv _ _ a (algebraMap _ _ p)) -
          locPderiv _ _ a (locCoeffDeriv h i f (algebraMap _ _ p)) = 0
        rw [locPderiv_algebraMap, locCoeffDeriv_algebraMap, locCoeffDeriv_algebraMap,
          locPderiv_algebraMap, mvPolyCoeffDeriv_comm_pderiv, sub_self])) z)

private lemma locCoeffDeriv_logDeriv {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (f : MvPolynomial σ K) (a : σ) :
    locCoeffDeriv h i f (logDeriv (ShearLoc K τ h)[X] σ (shearTargetPoly h f) a) = 0 := by
  let sf : Submonoid.powers (shearTargetPoly h f) := ⟨_, Submonoid.mem_powers _⟩
  apply (IsLocalization.map_units (ShearAway K τ σ h f) sf).mul_right_inj.mp
  change algebraMap _ _ (shearTargetPoly h f) *
      locCoeffDeriv h i f (logDeriv _ σ (shearTargetPoly h f) a) =
    algebraMap _ _ (shearTargetPoly h f) * 0
  rw [mul_zero]
  have hder := congrArg (locCoeffDeriv h i f)
    (show algebraMap _ (ShearAway K τ σ h f) (shearTargetPoly h f) *
      logDeriv (ShearLoc K τ h)[X] σ (shearTargetPoly h f) a =
      algebraMap _ _ (MvPolynomial.pderiv a (shearTargetPoly h f)) by
        rw [logDeriv_def, IsLocalization.mk'_spec' _ _ sf])
  rwa [Derivation.leibniz, smul_eq_mul, smul_eq_mul, locCoeffDeriv_algebraMap,
    locCoeffDeriv_algebraMap, mvPolyCoeffDeriv_map_C_map, map_zero, mul_zero, add_zero,
    mvPolyCoeffDeriv_comm_pderiv, mvPolyCoeffDeriv_map_C_map, map_zero, map_zero] at hder

private noncomputable def twistedCoeffConn {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (u : (ShearLoc K τ h)ˣ) (f : MvPolynomial σ K) (v : ShearTwisted K τ σ h f) :
    ShearTwisted K τ σ h f :=
  ⟨locCoeffDeriv h i f v.val + algebraMap (ShearLoc K τ h)[X] _
    (Polynomial.X * Polynomial.C (((u⁻¹ : (ShearLoc K τ h)ˣ) : ShearLoc K τ h) *
      locPderiv K h i (u : ShearLoc K τ h))) * v.val⟩

private lemma val_twistedCoeffConn {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (u : (ShearLoc K τ h)ˣ) (f : MvPolynomial σ K) (v : ShearTwisted K τ σ h f) :
    (twistedCoeffConn h i u f v).val = locCoeffDeriv h i f v.val +
      algebraMap (ShearLoc K τ h)[X] _ (Polynomial.X * Polynomial.C
        (((u⁻¹ : (ShearLoc K τ h)ˣ) : ShearLoc K τ h) * locPderiv K h i (u : ShearLoc K τ h))) *
        v.val := rfl

private lemma twistedCoeffConn_add {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (u : (ShearLoc K τ h)ˣ) (f : MvPolynomial σ K) (v w) :
    twistedCoeffConn h i u f (v + w) =
      twistedCoeffConn h i u f v + twistedCoeffConn h i u f w := by
  ext; rw [TwistedLoc.val_add, val_twistedCoeffConn, val_twistedCoeffConn, val_twistedCoeffConn,
    TwistedLoc.val_add, map_add]; ring

private lemma twistedCoeffConn_comm_halg {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (u : (ShearLoc K τ h)ˣ) (f : MvPolynomial σ K) (r : (ShearLoc K τ h)[X])
    (v : ShearTwisted K τ σ h f) :
    twistedCoeffConn h i u f
        (algebraMap (ShearLoc K τ h)[X] (WeylAlgebra (ShearLoc K τ h)[X] σ) r • v) =
      algebraMap (ShearLoc K τ h)[X] (WeylAlgebra (ShearLoc K τ h)[X] σ) r •
          twistedCoeffConn h i u f v +
        algebraMap (ShearLoc K τ h)[X] (WeylAlgebra (ShearLoc K τ h)[X] σ)
          (polyCoeffDeriv h i r) • v := by
  ext; rw [TwistedLoc.val_add, val_twistedCoeffConn, ← weyl_scalar_smul_eq r,
    ← weyl_scalar_smul_eq r, ← weyl_scalar_smul_eq (polyCoeffDeriv h i r),
    TwistedLoc.val_smul, TwistedLoc.val_smul, TwistedLoc.val_smul, val_twistedCoeffConn,
    Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  have hdr : locCoeffDeriv h i f (algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f) r) =
      algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f) (polyCoeffDeriv h i r) := by
    rw [shearAway_algMap_eq, locCoeffDeriv_algebraMap, mvPolyCoeffDeriv_C, ← shearAway_algMap_eq]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdr]; ring

private lemma twistedCoeffConn_comm_D {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (u : (ShearLoc K τ h)ˣ) (f : MvPolynomial σ K) (a : σ) (v : ShearTwisted K τ σ h f) :
    twistedCoeffConn h i u f (D (ShearLoc K τ h)[X] a • v) =
      D (ShearLoc K τ h)[X] a • twistedCoeffConn h i u f v := by
  let α : (ShearLoc K τ h)[X] := Polynomial.X * Polynomial.C
    (((u⁻¹ : (ShearLoc K τ h)ˣ) : ShearLoc K τ h) * locPderiv K h i (u : ShearLoc K τ h))
  have hdα : locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a
      (algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f) α) = 0 := by
    rw [shearAway_algMap_eq, locPderiv_algebraMap, MvPolynomial.pderiv_C, map_zero]
  have hdX : locCoeffDeriv h i f
      (algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f) Polynomial.X) = 0 := by
    rw [shearAway_algMap_eq, locCoeffDeriv_algebraMap, mvPolyCoeffDeriv_C, polyCoeffDeriv_X,
      map_zero, map_zero]
  ext; rw [val_twistedCoeffConn, val_D_smul_twistedLoc, val_D_smul_twistedLoc, val_twistedCoeffConn]
  change locCoeffDeriv h i f (locPderiv _ _ a v.val + Polynomial.X • (logDeriv _ σ _ a * v.val)) +
      algebraMap (ShearLoc K τ h)[X] _ α *
        (locPderiv _ _ a v.val + Polynomial.X • (logDeriv _ σ _ a * v.val)) =
    locPderiv _ _ a (locCoeffDeriv h i f v.val + algebraMap (ShearLoc K τ h)[X] _ α * v.val) +
      Polynomial.X • (logDeriv _ σ _ a *
        (locCoeffDeriv h i f v.val + algebraMap (ShearLoc K τ h)[X] _ α * v.val))
  rw [map_add, locCoeffDeriv_comm_locPderiv, Algebra.smul_def Polynomial.X,
    Algebra.smul_def Polynomial.X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hdX, locCoeffDeriv_logDeriv, map_add,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdα]; ring

private lemma twistedCoeffConn_preserves_cyclic {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (i : τ) (u : (ShearLoc K τ h)ˣ) (f : MvPolynomial σ K) (Q : WeylAlgebra (ShearLoc K τ h)[X] σ) :
    ∃ Q' : WeylAlgebra (ShearLoc K τ h)[X] σ,
      twistedCoeffConn h i u f (Q • ⟨algebraMap _ _ (shearTargetPoly h f)⟩) =
        Q' • ⟨algebraMap _ _ (shearTargetPoly h f)⟩ := by
  let gen : ShearTwisted K τ σ h f := ⟨algebraMap _ _ (shearTargetPoly h f)⟩
  let α : (ShearLoc K τ h)[X] := Polynomial.X * Polynomial.C
    (((u⁻¹ : (ShearLoc K τ h)ˣ) : ShearLoc K τ h) * locPderiv K h i (u : ShearLoc K τ h))
  have hgen : twistedCoeffConn h i u f gen =
      algebraMap (ShearLoc K τ h)[X] (WeylAlgebra (ShearLoc K τ h)[X] σ) α • gen := by
    ext; rw [val_twistedCoeffConn, ← weyl_scalar_smul_eq, TwistedLoc.val_smul, Algebra.smul_def,
      show gen.val = algebraMap _ _ (shearTargetPoly h f) from rfl, locCoeffDeriv_algebraMap,
      mvPolyCoeffDeriv_map_C_map, map_zero, zero_add]
  have hcomm : ∀ W : WeylAlgebra (ShearLoc K τ h)[X] σ, ∃ W' : WeylAlgebra (ShearLoc K τ h)[X] σ,
      ∀ v : ShearTwisted K τ σ h f,
        twistedCoeffConn h i u f (W • v) = W • twistedCoeffConn h i u f v + W' • v := fun W ↦ by
    induction W using induction_on with
    | halg r => exact ⟨_, twistedCoeffConn_comm_halg h i u f r⟩
    | hX a =>
      refine ⟨0, fun v ↦ ?_⟩; rw [zero_smul, add_zero]; ext
      rw [val_twistedCoeffConn, val_X_smul_twistedLoc, val_X_smul_twistedLoc, val_twistedCoeffConn,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, locCoeffDeriv_algebraMap,
        mvPolyCoeffDeriv_X, map_zero, mul_zero, add_zero]; ring
    | hD a =>
      exact ⟨0, fun v ↦ by rw [zero_smul, add_zero]; exact twistedCoeffConn_comm_D h i u f a v⟩
    | hadd W₁ W₂ ih₁ ih₂ =>
      obtain ⟨W₁', h₁⟩ := ih₁; obtain ⟨W₂', h₂⟩ := ih₂
      exact ⟨W₁' + W₂', fun v ↦ by
        rw [add_smul, twistedCoeffConn_add, h₁, h₂, add_smul, add_smul]; abel⟩
    | hmul W₁ W₂ ih₁ ih₂ =>
      obtain ⟨W₁', h₁⟩ := ih₁; obtain ⟨W₂', h₂⟩ := ih₂
      exact ⟨W₁ * W₂' + W₁' * W₂, fun v ↦ by
        rw [mul_smul, h₁, h₂, smul_add, add_smul, mul_smul, mul_smul, mul_smul]; abel⟩
  obtain ⟨Q', hQ'⟩ := hcomm Q
  exact ⟨Q * algebraMap (ShearLoc K τ h)[X] _ α + Q', by rw [hQ' gen, hgen, add_smul, mul_smul]⟩

private lemma locShearAwayHom_logDeriv_inr {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ) {f : MvPolynomial σ K}
    {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f) (a : σ) :
    locShearAwayHom h θ u hF (logDeriv K[X] (τ ⊕ σ) (MvPolynomial.map Polynomial.C F) (Sum.inr a)) =
      logDeriv (ShearLoc K τ h)[X] σ (shearTargetPoly h f) a := by
  let FP := MvPolynomial.map Polynomial.C F
  let sFP : Submonoid.powers FP := ⟨FP, Submonoid.mem_powers FP⟩
  let sfP : Submonoid.powers (shearTargetPoly h f) := ⟨_, Submonoid.mem_powers _⟩
  apply ((((u.isUnit.map Polynomial.C).map MvPolynomial.C).map
    (algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f))).mul
    (IsLocalization.map_units (ShearAway K τ σ h f) sfP)).mul_right_inj.mp
  have hFP_img := locShearAwayHom_FP h θ u hF
  change (algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
      (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h))) *
      algebraMap _ (ShearAway K τ σ h f) (shearTargetPoly h f)) * _ =
    (algebraMap _ (ShearAway K τ σ h f) (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h))) *
      algebraMap _ (ShearAway K τ σ h f) (shearTargetPoly h f)) * _
  rw [← hFP_img, ← map_mul, logDeriv_def, IsLocalization.mk'_spec' _ _ sFP,
    locShearAwayHom_algebraMap, locShearPolyHom_chain_inr, locShearPolyHom_map_C, hF,
    map_mul, MvPolynomial.map_C]
  change algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
      (MvPolynomial.pderiv a
        (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h)) * shearTargetPoly h f)) = _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
    map_mul, hFP_img, mul_assoc, logDeriv_def, IsLocalization.mk'_spec' _ _ sfP]

private lemma locShearAwayHom_twisted_D_inr {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K)
    (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ) {f : MvPolynomial σ K}
    {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    (a : σ) (v : TwistedLoc K[X] (τ ⊕ σ) Polynomial.X (MvPolynomial.map Polynomial.C F)) :
    (⟨locShearAwayHom h θ u hF ((D K[X] (Sum.inr a : τ ⊕ σ)) • v).val⟩ :
      ShearTwisted K τ σ h f) = D (ShearLoc K τ h)[X] a • ⟨locShearAwayHom h θ u hF v.val⟩ := by
  let FP := MvPolynomial.map Polynomial.C F
  let ψ := locShearAwayHom h θ u hF
  have hψ_der : ∀ z : Localization.Away FP, ψ (locPderiv K[X] FP (Sum.inr a) z) =
      locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a (ψ z) := fun z ↦ by
    let _ : MulAction (Localization.Away FP) (ShearAway K τ σ h f) :=
      MulAction.compHom _ ψ.toMonoidHom
    exact congrFun (IsLocalization.eq_of_leibniz (Submonoid.powers FP)
      (δ₁ := fun w ↦ ψ (locPderiv K[X] FP (Sum.inr a) w))
      (δ₂ := fun w ↦ locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a (ψ w))
      (fun _ _ ↦ by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
      (fun _ _ ↦ by rw [map_mul, Derivation.leibniz]; rfl)
      (fun p ↦ by
        change ψ (locPderiv K[X] FP (Sum.inr a) (algebraMap _ _ p)) =
          locPderiv _ _ a (ψ (algebraMap _ _ p))
        rw [locPderiv_algebraMap, locShearAwayHom_algebraMap, locShearAwayHom_algebraMap,
          locPderiv_algebraMap, locShearPolyHom_chain_inr])) z
  ext; rw [val_D_smul_twistedLoc, val_D_smul_twistedLoc]
  change ψ (locPderiv K[X] FP (Sum.inr a) v.val +
      Polynomial.X • (logDeriv K[X] (τ ⊕ σ) FP (Sum.inr a) * v.val)) =
    locPderiv _ (shearTargetPoly h f) a (ψ v.val) +
      Polynomial.X • (logDeriv _ σ (shearTargetPoly h f) a * ψ v.val)
  rw [map_add, hψ_der, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
    locShearAwayHom_logDeriv_inr h θ u hF a, locShearAwayHom_X_scalar h θ u hF]

private lemma locShearAwayHom_logDeriv_inl {K τ σ : Type*} [CommRing K] [Fintype σ]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f) (i : τ) :
    locShearAwayHom h θ u hF (logDeriv K[X] (τ ⊕ σ) (MvPolynomial.map Polynomial.C F) (Sum.inl i)) =
      algebraMap (ShearLoc K τ h)[X] _
          (Polynomial.C (((u⁻¹ : (ShearLoc K τ h)ˣ) : ShearLoc K τ h) *
            locPderiv K h i (u : ShearLoc K τ h))) -
        ∑ a : σ, algebraMap (ShearLoc K τ h)[X] _ (Polynomial.C (locPderiv K h i (θ a))) *
          logDeriv (ShearLoc K τ h)[X] σ (shearTargetPoly h f) a := by
  let FP := MvPolynomial.map Polynomial.C F
  let sFP : Submonoid.powers FP := ⟨FP, Submonoid.mem_powers FP⟩
  let sfP : Submonoid.powers (shearTargetPoly h f) := ⟨_, Submonoid.mem_powers _⟩
  apply ((((u.isUnit.map Polynomial.C).map MvPolynomial.C).map
    (algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f))).mul
    (IsLocalization.map_units (ShearAway K τ σ h f) sfP)).mul_right_inj.mp
  have hFP_img := locShearAwayHom_FP h θ u hF
  change (algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
      (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h))) *
      algebraMap _ (ShearAway K τ σ h f) (shearTargetPoly h f)) * _ =
    (algebraMap _ (ShearAway K τ σ h f) (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h))) *
      algebraMap _ (ShearAway K τ σ h f) (shearTargetPoly h f)) * _
  rw [← hFP_img, ← map_mul, logDeriv_def, IsLocalization.mk'_spec' _ _ sFP,
    locShearAwayHom_algebraMap, locShearPolyHom_chain_inl, locShearPolyHom_map_C, hF,
    map_mul, MvPolynomial.map_C]
  change algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
      (mvPolyCoeffDeriv h i (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h)) *
        shearTargetPoly h f) -
      ∑ a : σ, MvPolynomial.C (Polynomial.C (locPderiv K h i (θ a))) *
        MvPolynomial.pderiv a (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h)) *
          shearTargetPoly h f)) = _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mvPolyCoeffDeriv_C, polyCoeffDeriv_C,
    mvPolyCoeffDeriv_map_C_map, mul_zero, zero_add, map_sub, map_mul, map_sum]
  have hsum_eq : (∑ a : σ, algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
      (MvPolynomial.C (Polynomial.C (locPderiv K h i (θ a))) *
        MvPolynomial.pderiv a (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h)) *
          shearTargetPoly h f))) =
      (algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
        (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h))) *
        algebraMap _ (ShearAway K τ σ h f) (shearTargetPoly h f)) *
        ∑ a : σ, algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f)
          (Polynomial.C (locPderiv K h i (θ a))) *
            logDeriv (ShearLoc K τ h)[X] σ (shearTargetPoly h f) a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
      map_mul, map_mul, shearAway_algMap_eq]
    have hspec : algebraMap _ (ShearAway K τ σ h f) (shearTargetPoly h f) *
        logDeriv (ShearLoc K τ h)[X] σ (shearTargetPoly h f) a =
        algebraMap _ _ (MvPolynomial.pderiv a (shearTargetPoly h f)) := by
      rw [logDeriv_def, IsLocalization.mk'_spec' _ _ sfP]
    rw [← hspec]; ring
  rw [hsum_eq, hFP_img, mul_sub]; congr 1; rw [shearAway_algMap_eq]
  have hu_inv : algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
      (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h))) *
      algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
        (MvPolynomial.C (Polynomial.C (((u⁻¹ : (ShearLoc K τ h)ˣ) : ShearLoc K τ h) *
          locPderiv K h i (u : ShearLoc K τ h)))) =
      algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
        (MvPolynomial.C (Polynomial.C (locPderiv K h i (u : ShearLoc K τ h)))) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  rw [← hu_inv]; ring

private lemma locShearAwayHom_pderiv_inl {K τ σ : Type*} [CommRing K] [Fintype σ]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    (i : τ) (z : Localization.Away (MvPolynomial.map Polynomial.C F)) :
    locShearAwayHom h θ u hF (locPderiv K[X] (MvPolynomial.map Polynomial.C F) (Sum.inl i) z) =
      locCoeffDeriv h i f (locShearAwayHom h θ u hF z) -
        ∑ a : σ, algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f)
          (Polynomial.C (locPderiv K h i (θ a))) *
            locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a (locShearAwayHom h θ u hF z) := by
  let FP := MvPolynomial.map Polynomial.C F; let ψ := locShearAwayHom h θ u hF
  let δ : ShearAway K τ σ h f → ShearAway K τ σ h f := fun w ↦
    locCoeffDeriv h i f w - ∑ a : σ, algebraMap (ShearLoc K τ h)[X] _
      (Polynomial.C (locPderiv K h i (θ a))) *
        locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a w
  have hδ_leib : ∀ x y, δ (x * y) = x * δ y + y * δ x := fun x y ↦ by
    simp only [δ, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ a : σ, algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f)
        (Polynomial.C (locPderiv K h i (θ a))) *
          (x * locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a y)) =
        ∑ a : σ, x * (algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f)
          (Polynomial.C (locPderiv K h i (θ a))) *
            locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a y) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ a : σ, algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f)
        (Polynomial.C (locPderiv K h i (θ a))) *
          (y * locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a x)) =
        ∑ a : σ, y * (algebraMap (ShearLoc K τ h)[X] (ShearAway K τ σ h f)
          (Polynomial.C (locPderiv K h i (θ a))) *
            locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a x) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  let _ : MulAction (Localization.Away FP) (ShearAway K τ σ h f) :=
    MulAction.compHom _ ψ.toMonoidHom
  exact congrFun (IsLocalization.eq_of_leibniz (Submonoid.powers FP)
    (δ₁ := fun w ↦ ψ (locPderiv K[X] FP (Sum.inl i) w)) (δ₂ := fun w ↦ δ (ψ w))
    (fun _ _ ↦ by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun x y ↦ by rw [map_mul, hδ_leib]; rfl)
    (fun p ↦ by
      change ψ (locPderiv K[X] FP (Sum.inl i) (algebraMap _ _ p)) = δ (ψ (algebraMap _ _ p))
      dsimp only [δ]
      rw [locPderiv_algebraMap, locShearAwayHom_algebraMap, locShearAwayHom_algebraMap,
        locShearPolyHom_chain_inl, locCoeffDeriv_algebraMap, map_sub, map_sum]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ by
        rw [map_mul, locPderiv_algebraMap, shearAway_algMap_eq])) z

private lemma locShearAwayHom_twisted_D_inl {K τ σ : Type*} [CommRing K] [Fintype σ]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    (i : τ) (v : TwistedLoc K[X] (τ ⊕ σ) Polynomial.X (MvPolynomial.map Polynomial.C F)) :
    (⟨locShearAwayHom h θ u hF ((D K[X] (Sum.inl i : τ ⊕ σ)) • v).val⟩ : ShearTwisted K τ σ h f) =
      twistedCoeffConn h i u f ⟨locShearAwayHom h θ u hF v.val⟩ -
        ∑ a : σ, (algebraMap (ShearLoc K τ h)[X] (WeylAlgebra (ShearLoc K τ h)[X] σ)
          (Polynomial.C (locPderiv K h i (θ a))) * D (ShearLoc K τ h)[X] a) •
            ⟨locShearAwayHom h θ u hF v.val⟩ := by
  let FP := MvPolynomial.map Polynomial.C F; ext
  have hval_sum : ∀ (t : Finset σ) (g : σ → ShearTwisted K τ σ h f),
      (∑ a ∈ t, g a).val = ∑ a ∈ t, (g a).val := fun t g ↦ by
    induction t using Finset.cons_induction <;> simp [*]
  rw [TwistedLoc.val_sub, hval_sum, val_twistedCoeffConn, val_D_smul_twistedLoc]
  have hsum : (∑ a : σ, ((algebraMap (ShearLoc K τ h)[X] (WeylAlgebra (ShearLoc K τ h)[X] σ)
      (Polynomial.C (locPderiv K h i (θ a))) * D (ShearLoc K τ h)[X] a) •
      (⟨locShearAwayHom h θ u hF v.val⟩ : ShearTwisted K τ σ h f)).val) =
      ∑ a : σ, (algebraMap (ShearLoc K τ h)[X] _ (Polynomial.C (locPderiv K h i (θ a))) *
        locPderiv (ShearLoc K τ h)[X] (shearTargetPoly h f) a (locShearAwayHom h θ u hF v.val) +
      algebraMap (ShearLoc K τ h)[X] _ Polynomial.X *
        (algebraMap (ShearLoc K τ h)[X] _ (Polynomial.C (locPderiv K h i (θ a))) *
          logDeriv (ShearLoc K τ h)[X] σ (shearTargetPoly h f) a *
            locShearAwayHom h θ u hF v.val)) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [mul_smul, ← weyl_scalar_smul_eq, TwistedLoc.val_smul, val_D_smul_twistedLoc,
        Algebra.smul_def, Algebra.smul_def]; ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change locShearAwayHom h θ u hF (locPderiv K[X] FP (Sum.inl i) v.val +
      Polynomial.X • (logDeriv K[X] (τ ⊕ σ) FP (Sum.inl i) * v.val)) = _
  rw [map_add, locShearAwayHom_pderiv_inl h θ u hF i v.val, Algebra.smul_def, map_mul, map_mul,
    locShearAwayHom_X_scalar h θ u hF, locShearAwayHom_logDeriv_inl h θ u hF i, sub_mul, mul_sub]
  simp only [map_mul]; ring

private lemma locShearAwayHom_preserves_cyclic {K τ σ : Type*} [CommRing K] [Finite σ]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    (P : WeylAlgebra K[X] (τ ⊕ σ)) :
    ∃ Q : WeylAlgebra (ShearLoc K τ h)[X] σ,
      (⟨locShearAwayHom h θ u hF (P • (⟨algebraMap _ _ (MvPolynomial.map Polynomial.C F)⟩ :
        TwistedLoc K[X] (τ ⊕ σ) Polynomial.X (MvPolynomial.map Polynomial.C F))).val⟩ :
        ShearTwisted K τ σ h f) = Q • ⟨algebraMap _ _ (shearTargetPoly h f)⟩ := by
  let _ : Fintype σ := Fintype.ofFinite σ; let FP := MvPolynomial.map Polynomial.C F
  let genF : TwistedLoc K[X] (τ ⊕ σ) Polynomial.X FP := ⟨algebraMap _ _ FP⟩
  let genf : ShearTwisted K τ σ h f := ⟨algebraMap _ _ (shearTargetPoly h f)⟩
  suffices hstep : ∀ (P : WeylAlgebra K[X] (τ ⊕ σ)) (v : TwistedLoc K[X] (τ ⊕ σ) Polynomial.X FP),
      (∃ Q : WeylAlgebra (ShearLoc K τ h)[X] σ,
        (⟨locShearAwayHom h θ u hF v.val⟩ : ShearTwisted K τ σ h f) = Q • genf) →
      ∃ Q' : WeylAlgebra (ShearLoc K τ h)[X] σ,
        (⟨locShearAwayHom h θ u hF (P • v).val⟩ : ShearTwisted K τ σ h f) = Q' • genf by
    refine hstep P genF
      ⟨algebraMap (ShearLoc K τ h)[X] (WeylAlgebra (ShearLoc K τ h)[X] σ)
        (Polynomial.C (u : ShearLoc K τ h)), ?_⟩
    ext; rw [locShearAwayHom_FP, ← weyl_scalar_smul_eq, TwistedLoc.val_smul, Algebra.smul_def,
      shearAway_algMap_eq]
  intro P; induction P using induction_on with
  | halg b =>
    rintro v ⟨Q, hQ⟩; refine ⟨algebraMap (ShearLoc K τ h)[X] _ (polyToLocPolyRingHom h b) * Q, ?_⟩
    rw [mul_smul, ← hQ]; ext
    rw [← weyl_scalar_smul_eq, ← weyl_scalar_smul_eq, TwistedLoc.val_smul, TwistedLoc.val_smul,
      Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply K[X] (MvPolynomial (τ ⊕ σ) K[X]) (Localization.Away FP),
      MvPolynomial.algebraMap_eq, locShearAwayHom_algebraMap, locShearPolyHom_C_poly,
      shearAway_algMap_eq]
  | hX j =>
    rintro v ⟨Q, hQ⟩; rcases j with i | a
    · refine ⟨algebraMap (ShearLoc K τ h)[X] _
        (Polynomial.C (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (MvPolynomial.X i))) * Q, ?_⟩
      rw [mul_smul, ← hQ]; ext
      rw [val_X_smul_twistedLoc, map_mul, locShearAwayHom_algebraMap, locShearPolyHom_X_inl,
        ← weyl_scalar_smul_eq, TwistedLoc.val_smul, Algebra.smul_def, shearAway_algMap_eq]
    · refine ⟨(X (ShearLoc K τ h)[X] a +
        algebraMap (ShearLoc K τ h)[X] _ (Polynomial.C (θ a))) * Q, ?_⟩
      rw [mul_smul, ← hQ, add_smul]; ext
      rw [TwistedLoc.val_add, val_X_smul_twistedLoc, val_X_smul_twistedLoc, map_mul,
        locShearAwayHom_algebraMap, locShearPolyHom_X_inr, map_add, add_mul, ← weyl_scalar_smul_eq,
        TwistedLoc.val_smul, Algebra.smul_def, shearAway_algMap_eq]
  | hD j =>
    rintro v ⟨Q, hQ⟩; rcases j with i | a
    · rw [locShearAwayHom_twisted_D_inl h θ u hF i v, hQ]
      obtain ⟨Q₁, hQ₁⟩ := twistedCoeffConn_preserves_cyclic h i u f Q
      refine ⟨Q₁ - ∑ a : σ, (algebraMap (ShearLoc K τ h)[X] _
        (Polynomial.C (locPderiv K h i (θ a))) * D (ShearLoc K τ h)[X] a) * Q, ?_⟩
      rw [sub_smul, hQ₁, Finset.sum_smul]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ (mul_smul _ _ _).symm
    · refine ⟨D (ShearLoc K τ h)[X] a * Q, ?_⟩
      rw [locShearAwayHom_twisted_D_inr h θ u hF a v, hQ, mul_smul]
  | hadd P₁ P₂ ih₁ ih₂ =>
    rintro v hv; obtain ⟨Q₁, hQ₁⟩ := ih₁ v hv; obtain ⟨Q₂, hQ₂⟩ := ih₂ v hv
    refine ⟨Q₁ + Q₂, ?_⟩; rw [add_smul, add_smul, ← hQ₁, ← hQ₂]; ext; exact map_add _ _ _
  | hmul P₁ P₂ ih₁ ih₂ => rintro v hv; rw [mul_smul]; exact ih₁ (P₂ • v) (ih₂ v hv)

private lemma twistedLoc_mapScalars_algebraMap {S S' σ : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') (s : S) (f p : MvPolynomial σ S) :
    TwistedLoc.mapScalars φ (s := s) (f := f) ⟨algebraMap (MvPolynomial σ S) _ p⟩ =
      ⟨algebraMap (MvPolynomial σ S') _ (MvPolynomial.map φ p)⟩ := by
  ext; rw [TwistedLoc.val_mapScalars]; exact IsLocalization.map_eq _ p

private lemma localBernsteinSatoIdeal_localizedShear_le {K τ σ : Type*} [Field K] [Finite σ]
    {h : MvPolynomial τ K} (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0)
    (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {s₀ : σ → K} {F : MvPolynomial (τ ⊕ σ) K}
    (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f) :
    localBernsteinSatoIdeal K (τ ⊕ σ) F
        (Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ (θ a))) ≤
      localBernsteinSatoIdeal K σ f s₀ := by
  intro b hb; rcases mem_localBernsteinSatoIdeal_poly_iff.mp hb with ⟨G, hG, P₀, hP₀⟩
  obtain ⟨Q, hQ⟩ := locShearAwayHom_preserves_cyclic h θ u hF P₀
  have hQ_eq : Q • (⟨algebraMap _ _ (shearTargetPoly h f)⟩ : ShearTwisted K τ σ h f) =
      polyToLocPolyRingHom h b •
        ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C (localizedShearAlgHom h θ G))⟩ := by
    rw [← hQ, hP₀]; ext
    rw [TwistedLoc.val_smul, TwistedLoc.val_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply K[X] (MvPolynomial (τ ⊕ σ) K[X]), MvPolynomial.algebraMap_eq,
      locShearAwayHom_algebraMap, locShearAwayHom_algebraMap, locShearPolyHom_C_poly,
      locShearPolyHom_map_C, shearAway_algMap_eq]
  let evP : (ShearLoc K τ h)[X] →+* K[X] := evalAwayPolyRingHom y₀ hy₀
  have hmap_fP : MvPolynomial.map evP (shearTargetPoly h f) = MvPolynomial.map Polynomial.C f := by
    dsimp only [shearTargetPoly]; rw [MvPolynomial.map_map, MvPolynomial.map_map]
    refine congrArg (fun φ ↦ MvPolynomial.map φ f) ?_
    ext c n; change (evP (Polynomial.C (algebraMap K _ c))).coeff n = (Polynomial.C c).coeff n
    rw [evalAwayPolyRingHom_C, evalAway_algebraMap_K]
  let g : MvPolynomial σ K :=
    MvPolynomial.map (evalAway y₀ hy₀).toRingHom (localizedShearAlgHom h θ G)
  have hmap_G : MvPolynomial.map evP (MvPolynomial.map Polynomial.C (localizedShearAlgHom h θ G)) =
      MvPolynomial.map Polynomial.C g := by
    rw [show g = _ from rfl, MvPolynomial.map_map, MvPolynomial.map_map]
    refine congrArg (fun φ ↦ MvPolynomial.map φ (localizedShearAlgHom h θ G)) ?_
    ext r; simp [evP, evalAwayPolyRingHom]
  have hg_ne : MvPolynomial.eval s₀ g ≠ 0 := by
    rwa [eval_evalAway_localizedShearAlgHom y₀ hy₀ θ s₀ G]
  let φ : ShearTwisted K τ σ h f →+
      TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f) :=
    (TwistedLoc.congr (evalAwayPolyRingHom_X y₀ hy₀) hmap_fP).toAddMonoidHom.comp
      (TwistedLoc.mapScalars evP)
  have hφ_eq := congrArg φ hQ_eq
  have hφ_lhs : φ (Q • ⟨algebraMap _ _ (shearTargetPoly h f)⟩) =
      mapScalars evP Q • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f)⟩ := by
    change TwistedLoc.congr _ _ (TwistedLoc.mapScalars evP (Q • _)) = _
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
      twistedLoc_mapScalars_algebraMap, TwistedLoc.congr_algebraMap]; congr 3
  have hφ_rhs : φ (polyToLocPolyRingHom h b •
      ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C (localizedShearAlgHom h θ G))⟩) =
      b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g)⟩ := by
    rw [weyl_scalar_smul_eq]; change TwistedLoc.congr _ _ (TwistedLoc.mapScalars evP _) = _
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul, mapScalars_algebraMap,
      show evP (polyToLocPolyRingHom h b) = b from
        RingHom.congr_fun (evalAwayPolyRingHom_comp_polyToLoc y₀ hy₀) b,
      ← weyl_scalar_smul_eq, twistedLoc_mapScalars_algebraMap, hmap_G, TwistedLoc.congr_algebraMap]
  rw [hφ_lhs, hφ_rhs] at hφ_eq
  exact mem_localBernsteinSatoIdeal_poly_iff.mpr ⟨g, hg_ne, mapScalars evP Q, hφ_eq⟩

private lemma exists_clear_denom_away {K τ : Type*} [CommRing K] {h : MvPolynomial τ K}
    (r : ShearLoc K τ h) : ∃ (k : ℕ) (p : MvPolynomial τ K),
      algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ k) * r =
        algebraMap (MvPolynomial τ K) (ShearLoc K τ h) p := by
  obtain ⟨⟨p, ⟨_, k, rfl⟩⟩, hspec⟩ := IsLocalization.surj (Submonoid.powers h) r
  exact ⟨k, p, by simpa [mul_comm] using hspec⟩

private lemma exists_common_clear_denom_away {K τ σ : Type*} [CommRing K] [Finite σ]
    {h : MvPolynomial τ K} (θ : σ → ShearLoc K τ h) :
    ∃ (K₀ : ℕ) (p : σ → MvPolynomial τ K), ∀ a : σ,
      algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ K₀) * θ a =
        algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (p a) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  choose ks ps hps using fun a ↦ exists_clear_denom_away (θ a)
  let K₀ : ℕ := Finset.univ.sup ks
  refine ⟨K₀, fun a ↦ h ^ (K₀ - ks a) * ps a, fun a ↦ ?_⟩
  have hle : ks a ≤ K₀ := Finset.le_sup (Finset.mem_univ a)
  have hpow : h ^ K₀ = h ^ (K₀ - ks a) * h ^ ks a := by rw [← pow_add]; congr 1; omega
  rw [hpow, map_mul, mul_assoc, hps a, ← map_mul]

private lemma exists_poly_pullback_shear {K τ σ : Type*} [CommRing K]
    {h : MvPolynomial τ K} {θ : σ → ShearLoc K τ h} {K₀ : ℕ} {p : σ → MvPolynomial τ K}
    (hp : ∀ a : σ, algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ K₀) * θ a =
      algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (p a)) (g : MvPolynomial σ K) :
    ∃ (M : ℕ) (G : MvPolynomial (τ ⊕ σ) K), localizedShearAlgHom h θ G =
      MvPolynomial.C (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ M)) *
        MvPolynomial.map (algebraMap K (ShearLoc K τ h)) g := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, MvPolynomial.C c, ?_⟩
    rw [pow_zero, map_one, map_one, one_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K (ShearLoc K τ h), MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C]
  | add g₁ g₂ ih₁ ih₂ =>
    obtain ⟨M₁, G₁, hG₁⟩ := ih₁; obtain ⟨M₂, G₂, hG₂⟩ := ih₂
    refine ⟨M₁ + M₂, MvPolynomial.rename Sum.inl (h ^ M₂) * G₁ +
      MvPolynomial.rename Sum.inl (h ^ M₁) * G₂, ?_⟩
    rw [map_add, map_mul, map_mul, localizedShearAlgHom_rename_inl, localizedShearAlgHom_rename_inl,
      hG₁, hG₂, map_add, mul_add]
    have hpow : ∀ a b : ℕ, (MvPolynomial.C (algebraMap _ (ShearLoc K τ h) (h ^ a)) :
        MvPolynomial σ (ShearLoc K τ h)) * MvPolynomial.C (algebraMap _ _ (h ^ b)) =
        MvPolynomial.C (algebraMap _ _ (h ^ (a + b))) :=
      fun _ _ ↦ by rw [← map_mul, ← map_mul, ← pow_add]
    rw [← mul_assoc, hpow M₂ M₁, add_comm M₂ M₁, ← mul_assoc, hpow M₁ M₂]
  | mul_X g a ih =>
    obtain ⟨M, G, hG⟩ := ih
    refine ⟨M + K₀, G * (MvPolynomial.rename Sum.inl (h ^ K₀) * MvPolynomial.X (Sum.inr a) -
      MvPolynomial.rename Sum.inl (p a)), ?_⟩
    rw [map_mul, map_sub, map_mul, hG, localizedShearAlgHom_rename_inl, localizedShearAlgHom_X_inr,
      localizedShearAlgHom_rename_inl, map_mul, MvPolynomial.map_X, mul_add, ← map_mul, hp a,
      add_sub_cancel_right, pow_add, map_mul, map_mul]; ring

private noncomputable def hPowWeyl {K τ : Type*} (σ : Type*) [CommRing K]
    (h : MvPolynomial τ K) (k : ℕ) : WeylAlgebra (ShearLoc K τ h)[X] σ :=
  algebraMap (ShearLoc K τ h)[X] _ (Polynomial.C (algebraMap _ (ShearLoc K τ h) (h ^ k)))

private lemma hPowWeyl_zero {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K) :
    hPowWeyl σ h 0 = 1 := by simp [hPowWeyl]

private lemma hPowWeyl_mul {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K) (m n : ℕ) :
    hPowWeyl σ h m * hPowWeyl σ h n = hPowWeyl σ h (m + n) := by
  simp only [hPowWeyl, ← map_mul, ← pow_add]

private lemma hPowWeyl_comm {K τ σ : Type*} [CommRing K] (h : MvPolynomial τ K) (k : ℕ)
    (Q : WeylAlgebra (ShearLoc K τ h)[X] σ) :
    hPowWeyl σ h k * Q = Q * hPowWeyl σ h k := Algebra.commutes _ Q

private noncomputable def baseMulWeyl {K τ : Type*} (σ : Type*) [CommRing K]
    (q : MvPolynomial τ K) : WeylAlgebra K[X] (τ ⊕ σ) :=
  ofMvPolynomialX K[X] (τ ⊕ σ) (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inl q))

private lemma locShearAwayHom_baseMulWeyl_pow {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    (k : ℕ) (v : TwistedLoc K[X] (τ ⊕ σ) Polynomial.X (MvPolynomial.map Polynomial.C F)) :
    (⟨locShearAwayHom h θ u hF (baseMulWeyl σ (h ^ k) • v).val⟩ : ShearTwisted K τ σ h f) =
      hPowWeyl σ h k • ⟨locShearAwayHom h θ u hF v.val⟩ := by
  ext; rw [baseMulWeyl, val_ofMvPolynomialX_smul_twistedLoc, map_mul, locShearAwayHom_algebraMap,
    locShearPolyHom_rename_inl_map_C, hPowWeyl, ← weyl_scalar_smul_eq, TwistedLoc.val_smul,
    Algebra.smul_def, shearAway_algMap_eq]

private lemma locShearAwayHom_weyl_lift_X {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    {K₀ : ℕ} {p : σ → MvPolynomial τ K}
    (hp : ∀ a : σ, algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ K₀) * θ a =
      algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (p a))
    (a : σ) (v : TwistedLoc K[X] (τ ⊕ σ) Polynomial.X (MvPolynomial.map Polynomial.C F)) :
    (⟨locShearAwayHom h θ u hF
      ((baseMulWeyl σ (h ^ K₀) * X K[X] (Sum.inr a) - baseMulWeyl σ (p a)) • v).val⟩ :
      ShearTwisted K τ σ h f) =
      (hPowWeyl σ h K₀ * X (ShearLoc K τ h)[X] a) • ⟨locShearAwayHom h θ u hF v.val⟩ := by
  let cH := algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
    (MvPolynomial.C (Polynomial.C (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ K₀))))
  let cTh := algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
    (MvPolynomial.C (Polynomial.C (θ a)))
  let cP := algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f)
    (MvPolynomial.C (Polynomial.C (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (p a))))
  let xA := algebraMap (ShearPoly K τ σ h) (ShearAway K τ σ h f) (MvPolynomial.X a)
  have hpa : cH * cTh = cP := by
    dsimp only [cH, cTh, cP]; rw [← map_mul, ← map_mul, ← map_mul, hp a]
  rw [sub_smul, mul_smul]; ext
  rw [TwistedLoc.val_sub, map_sub, baseMulWeyl, baseMulWeyl,
    val_ofMvPolynomialX_smul_twistedLoc, val_ofMvPolynomialX_smul_twistedLoc,
    val_X_smul_twistedLoc, map_mul, map_mul, map_mul,
    locShearAwayHom_algebraMap, locShearAwayHom_algebraMap, locShearAwayHom_algebraMap,
    locShearPolyHom_rename_inl_map_C, locShearPolyHom_rename_inl_map_C, locShearPolyHom_X_inr,
    mul_smul, hPowWeyl, ← weyl_scalar_smul_eq, TwistedLoc.val_smul, val_X_smul_twistedLoc,
    Algebra.smul_def, shearAway_algMap_eq, map_add]
  change cH * ((xA + cTh) * locShearAwayHom h θ u hF v.val) - cP * locShearAwayHom h θ u hF v.val =
    cH * (xA * locShearAwayHom h θ u hF v.val)
  rw [show cH * ((xA + cTh) * locShearAwayHom h θ u hF v.val) -
      cP * locShearAwayHom h θ u hF v.val =
      (cH * xA + cH * cTh - cP) * locShearAwayHom h θ u hF v.val by ring,
    hpa, add_sub_cancel_right, mul_assoc]

private lemma exists_weyl_lift_shear {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    {K₀ : ℕ} {p : σ → MvPolynomial τ K}
    (hp : ∀ a : σ, algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ K₀) * θ a =
      algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (p a)) (P : WeylAlgebra K[X] σ) :
    ∃ (N : ℕ) (Plift : WeylAlgebra K[X] (τ ⊕ σ)),
      ∀ v : TwistedLoc K[X] (τ ⊕ σ) Polynomial.X (MvPolynomial.map Polynomial.C F),
        (⟨locShearAwayHom h θ u hF (Plift • v).val⟩ : ShearTwisted K τ σ h f) =
          (hPowWeyl σ h N * mapScalars (polyToLocPolyRingHom h) P) •
            ⟨locShearAwayHom h θ u hF v.val⟩ := by
  induction P using induction_on with
  | halg b =>
    refine ⟨0, algebraMap K[X] (WeylAlgebra K[X] (τ ⊕ σ)) b, fun v ↦ ?_⟩
    rw [hPowWeyl_zero, one_mul, mapScalars_algebraMap]; ext
    rw [← weyl_scalar_smul_eq, ← weyl_scalar_smul_eq, TwistedLoc.val_smul, TwistedLoc.val_smul,
      Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply K[X] (MvPolynomial (τ ⊕ σ) K[X]), MvPolynomial.algebraMap_eq,
      locShearAwayHom_algebraMap, locShearPolyHom_C_poly, shearAway_algMap_eq]
  | hX a =>
    refine ⟨K₀, baseMulWeyl σ (h ^ K₀) * X K[X] (Sum.inr a) - baseMulWeyl σ (p a), fun v ↦ ?_⟩
    rw [mapScalars_X]; exact locShearAwayHom_weyl_lift_X h θ u hF hp a v
  | hD a =>
    refine ⟨0, D K[X] (Sum.inr a), fun v ↦ ?_⟩
    rw [hPowWeyl_zero, one_mul, mapScalars_D]; exact locShearAwayHom_twisted_D_inr h θ u hF a v
  | hadd P₁ P₂ ih₁ ih₂ =>
    obtain ⟨N₁, Q₁, hQ₁⟩ := ih₁; obtain ⟨N₂, Q₂, hQ₂⟩ := ih₂
    refine ⟨N₁ + N₂, baseMulWeyl σ (h ^ N₂) * Q₁ + baseMulWeyl σ (h ^ N₁) * Q₂, fun v ↦ ?_⟩
    have h1 : (⟨locShearAwayHom h θ u hF
        ((baseMulWeyl σ (h ^ N₂) * Q₁ + baseMulWeyl σ (h ^ N₁) * Q₂) • v).val⟩ :
        ShearTwisted K τ σ h f) =
        ⟨locShearAwayHom h θ u hF ((baseMulWeyl σ (h ^ N₂) • (Q₁ • v))).val⟩ +
          ⟨locShearAwayHom h θ u hF ((baseMulWeyl σ (h ^ N₁) • (Q₂ • v))).val⟩ := by
      rw [add_smul, mul_smul, mul_smul]; ext; exact map_add _ _ _
    rw [h1, locShearAwayHom_baseMulWeyl_pow, locShearAwayHom_baseMulWeyl_pow, hQ₁, hQ₂,
      ← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, hPowWeyl_mul, hPowWeyl_mul,
      add_comm N₂ N₁, ← add_smul, ← mul_add, map_add]
  | hmul P₁ P₂ ih₁ ih₂ =>
    obtain ⟨N₁, Q₁, hQ₁⟩ := ih₁; obtain ⟨N₂, Q₂, hQ₂⟩ := ih₂
    refine ⟨N₁ + N₂, Q₁ * Q₂, fun v ↦ ?_⟩
    have hprod : (hPowWeyl σ h N₁ * mapScalars (polyToLocPolyRingHom h) P₁) *
        (hPowWeyl σ h N₂ * mapScalars (polyToLocPolyRingHom h) P₂) =
        hPowWeyl σ h (N₁ + N₂) * mapScalars (polyToLocPolyRingHom h) (P₁ * P₂) := by
      rw [map_mul, mul_assoc (hPowWeyl σ h N₁),
        ← mul_assoc (mapScalars (polyToLocPolyRingHom h) P₁), ← hPowWeyl_comm h N₂,
        mul_assoc (hPowWeyl σ h N₂), ← mul_assoc (hPowWeyl σ h N₁), hPowWeyl_mul]
    rw [mul_smul, hQ₁, hQ₂, ← mul_smul, hprod]

private lemma pushforward_poly_relation_shear {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) {f g : MvPolynomial σ K} {b : K[X]} {P₀ : WeylAlgebra K[X] σ}
    (hP₀ : P₀ • (⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f)⟩ :
      TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f)) =
      b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g)⟩) :
    mapScalars (polyToLocPolyRingHom h) P₀ •
      (⟨algebraMap _ _ (shearTargetPoly h f)⟩ : ShearTwisted K τ σ h f) =
      polyToLocPolyRingHom h b • ⟨algebraMap _ _ (shearTargetPoly h g)⟩ := by
  have hmap_poly : ∀ q : MvPolynomial σ K,
      MvPolynomial.map (polyToLocPolyRingHom h) (MvPolynomial.map Polynomial.C q) =
        shearTargetPoly h q := fun q ↦ by
    dsimp only [shearTargetPoly]; rw [MvPolynomial.map_map, MvPolynomial.map_map]
    refine congrArg (fun φ ↦ MvPolynomial.map φ q) ?_; ext c; simp [polyToLocPolyRingHom]
  let φ : TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f) →+
      ShearTwisted K τ σ h f :=
    (TwistedLoc.congr (by simp [polyToLocPolyRingHom]) (hmap_poly f)).toAddMonoidHom.comp
      (TwistedLoc.mapScalars (polyToLocPolyRingHom h))
  have h1 := congrArg φ hP₀
  have hlhs : φ (P₀ • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f)⟩) =
      mapScalars (polyToLocPolyRingHom h) P₀ • ⟨algebraMap _ _ (shearTargetPoly h f)⟩ := by
    change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ (P₀ • _)) = _
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
      twistedLoc_mapScalars_algebraMap, TwistedLoc.congr_algebraMap]; congr 3; exact hmap_poly f
  have hrhs : φ (b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g)⟩) =
      polyToLocPolyRingHom h b • ⟨algebraMap _ _ (shearTargetPoly h g)⟩ := by
    rw [weyl_scalar_smul_eq]; change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ _) = _
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul, mapScalars_algebraMap,
      ← weyl_scalar_smul_eq, twistedLoc_mapScalars_algebraMap, hmap_poly g,
      TwistedLoc.congr_algebraMap]
  rwa [hlhs, hrhs] at h1

private lemma locShearAwayHom_baseMulWeyl_unit_inv {K τ σ : Type*} [CommRing K]
    (h : MvPolynomial τ K) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {F : MvPolynomial (τ ⊕ σ) K} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    {Kv : ℕ} {v : MvPolynomial τ K}
    (hv : algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ Kv) *
      ((u⁻¹ : (ShearLoc K τ h)ˣ) : ShearLoc K τ h) =
      algebraMap (MvPolynomial τ K) (ShearLoc K τ h) v) :
    (⟨locShearAwayHom h θ u hF (baseMulWeyl σ v •
      (⟨algebraMap _ _ (MvPolynomial.map Polynomial.C F)⟩ :
        TwistedLoc K[X] (τ ⊕ σ) Polynomial.X (MvPolynomial.map Polynomial.C F))).val⟩ :
      ShearTwisted K τ σ h f) = hPowWeyl σ h Kv • ⟨algebraMap _ _ (shearTargetPoly h f)⟩ := by
  ext
  rw [baseMulWeyl, val_ofMvPolynomialX_smul_twistedLoc, map_mul, locShearAwayHom_algebraMap,
    locShearPolyHom_rename_inl_map_C, hPowWeyl, ← weyl_scalar_smul_eq, TwistedLoc.val_smul,
    Algebra.smul_def, locShearAwayHom_FP, shearAway_algMap_eq, ← mul_assoc]
  have hvu : algebraMap (MvPolynomial τ K) (ShearLoc K τ h) v * (u : ShearLoc K τ h) =
      algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ Kv) := by
    rw [← hv, mul_assoc, Units.inv_mul, mul_one]
  change (algebraMap _ _ (MvPolynomial.C (Polynomial.C (algebraMap _ _ v))) *
      algebraMap _ _ (MvPolynomial.C (Polynomial.C (u : ShearLoc K τ h)))) * _ =
    algebraMap _ _ (MvPolynomial.C (Polynomial.C (algebraMap _ _ (h ^ Kv)))) * _
  rw [← map_mul, ← MvPolynomial.C_mul, ← Polynomial.C_mul, hvu]

private lemma locShearAwayHom_final_relation {K τ σ : Type*} [Field K]
    {h : MvPolynomial τ K} (hh : h ≠ 0) (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f g : MvPolynomial σ K} (hf : f ≠ 0) {F G : MvPolynomial (τ ⊕ σ) K} {b : K[X]}
    {P₀ : WeylAlgebra K[X] σ} {Plift : WeylAlgebra K[X] (τ ⊕ σ)} {v : MvPolynomial τ K}
    {Kv M N : ℕ} (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f)
    (hv : algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ Kv) *
      ((u⁻¹ : (ShearLoc K τ h)ˣ) : ShearLoc K τ h) =
      algebraMap (MvPolynomial τ K) (ShearLoc K τ h) v)
    (hG : localizedShearAlgHom h θ G =
      MvPolynomial.C (algebraMap (MvPolynomial τ K) (ShearLoc K τ h) (h ^ M)) *
        MvPolynomial.map (algebraMap K (ShearLoc K τ h)) g)
    (hP₀ : P₀ • (⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f)⟩ :
      TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f)) =
      b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g)⟩)
    (hPlift : ∀ w : TwistedLoc K[X] (τ ⊕ σ) Polynomial.X (MvPolynomial.map Polynomial.C F),
      (⟨locShearAwayHom h θ u hF (Plift • w).val⟩ : ShearTwisted K τ σ h f) =
        (hPowWeyl σ h N * mapScalars (polyToLocPolyRingHom h) P₀) •
          ⟨locShearAwayHom h θ u hF w.val⟩) :
    (baseMulWeyl σ (h ^ M) * (Plift * baseMulWeyl σ v)) •
      (⟨algebraMap _ _ (MvPolynomial.map Polynomial.C F)⟩ :
        TwistedLoc K[X] (τ ⊕ σ) Polynomial.X (MvPolynomial.map Polynomial.C F)) =
      b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C
        (MvPolynomial.rename Sum.inl (h ^ (N + Kv)) * G))⟩ := by
  let FP := MvPolynomial.map Polynomial.C F
  let g_final := MvPolynomial.rename Sum.inl (h ^ (N + Kv)) * G
  apply TwistedLoc.ext; apply locShearAwayHom_injective hh θ u hf hF
  have hLHS : (⟨locShearAwayHom h θ u hF
      (((baseMulWeyl σ (h ^ M) * (Plift * baseMulWeyl σ v)) •
        (⟨algebraMap _ _ FP⟩ : TwistedLoc K[X] (τ ⊕ σ) Polynomial.X FP)).val)⟩ :
      ShearTwisted K τ σ h f) = polyToLocPolyRingHom h b •
        ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C (localizedShearAlgHom h θ g_final))⟩ := by
    rw [mul_smul, mul_smul, locShearAwayHom_baseMulWeyl_pow, hPlift,
      locShearAwayHom_baseMulWeyl_unit_inv h θ u hF hv, ← mul_smul, ← mul_smul]
    have hcoeff : (hPowWeyl σ h M *
        (hPowWeyl σ h N * mapScalars (polyToLocPolyRingHom h) P₀)) * hPowWeyl σ h Kv =
        hPowWeyl σ h ((N + Kv) + M) * mapScalars (polyToLocPolyRingHom h) P₀ := by
      rw [mul_assoc (hPowWeyl σ h M), mul_assoc (hPowWeyl σ h N), ← hPowWeyl_comm h Kv,
        ← mul_assoc (hPowWeyl σ h N), hPowWeyl_mul, ← mul_assoc, hPowWeyl_mul, add_comm M (N + Kv)]
    rw [hcoeff, mul_smul, pushforward_poly_relation_shear h hP₀]; ext
    have hgf : MvPolynomial.map Polynomial.C (localizedShearAlgHom h θ g_final) =
        MvPolynomial.C (Polynomial.C (algebraMap (MvPolynomial τ K) (ShearLoc K τ h)
          (h ^ ((N + Kv) + M)))) * shearTargetPoly h g := by
      dsimp only [g_final, shearTargetPoly]
      rw [map_mul, localizedShearAlgHom_rename_inl, hG, pow_add h (N + Kv) M, map_mul, map_mul,
        MvPolynomial.map_C, MvPolynomial.map_C, ← mul_assoc, ← MvPolynomial.C_mul,
        ← Polynomial.C_mul, ← map_mul]
    rw [hgf, hPowWeyl, ← weyl_scalar_smul_eq, TwistedLoc.val_smul, TwistedLoc.val_smul,
      TwistedLoc.val_smul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      shearAway_algMap_eq, map_mul]; ring
  have hRHS : (⟨locShearAwayHom h θ u hF
      ((b • (⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g_final)⟩ :
        TwistedLoc K[X] (τ ⊕ σ) Polynomial.X FP)).val)⟩ : ShearTwisted K τ σ h f) =
      polyToLocPolyRingHom h b •
        ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C (localizedShearAlgHom h θ g_final))⟩ := by
    ext; rw [TwistedLoc.val_smul, TwistedLoc.val_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply K[X] (MvPolynomial (τ ⊕ σ) K[X]) (Localization.Away FP),
      MvPolynomial.algebraMap_eq, locShearAwayHom_algebraMap, locShearAwayHom_algebraMap,
      locShearPolyHom_C_poly, locShearPolyHom_map_C, shearAway_algMap_eq]
  exact congrArg TwistedLoc.val (hLHS.trans hRHS.symm)

private lemma localBernsteinSatoIdeal_le_localizedShear {K τ σ : Type*} [Field K] [Finite σ]
    {h : MvPolynomial τ K} (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0)
    (θ : σ → ShearLoc K τ h) (u : (ShearLoc K τ h)ˣ)
    {f : MvPolynomial σ K} {s₀ : σ → K} {F : MvPolynomial (τ ⊕ σ) K}
    (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : ShearLoc K τ h) * MvPolynomial.map (algebraMap K _) f) :
    localBernsteinSatoIdeal K σ f s₀ ≤ localBernsteinSatoIdeal K (τ ⊕ σ) F
      (Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ (θ a))) := by
  have hh : h ≠ 0 := fun h0 ↦ hy₀ (by rw [h0, map_zero])
  by_cases hf : f = 0
  · subst hf
    have hF0 : F = 0 :=
      localizedShearAlgHom_injective hh θ (by rw [hF, map_zero, mul_zero, map_zero])
    subst hF0; intro b _; refine mem_localBernsteinSatoIdeal_poly_iff.mpr ⟨1, by simp, 0, ?_⟩; ext
    let Z := MvPolynomial.map Polynomial.C (0 : MvPolynomial (τ ⊕ σ) K)
    have h0unit : IsUnit (0 : Localization.Away Z) := by
      have hu : IsUnit (algebraMap (MvPolynomial (τ ⊕ σ) K[X]) (Localization.Away Z) Z) :=
        IsLocalization.Away.algebraMap_isUnit Z
      have hZ0 : Z = 0 := map_zero _
      simpa only [hZ0, map_zero] using hu
    have hsub : Subsingleton (Localization.Away Z) := subsingleton_of_zero_eq_one (by
      obtain ⟨v, hv⟩ := h0unit.exists_right_inv; simpa using hv)
    exact @Subsingleton.elim _ hsub _ _
  intro b hb; rcases mem_localBernsteinSatoIdeal_poly_iff.mp hb with ⟨g, hg, P₀, hP₀⟩
  obtain ⟨K₀, p, hp⟩ := exists_common_clear_denom_away θ
  obtain ⟨Kv, v, hv⟩ := exists_clear_denom_away ((u⁻¹ : (ShearLoc K τ h)ˣ) : ShearLoc K τ h)
  obtain ⟨M, G, hG⟩ := exists_poly_pullback_shear hp g
  obtain ⟨N, Plift, hPlift⟩ := exists_weyl_lift_shear h θ u hF hp P₀
  have hg_final_ne : MvPolynomial.eval (Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ (θ a)))
      (MvPolynomial.rename Sum.inl (h ^ (N + Kv)) * G) ≠ 0 := by
    have hG_eval : MvPolynomial.eval (Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ (θ a))) G =
        (MvPolynomial.eval y₀ h) ^ M * MvPolynomial.eval s₀ g := by
      rw [← eval_evalAway_localizedShearAlgHom y₀ hy₀ θ s₀ G, hG, map_mul, MvPolynomial.map_C,
        MvPolynomial.map_map, map_mul, MvPolynomial.eval_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, evalAway_algebraMap, map_pow]; congr 1
      have hid : (evalAway y₀ hy₀).toRingHom.comp (algebraMap K (ShearLoc K τ h)) =
          RingHom.id K := by ext c; exact evalAway_algebraMap_K y₀ hy₀ c
      change MvPolynomial.eval s₀ (MvPolynomial.map ((evalAway y₀ hy₀).toRingHom.comp
        (algebraMap K (ShearLoc K τ h))) g) = MvPolynomial.eval s₀ g
      rw [hid, MvPolynomial.map_id]
    have hren : MvPolynomial.eval (Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ (θ a)))
        (MvPolynomial.rename Sum.inl (h ^ (N + Kv))) = (MvPolynomial.eval y₀ h) ^ (N + Kv) := by
      rw [MvPolynomial.eval_rename]; simp [Function.comp_def]
    rw [map_mul, hren, hG_eval]
    exact mul_ne_zero (pow_ne_zero _ hy₀) (mul_ne_zero (pow_ne_zero _ hy₀) hg)
  exact mem_localBernsteinSatoIdeal_poly_iff.mpr
    ⟨_, hg_final_ne, _, locShearAwayHom_final_relation hh θ u hf hF hv hG hP₀ hPlift⟩

/-! ### Public smooth-slice and localized-shear invariance theorems -/

/-- **Localized triangular shear invariance** of the local Bernstein–Sato ideal: if
`h : MvPolynomial τ K` satisfies `MvPolynomial.eval y₀ h ≠ 0`, `θ : σ → Localization.Away h`,
`u : (Localization.Away h)ˣ`, and `localizedShearAlgHom h θ F = C u * map (algebraMap K _) f`, then
the local Bernstein–Sato ideal of `F` at `(y₀, s₀ + evalAway y₀ hy₀ ∘ θ)` equals the local
Bernstein–Sato ideal of `f` at `s₀`. -/
theorem localBernsteinSatoIdeal_localizedShear {K τ σ : Type*} [Field K] [Finite σ]
    {h : MvPolynomial τ K} (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0)
    (θ : σ → Localization.Away h) (u : (Localization.Away h)ˣ)
    {f : MvPolynomial σ K} {s₀ : σ → K} {F : MvPolynomial (τ ⊕ σ) K}
    (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : Localization.Away h) * MvPolynomial.map (algebraMap K _) f) :
    localBernsteinSatoIdeal K (τ ⊕ σ) F
        (Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ (θ a))) =
      localBernsteinSatoIdeal K σ f s₀ :=
  le_antisymm (localBernsteinSatoIdeal_localizedShear_le y₀ hy₀ θ u hF)
    (localBernsteinSatoIdeal_le_localizedShear y₀ hy₀ θ u hF)

/-- **Localized triangular shear invariance** of the local Bernstein–Sato polynomial. -/
theorem localBernsteinSatoPolynomial_localizedShear {K τ σ : Type*} [Field K] [Finite σ]
    {h : MvPolynomial τ K} (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0)
    (θ : σ → Localization.Away h) (u : (Localization.Away h)ˣ)
    {f : MvPolynomial σ K} {s₀ : σ → K} {F : MvPolynomial (τ ⊕ σ) K}
    (hF : localizedShearAlgHom h θ F =
      MvPolynomial.C (u : Localization.Away h) * MvPolynomial.map (algebraMap K _) f) :
    localBernsteinSatoPolynomial K (τ ⊕ σ) F
        (Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ (θ a))) =
      localBernsteinSatoPolynomial K σ f s₀ := by
  rw [localBernsteinSatoPolynomial_def, localBernsteinSatoPolynomial_def,
    localBernsteinSatoIdeal_localizedShear y₀ hy₀ θ u hF]

/-- **Smooth-product invariance** (`θ = 0` specialization): if `MvPolynomial.eval y₀ h ≠ 0`, then
`localBernsteinSatoIdeal K (τ ⊕ σ) (rename Sum.inl h * rename Sum.inr f) (Sum.elim y₀ s₀) =
localBernsteinSatoIdeal K σ f s₀`. -/
theorem localBernsteinSatoIdeal_mul_smooth {K τ σ : Type*} [Field K] [Finite σ]
    {h : MvPolynomial τ K} (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0)
    (f : MvPolynomial σ K) (s₀ : σ → K) :
    localBernsteinSatoIdeal K (τ ⊕ σ)
        (MvPolynomial.rename Sum.inl h * MvPolynomial.rename Sum.inr f) (Sum.elim y₀ s₀) =
      localBernsteinSatoIdeal K σ f s₀ := by
  let u : (Localization.Away h)ˣ := (IsLocalization.Away.algebraMap_isUnit h).unit
  have hF : localizedShearAlgHom h (0 : σ → Localization.Away h)
      (MvPolynomial.rename Sum.inl h * MvPolynomial.rename Sum.inr f) =
      MvPolynomial.C (u : Localization.Away h) * MvPolynomial.map (algebraMap K _) f := by
    rw [map_mul, localizedShearAlgHom_rename_inl]; congr 1
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K (Localization.Away h), MvPolynomial.algebraMap_eq,
        MvPolynomial.map_C]
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X _ _ ih => simp [ih, localizedShearAlgHom_X_inr]
  have hpt : Sum.elim y₀ (fun a ↦ s₀ a + evalAway y₀ hy₀ ((0 : σ → Localization.Away h) a)) =
      Sum.elim y₀ s₀ := by funext v; rcases v with i | a <;> simp
  rw [← hpt]
  exact localBernsteinSatoIdeal_localizedShear y₀ hy₀ 0 u hF

/-- **Smooth-product invariance** of the local Bernstein–Sato polynomial (`θ = 0`). -/
theorem localBernsteinSatoPolynomial_mul_smooth {K τ σ : Type*} [Field K] [Finite σ]
    {h : MvPolynomial τ K} (y₀ : τ → K) (hy₀ : MvPolynomial.eval y₀ h ≠ 0)
    (f : MvPolynomial σ K) (s₀ : σ → K) :
    localBernsteinSatoPolynomial K (τ ⊕ σ)
        (MvPolynomial.rename Sum.inl h * MvPolynomial.rename Sum.inr f) (Sum.elim y₀ s₀) =
      localBernsteinSatoPolynomial K σ f s₀ := by
  rw [localBernsteinSatoPolynomial_def, localBernsteinSatoPolynomial_def,
    localBernsteinSatoIdeal_mul_smooth y₀ hy₀ f s₀]

/-- Concrete `[Nontrivial]` witness over `ℚ` for `localBernsteinSatoPolynomial_mul_smooth`: for
`F(Y, X) = Y * X` on `Fin 1 ⊕ Fin 1`, at `(1, 0)` the local Bernstein–Sato polynomial is `s + 1`,
whereas at `(1, 1)` it is `1`. -/
theorem exists_nontrivial_localBernsteinSato_localizedShear_witness :
    let F : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ :=
      MvPolynomial.rename Sum.inl (MvPolynomial.X 0) *
        MvPolynomial.rename Sum.inr (MvPolynomial.X 0)
    localBernsteinSatoPolynomial ℚ (Fin 1 ⊕ Fin 1) F
        (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) = Polynomial.X + 1 ∧
      localBernsteinSatoPolynomial ℚ (Fin 1 ⊕ Fin 1) F
        (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)) = 1 := by
  have hy : MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℚ)) (MvPolynomial.X 0) ≠ 0 := by simp
  refine ⟨?_, ?_⟩
  · rw [localBernsteinSatoPolynomial_mul_smooth _ hy (MvPolynomial.X 0) (fun _ ↦ 0)]
    simpa using localBernsteinSatoPolynomial_X ℚ (Fin 1) 0 (fun _ ↦ 0)
  · rw [localBernsteinSatoPolynomial_mul_smooth _ hy (MvPolynomial.X 0) (fun _ ↦ 1)]
    simpa using localBernsteinSatoPolynomial_X ℚ (Fin 1) 0 (fun _ ↦ 1)

end LocalizedShearProof

end WeylAlgebra
