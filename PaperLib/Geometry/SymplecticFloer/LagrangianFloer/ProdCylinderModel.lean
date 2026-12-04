module

public import PaperLib.Geometry.SymplecticFloer.LagrangianFloer.CylinderModel

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-!
# Product Cylinder Model ($(S^1 \times \mathbb{R})^2$) and Non-Exact Displacement Witness

This module develops the (under standard Lean axioms) four-dimensional product cylinder base case
$((S^1 \times \mathbb{R})^2, \sigma_{\mathrm{prod}}, \alpha_{\mathrm{prod}})$ and the non-exact
momentum-shift sharpness counterexample on $S^1 \times \mathbb{R}$, extracted from
`PaperLib.Geometry.SymplecticFloer.LagrangianFloer`:

1. **Product cylinder symplectic & Liouville structure**: `prodCylinderLiouvilleForm`,
   `prodCylinderSymplecticForm`, `prodCylinderZeroSection`, pointwise coordinate formulas,
   `isSymplectic_prodCylinderSymplecticForm`, `isLiouvilleCompletion_prodCylinder`,
   `isSmoothEmbedding_prodCylinderZeroSection`, and `isExactLagrangianMap_prodCylinderZeroSection`.
2. **Product cosine Morse base case**: `totalBettiNumber_torusTwo_zmod_two` and
   `exists_compactlySupportedHamiltonian_prodCylinder_morse_bound`.
3. **Hamiltonian exactness sharpness counterexample**:
   `disjoint_cylinderZeroSection_cylinderMomentumShift`.

## Main declarations

- `TauCeti.prodCylinderLiouvilleForm` (`_def`, `_apply`)
- `TauCeti.prodCylinderSymplecticForm` (`_def`, `eval₂_prodCylinderSymplecticForm`)
- `TauCeti.prodCylinderZeroSection` (`_apply`)
- `TauCeti.isSymplectic_prodCylinderSymplecticForm`
- `TauCeti.isLiouvilleCompletion_prodCylinder`
- `TauCeti.isSmoothEmbedding_prodCylinderZeroSection`
- `TauCeti.isExactLagrangianMap_prodCylinderZeroSection`
- `TauCeti.totalBettiNumber_torusTwo_zmod_two`
- `TauCeti.exists_compactlySupportedHamiltonian_prodCylinder_morse_bound`
- `TauCeti.disjoint_cylinderZeroSection_cylinderMomentumShift`
-/

public section

noncomputable section

open CategoryTheory Filter Function Limits Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace TauCeti

section ProdCylinderModel

private instance instFactZeroLtOneProdCylinder : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "S¹" => AddCircle (1 : ℝ)
local notation "ICyl" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
local notation "ICyl2" => ModelWithCorners.prod ICyl ICyl
local notation "I2" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)

/-- The product Liouville one-form
$\alpha_{\mathrm{prod}} = \pi_1^*(-\theta_1) + \pi_2^*(-\theta_1)$ on the four-dimensional
product cylinder $(S^1 \times \mathbb{R})^2$. -/
def prodCylinderLiouvilleForm : SmoothForm ICyl2 ((S¹ × ℝ) × (S¹ × ℝ)) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst
      (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)) +
    SmoothForm.mpullback Prod.snd contMDiff_snd
      (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ))

/-- Definitional characterization of `prodCylinderLiouvilleForm`. -/
theorem prodCylinderLiouvilleForm_def :
    prodCylinderLiouvilleForm =
      SmoothForm.mpullback Prod.fst contMDiff_fst
          (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd
          (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)) := (rfl)

/-- The product symplectic two-form $\sigma_{\mathrm{prod}} = d\alpha_{\mathrm{prod}}$ on
$(S^1 \times \mathbb{R})^2$. -/
def prodCylinderSymplecticForm : SmoothTwoForm ICyl2 ((S¹ × ℝ) × (S¹ × ℝ)) :=
  mextDerivₗ ICyl2 1 prodCylinderLiouvilleForm

/-- Definitional characterization of `prodCylinderSymplecticForm`. -/
theorem prodCylinderSymplecticForm_def :
    prodCylinderSymplecticForm = mextDerivₗ ICyl2 1 prodCylinderLiouvilleForm := (rfl)

/-- The zero-section embedding $(q_1, q_2) \mapsto ((q_1, 0), (q_2, 0))$ of
$T^2 = S^1 \times S^1$ into $(S^1 \times \mathbb{R})^2$. -/
def prodCylinderZeroSection (q : S¹ × S¹) : (S¹ × ℝ) × (S¹ × ℝ) := ((q.1, 0), (q.2, 0))

/-- Evaluation of `prodCylinderZeroSection` at $q \in S^1 \times S^1$. -/
@[simp]
theorem prodCylinderZeroSection_apply (q : S¹ × S¹) :
    prodCylinderZeroSection q = ((q.1, 0), (q.2, 0)) := (rfl)

/-- Pointwise evaluation of `prodCylinderLiouvilleForm` in product coordinates. -/
theorem prodCylinderLiouvilleForm_apply (z : (S¹ × ℝ) × (S¹ × ℝ))
    (v : TangentSpace ICyl2 z) :
    prodCylinderLiouvilleForm.1 z ![v] = -(z.1.2 * v.1.1) + -(z.2.2 * v.2.1) := by
  let v' : (ℝ × ℝ) × (ℝ × ℝ) := v
  let v₁ : TangentSpace ICyl z.1 := v'.1
  let v₂ : TangentSpace ICyl z.2 := v'.2
  have hfst : mfderiv ICyl2 ICyl Prod.fst z = ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ) :=
    (hasMFDerivAt_fst (I := ICyl) (I' := ICyl) (x := z)).mfderiv
  have hsnd : mfderiv ICyl2 ICyl Prod.snd z = ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ) :=
    (hasMFDerivAt_snd (I := ICyl) (I' := ICyl) (x := z)).mfderiv
  change (SmoothForm.mpullback Prod.fst contMDiff_fst
        (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ))).1 z ![v] +
      (SmoothForm.mpullback Prod.snd contMDiff_snd
        (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ))).1 z ![v] = _
  rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
  have hf1 : (fun i : Fin 1 ↦ mfderiv ICyl2 ICyl Prod.fst z (![v] i)) = ![v₁] := by
    ext i; fin_cases i; rw [hfst]; rfl
  have hs1 : (fun i : Fin 1 ↦ mfderiv ICyl2 ICyl Prod.snd z (![v] i)) = ![v₂] := by
    ext i; fin_cases i; rw [hsnd]; rfl
  rw [hf1, hs1]
  change -(PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)).1 z.1 ![v₁] +
      -(PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)).1 z.2 ![v₂] = _
  rw [PaperLib.Symplectic.cylinderLiouvilleForm_apply,
    PaperLib.Symplectic.cylinderLiouvilleForm_apply]
  rfl

/-- Pointwise bilinear evaluation of `prodCylinderSymplecticForm` in product coordinates. -/
theorem eval₂_prodCylinderSymplecticForm (z : (S¹ × ℝ) × (S¹ × ℝ))
    (u v : TangentSpace ICyl2 z) :
    SmoothBundleForm.eval₂ prodCylinderSymplecticForm z u v =
      (u.1.1 * v.1.2 - v.1.1 * u.1.2) + (u.2.1 * v.2.2 - v.2.1 * u.2.2) := by
  let u' : (ℝ × ℝ) × (ℝ × ℝ) := u
  let v' : (ℝ × ℝ) × (ℝ × ℝ) := v
  let u₁ : TangentSpace ICyl z.1 := u'.1
  let v₁ : TangentSpace ICyl z.1 := v'.1
  let u₂ : TangentSpace ICyl z.2 := u'.2
  let v₂ : TangentSpace ICyl z.2 := v'.2
  have hprim : mextDeriv (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)).1 =
      cylinderSymplecticForm.1 := by
    rw [cylinderSymplecticForm_def]
    change mextDeriv (-(PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)).1) =
      (-mextDerivₗ ICyl 1 (PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ))).1
    rw [Submodule.coe_neg, mextDerivₗ_apply, mextDeriv_neg]
  have hsm : IsSmoothBundleForm (I := ICyl) (F := ℝ) (V := Bundle.Trivial (S¹ × ℝ) ℝ) 1
      (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)).1 :=
    (isSmoothBundleForm_def 1 _).mpr
      ((-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)).contMDiff.of_le (by simp))
  have hfst2 : ContMDiff ICyl2 ICyl 2 (Prod.fst : (S¹ × ℝ) × (S¹ × ℝ) → S¹ × ℝ) :=
    (contMDiff_fst (n := ∞)).of_le (by simp)
  have hsnd2 : ContMDiff ICyl2 ICyl 2 (Prod.snd : (S¹ × ℝ) × (S¹ × ℝ) → S¹ × ℝ) :=
    (contMDiff_snd (n := ∞)).of_le (by simp)
  have hsplit : prodCylinderSymplecticForm.1 =
      mpullback ICyl2 ICyl Prod.fst cylinderSymplecticForm.1 +
        mpullback ICyl2 ICyl Prod.snd cylinderSymplecticForm.1 := by
    change (mextDerivₗ ICyl2 1 (SmoothForm.mpullback Prod.fst contMDiff_fst
        (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)) +
      SmoothForm.mpullback Prod.snd contMDiff_snd
        (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)))).1 = _
    rw [map_add, Submodule.coe_add, mextDerivₗ_apply, mextDerivₗ_apply, SmoothForm.coe_mpullback,
      SmoothForm.coe_mpullback, ← mpullback_mextDeriv hfst2 hsm, ← mpullback_mextDeriv hsnd2 hsm,
      hprim]
  have hfst : mfderiv ICyl2 ICyl Prod.fst z = ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ) :=
    (hasMFDerivAt_fst (I := ICyl) (I' := ICyl) (x := z)).mfderiv
  have hsnd : mfderiv ICyl2 ICyl Prod.snd z = ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ) :=
    (hasMFDerivAt_snd (I := ICyl) (I' := ICyl) (x := z)).mfderiv
  rw [SmoothBundleForm.eval₂_apply, hsplit, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    mpullback_apply, mpullback_apply]
  have hf2 : (fun i : Fin 2 ↦ mfderiv ICyl2 ICyl Prod.fst z (![u, v] i)) = ![u₁, v₁] := by
    ext i; fin_cases i <;> rw [hfst] <;> rfl
  have hs2 : (fun i : Fin 2 ↦ mfderiv ICyl2 ICyl Prod.snd z (![u, v] i)) = ![u₂, v₂] := by
    ext i; fin_cases i <;> rw [hsnd] <;> rfl
  rw [hf2, hs2, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    cylinderSymplecticForm_def,
    PaperLib.Symplectic.eval₂_neg_mextDerivₗ_cylinderLiouvilleForm (1 : ℝ),
    PaperLib.Symplectic.eval₂_neg_mextDerivₗ_cylinderLiouvilleForm (1 : ℝ)]

/-- The product symplectic two-form `prodCylinderSymplecticForm` is symplectic on
$(S^1 \times \mathbb{R})^2$. -/
theorem isSymplectic_prodCylinderSymplecticForm :
    prodCylinderSymplecticForm.IsSymplectic := by
  refine ⟨?_, ?_⟩
  · rw [SmoothForm.isClosed_def, prodCylinderSymplecticForm_def, mextDerivₗ_apply]
    exact mextDeriv_mextDeriv prodCylinderLiouvilleForm.1
      ((isSmoothBundleForm_def 2 _).mpr (prodCylinderLiouvilleForm.contMDiff.of_le (by simp)))
  · rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro z u hu
    let u' : (ℝ × ℝ) × (ℝ × ℝ) := u
    have h1 := (eval₂_prodCylinderSymplecticForm z u (((0, 1), (0, 0)))).symm.trans
      (hu (((0, 1), (0, 0))))
    have h2 := (eval₂_prodCylinderSymplecticForm z u (((1, 0), (0, 0)))).symm.trans
      (hu (((1, 0), (0, 0))))
    have h3 := (eval₂_prodCylinderSymplecticForm z u (((0, 0), (0, 1)))).symm.trans
      (hu (((0, 0), (0, 1))))
    have h4 := (eval₂_prodCylinderSymplecticForm z u (((0, 0), (1, 0)))).symm.trans
      (hu (((0, 0), (1, 0))))
    change u' = ((0, 0), (0, 0))
    exact Prod.ext (Prod.ext (by linarith) (by linarith)) (Prod.ext (by linarith) (by linarith))

/-- The four-dimensional product cylinder $(S^1 \times \mathbb{R})^2$ with
$\sigma_{\mathrm{prod}} = d\alpha_{\mathrm{prod}}$ is a Liouville completion of the compact domain
$\{p_1^2 + p_2^2 \le 1\}$. -/
theorem isLiouvilleCompletion_prodCylinder :
    IsLiouvilleCompletion prodCylinderSymplecticForm prodCylinderLiouvilleForm
      {z : (S¹ × ℝ) × (S¹ × ℝ) | z.1.2 ^ 2 + z.2.2 ^ 2 ≤ 1} := by
  have hsymp := isSymplectic_prodCylinderSymplecticForm
  have hprim : mextDeriv prodCylinderLiouvilleForm.1 = prodCylinderSymplecticForm.1 :=
    (mextDerivₗ_apply ICyl2 1 prodCylinderLiouvilleForm).symm
  let Z : (z : (S¹ × ℝ) × (S¹ × ℝ)) → TangentSpace ICyl2 z :=
    fun z ↦ (((0 : ℝ), z.1.2), ((0 : ℝ), z.2.2))
  have hZ_int :
      RoughForm.interior Z prodCylinderSymplecticForm.1 = prodCylinderLiouvilleForm.1 := by
    funext z; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, RoughForm.interior_apply, ← SmoothBundleForm.eval₂_apply,
      eval₂_prodCylinderSymplecticForm, prodCylinderLiouvilleForm_apply]
    change (0 * (v 0).1.2 - (v 0).1.1 * z.1.2) + (0 * (v 0).2.2 - (v 0).2.1 * z.2.2) =
      -(z.1.2 * (v 0).1.1) + -(z.2.2 * (v 0).2.1)
    ring
  have hZ_cyl : ContMDiff ICyl (ICyl).tangent ∞
      (fun z : S¹ × ℝ ↦ (⟨z, ((0 : ℝ), z.2)⟩ : TangentBundle ICyl (S¹ × ℝ))) := by
    have h1 : ContMDiff ICyl 𝓘(ℝ).tangent ∞
        (fun z : S¹ × ℝ ↦ (⟨z.1, (0 : TangentSpace 𝓘(ℝ) z.1)⟩ : TangentBundle 𝓘(ℝ) S¹)) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).comp contMDiff_fst
    have h2 : ContMDiff ICyl 𝓘(ℝ).tangent ∞
        (fun z : S¹ × ℝ ↦ (⟨z.2, (z.2 : TangentSpace 𝓘(ℝ) z.2)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
      (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_id).comp contMDiff_snd
    exact (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)).congr fun _ ↦ rfl
  have hZ_smooth : ContMDiff ICyl2 (ICyl2).tangent ∞ (T% Z) :=
    (contMDiff_equivTangentBundleProd_symm.comp
      ((hZ_cyl.comp contMDiff_fst).prodMk (hZ_cyl.comp contMDiff_snd))).congr fun _ ↦ rfl
  have hcurve (z : (S¹ × ℝ) × (S¹ × ℝ)) :
      IsMIntegralCurve (I := ICyl2)
        (fun t : ℝ ↦ ((z.1.1, Real.exp t * z.1.2), (z.2.1, Real.exp t * z.2.2))) Z := by
    intro t
    have mk (w : S¹ × ℝ) : HasMFDerivAt 𝓘(ℝ) ICyl (fun s : ℝ ↦ (w.1, Real.exp s * w.2)) t
        ((0 : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) w.1).prod
          (((1 : ℝ →L[ℝ] ℝ).smulRight (Real.exp t * w.2)) :
            TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) (Real.exp t * w.2))) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) w.1 t).prodMk
        (((Real.hasDerivAt_exp t).mul_const w.2).hasFDerivAt.hasMFDerivAt)
    exact ((mk z.1).prodMk (mk z.2)).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ by
      let r' : ℝ := r
      exact Prod.ext (Prod.ext (by change (0 : ℝ) = r' * 0; ring) rfl)
        (Prod.ext (by change (0 : ℝ) = r' * 0; ring) rfl))
  have hcomp : IsCompleteVectorField Z := by
    rw [isCompleteVectorField_iff_exists_isMIntegralCurve (hZ_smooth.of_le (by simp))]
    exact fun z ↦ ⟨fun t ↦ ((z.1.1, Real.exp t * z.1.2), (z.2.1, Real.exp t * z.2.2)),
      by simp, hcurve z⟩
  have hflow (t : ℝ) (z : (S¹ × ℝ) × (S¹ × ℝ)) :
      flowOf Z t z = ((z.1.1, Real.exp t * z.1.2), (z.2.1, Real.exp t * z.2.2)) := by
    simpa using flowOf_eq_of_isMIntegralCurve (hZ_smooth.of_le (by simp)) (hcurve z) t
  have hW_cpt : IsCompact {z : (S¹ × ℝ) × (S¹ × ℝ) | z.1.2 ^ 2 + z.2.2 ^ 2 ≤ 1} := by
    have hbox : IsCompact (((Set.univ : Set S¹) ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ
        ((Set.univ : Set S¹) ×ˢ Set.Icc (-1 : ℝ) 1)) :=
      (isCompact_univ.prod isCompact_Icc).prod (isCompact_univ.prod isCompact_Icc)
    refine hbox.of_isClosed_subset
      (isClosed_le (((continuous_snd.comp continuous_fst).pow 2).add
        ((continuous_snd.comp continuous_snd).pow 2)) continuous_const) fun z hz ↦ ?_
    simp only [Set.mem_ofPred_eq] at hz
    have hz1 : z.1.2 ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.1 ((sq_le_one_iff_abs_le_one z.1.2).1 (by nlinarith [sq_nonneg z.2.2]))
    have hz2 : z.2.2 ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.1 ((sq_le_one_iff_abs_le_one z.2.2).1 (by nlinarith [sq_nonneg z.1.2]))
    exact ⟨⟨Set.mem_univ _, hz1⟩, ⟨Set.mem_univ _, hz2⟩⟩
  refine ⟨⟨hsymp.isNondegenerate, hprim, hW_cpt, by simp [ModelWithCorners.interior_eq_univ],
      Z, hZ_smooth, hZ_int, fun z ↦ z.1.2 ^ 2 + z.2.2 ^ 2, 1,
      ((continuous_snd.comp continuous_fst).pow 2).add ((continuous_snd.comp continuous_snd).pow 2),
      rfl, fun z hz ↦ ?_⟩, Z, hZ_int, hcomp, fun z ↦ ?_⟩
  · refine ⟨(((contMDiff_snd.comp contMDiff_fst).pow 2).add
        ((contMDiff_snd.comp contMDiff_snd).pow 2)).contMDiffAt, ?_⟩
    have hsq (a : ℝ) : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ r ^ 2) a
        ((2 * a : ℝ) • (1 : ℝ →L[ℝ] ℝ)) :=
      ((hasDerivAt_pow 2 a).hasFDerivAt.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext fun r ↦ by simp [smul_eq_mul]; ring)
    have hfd1 := (hsq z.1.2).comp z
      ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := z.1)).comp z
        (hasMFDerivAt_fst (I := ICyl) (I' := ICyl) (x := z)))
    have hfd2 := (hsq z.2.2).comp z
      ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := z.2)).comp z
        (hasMFDerivAt_snd (I := ICyl) (I' := ICyl) (x := z)))
    have hfd : HasMFDerivAt ICyl2 𝓘(ℝ) (fun w : (S¹ × ℝ) × (S¹ × ℝ) ↦ w.1.2 ^ 2 + w.2.2 ^ 2) z _ :=
      hfd1.add hfd2
    rw [mvfderiv_apply_eq_mfderiv_apply, hfd.mfderiv]
    change (2 * z.1.2) * z.1.2 + (2 * z.2.2) * z.2.2 > 0; nlinarith
  · refine ⟨-Real.log (|z.1.2| + |z.2.2| + 1), ?_⟩
    have hpos : 0 < |z.1.2| + |z.2.2| + 1 := by linarith [abs_nonneg z.1.2, abs_nonneg z.2.2]
    rw [hflow, Set.mem_ofPred_eq, Real.exp_neg, Real.exp_log hpos]
    have hsq_le : z.1.2 ^ 2 + z.2.2 ^ 2 ≤ (|z.1.2| + |z.2.2| + 1) ^ 2 := by
      rw [← sq_abs z.1.2, ← sq_abs z.2.2]; nlinarith [abs_nonneg z.1.2, abs_nonneg z.2.2]
    have hinv_sq : (|z.1.2| + |z.2.2| + 1)⁻¹ ^ 2 * (z.1.2 ^ 2 + z.2.2 ^ 2) ≤ 1 := by
      calc (|z.1.2| + |z.2.2| + 1)⁻¹ ^ 2 * (z.1.2 ^ 2 + z.2.2 ^ 2)
          ≤ (|z.1.2| + |z.2.2| + 1)⁻¹ ^ 2 * (|z.1.2| + |z.2.2| + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
        _ = 1 := by field_simp [hpos.ne']
    linarith [show ((|z.1.2| + |z.2.2| + 1)⁻¹ * z.1.2) ^ 2 +
        ((|z.1.2| + |z.2.2| + 1)⁻¹ * z.2.2) ^ 2 =
        (|z.1.2| + |z.2.2| + 1)⁻¹ ^ 2 * (z.1.2 ^ 2 + z.2.2 ^ 2) by ring]

/-- The zero section $(q_1, q_2) \mapsto ((q_1, 0), (q_2, 0))$ is a smooth embedding of $T^2$ into
$(S^1 \times \mathbb{R})^2$. -/
theorem isSmoothEmbedding_prodCylinderZeroSection :
    Manifold.IsSmoothEmbedding I2 ICyl2 ∞ prodCylinderZeroSection :=
  ((contMDiff_fst.prodMk contMDiff_const).prodMk
    (contMDiff_snd.prodMk contMDiff_const)).isSmoothEmbedding_of_leftInverse (by simp)
    ((contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd)) fun _ ↦ rfl

/-- The zero section $T^2 \times \{0\} \subset ((S^1 \times \mathbb{R})^2, \sigma_{\mathrm{prod}},
\alpha_{\mathrm{prod}})$ is an exact Lagrangian embedding with primitive $0$. -/
theorem isExactLagrangianMap_prodCylinderZeroSection :
    isSymplectic_prodCylinderSymplecticForm.isNondegenerate.IsExactLagrangianMap
      I2 prodCylinderLiouvilleForm prodCylinderZeroSection (fun _ ↦ 0) := by
  have hnd := isSymplectic_prodCylinderSymplecticForm.isNondegenerate
  have hinj : ∀ q : S¹ × S¹, Function.Injective (mfderiv I2 ICyl2 prodCylinderZeroSection q) :=
    fun q ↦ isSmoothEmbedding_prodCylinderZeroSection.isImmersion.mfderiv_injective (by simp) q
  have hpull : mpullback I2 ICyl2 prodCylinderZeroSection prodCylinderLiouvilleForm.1 =
      mextDeriv (RoughForm.ofFunction I2 (fun _ : S¹ × S¹ ↦ (0 : ℝ))) := by
    funext q; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, mpullback_apply, mextDeriv_ofFunction_apply, mfderiv_const]
    have h1 : (fun i : Fin 1 ↦ mfderiv I2 ICyl2 prodCylinderZeroSection q (![v 0] i)) =
        ![mfderiv I2 ICyl2 prodCylinderZeroSection q (v 0)] := by ext i; fin_cases i; rfl
    rw [h1, prodCylinderLiouvilleForm_apply]; simp [prodCylinderZeroSection_apply]; rfl
  have hpull_neg : mpullback I2 ICyl2 prodCylinderZeroSection (-prodCylinderLiouvilleForm).1 =
      mextDeriv (RoughForm.ofFunction I2 (fun _ : S¹ × S¹ ↦ (0 : ℝ))) := by
    funext q; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, mpullback_apply, Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      mextDeriv_ofFunction_apply, mfderiv_const]
    have h1 : (fun i : Fin 1 ↦ mfderiv I2 ICyl2 prodCylinderZeroSection q (![v 0] i)) =
        ![mfderiv I2 ICyl2 prodCylinderZeroSection q (v 0)] := by ext i; fin_cases i; rfl
    rw [h1, prodCylinderLiouvilleForm_apply]; simp [prodCylinderZeroSection_apply]; rfl
  have hσ_eq : prodCylinderSymplecticForm = -mextDerivₗ ICyl2 1 (-prodCylinderLiouvilleForm) := by
    rw [map_neg, neg_neg]; rfl
  have hpos := (hnd.isExactLagrangianMap_iff_of_finrank (θ := -prodCylinderLiouvilleForm) hσ_eq
    isSmoothEmbedding_prodCylinderZeroSection.contMDiff hinj
    (by simp [Module.finrank_prod])).2 ⟨contMDiff_const, hpull_neg⟩
  exact ⟨hpos.isLagrangianMap, contMDiff_const, hpull⟩

/-- **Total mod-$2$ Betti number of the two-torus.**
$\sum_{i = 0}^{2} b_i(T^2; \mathbb{Z}/2) = 4$. -/
theorem totalBettiNumber_torusTwo_zmod_two : totalBettiNumber (ZMod 2) (S¹ × S¹) 2 = 4 := by
  let e : (S¹ × S¹) ≃ₜ (Fin 2 → S¹) :=
    { toFun := fun q i ↦ Fin.cases q.1 (fun _ ↦ q.2) i
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd
      continuous_invFun := (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2)) }
  rw [e.toHomotopyEquiv.totalBettiNumber_eq (ZMod 2) 2, totalBettiNumber_def,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [bettiNumber_def,
    ModuleCat.finrank_singularHomology_pi_addCircle (ModuleCat.of (ZMod 2) (ZMod 2))
      (fun _ : Fin 2 ↦ (1 : ℝ))]
  norm_num

private theorem exists_compactlySupportedHamiltonian_prodCylinder_morse_flow :
    ∃ φ : (S¹ × ℝ) × (S¹ × ℝ) → (S¹ × ℝ) × (S¹ × ℝ),
      prodCylinderSymplecticForm.IsCompactlySupportedHamiltonianDiffeomorphism φ ∧
      ∀ q : S¹ × S¹,
        φ ((q.1, 0), (q.2, 0)) = ((q.1, circleCosDeriv q.1), (q.2, circleCosDeriv q.2)) := by
  have hnd := isSymplectic_prodCylinderSymplecticForm.isNondegenerate
  let b : ContDiffBump (0 : ℝ) := ⟨10, 11, by norm_num, by norm_num⟩
  let H₀ : (S¹ × ℝ) × (S¹ × ℝ) → ℝ := fun z ↦ -circleCos z.1.1 - circleCos z.2.1
  let H : (S¹ × ℝ) × (S¹ × ℝ) → ℝ := fun z ↦ b z.1.2 * b z.2.2 * H₀ z
  have hH_smooth : ContMDiff (𝓘(ℝ, ℝ).prod ICyl2) 𝓘(ℝ) ∞
      (Function.uncurry fun (_ : ℝ) (z : (S¹ × ℝ) × (S¹ × ℝ)) ↦ H z) :=
    ((((b.contDiff.contMDiff.comp (contMDiff_snd.comp contMDiff_fst)).mul
      (b.contDiff.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))).mul
      ((contMDiff_circleCos.comp (contMDiff_fst.comp contMDiff_fst)).neg.sub
        (contMDiff_circleCos.comp (contMDiff_fst.comp contMDiff_snd))))).comp contMDiff_snd
  let K : Set ((S¹ × ℝ) × (S¹ × ℝ)) :=
    ((Set.univ : Set S¹) ×ˢ Metric.closedBall (0 : ℝ) 11) ×ˢ
      ((Set.univ : Set S¹) ×ˢ Metric.closedBall (0 : ℝ) 11)
  have hsupp : ∀ (t : ℝ) (z : (S¹ × ℝ) × (S¹ × ℝ)), z ∉ K → H z = 0 := fun _ z hz ↦ by
    have hnot : z.1.2 ∉ Metric.closedBall (0 : ℝ) 11 ∨ z.2.2 ∉ Metric.closedBall (0 : ℝ) 11 := by
      by_contra hboth; push Not at hboth
      exact hz ⟨⟨Set.mem_univ _, hboth.1⟩, ⟨Set.mem_univ _, hboth.2⟩⟩
    rcases hnot with h1 | h2
    · simp [H, b.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at h1; exact h1.le)]
    · simp [H, b.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at h2; exact h2.le)]
  let φ := timeDependentFlowOf (fun _ ↦ prodCylinderSymplecticForm.hamiltonianVectorField H) 0 1
  have hφ_ham : prodCylinderSymplecticForm.IsCompactlySupportedHamiltonianDiffeomorphism φ :=
    hnd.isCompactlySupportedHamiltonianDiffeomorphism_of_isCompact hH_smooth
      ((isCompact_univ.prod (isCompact_closedBall (0 : ℝ) 11)).prod
        (isCompact_univ.prod (isCompact_closedBall (0 : ℝ) 11))) hsupp
  have hX_smooth : ContMDiff (𝓘(ℝ, ℝ).prod ICyl2) (ICyl2).tangent 1
      (fun p : ℝ × (S¹ × ℝ) × (S¹ × ℝ) ↦
        (⟨p.2, prodCylinderSymplecticForm.hamiltonianVectorField H p.2⟩ :
          TangentBundle ICyl2 ((S¹ × ℝ) × (S¹ × ℝ)))) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH_smooth.of_le (by simp))
  have hXH₀ (z : (S¹ × ℝ) × (S¹ × ℝ)) :
      prodCylinderSymplecticForm.hamiltonianVectorField H₀ z =
        (((0 : ℝ), circleCosDeriv z.1.1), ((0 : ℝ), circleCosDeriv z.2.1)) := by
    have hX : prodCylinderSymplecticForm.IsHamiltonianVectorField H₀
        (fun w ↦ ((((0 : ℝ), circleCosDeriv w.1.1), ((0 : ℝ), circleCosDeriv w.2.1)) :
          TangentSpace ICyl2 w)) :=
      SmoothTwoForm.isHamiltonianVectorField_iff.2 fun w v ↦ by
        let u : TangentSpace ICyl2 w :=
          (((0 : ℝ), circleCosDeriv w.1.1), ((0 : ℝ), circleCosDeriv w.2.1))
        have hfd1 := ((hasMFDerivAt_circleCos w.1.1).neg).comp w
          ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := w.1)).comp w
            (hasMFDerivAt_fst (I := ICyl) (I' := ICyl) (x := w)))
        have hfd2 := (hasMFDerivAt_circleCos w.2.1).comp w
          ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := w.2)).comp w
            (hasMFDerivAt_snd (I := ICyl) (I' := ICyl) (x := w)))
        have hfd : HasMFDerivAt ICyl2 𝓘(ℝ) H₀ w _ := hfd1.sub hfd2
        rw [mvfderiv_apply_eq_mfderiv_apply, hfd.mfderiv]
        refine (eval₂_prodCylinderSymplecticForm w u v).trans ?_
        change (0 * v.1.2 - v.1.1 * circleCosDeriv w.1.1) +
            (0 * v.2.2 - v.2.1 * circleCosDeriv w.2.1) =
          -(circleCosDeriv w.1.1 * v.1.1) - circleCosDeriv w.2.1 * v.2.1
        ring
    exact congrFun (hnd.isHamiltonianVectorField_iff_eq.1 hX).symm z
  have hXH_eq (z : (S¹ × ℝ) × (S¹ × ℝ)) (h1 : z.1.2 ∈ Metric.ball (0 : ℝ) 10)
      (h2 : z.2.2 ∈ Metric.ball (0 : ℝ) 10) :
      prodCylinderSymplecticForm.hamiltonianVectorField H z =
        (((0 : ℝ), circleCosDeriv z.1.1), ((0 : ℝ), circleCosDeriv z.2.1)) := by
    have hev : H =ᶠ[𝓝 z] H₀ := Filter.eventually_of_mem
      (((isOpen_univ.prod Metric.isOpen_ball).prod (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds
        ⟨⟨Set.mem_univ _, h1⟩, ⟨Set.mem_univ _, h2⟩⟩) fun w hw ↦ by
        simp [H, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw.1.2),
          b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw.2.2)]
    exact (hev.hamiltonianVectorField_eq prodCylinderSymplecticForm).trans (hXH₀ z)
  refine ⟨φ, hφ_ham, fun q ↦ ?_⟩
  let γ : ℝ → (S¹ × ℝ) × (S¹ × ℝ) :=
    fun s ↦ ((q.1, s * circleCosDeriv q.1), (q.2, s * circleCosDeriv q.2))
  have hγ_ode (u : ℝ) (hu : u ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4)) :
      HasMFDerivAt 𝓘(ℝ) ICyl2 γ u
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (prodCylinderSymplecticForm.hamiltonianVectorField H (γ u))) := by
    rw [hXH_eq (γ u) (mul_circleCosDeriv_mem_ball q.1 hu) (mul_circleCosDeriv_mem_ball q.2 hu)]
    have mk (a : S¹) : HasMFDerivAt 𝓘(ℝ) ICyl (fun s : ℝ ↦ (a, s * circleCosDeriv a)) u _ :=
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) a u).prodMk
        (((hasDerivAt_id u).mul_const (circleCosDeriv a)).hasFDerivAt.hasMFDerivAt)
    exact ((mk q.1).prodMk (mk q.2)).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ by
      let r' : ℝ := r
      exact Prod.ext
        (Prod.ext (by change (0 : ℝ) = r' • (0 : ℝ); simp)
          (by
            change r' * (1 * circleCosDeriv q.1) = r' • circleCosDeriv q.1
            simp [smul_eq_mul]))
        (Prod.ext (by change (0 : ℝ) = r' • (0 : ℝ); simp)
          (by
            change r' * (1 * circleCosDeriv q.2) = r' • circleCosDeriv q.2
            simp [smul_eq_mul])))
  simpa [φ, γ] using timeDependentFlowOf_eq_of_hasMFDerivAt hX_smooth (s := 0) (t := 1)
    (a := -1 / 4) (b := 5 / 4) hγ_ode ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- **Base case (under standard Lean axioms) 2 ($T^2 \times \{0\} \subset (S^1 \times \mathbb{R})^2$
with product
cosine Morse perturbation).** The compactly supported Hamiltonian
$H((q_1, p_1), (q_2, p_2)) = b(p_1) b(p_2)(-\cos(2\pi q_1) - \cos(2\pi q_2))$ generates a compactly
supported Hamiltonian diffeomorphism $\varphi$ of $((S^1 \times \mathbb{R})^2,
\sigma_{\mathrm{prod}})$ meeting $T^2 \times \{0\}$ transversely in at least
$4 = \sum_{i = 0}^{2} b_i(T^2; \mathbb{Z}/2)$ points. -/
theorem exists_compactlySupportedHamiltonian_prodCylinder_morse_bound :
    ∃ φ : (S¹ × ℝ) × (S¹ × ℝ) → (S¹ × ℝ) × (S¹ × ℝ),
      prodCylinderSymplecticForm.IsCompactlySupportedHamiltonianDiffeomorphism φ ∧
      AreTransverseMaps I2 I2 ICyl2 prodCylinderZeroSection (φ ∘ prodCylinderZeroSection) ∧
      (totalBettiNumber (ZMod 2) (S¹ × S¹) 2 : ℕ∞) ≤
        (Set.range prodCylinderZeroSection ∩ φ '' Set.range prodCylinderZeroSection).encard := by
  obtain ⟨φ, hφ_ham, hφ_on⟩ := exists_compactlySupportedHamiltonian_prodCylinder_morse_flow
  have htrans : AreTransverseMaps I2 I2 ICyl2 prodCylinderZeroSection
      (φ ∘ prodCylinderZeroSection) := by
    rw [areTransverseMaps_iff]
    intro q₁ q₂ hq
    have hcomp_eq : φ ∘ prodCylinderZeroSection =
        fun q : S¹ × S¹ ↦ ((q.1, circleCosDeriv q.1), (q.2, circleCosDeriv q.2)) := funext hφ_on
    have hzero1 : circleCosDeriv q₂.1 = 0 :=
      (congrArg (fun p : (S¹ × ℝ) × (S¹ × ℝ) ↦ p.1.2) (hq.trans (congrFun hcomp_eq q₂))).symm
    have hzero2 : circleCosDeriv q₂.2 = 0 :=
      (congrArg (fun p : (S¹ × ℝ) × (S¹ × ℝ) ↦ p.2.2) (hq.trans (congrFun hcomp_eq q₂))).symm
    obtain ⟨lam₁, hlam₁, hder_s1⟩ := exists_ne_zero_hasMFDerivAt_circleCosDeriv hzero1
    obtain ⟨lam₂, hlam₂, hder_s2⟩ := exists_ne_zero_hasMFDerivAt_circleCosDeriv hzero2
    have hder1 : HasMFDerivAt I2 ICyl2 prodCylinderZeroSection q₁
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) :
            TangentSpace I2 q₁ →L[ℝ] TangentSpace ICyl2 (prodCylinderZeroSection q₁)) :=
      (((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := q₁)).prodMk
          (hasMFDerivAt_const (0 : ℝ) q₁)).prodMk
        ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := q₁)).prodMk
          (hasMFDerivAt_const (0 : ℝ) q₁))).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hder2 : HasMFDerivAt I2 ICyl2 (φ ∘ prodCylinderZeroSection) q₂
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lam₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (lam₂ • ContinuousLinearMap.snd ℝ ℝ ℝ))) :
            TangentSpace I2 q₂ →L[ℝ] TangentSpace ICyl2 ((φ ∘ prodCylinderZeroSection) q₂)) := by
      rw [hcomp_eq]
      exact (((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := q₂)).prodMk
          (hder_s1.comp q₂ (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := q₂)))).prodMk
        ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := q₂)).prodMk
          (hder_s2.comp q₂ (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := q₂))))).congr_mfderiv
        (ContinuousLinearMap.ext fun v ↦ by
          let v' : ℝ × ℝ := v
          exact Prod.ext
            (Prod.ext rfl (by change lam₁ * v'.1 = lam₁ * v'.1; rfl))
            (Prod.ext rfl (by change lam₂ * v'.2 = lam₂ * v'.2; rfl)))
    rw [hder1.mfderiv, hder2.mfderiv]
    refine top_unique fun ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩⟩ _ ↦ ?_
    rw [show ((a₁, c₁), (a₂, c₂)) =
        ((a₁ - c₁ / lam₁, (0 : ℝ)), (a₂ - c₂ / lam₂, (0 : ℝ))) +
          ((c₁ / lam₁, c₁), (c₂ / lam₂, c₂)) from
      Prod.ext (Prod.ext (by dsimp; ring) (by dsimp; ring))
        (Prod.ext (by dsimp; ring) (by dsimp; ring))]
    exact Submodule.add_mem_sup ⟨(a₁ - c₁ / lam₁, a₂ - c₂ / lam₂), rfl⟩
      ⟨(c₁ / lam₁, c₂ / lam₂), Prod.ext
        (Prod.ext rfl (by change lam₁ * (c₁ / lam₁) = c₁; exact mul_div_cancel₀ c₁ hlam₁))
        (Prod.ext rfl (by change lam₂ * (c₂ / lam₂) = c₂; exact mul_div_cancel₀ c₂ hlam₂))⟩
  refine ⟨φ, hφ_ham, htrans, ?_⟩
  rw [totalBettiNumber_torusTwo_zmod_two]
  let half : S¹ := ((1 / 2 : ℝ) : S¹)
  have h0ne : (0 : S¹) ≠ half := zero_ne_half_addCircle
  let pts : Bool × Bool → (S¹ × ℝ) × (S¹ × ℝ) := fun b ↦
    ((if b.1 then half else 0, 0), (if b.2 then half else 0, 0))
  have hpts_inj : Function.Injective pts := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ by
    have h1 := congrArg (fun p : (S¹ × ℝ) × (S¹ × ℝ) ↦ p.1.1) h
    have h2 := congrArg (fun p : (S¹ × ℝ) × (S¹ × ℝ) ↦ p.2.1) h
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [pts, h0ne, h0ne.symm] at h1 h2 ⊢
  have hpts_sub : Set.range pts ⊆
      Set.range prodCylinderZeroSection ∩ φ '' Set.range prodCylinderZeroSection := by
    rintro _ ⟨⟨b₁, b₂⟩, rfl⟩
    let q : S¹ × S¹ := (if b₁ then half else 0, if b₂ then half else 0)
    have hcd : ∀ b : Bool, circleCosDeriv (if b then half else 0) = 0 := fun b ↦ by
      cases b
      · change circleCosDeriv ((0 : ℝ) : S¹) = 0; rw [circleCosDeriv_coe]; simp
      · change circleCosDeriv ((1 / 2 : ℝ) : S¹) = 0
        rw [circleCosDeriv_coe, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
        ring
    refine ⟨⟨q, rfl⟩, ⟨pts (b₁, b₂), ⟨q, rfl⟩, ?_⟩⟩
    change φ ((q.1, 0), (q.2, 0)) = ((q.1, 0), (q.2, 0))
    rw [hφ_on, hcd b₁, hcd b₂]
  calc (4 : ℕ∞) = (Set.univ : Set (Bool × Bool)).encard := by simp
    _ = (Set.range pts).encard := by
        rw [← Set.image_univ, hpts_inj.encard_image]
    _ ≤ (Set.range prodCylinderZeroSection ∩ φ '' Set.range prodCylinderZeroSection).encard :=
        Set.encard_le_encard hpts_sub

/-- **Sharpness (under standard Lean axioms) counterexample 3 (Hamiltonian exactness of $\varphi$
cannot be dropped).**
On the Liouville completion $(S^1 \times \mathbb{R}, \sigma_{\mathrm{cyl}}, -\theta_1)$, the
vertical momentum shift $\psi_1(q, p) = (q, p + 1)$ is a symplectomorphism (not exact symplectic)
that displaces the compact exact Lagrangian zero section $S^1 \times \{0\}$. -/
theorem disjoint_cylinderZeroSection_cylinderMomentumShift :
    PaperLib.Symplectic.cylinderMomentumShift (1 : ℝ) 1 ∈
      SmoothForm.diffeomorphStabilizer cylinderSymplecticForm ∧
    PaperLib.Symplectic.cylinderMomentumShift (1 : ℝ) 1 ∉
      PaperLib.Symplectic.exactSymplectomorphismSubgroup
        (PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)) ∧
    Disjoint (Set.range cylinderZeroSection)
      ((PaperLib.Symplectic.cylinderMomentumShift (1 : ℝ) 1) ''
        Set.range cylinderZeroSection) := by
  refine ⟨by rw [cylinderSymplecticForm_def]
             exact PaperLib.Symplectic.cylinderMomentumShift_mem_diffeomorphStabilizer (1 : ℝ) 1,
    by rw [PaperLib.Symplectic.cylinderMomentumShift_mem_exactSymplectomorphismSubgroup_iff]
       exact one_ne_zero,
    Set.disjoint_left.2 ?_⟩
  rintro _ ⟨q₁, rfl⟩ ⟨_, ⟨q₂, rfl⟩, h⟩
  have h2 := congrArg Prod.snd h
  simp [cylinderZeroSection_apply, PaperLib.Symplectic.cylinderMomentumShift_apply] at h2

end ProdCylinderModel

end TauCeti

end
