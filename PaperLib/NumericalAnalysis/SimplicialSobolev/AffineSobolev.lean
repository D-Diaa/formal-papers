module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.ReferenceSobolev
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import PaperLib.NumericalAnalysis.SimplicialSobolev.HDivSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp

/-!
# Invertible Affine Pullback and Two-Sided Sobolev Seminorm Scaling on Planar Domains

Develops the invertible affine Sobolev pullback operator and two-sided `sobolevSeminorm` scaling
estimates on `EuclideanSpace ℝ (Fin 2)` (`Vec2`):

1. **Affine change of variables and polynomial pullback**: smoothness of `Φ : Vec2 ≃ᵃ[ℝ] Vec2`,
   boundedness of affine preimages, invariance of `Module.polyFunSubmodule Vec2 k` under
   precomposition (`comp_affineEquiv_mem_polyFunSubmodule`, `compAffineEquivPolyEquiv`), and
   `TauCeti.Wkp.IsChangeOfVariables` with sharp constants `‖Φ.linear.toContinuousLinearMap‖` and
   `|LinearMap.det Φ.linear|`.
2. **Invertible affine `W^{m, 2}` pullback (`compAffineEquivWkpL`)**: bounded linear pullback
   `W^{m, 2}(V) →L[ℝ] W^{m, 2}(U)` and Banach isomorphism `compAffineEquivWkpCLE` when
   `(U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)`, with a.e. evaluation, uniqueness characterization,
   compatibility with `Wkp.lowerOrder`, `lowerOrderN`, `Wkp.firstOrder`, and `W1p.gradient` (via
   `Φ.linear.toContinuousLinearMap.adjoint`), functoriality, and polynomial compatibility.
3. **Two-sided operator-norm and shape-regular `sobolevSeminorm` scaling**: forward and reverse
   `H^r` seminorm inequalities (`0 ≤ r ≤ m`), explicit scaling constant `triangleScaleConst σ r`,
   and a scaled right-triangle non-vacuity witness for every `h > 0`.

## Main declarations

* `FiniteElement.SimplicialSobolev.contDiff_affineEquiv`, `preimage_symm_of_eq_preimage`,
  `isBounded_preimage_affineEquiv`, `comp_affineEquiv_mem_polyFunSubmodule`,
  `compAffineEquivPolyEquiv`, `isChangeOfVariables_affineEquiv`.
* `FiniteElement.SimplicialSobolev.compAffineEquivWkpL`, `value_compAffineEquivWkpL_ae`,
  `compAffineEquivWkpL_eq_iff`, `lowerOrder_compAffineEquivWkpL`,
  `lowerOrderN_compAffineEquivWkpL`, `firstOrder_compAffineEquivWkpL`,
  `gradient_compAffineEquivWkpL_one_ae`, `gradient_firstOrder_compAffineEquivWkpL_ae`,
  `gradient_lowerOrderN_compAffineEquivWkpL_ae`, `compAffineEquivWkpL_refl`,
  `compAffineEquivWkpL_trans`, `compAffineEquivWkpL_symm_apply`, `compAffineEquivWkpCLE`,
  `compAffineEquivWkpL_smoothToWkp`, `compAffineEquivWkpL_polyFunToWkpLM`.
* `FiniteElement.SimplicialSobolev.sobolevSeminorm_compAffineEquivWkpL_le`,
  `sobolevSeminorm_compAffineEquivWkpL_le_rpow`, `sobolevSeminorm_le_compAffineEquivWkpL`,
  `triangleScaleConst`, `triangleScaleConst_pos`,
  `sobolevSeminorm_compAffineEquivWkpL_le_triangleScaleConst`,
  `sobolevSeminorm_compAffineEquivWkpL_le_triangleScaleConst_inv`,
  `sobolevSeminorm_le_triangleScaleConst_compAffineEquivWkpL`,
  `triangleScaleConst_inv_le_sobolevSeminorm_compAffineEquivWkpL`,
  `sobolevSeminorm_compAffineEquivWkpL_shapeRegular_bounds`,
  `exists_shapeRegular_affine_scaling_witness`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Affine Equivalence Preliminaries and Polynomial Pullback -/

section AffineChangeOfVariables

private lemma affineEquiv_apply_eq_linear_add (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (x : Vec2) :
    Φ x = Φ.linear.toContinuousLinearEquiv x + Φ 0 := by
  simpa [vadd_eq_add] using Φ.map_vadd (0 : Vec2) x

private lemma affineEquiv_eq_linear_add (Φ : Vec2 ≃ᵃ[ℝ] Vec2) :
    (Φ : Vec2 → Vec2) = fun x ↦ Φ.linear.toContinuousLinearMap x + Φ 0 :=
  funext (affineEquiv_apply_eq_linear_add Φ)

/-- Every invertible affine equivalence `Φ : Vec2 ≃ᵃ[ℝ] Vec2` is smooth (`C^∞`). -/
theorem contDiff_affineEquiv (Φ : Vec2 ≃ᵃ[ℝ] Vec2) : ContDiff ℝ (⊤ : ℕ∞) (Φ : Vec2 → Vec2) := by
  rw [affineEquiv_eq_linear_add Φ]; exact Φ.linear.toContinuousLinearMap.contDiff.add contDiff_const

private lemma fderiv_affineEquiv (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (x : Vec2) :
    fderiv ℝ (Φ : Vec2 → Vec2) x = Φ.linear.toContinuousLinearMap := by
  rw [affineEquiv_eq_linear_add Φ, fderiv_add_const,
    ContinuousLinearMap.fderiv Φ.linear.toContinuousLinearMap]

private lemma qmp_affineEquiv_restrict {U V : Opens Vec2} (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) :
    QuasiMeasurePreserving Φ (volume.restrict (U : Set Vec2)) (volume.restrict (V : Set Vec2)) := by
  have heq : (Φ : Vec2 → Vec2) = fun x ↦ Φ.linear.toContinuousLinearEquiv x + Φ 0 :=
    funext (affineEquiv_apply_eq_linear_add Φ)
  rw [heq]; exact qmp_affine_restrict Φ.linear.toContinuousLinearEquiv (Φ 0) (heq ▸ hUV)

/-- Symmetric preimage relation: `s = Φ ⁻¹' t` implies `t = Φ.symm ⁻¹' s`. -/
theorem preimage_symm_of_eq_preimage (Φ : Vec2 ≃ᵃ[ℝ] Vec2) {s t : Set Vec2} (hst : s = Φ ⁻¹' t) :
    t = Φ.symm ⁻¹' s := by ext y; rw [hst, mem_preimage, mem_preimage, Φ.apply_symm_apply]

/-- Preimage of any bounded set in `Vec2` under an invertible affine equivalence `Φ` is bounded. -/
theorem isBounded_preimage_affineEquiv (Φ : Vec2 ≃ᵃ[ℝ] Vec2) {s : Set Vec2} (hs : IsBounded s) :
    IsBounded (Φ ⁻¹' s) := by
  have himg : Φ ⁻¹' s = Φ.symm '' s := Set.ext fun x ↦
    ⟨fun hx ↦ ⟨Φ x, hx, Φ.symm_apply_apply x⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy⟩
  rw [himg, affineEquiv_eq_linear_add Φ.symm]
  exact (Φ.symm.linear.toContinuousLinearMap.lipschitzWith.add
    (LipschitzWith.const (Φ.symm 0))).isBounded_image hs

/-- Precomposing any polynomial in `Module.polyFunSubmodule Vec2 k` with `Φ : Vec2 ≃ᵃ[ℝ] Vec2`
preserves `Module.polyFunSubmodule Vec2 k`. -/
theorem comp_affineEquiv_mem_polyFunSubmodule {k : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (Φ : Vec2 ≃ᵃ[ℝ] Vec2) :
    q ∘ Φ ∈ Module.polyFunSubmodule Vec2 k := by
  let e : Vec2 ≃ᵃ[ℝ] (Fin 2 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv
  obtain ⟨p, hp, hqp⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hq
  exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (Φ.trans e)).mpr ⟨p, hp, fun x ↦ hqp (Φ x)⟩

/-- Linear automorphism of `Module.polyFunSubmodule Vec2 k` given by `q ↦ q ∘ Φ`. -/
def compAffineEquivPolyEquiv (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (k : ℕ) :
    Module.polyFunSubmodule Vec2 k ≃ₗ[ℝ] Module.polyFunSubmodule Vec2 k where
  toFun q := ⟨q.1 ∘ Φ, comp_affineEquiv_mem_polyFunSubmodule q.2 Φ⟩
  invFun q := ⟨q.1 ∘ Φ.symm, comp_affineEquiv_mem_polyFunSubmodule q.2 Φ.symm⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compAffineEquivPolyEquiv_def (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (k : ℕ)
    (q : Module.polyFunSubmodule Vec2 k) :
    compAffineEquivPolyEquiv Φ k q = ⟨q.1 ∘ Φ, comp_affineEquiv_mem_polyFunSubmodule q.2 Φ⟩ := by
  rfl

@[simp, grind =] theorem coe_compAffineEquivPolyEquiv_apply (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (k : ℕ)
    (q : Module.polyFunSubmodule Vec2 k) : (compAffineEquivPolyEquiv Φ k q : Vec2 → ℝ) = q.1 ∘ Φ :=
  by rfl

@[simp, grind =] theorem coe_compAffineEquivPolyEquiv_symm_apply (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (k : ℕ)
    (q : Module.polyFunSubmodule Vec2 k) :
    ((compAffineEquivPolyEquiv Φ k).symm q : Vec2 → ℝ) = q.1 ∘ Φ.symm := by rfl

/-- Any `Φ : Vec2 ≃ᵃ[ℝ] Vec2` with `(U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)` satisfies
`TauCeti.Wkp.IsChangeOfVariables` at every order `m` with constants
`‖Φ.linear.toContinuousLinearMap‖` and `|LinearMap.det Φ.linear|`. -/
theorem isChangeOfVariables_affineEquiv {U V : Opens Vec2} (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (m : ℕ) :
    TauCeti.Wkp.IsChangeOfVariables m U V Φ
      ‖Φ.linear.toContinuousLinearMap‖ |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| where
  contDiffOn := ((contDiff_affineEquiv Φ).of_le (by simp)).contDiffOn
  differentiableOn := ((contDiff_affineEquiv Φ).differentiable (by simp)).differentiableOn
  injOn := Φ.injective.injOn
  mapsTo := hUV ▸ Set.mapsTo_preimage Φ (V : Set Vec2)
  norm_iteratedFDeriv_le i hi _ x _ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi; rw [← norm_iteratedFDeriv_fderiv]
    have hd : fderiv ℝ (Φ : Vec2 → Vec2) = fun _ ↦ Φ.linear.toContinuousLinearMap :=
      funext (fderiv_affineEquiv Φ)
    rcases n with _ | n
    · simp [hd]
    · rw [hd, iteratedFDeriv_const_of_ne n.succ_ne_zero]; simp
  pos := abs_pos.mpr (det_linear_ne_zero Φ)
  le_abs_det x _ := by rw [fderiv_affineEquiv Φ]; exact le_rfl

end AffineChangeOfVariables

/-! ### 2. Invertible Affine Pullback on `Wkp` (`compAffineEquivWkpL`) -/

section AffineWkpPullback

variable {U V W : Opens Vec2}

/-- Bounded linear Sobolev pullback `W^{m, 2}(V) →L[ℝ] W^{m, 2}(U)` along `Φ : Vec2 ≃ᵃ[ℝ] Vec2`
satisfying `(U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)`. -/
def compAffineEquivWkpL (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2))
    (m : ℕ) : TauCeti.Wkp volume V 2 m →L[ℝ] TauCeti.Wkp volume U 2 m :=
  TauCeti.Wkp.compL (isChangeOfVariables_affineEquiv Φ hUV m) (by simp)

theorem compAffineEquivWkpL_def (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2))
    (m : ℕ) : compAffineEquivWkpL Φ hUV m =
      TauCeti.Wkp.compL (isChangeOfVariables_affineEquiv Φ hUV m) (by simp) := by rfl

/-- Almost-everywhere evaluation of `TauCeti.Wkp.value m (compAffineEquivWkpL Φ hUV m u)` on `U`. -/
theorem value_compAffineEquivWkpL_ae (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (m : ℕ) (u : TauCeti.Wkp volume V 2 m) :
    (TauCeti.Wkp.value m (compAffineEquivWkpL Φ hUV m u) : Vec2 → ℝ) =ᵐ[
      volume.restrict (U : Set Vec2)] fun x ↦ TauCeti.Wkp.value m u (Φ x) :=
  TauCeti.Wkp.value_compL_ae (isChangeOfVariables_affineEquiv Φ hUV m) (by simp) u

/-- Characterization of `compAffineEquivWkpL Φ hUV m u` via almost-everywhere equality on `U`. -/
theorem compAffineEquivWkpL_eq_iff (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (m : ℕ)
    (u : TauCeti.Wkp volume V 2 m) (w : TauCeti.Wkp volume U 2 m) :
    compAffineEquivWkpL Φ hUV m u = w ↔
      (TauCeti.Wkp.value m w : Vec2 → ℝ) =ᵐ[volume.restrict (U : Set Vec2)]
        fun x ↦ TauCeti.Wkp.value m u (Φ x) :=
  TauCeti.Wkp.compL_eq_iff (isChangeOfVariables_affineEquiv Φ hUV m) (by simp) u w

/-- Compatibility of `compAffineEquivWkpL` with `TauCeti.Wkp.lowerOrder`. -/
theorem lowerOrder_compAffineEquivWkpL (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (m : ℕ) (u : TauCeti.Wkp volume V 2 (m + 1)) :
    TauCeti.Wkp.lowerOrder m (compAffineEquivWkpL Φ hUV (m + 1) u) =
      compAffineEquivWkpL Φ hUV m (TauCeti.Wkp.lowerOrder m u) := by
  refine ((compAffineEquivWkpL_eq_iff Φ hUV m _ _).mpr ?_).symm
  filter_upwards [value_compAffineEquivWkpL_ae Φ hUV (m + 1) u] with x hx
  rw [← TauCeti.Wkp.value_succ, hx, TauCeti.Wkp.value_succ]

/-- Compatibility of `compAffineEquivWkpL` with iterated order-lowering `lowerOrderN`. -/
@[simp, grind =] theorem lowerOrderN_compAffineEquivWkpL (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {r m : ℕ} (hrm : r ≤ m)
    (u : TauCeti.Wkp volume V 2 m) :
    lowerOrderN U hrm (compAffineEquivWkpL Φ hUV m u) =
      compAffineEquivWkpL Φ hUV r (lowerOrderN V hrm u) := by
  refine ((compAffineEquivWkpL_eq_iff Φ hUV r _ _).mpr ?_).symm
  filter_upwards [value_compAffineEquivWkpL_ae Φ hUV m u] with x hx
  rw [value_lowerOrderN, hx, value_lowerOrderN]

/-- Compatibility of `compAffineEquivWkpL` with `TauCeti.Wkp.firstOrder`. -/
theorem firstOrder_compAffineEquivWkpL (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (k : ℕ) (u : TauCeti.Wkp volume V 2 (k + 1)) :
    TauCeti.Wkp.firstOrder k (compAffineEquivWkpL Φ hUV (k + 1) u) =
      compAffineEquivWkpL Φ hUV 1 (TauCeti.Wkp.firstOrder k u) := by
  refine ((compAffineEquivWkpL_eq_iff Φ hUV 1 _ _).mpr ?_).symm
  filter_upwards [value_compAffineEquivWkpL_ae Φ hUV (k + 1) u] with x hx
  rw [TauCeti.Wkp.value_one (TauCeti.Wkp.firstOrder k _), TauCeti.Wkp.value_firstOrder, hx,
    TauCeti.Wkp.value_one (TauCeti.Wkp.firstOrder k u), TauCeti.Wkp.value_firstOrder]

/-- **Adjoint chain rule for first-order weak gradients**: `∇(compAffineEquivWkpL Φ hUV 1 u)`
equals `x ↦ Φ.linear.toContinuousLinearMap.adjoint (∇u(Φ x))` a.e. on `U`. -/
theorem gradient_compAffineEquivWkpL_one_ae (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (u : TauCeti.Wkp volume V 2 1) :
    TauCeti.W1p.gradient (compAffineEquivWkpL Φ hUV 1 u) =ᵐ[volume.restrict (U : Set Vec2)]
      fun x ↦ Φ.linear.toContinuousLinearMap.adjoint (TauCeti.W1p.gradient u (Φ x)) := by
  let h := isChangeOfVariables_affineEquiv Φ hUV 1
  have hfo := TauCeti.Wkp.firstOrder_compL (mu := volume) (p := 2) h (by simp) u
  rw [TauCeti.Wkp.firstOrder_zero, TauCeti.Wkp.firstOrder_zero,
    ← compAffineEquivWkpL_def Φ hUV 1] at hfo
  rw [hfo]
  filter_upwards [TauCeti.W1p.gradient_compL_ae Φ (by simp) h.differentiableOn h.injOn
    h.mapsTo h.norm_fderiv_le h.pos h.le_abs_det u] with x hx
  rw [hx, fderiv_affineEquiv Φ]

/-- **Adjoint chain rule for `TauCeti.Wkp.firstOrder` weak gradients**. -/
theorem gradient_firstOrder_compAffineEquivWkpL_ae (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (k : ℕ) (u : TauCeti.Wkp volume V 2 (k + 1)) :
    TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k (compAffineEquivWkpL Φ hUV (k + 1) u)) =ᵐ[
      volume.restrict (U : Set Vec2)] fun x ↦ Φ.linear.toContinuousLinearMap.adjoint
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u) (Φ x)) := by
  rw [firstOrder_compAffineEquivWkpL]; exact gradient_compAffineEquivWkpL_one_ae Φ hUV _

/-- **Adjoint chain rule for `lowerOrderN` weak gradients (`1 ≤ m`)**. -/
theorem gradient_lowerOrderN_compAffineEquivWkpL_ae (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {m : ℕ} (hm : 1 ≤ m)
    (u : TauCeti.Wkp volume V 2 m) :
    TauCeti.W1p.gradient (lowerOrderN U hm (compAffineEquivWkpL Φ hUV m u)) =ᵐ[
      volume.restrict (U : Set Vec2)] fun x ↦ Φ.linear.toContinuousLinearMap.adjoint
        (TauCeti.W1p.gradient (lowerOrderN V hm u) (Φ x)) := by
  rw [lowerOrderN_compAffineEquivWkpL]; exact gradient_compAffineEquivWkpL_one_ae Φ hUV _

/-- Identity functoriality of `compAffineEquivWkpL` along `AffineEquiv.refl ℝ Vec2`. -/
@[simp, grind =] theorem compAffineEquivWkpL_refl
    (hU : (U : Set Vec2) = (AffineEquiv.refl ℝ Vec2) ⁻¹' (U : Set Vec2)) (m : ℕ)
    (u : TauCeti.Wkp volume U 2 m) : compAffineEquivWkpL (AffineEquiv.refl ℝ Vec2) hU m u = u :=
  (compAffineEquivWkpL_eq_iff (AffineEquiv.refl ℝ Vec2) hU m u u).mpr Filter.EventuallyEq.rfl

/-- Composition functoriality: pulling back along `Φ₂` then `Φ₁` equals pulling back along
`Φ₁.trans Φ₂`. -/
theorem compAffineEquivWkpL_trans (Φ₁ Φ₂ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ₁ ⁻¹' (V : Set Vec2)) (hVW : (V : Set Vec2) = Φ₂ ⁻¹' (W : Set Vec2))
    (hUW : (U : Set Vec2) = (Φ₁.trans Φ₂) ⁻¹' (W : Set Vec2)) (m : ℕ)
    (u : TauCeti.Wkp volume W 2 m) :
    compAffineEquivWkpL Φ₁ hUV m (compAffineEquivWkpL Φ₂ hVW m u) =
      compAffineEquivWkpL (Φ₁.trans Φ₂) hUW m u := by
  change TauCeti.Wkp.compL (isChangeOfVariables_affineEquiv Φ₁ hUV m) (by simp)
      (TauCeti.Wkp.compL (isChangeOfVariables_affineEquiv Φ₂ hVW m) (by simp) u) =
    TauCeti.Wkp.compL (isChangeOfVariables_affineEquiv (Φ₁.trans Φ₂) hUW m) (by simp) u
  exact TauCeti.Wkp.compL_comp (isChangeOfVariables_affineEquiv Φ₂ hVW m)
    (isChangeOfVariables_affineEquiv Φ₁ hUV m)
    (isChangeOfVariables_affineEquiv (Φ₁.trans Φ₂) hUW m) (by simp) u

/-- Inverse cancellation: pulling back along `Φ` and then `Φ.symm` recovers `u`. -/
@[simp, grind =] theorem compAffineEquivWkpL_symm_apply (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2))
    (hVU : (V : Set Vec2) = Φ.symm ⁻¹' (U : Set Vec2)) (m : ℕ) (u : TauCeti.Wkp volume V 2 m) :
    compAffineEquivWkpL Φ.symm hVU m (compAffineEquivWkpL Φ hUV m u) = u := by
  change TauCeti.Wkp.compL (isChangeOfVariables_affineEquiv Φ.symm hVU m) (by simp)
      (TauCeti.Wkp.compL (isChangeOfVariables_affineEquiv Φ hUV m) (by simp) u) = u
  exact TauCeti.Wkp.compL_compL_of_rightInvOn (isChangeOfVariables_affineEquiv Φ hUV m)
    (isChangeOfVariables_affineEquiv Φ.symm hVU m) (fun y _ ↦ Φ.apply_symm_apply y) (by simp) u

/-- Inverse cancellation: pulling back along `Φ.symm` and then `Φ` recovers `w`. -/
@[grind =] theorem compAffineEquivWkpL_apply_symm (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2))
    (hVU : (V : Set Vec2) = Φ.symm ⁻¹' (U : Set Vec2)) (m : ℕ) (w : TauCeti.Wkp volume U 2 m) :
    compAffineEquivWkpL Φ hUV m (compAffineEquivWkpL Φ.symm hVU m w) = w :=
  compAffineEquivWkpL_symm_apply Φ.symm hVU hUV m w

/-- Banach-space isomorphism `W^{m, 2}(V) ≃L[ℝ] W^{m, 2}(U)` induced by `Φ : Vec2 ≃ᵃ[ℝ] Vec2`. -/
def compAffineEquivWkpCLE (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2))
    (m : ℕ) : TauCeti.Wkp volume V 2 m ≃L[ℝ] TauCeti.Wkp volume U 2 m :=
  ContinuousLinearEquiv.equivOfInverse (compAffineEquivWkpL Φ hUV m)
    (compAffineEquivWkpL Φ.symm (preimage_symm_of_eq_preimage Φ hUV) m)
    (compAffineEquivWkpL_symm_apply Φ hUV (preimage_symm_of_eq_preimage Φ hUV) m)
    (compAffineEquivWkpL_apply_symm Φ hUV (preimage_symm_of_eq_preimage Φ hUV) m)

@[simp, grind =] theorem compAffineEquivWkpCLE_apply (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (m : ℕ) (u : TauCeti.Wkp volume V 2 m) :
    compAffineEquivWkpCLE Φ hUV m u = compAffineEquivWkpL Φ hUV m u := by rfl

@[simp, grind =] theorem compAffineEquivWkpCLE_symm_apply (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (m : ℕ) (w : TauCeti.Wkp volume U 2 m) :
    (compAffineEquivWkpCLE Φ hUV m).symm w =
      compAffineEquivWkpL Φ.symm (preimage_symm_of_eq_preimage Φ hUV) m w := by rfl

/-- Compatibility of `compAffineEquivWkpL` with smooth embeddings `smoothToWkp`. -/
@[grind =] theorem compAffineEquivWkpL_smoothToWkp (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (hUb : IsBounded (U : Set Vec2))
    (hVb : IsBounded (V : Set Vec2)) (m : ℕ) (f : Vec2 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    compAffineEquivWkpL Φ hUV m (smoothToWkp V hVb m f hf) =
      smoothToWkp U hUb m (f ∘ Φ) (hf.comp (contDiff_affineEquiv Φ)) := by
  refine (compAffineEquivWkpL_eq_iff Φ hUV m _ _).mpr ?_
  filter_upwards [value_smoothToWkp_ae U hUb m (f ∘ Φ) (hf.comp (contDiff_affineEquiv Φ)),
    (qmp_affineEquiv_restrict Φ hUV).ae (value_smoothToWkp_ae V hVb m f hf)] with x hxU hxV
  exact hxU.trans hxV.symm

/-- Compatibility of `compAffineEquivWkpL` with canonical polynomial embeddings `polyFunToWkpLM`. -/
@[grind =] theorem compAffineEquivWkpL_polyFunToWkpLM (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) (hUb : IsBounded (U : Set Vec2))
    (hVb : IsBounded (V : Set Vec2)) (m k : ℕ) (q : Module.polyFunSubmodule Vec2 k) :
    compAffineEquivWkpL Φ hUV m (polyFunToWkpLM V hVb m k q) =
      polyFunToWkpLM U hUb m k ⟨q.1 ∘ Φ, comp_affineEquiv_mem_polyFunSubmodule q.2 Φ⟩ := by
  rw [polyFunToWkpLM_def, polyFunToWkpLM_def, compAffineEquivWkpL_smoothToWkp Φ hUV hUb hVb m q.1]

end AffineWkpPullback

/-! ### 3. Two-Sided Operator-Norm `sobolevSeminorm` Bounds -/

section SobolevSeminormAffineBounds

variable {U V : Opens Vec2}

private lemma eLpNorm_iteratedFDeriv_comp_affineEquiv_le (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (f : Vec2 → ℝ)
    (s : Set Vec2) (r : ℕ)
    (hm : AEStronglyMeasurable (iteratedFDeriv ℝ r (f ∘ Φ)) (volume.restrict (Φ ⁻¹' s))) :
    eLpNorm (iteratedFDeriv ℝ r (f ∘ Φ)) 2 (volume.restrict (Φ ⁻¹' s)) ≤
      ENNReal.ofReal (‖Φ.linear.toContinuousLinearMap‖ ^ r) *
        (ENNReal.ofReal |(LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^
          ((1 : ℝ≥0∞) / 2).toReal * eLpNorm (iteratedFDeriv ℝ r f) 2 (volume.restrict s)) := by
  let e : Vec2 ≃L[ℝ] Vec2 := Φ.linear.toContinuousLinearEquiv
  let c : Vec2 := Φ 0
  have hΦ : (Φ : Vec2 → Vec2) = fun x ↦ e x + c := funext (affineEquiv_apply_eq_linear_add Φ)
  have hcomp : f ∘ Φ = (fun y ↦ f (y + c)) ∘ e := by ext x; rw [Function.comp_apply, hΦ]; rfl
  have hpre : Φ ⁻¹' s = e ⁻¹' ((fun y ↦ y + c) ⁻¹' s) := by rw [hΦ]; rfl
  have hstep := e.eLpNorm_iteratedFDeriv_comp_right_restrict_preimage_le volume
    (fun y ↦ f (y + c)) (s := (fun y ↦ y + c) ⁻¹' s) r 2 (by rwa [← hcomp, ← hpre])
  have hshift : eLpNorm (iteratedFDeriv ℝ r (fun y ↦ f (y + c))) 2
      (volume.restrict ((fun y ↦ y + c) ⁻¹' s)) =
      eLpNorm (iteratedFDeriv ℝ r f) 2 (volume.restrict s) := by
    have hEq : iteratedFDeriv ℝ r (fun y ↦ f (y + c)) =
        (iteratedFDeriv ℝ r f) ∘ (fun y ↦ y + c) := by ext y v; simp [iteratedFDeriv_comp_add_right]
    rw [hEq]; exact (measurePreserving_add_right volume c).eLpNorm_comp_restrict_preimage
      (measurableEmbedding_addRight c) (iteratedFDeriv ℝ r f) 2 s
  have hnorm : ‖(e : Vec2 →L[ℝ] Vec2)‖ = ‖Φ.linear.toContinuousLinearMap‖ := rfl
  have hdet : LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2) = LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2) :=
    rfl
  rw [hcomp, hpre]; simpa only [hshift, hnorm, hdet] using hstep

private lemma abs_det_inv_rpow_half_eq_inv_sqrt (Φ : Vec2 ≃ᵃ[ℝ] Vec2) :
    (ENNReal.ofReal |(LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^
      ((1 : ℝ≥0∞) / 2).toReal).toReal =
      (Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)⁻¹ := by
  have htwo : ((1 : ℝ≥0∞) / 2).toReal = (1 : ℝ) / 2 := by simp
  rw [htwo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
    ← Real.sqrt_eq_rpow, Real.sqrt_inv]

/-- **Forward affine `sobolevSeminorm` scaling inequality** (`\label{thm:ss-triangle-polyhedron}`
(iv)): `|u ∘ Φ|_{W^{r, 2}(U)} ≤ ‖Φ.linear‖^r * (√|det Φ.linear|)⁻¹ * |u|_{W^{r, 2}(V)}`. -/
theorem sobolevSeminorm_compAffineEquivWkpL_le (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {r m : ℕ} (hrm : r ≤ m)
    (u : TauCeti.Wkp volume V 2 m) :
    sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) ≤
      ‖Φ.linear.toContinuousLinearMap‖ ^ r *
        (Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)⁻¹ *
        sobolevSeminorm V r m hrm u := by
  have hmaps : MapsTo Φ (U : Set Vec2) (V : Set Vec2) := hUV ▸ Set.mapsTo_preimage Φ (V : Set Vec2)
  have hqmp := qmp_affineEquiv_restrict Φ hUV
  have hfac_ne_top : ENNReal.ofReal |(LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^
      ((1 : ℝ≥0∞) / 2).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  obtain ⟨v, f, hf, hvf, hvlim⟩ := TauCeti.Wkp.exists_contDiffOn_approximation
    (mu := volume) (Omega := V) (p := 2) (by norm_num) m u
  have hstep (j : ℕ) : sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m (v j)) ≤
      ‖Φ.linear.toContinuousLinearMap‖ ^ r *
        (Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)⁻¹ *
        sobolevSeminorm V r m hrm (v j) := by
    have hfj : ContDiffOn ℝ m (f j) V := (hf j).of_le (by simp)
    have hfj_comp : ContDiffOn ℝ m ((f j) ∘ Φ) U :=
      hfj.comp ((contDiff_affineEquiv Φ).of_le (by simp)).contDiffOn hmaps
    have hw_ae := (value_compAffineEquivWkpL_ae Φ hUV m (v j)).trans (hqmp.ae (hvf j))
    rw [sobolevSeminorm_of_contDiffOn U r m hrm _ hfj_comp hw_ae,
      sobolevSeminorm_of_contDiffOn V r m hrm _ hfj (hvf j)]
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ r ((f j) ∘ Φ))
        (volume.restrict (U : Set Vec2)) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hfj_comp U.isOpen
        (by exact_mod_cast hrm)).aestronglyMeasurable U.isOpen.measurableSet
    have hmemV := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m (v j) hfj (hvf j) r hrm
    have hle := eLpNorm_iteratedFDeriv_comp_affineEquiv_le Φ (f j) (V : Set Vec2) r (hUV ▸ hmeas)
    rw [← hUV] at hle
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hfac_ne_top hmemV.eLpNorm_ne_top)) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) r),
      abs_det_inv_rpow_half_eq_inv_sqrt Φ] at htr
    simpa only [lpNorm, mul_assoc] using htr
  have hwlim := ((compAffineEquivWkpL Φ hUV m).continuous.tendsto u).comp hvlim
  have htL := ((continuous_sobolevSeminorm U r m hrm).tendsto _).comp hwlim
  have htR : Filter.Tendsto
      (fun j ↦ ‖Φ.linear.toContinuousLinearMap‖ ^ r *
        (Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)⁻¹ *
        sobolevSeminorm V r m hrm (v j)) Filter.atTop
      (nhds (‖Φ.linear.toContinuousLinearMap‖ ^ r *
        (Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)⁻¹ *
        sobolevSeminorm V r m hrm u)) :=
    tendsto_const_nhds.mul (((continuous_sobolevSeminorm V r m hrm).tendsto u).comp hvlim)
  exact le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall hstep)

/-- Negative real-exponent (`|det Φ.linear| ^ (-1/2)`) form of
`sobolevSeminorm_compAffineEquivWkpL_le`. -/
theorem sobolevSeminorm_compAffineEquivWkpL_le_rpow (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {r m : ℕ} (hrm : r ≤ m)
    (u : TauCeti.Wkp volume V 2 m) :
    sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) ≤
      ‖Φ.linear.toContinuousLinearMap‖ ^ r *
        |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| ^ (-(1 / 2 : ℝ)) *
        sobolevSeminorm V r m hrm u := by
  rw [Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow]
  exact sobolevSeminorm_compAffineEquivWkpL_le Φ hUV hrm u

/-- **Reverse affine `sobolevSeminorm` scaling inequality** (`\label{thm:ss-triangle-polyhedron}`
(iv)): `|u|_{W^{r, 2}(V)} ≤ ‖Φ.symm.linear‖^r * √|det Φ.linear| * |u ∘ Φ|_{W^{r, 2}(U)}`. -/
theorem sobolevSeminorm_le_compAffineEquivWkpL (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {r m : ℕ} (hrm : r ≤ m)
    (u : TauCeti.Wkp volume V 2 m) :
    sobolevSeminorm V r m hrm u ≤
      ‖Φ.symm.linear.toContinuousLinearMap‖ ^ r *
        Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| *
        sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) := by
  have hVU := preimage_symm_of_eq_preimage Φ hUV
  have hrev := sobolevSeminorm_compAffineEquivWkpL_le Φ.symm hVU hrm
    (compAffineEquivWkpL Φ hUV m u)
  rw [compAffineEquivWkpL_symm_apply Φ hUV hVU m u] at hrev
  have hdet_symm : LinearMap.det (Φ.symm.linear : Vec2 →ₗ[ℝ] Vec2) =
      (LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ := by
    have hmul := LinearMap.det_comp (Φ.linear : Vec2 →ₗ[ℝ] Vec2) (Φ.symm.linear : Vec2 →ₗ[ℝ] Vec2)
    have hcomp : (Φ.linear : Vec2 →ₗ[ℝ] Vec2).comp (Φ.symm.linear : Vec2 →ₗ[ℝ] Vec2) =
        LinearMap.id := LinearMap.ext fun x ↦ Φ.linear.apply_symm_apply x
    rw [hcomp, LinearMap.det_id] at hmul; exact eq_inv_of_mul_eq_one_right hmul.symm
  rwa [hdet_symm, abs_inv, Real.sqrt_inv, inv_inv] at hrev

end SobolevSeminormAffineBounds

/-! ### 4. Shape-Regular Simplicial Scaling Wrapper (`triangleScaleConst`) -/

section ShapeRegularTriangleScaling

variable {U V : Opens Vec2}

/-- Shape-regular Sobolev scaling constant `C(σ, r) = max (2 ^ ((r - 1) / 2) * √σ) (σ ^ r)` for
order-`r` planar simplicial seminorm transfer (`\label{thm:ss-triangle-polyhedron}` (iv)). -/
def triangleScaleConst (σ : ℝ) (r : ℕ) : ℝ :=
  max ((2 : ℝ) ^ (((r : ℝ) - 1) / 2) * Real.sqrt σ) (σ ^ r)

theorem triangleScaleConst_def (σ : ℝ) (r : ℕ) :
    triangleScaleConst σ r = max ((2 : ℝ) ^ (((r : ℝ) - 1) / 2) * Real.sqrt σ) (σ ^ r) := by rfl

private lemma two_rpow_sub_one_div_two (r : ℕ) :
    (2 : ℝ) ^ (((r : ℝ) - 1) / 2) = (Real.sqrt 2) ^ r / Real.sqrt 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.sqrt_eq_rpow 2, ← Real.rpow_natCast, ← Real.rpow_mul h2.le, ← Real.rpow_sub h2]
  congr 1; ring

/-- Square-root representation `triangleScaleConst σ r = max ((√2)^r / √2 * √σ) (σ^r)`. -/
theorem triangleScaleConst_eq_max_sqrt (σ : ℝ) (r : ℕ) :
    triangleScaleConst σ r = max ((Real.sqrt 2) ^ r / Real.sqrt 2 * Real.sqrt σ) (σ ^ r) := by
  rw [triangleScaleConst_def, two_rpow_sub_one_div_two]

/-- Strict positivity `0 < triangleScaleConst σ r` whenever `0 < σ`. -/
theorem triangleScaleConst_pos {σ : ℝ} (hσ : 0 < σ) (r : ℕ) : 0 < triangleScaleConst σ r :=
  (pow_pos hσ r).trans_le (le_max_right _ _)

/-- Monotonicity of `triangleScaleConst σ r` in `σ ≥ 0`. -/
theorem triangleScaleConst_mono {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (r : ℕ) :
    triangleScaleConst σ₁ r ≤ triangleScaleConst σ₂ r := by
  rw [triangleScaleConst_def, triangleScaleConst_def]
  exact max_le_max
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hσ) (Real.rpow_nonneg (by norm_num) _))
    (pow_le_pow_left₀ hσ₁ hσ r)

/-- **Forward shape-regular `sobolevSeminorm` bound (`h ^ ((r : ℤ) - 1)` form)**: under
`0 < h`, `0 < σ`, `‖Φ.linear‖ ≤ √2 * h`, and `2 * h^2 / σ ≤ |det Φ.linear|`,
`|u ∘ Φ|_{W^{r, 2}(U)} ≤ triangleScaleConst σ r * h ^ ((r : ℤ) - 1) * |u|_{W^{r, 2}(V)}`. -/
theorem sobolevSeminorm_compAffineEquivWkpL_le_triangleScaleConst (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ)
    (hB : ‖Φ.linear.toContinuousLinearMap‖ ≤ Real.sqrt 2 * h)
    (hdet_lo : 2 * h ^ 2 / σ ≤ |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)
    {r m : ℕ} (hrm : r ≤ m) (u : TauCeti.Wkp volume V 2 m) :
    sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) ≤
      triangleScaleConst σ r * h ^ ((r : ℤ) - 1) * sobolevSeminorm V r m hrm u := by
  refine (sobolevSeminorm_compAffineEquivWkpL_le Φ hUV hrm u).trans
    (mul_le_mul_of_nonneg_right ?_ (sobolevSeminorm_nonneg V r m hrm u))
  have hBpow : ‖Φ.linear.toContinuousLinearMap‖ ^ r ≤ (Real.sqrt 2) ^ r * h ^ r := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hB r
  have hsqrt_lo : (Real.sqrt 2 / Real.sqrt σ) * h ≤
      Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| := by
    have hrew : 2 * h ^ 2 / σ = (2 / σ) * h ^ 2 := by ring
    have hsq := Real.sqrt_le_sqrt (hrew ▸ hdet_lo)
    rwa [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / σ), Real.sqrt_div (by norm_num) σ,
      Real.sqrt_sq hh.le] at hsq
  have hinv : (Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)⁻¹ ≤
      (Real.sqrt σ / Real.sqrt 2) * h⁻¹ :=
    (inv_anti₀ (by positivity) hsqrt_lo).trans_eq (by rw [mul_inv, inv_div])
  have hzpow : h ^ ((r : ℤ) - 1) = h ^ r * h⁻¹ := by
    rw [zpow_sub₀ hh.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
  calc ‖Φ.linear.toContinuousLinearMap‖ ^ r *
        (Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)⁻¹
      ≤ ((Real.sqrt 2) ^ r * h ^ r) * ((Real.sqrt σ / Real.sqrt 2) * h⁻¹) :=
        mul_le_mul hBpow hinv (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
    _ = ((Real.sqrt 2) ^ r / Real.sqrt 2 * Real.sqrt σ) * h ^ ((r : ℤ) - 1) := by rw [hzpow]; ring
    _ ≤ triangleScaleConst σ r * h ^ ((r : ℤ) - 1) := by
        rw [triangleScaleConst_eq_max_sqrt]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hh.le _)

/-- Factored `h ^ (r : ℤ) * h⁻¹` form of
`sobolevSeminorm_compAffineEquivWkpL_le_triangleScaleConst`. -/
theorem sobolevSeminorm_compAffineEquivWkpL_le_triangleScaleConst_inv (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ)
    (hB : ‖Φ.linear.toContinuousLinearMap‖ ≤ Real.sqrt 2 * h)
    (hdet_lo : 2 * h ^ 2 / σ ≤ |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)
    {r m : ℕ} (hrm : r ≤ m) (u : TauCeti.Wkp volume V 2 m) :
    sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) ≤
      triangleScaleConst σ r * h ^ (r : ℤ) * h⁻¹ * sobolevSeminorm V r m hrm u := by
  have hzpow : h ^ ((r : ℤ) - 1) = h ^ (r : ℤ) * h⁻¹ := by
    rw [zpow_sub₀ hh.ne', zpow_one, div_eq_mul_inv]
  simpa only [hzpow, mul_assoc] using
    sobolevSeminorm_compAffineEquivWkpL_le_triangleScaleConst Φ hUV hh hσ hB hdet_lo hrm u

/-- **Reverse shape-regular `sobolevSeminorm` bound (`h ^ (1 - (r : ℤ))` form)**: under
`0 < h`, `0 < σ`, `‖Φ.symm.linear‖ ≤ σ / (√2 * h)`, and `|det Φ.linear| ≤ (√3 / 2) * h^2`,
`|u|_{W^{r, 2}(V)} ≤ triangleScaleConst σ r * h ^ (1 - (r : ℤ)) * |u ∘ Φ|_{W^{r, 2}(U)}`. -/
theorem sobolevSeminorm_le_triangleScaleConst_compAffineEquivWkpL (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ)
    (hBinv : ‖Φ.symm.linear.toContinuousLinearMap‖ ≤ σ / (Real.sqrt 2 * h))
    (hdet_hi : |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| ≤ (Real.sqrt 3 / 2) * h ^ 2)
    {r m : ℕ} (hrm : r ≤ m) (u : TauCeti.Wkp volume V 2 m) :
    sobolevSeminorm V r m hrm u ≤
      triangleScaleConst σ r * h ^ (1 - (r : ℤ)) *
        sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) := by
  refine (sobolevSeminorm_le_compAffineEquivWkpL Φ hUV hrm u).trans
    (mul_le_mul_of_nonneg_right ?_ (sobolevSeminorm_nonneg U r m hrm _))
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hBinv' : ‖Φ.symm.linear.toContinuousLinearMap‖ ≤ σ * h⁻¹ := by
    refine hBinv.trans ?_; rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hσ.le hh (by nlinarith)
  have hBinv_pow : ‖Φ.symm.linear.toContinuousLinearMap‖ ^ r ≤ σ ^ r * (h ^ r)⁻¹ :=
    (pow_le_pow_left₀ (norm_nonneg _) hBinv' r).trans_eq (by rw [mul_pow, inv_pow])
  have hs3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hdet_h2 : |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| ≤ h ^ 2 :=
    hdet_hi.trans (by nlinarith [sq_nonneg h])
  have hsqrt_hi : Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| ≤ h :=
    (Real.sqrt_le_sqrt hdet_h2).trans_eq (Real.sqrt_sq hh.le)
  have hzpow : h ^ (1 - (r : ℤ)) = (h ^ r)⁻¹ * h := by
    rw [zpow_sub₀ hh.ne', zpow_one, zpow_natCast, div_eq_mul_inv, mul_comm]
  calc ‖Φ.symm.linear.toContinuousLinearMap‖ ^ r *
        Real.sqrt |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|
      ≤ (σ ^ r * (h ^ r)⁻¹) * h :=
        mul_le_mul hBinv_pow hsqrt_hi (Real.sqrt_nonneg _) (by positivity)
    _ = σ ^ r * h ^ (1 - (r : ℤ)) := by rw [hzpow, mul_assoc]
    _ ≤ triangleScaleConst σ r * h ^ (1 - (r : ℤ)) := by
        rw [triangleScaleConst_def]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg hh.le _)

/-- Lower-bound form `(triangleScaleConst σ r)⁻¹ * h ^ ((r : ℤ) - 1) * |u| ≤ |u ∘ Φ|` equivalent
to `sobolevSeminorm_le_triangleScaleConst_compAffineEquivWkpL`. -/
theorem triangleScaleConst_inv_le_sobolevSeminorm_compAffineEquivWkpL (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ)
    (hBinv : ‖Φ.symm.linear.toContinuousLinearMap‖ ≤ σ / (Real.sqrt 2 * h))
    (hdet_hi : |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| ≤ (Real.sqrt 3 / 2) * h ^ 2)
    {r m : ℕ} (hrm : r ≤ m) (u : TauCeti.Wkp volume V 2 m) :
    (triangleScaleConst σ r)⁻¹ * h ^ ((r : ℤ) - 1) * sobolevSeminorm V r m hrm u ≤
      sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) := by
  have hprod : 0 < triangleScaleConst σ r * h ^ (1 - (r : ℤ)) :=
    mul_pos (triangleScaleConst_pos hσ r) (zpow_pos hh _)
  calc (triangleScaleConst σ r)⁻¹ * h ^ ((r : ℤ) - 1) * sobolevSeminorm V r m hrm u
      = (triangleScaleConst σ r * h ^ (1 - (r : ℤ)))⁻¹ * sobolevSeminorm V r m hrm u := by
          rw [mul_inv, ← zpow_neg, neg_sub]
    _ ≤ (triangleScaleConst σ r * h ^ (1 - (r : ℤ)))⁻¹ *
          (triangleScaleConst σ r * h ^ (1 - (r : ℤ)) *
            sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u)) :=
          mul_le_mul_of_nonneg_left
            (sobolevSeminorm_le_triangleScaleConst_compAffineEquivWkpL Φ hUV hh hσ hBinv hdet_hi
              hrm u) (inv_nonneg.mpr hprod.le)
    _ = sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) :=
          inv_mul_cancel_left₀ hprod.ne' _

/-- **Two-sided shape-regular `sobolevSeminorm` equivalence** (`\label{thm:ss-triangle-polyhedron}`
(iv)): under the shape-regular operator-norm and determinant bounds from
`\label{thm:ss-triangle-polyhedron}` (iii), both forward and reverse `W^{r, 2}` seminorm bounds hold
with `triangleScaleConst σ r`. -/
theorem sobolevSeminorm_compAffineEquivWkpL_shapeRegular_bounds (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    (hUV : (U : Set Vec2) = Φ ⁻¹' (V : Set Vec2)) {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ)
    (hB : ‖Φ.linear.toContinuousLinearMap‖ ≤ Real.sqrt 2 * h)
    (hBinv : ‖Φ.symm.linear.toContinuousLinearMap‖ ≤ σ / (Real.sqrt 2 * h))
    (hdet_lo : 2 * h ^ 2 / σ ≤ |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)|)
    (hdet_hi : |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| ≤ (Real.sqrt 3 / 2) * h ^ 2)
    {r m : ℕ} (hrm : r ≤ m) (u : TauCeti.Wkp volume V 2 m) :
    sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) ≤
        triangleScaleConst σ r * h ^ (r : ℤ) * h⁻¹ * sobolevSeminorm V r m hrm u ∧
      sobolevSeminorm V r m hrm u ≤
        triangleScaleConst σ r * h ^ (1 - (r : ℤ)) *
          sobolevSeminorm U r m hrm (compAffineEquivWkpL Φ hUV m u) :=
  ⟨sobolevSeminorm_compAffineEquivWkpL_le_triangleScaleConst_inv Φ hUV hh hσ hB hdet_lo hrm u,
    sobolevSeminorm_le_triangleScaleConst_compAffineEquivWkpL Φ hUV hh hσ hBinv hdet_hi hrm u⟩

/-- **Intended-domain non-vacuity witness**: for every `h > 0`, the homothetic right triangle
`V = (h / √2) • refOpenPolyhedron` with `Φ(x̂) = (h / √2) • x̂` and `σ = 5` satisfies all six
shape-regularity bounds and carries a quadratic `W^{2, 2}(V)` element with positive seminorms. -/
theorem exists_shapeRegular_affine_scaling_witness {h : ℝ} (hh : 0 < h) :
    ∃ (V : Opens Vec2) (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
      (hUV : (refOpenPolyhedron : Set Vec2) = Φ ⁻¹' (V : Set Vec2))
      (u : TauCeti.Wkp volume V 2 2),
      ‖Φ.linear.toContinuousLinearMap‖ ≤ Real.sqrt 2 * h ∧
      ‖Φ.symm.linear.toContinuousLinearMap‖ ≤ 5 / (Real.sqrt 2 * h) ∧
      2 * h ^ 2 / 5 ≤ |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| ∧
      |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| ≤ (Real.sqrt 3 / 2) * h ^ 2 ∧
      0 < sobolevSeminorm V 2 2 le_rfl u ∧
      0 < sobolevSeminorm refOpenPolyhedron 2 2 le_rfl (compAffineEquivWkpL Φ hUV 2 u) := by
  set s : ℝ := h / Real.sqrt 2; have hs : 0 < s := by positivity
  let Φ : Vec2 ≃ᵃ[ℝ] Vec2 :=
    (Units.mk0 s hs.ne' • ContinuousLinearEquiv.refl ℝ Vec2).toLinearEquiv.toAffineEquiv
  let V : Opens Vec2 := ⟨Φ.symm ⁻¹' (refOpenPolyhedron : Set Vec2),
    refOpenPolyhedron.isOpen.preimage (contDiff_affineEquiv Φ.symm).continuous⟩
  have hUV : (refOpenPolyhedron : Set Vec2) = Φ ⁻¹' (V : Set Vec2) := by ext x; simp [V]
  have hVU : (V : Set Vec2) = Φ.symm ⁻¹' (refOpenPolyhedron : Set Vec2) := rfl
  obtain ⟨w, _, _, hw_pos, _⟩ := exists_ref_denyLions_quadratic_witness
  let u : TauCeti.Wkp volume V 2 2 := compAffineEquivWkpL Φ.symm hVU 2 w
  have hdet : |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| = h ^ 2 / 2 := by
    have hlin : (Φ.linear : Vec2 →ₗ[ℝ] Vec2) = s • LinearMap.id := rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_nonneg (sq_nonneg s)]; dsimp only [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hB : ‖Φ.linear.toContinuousLinearMap‖ ≤ Real.sqrt 2 * h := by
    refine (ContinuousLinearMap.opNorm_le_bound _ hs.le fun x ↦ ?_).trans
      ((div_le_iff₀ (by positivity)).mpr ?_)
    · change ‖s • x‖ ≤ s * ‖x‖; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    · calc h = h * 1 := (mul_one h).symm
        _ ≤ h * 2 := by nlinarith
        _ = Real.sqrt 2 * h * Real.sqrt 2 := by
            rw [mul_comm (Real.sqrt 2) h, mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have hBinv : ‖Φ.symm.linear.toContinuousLinearMap‖ ≤ 5 / (Real.sqrt 2 * h) := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le) fun x ↦ ?_).trans ?_
    · change ‖s⁻¹ • x‖ ≤ s⁻¹ * ‖x‖; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    · have hsinv : s⁻¹ = 2 / (Real.sqrt 2 * h) := by
        dsimp only [s]; rw [inv_div]; field_simp; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      exact hsinv ▸ div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hhs3 : (1 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hpull : compAffineEquivWkpL Φ hUV 2 u = w := compAffineEquivWkpL_apply_symm Φ hUV hVU 2 w
  refine ⟨V, Φ, hUV, u, hB, hBinv, by rw [hdet]; nlinarith [sq_nonneg h],
    by rw [hdet]; nlinarith [sq_nonneg h], ?_, hpull ▸ hw_pos⟩
  by_contra! hu_le; have hu0 := le_antisymm hu_le (sobolevSeminorm_nonneg V 2 2 le_rfl u)
  have hfwd := sobolevSeminorm_compAffineEquivWkpL_le Φ hUV (r := 2) (m := 2) le_rfl u
  rw [hpull, hu0, mul_zero] at hfwd; linarith

end ShapeRegularTriangleScaling

end FiniteElement.SimplicialSobolev

end
