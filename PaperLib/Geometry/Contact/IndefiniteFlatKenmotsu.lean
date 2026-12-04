module

public import PaperLib.Geometry.Contact.IndefiniteAlmostContact
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.NullSplitting
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Flat Cosymplectic and Warped Indefinite Kenmotsu Models

Smooth finite-dimensional pseudo-Euclidean manifold families realizing indefinite cosymplectic and
indefinite `(-1)`-Kenmotsu structures under standard Lean axioms, together with their
Levi-Civita and semi-symmetric non-metric connections, curvature tensors, and `5`-dimensional
signature `(3, 2)` specializations:

1. **Flat indefinite cosymplectic family** (`flatAlmostContactSign`, `flatAlmostContactMetric`,
   `flatAlmostContact`, `flatAlmostContactLC`) on `Fin (2 * m + 1) → ℝ` for any horizontal
   pair-sign vector `ε : Fin m → ℝ` with `∀ k, ε k ^ 2 = 1`, specialized at `m = 2`,
   `ε = ![-1, 1]` (`flatCosymplecticMetric5`, `flatCosymplecticModel5`, `flatCosymplecticLC5`) to
   the `5`-dimensional signature `(3, 2)` model coinciding fiberwise with `lightlikeModel5Bilin`
   and carrying non-vanishing semi-symmetric non-metric curvature.
2. **Warped `(-1)`-Kenmotsu family** (`warpedHorizProj`, `warpedKenmotsuMetric`,
   `warpedKenmotsuAlmostContact`, `warpedKenmotsuLC`) on `Fin (2 * m + 1) → ℝ` with metric
   `dz² + e^{-2z} ∑_k ε_k (dx_k² + dy_k²)`, satisfying `IsBetaKenmotsu _ (-1)`, constant
   Levi-Civita sectional curvature `-1`, and identically vanishing semi-symmetric non-metric
   curvature (`R̄ = 0`), specialized at `m = 2`, `ε = ![-1, 1]` (`warpedKenmotsuMetric5`,
   `warpedKenmotsuModel5`, `warpedKenmotsuLC5`).

## Main declarations

- `Manifold.flatAlmostContactSign`, `Manifold.flatAlmostContactMetric`,
  `Manifold.flatAlmostContact`, `Manifold.flatAlmostContactLC`,
  `Manifold.isCosymplectic_flatAlmostContact`, `Manifold.curvatureTensor_ssnm_flatAlmostContact`,
  `Manifold.flatCosymplecticMetric5`, `Manifold.flatCosymplecticModel5`,
  `Manifold.flatCosymplecticLC5`, `Manifold.curvatureTensor_ssnm_flatCosymplecticModel5_ne_zero`.
- `Manifold.warpedHorizProj`, `Manifold.warpedKenmotsuMetric`,
  `Manifold.warpedKenmotsuAlmostContact`, `Manifold.warpedKenmotsuLC`,
  `Manifold.isBetaKenmotsu_warpedKenmotsuAlmostContact`,
  `Manifold.curvatureTensor_ssnm_warpedKenmotsuAlmostContact`,
  `Manifold.curvatureTensor_warpedKenmotsuLC`, `Manifold.warpedKenmotsuMetric5`,
  `Manifold.warpedKenmotsuModel5`, `Manifold.warpedKenmotsuLC5`,
  `Manifold.curvatureTensor_ssnm_warpedKenmotsuModel5`.
-/

public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Manifold

/-! ### 1. Shared Horizontal Almost Contact Infrastructure on `Fin (2 * m + 1) → ℝ` -/

section SharedModel

/-- Full causal sign vector on `Fin (2 * m + 1)` assigning `ε k` to each horizontal pair
`(2 * k, 2 * k + 1)` and `+1` to the Reeb coordinate `Fin.last (2 * m)`. -/
def flatAlmostContactSign {m : ℕ} (ε : Fin m → ℝ) (i : Fin (2 * m + 1)) : ℝ :=
  if h : i.1 < 2 * m then ε ⟨i.1 / 2, by omega⟩ else 1

theorem flatAlmostContactSign_def {m : ℕ} (ε : Fin m → ℝ) (i : Fin (2 * m + 1)) :
    flatAlmostContactSign ε i = if h : i.1 < 2 * m then ε ⟨i.1 / 2, by omega⟩ else 1 := by rfl

@[simp, grind =] theorem flatAlmostContactSign_even {m : ℕ} (ε : Fin m → ℝ) (k : Fin m) :
    flatAlmostContactSign ε ⟨2 * k.1, by omega⟩ = ε k := by
  have hk : 2 * k.1 < 2 * m := by omega
  simp only [flatAlmostContactSign_def, hk, ↓reduceDIte]; congr 1; ext; dsimp; omega

@[simp, grind =] theorem flatAlmostContactSign_odd {m : ℕ} (ε : Fin m → ℝ) (k : Fin m) :
    flatAlmostContactSign ε ⟨2 * k.1 + 1, by omega⟩ = ε k := by
  have hk : 2 * k.1 + 1 < 2 * m := by omega
  simp only [flatAlmostContactSign_def, hk, ↓reduceDIte]; congr 1; ext; dsimp; omega

@[simp, grind =] theorem flatAlmostContactSign_last {m : ℕ} (ε : Fin m → ℝ) :
    flatAlmostContactSign ε (Fin.last (2 * m)) = 1 := by simp [flatAlmostContactSign_def]

/-- `flatAlmostContactSign ε` is a causal sign vector whenever `∀ k, ε k ^ 2 = 1`. -/
theorem isCausalSignVec_flatAlmostContactSign {m : ℕ} {ε : Fin m → ℝ} (hε : ∀ k, ε k ^ 2 = 1) :
    PseudoEuclidean.IsCausalSignVec (flatAlmostContactSign ε) := by
  rw [PseudoEuclidean.isCausalSignVec_iff]; intro i; rw [flatAlmostContactSign_def]
  split_ifs with h
  · exact hε ⟨i.1 / 2, by omega⟩
  · norm_num

private theorem sum_fin_two_mul_add_one {m : ℕ} (f : Fin (2 * m + 1) → ℝ) :
    (∑ i : Fin (2 * m + 1), f i) =
      f (Fin.last (2 * m)) +
        ∑ k : Fin m, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩) := by
  have hpairs : ∀ n (g : Fin (2 * n) → ℝ),
      (∑ i : Fin (2 * n), g i) =
        ∑ k : Fin n, (g ⟨2 * k.1, by omega⟩ + g ⟨2 * k.1 + 1, by omega⟩) := by
    intro n; induction n with
    | zero => intro g; simp
    | succ n ih =>
      intro g
      let g' : Fin (2 * n + 1 + 1) → ℝ := fun i ↦ g ⟨i.1, by omega⟩
      have heq : (∑ i : Fin (2 * (n + 1)), g i) = ∑ i : Fin (2 * n + 1 + 1), g' i :=
        Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
          (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
      dsimp only [g', Fin.val_castSucc, Fin.val_last]
      rw [ih (fun i ↦ g ⟨i.1, by omega⟩), Fin.sum_univ_castSucc]; rfl
  rw [Fin.sum_univ_castSucc, hpairs m (fun i ↦ f i.castSucc), add_comm]; rfl

private def modelHorizBilin {m : ℕ} (ε : Fin m → ℝ) :
    LinearMap.BilinForm ℝ (Fin (2 * m + 1) → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∑ k : Fin m, ε k *
      (u ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1, by omega⟩ +
        u ⟨2 * k.1 + 1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩))
    (fun u₁ u₂ v ↦ by
      simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; congr 1; ext k; ring)
    (fun c u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext k; ring)
    (fun u v₁ v₂ ↦ by
      simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; congr 1; ext k; ring)
    (fun c u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext k; ring)

private def modelHorizCLM {m : ℕ} (ε : Fin m → ℝ) :
    (Fin (2 * m + 1) → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) →L[ℝ] ℝ :=
  (modelHorizBilin ε).toContinuousBilinearMap

private theorem modelHorizCLM_apply {m : ℕ} (ε : Fin m → ℝ) (u v : Fin (2 * m + 1) → ℝ) :
    modelHorizCLM ε u v = ∑ k : Fin m, ε k *
      (u ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1, by omega⟩ +
        u ⟨2 * k.1 + 1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩) := rfl

private theorem modelHorizCLM_comm {m : ℕ} (ε : Fin m → ℝ) (u v : Fin (2 * m + 1) → ℝ) :
    modelHorizCLM ε u v = modelHorizCLM ε v u := by
  simp only [modelHorizCLM_apply]; refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem signedBilinForm_flatAlmostContactSign {m : ℕ} (ε : Fin m → ℝ)
    (u v : Fin (2 * m + 1) → ℝ) :
    PseudoEuclidean.signedBilinForm (flatAlmostContactSign ε) u v =
      u (Fin.last (2 * m)) * v (Fin.last (2 * m)) + modelHorizCLM ε u v := by
  rw [PseudoEuclidean.signedBilinForm_apply, sum_fin_two_mul_add_one]
  simp only [flatAlmostContactSign_last, one_mul, flatAlmostContactSign_even,
    flatAlmostContactSign_odd, modelHorizCLM_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring

private def modelPhiLinear (m : ℕ) : (Fin (2 * m + 1) → ℝ) →ₗ[ℝ] (Fin (2 * m + 1) → ℝ) where
  toFun u i :=
    if h : i.1 < 2 * m then
      if i.1 % 2 = 0 then -u ⟨i.1 + 1, by omega⟩ else u ⟨i.1 - 1, by omega⟩
    else 0
  map_add' u v := by ext i; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c u := by
    ext i; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring

private def modelPhiCLM (m : ℕ) : (Fin (2 * m + 1) → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) :=
  (modelPhiLinear m).toContinuousLinearMap

private theorem modelPhiLinear_even {m : ℕ} (u : Fin (2 * m + 1) → ℝ) (k : Fin m) :
    modelPhiLinear m u ⟨2 * k.1, by omega⟩ = -u ⟨2 * k.1 + 1, by omega⟩ := by
  have hk : 2 * k.1 < 2 * m := by omega
  have hev : (2 * k.1) % 2 = 0 := by omega
  simp [modelPhiLinear, hk, hev]

private theorem modelPhiLinear_odd {m : ℕ} (u : Fin (2 * m + 1) → ℝ) (k : Fin m) :
    modelPhiLinear m u ⟨2 * k.1 + 1, by omega⟩ = u ⟨2 * k.1, by omega⟩ := by
  have hk : 2 * k.1 + 1 < 2 * m := by omega
  simp [modelPhiLinear, hk]

private theorem modelPhiLinear_last {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    modelPhiLinear m u (Fin.last (2 * m)) = 0 := by
  simp [modelPhiLinear]

private theorem modelPhiLinear_xi (m : ℕ) :
    modelPhiLinear m (Pi.single (Fin.last (2 * m)) 1) = 0 := by
  ext i
  by_cases hi : i.1 < 2 * m
  · by_cases hev : i.1 % 2 = 0
    · let k : Fin m := ⟨i.1 / 2, by omega⟩
      have hi_eq : i = ⟨2 * k.1, by omega⟩ := by ext; dsimp [k]; omega
      have hne : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ Fin.last (2 * m) := by
        intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
      rw [hi_eq, modelPhiLinear_even, Pi.single_eq_of_ne hne, neg_zero]; rfl
    · let k : Fin m := ⟨i.1 / 2, by omega⟩
      have hi_eq : i = ⟨2 * k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
      have hne : (⟨2 * k.1, by omega⟩ : Fin (2 * m + 1)) ≠ Fin.last (2 * m) := by
        intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
      rw [hi_eq, modelPhiLinear_odd, Pi.single_eq_of_ne hne]; rfl
  · have hi_eq : i = Fin.last (2 * m) := by ext; simp; omega
    rw [hi_eq, modelPhiLinear_last]; rfl

private theorem modelAlmostContact_sq {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    modelPhiLinear m (modelPhiLinear m u) =
      -u + u (Fin.last (2 * m)) • Pi.single (Fin.last (2 * m)) 1 := by
  ext i
  by_cases hi : i.1 < 2 * m
  · have hne : i ≠ Fin.last (2 * m) := fun h ↦ by subst h; simp at hi
    by_cases hev : i.1 % 2 = 0
    · let k : Fin m := ⟨i.1 / 2, by omega⟩
      have hi_eq : i = ⟨2 * k.1, by omega⟩ := by ext; dsimp [k]; omega
      rw [hi_eq, modelPhiLinear_even, modelPhiLinear_odd]
      simp [Pi.single_eq_of_ne (hi_eq ▸ hne)]
    · let k : Fin m := ⟨i.1 / 2, by omega⟩
      have hi_eq : i = ⟨2 * k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
      rw [hi_eq, modelPhiLinear_odd, modelPhiLinear_even]
      simp [Pi.single_eq_of_ne (hi_eq ▸ hne)]
  · have hi_eq : i = Fin.last (2 * m) := by ext; simp; omega
    subst hi_eq; simp [modelPhiLinear_last]

private def modelAlmostContact (m : ℕ) :
    TauCeti.AlmostContactStructure (Fin (2 * m + 1) → ℝ) where
  φ := modelPhiLinear m
  ξ := Pi.single (Fin.last (2 * m)) 1
  η := (ContinuousLinearMap.proj (Fin.last (2 * m))).toLinearMap
  η_ξ := by simp
  φ_apply_φ := modelAlmostContact_sq

private theorem modelHorizCLM_phi_phi {m : ℕ} (ε : Fin m → ℝ) (u v : Fin (2 * m + 1) → ℝ) :
    modelHorizCLM ε (modelPhiLinear m u) (modelPhiLinear m v) = modelHorizCLM ε u v := by
  simp only [modelHorizCLM_apply, modelPhiLinear_even, modelPhiLinear_odd]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Horizontal projection `u ↦ u - u (Fin.last (2 * m)) • e_{2m}` onto `ker dz` on
`Fin (2 * m + 1) → ℝ`. -/
def warpedHorizProj (m : ℕ) : (Fin (2 * m + 1) → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) :=
  ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.proj (Fin.last (2 * m))).smulRight (Pi.single (Fin.last (2 * m)) 1)

theorem warpedHorizProj_def (m : ℕ) :
    warpedHorizProj m =
      ContinuousLinearMap.id ℝ _ -
        (ContinuousLinearMap.proj (Fin.last (2 * m))).smulRight
          (Pi.single (Fin.last (2 * m)) 1) := by rfl

@[simp, grind =] theorem warpedHorizProj_apply (m : ℕ) (u : Fin (2 * m + 1) → ℝ) :
    warpedHorizProj m u = u - u (Fin.last (2 * m)) • Pi.single (Fin.last (2 * m)) 1 := by rfl

@[simp, grind =] theorem warpedHorizProj_last (m : ℕ) (u : Fin (2 * m + 1) → ℝ) :
    warpedHorizProj m u (Fin.last (2 * m)) = 0 := by simp

/-- `warpedHorizProj m` annihilates the Reeb basis vector `Pi.single (Fin.last (2 * m)) 1`. -/
@[grind =] theorem warpedHorizProj_xi (m : ℕ) :
    warpedHorizProj m (Pi.single (Fin.last (2 * m)) 1) = 0 := by
  ext i; simp [warpedHorizProj_apply]

private theorem warpedHorizProj_even {m : ℕ} (u : Fin (2 * m + 1) → ℝ) (k : Fin m) :
    warpedHorizProj m u ⟨2 * k.1, by omega⟩ = u ⟨2 * k.1, by omega⟩ := by
  have hne : (⟨2 * k.1, by omega⟩ : Fin (2 * m + 1)) ≠ Fin.last (2 * m) := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [warpedHorizProj_apply, Pi.single_eq_of_ne hne]

private theorem warpedHorizProj_odd {m : ℕ} (u : Fin (2 * m + 1) → ℝ) (k : Fin m) :
    warpedHorizProj m u ⟨2 * k.1 + 1, by omega⟩ = u ⟨2 * k.1 + 1, by omega⟩ := by
  have hne : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ Fin.last (2 * m) := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [warpedHorizProj_apply, Pi.single_eq_of_ne hne]

private theorem modelHorizCLM_warpedHorizProj_left {m : ℕ} (ε : Fin m → ℝ)
    (u v : Fin (2 * m + 1) → ℝ) :
    modelHorizCLM ε (warpedHorizProj m u) v = modelHorizCLM ε u v := by
  simp only [modelHorizCLM_apply, warpedHorizProj_even, warpedHorizProj_odd]

private theorem modelHorizCLM_xi_right {m : ℕ} (ε : Fin m → ℝ) (u : Fin (2 * m + 1) → ℝ) :
    modelHorizCLM ε u (Pi.single (Fin.last (2 * m)) 1) = 0 := by
  calc modelHorizCLM ε u (Pi.single (Fin.last (2 * m)) 1)
      = modelHorizCLM ε (Pi.single (Fin.last (2 * m)) 1) u := modelHorizCLM_comm _ _ _
    _ = modelHorizCLM ε (warpedHorizProj m (Pi.single (Fin.last (2 * m)) 1)) u :=
        (modelHorizCLM_warpedHorizProj_left _ _ _).symm
    _ = 0 := by rw [warpedHorizProj_xi, map_zero, zero_apply]

private theorem modelPhiLinear_warpedHorizProj {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    modelPhiLinear m (warpedHorizProj m u) = modelPhiLinear m u := by
  rw [warpedHorizProj_apply, map_sub, map_smul, modelPhiLinear_xi, smul_zero, sub_zero]

private theorem warpedHorizProj_modelPhiLinear {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    warpedHorizProj m (modelPhiLinear m u) = modelPhiLinear m u := by
  rw [warpedHorizProj_apply, modelPhiLinear_last, zero_smul, sub_zero]

private theorem contMDiff_const_bilin_modelSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : E ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ)
        x B) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := E) (V := TangentSpace 𝓘(ℝ, E))
    (F₂ := E →L[ℝ] ℝ) (W := fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
  ext u v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  let L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := B u
  change ((trivializationAt (E →L[ℝ] ℝ)
      (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
  dsimp only; rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

end SharedModel

/-! ### 2. Flat Indefinite Cosymplectic Pseudo-Euclidean Family and `5D` Model -/

section FlatCosymplectic

/-- Constant smooth indefinite pseudo-Euclidean metric on `Fin (2 * m + 1) → ℝ` with horizontal
pair signs `ε` and unit spacelike Reeb coordinate `Fin.last (2 * m)`. -/
def flatAlmostContactMetric {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin (2 * m + 1) → ℝ)) (M := Fin (2 * m + 1) → ℝ) where
  toContMDiffSection :=
    ⟨fun _ ↦ (PseudoEuclidean.signedBilinForm (flatAlmostContactSign ε)).toContinuousBilinearMap,
      contMDiff_const_bilin_modelSpace _⟩
  symm _ := PseudoEuclidean.isSymm_signedBilinForm (flatAlmostContactSign ε)
  nondegenerate _ :=
    PseudoEuclidean.nondegenerate_signedBilinForm (isCausalSignVec_flatAlmostContactSign hε)

@[simp, grind =]
theorem flatAlmostContactMetric_apply {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    flatAlmostContactMetric ε hε x u v =
      PseudoEuclidean.signedBilinForm (flatAlmostContactSign ε) u v := by rfl

/-- Coordinate-pair decomposition of `flatAlmostContactMetric ε hε` into the Reeb term and signed
horizontal `2`-planes. -/
theorem flatAlmostContactMetric_eq_sum_pairs {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    flatAlmostContactMetric ε hε x u v =
      (u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) *
        (v : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) +
        ∑ k : Fin m, ε k *
          ((u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ *
              (v : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ +
            (u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩ *
              (v : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩) :=
  signedBilinForm_flatAlmostContactSign ε u v

/-- Flat indefinite almost contact metric structure on `Fin (2 * m + 1) → ℝ` with horizontal
pair signs `ε`, `ξ = e_{2m}`, `η = dx_{2m}`, and standard horizontal complex rotation `φ`. -/
def flatAlmostContact {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1) :
    IndefiniteAlmostContactMetric 𝓘(ℝ, Fin (2 * m + 1) → ℝ)
      (Fin (2 * m + 1) → ℝ) (flatAlmostContactMetric ε hε) where
  toAlmostContact _ := modelAlmostContact m
  contMDiff_ξ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  contMDiff_φ_apply _ hX :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
      ((modelPhiCLM m).contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX))
  metric_φ_φ x u v := by
    let u' : Fin (2 * m + 1) → ℝ := u
    let v' : Fin (2 * m + 1) → ℝ := v
    change PseudoEuclidean.signedBilinForm (flatAlmostContactSign ε)
        (modelPhiLinear m u') (modelPhiLinear m v') =
      PseudoEuclidean.signedBilinForm (flatAlmostContactSign ε) u' v' -
        u' (Fin.last (2 * m)) * v' (Fin.last (2 * m))
    rw [signedBilinForm_flatAlmostContactSign, signedBilinForm_flatAlmostContactSign,
      modelPhiLinear_last, modelPhiLinear_last, modelHorizCLM_phi_phi]
    ring

@[simp, grind =] theorem flatAlmostContact_ξ {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) :
    (flatAlmostContact ε hε).ξ x = (Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ) := by
  rw [IndefiniteAlmostContactMetric.ξ_def]; rfl

@[simp, grind =] theorem flatAlmostContact_η_apply {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    (flatAlmostContact ε hε).η x u = (u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) := by
  rw [IndefiniteAlmostContactMetric.η_def]; rfl

@[simp, grind =] theorem flatAlmostContact_φ_even {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) (k : Fin m) :
    ((flatAlmostContact ε hε).φ x u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ =
      -(u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩ := by
  rw [IndefiniteAlmostContactMetric.φ_def]; exact modelPhiLinear_even u k

@[simp, grind =] theorem flatAlmostContact_φ_odd {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) (k : Fin m) :
    ((flatAlmostContact ε hε).φ x u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩ =
      (u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ := by
  rw [IndefiniteAlmostContactMetric.φ_def]; exact modelPhiLinear_odd u k

@[simp, grind =] theorem flatAlmostContact_φ_last {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    ((flatAlmostContact ε hε).φ x u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) = 0 := by
  rw [IndefiniteAlmostContactMetric.φ_def]; exact modelPhiLinear_last u

/-- Flat directional-derivative Levi-Civita connection `∇⁰_u Y x = fderiv ℝ Y x u` on
`Fin (2 * m + 1) → ℝ`. -/
def flatAlmostContactLC (m : ℕ) :
    CovariantDerivative 𝓘(ℝ, Fin (2 * m + 1) → ℝ) (Fin (2 * m + 1) → ℝ)
      (fun x : Fin (2 * m + 1) → ℝ ↦ TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) where
  toFun Y x := fderiv ℝ Y x
  isCovariantDerivativeOnUniv :=
    { add := fun {Y Y'} x hY hY' _ ↦ fderiv_add
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY)
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY')
      leibniz := fun {Y f x} hY hf _ ↦ by
        let Y' : (Fin (2 * m + 1) → ℝ) → (Fin (2 * m + 1) → ℝ) := fun y ↦ Y y
        have hYd : DifferentiableAt ℝ Y' x :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
        have hfd : DifferentiableAt ℝ f x := hf.differentiableAt
        ext u; let u' : Fin (2 * m + 1) → ℝ := u
        have h : fderiv ℝ (f • Y') x u' =
            f x • fderiv ℝ Y' x u' + (fderiv ℝ f x u') • Y' x := by
          have h0 := congrArg
            (fun L : (Fin (2 * m + 1) → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) ↦ L u')
            (fderiv_smul hfd hYd)
          simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using h0
        have hmv : mvfderiv 𝓘(ℝ, Fin (2 * m + 1) → ℝ) f x u = fderiv ℝ f x u' := by
          rw [mvfderiv_eq_fderiv]; rfl
        change fderiv ℝ (f • Y') x u' =
          f x • fderiv ℝ Y' x u' + mvfderiv 𝓘(ℝ, Fin (2 * m + 1) → ℝ) f x u • Y' x
        rw [hmv]; exact h }

theorem flatAlmostContactLC_def (m : ℕ)
    (Y : Π x : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x)
    (x : Fin (2 * m + 1) → ℝ) :
    flatAlmostContactLC m Y x = fderiv ℝ Y x := by rfl

@[simp, grind =] theorem flatAlmostContactLC_apply (m : ℕ)
    (Y : Π x : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    flatAlmostContactLC m Y x u = fderiv ℝ Y x u := by rfl

/-- Smoothness of the flat Levi-Civita connection `flatAlmostContactLC m`. -/
instance instContMDiffCovariantDerivativeFlatAlmostContactLC (m : ℕ) :
    ContMDiffCovariantDerivative (flatAlmostContactLC m) ∞ where
  contMDiff :=
    { contMDiff := fun {σ} hσ ↦ by
        rw [contMDiffOn_univ] at hσ ⊢
        have hσd : ContDiff ℝ ∞ σ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hσ
        refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ flatAlmostContactLC m σ x)).2
          fun X hX ↦ ?_
        have hXd : ContDiff ℝ ∞ X := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
        exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
          ((hσd.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply hXd) }

/-- `flatAlmostContactLC m` is the Levi-Civita connection of `flatAlmostContactMetric ε hε`. -/
theorem isLeviCivitaConnection_flatAlmostContactLC {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1) :
    (flatAlmostContactMetric ε hε).IsLeviCivitaConnection (flatAlmostContactLC m) where
  isMetricCompatible := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro x Y Z hY hZ u
    have hfY := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hfZ := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    let B := (PseudoEuclidean.signedBilinForm (flatAlmostContactSign ε)).toContinuousBilinearMap
    have hd := (B.isBoundedBilinearMap.hasFDerivAt (p := (Y x, Z x))).comp x
      (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
    have hfun : (fun y ↦ flatAlmostContactMetric ε hε y (Y y) (Z y)) =
        (fun q : (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ) ↦ B q.1 q.2) ∘
          fun y ↦ (Y y, Z y) := rfl
    rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, flatAlmostContactLC_apply]
    exact add_comm _ _
  torsion := (torsion_eq_zero_iff (flatAlmostContactLC m)).2 fun {X Y x} _ _ ↦ by
    rw [VectorField.mlieBracket_eq_lieBracket]; rfl

/-- `flatAlmostContactLC m` has identically vanishing Riemann curvature tensor. -/
@[simp, grind =] theorem curvatureTensor_flatAlmostContactLC (m : ℕ) (x : Fin (2 * m + 1) → ℝ) :
    (flatAlmostContactLC m).curvatureTensor x = 0 := by
  let X (a : Fin (2 * m + 1) → ℝ) :
      Π y : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y := fun _ ↦ a
  have hX (a) : ContMDiff 𝓘(ℝ, Fin (2 * m + 1) → ℝ) 𝓘(ℝ, Fin (2 * m + 1) → ℝ).tangent ∞
      (T% (X a)) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hpar (a y) (v : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y) :
      flatAlmostContactLC m (X a) y v = 0 := by
    let v' : Fin (2 * m + 1) → ℝ := v
    change fderiv ℝ (fun _ : Fin (2 * m + 1) → ℝ ↦ a) y v' = 0
    rw [fderiv_const_apply, zero_apply]
  ext u v w
  let u' : Fin (2 * m + 1) → ℝ := u; let v' : Fin (2 * m + 1) → ℝ := v
  let w' : Fin (2 * m + 1) → ℝ := w
  change (flatAlmostContactLC m).curvatureTensor x (X u' x) (X v' x) (X w' x) = 0
  rw [(flatAlmostContactLC m).curvatureTensor_apply x (hX u') (hX v') (hX w'),
    curvatureOperator_apply]
  have h0 : (fun y ↦ flatAlmostContactLC m (X w') y (X v' y)) = X 0 :=
    funext fun y ↦ hpar w' y (X v' y)
  have h1 : (fun y ↦ flatAlmostContactLC m (X w') y (X u' y)) = X 0 :=
    funext fun y ↦ hpar w' y (X u' y)
  rw [h0, h1, hpar 0 x, hpar 0 x, hpar w' x]; simp

/-- `flatAlmostContact ε hε` is cosymplectic (`∇⁰ φ = 0`) with respect to
`flatAlmostContactLC m`. -/
theorem isCosymplectic_flatAlmostContact {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1) :
    (flatAlmostContact ε hε).IsCosymplectic (flatAlmostContactLC m) := by
  rw [IndefiniteAlmostContactMetric.isCosymplectic_iff]; intro x u v
  let u' : Fin (2 * m + 1) → ℝ := u; let v' : Fin (2 * m + 1) → ℝ := v
  let Y : Π y : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y := fun _ ↦ v'
  have hY : MDifferentiableAt 𝓘(ℝ, Fin (2 * m + 1) → ℝ) 𝓘(ℝ, Fin (2 * m + 1) → ℝ).tangent
      (T% Y) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v')
  change (flatAlmostContact ε hε).covDerivPhi (flatAlmostContactLC m) x u (Y x) = 0
  rw [(flatAlmostContact ε hε).covDerivPhi_apply (flatAlmostContactLC m) hY u,
    flatAlmostContactLC_apply, flatAlmostContactLC_apply]
  have heq : (fun y ↦ (flatAlmostContact ε hε).φ y (Y y)) =
      fun _ : Fin (2 * m + 1) → ℝ ↦ modelPhiLinear m v' := by
    funext y; rw [IndefiniteAlmostContactMetric.φ_def]; rfl
  have hconst₁ : fderiv ℝ (fun y ↦ (flatAlmostContact ε hε).φ y (Y y)) x u =
      (0 : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) := by
    change fderiv ℝ (fun y ↦ (flatAlmostContact ε hε).φ y (Y y)) x u' = 0
    rw [heq, fderiv_const_apply, zero_apply]
  have hconst₂ : fderiv ℝ Y x u = (0 : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) := by
    change fderiv ℝ (fun _ : Fin (2 * m + 1) → ℝ ↦ v') x u' = 0
    rw [fderiv_const_apply, zero_apply]
  rw [hconst₁, hconst₂, map_zero, sub_zero]

/-- `flatAlmostContact ε hε` is nearly cosymplectic with respect to `flatAlmostContactLC m`. -/
theorem isNearlyCosymplectic_flatAlmostContact {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1) :
    (flatAlmostContact ε hε).IsNearlyCosymplectic (flatAlmostContactLC m) :=
  (isCosymplectic_flatAlmostContact ε hε).isNearlyCosymplectic

/-- The nearly cosymplectic structural operator `H` of `flatAlmostContact ε hε` vanishes. -/
@[simp, grind =] theorem nearlyCosymplecticOp_flatAlmostContact {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1) (x : Fin (2 * m + 1) → ℝ) :
    (flatAlmostContact ε hε).nearlyCosymplecticOp (flatAlmostContactLC m) x = 0 :=
  (isCosymplectic_flatAlmostContact ε hε).nearlyCosymplecticOp_eq_zero x

/-- Evaluation of the semi-symmetric non-metric connection of `flatAlmostContact ε hε`. -/
@[grind =] theorem semiSymmetricNonMetricConn_flatAlmostContact_apply {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1)
    (Y : Π x : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    (flatAlmostContact ε hε).semiSymmetricNonMetricConn (flatAlmostContactLC m) Y x u =
      flatAlmostContactLC m Y x u + (Y x : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) • u := by
  rw [IndefiniteAlmostContactMetric.semiSymmetricNonMetricConn_apply, flatAlmostContact_η_apply]

/-- Closed-form curvature tensor of the semi-symmetric non-metric connection on the flat
cosymplectic family `flatAlmostContact ε hε`. -/
theorem curvatureTensor_ssnm_flatAlmostContact {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ)
    (u v w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    ((flatAlmostContact ε hε).semiSymmetricNonMetricConn (flatAlmostContactLC m)).curvatureTensor
        x u v w =
      ((v : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) *
          (w : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m))) • u -
        ((u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) *
          (w : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m))) • v := by
  rw [(flatAlmostContact ε hε).curvatureTensor_semiSymmetricNonMetricConn
    (isLeviCivitaConnection_flatAlmostContactLC ε hε) x u v w]
  have hξ : ∀ z, flatAlmostContactLC m (flatAlmostContact ε hε).ξ x z = 0 := fun z ↦ by
    let z' : Fin (2 * m + 1) → ℝ := z
    have heq : (flatAlmostContact ε hε).ξ =
        fun _ : Fin (2 * m + 1) → ℝ ↦ (Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ) :=
      funext (flatAlmostContact_ξ ε hε)
    change fderiv ℝ (flatAlmostContact ε hε).ξ x z' = 0
    rw [heq, fderiv_const_apply, zero_apply]
  have hcurv0 : (flatAlmostContactLC m).curvatureTensor x u v w = 0 := by
    rw [curvatureTensor_flatAlmostContactLC]; rfl
  rw [hcurv0, hξ u, hξ v]
  simp only [map_zero, zero_apply, zero_sub, neg_smul, zero_add, flatAlmostContact_η_apply]
  module

end FlatCosymplectic

/-- Causal sign identity `∀ k, (![-1, 1] k) ^ 2 = 1` for the `5D` horizontal sign pair `![-1, 1]`.
-/
theorem isCausal_sign5 : ∀ k : Fin 2, (![-1, 1] : Fin 2 → ℝ) k ^ 2 = 1 :=
  fun k ↦ by fin_cases k <;> norm_num

section FlatCosymplectic5

/-- `flatAlmostContactSign ![-1, 1]` equals `LinearMap.BilinForm.lightlikeModel5Sign`. -/
theorem flatAlmostContactSign_eq_lightlikeModel5Sign :
    flatAlmostContactSign (![-1, 1] : Fin 2 → ℝ) = LinearMap.BilinForm.lightlikeModel5Sign := by
  ext i; fin_cases i <;>
    simp [flatAlmostContactSign_def, LinearMap.BilinForm.lightlikeModel5Sign_def]

/-- `5`-dimensional flat metric of signature `(3, 2)` (`-dx₀² - dx₁² + dx₂² + dx₃² + dx₄²`). -/
@[expose] def flatCosymplecticMetric5 :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 5 → ℝ)) (M := Fin 5 → ℝ) :=
  flatAlmostContactMetric (![-1, 1] : Fin 2 → ℝ) isCausal_sign5

theorem flatCosymplecticMetric5_def :
    flatCosymplecticMetric5 = flatAlmostContactMetric (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 := by
  rfl

/-- `flatCosymplecticMetric5` coincides fiberwise with `LinearMap.BilinForm.lightlikeModel5Bilin`.
-/
@[simp, grind =] theorem flatCosymplecticMetric5_apply (x : Fin 5 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    flatCosymplecticMetric5 x u v = LinearMap.BilinForm.lightlikeModel5Bilin u v := by
  rw [flatCosymplecticMetric5_def, flatAlmostContactMetric_apply,
    flatAlmostContactSign_eq_lightlikeModel5Sign, LinearMap.BilinForm.lightlikeModel5Bilin_def]

private def model5SignatureIso :
    QuadraticMap.IsometryEquiv (QuadraticForm.realSignatureForm 3 2)
      LinearMap.BilinForm.lightlikeModel5Bilin.toQuadraticMap where
  toLinearEquiv :=
    { toFun p := ![p (Sum.inr 0), p (Sum.inr 1), p (Sum.inl 0), p (Sum.inl 1), p (Sum.inl 2)]
      invFun u := Sum.elim ![u 2, u 3, u 4] ![u 0, u 1]
      left_inv p := by
        ext x; rcases x with i | j
        · fin_cases i <;> rfl
        · fin_cases j <;> rfl
      right_inv u := by ext i; fin_cases i <;> rfl
      map_add' p q := by ext i; fin_cases i <;> simp
      map_smul' c p := by ext i; fin_cases i <;> simp }
  map_app' p := by
    simp only [LinearMap.BilinMap.toQuadraticMap_apply,
      LinearMap.BilinForm.lightlikeModel5Bilin_apply, QuadraticForm.realSignatureForm_apply,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Every point of `Fin 5 → ℝ` has signature `(3, 2)` under `flatCosymplecticMetric5`. -/
theorem flatCosymplecticMetric5_signature (x : Fin 5 → ℝ) :
    flatCosymplecticMetric5.signature x = (3, 2) := by
  have heq : QuadraticMap.Equivalent (QuadraticForm.realSignatureForm 3 2)
      (flatCosymplecticMetric5 x).toBilinForm.toQuadraticMap := by
    refine ⟨model5SignatureIso.trans
      { toLinearEquiv := LinearEquiv.refl ℝ (Fin 5 → ℝ)
        map_app' := fun u ↦ ?_ }⟩
    change (flatCosymplecticMetric5 x) u u = LinearMap.BilinForm.lightlikeModel5Bilin u u
    exact flatCosymplecticMetric5_apply x u u
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst, ← heq.sigPos_eq,
          QuadraticForm.sigPos_realSignatureForm])
    (by rw [ContMDiffNondegenerateMetric.signature_snd, ← heq.sigNeg_eq,
          QuadraticForm.sigNeg_realSignatureForm])

/-- `5`-dimensional flat cosymplectic almost contact metric model of signature `(3, 2)`. -/
def flatCosymplecticModel5 :
    IndefiniteAlmostContactMetric 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) flatCosymplecticMetric5 :=
  flatAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5

theorem flatCosymplecticModel5_def :
    flatCosymplecticModel5 = flatAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 := by rfl

/-- Flat Levi-Civita connection on `Fin 5 → ℝ` for `flatCosymplecticMetric5`. -/
def flatCosymplecticLC5 :
    CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun x : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :=
  flatAlmostContactLC 2

theorem flatCosymplecticLC5_def : flatCosymplecticLC5 = flatAlmostContactLC 2 := by rfl

/-- Smoothness of `flatCosymplecticLC5`. -/
instance instContMDiffCovariantDerivativeFlatCosymplecticLC5 :
    ContMDiffCovariantDerivative flatCosymplecticLC5 ∞ :=
  instContMDiffCovariantDerivativeFlatAlmostContactLC 2

/-- `flatCosymplecticLC5` is the Levi-Civita connection of `flatCosymplecticMetric5`. -/
theorem isLeviCivitaConnection_flatCosymplecticLC5 :
    flatCosymplecticMetric5.IsLeviCivitaConnection flatCosymplecticLC5 :=
  isLeviCivitaConnection_flatAlmostContactLC (![-1, 1] : Fin 2 → ℝ) isCausal_sign5

/-- `flatCosymplecticModel5` is cosymplectic with respect to `flatCosymplecticLC5`. -/
theorem isCosymplectic_flatCosymplecticModel5 :
    flatCosymplecticModel5.IsCosymplectic flatCosymplecticLC5 :=
  isCosymplectic_flatAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5

/-- The nearly cosymplectic structural operator of `flatCosymplecticModel5` vanishes. -/
@[simp, grind =] theorem nearlyCosymplecticOp_flatCosymplecticModel5 (x : Fin 5 → ℝ) :
    flatCosymplecticModel5.nearlyCosymplecticOp flatCosymplecticLC5 x = 0 :=
  nearlyCosymplecticOp_flatAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 x

/-- Although `flatCosymplecticLC5` is Riemann-flat, the semi-symmetric non-metric connection of
`flatCosymplecticModel5` has non-vanishing curvature on `(![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1])`. -/
theorem curvatureTensor_ssnm_flatCosymplecticModel5_ne_zero :
    (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5).curvatureTensor 0
        ![1, 0, 0, 0, 0] ![0, 0, 0, 0, 1] ![0, 0, 0, 0, 1] ≠ 0 := by
  let e₀ : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
  let e₄ : Fin 5 → ℝ := ![0, 0, 0, 0, 1]
  have hc := curvatureTensor_ssnm_flatAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5
    0 e₀ e₄ e₄
  change (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5).curvatureTensor 0
      e₀ e₄ e₄ = _ at hc
  rw [hc]
  intro h0
  have hval : ((e₄ (Fin.last (2 * 2)) * e₄ (Fin.last (2 * 2))) • e₀ -
      (e₀ (Fin.last (2 * 2)) * e₄ (Fin.last (2 * 2))) • e₄) 0 =
      (0 : Fin 5 → ℝ) 0 := congrFun h0 0
  have hlast : (Fin.last (2 * 2) : Fin 5) = 4 := rfl
  rw [hlast] at hval
  norm_num [e₀, e₄] at hval

end FlatCosymplectic5

/-! ### 3. Warped `(-1)`-Kenmotsu Pseudo-Euclidean Family and `5D` Flat-SSNM Model -/

section WarpedKenmotsu

private def reebDualCLM (m : ℕ) :
    (Fin (2 * m + 1) → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (Fin.last (2 * m))).smulRight
    (ContinuousLinearMap.proj (Fin.last (2 * m)))

/-- Warped indefinite metric `dz² + e^{-2z} ∑_k ε_k (dx_k² + dy_k²)` on `Fin (2 * m + 1) → ℝ`. -/
def warpedKenmotsuMetric {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin (2 * m + 1) → ℝ)) (M := Fin (2 * m + 1) → ℝ) where
  toContMDiffSection :=
    ⟨fun x ↦ reebDualCLM m + Real.exp (-2 * x (Fin.last (2 * m))) • modelHorizCLM ε, by
      have hc1 := contMDiff_const_bilin_modelSpace (reebDualCLM m)
      have hc2 := contMDiff_const_bilin_modelSpace (modelHorizCLM ε)
      let pZ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ)
        (Fin.last (2 * m))
      have hz : ContMDiff 𝓘(ℝ, Fin (2 * m + 1) → ℝ) 𝓘(ℝ, ℝ) ∞
          (fun x : Fin (2 * m + 1) → ℝ ↦ Real.exp (-2 * x (Fin.last (2 * m)))) :=
        (Real.contDiff_exp.comp (contDiff_const.mul pZ.contDiff)).contMDiff
      exact contMDiffOn_univ.1 (hc1.contMDiffOn.add_section
        (hz.contMDiffOn.smul_section hc2.contMDiffOn))⟩
  symm x := ⟨fun u v ↦ by
    let u' : Fin (2 * m + 1) → ℝ := u
    let v' : Fin (2 * m + 1) → ℝ := v
    change u' (Fin.last (2 * m)) * v' (Fin.last (2 * m)) +
        Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε u' v' =
      v' (Fin.last (2 * m)) * u' (Fin.last (2 * m)) +
        Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε v' u'
    rw [mul_comm (u' _), modelHorizCLM_comm]⟩
  nondegenerate x := by
    have hsep : ((reebDualCLM m +
        Real.exp (-2 * x (Fin.last (2 * m))) • modelHorizCLM ε).toBilinForm).SeparatingLeft := by
      intro u hu
      have hexp : Real.exp (-2 * x (Fin.last (2 * m))) ≠ 0 := Real.exp_ne_zero _
      have huz : u (Fin.last (2 * m)) = 0 := by
        have h := hu (Pi.single (Fin.last (2 * m)) 1)
        simpa [reebDualCLM, modelHorizCLM_xi_right] using h
      ext i
      change u i = 0
      by_cases hi : i.1 < 2 * m
      · let k : Fin m := ⟨i.1 / 2, by omega⟩
        have hεk : ε k ≠ 0 := fun h0 ↦ by have h1 := hε k; rw [h0] at h1; norm_num at h1
        have hval := hu (Pi.single i 1)
        have hne_last : Fin.last (2 * m) ≠ i := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hiz : (Pi.single i (1 : ℝ) : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) = 0 :=
          Pi.single_eq_of_ne (M := fun _ : Fin (2 * m + 1) ↦ ℝ) hne_last 1
        change u (Fin.last (2 * m)) * (Pi.single i 1 : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) +
          Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε u (Pi.single i 1) = 0 at hval
        rw [hiz, mul_zero, zero_add, mul_eq_zero] at hval
        have hm0 : modelHorizCLM ε u (Pi.single i 1) = 0 := hval.resolve_left hexp
        rw [modelHorizCLM_apply, Finset.sum_eq_single k] at hm0
        · by_cases hev : i.1 % 2 = 0
          · have hi_eq : i = ⟨2 * k.1, by omega⟩ := by ext; dsimp [k]; omega
            have hne : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ i := by
              intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
            rw [Pi.single_eq_of_ne hne, mul_zero, add_zero, hi_eq, Pi.single_eq_same, mul_one,
              mul_eq_zero] at hm0
            rw [hi_eq]; exact hm0.resolve_left hεk
          · have hi_eq : i = ⟨2 * k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
            have hne : (⟨2 * k.1, by omega⟩ : Fin (2 * m + 1)) ≠ i := by
              intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
            rw [Pi.single_eq_of_ne hne, mul_zero, zero_add, hi_eq, Pi.single_eq_same, mul_one,
              mul_eq_zero] at hm0
            rw [hi_eq]; exact hm0.resolve_left hεk
        · intro j _ hjk
          have hne0 : (⟨2 * j.1, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun h ↦ hjk <| by
            ext; have := congrArg Fin.val h; dsimp [k] at this ⊢; omega
          have hne1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun h ↦ hjk <| by
            ext; have := congrArg Fin.val h; dsimp [k] at this ⊢; omega
          simp [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · have hi_eq : i = Fin.last (2 * m) := by ext; simp; omega
        rw [hi_eq, huz]
    exact ⟨hsep, fun u hu ↦ hsep u fun v ↦ by
      let u' : Fin (2 * m + 1) → ℝ := u
      let v' : Fin (2 * m + 1) → ℝ := v
      let z := Fin.last (2 * m)
      have hcomm : (reebDualCLM m + Real.exp (-2 * x z) • modelHorizCLM ε) u' v' =
          (reebDualCLM m + Real.exp (-2 * x z) • modelHorizCLM ε) v' u' := by
        change u' z * v' z + Real.exp (-2 * x z) * modelHorizCLM ε u' v' =
          v' z * u' z + Real.exp (-2 * x z) * modelHorizCLM ε v' u'
        rw [mul_comm (u' _), modelHorizCLM_comm]
      exact hcomm.trans (hu v)⟩

@[simp, grind =]
theorem warpedKenmotsuMetric_apply {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    warpedKenmotsuMetric ε hε x u v =
      (u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) *
        (v : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) +
        Real.exp (-2 * x (Fin.last (2 * m))) *
          ∑ k : Fin m, ε k *
            ((u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ *
                (v : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ +
              (u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩ *
                (v : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩) := by rfl

/-- Indefinite almost contact metric structure on the warped pseudo-Euclidean space
`(Fin (2 * m + 1) → ℝ, warpedKenmotsuMetric ε hε)`. -/
def warpedKenmotsuAlmostContact {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1) :
    IndefiniteAlmostContactMetric 𝓘(ℝ, Fin (2 * m + 1) → ℝ)
      (Fin (2 * m + 1) → ℝ) (warpedKenmotsuMetric ε hε) where
  toAlmostContact _ := modelAlmostContact m
  contMDiff_ξ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  contMDiff_φ_apply _ hX :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
      ((modelPhiCLM m).contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX))
  metric_φ_φ x u v := by
    let u' : Fin (2 * m + 1) → ℝ := u
    let v' : Fin (2 * m + 1) → ℝ := v
    change (modelPhiLinear m u') (Fin.last (2 * m)) * (modelPhiLinear m v') (Fin.last (2 * m)) +
        Real.exp (-2 * x (Fin.last (2 * m))) *
          modelHorizCLM ε (modelPhiLinear m u') (modelPhiLinear m v') =
      (u' (Fin.last (2 * m)) * v' (Fin.last (2 * m)) +
        Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε u' v') -
        u' (Fin.last (2 * m)) * v' (Fin.last (2 * m))
    rw [modelPhiLinear_last, modelPhiLinear_last, modelHorizCLM_phi_phi]; ring

@[simp, grind =] theorem warpedKenmotsuAlmostContact_ξ {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1) (x : Fin (2 * m + 1) → ℝ) :
    (warpedKenmotsuAlmostContact ε hε).ξ x =
      (Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ) := by
  rw [IndefiniteAlmostContactMetric.ξ_def]; rfl

@[simp, grind =] theorem warpedKenmotsuAlmostContact_η_apply {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    (warpedKenmotsuAlmostContact ε hε).η x u =
      (u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) := by
  rw [IndefiniteAlmostContactMetric.η_def]; rfl

@[simp, grind =] theorem warpedKenmotsuAlmostContact_φ_even {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) (k : Fin m) :
    ((warpedKenmotsuAlmostContact ε hε).φ x u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ =
      -(u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩ := by
  rw [IndefiniteAlmostContactMetric.φ_def]; exact modelPhiLinear_even u k

@[simp, grind =] theorem warpedKenmotsuAlmostContact_φ_odd {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) (k : Fin m) :
    ((warpedKenmotsuAlmostContact ε hε).φ x u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩ =
      (u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ := by
  rw [IndefiniteAlmostContactMetric.φ_def]; exact modelPhiLinear_odd u k

@[simp, grind =] theorem warpedKenmotsuAlmostContact_φ_last {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    ((warpedKenmotsuAlmostContact ε hε).φ x u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) = 0 := by
  rw [IndefiniteAlmostContactMetric.φ_def]; exact modelPhiLinear_last u

private def warpedChristoffelBilin1 {m : ℕ} :
    LinearMap.BilinMap ℝ (Fin (2 * m + 1) → ℝ) (Fin (2 * m + 1) → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun y u ↦ -(u (Fin.last (2 * m)) • warpedHorizProj m y) -
      y (Fin.last (2 * m)) • warpedHorizProj m u)
    (fun y₁ y₂ u ↦ by simp only [Pi.add_apply, map_add]; module)
    (fun c y u ↦ by simp only [Pi.smul_apply, map_smul, smul_eq_mul]; module)
    (fun y u₁ u₂ ↦ by simp only [Pi.add_apply, map_add]; module)
    (fun c y u ↦ by simp only [Pi.smul_apply, map_smul, smul_eq_mul]; module)

private def warpedChristoffelBilin2 {m : ℕ} (ε : Fin m → ℝ) :
    LinearMap.BilinMap ℝ (Fin (2 * m + 1) → ℝ) (Fin (2 * m + 1) → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun y u ↦ modelHorizCLM ε u y • Pi.single (Fin.last (2 * m)) 1)
    (fun y₁ y₂ u ↦ by simp only [map_add, add_smul])
    (fun c y u ↦ by simp only [map_smul, smul_eq_mul, mul_smul])
    (fun y u₁ u₂ ↦ by simp only [map_add, add_apply, add_smul])
    (fun c y u ↦ by simp only [map_smul, smul_apply, smul_eq_mul, mul_smul])

private def warpedChristoffelModel {m : ℕ} (ε : Fin m → ℝ) (x : Fin (2 * m + 1) → ℝ) :
    (Fin (2 * m + 1) → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) :=
  warpedChristoffelBilin1.toContinuousBilinearMap +
    Real.exp (-2 * x (Fin.last (2 * m))) • (warpedChristoffelBilin2 ε).toContinuousBilinearMap

private theorem warpedChristoffelModel_apply {m : ℕ} (ε : Fin m → ℝ)
    (x y u : Fin (2 * m + 1) → ℝ) :
    warpedChristoffelModel ε x y u =
      -(u (Fin.last (2 * m)) • warpedHorizProj m y) -
        y (Fin.last (2 * m)) • warpedHorizProj m u +
        (Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε u y) •
          Pi.single (Fin.last (2 * m)) 1 := by
  change -(u (Fin.last (2 * m)) • warpedHorizProj m y) -
      y (Fin.last (2 * m)) • warpedHorizProj m u +
      Real.exp (-2 * x (Fin.last (2 * m))) •
        (modelHorizCLM ε u y • Pi.single (Fin.last (2 * m)) 1) = _
  rw [smul_smul]

private theorem warpedChristoffelModel_comm {m : ℕ} (ε : Fin m → ℝ)
    (x y u : Fin (2 * m + 1) → ℝ) :
    warpedChristoffelModel ε x y u = warpedChristoffelModel ε x u y := by
  rw [warpedChristoffelModel_apply, warpedChristoffelModel_apply, modelHorizCLM_comm ε u y]
  abel

/-- Explicit smooth Levi-Civita connection of `warpedKenmotsuMetric ε hε` on
`Fin (2 * m + 1) → ℝ`. -/
def warpedKenmotsuLC {m : ℕ} (ε : Fin m → ℝ) :
    CovariantDerivative 𝓘(ℝ, Fin (2 * m + 1) → ℝ) (Fin (2 * m + 1) → ℝ)
      (fun x : Fin (2 * m + 1) → ℝ ↦ TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :=
  (flatAlmostContactLC m).addOneForm fun x ↦ warpedChristoffelModel ε x

theorem warpedKenmotsuLC_def {m : ℕ} (ε : Fin m → ℝ)
    (Y : Π x : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    warpedKenmotsuLC ε Y x u =
      (fderiv ℝ Y x u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) -
        ((u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) • warpedHorizProj m (Y x) :
          Fin (2 * m + 1) → ℝ) -
        ((Y x : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) • warpedHorizProj m u :
          Fin (2 * m + 1) → ℝ) +
        ((Real.exp (-2 * x (Fin.last (2 * m))) *
          ∑ k : Fin m, ε k *
            ((u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ *
                (Y x : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ +
              (u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩ *
                (Y x : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩)) •
          Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ) := by
  let u' : Fin (2 * m + 1) → ℝ := u
  let yx : Fin (2 * m + 1) → ℝ := Y x
  let dy : Fin (2 * m + 1) → ℝ := fderiv ℝ Y x u'
  change (dy + warpedChristoffelModel ε x yx u' : Fin (2 * m + 1) → ℝ) =
    (dy - u' (Fin.last (2 * m)) • warpedHorizProj m yx -
      yx (Fin.last (2 * m)) • warpedHorizProj m u' +
      (Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε u' yx) •
        Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ)
  rw [warpedChristoffelModel_apply]
  abel

@[simp, grind =]
theorem warpedKenmotsuLC_apply {m : ℕ} (ε : Fin m → ℝ)
    (Y : Π x : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    warpedKenmotsuLC ε Y x u =
      (fderiv ℝ Y x u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) -
        ((u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) • warpedHorizProj m (Y x) :
          Fin (2 * m + 1) → ℝ) -
        ((Y x : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) • warpedHorizProj m u :
          Fin (2 * m + 1) → ℝ) +
        ((Real.exp (-2 * x (Fin.last (2 * m))) *
          ∑ k : Fin m, ε k *
            ((u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ *
                (Y x : Fin (2 * m + 1) → ℝ) ⟨2 * k.1, by omega⟩ +
              (u : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩ *
                (Y x : Fin (2 * m + 1) → ℝ) ⟨2 * k.1 + 1, by omega⟩)) •
          Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ) :=
  warpedKenmotsuLC_def ε Y x u

/-- Smoothness of `warpedKenmotsuLC ε`. -/
instance instContMDiffCovariantDerivativeWarpedKenmotsuLC {m : ℕ} (ε : Fin m → ℝ) :
    ContMDiffCovariantDerivative (warpedKenmotsuLC ε) ∞ where
  contMDiff :=
    { contMDiff := fun {σ} hσ ↦ by
        rw [contMDiffOn_univ] at hσ ⊢
        have hσd : ContDiff ℝ ∞ σ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hσ
        refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ warpedKenmotsuLC ε σ x)).2
          fun X hX ↦ ?_
        have hXd : ContDiff ℝ ∞ X := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
        refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 ?_
        let pZ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ)
          (Fin.last (2 * m))
        have h1 : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ σ x (X x)) :=
          (hσd.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply hXd
        have h2 : ContDiff ℝ ∞ (fun x ↦ X x (Fin.last (2 * m)) • warpedHorizProj m (σ x)) :=
          (pZ.contDiff.comp hXd).smul ((warpedHorizProj m).contDiff.comp hσd)
        have h3 : ContDiff ℝ ∞ (fun x ↦ σ x (Fin.last (2 * m)) • warpedHorizProj m (X x)) :=
          (pZ.contDiff.comp hσd).smul ((warpedHorizProj m).contDiff.comp hXd)
        have hz : ContDiff ℝ ∞ (fun x : Fin (2 * m + 1) → ℝ ↦
            Real.exp (-2 * x (Fin.last (2 * m)))) :=
          Real.contDiff_exp.comp (contDiff_const.mul pZ.contDiff)
        have h4 : ContDiff ℝ ∞ (fun x ↦
            (Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε (X x) (σ x)) •
              (Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ)) :=
          (hz.mul ((modelHorizCLM ε).isBoundedBilinearMap.contDiff.comp
            (hXd.prodMk hσd))).smul contDiff_const
        have heq : (fun x ↦ (warpedKenmotsuLC ε σ x (X x) : Fin (2 * m + 1) → ℝ)) =
            fun x ↦ fderiv ℝ σ x (X x) - X x (Fin.last (2 * m)) • warpedHorizProj m (σ x) -
              σ x (Fin.last (2 * m)) • warpedHorizProj m (X x) +
              (Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε (X x) (σ x)) •
                (Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ) :=
          funext fun x ↦ warpedKenmotsuLC_def ε σ x (X x)
        rw [heq]
        exact ((h1.sub h2).sub h3).add h4 }

private theorem hasFDerivAt_exp_neg_two_proj {m : ℕ} (x : Fin (2 * m + 1) → ℝ) :
    let z := Fin.last (2 * m)
    let pZ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ) z
    HasFDerivAt (fun y : Fin (2 * m + 1) → ℝ ↦ Real.exp (-2 * pZ y))
      ((Real.exp (-2 * pZ x) * (-2)) • pZ) x := by
  intro z pZ
  have hlin : HasFDerivAt (fun y : Fin (2 * m + 1) → ℝ ↦ (-2 : ℝ) * pZ y)
      ((-2 : ℝ) • pZ) x := by
    refine ((pZ.hasFDerivAt (x := x)).const_mul (-2 : ℝ)).congr_fderiv ?_
    ext v; simp
  refine ((Real.hasDerivAt_exp (-2 * pZ x)).comp_hasFDerivAt x hlin).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

/-- `warpedKenmotsuLC ε` is the Levi-Civita connection of `warpedKenmotsuMetric ε hε`. -/
theorem isLeviCivitaConnection_warpedKenmotsuLC {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1) :
    (warpedKenmotsuMetric ε hε).IsLeviCivitaConnection (warpedKenmotsuLC ε) where
  isMetricCompatible := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro x Y Z hY hZ u
    have hfY := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hfZ := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    let z := Fin.last (2 * m)
    let pZ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ) z
    have hdZ1 : HasFDerivAt (fun y : Fin (2 * m + 1) → ℝ ↦ pZ (Y y) * pZ (Z y))
        (pZ (Y x) • (pZ.comp (fderiv ℝ Z x)) + pZ (Z x) • (pZ.comp (fderiv ℝ Y x))) x :=
      (pZ.hasFDerivAt.comp x hfY.hasFDerivAt).mul (pZ.hasFDerivAt.comp x hfZ.hasFDerivAt)
    have hdExp := hasFDerivAt_exp_neg_two_proj x
    let B := (modelHorizCLM ε).isBoundedBilinearMap
    have hdB : HasFDerivAt (fun q : (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ) ↦
        modelHorizCLM ε q.1 q.2) (B.deriv (Y x, Z x)) (Y x, Z x) :=
      B.hasFDerivAt (Y x, Z x)
    have hdYZ : HasFDerivAt (fun y : Fin (2 * m + 1) → ℝ ↦
        ((Y y : Fin (2 * m + 1) → ℝ), (Z y : Fin (2 * m + 1) → ℝ)))
        ((fderiv ℝ Y x).prod (fderiv ℝ Z x)) x :=
      hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt
    have hdH : HasFDerivAt (fun y ↦ modelHorizCLM ε (Y y) (Z y))
        (B.deriv (Y x, Z x) ∘L (fderiv ℝ Y x).prod (fderiv ℝ Z x)) x :=
      HasFDerivAt.comp (g := fun q : (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ) ↦
        modelHorizCLM ε q.1 q.2) x hdB hdYZ
    have htot : HasFDerivAt (fun y ↦ warpedKenmotsuMetric ε hε y (Y y) (Z y)) _ x :=
      hdZ1.add (hdExp.mul hdH)
    rw [mvfderiv_eq_fderiv, htot.fderiv]
    let u' : Fin (2 * m + 1) → ℝ := u
    let yx : Fin (2 * m + 1) → ℝ := Y x
    let zx : Fin (2 * m + 1) → ℝ := Z x
    let dy : Fin (2 * m + 1) → ℝ := fderiv ℝ Y x u'
    let dz : Fin (2 * m + 1) → ℝ := fderiv ℝ Z x u'
    let gX : (Fin (2 * m + 1) → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) →L[ℝ] ℝ :=
      reebDualCLM m + Real.exp (-2 * x z) • modelHorizCLM ε
    have hpair (a b : Fin (2 * m + 1) → ℝ) :
        gX (warpedHorizProj m a) b = Real.exp (-2 * x z) * modelHorizCLM ε a b := by
      change (warpedHorizProj m a) z * b z +
          Real.exp (-2 * x z) * modelHorizCLM ε (warpedHorizProj m a) b = _
      rw [warpedHorizProj_last, zero_mul, zero_add, modelHorizCLM_warpedHorizProj_left]
    have hxi (b : Fin (2 * m + 1) → ℝ) : gX (Pi.single z 1) b = b z := by
      change (Pi.single z (1 : ℝ) : Fin (2 * m + 1) → ℝ) z * b z +
          Real.exp (-2 * x z) * modelHorizCLM ε (Pi.single z 1) b = b z
      rw [Pi.single_eq_same, one_mul, modelHorizCLM_comm, modelHorizCLM_xi_right, mul_zero,
        add_zero]
    have hgX_apply (a b : Fin (2 * m + 1) → ℝ) :
        gX a b = a z * b z + Real.exp (-2 * x z) * modelHorizCLM ε a b := rfl
    have hLHS : warpedKenmotsuMetric ε hε x (warpedKenmotsuLC ε Y x u) (Z x) =
        dy z * zx z + Real.exp (-2 * x z) * modelHorizCLM ε dy zx -
          u' z * (Real.exp (-2 * x z) * modelHorizCLM ε yx zx) -
          yx z * (Real.exp (-2 * x z) * modelHorizCLM ε u' zx) +
          Real.exp (-2 * x z) * modelHorizCLM ε u' yx * zx z := by
      change gX (dy + warpedChristoffelModel ε x yx u') zx = _
      rw [warpedChristoffelModel_apply]
      change gX (dy + (-(u' z • warpedHorizProj m yx) - yx z • warpedHorizProj m u' +
          (Real.exp (-2 * x z) * modelHorizCLM ε u' yx) • Pi.single z 1)) zx = _
      simp only [map_add, map_sub, map_neg, map_smul, add_apply, sub_apply, neg_apply,
        smul_apply, smul_eq_mul, hpair, hxi, hgX_apply dy zx]
      ring
    have hRHS : warpedKenmotsuMetric ε hε x (Y x) (warpedKenmotsuLC ε Z x u) =
        yx z * dz z + Real.exp (-2 * x z) * modelHorizCLM ε yx dz -
          u' z * (Real.exp (-2 * x z) * modelHorizCLM ε zx yx) -
          zx z * (Real.exp (-2 * x z) * modelHorizCLM ε u' yx) +
          Real.exp (-2 * x z) * modelHorizCLM ε u' zx * yx z := by
      rw [(warpedKenmotsuMetric ε hε).apply_comm x (Y x)]
      change gX (dz + warpedChristoffelModel ε x zx u') yx = _
      rw [warpedChristoffelModel_apply]
      change gX (dz + (-(u' z • warpedHorizProj m zx) - zx z • warpedHorizProj m u' +
          (Real.exp (-2 * x z) * modelHorizCLM ε u' zx) • Pi.single z 1)) yx = _
      simp only [map_add, map_sub, map_neg, map_smul, add_apply, sub_apply, neg_apply,
        smul_apply, smul_eq_mul, hpair, hxi, hgX_apply dz yx]
      rw [modelHorizCLM_comm ε dz yx]
      ring
    rw [hLHS, hRHS, modelHorizCLM_comm ε zx yx]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply, pZ,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    change yx z * dz z + zx z * dy z +
        (Real.exp (-2 * x z) * (modelHorizCLM ε yx dz + modelHorizCLM ε dy zx) +
          modelHorizCLM ε yx zx * (Real.exp (-2 * x z) * -2 * u' z)) = _
    ring
  torsion := (torsion_eq_zero_iff (warpedKenmotsuLC ε)).2 fun {X Y x} _ _ ↦ by
    rw [VectorField.mlieBracket_eq_lieBracket]
    change (fderiv ℝ Y x (X x) + warpedChristoffelModel ε x (Y x) (X x)) -
        (fderiv ℝ X x (Y x) + warpedChristoffelModel ε x (X x) (Y x)) =
      fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)
    rw [warpedChristoffelModel_comm ε x (Y x) (X x)]
    abel

/-- Reeb covariant derivative formula `∇⁰_u ξ = -u + η(u) • ξ` on the warped model. -/
theorem warpedKenmotsuLC_ξ {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    warpedKenmotsuLC ε (warpedKenmotsuAlmostContact ε hε).ξ x u =
      -u + (warpedKenmotsuAlmostContact ε hε).η x u • (warpedKenmotsuAlmostContact ε hε).ξ x := by
  let u' : Fin (2 * m + 1) → ℝ := u
  have hξ_eq : (warpedKenmotsuAlmostContact ε hε).ξ =
      fun _ : Fin (2 * m + 1) → ℝ ↦ (Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ) :=
    funext (warpedKenmotsuAlmostContact_ξ ε hε)
  have hfd : fderiv ℝ (warpedKenmotsuAlmostContact ε hε).ξ x u' = 0 := by
    rw [hξ_eq, fderiv_const_apply, zero_apply]
  let ξx : Fin (2 * m + 1) → ℝ := (warpedKenmotsuAlmostContact ε hε).ξ x
  have hξx : ξx = Pi.single (Fin.last (2 * m)) 1 := warpedKenmotsuAlmostContact_ξ ε hε x
  have hη : (warpedKenmotsuAlmostContact ε hε).η x u = u' (Fin.last (2 * m)) :=
    warpedKenmotsuAlmostContact_η_apply ε hε x u
  change (fderiv ℝ (warpedKenmotsuAlmostContact ε hε).ξ x u' +
      warpedChristoffelModel ε x ξx u' : Fin (2 * m + 1) → ℝ) =
    (-u' + (warpedKenmotsuAlmostContact ε hε).η x u • ξx : Fin (2 * m + 1) → ℝ)
  rw [hfd, zero_add, hξx, hη, warpedChristoffelModel_apply, warpedHorizProj_xi,
    modelHorizCLM_xi_right, warpedHorizProj_apply]
  simp only [Pi.single_eq_same]
  module

/-- Structure tensor derivative `(∇⁰_u φ) v = η(v) • φ u + g(u, φ v) • ξ` on the warped model. -/
theorem covDerivPhi_warpedKenmotsuAlmostContact {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    (warpedKenmotsuAlmostContact ε hε).covDerivPhi (warpedKenmotsuLC ε) x u v =
      (warpedKenmotsuAlmostContact ε hε).η x v • (warpedKenmotsuAlmostContact ε hε).φ x u +
        warpedKenmotsuMetric ε hε x u ((warpedKenmotsuAlmostContact ε hε).φ x v) •
          (warpedKenmotsuAlmostContact ε hε).ξ x := by
  let v' : Fin (2 * m + 1) → ℝ := v
  let u' : Fin (2 * m + 1) → ℝ := u
  let Y : Π y : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y := fun _ ↦ v'
  have hY : MDifferentiableAt 𝓘(ℝ, Fin (2 * m + 1) → ℝ) 𝓘(ℝ, Fin (2 * m + 1) → ℝ).tangent
      (T% Y) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v')
  change (warpedKenmotsuAlmostContact ε hε).covDerivPhi (warpedKenmotsuLC ε) x u (Y x) = _
  rw [(warpedKenmotsuAlmostContact ε hε).covDerivPhi_apply (warpedKenmotsuLC ε) hY u]
  have hφ_eq : ∀ y (w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y),
      ((warpedKenmotsuAlmostContact ε hε).φ y w : Fin (2 * m + 1) → ℝ) = modelPhiLinear m w :=
    fun y w ↦ by rw [IndefiniteAlmostContactMetric.φ_def]; rfl
  have hf1 : fderiv ℝ (fun y ↦ (warpedKenmotsuAlmostContact ε hε).φ y (Y y)) x u' = 0 := by
    have heq : (fun y ↦ (warpedKenmotsuAlmostContact ε hε).φ y (Y y)) =
        fun _ : Fin (2 * m + 1) → ℝ ↦ modelPhiLinear m v' := funext fun y ↦ hφ_eq y v'
    rw [heq, fderiv_const_apply, zero_apply]
  have hf2 : fderiv ℝ Y x u' = 0 := by dsimp only [Y]; rw [fderiv_const_apply, zero_apply]
  have hLHS : ((warpedKenmotsuLC ε (fun y ↦ (warpedKenmotsuAlmostContact ε hε).φ y (Y y)) x u -
      (warpedKenmotsuAlmostContact ε hε).φ x (warpedKenmotsuLC ε Y x u)) :
        Fin (2 * m + 1) → ℝ) =
    (fderiv ℝ (fun y ↦ (warpedKenmotsuAlmostContact ε hε).φ y (Y y)) x u' +
      warpedChristoffelModel ε x (modelPhiLinear m v') u') -
      modelPhiLinear m (fderiv ℝ Y x u' + warpedChristoffelModel ε x v' u') := by
    have h1 : (warpedKenmotsuLC ε (fun y ↦ (warpedKenmotsuAlmostContact ε hε).φ y (Y y)) x u :
        Fin (2 * m + 1) → ℝ) =
      fderiv ℝ (fun y ↦ (warpedKenmotsuAlmostContact ε hε).φ y (Y y)) x u' +
        warpedChristoffelModel ε x (modelPhiLinear m v') u' := by
      change fderiv ℝ (fun y ↦ (warpedKenmotsuAlmostContact ε hε).φ y (Y y)) x u' +
          warpedChristoffelModel ε x ((warpedKenmotsuAlmostContact ε hε).φ x (Y x)) u' = _
      rw [hφ_eq x (Y x)]
    have h2 : ((warpedKenmotsuAlmostContact ε hε).φ x (warpedKenmotsuLC ε Y x u) :
        Fin (2 * m + 1) → ℝ) =
      modelPhiLinear m (fderiv ℝ Y x u' + warpedChristoffelModel ε x v' u') :=
      hφ_eq x (warpedKenmotsuLC ε Y x u)
    exact congrArg₂ Sub.sub h1 h2
  have hRHS : (((warpedKenmotsuAlmostContact ε hε).η x v •
        (warpedKenmotsuAlmostContact ε hε).φ x u +
      warpedKenmotsuMetric ε hε x u ((warpedKenmotsuAlmostContact ε hε).φ x v) •
        (warpedKenmotsuAlmostContact ε hε).ξ x) : Fin (2 * m + 1) → ℝ) =
    v' (Fin.last (2 * m)) • modelPhiLinear m u' +
      (u' (Fin.last (2 * m)) * (modelPhiLinear m v') (Fin.last (2 * m)) +
        Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε u' (modelPhiLinear m v')) •
        Pi.single (Fin.last (2 * m)) 1 := by
    rw [warpedKenmotsuAlmostContact_η_apply, warpedKenmotsuAlmostContact_ξ,
      IndefiniteAlmostContactMetric.φ_def]
    rfl
  have heq_vec :
      (fderiv ℝ (fun y ↦ (warpedKenmotsuAlmostContact ε hε).φ y (Y y)) x u' +
        warpedChristoffelModel ε x (modelPhiLinear m v') u') -
      modelPhiLinear m (fderiv ℝ Y x u' + warpedChristoffelModel ε x v' u') =
      v' (Fin.last (2 * m)) • modelPhiLinear m u' +
        (u' (Fin.last (2 * m)) * (modelPhiLinear m v') (Fin.last (2 * m)) +
          Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε u' (modelPhiLinear m v')) •
          Pi.single (Fin.last (2 * m)) 1 := by
    rw [hf1, hf2, zero_add, zero_add, warpedChristoffelModel_apply, warpedChristoffelModel_apply]
    simp only [warpedHorizProj_modelPhiLinear, modelPhiLinear_last, zero_smul, sub_zero, mul_zero,
      zero_add, map_add, map_sub, map_neg, map_smul, modelPhiLinear_warpedHorizProj,
      modelPhiLinear_xi, smul_zero, add_zero]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact hLHS.trans (heq_vec.trans hRHS.symm)

/-- `warpedKenmotsuAlmostContact ε hε` is an indefinite `(-1)`-Kenmotsu manifold. -/
theorem isBetaKenmotsu_warpedKenmotsuAlmostContact {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1) :
    (warpedKenmotsuAlmostContact ε hε).IsBetaKenmotsu (warpedKenmotsuLC ε) (-1) := by
  rw [IndefiniteAlmostContactMetric.isBetaKenmotsu_iff]
  intro x u v
  rw [covDerivPhi_warpedKenmotsuAlmostContact,
    (warpedKenmotsuAlmostContact ε hε).apply_φ_left x u v]
  module

/-- Evaluation of the semi-symmetric non-metric connection on `warpedKenmotsuAlmostContact ε hε`:
`∇_u Y x = fderiv ℝ Y x u - u_z • warpedHorizProj (Y x) + g_x(u, Y x) • e_z`. -/
@[grind =] theorem semiSymmetricNonMetricConn_warpedKenmotsuAlmostContact_apply {m : ℕ}
    (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (Y : Π x : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    (warpedKenmotsuAlmostContact ε hε).semiSymmetricNonMetricConn (warpedKenmotsuLC ε) Y x u =
      ((fderiv ℝ Y x (u : Fin (2 * m + 1) → ℝ) -
        (u : Fin (2 * m + 1) → ℝ) (Fin.last (2 * m)) • warpedHorizProj m (Y x) +
        warpedKenmotsuMetric ε hε x u (Y x) • Pi.single (Fin.last (2 * m)) 1 :
          Fin (2 * m + 1) → ℝ) : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) := by
  let u' : Fin (2 * m + 1) → ℝ := u
  let yx : Fin (2 * m + 1) → ℝ := Y x
  rw [IndefiniteAlmostContactMetric.semiSymmetricNonMetricConn_apply,
    warpedKenmotsuAlmostContact_η_apply]
  change ((fderiv ℝ Y x u' + warpedChristoffelModel ε x yx u') + yx (Fin.last (2 * m)) • u' :
      Fin (2 * m + 1) → ℝ) =
    (fderiv ℝ Y x u' - u' (Fin.last (2 * m)) • warpedHorizProj m yx +
      (u' (Fin.last (2 * m)) * yx (Fin.last (2 * m)) +
        Real.exp (-2 * x (Fin.last (2 * m))) * modelHorizCLM ε u' yx) •
        Pi.single (Fin.last (2 * m)) 1 : Fin (2 * m + 1) → ℝ)
  rw [warpedChristoffelModel_apply, warpedHorizProj_apply m u', smul_sub, smul_smul, add_smul,
    mul_comm (yx _)]
  abel

/-- The semi-symmetric non-metric connection of `warpedKenmotsuAlmostContact ε hε` has identically
vanishing curvature tensor (`R̄ = 0`), realizing the `c = 0` space-form rigidity model. -/
@[simp, grind =]
theorem curvatureTensor_ssnm_warpedKenmotsuAlmostContact {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ k, ε k ^ 2 = 1) (x : Fin (2 * m + 1) → ℝ)
    (u v w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    ((warpedKenmotsuAlmostContact ε hε).semiSymmetricNonMetricConn
        (warpedKenmotsuLC ε)).curvatureTensor x u v w = 0 := by
  let S := warpedKenmotsuAlmostContact ε hε
  let cov := S.semiSymmetricNonMetricConn (warpedKenmotsuLC ε)
  let z := Fin.last (2 * m)
  let pZ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ) z
  let eZ : Fin (2 * m + 1) → ℝ := Pi.single z 1
  let X (a : Fin (2 * m + 1) → ℝ) :
      Π y : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y := fun _ ↦ a
  have hX (a) : ContMDiff 𝓘(ℝ, Fin (2 * m + 1) → ℝ) 𝓘(ℝ, Fin (2 * m + 1) → ℝ).tangent ∞
      (T% (X a)) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  let u' : Fin (2 * m + 1) → ℝ := u
  let v' : Fin (2 * m + 1) → ℝ := v
  let w' : Fin (2 * m + 1) → ℝ := w
  change cov.curvatureTensor x (X u' x) (X v' x) (X w' x) = 0
  rw [cov.curvatureTensor_apply x (hX u') (hX v') (hX w'), curvatureOperator_apply,
    VectorField.mlieBracket_const_model_space, map_zero, sub_zero]
  have hstep (a b : Fin (2 * m + 1) → ℝ) :
      (cov (fun y ↦ cov (X w') y (X b y)) x (X a x) : Fin (2 * m + 1) → ℝ) =
        (a z * b z) • warpedHorizProj m w' +
          (a z * b z * w' z -
            a z * Real.exp (-2 * x z) * modelHorizCLM ε b w' -
            b z * Real.exp (-2 * x z) * modelHorizCLM ε a w') • eZ := by
    let G : (Fin (2 * m + 1) → ℝ) → (Fin (2 * m + 1) → ℝ) := fun y ↦
      -(b z • warpedHorizProj m w') +
        (b z * w' z + Real.exp (-2 * y z) * modelHorizCLM ε b w') • eZ
    have hinner : (fun y ↦ cov (X w') y (X b y)) =
        (fun y ↦ (G y : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y)) := by
      funext y
      have hc := semiSymmetricNonMetricConn_warpedKenmotsuAlmostContact_apply ε hε (X w') y b
      have hf0 : fderiv ℝ (X w') y b = 0 := by
        dsimp only [X]; rw [fderiv_const_apply, zero_apply]
      change cov (X w') y (X b y) = _ at hc
      rw [hc]
      change (fderiv ℝ (X w') y b - b z • warpedHorizProj m w' +
          (b z * w' z + Real.exp (-2 * y z) * modelHorizCLM ε b w') • eZ :
            Fin (2 * m + 1) → ℝ) = G y
      rw [hf0, zero_sub]
    have hdExp : HasFDerivAt (fun y : Fin (2 * m + 1) → ℝ ↦ Real.exp (-2 * pZ y))
        ((Real.exp (-2 * pZ x) * (-2)) • pZ) x := hasFDerivAt_exp_neg_two_proj x
    have hdInner : HasFDerivAt G
        (((Real.exp (-2 * x z) * (-2) * modelHorizCLM ε b w') • pZ).smulRight eZ) x := by
      have hsc : HasFDerivAt (fun y : Fin (2 * m + 1) → ℝ ↦
          b z * w' z + Real.exp (-2 * pZ y) * modelHorizCLM ε b w')
          ((Real.exp (-2 * x z) * (-2) * modelHorizCLM ε b w') • pZ) x := by
        refine ((hdExp.mul_const (modelHorizCLM ε b w')).const_add (b z * w' z)).congr_fderiv ?_
        ext v; simp only [smul_apply, pZ, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
      exact (hsc.smul_const eZ).const_add (-(b z • warpedHorizProj m w'))
    rw [hinner]
    have hout := semiSymmetricNonMetricConn_warpedKenmotsuAlmostContact_apply ε hε
      (fun y ↦ (G y : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y)) x a
    change (cov (fun y ↦ (G y : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y)) x (X a x) :
        Fin (2 * m + 1) → ℝ) =
      fderiv ℝ G x a - a z • warpedHorizProj m (G x) +
        warpedKenmotsuMetric ε hε x a (G x) • eZ at hout
    rw [hout, hdInner.fderiv]
    have hproj2 : warpedHorizProj m (warpedHorizProj m w') = warpedHorizProj m w' := by
      rw [warpedHorizProj_apply, warpedHorizProj_last, zero_smul, sub_zero]
    have hprojG : warpedHorizProj m (G x) = -(b z • warpedHorizProj m w') := by
      dsimp only [G, eZ]
      rw [map_add, map_neg, map_smul, map_smul, hproj2, warpedHorizProj_xi, smul_zero, add_zero]
    have hgVal : warpedKenmotsuMetric ε hε x a (G x) =
        a z * (b z * w' z + Real.exp (-2 * x z) * modelHorizCLM ε b w') -
          b z * Real.exp (-2 * x z) * modelHorizCLM ε a w' := by
      change a z * G x z + Real.exp (-2 * x z) * modelHorizCLM ε a (G x) = _
      have hGz : G x z = b z * w' z + Real.exp (-2 * x z) * modelHorizCLM ε b w' := by
        dsimp only [G, eZ]
        rw [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply,
          show z = Fin.last (2 * m) from rfl, warpedHorizProj_last, smul_zero, neg_zero, zero_add,
          Pi.single_eq_same, smul_eq_mul, mul_one]
      have hGH : modelHorizCLM ε a (G x) = -b z * modelHorizCLM ε a w' := by
        dsimp only [G, eZ]
        rw [map_add, map_neg, map_smul, map_smul, modelHorizCLM_xi_right, smul_zero, add_zero,
          modelHorizCLM_comm ε a (warpedHorizProj m w'), modelHorizCLM_warpedHorizProj_left,
          modelHorizCLM_comm ε w' a, smul_eq_mul, neg_mul]
      rw [hGz, hGH]; ring
    rw [hprojG, hgVal]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, pZ,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine funext fun i ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 := hstep u' v'
  have h2 := hstep v' u'
  have heq12 : (cov (fun y ↦ cov (X w') y (X v' y)) x (X u' x) : Fin (2 * m + 1) → ℝ) =
      (cov (fun y ↦ cov (X w') y (X u' y)) x (X v' x) : Fin (2 * m + 1) → ℝ) := by
    rw [h1, h2]
    refine funext fun i ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact sub_eq_zero.mpr heq12

/-- The Levi-Civita connection `warpedKenmotsuLC ε` has constant sectional curvature `-1`:
`R⁰(u, v) w = -(g(v, w) • u - g(u, w) • v)`. -/
theorem curvatureTensor_warpedKenmotsuLC {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (x : Fin (2 * m + 1) → ℝ) (u v w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    (warpedKenmotsuLC ε).curvatureTensor x u v w =
      -(warpedKenmotsuMetric ε hε x v w • u - warpedKenmotsuMetric ε hε x u w • v) := by
  have hR := (warpedKenmotsuAlmostContact ε hε).curvatureTensor_semiSymmetricNonMetricConn
    (isLeviCivitaConnection_warpedKenmotsuLC ε hε) x u v w
  rw [curvatureTensor_ssnm_warpedKenmotsuAlmostContact,
    warpedKenmotsuLC_ξ, warpedKenmotsuLC_ξ] at hR
  simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
    IndefiniteAlmostContactMetric.apply_ξ_left] at hR
  calc (warpedKenmotsuLC ε).curvatureTensor x u v w
      = ((warpedKenmotsuLC ε).curvatureTensor x u v w +
          (-warpedKenmotsuMetric ε hε x u w +
              (warpedKenmotsuAlmostContact ε hε).η x u *
                (warpedKenmotsuAlmostContact ε hε).η x w -
            (warpedKenmotsuAlmostContact ε hε).η x u *
              (warpedKenmotsuAlmostContact ε hε).η x w) • v -
          (-warpedKenmotsuMetric ε hε x v w +
              (warpedKenmotsuAlmostContact ε hε).η x v *
                (warpedKenmotsuAlmostContact ε hε).η x w -
            (warpedKenmotsuAlmostContact ε hε).η x v *
              (warpedKenmotsuAlmostContact ε hε).η x w) • u) -
        (warpedKenmotsuMetric ε hε x v w • u - warpedKenmotsuMetric ε hε x u w • v) := by module
    _ = -(warpedKenmotsuMetric ε hε x v w • u - warpedKenmotsuMetric ε hε x u w • v) := by
        rw [← hR, zero_sub]

/-- `5`-dimensional warped `(-1)`-Kenmotsu metric of signature `(3, 2)`. -/
@[expose] def warpedKenmotsuMetric5 :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 5 → ℝ)) (M := Fin 5 → ℝ) :=
  warpedKenmotsuMetric (![-1, 1] : Fin 2 → ℝ) isCausal_sign5

theorem warpedKenmotsuMetric5_def :
    warpedKenmotsuMetric5 = warpedKenmotsuMetric (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 := by rfl

/-- At `0 : Fin 5 → ℝ`, `warpedKenmotsuMetric5` coincides with `lightlikeModel5Bilin`. -/
@[simp, grind =] theorem warpedKenmotsuMetric5_zero_apply
    (u v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (0 : Fin 5 → ℝ)) :
    warpedKenmotsuMetric5 0 u v = LinearMap.BilinForm.lightlikeModel5Bilin u v := by
  let u' : Fin 5 → ℝ := u; let v' : Fin 5 → ℝ := v
  have h0 : (-2 : ℝ) * (0 : Fin 5 → ℝ) (Fin.last (2 * 2)) = 0 := by simp
  change u' (Fin.last (2 * 2)) * v' (Fin.last (2 * 2)) +
      Real.exp (-2 * (0 : Fin 5 → ℝ) (Fin.last (2 * 2))) *
        modelHorizCLM (![-1, 1] : Fin 2 → ℝ) u' v' =
    LinearMap.BilinForm.lightlikeModel5Bilin u' v'
  rw [h0, Real.exp_zero, one_mul, ← signedBilinForm_flatAlmostContactSign,
    flatAlmostContactSign_eq_lightlikeModel5Sign, LinearMap.BilinForm.lightlikeModel5Bilin_def]

/-- `warpedKenmotsuMetric5` has signature `(3, 2)` at every point of `Fin 5 → ℝ`. -/
theorem warpedKenmotsuMetric5_signature (x : Fin 5 → ℝ) :
    warpedKenmotsuMetric5.signature x = (3, 2) := by
  rw [warpedKenmotsuMetric5.signature_eq x 0]
  have heq : (warpedKenmotsuMetric5 0).toBilinForm.toQuadraticMap =
      (flatCosymplecticMetric5 0).toBilinForm.toQuadraticMap := by
    ext u
    change warpedKenmotsuMetric5 0 u u = flatCosymplecticMetric5 0 u u
    rw [warpedKenmotsuMetric5_zero_apply, flatCosymplecticMetric5_apply]
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst, heq,
          ← ContMDiffNondegenerateMetric.signature_fst, flatCosymplecticMetric5_signature])
    (by rw [ContMDiffNondegenerateMetric.signature_snd, heq,
          ← ContMDiffNondegenerateMetric.signature_snd, flatCosymplecticMetric5_signature])

/-- `5`-dimensional warped `(-1)`-Kenmotsu almost contact metric model on `Fin 5 → ℝ`. -/
def warpedKenmotsuModel5 :
    IndefiniteAlmostContactMetric 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) warpedKenmotsuMetric5 :=
  warpedKenmotsuAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5

theorem warpedKenmotsuModel5_def :
    warpedKenmotsuModel5 = warpedKenmotsuAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 := by
  rfl

/-- Levi-Civita connection of `warpedKenmotsuMetric5` on `Fin 5 → ℝ`. -/
def warpedKenmotsuLC5 :
    CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun x : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :=
  warpedKenmotsuLC (![-1, 1] : Fin 2 → ℝ)

theorem warpedKenmotsuLC5_def :
    warpedKenmotsuLC5 = warpedKenmotsuLC (![-1, 1] : Fin 2 → ℝ) := by rfl

/-- Smoothness of `warpedKenmotsuLC5`. -/
instance instContMDiffCovariantDerivativeWarpedKenmotsuLC5 :
    ContMDiffCovariantDerivative warpedKenmotsuLC5 ∞ :=
  instContMDiffCovariantDerivativeWarpedKenmotsuLC (![-1, 1] : Fin 2 → ℝ)

/-- `warpedKenmotsuLC5` is the Levi-Civita connection of `warpedKenmotsuMetric5`. -/
theorem isLeviCivitaConnection_warpedKenmotsuLC5 :
    warpedKenmotsuMetric5.IsLeviCivitaConnection warpedKenmotsuLC5 :=
  isLeviCivitaConnection_warpedKenmotsuLC (![-1, 1] : Fin 2 → ℝ) isCausal_sign5

/-- `warpedKenmotsuModel5` is an indefinite `(-1)`-Kenmotsu manifold with respect to
`warpedKenmotsuLC5`. -/
theorem isBetaKenmotsu_warpedKenmotsuModel5 :
    warpedKenmotsuModel5.IsBetaKenmotsu warpedKenmotsuLC5 (-1) :=
  isBetaKenmotsu_warpedKenmotsuAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5

/-- The semi-symmetric non-metric connection of `warpedKenmotsuModel5` has identically vanishing
curvature tensor at every point of `Fin 5 → ℝ`. -/
@[simp, grind =] theorem curvatureTensor_ssnm_warpedKenmotsuModel5 (x : Fin 5 → ℝ) :
    (warpedKenmotsuModel5.semiSymmetricNonMetricConn
        warpedKenmotsuLC5).curvatureTensor x = 0 := by
  ext u v w
  exact curvatureTensor_ssnm_warpedKenmotsuAlmostContact (![-1, 1] : Fin 2 → ℝ)
    isCausal_sign5 x u v w

end WarpedKenmotsu

end Manifold
