/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm

/-!
# Linear Algebra of Standard `Spin(7)`-Structures on `ℝ⁸`

Pointwise algebraic identities of the standard Cayley `4`-form `Φ₀` on `EuclideanSpace ℝ (Fin 8)`
from the standard `G₂` `3`-form `φ₀` on `EuclideanSpace ℝ (Fin 7)`, the weighted `S¹`-reduction
ansatz for `s > 0` (all seven weighted Hodge star pullback identities), the degree-`2`
decomposition `Λ² = Λ²₇ ⊕ Λ²₂₁`, the wedge isomorphism `Λ² ≃ Λ⁶`, and non-vacuity witnesses.

## Main declarations

* `spin7Orientation`, `spin7Vol`, `spin7HodgeStar`, `spin7BaseOrientation`, `spin7BaseVol`,
  `spin7BaseHodgeStar`: canonical orientations, volume forms, and Hodge stars on `ℝ⁸` and `ℝ⁷`.
* `spin7Proj`, `spin7Covec`, `spin7Eta`, `cayleyG2Form`, `stdCayleyForm`: projection `ℝ⁸ → ℝ⁷`,
  basis covectors, `dx₀`, `φ₀`, and `Φ₀ = dx₀ ∧ π* φ₀ + π* (⋆₇ φ₀)`.
* `spin7ScalingEquiv`, `cayleyFormWeighted`, `spin7WeightedStar`: diagonal rescaling by `s > 0`,
  weighted Cayley `4`-form `Φ_s`, and weighted Hodge star `⋆_s`.
* `spin7WeightedStar_pullback_wedge_g2Form_two7`, `spin7WeightedStar_pullback_wedge_g2Form_two14`,
  `spin7WeightedStar_pullback_one`, `spin7WeightedStar_eta`, `spin7WeightedStar_eta_wedge_two7`,
  `spin7WeightedStar_eta_wedge_two14`, `spin7WeightedStar_eta_wedge_one`: the seven weighted
  Hodge star pullback identities.
* `spin7WedgeStarTwo`, `spin7LambdaTwo7`, `spin7LambdaTwo21`, `projSpin7Two7`, `projSpin7Two21`,
  `spin7WedgeTwoEquiv`: operator `β ↦ ⋆(β ∧ Φ₀)`, splitting `Λ² = Λ²₇ ⊕ Λ²₂₁`, projectors, and
  wedge isomorphism `Λ² ≃ Λ⁶`.
-/

public section

noncomputable section

open Module exteriorPower TauCeti Set
open scoped RealInnerProductSpace

namespace SpecialHolonomy

/-! ### Standard orientations, volume forms, Hodge stars, and coordinate maps -/

private abbrev V7 := EuclideanSpace ℝ (Fin 7)

private abbrev V8 := EuclideanSpace ℝ (Fin 8)

private abbrev b7 : OrthonormalBasis (Fin 7) ℝ V7 := EuclideanSpace.basisFun (Fin 7) ℝ

private abbrev b8 : OrthonormalBasis (Fin 8) ℝ V8 := EuclideanSpace.basisFun (Fin 8) ℝ

section CompCLM
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (f : E →L[ℝ] F)
private theorem compCLM_zero :
    (0 : F [⋀^Fin k]→L[ℝ] ℝ).compContinuousLinearMap f = 0 := by ext v; simp

private theorem compCLM_add (α β : F [⋀^Fin k]→L[ℝ] ℝ) :
    (α + β).compContinuousLinearMap f =
      α.compContinuousLinearMap f + β.compContinuousLinearMap f := by ext v; simp

private theorem compCLM_sub (α β : F [⋀^Fin k]→L[ℝ] ℝ) :
    (α - β).compContinuousLinearMap f =
      α.compContinuousLinearMap f - β.compContinuousLinearMap f := by ext v; simp

private theorem compCLM_neg (α : F [⋀^Fin k]→L[ℝ] ℝ) :
    (-α).compContinuousLinearMap f = -(α.compContinuousLinearMap f) := by ext v; simp

private theorem compCLM_smul (c : ℝ) (α : F [⋀^Fin k]→L[ℝ] ℝ) :
    (c • α).compContinuousLinearMap f = c • α.compContinuousLinearMap f := by ext v; simp

private theorem wedge_zero_right {l : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    α.wedge (0 : E [⋀^Fin l]→L[ℝ] ℝ) = 0 := by
  simp
end CompCLM

private theorem even_mul_of_add_eq_seven {k l : ℕ} (hkl : k + l = 7) : Even (k * l) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * l, by ring⟩
  · have hl : Even l := ⟨3 - m, by omega⟩; exact hl.mul_left _

/-- The standard positive orientation on `EuclideanSpace ℝ (Fin 7)`. -/
def spin7BaseOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 7)) (Fin 7) :=
  (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.orientation

/-- The standard positive orientation on `EuclideanSpace ℝ (Fin 8)`. -/
def spin7Orientation : Orientation ℝ (EuclideanSpace ℝ (Fin 8)) (Fin 8) :=
  (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation

theorem spin7BaseOrientation_def :
    spin7BaseOrientation = (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.orientation := by rfl

theorem spin7Orientation_def :
    spin7Orientation = (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation := by rfl

/-- The standard volume `7`-form on `EuclideanSpace ℝ (Fin 7)`. -/
def spin7BaseVol : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin 7]→L[ℝ] ℝ :=
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 7) := ⟨finrank_euclideanSpace_fin⟩
  spin7BaseOrientation.volumeFormL

/-- The standard volume `8`-form on `EuclideanSpace ℝ (Fin 8)`. -/
def spin7Vol : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 8]→L[ℝ] ℝ :=
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8) := ⟨finrank_euclideanSpace_fin⟩
  spin7Orientation.volumeFormL

theorem spin7BaseVol_def : spin7BaseVol =
    let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 7) := ⟨finrank_euclideanSpace_fin⟩
    spin7BaseOrientation.volumeFormL := by rfl

theorem spin7Vol_def : spin7Vol =
    let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8) := ⟨finrank_euclideanSpace_fin⟩
    spin7Orientation.volumeFormL := by rfl

/-- The standard Hodge star on `EuclideanSpace ℝ (Fin 7)` for `k + l = 7`. -/
def spin7BaseHodgeStar {k l : ℕ} (hkl : k + l = 7) :
    ((EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ]
      ((EuclideanSpace ℝ (Fin 7)) [⋀^Fin l]→L[ℝ] ℝ) :=
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 7) := ⟨finrank_euclideanSpace_fin⟩
  spin7BaseOrientation.formHodgeStar (hkl.trans finrank_euclideanSpace_fin.symm)

/-- The standard Hodge star on `EuclideanSpace ℝ (Fin 8)` for `k + l = 8`. -/
def spin7HodgeStar {k l : ℕ} (hkl : k + l = 8) :
    ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ]
      ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin l]→L[ℝ] ℝ) :=
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8) := ⟨finrank_euclideanSpace_fin⟩
  spin7Orientation.formHodgeStar (hkl.trans finrank_euclideanSpace_fin.symm)

theorem spin7BaseHodgeStar_def {k l : ℕ} (hkl : k + l = 7) : spin7BaseHodgeStar hkl =
    let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 7) := ⟨finrank_euclideanSpace_fin⟩
    spin7BaseOrientation.formHodgeStar (hkl.trans finrank_euclideanSpace_fin.symm) := by rfl

theorem spin7HodgeStar_def {k l : ℕ} (hkl : k + l = 8) : spin7HodgeStar hkl =
    let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8) := ⟨finrank_euclideanSpace_fin⟩
    spin7Orientation.formHodgeStar (hkl.trans finrank_euclideanSpace_fin.symm) := by rfl

/-- `spin7BaseHodgeStar` satisfies `⋆₇ ⋆₇ = id` in every degree since `k * (7 - k)` is even. -/
@[simp, grind =] theorem spin7BaseHodgeStar_spin7BaseHodgeStar {k l : ℕ} (hkl : k + l = 7)
    (hlk : l + k = 7) (α : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ) :
    spin7BaseHodgeStar hlk (spin7BaseHodgeStar hkl α) = α := by
  let : Fact (finrank ℝ V7 = 7) := ⟨finrank_euclideanSpace_fin⟩
  simpa [spin7BaseHodgeStar, (even_mul_of_add_eq_seven hkl).neg_one_pow] using
    spin7BaseOrientation.formHodgeStar_formHodgeStar
      (hkl.trans finrank_euclideanSpace_fin.symm) (hlk.trans finrank_euclideanSpace_fin.symm) α

/-- `spin7HodgeStar` satisfies `⋆₈ ⋆₈ α = (-1) ^ (k * l) • α`. -/
theorem spin7HodgeStar_spin7HodgeStar {k l : ℕ} (hkl : k + l = 8) (hlk : l + k = 8)
    (α : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin k]→L[ℝ] ℝ) :
    spin7HodgeStar hlk (spin7HodgeStar hkl α) = (-1 : ℝ) ^ (k * l) • α := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  exact spin7Orientation.formHodgeStar_formHodgeStar
    (hkl.trans finrank_euclideanSpace_fin.symm) (hlk.trans finrank_euclideanSpace_fin.symm) α

/-- `spin7HodgeStar` is an involution in middle degree `4`. -/
@[simp, grind =] theorem spin7HodgeStar_spin7HodgeStar_four
    (α : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 4]→L[ℝ] ℝ) :
    spin7HodgeStar (by omega : 4 + 4 = 8) (spin7HodgeStar (by omega : 4 + 4 = 8) α) = α := by
  rw [spin7HodgeStar_spin7HodgeStar]; norm_num

@[simp, grind =] theorem alternatingFormInner_spin7HodgeStar {k l : ℕ} (hkl : k + l = 8)
    (α β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner (EuclideanSpace ℝ (Fin 8)) l (spin7HodgeStar hkl α)
        (spin7HodgeStar hkl β) = alternatingFormInner (EuclideanSpace ℝ (Fin 8)) k α β := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  exact spin7Orientation.alternatingFormInner_formHodgeStar
    (hkl.trans finrank_euclideanSpace_fin.symm) α β

/-- `spin7HodgeStar` is self-adjoint in degree `4`. -/
theorem alternatingFormInner_spin7HodgeStar_four_left
    (α β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 4]→L[ℝ] ℝ) :
    alternatingFormInner (EuclideanSpace ℝ (Fin 8)) 4 (spin7HodgeStar (by omega : 4 + 4 = 8) α) β =
      alternatingFormInner (EuclideanSpace ℝ (Fin 8)) 4 α
        (spin7HodgeStar (by omega : 4 + 4 = 8) β) := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  exact spin7Orientation.alternatingFormInner_formHodgeStar_left (by decide)
    (by rw [finrank_euclideanSpace_fin]) α β

@[simp, grind =] theorem alternatingFormInner_spin7BaseHodgeStar {k l : ℕ} (hkl : k + l = 7)
    (α β : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner (EuclideanSpace ℝ (Fin 7)) l (spin7BaseHodgeStar hkl α)
        (spin7BaseHodgeStar hkl β) = alternatingFormInner (EuclideanSpace ℝ (Fin 7)) k α β := by
  let : Fact (finrank ℝ V7 = 7) := ⟨finrank_euclideanSpace_fin⟩
  exact spin7BaseOrientation.alternatingFormInner_formHodgeStar
    (hkl.trans finrank_euclideanSpace_fin.symm) α β

/-- The orthogonal projection `π : ℝ⁸ → ℝ⁷` dropping coordinate `0`. -/
def spin7Proj : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin 7 ↦ v i.succ)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

@[simp, grind =] theorem spin7Proj_apply (v : EuclideanSpace ℝ (Fin 8)) (i : Fin 7) :
    spin7Proj v i = v i.succ := by rfl

private def incl78 : V7 →ₗᵢ[ℝ] V8 :=
  { toFun := fun v ↦ WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp v))
    map_add' := fun _ _ ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
    map_smul' := fun _ _ ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
    norm_map' := fun v ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1; rw [Fin.sum_univ_succ]; simp }

private theorem inner_incl78_eq (u : V7) (v : V8) : ⟪incl78 u, v⟫ = ⟪u, spin7Proj v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_succ]; simp [incl78, spin7Proj]

private theorem inner_b8_zero_incl78 (u : V7) : ⟪b8 0, incl78 u⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp [incl78, EuclideanSpace.basisFun_apply]

private theorem incl78_b7 (i : Fin 7) : incl78 (b7 i) = b8 i.succ := by
  ext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
    simp [incl78, EuclideanSpace.basisFun_apply, Pi.single_apply]

private theorem spin7Proj_b8_zero : spin7Proj (b8 0) = 0 := by
  ext i; simp [EuclideanSpace.basisFun_apply]

private theorem spin7Proj_b8_succ (i : Fin 7) : spin7Proj (b8 i.succ) = b7 i := by
  ext k; simp [EuclideanSpace.basisFun_apply]

/-- The `i`-th standard basis covector `dxᵢ` on `EuclideanSpace ℝ (Fin 8)`. -/
def spin7Covec (i : Fin 8) : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 1]→L[ℝ] ℝ :=
  alternatingFormEquiv (EuclideanSpace ℝ (Fin 8)) 1
    (ιMulti ℝ 1 ![(EuclideanSpace.basisFun (Fin 8) ℝ) i])

theorem spin7Covec_def (i : Fin 8) : spin7Covec i =
    alternatingFormEquiv (EuclideanSpace ℝ (Fin 8)) 1
      (ιMulti ℝ 1 ![(EuclideanSpace.basisFun (Fin 8) ℝ) i]) := by rfl

@[simp, grind =] theorem spin7Covec_apply (i : Fin 8) (v : Fin 1 → EuclideanSpace ℝ (Fin 8)) :
    spin7Covec i v = v 0 i := by
  rw [spin7Covec, alternatingFormEquiv_ιMulti_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- The distinguished circle-fibre covector `η = dx₀` on `EuclideanSpace ℝ (Fin 8)`. -/
def spin7Eta : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 1]→L[ℝ] ℝ := spin7Covec 0

theorem spin7Eta_def : spin7Eta = spin7Covec 0 := by rfl

@[simp, grind =] theorem spin7Eta_apply (v : Fin 1 → EuclideanSpace ℝ (Fin 8)) :
    spin7Eta v = v 0 0 := spin7Covec_apply 0 v

private def wedge3_7 (i j k : Fin 7) : V7 [⋀^Fin 3]→L[ℝ] ℝ :=
  alternatingFormEquiv V7 3 (ιMulti ℝ 3 ![b7 i, b7 j, b7 k])

/-- The standard `G₂` associative `3`-form `φ₀` on `EuclideanSpace ℝ (Fin 7)`:
`φ₀ = dx₁₂₃ + dx₁₄₅ + dx₁₆₇ + dx₂₄₆ - dx₂₅₇ - dx₃₄₇ - dx₃₅₆` (0-indexed coordinates `0..6`). -/
def cayleyG2Form : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin 3]→L[ℝ] ℝ :=
  wedge3_7 0 1 2 + wedge3_7 0 3 4 + wedge3_7 0 5 6 + wedge3_7 1 3 5 -
    wedge3_7 1 4 6 - wedge3_7 2 3 6 - wedge3_7 2 4 5

theorem cayleyG2Form_def : cayleyG2Form =
    let w (i j k : Fin 7) := alternatingFormEquiv (EuclideanSpace ℝ (Fin 7)) 3
      (ιMulti ℝ 3 ![EuclideanSpace.basisFun (Fin 7) ℝ i,
        EuclideanSpace.basisFun (Fin 7) ℝ j, EuclideanSpace.basisFun (Fin 7) ℝ k])
    w 0 1 2 + w 0 3 4 + w 0 5 6 + w 1 3 5 - w 1 4 6 - w 2 3 6 - w 2 4 5 := by rfl

/-- The standard Cayley `4`-form `Φ₀ = dx₀ ∧ π* φ₀ + π* (⋆₇ φ₀)` on `ℝ⁸`. -/
def stdCayleyForm : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 4]→L[ℝ] ℝ :=
  spin7Eta.wedge (cayleyG2Form.compContinuousLinearMap spin7Proj) +
    (spin7BaseHodgeStar (by omega : 3 + 4 = 7) cayleyG2Form).compContinuousLinearMap spin7Proj

theorem stdCayleyForm_def : stdCayleyForm =
    spin7Eta.wedge (cayleyG2Form.compContinuousLinearMap spin7Proj) +
      (spin7BaseHodgeStar (by omega : 3 + 4 = 7) cayleyG2Form).compContinuousLinearMap
        spin7Proj := by rfl

/-! ### Product Hodge star splitting on `ℝ × ℝ⁷` -/

private theorem wedgeLeft_eq_wedge3 (u : V8) (a : ⋀[ℝ]^3 V8) :
    TauCeti.ExteriorAlgebra.wedgeLeft u 3 a = exteriorPower.wedge ℝ V8 1 3 (ιMulti ℝ 1 ![u]) a :=
  Subtype.ext (by simp [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, ExteriorAlgebra.ιMulti_apply])

private theorem wedgeLeft_eq_wedge4 (u : V8) (a : ⋀[ℝ]^4 V8) :
    TauCeti.ExteriorAlgebra.wedgeLeft u 4 a = exteriorPower.wedge ℝ V8 1 4 (ιMulti ℝ 1 ![u]) a :=
  Subtype.ext (by simp [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, ExteriorAlgebra.ιMulti_apply])

private theorem pullback_alternatingFormEquiv {k : ℕ} (a : ⋀[ℝ]^k V7) :
    (alternatingFormEquiv V7 k a).compContinuousLinearMap spin7Proj =
      alternatingFormEquiv V8 k (exteriorPower.map k incl78.toLinearMap a) := by
  have ha : a ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k)) := by rw [ιMulti_span]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx; ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      alternatingFormEquiv_ιMulti_apply, exteriorPower.map_apply_ιMulti]
    congr 1; ext i j; exact (inner_incl78_eq (u j) (v i)).symm
  | zero => rw [map_zero, map_zero, map_zero, compCLM_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, compCLM_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, map_smul, compCLM_smul, hx]

private theorem volumeForm8_cons_incl78 (w : Fin 7 → V7) :
    let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
    let : Fact (finrank ℝ V7 = 7) := ⟨finrank_euclideanSpace_fin⟩
    spin7Orientation.volumeForm (Fin.cons (b8 0) (fun i ↦ incl78 (w i))) =
      spin7BaseOrientation.volumeForm w := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  let : Fact (finrank ℝ V7 = 7) := ⟨finrank_euclideanSpace_fin⟩
  let f : V7 [⋀^Fin 7]→L[ℝ] ℝ :=
    (spin7Orientation.volumeFormL.curryLeft (b8 0)).compContinuousLinearMap
      incl78.toContinuousLinearMap
  have hf_apply (u : Fin 7 → V7) :
      f u = spin7Orientation.volumeForm (Fin.cons (b8 0) (fun i ↦ incl78 (u i))) := by
    simp only [f, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, Orientation.volumeFormL_apply]; rfl
  have hf : f = spin7BaseOrientation.volumeFormL := by
    refine spin7BaseOrientation.eq_volumeFormL_of_apply_orthonormal f b7 rfl ?_
    have hb : Fin.cons (b8 0) (fun i : Fin 7 ↦ incl78 (b7 i)) = b8 :=
      funext fun j ↦ Fin.cases rfl (fun i ↦ incl78_b7 i) j
    rw [hf_apply, hb]
    simpa [Orientation.volumeFormL_apply] using
      spin7Orientation.volumeFormL_apply_orthonormal b8 rfl
  simpa [hf_apply, Orientation.volumeFormL_apply] using congrArg (fun ω ↦ ω w) hf

private theorem basis_ext_form8 {k : ℕ} {α β : V8 [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ c : Fin k → Fin 8, α (b8 ∘ c) = β (b8 ∘ c)) : α = β :=
  ContinuousAlternatingMap.toAlternatingMap_injective (b8.toBasis.ext_alternating fun c _ ↦ h c)

/-- The Hodge star of `η ∧ π* θ` is `π* (⋆₇ θ)` for every `k`-form `θ` on `ℝ⁷`. -/
theorem spin7HodgeStar_eta_wedge_pullback {k l : ℕ} (hkl : k + l = 7)
    (θ : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ) :
    spin7HodgeStar (by omega : (1 + k) + l = 8)
        (spin7Eta.wedge (θ.compContinuousLinearMap spin7Proj)) =
      (spin7BaseHodgeStar hkl θ).compContinuousLinearMap spin7Proj := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  let : Fact (finrank ℝ V7 = 7) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V7 k).surjective θ
  have ha : a ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k)) := by rw [ιMulti_span]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx; refine basis_ext_form8 fun c ↦ ?_; rw [pullback_alternatingFormEquiv]
    change spin7Orientation.formHodgeStar (by rw [finrank_euclideanSpace_fin]; omega)
        ((alternatingFormEquiv V8 1 (ιMulti ℝ 1 ![b8 0])).wedge
          (alternatingFormEquiv V8 k (exteriorPower.map k incl78.toLinearMap (ιMulti ℝ k u))))
        (b8 ∘ c) =
      (spin7BaseOrientation.formHodgeStar (by rw [finrank_euclideanSpace_fin]; omega)
        (alternatingFormEquiv V7 k (ιMulti ℝ k u))) (spin7Proj ∘ (b8 ∘ c))
    rw [← alternatingFormEquiv_wedge, exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti,
      spin7Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply,
      spin7BaseOrientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply]
    by_cases hc : ∃ j : Fin l, c j = 0
    · obtain ⟨j, hj⟩ := hc
      have hlhs : spin7Orientation.volumeForm
          (Fin.append (Fin.append ![b8 0] (incl78.toLinearMap ∘ u)) (b8 ∘ c) ∘
            Fin.cast (by omega : 8 = (1 + k) + l)) = 0 :=
        AlternatingMap.map_eq_zero_of_eq _ _ (i := ⟨0, by omega⟩) (j := ⟨1 + k + j.1, by omega⟩)
          (by simp [Fin.append, Fin.addCases, hj])
          (by intro h; simp only [Fin.mk.injEq] at h; omega)
      have hrhs : spin7BaseOrientation.volumeForm
          (Fin.append u (spin7Proj ∘ (b8 ∘ c)) ∘ Fin.cast (by omega : 7 = k + l)) = 0 := by
        refine AlternatingMap.map_coord_zero _ (i := finCongr hkl (Fin.natAdd k j)) ?_
        have hidx : Fin.cast (by omega : 7 = k + l) (finCongr hkl (Fin.natAdd k j)) =
            Fin.natAdd k j := by ext; simp
        simp only [Function.comp_apply, hidx, Fin.append_right, hj]; exact spin7Proj_b8_zero
      rw [hlhs, hrhs]
    · push Not at hc; choose d hd using fun j : Fin l ↦ Fin.exists_succ_eq.mpr (hc j)
      have hproj : spin7Proj ∘ (b8 ∘ c) = b7 ∘ d := funext fun j ↦ by
        change spin7Proj (b8 (c j)) = b7 (d j); rw [← hd j]; exact spin7Proj_b8_succ (d j)
      rw [hproj, ← volumeForm8_cons_incl78]; congr 1; funext m
      refine Fin.cases (by simp [Fin.append, Fin.addCases]) (fun i ↦ ?_) m
      simp only [Function.comp_apply, Fin.cons_succ]
      obtain ⟨j, rfl⟩ := (finCongr hkl).surjective i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · rw [show Fin.cast (by omega : 8 = (1 + k) + l) ((finCongr hkl) (Fin.castAdd l a)).succ =
            Fin.castAdd l (Fin.natAdd 1 a) by ext; simp; omega,
          show Fin.cast (by omega : 7 = k + l) ((finCongr hkl) (Fin.castAdd l a)) =
            Fin.castAdd l a by ext; simp,
          Fin.append_left, Fin.append_right, Fin.append_left]; rfl
      · rw [show Fin.cast (by omega : 8 = (1 + k) + l) ((finCongr hkl) (Fin.natAdd k b)).succ =
            Fin.natAdd (1 + k) b by ext; simp; omega,
          show Fin.cast (by omega : 7 = k + l) ((finCongr hkl) (Fin.natAdd k b)) =
            Fin.natAdd k b by ext; simp, Fin.append_right, Fin.append_right]
        change b8 (c b) = incl78 (b7 (d b)); rw [← hd b, incl78_b7]
  | zero => rw [map_zero, map_zero, compCLM_zero, compCLM_zero, wedge_zero_right, map_zero]
  | add x y _ _ hx hy =>
    rw [map_add, map_add, compCLM_add, compCLM_add, ContinuousAlternatingMap.wedge_add_right,
      map_add, hx, hy]
  | smul r x _ hx =>
    rw [map_smul, map_smul, compCLM_smul, compCLM_smul, ContinuousAlternatingMap.wedge_smul_right,
      map_smul, hx]

/-- The Hodge star of `π* θ` is `(-1) ^ k • (η ∧ π* (⋆₇ θ))` for every `k`-form `θ` on `ℝ⁷`. -/
theorem spin7HodgeStar_pullback {k l : ℕ} (hkl : k + l = 7)
    (θ : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ) :
    spin7HodgeStar (by omega : k + (1 + l) = 8) (θ.compContinuousLinearMap spin7Proj) =
      (-1 : ℝ) ^ k • spin7Eta.wedge
        ((spin7BaseHodgeStar hkl θ).compContinuousLinearMap spin7Proj) := by
  have h1 := spin7HodgeStar_eta_wedge_pullback (k := l) (l := k) (by omega)
    (spin7BaseHodgeStar hkl θ)
  rw [spin7BaseHodgeStar_spin7BaseHodgeStar] at h1
  have h2 := congrArg (spin7HodgeStar (by omega : k + (1 + l) = 8)) h1.symm
  rw [spin7HodgeStar_spin7HodgeStar, add_mul, one_mul, pow_add,
    (even_mul_of_add_eq_seven (by omega : l + k = 7)).neg_one_pow, mul_one] at h2
  exact h2

/-! ### Self-duality, norm, volume, and non-vacuity of `stdCayleyForm` -/

/-- The standard Cayley `4`-form is self-dual: `⋆₈ Φ₀ = Φ₀`. -/
@[simp, grind =]
theorem spin7HodgeStar_stdCayleyForm :
    spin7HodgeStar (by omega : 4 + 4 = 8) stdCayleyForm = stdCayleyForm := by
  rw [stdCayleyForm_def, map_add,
    spin7HodgeStar_eta_wedge_pullback (k := 3) (l := 4) (by omega) cayleyG2Form,
    spin7HodgeStar_pullback (k := 4) (l := 3) (by omega)
      (spin7BaseHodgeStar (by omega : 3 + 4 = 7) cayleyG2Form),
    spin7BaseHodgeStar_spin7BaseHodgeStar]
  norm_num [add_comm]

/-- Self-duality of `stdCayleyForm` directly via `Orientation.formHodgeStar`. -/
theorem formHodgeStar_stdCayleyForm :
    let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8) := ⟨finrank_euclideanSpace_fin⟩
    spin7Orientation.formHodgeStar (by rw [finrank_euclideanSpace_fin]) stdCayleyForm =
      stdCayleyForm :=
  spin7HodgeStar_stdCayleyForm

private def finsetTriple7 {i j k : Fin 7} (hij : i < j) (hjk : j < k) :
    Set.powersetCard (Fin 7) 3 :=
  ⟨{i, j, k}, Set.powersetCard.mem_iff.mpr (by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [ne_of_lt hij, ne_of_lt hjk, ne_of_lt (hij.trans hjk)])⟩

private theorem wedge3_7_eq_basis {i j k : Fin 7} (hij : i < j) (hjk : j < k) :
    (alternatingFormEquiv V7 3).symm (wedge3_7 i j k) =
      b7.exteriorPower 3 (finsetTriple7 hij hjk) := by
  rw [wedge3_7, LinearEquiv.symm_apply_apply, ← (b7.exteriorPower 3).coe_toBasis,
    OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; funext r
  have hord : ({i, j, k} : Finset (Fin 7)).orderEmbOfFin
      (Set.powersetCard.mem_iff.mp (finsetTriple7 hij hjk).2) =
      OrderEmbedding.ofStrictMono ![i, j, k] (fun a b hab ↦ by
        have := hij.trans hjk; fin_cases a <;> fin_cases b <;> simp_all) :=
    (Finset.orderEmbOfFin_unique' _ fun x ↦ by
      change (![i, j, k] : Fin 3 → Fin 7) x ∈ _; fin_cases x <;> simp).symm
  have hr : Set.powersetCard.ofFinEmbEquiv.symm (finsetTriple7 hij hjk) r =
      (![i, j, k] : Fin 3 → Fin 7) r := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact congrArg (fun f ↦ f r) hord
  simp only [Function.comp_apply, OrthonormalBasis.coe_toBasis, hr]; fin_cases r <;> rfl

private theorem inner_wedge3_7_eq {i₁ j₁ k₁ i₂ j₂ k₂ : Fin 7}
    (h1 : i₁ < j₁) (h2 : j₁ < k₁) (h3 : i₂ < j₂) (h4 : j₂ < k₂) :
    alternatingFormInner V7 3 (wedge3_7 i₁ j₁ k₁) (wedge3_7 i₂ j₂ k₂) =
      if ({i₁, j₁, k₁} : Finset (Fin 7)) = {i₂, j₂, k₂} then 1 else 0 := by
  rw [alternatingFormInner_apply, wedge3_7_eq_basis h1 h2, wedge3_7_eq_basis h3 h4]
  by_cases h : ({i₁, j₁, k₁} : Finset (Fin 7)) = {i₂, j₂, k₂}
  · simp only [h, ↓reduceIte]
    rw [show finsetTriple7 h1 h2 = finsetTriple7 h3 h4 from Subtype.ext h,
      real_inner_self_eq_norm_sq, (b7.exteriorPower 3).orthonormal.1, one_pow]
  · simp only [h, ↓reduceIte]
    exact (b7.exteriorPower 3).orthonormal.2 fun hs ↦ h (congrArg Subtype.val hs)

private def g2Term : Fin 7 → V7 [⋀^Fin 3]→L[ℝ] ℝ
  | 0 => wedge3_7 0 1 2 | 1 => wedge3_7 0 3 4 | 2 => wedge3_7 0 5 6
  | 3 => wedge3_7 1 3 5 | 4 => wedge3_7 1 4 6 | 5 => wedge3_7 2 3 6 | 6 => wedge3_7 2 4 5

private def g2Sign : Fin 7 → ℝ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => -1 | 5 => -1 | 6 => -1

/-- The squared norm of `cayleyG2Form` is `7`. -/
theorem alternatingFormInner_cayleyG2Form_self :
    alternatingFormInner (EuclideanSpace ℝ (Fin 7)) 3 cayleyG2Form cayleyG2Form = 7 := by
  have hsum : cayleyG2Form = ∑ x : Fin 7, g2Sign x • g2Term x := by
    simp only [cayleyG2Form, Fin.sum_univ_seven, g2Sign, g2Term]; module
  have horth : ∀ x y : Fin 7, alternatingFormInner V7 3 (g2Term x) (g2Term y) =
      if x = y then 1 else 0 := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> dsimp only [g2Term] <;>
      rw [inner_wedge3_7_eq (by decide) (by decide) (by decide) (by decide)] <;>
      exact if_congr (by decide) rfl rfl
  rw [hsum]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, horth,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp [Fin.sum_univ_seven, g2Sign]; norm_num

/-- Non-vacuity witness: the standard `G₂` `3`-form `φ₀` is nonzero. -/
theorem cayleyG2Form_ne_zero : cayleyG2Form ≠ 0 := fun h ↦ by
  have h7 := alternatingFormInner_cayleyG2Form_self; simp [h] at h7

private theorem alternatingFormInner_pullback {k : ℕ} (α β : V7 [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V8 k (α.compContinuousLinearMap spin7Proj)
        (β.compContinuousLinearMap spin7Proj) = alternatingFormInner V7 k α β := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V7 k).surjective α
  obtain ⟨b, rfl⟩ := (alternatingFormEquiv V7 k).surjective β
  rw [pullback_alternatingFormEquiv, pullback_alternatingFormEquiv,
    alternatingFormInner_alternatingFormEquiv, alternatingFormInner_alternatingFormEquiv]
  exact exteriorPower.inner_map_map incl78 a b

private theorem koszul_b8_zero_map_incl78 {k : ℕ} (a : ⋀[ℝ]^(k + 1) V7) :
    koszulDifferential (innerₗ V8 (b8 0)) k
      (exteriorPower.map (k + 1) incl78.toLinearMap a) = 0 := by
  have ha : a ∈ Submodule.span ℝ (Set.range (ιMulti ℝ (k + 1))) := by rw [ιMulti_span]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx; rw [exteriorPower.map_apply_ιMulti, koszulDifferential_ιMulti]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [innerₗ_apply_apply, Function.comp_apply]
    change ((-1 : ℝ) ^ i.1 * ⟪b8 0, incl78 (u i)⟫) • _ = 0
    rw [inner_b8_zero_incl78, mul_zero, zero_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]

private theorem alternatingFormInner_eta_wedge_pullback_left
    (α : V7 [⋀^Fin 3]→L[ℝ] ℝ) (β : V7 [⋀^Fin 4]→L[ℝ] ℝ) :
    alternatingFormInner V8 4 (spin7Eta.wedge (α.compContinuousLinearMap spin7Proj))
        (β.compContinuousLinearMap spin7Proj) = 0 := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V7 3).surjective α
  obtain ⟨b, rfl⟩ := (alternatingFormEquiv V7 4).surjective β
  rw [spin7Eta, spin7Covec, pullback_alternatingFormEquiv, pullback_alternatingFormEquiv,
    ← alternatingFormEquiv_wedge, alternatingFormInner_alternatingFormEquiv,
    ← wedgeLeft_eq_wedge3, inner_wedgeLeft_eq_inner_koszulDifferential,
    koszul_b8_zero_map_incl78, inner_zero_right]

private theorem alternatingFormInner_eta_wedge_pullback_self {k : ℕ}
    (α β : V7 [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V8 (1 + k) (spin7Eta.wedge (α.compContinuousLinearMap spin7Proj))
        (spin7Eta.wedge (β.compContinuousLinearMap spin7Proj)) =
      alternatingFormInner V7 k α β := by
  rcases le_or_gt k 7 with hk | hk
  · rw [← alternatingFormInner_spin7HodgeStar (by omega : (1 + k) + (7 - k) = 8),
      spin7HodgeStar_eta_wedge_pullback (by omega : k + (7 - k) = 7) α,
      spin7HodgeStar_eta_wedge_pullback (by omega : k + (7 - k) = 7) β,
      alternatingFormInner_pullback, alternatingFormInner_spin7BaseHodgeStar]
  · have hzero : ∀ γ : V7 [⋀^Fin k]→L[ℝ] ℝ, γ = 0 := fun γ ↦ by
      have : Subsingleton (⋀[ℝ]^k V7) := Module.finrank_zero_iff.mp (by
        rw [exteriorPower.finrank_eq, finrank_euclideanSpace_fin]
        exact Nat.choose_eq_zero_of_lt hk)
      exact (alternatingFormEquiv V7 k).symm.injective (Subsingleton.elim _ _)
    rw [hzero α, compCLM_zero, wedge_zero_right, map_zero, LinearMap.zero_apply,
      map_zero, LinearMap.zero_apply]

/-- The squared norm of `stdCayleyForm` is `14`. -/
theorem alternatingFormInner_stdCayleyForm_self :
    alternatingFormInner (EuclideanSpace ℝ (Fin 8)) 4 stdCayleyForm stdCayleyForm = 14 := by
  rw [stdCayleyForm_def]
  set p := spin7Eta.wedge (cayleyG2Form.compContinuousLinearMap spin7Proj)
  set q := (spin7BaseHodgeStar (by omega : 3 + 4 = 7) cayleyG2Form).compContinuousLinearMap
    spin7Proj
  have hp : alternatingFormInner V8 4 p p = 7 := by
    simpa only [show 1 + 3 = 4 from rfl] using
      (alternatingFormInner_eta_wedge_pullback_self cayleyG2Form cayleyG2Form).trans
        alternatingFormInner_cayleyG2Form_self
  have hpq : alternatingFormInner V8 4 p q = 0 :=
    alternatingFormInner_eta_wedge_pullback_left cayleyG2Form _
  have hqq : alternatingFormInner V8 4 q q = 7 := by
    rw [alternatingFormInner_pullback, alternatingFormInner_spin7BaseHodgeStar,
      alternatingFormInner_cayleyG2Form_self]
  simp only [map_add, LinearMap.add_apply, hp, hpq, alternatingFormInner_comm q p, hqq]; norm_num

/-- Non-vacuity witness: the standard Cayley `4`-form `Φ₀` is nonzero. -/
theorem stdCayleyForm_ne_zero : stdCayleyForm ≠ 0 := fun h ↦ by
  have h14 := alternatingFormInner_stdCayleyForm_self; simp [h] at h14

/-- The top-degree identity `Φ₀ ∧ Φ₀ = 14 • vol₈`. -/
theorem stdCayleyForm_wedge_self :
    stdCayleyForm.wedge stdCayleyForm = 14 • spin7Vol := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  ext v
  have h := spin7Orientation.wedge_formHodgeStar_apply
    (by rw [finrank_euclideanSpace_fin] : 4 + 4 = finrank ℝ V8) stdCayleyForm stdCayleyForm v
  rw [show spin7Orientation.formHodgeStar (by rw [finrank_euclideanSpace_fin]) stdCayleyForm =
      stdCayleyForm from formHodgeStar_stdCayleyForm,
    alternatingFormInner_stdCayleyForm_self] at h
  simpa [spin7Vol, Function.comp_def] using h

/-- Non-vacuity witness: the standard volume `7`-form on `ℝ⁷` is nonzero. -/
theorem spin7BaseVol_ne_zero : spin7BaseVol ≠ 0 := fun h ↦ by
  let : Fact (finrank ℝ V7 = 7) := ⟨finrank_euclideanSpace_fin⟩
  have h1 := spin7BaseOrientation.volumeFormL_apply_orthonormal b7 rfl
  rw [show spin7BaseOrientation.volumeFormL = 0 from h] at h1; simp at h1

/-- Non-vacuity witness: the standard volume `8`-form on `ℝ⁸` is nonzero. -/
theorem spin7Vol_ne_zero : spin7Vol ≠ 0 := fun h ↦ by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  have h1 := spin7Orientation.volumeFormL_apply_orthonormal b8 rfl
  rw [show spin7Orientation.volumeFormL = 0 from h] at h1; simp at h1

/-- Negative/non-tautology witness: there exists a nonzero anti-self-dual `4`-form on `ℝ⁸`. -/
theorem exists_antiSelfDual_fourForm :
    ∃ α : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 4]→L[ℝ] ℝ,
      α ≠ 0 ∧ spin7HodgeStar (by omega : 4 + 4 = 8) α = -α := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  have hdim := spin7Orientation.two_mul_finrank_eigenspace_formHodgeStar_neg_one
    (k := 4) ⟨2, rfl⟩ (by decide) (by rw [finrank_euclideanSpace_fin])
  have hbot : Module.End.eigenspace
      (spin7Orientation.formHodgeStar (by rw [finrank_euclideanSpace_fin] : 4 + 4 = finrank ℝ V8) :
        Module.End ℝ (V8 [⋀^Fin 4]→L[ℝ] ℝ)) (-1) ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot, show Nat.choose 8 4 = 70 by decide] at hdim; omega
  obtain ⟨α, hα, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  exact ⟨α, hne, by simpa [spin7HodgeStar, Module.End.mem_eigenspace_iff] using hα⟩

/-- Negative witness: `spin7HodgeStar` in degree `4` is not the identity (`∃ α, ⋆₈ α ≠ α`). -/
theorem exists_not_selfDual_fourForm :
    ∃ α : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 4]→L[ℝ] ℝ,
      spin7HodgeStar (by omega : 4 + 4 = 8) α ≠ α := by
  obtain ⟨α, hne, hasd⟩ := exists_antiSelfDual_fourForm
  refine ⟨α, fun hsd ↦ hne ((smul_eq_zero.mp (show (2 : ℝ) • α = 0 by
    rw [two_smul]
    exact (congrArg (α + ·) (hsd.symm.trans hasd)).trans (add_neg_cancel α))).resolve_left
    (by norm_num))⟩

/-! ### Weighted `S¹`-reduction ansatz and Hodge star identities -/

/-- The weighted Cayley `4`-form `Φ_s = η ∧ π* φ₀ + s^(4/3) • π* (⋆₇ φ₀)`. -/
def cayleyFormWeighted (s : ℝ) : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 4]→L[ℝ] ℝ :=
  spin7Eta.wedge (cayleyG2Form.compContinuousLinearMap spin7Proj) +
    s ^ (4 / 3 : ℝ) •
      (spin7BaseHodgeStar (by omega : 3 + 4 = 7) cayleyG2Form).compContinuousLinearMap spin7Proj

theorem cayleyFormWeighted_def (s : ℝ) :
    cayleyFormWeighted s = spin7Eta.wedge (cayleyG2Form.compContinuousLinearMap spin7Proj) +
      s ^ (4 / 3 : ℝ) •
        (spin7BaseHodgeStar (by omega : 3 + 4 = 7) cayleyG2Form).compContinuousLinearMap
          spin7Proj := by rfl

/-- At `s = 1`, the weighted Cayley `4`-form recovers `stdCayleyForm`. -/
@[simp, grind =]
theorem cayleyFormWeighted_one : cayleyFormWeighted 1 = stdCayleyForm := by
  simp [cayleyFormWeighted_def, stdCayleyForm_def]

/-- Non-vacuity witness: `cayleyFormWeighted s` is nonzero for every `s : ℝ`. -/
theorem cayleyFormWeighted_ne_zero (s : ℝ) : cayleyFormWeighted s ≠ 0 := fun h ↦ by
  set p := spin7Eta.wedge (cayleyG2Form.compContinuousLinearMap spin7Proj)
  have h0 : alternatingFormInner V8 4 p (cayleyFormWeighted s) = 0 := by rw [h, map_zero]
  have hp : alternatingFormInner V8 4 p p = 7 := by
    simpa only [show 1 + 3 = 4 from rfl] using
      (alternatingFormInner_eta_wedge_pullback_self cayleyG2Form cayleyG2Form).trans
        alternatingFormInner_cayleyG2Form_self
  rw [cayleyFormWeighted_def, map_add, map_smul, hp,
    alternatingFormInner_eta_wedge_pullback_left, smul_zero, add_zero] at h0
  norm_num at h0

section Weighted
variable (s : ℝ) (hs : 0 < s)

/-- The diagonal rescaling map `L_s : ℝ⁸ ≃L[ℝ] ℝ⁸` for `s > 0`, sending
`e₀ ↦ s⁻¹ • e₀` and `e_{i+1} ↦ s ^ (1/3) • e_{i+1}`. The weighted metric is
`g_s(u, v) = ⟪L_s u, L_s v⟫ = s⁻² u₀ v₀ + s^(2/3) ∑_{i=1}^7 uᵢ vᵢ`. -/
def spin7ScalingEquiv : EuclideanSpace ℝ (Fin 8) ≃L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦
        WithLp.toLp 2 (Fin.cons (s⁻¹ * v 0) (fun i : Fin 7 ↦ s ^ (1 / 3 : ℝ) * v i.succ))
      invFun := fun v ↦
        WithLp.toLp 2 (Fin.cons (s * v 0) (fun i : Fin 7 ↦ s ^ (-1 / 3 : ℝ) * v i.succ))
      left_inv := fun v ↦ by
        ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
        · change s * (s⁻¹ * v 0) = v 0; rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
        · change s ^ (-1 / 3 : ℝ) * (s ^ (1 / 3 : ℝ) * v i.succ) = v i.succ
          rw [← mul_assoc, ← Real.rpow_add hs]; norm_num
      right_inv := fun v ↦ by
        ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
        · change s⁻¹ * (s * v 0) = v 0; rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
        · change s ^ (1 / 3 : ℝ) * (s ^ (-1 / 3 : ℝ) * v i.succ) = v i.succ
          rw [← mul_assoc, ← Real.rpow_add hs]; norm_num
      map_add' := fun _ _ ↦ by ext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [mul_left_comm] }

@[simp, grind =] theorem spin7ScalingEquiv_apply_zero (v : EuclideanSpace ℝ (Fin 8)) :
    spin7ScalingEquiv s hs v 0 = s⁻¹ * v 0 := by rfl

@[simp, grind =] theorem spin7ScalingEquiv_apply_succ (v : EuclideanSpace ℝ (Fin 8)) (i : Fin 7) :
    spin7ScalingEquiv s hs v i.succ = s ^ (1 / 3 : ℝ) * v i.succ := by rfl

@[simp, grind =] theorem spin7ScalingEquiv_symm_apply_zero (v : EuclideanSpace ℝ (Fin 8)) :
    (spin7ScalingEquiv s hs).symm v 0 = s * v 0 := by rfl

@[simp, grind =] theorem spin7ScalingEquiv_symm_apply_succ (v : EuclideanSpace ℝ (Fin 8))
    (i : Fin 7) : (spin7ScalingEquiv s hs).symm v i.succ = s ^ (-1 / 3 : ℝ) * v i.succ := by rfl

/-- At `s = 1`, `spin7ScalingEquiv` is the identity equivalence. -/
theorem spin7ScalingEquiv_one :
    spin7ScalingEquiv 1 one_pos = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 8)) := by
  ext v j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp

/-- The weighted inner product identity
`⟪L_s u, L_s v⟫ = s⁻² u₀ v₀ + s^(2/3) ∑ᵢ u_{i+1} v_{i+1}`. -/
theorem inner_spin7ScalingEquiv (u v : EuclideanSpace ℝ (Fin 8)) :
    ⟪spin7ScalingEquiv s hs u, spin7ScalingEquiv s hs v⟫ =
      s ^ (-2 : ℝ) * (u 0 * v 0) + s ^ (2 / 3 : ℝ) * ∑ i : Fin 7, u i.succ * v i.succ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp only [star_trivial, spin7ScalingEquiv_apply_zero, spin7ScalingEquiv_apply_succ]
  have h1 : s⁻¹ * v 0 * (s⁻¹ * u 0) = s ^ (-2 : ℝ) * (u 0 * v 0) := by
    rw [show s ^ (-2 : ℝ) = s⁻¹ * s⁻¹ by
      rw [show (-2 : ℝ) = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
        mul_inv_rev]]; ring
  have hpow : s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) = s ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  rw [h1, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hpow]; ring

private theorem comp_diag_pullback {k : ℕ} (f : V8 →L[ℝ] V8) (c : ℝ)
    (hf : ∀ v, spin7Proj (f v) = c • spin7Proj v) (θ : V7 [⋀^Fin k]→L[ℝ] ℝ) :
    (θ.compContinuousLinearMap spin7Proj).compContinuousLinearMap f =
      c ^ k • θ.compContinuousLinearMap spin7Proj := by
  ext v; simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change θ (fun i ↦ spin7Proj (f (v i))) = _; simp_rw [hf]
  rw [θ.map_smul_univ (c := fun _ : Fin k ↦ c), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]; rfl

private theorem comp_scaling_pullback {k : ℕ} (θ : V7 [⋀^Fin k]→L[ℝ] ℝ) :
    (θ.compContinuousLinearMap spin7Proj).compContinuousLinearMap
        (spin7ScalingEquiv s hs).toContinuousLinearMap =
      s ^ ((k : ℝ) / 3) • θ.compContinuousLinearMap spin7Proj := by
  rw [comp_diag_pullback _ (s ^ (1 / 3 : ℝ)) (fun v ↦ by ext i; simp), ← Real.rpow_natCast,
    ← Real.rpow_mul hs.le]; congr 2; ring

private theorem comp_scaling_symm_pullback {k : ℕ} (θ : V7 [⋀^Fin k]→L[ℝ] ℝ) :
    (θ.compContinuousLinearMap spin7Proj).compContinuousLinearMap
        (spin7ScalingEquiv s hs).symm.toContinuousLinearMap =
      s ^ (-(k : ℝ) / 3) • θ.compContinuousLinearMap spin7Proj := by
  rw [comp_diag_pullback _ (s ^ (-1 / 3 : ℝ)) (fun v ↦ by ext i; simp), ← Real.rpow_natCast,
    ← Real.rpow_mul hs.le]; congr 2; ring

private theorem comp_scaling_eta :
    spin7Eta.compContinuousLinearMap (spin7ScalingEquiv s hs).toContinuousLinearMap =
      s⁻¹ • spin7Eta := by ext v; simp

private theorem comp_scaling_symm_eta :
    spin7Eta.compContinuousLinearMap (spin7ScalingEquiv s hs).symm.toContinuousLinearMap =
      s • spin7Eta := by ext v; simp

private theorem comp_scaling_symm_cancel {m : ℕ} (ω : V8 [⋀^Fin m]→L[ℝ] ℝ) :
    (ω.compContinuousLinearMap
      (spin7ScalingEquiv s hs).toContinuousLinearMap).compContinuousLinearMap
        (spin7ScalingEquiv s hs).symm.toContinuousLinearMap = ω := by ext v; simp

private theorem comp_scaling_cancel {m : ℕ} (ω : V8 [⋀^Fin m]→L[ℝ] ℝ) :
    (ω.compContinuousLinearMap
      (spin7ScalingEquiv s hs).symm.toContinuousLinearMap).compContinuousLinearMap
        (spin7ScalingEquiv s hs).toContinuousLinearMap = ω := by ext v; simp

private theorem const0_compCLM :
    (ContinuousAlternatingMap.constOfIsEmpty ℝ V7 (Fin 0) (1 : ℝ)).compContinuousLinearMap
      spin7Proj = ContinuousAlternatingMap.constOfIsEmpty ℝ V8 (Fin 0) (1 : ℝ) := by ext v; simp

private theorem baseHodgeStar_const0 :
    spin7BaseHodgeStar (by omega : 0 + 7 = 7)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ V7 (Fin 0) (1 : ℝ)) = spin7BaseVol := by
  let : Fact (finrank ℝ V7 = 7) := ⟨finrank_euclideanSpace_fin⟩
  simp [spin7BaseHodgeStar, spin7BaseVol]

/-- Pullback of `stdCayleyForm` along `spin7ScalingEquiv s hs` equals `cayleyFormWeighted s`. -/
theorem stdCayleyForm_comp_spin7ScalingEquiv :
    stdCayleyForm.compContinuousLinearMap (spin7ScalingEquiv s hs).toContinuousLinearMap =
      cayleyFormWeighted s := by
  rw [stdCayleyForm_def, cayleyFormWeighted_def, compCLM_add,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    comp_scaling_eta s hs, comp_scaling_pullback s hs cayleyG2Form,
    comp_scaling_pullback s hs (spin7BaseHodgeStar (by omega : 3 + 4 = 7) cayleyG2Form)]
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
    smul_smul, Nat.cast_ofNat]
  rw [show (3 : ℝ) / 3 = 1 by norm_num, Real.rpow_one, mul_inv_cancel₀ hs.ne', one_smul]

/-- Pullback of `spin7Vol` along `spin7ScalingEquiv s hs` equals `s^(4/3) • spin7Vol`. -/
theorem spin7Vol_comp_spin7ScalingEquiv :
    spin7Vol.compContinuousLinearMap (spin7ScalingEquiv s hs).toContinuousLinearMap =
      s ^ (4 / 3 : ℝ) • spin7Vol := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : spin7Vol = spin7Eta.wedge (spin7BaseVol.compContinuousLinearMap spin7Proj) := by
    have h0 : spin7HodgeStar (by omega : 0 + 8 = 8)
        (ContinuousAlternatingMap.constOfIsEmpty ℝ V8 (Fin 0) (1 : ℝ)) = spin7Vol := by
      simp [spin7HodgeStar, spin7Vol]
    have hp := spin7HodgeStar_pullback (k := 0) (l := 7) (by omega)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ V7 (Fin 0) (1 : ℝ))
    rw [const0_compCLM, h0, baseHodgeStar_const0, pow_zero, one_smul] at hp; exact hp
  rw [h1, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    comp_scaling_eta s hs, comp_scaling_pullback s hs spin7BaseVol]
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
    smul_smul, Nat.cast_ofNat]
  congr 1; rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; congr 1; norm_num

/-- The weighted Hodge star `⋆_s` for the metric `g_s(u, v) = ⟪L_s u, L_s v⟫`, obtained by
conjugating `spin7HodgeStar` by pullback along `spin7ScalingEquiv s hs`. -/
def spin7WeightedStar {k l : ℕ} (hkl : k + l = 8) :
    ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ]
      ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin l]→L[ℝ] ℝ) :=
  let Ls := (spin7ScalingEquiv s hs).toContinuousLinearMap
  let Lsi := (spin7ScalingEquiv s hs).symm.toContinuousLinearMap
  { toFun := fun α ↦ (spin7HodgeStar hkl (α.compContinuousLinearMap Lsi)).compContinuousLinearMap Ls
    invFun := fun β ↦
      ((spin7HodgeStar hkl).symm (β.compContinuousLinearMap Lsi)).compContinuousLinearMap Ls
    map_add' := fun _ _ ↦ by rw [compCLM_add, map_add, compCLM_add]
    map_smul' := fun _ _ ↦ by rw [compCLM_smul, map_smul, compCLM_smul]; rfl
    left_inv := fun _ ↦ by
      dsimp only; rw [comp_scaling_symm_cancel s hs, LinearEquiv.symm_apply_apply,
        comp_scaling_cancel s hs]
    right_inv := fun _ ↦ by
      dsimp only; rw [comp_scaling_symm_cancel s hs, LinearEquiv.apply_symm_apply,
        comp_scaling_cancel s hs] }

@[grind =] theorem spin7WeightedStar_apply {k l : ℕ} (hkl : k + l = 8)
    (α : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin k]→L[ℝ] ℝ) :
    spin7WeightedStar s hs hkl α = (spin7HodgeStar hkl (α.compContinuousLinearMap
      (spin7ScalingEquiv s hs).symm.toContinuousLinearMap)).compContinuousLinearMap
        (spin7ScalingEquiv s hs).toContinuousLinearMap := by rfl

/-- At `s = 1`, `spin7WeightedStar` equals `spin7HodgeStar`. -/
@[simp, grind =] theorem spin7WeightedStar_one {k l : ℕ} (hkl : k + l = 8) :
    spin7WeightedStar 1 one_pos hkl = spin7HodgeStar hkl := by
  ext α v; rw [spin7WeightedStar_apply, spin7ScalingEquiv_one]
  exact congrArg (fun ω ↦ spin7HodgeStar hkl ω v) (by ext w; rfl)

/-- `spin7WeightedStar` satisfies `⋆_s (⋆_s α) = (-1) ^ (k * l) • α`. -/
theorem spin7WeightedStar_spin7WeightedStar {k l : ℕ} (hkl : k + l = 8) (hlk : l + k = 8)
    (α : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin k]→L[ℝ] ℝ) :
    spin7WeightedStar s hs hlk (spin7WeightedStar s hs hkl α) = (-1 : ℝ) ^ (k * l) • α := by
  rw [spin7WeightedStar_apply, spin7WeightedStar_apply, comp_scaling_symm_cancel s hs,
    spin7HodgeStar_spin7HodgeStar, compCLM_smul, comp_scaling_cancel s hs]

/-- `spin7WeightedStar` is an involution in middle degree `4`. -/
@[simp, grind =] theorem spin7WeightedStar_spin7WeightedStar_four
    (α : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 4]→L[ℝ] ℝ) :
    spin7WeightedStar s hs (by omega : 4 + 4 = 8)
      (spin7WeightedStar s hs (by omega : 4 + 4 = 8) α) = α := by
  rw [spin7WeightedStar_spin7WeightedStar]; norm_num

/-- The weighted Cayley `4`-form is self-dual for `⋆_s`: `⋆_s Φ_s = Φ_s` for all `s > 0`. -/
@[simp, grind =] theorem spin7WeightedStar_cayleyFormWeighted :
    spin7WeightedStar s hs (by omega : 4 + 4 = 8) (cayleyFormWeighted s) =
      cayleyFormWeighted s := by
  rw [spin7WeightedStar_apply, ← stdCayleyForm_comp_spin7ScalingEquiv s hs,
    comp_scaling_symm_cancel s hs, spin7HodgeStar_stdCayleyForm]

include hs in
/-- The weighted volume identity: `Φ_s ∧ Φ_s = 14 • (s^(4/3) • vol₈)` for all `s > 0`. -/
theorem cayleyFormWeighted_wedge_self :
    (cayleyFormWeighted s).wedge (cayleyFormWeighted s) =
      14 • (s ^ (4 / 3 : ℝ) • spin7Vol) := by
  rw [← stdCayleyForm_comp_spin7ScalingEquiv s hs,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap, stdCayleyForm_wedge_self,
    show (14 : ℕ) • spin7Vol = (14 : ℝ) • spin7Vol by rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_cast,
    compCLM_smul, spin7Vol_comp_spin7ScalingEquiv s hs, ← Nat.cast_smul_eq_nsmul ℝ]; norm_cast

/-- General weighted Hodge star formula on pulled-back `k`-forms from `ℝ⁷`:
`⋆_s (π* θ) = ((-1)^k * s^((4 - 2k)/3)) • (η ∧ π* (⋆₇ θ))`. -/
theorem spin7WeightedStar_pullback {k l : ℕ} (hkl : k + l = 7)
    (θ : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ) :
    spin7WeightedStar s hs (by omega : k + (1 + l) = 8) (θ.compContinuousLinearMap spin7Proj) =
      ((-1 : ℝ) ^ k * s ^ ((4 - 2 * (k : ℝ)) / 3)) •
        spin7Eta.wedge ((spin7BaseHodgeStar hkl θ).compContinuousLinearMap spin7Proj) := by
  rw [spin7WeightedStar_apply, comp_scaling_symm_pullback s hs θ, map_smul,
    spin7HodgeStar_pullback hkl θ, smul_smul, compCLM_smul,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    comp_scaling_eta s hs, comp_scaling_pullback s hs (spin7BaseHodgeStar hkl θ)]
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
    smul_smul]
  have hl : (l : ℝ) = 7 - (k : ℝ) := by linarith [show (k : ℝ) + l = 7 by exact_mod_cast hkl]
  congr 1; rw [← Real.rpow_neg_one, hl]
  calc s ^ (-(k : ℝ) / 3) * (-1 : ℝ) ^ k * (s ^ ((7 - (k : ℝ)) / 3) * s ^ (-1 : ℝ))
      = (-1 : ℝ) ^ k * (s ^ (-(k : ℝ) / 3) * s ^ ((7 - (k : ℝ)) / 3) * s ^ (-1 : ℝ)) := by ring
    _ = (-1 : ℝ) ^ k * s ^ ((4 - 2 * (k : ℝ)) / 3) := by
        rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 2; ring

/-- General weighted Hodge star formula on `η ∧ π* θ`:
`⋆_s (η ∧ π* θ) = s^((10 - 2k)/3) • π* (⋆₇ θ)`. -/
theorem spin7WeightedStar_eta_wedge_pullback {k l : ℕ} (hkl : k + l = 7)
    (θ : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ) :
    spin7WeightedStar s hs (by omega : (1 + k) + l = 8)
        (spin7Eta.wedge (θ.compContinuousLinearMap spin7Proj)) =
      s ^ ((10 - 2 * (k : ℝ)) / 3) •
        (spin7BaseHodgeStar hkl θ).compContinuousLinearMap spin7Proj := by
  rw [spin7WeightedStar_apply, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    comp_scaling_symm_eta s hs, comp_scaling_symm_pullback s hs θ,
    ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
    smul_smul, map_smul, spin7HodgeStar_eta_wedge_pullback hkl θ, compCLM_smul,
    comp_scaling_pullback s hs (spin7BaseHodgeStar hkl θ), smul_smul]
  have hl : (l : ℝ) = 7 - (k : ℝ) := by linarith [show (k : ℝ) + l = 7 by exact_mod_cast hkl]
  congr 1; rw [hl, show s * s ^ (-(k : ℝ) / 3) = s ^ (1 : ℝ) * s ^ (-(k : ℝ) / 3) by
    rw [Real.rpow_one], ← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring

/-- Weighted Hodge star on `π*(α ∧ φ₀)` for `α ∈ Λ²₇(ℝ⁷)` (`⋆₇(α ∧ φ₀) = 2 α`):
`⋆_s (π*(α ∧ φ₀)) = -2 s⁻² (η ∧ π* α)`. -/
theorem spin7WeightedStar_pullback_wedge_g2Form_two7
    (α : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin 2]→L[ℝ] ℝ)
    (hα : spin7BaseHodgeStar (by omega : 5 + 2 = 7) (α.wedge cayleyG2Form) = 2 • α) :
    spin7WeightedStar s hs (by omega : 5 + 3 = 8)
        ((α.wedge cayleyG2Form).compContinuousLinearMap spin7Proj) =
      (-2 * s ^ (-2 : ℝ)) • spin7Eta.wedge (α.compContinuousLinearMap spin7Proj) := by
  rw [spin7WeightedStar_pullback s hs (k := 5) (l := 2) (by omega) (α.wedge cayleyG2Form), hα,
    show (2 : ℕ) • α = (2 : ℝ) • α by rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_cast,
    compCLM_smul, ContinuousAlternatingMap.wedge_smul_right, smul_smul]; congr 1; norm_num; ring

/-- Weighted Hodge star on `π*(β ∧ φ₀)` for `β ∈ Λ²₁₄(ℝ⁷)` (`⋆₇(β ∧ φ₀) = -β`):
`⋆_s (π*(β ∧ φ₀)) = s⁻² (η ∧ π* β)`. -/
theorem spin7WeightedStar_pullback_wedge_g2Form_two14
    (β : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : spin7BaseHodgeStar (by omega : 5 + 2 = 7) (β.wedge cayleyG2Form) = -β) :
    spin7WeightedStar s hs (by omega : 5 + 3 = 8)
        ((β.wedge cayleyG2Form).compContinuousLinearMap spin7Proj) =
      s ^ (-2 : ℝ) • spin7Eta.wedge (β.compContinuousLinearMap spin7Proj) := by
  rw [spin7WeightedStar_pullback s hs (k := 5) (l := 2) (by omega) (β.wedge cayleyG2Form), hβ,
    compCLM_neg, ← neg_one_smul ℝ (β.compContinuousLinearMap spin7Proj),
    ContinuousAlternatingMap.wedge_smul_right, smul_smul]; congr 1; norm_num

/-- Weighted Hodge star on pulled-back `1`-forms `γ ∈ Λ¹(ℝ⁷)`:
`⋆_s (π* γ) = -s^(2/3) (η ∧ π* (⋆₇ γ))`. -/
theorem spin7WeightedStar_pullback_one (γ : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin 1]→L[ℝ] ℝ) :
    spin7WeightedStar s hs (by omega : 1 + 7 = 8) (γ.compContinuousLinearMap spin7Proj) =
      -(s ^ (2 / 3 : ℝ)) • spin7Eta.wedge
        ((spin7BaseHodgeStar (by omega : 1 + 6 = 7) γ).compContinuousLinearMap spin7Proj) := by
  rw [spin7WeightedStar_pullback s hs (k := 1) (l := 6) (by omega) γ]; congr 1; norm_num

/-- Weighted Hodge star of the connection `1`-form `η`: `⋆_s η = s^(10/3) • π* vol₇`. -/
theorem spin7WeightedStar_eta :
    spin7WeightedStar s hs (by omega : 1 + 7 = 8) spin7Eta =
      s ^ (10 / 3 : ℝ) • spin7BaseVol.compContinuousLinearMap spin7Proj := by
  have heta : spin7Eta = spin7Eta.wedge
      ((ContinuousAlternatingMap.constOfIsEmpty ℝ V7 (Fin 0) (1 : ℝ)).compContinuousLinearMap
        spin7Proj) := by
    rw [const0_compCLM, show ContinuousAlternatingMap.constOfIsEmpty ℝ V8 (Fin 0) (1 : ℝ) =
      alternatingFormEquiv V8 0 (ιMulti ℝ 0 Fin.elim0) by ext w; simp [inner_ιMulti_ιMulti],
      spin7Eta, spin7Covec, ← alternatingFormEquiv_wedge, exteriorPower.wedge_ιMulti]; congr 1
  conv_lhs => rw [heta]
  rw [spin7WeightedStar_eta_wedge_pullback s hs (k := 0) (l := 7) (by omega), baseHodgeStar_const0]
  norm_num

/-- Weighted Hodge star on `η ∧ π* α` for `α ∈ Λ²₇(ℝ⁷)` (`⋆₇(α ∧ φ₀) = 2 α`):
`⋆_s (η ∧ π* α) = (1/2) s² • π* (α ∧ φ₀)`. -/
theorem spin7WeightedStar_eta_wedge_two7 (α : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin 2]→L[ℝ] ℝ)
    (hα : spin7BaseHodgeStar (by omega : 5 + 2 = 7) (α.wedge cayleyG2Form) = 2 • α) :
    spin7WeightedStar s hs (by omega : 3 + 5 = 8)
        (spin7Eta.wedge (α.compContinuousLinearMap spin7Proj)) =
      ((1 / 2 : ℝ) * s ^ (2 : ℕ)) •
        (α.wedge cayleyG2Form).compContinuousLinearMap spin7Proj := by
  have hstar : spin7BaseHodgeStar (by omega : 2 + 5 = 7) α =
      (1 / 2 : ℝ) • (α.wedge cayleyG2Form) := by
    have h := congrArg (spin7BaseHodgeStar (by omega : 2 + 5 = 7)) hα
    rw [spin7BaseHodgeStar_spin7BaseHodgeStar, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at h
    rw [← smul_right_inj (by norm_num : (2 : ℝ) ≠ 0), smul_smul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]; simpa using h.symm
  rw [spin7WeightedStar_eta_wedge_pullback s hs (k := 2) (l := 5) (by omega) α, hstar,
    compCLM_smul, smul_smul]; congr 1
  rw [show (10 - 2 * ((2 : ℕ) : ℝ)) / 3 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

/-- Weighted Hodge star on `η ∧ π* β` for `β ∈ Λ²₁₄(ℝ⁷)` (`⋆₇(β ∧ φ₀) = -β`):
`⋆_s (η ∧ π* β) = -s² • π* (β ∧ φ₀)`. -/
theorem spin7WeightedStar_eta_wedge_two14 (β : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : spin7BaseHodgeStar (by omega : 5 + 2 = 7) (β.wedge cayleyG2Form) = -β) :
    spin7WeightedStar s hs (by omega : 3 + 5 = 8)
        (spin7Eta.wedge (β.compContinuousLinearMap spin7Proj)) =
      -(s ^ (2 : ℕ)) • (β.wedge cayleyG2Form).compContinuousLinearMap spin7Proj := by
  have hstar : spin7BaseHodgeStar (by omega : 2 + 5 = 7) β = -(β.wedge cayleyG2Form) := by
    have h := congrArg (spin7BaseHodgeStar (by omega : 2 + 5 = 7)) hβ
    rw [spin7BaseHodgeStar_spin7BaseHodgeStar, map_neg] at h; exact neg_eq_iff_eq_neg.mp h.symm
  rw [spin7WeightedStar_eta_wedge_pullback s hs (k := 2) (l := 5) (by omega) β, hstar,
    compCLM_neg, smul_neg, ← neg_smul]; congr 1
  rw [show (10 - 2 * ((2 : ℕ) : ℝ)) / 3 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Weighted Hodge star on `η ∧ π* γ` for `γ ∈ Λ¹(ℝ⁷)`:
`⋆_s (η ∧ π* γ) = s^(8/3) • π* (⋆₇ γ)`. -/
theorem spin7WeightedStar_eta_wedge_one (γ : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin 1]→L[ℝ] ℝ) :
    spin7WeightedStar s hs (by omega : 2 + 6 = 8)
        (spin7Eta.wedge (γ.compContinuousLinearMap spin7Proj)) =
      s ^ (8 / 3 : ℝ) •
        (spin7BaseHodgeStar (by omega : 1 + 6 = 7) γ).compContinuousLinearMap spin7Proj := by
  rw [spin7WeightedStar_eta_wedge_pullback s hs (k := 1) (l := 6) (by omega) γ]; congr 1; norm_num

end Weighted

/-! ### Degree-`2` decomposition `Λ² = Λ²₇ ⊕ Λ²₂₁` and wedge isomorphism `Λ² ≃ Λ⁶` -/

/-- The symmetric operator `β ↦ ⋆₈ (β ∧ Φ₀)` on `2`-forms in `ℝ⁸`. -/
def spin7WedgeStarTwo :
    ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
      ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) where
  toFun β := spin7HodgeStar (by omega : 6 + 2 = 8) (β.wedge stdCayleyForm)
  map_add' _ _ := by rw [ContinuousAlternatingMap.wedge_add_left, map_add]
  map_smul' _ _ := by rw [ContinuousAlternatingMap.wedge_smul_left, map_smul]; rfl

@[simp, grind =] theorem spin7WedgeStarTwo_apply
    (β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) :
    spin7WedgeStarTwo β = spin7HodgeStar (by omega : 6 + 2 = 8) (β.wedge stdCayleyForm) := by rfl

private theorem exterior_ι_mul_swap (u v : V8) :
    ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v =
      -(ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ u) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℝ) (u + v)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem spin7HodgeStar_wedge_one_stdCayleyForm (u : V8) :
    spin7HodgeStar (by omega : 5 + 3 = 8)
        ((alternatingFormEquiv V8 1 (ιMulti ℝ 1 ![u])).wedge stdCayleyForm) =
      stdCayleyForm.curryLeft u := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  set x := (alternatingFormEquiv V8 4).symm stdCayleyForm
  have hx : spin7Orientation.hodgeStar (by rw [finrank_euclideanSpace_fin] : 4 + 4 = finrank ℝ V8)
      x = x := (alternatingFormEquiv V8 4).injective (by
    rw [← Orientation.formHodgeStar_alternatingFormEquiv, LinearEquiv.apply_symm_apply]
    exact formHodgeStar_stdCayleyForm)
  have hkd := spin7Orientation.koszulDifferential_hodgeStar u
    (k := 4) (l := 3) (by rw [finrank_euclideanSpace_fin]) (by rw [finrank_euclideanSpace_fin]) x
  rw [hx, show (-1 : ℝ) ^ (4 : ℕ) = 1 by norm_num, one_smul] at hkd
  have hres := congrArg (alternatingFormEquiv V8 3) hkd
  rw [alternatingFormEquiv_koszulDifferential, LinearEquiv.apply_symm_apply,
    ← Orientation.formHodgeStar_alternatingFormEquiv,
    show alternatingFormEquiv V8 5 (TauCeti.ExteriorAlgebra.wedgeLeft u 4 x) =
        (alternatingFormEquiv V8 1 (ιMulti ℝ 1 ![u])).wedge stdCayleyForm by
      rw [wedgeLeft_eq_wedge4]; simpa [x] using alternatingFormEquiv_wedge (V := V8)
        (ιMulti ℝ 1 ![u]) x] at hres
  exact hres.symm

private theorem spin7WedgeStarTwo_ιMulti (a b : V8) :
    spin7WedgeStarTwo (alternatingFormEquiv V8 2 (ιMulti ℝ 2 ![a, b])) =
      (stdCayleyForm.curryLeft a).curryLeft b := by
  let : Fact (finrank ℝ V8 = 8) := ⟨finrank_euclideanSpace_fin⟩
  set x := (alternatingFormEquiv V8 4).symm stdCayleyForm
  set y : ⋀[ℝ]^5 V8 := TauCeti.ExteriorAlgebra.wedgeLeft a 4 x
  have hstar_y : alternatingFormEquiv V8 3
      (spin7Orientation.hodgeStar (by rw [finrank_euclideanSpace_fin] : 5 + 3 = finrank ℝ V8) y) =
      stdCayleyForm.curryLeft a := by
    rw [← Orientation.formHodgeStar_alternatingFormEquiv, show alternatingFormEquiv V8 5 y =
        (alternatingFormEquiv V8 1 (ιMulti ℝ 1 ![a])).wedge stdCayleyForm by
      rw [show y = exteriorPower.wedge ℝ V8 1 4 (ιMulti ℝ 1 ![a]) x from wedgeLeft_eq_wedge4 a x]
      simpa [x] using alternatingFormEquiv_wedge (V := V8) (ιMulti ℝ 1 ![a]) x]
    exact spin7HodgeStar_wedge_one_stdCayleyForm a
  have hneg : TauCeti.ExteriorAlgebra.wedgeLeft b 5 y =
      -exteriorPower.wedge ℝ V8 2 4 (ιMulti ℝ 2 ![a, b]) x := by
    apply Subtype.ext
    simp only [y, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, Submodule.coe_neg,
      exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero]
    rw [← mul_assoc, exterior_ι_mul_swap b a, neg_mul]; rfl
  have h1 := congrArg (alternatingFormEquiv V8 2) (spin7Orientation.koszulDifferential_hodgeStar b
    (k := 5) (l := 2) (by rw [finrank_euclideanSpace_fin]) (by rw [finrank_euclideanSpace_fin]) y)
  rw [alternatingFormEquiv_koszulDifferential, hstar_y, show (-1 : ℝ) ^ (5 : ℕ) = -1 by norm_num,
    hneg, map_neg, smul_neg, neg_one_smul, neg_neg,
    ← Orientation.formHodgeStar_alternatingFormEquiv,
    show alternatingFormEquiv V8 (5 + 1) (exteriorPower.wedge ℝ V8 2 4 (ιMulti ℝ 2 ![a, b]) x) =
        (alternatingFormEquiv V8 2 (ιMulti ℝ 2 ![a, b])).wedge stdCayleyForm by
      simpa [x] using alternatingFormEquiv_wedge (V := V8) (ιMulti ℝ 2 ![a, b]) x] at h1
  exact h1.symm

private theorem spin7WedgeStarTwo_ιMulti_apply (a b c d : V8) :
    spin7WedgeStarTwo (alternatingFormEquiv V8 2 (ιMulti ℝ 2 ![a, b])) ![c, d] =
      stdCayleyForm ![a, b, c, d] := by
  rw [spin7WedgeStarTwo_ιMulti]; simp only [ContinuousAlternatingMap.curryLeft_apply_apply]

/-- `spin7WedgeStarTwo` is symmetric with respect to `alternatingFormInner`. -/
theorem alternatingFormInner_spin7WedgeStarTwo_left
    (α β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) :
    alternatingFormInner (EuclideanSpace ℝ (Fin 8)) 2 (spin7WedgeStarTwo α) β =
      alternatingFormInner (EuclideanSpace ℝ (Fin 8)) 2 α (spin7WedgeStarTwo β) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V8 2).surjective α
  obtain ⟨b, rfl⟩ := (alternatingFormEquiv V8 2).surjective β
  have ha : a ∈ Submodule.span ℝ (Set.range (ιMulti ℝ 2)) := by rw [ιMulti_span]; trivial
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨u, rfl⟩ := hx
    have hb : b ∈ Submodule.span ℝ (Set.range (ιMulti ℝ 2)) := by rw [ιMulti_span]; trivial
    induction hb using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨w, rfl⟩ := hy
      rw [show u = ![u 0, u 1] by funext i; fin_cases i <;> rfl,
        show w = ![w 0, w 1] by funext i; fin_cases i <;> rfl, alternatingFormInner_apply,
        LinearEquiv.symm_apply_apply, inner_alternatingFormEquiv_symm_ιMulti,
        alternatingFormInner_comm, alternatingFormInner_apply, LinearEquiv.symm_apply_apply,
        inner_alternatingFormEquiv_symm_ιMulti, spin7WedgeStarTwo_ιMulti_apply,
        spin7WedgeStarTwo_ιMulti_apply]
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
      rw [show (![w 0, w 1, u 0, u 1] : Fin 4 → V8) = ![u 0, u 1, w 0, w 1] ∘ σ by
        funext i; fin_cases i <;> rfl]
      have hmap := stdCayleyForm.toAlternatingMap.map_perm ![u 0, u 1, w 0, w 1] σ
      rw [show Equiv.Perm.sign σ = 1 by decide, Units.smul_def, Units.val_one, one_zsmul] at hmap
      exact hmap.symm
    | zero => simp only [map_zero]
    | add _ _ _ _ hp hq => simp only [map_add, hp, hq]
    | smul _ _ _ hp => simp only [map_smul, hp]
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add _ _ _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul _ _ _ hp => simp only [map_smul, LinearMap.smul_apply, hp]

/-- `spin7WedgeStarTwo` is trace-free on `Λ²(ℝ⁸)`. -/
theorem trace_spin7WedgeStarTwo :
    LinearMap.trace ℝ ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) spin7WedgeStarTwo = 0 := by
  classical
  let e : Module.Basis (powersetCard (Fin 8) 2) ℝ (V8 [⋀^Fin 2]→L[ℝ] ℝ) :=
    (b8.exteriorPower 2).toBasis.map (alternatingFormEquiv V8 2)
  rw [LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hb8 : b8.exteriorPower 2 s = ιMulti ℝ 2 (b8 ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [← (b8.exteriorPower 2).coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
  have hrep (α : V8 [⋀^Fin 2]→L[ℝ] ℝ) :
      e.repr α s = α (b8 ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [show e.repr α s = (b8.exteriorPower 2).repr ((alternatingFormEquiv V8 2).symm α) s by
      simp only [e, Module.Basis.map_repr, LinearEquiv.trans_apply]
      exact (b8.exteriorPower 2).coe_toBasis_repr_apply _ s,
      (b8.exteriorPower 2).repr_apply_apply, real_inner_comm, hb8,
      inner_alternatingFormEquiv_symm_ιMulti]
  set u := b8 ∘ powersetCard.ofFinEmbEquiv.symm s
  rw [hrep, show e s = alternatingFormEquiv V8 2 (ιMulti ℝ 2 u) by
      rw [show e s = alternatingFormEquiv V8 2 ((b8.exteriorPower 2).toBasis s) from rfl,
        OrthonormalBasis.coe_toBasis, hb8],
    show u = ![u 0, u 1] by funext i; fin_cases i <;> rfl, spin7WedgeStarTwo_ιMulti_apply]
  exact stdCayleyForm.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)

private def e2 (i j : Fin 8) : V8 [⋀^Fin 2]→L[ℝ] ℝ :=
  alternatingFormEquiv V8 2 (ιMulti ℝ 2 ![b8 i, b8 j])

private def e3 (i j k : Fin 8) : V8 [⋀^Fin 3]→L[ℝ] ℝ :=
  alternatingFormEquiv V8 3 (ιMulti ℝ 3 ![b8 i, b8 j, b8 k])

private def e4 (i j k l : Fin 8) : V8 [⋀^Fin 4]→L[ℝ] ℝ :=
  alternatingFormEquiv V8 4 (ιMulti ℝ 4 ![b8 i, b8 j, b8 k, b8 l])

private def wedge4_7 (i j k l : Fin 7) : V7 [⋀^Fin 4]→L[ℝ] ℝ :=
  alternatingFormEquiv V7 4 (ιMulti ℝ 4 ![b7 i, b7 j, b7 k, b7 l])

private theorem pullback_wedge4_7 (i j k l : Fin 7) :
    (wedge4_7 i j k l).compContinuousLinearMap spin7Proj = e4 i.succ j.succ k.succ l.succ := by
  rw [wedge4_7, e4, pullback_alternatingFormEquiv, exteriorPower.map_apply_ιMulti]
  congr 2; funext r; fin_cases r <;> exact incl78_b7 _

private theorem eta_wedge_pullback_wedge3_7 (i j k : Fin 7) :
    spin7Eta.wedge ((wedge3_7 i j k).compContinuousLinearMap spin7Proj) =
      e4 0 i.succ j.succ k.succ := by
  rw [wedge3_7, e4, pullback_alternatingFormEquiv, exteriorPower.map_apply_ιMulti,
    spin7Eta, spin7Covec, ← alternatingFormEquiv_wedge, exteriorPower.wedge_ιMulti]
  congr 2; funext r; fin_cases r <;> first | rfl | exact incl78_b7 _

private theorem star7_wedge3_7_of_perm (i j k p q r s : Fin 7)
    (hpq : p < q := by decide) (hqr : q < r := by decide) (hrs : r < s := by decide)
    (hf : Function.Bijective (Fin.append ![i, j, k] ![p, q, r, s]) := by decide)
    (hsgn : Equiv.Perm.sign (Equiv.ofBijective _ hf) = 1 := by decide) :
    spin7BaseHodgeStar (by omega : 3 + 4 = 7) (wedge3_7 i j k) = wedge4_7 p q r s := by
  let : Fact (finrank ℝ V7 = 7) := ⟨finrank_euclideanSpace_fin⟩
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective (Fin.append ![i, j, k] ![p, q, r, s]) hf
  apply (alternatingFormEquiv V7 4).symm.injective
  refine InnerProductSpace.ext_inner_right_basis (b7.toBasis.exteriorPower 4) fun t ↦ ?_
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis,
    inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]
  set c := powersetCard.ofFinEmbEquiv.symm t
  rw [show spin7BaseHodgeStar (by omega : 3 + 4 = 7) (wedge3_7 i j k) (b7 ∘ c) =
      spin7BaseOrientation.volumeForm (Fin.append ![b7 i, b7 j, b7 k] (b7 ∘ c)) by
    simpa [spin7BaseHodgeStar, wedge3_7, Function.comp_def] using
      spin7BaseOrientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply
        (by rw [finrank_euclideanSpace_fin] : 3 + 4 = finrank ℝ V7)
        ![b7 i, b7 j, b7 k] (b7 ∘ c)]
  have hcard : ({p, q, r, s} : Finset (Fin 7)).card = 4 := by
    have := hpq.trans hqr; have := hqr.trans hrs; have := hpq.trans this
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp_all [ne_of_lt]
  by_cases hsub : ∀ a : Fin 4, c a ∈ ({p, q, r, s} : Finset (Fin 7))
  · have hmono : StrictMono ![p, q, r, s] := fun a b hab ↦ by
      have := hpq.trans hqr; have := hqr.trans hrs; have := hpq.trans this
      fin_cases a <;> fin_cases b <;> simp_all
    have hc_eq : (c : Fin 4 → Fin 7) = ![p, q, r, s] := by
      have h1 := Finset.orderEmbOfFin_unique' hcard (fun a ↦ hsub a)
      have h2 := Finset.orderEmbOfFin_unique' hcard (f := OrderEmbedding.ofStrictMono ![p, q, r, s]
        hmono) (fun a ↦ by change (![p, q, r, s] : Fin 4 → Fin 7) a ∈ _; fin_cases a <;> simp)
      funext a; exact congrArg (fun f : Fin 4 ↪o Fin 7 ↦ f a) (h1.trans h2.symm)
    have hbc : b7 ∘ c = ![b7 p, b7 q, b7 r, b7 s] := funext fun a ↦ by
      change b7 (c a) = _; rw [hc_eq]; fin_cases a <;> rfl
    rw [show spin7BaseOrientation.volumeForm (Fin.append ![b7 i, b7 j, b7 k] (b7 ∘ c)) = 1 by
        rw [hbc, show Fin.append ![b7 i, b7 j, b7 k] ![b7 p, b7 q, b7 r, b7 s] = b7 ∘ σ by
          funext x; change _ = b7 (Fin.append ![i, j, k] ![p, q, r, s] x); fin_cases x <;> rfl,
          spin7BaseOrientation.volumeForm.map_perm b7 σ, hsgn, Units.smul_def, Units.val_one,
          one_zsmul]
        simpa [Orientation.volumeFormL_apply] using
          spin7BaseOrientation.volumeFormL_apply_orthonormal b7 rfl,
      show wedge4_7 p q r s (b7 ∘ c) = 1 by
        rw [hbc, wedge4_7, alternatingFormEquiv_ιMulti_apply, show Matrix.of (fun a b : Fin 4 ↦
            ⟪![b7 p, b7 q, b7 r, b7 s] b, ![b7 p, b7 q, b7 r, b7 s] a⟫) = 1 by
          ext a b; by_cases h : a = b
          · subst h; simp only [Matrix.of_apply, Matrix.one_apply_eq]; fin_cases a <;> simp
          · simp only [Matrix.of_apply, Matrix.one_apply_ne h]
            have hne : ![p, q, r, s] b ≠ ![p, q, r, s] a := fun e ↦ h (hmono.injective e).symm
            fin_cases a <;> fin_cases b <;> first | exact absurd rfl h |
              exact b7.orthonormal.2 (by simpa using hne), Matrix.det_one]]
  · push Not at hsub; obtain ⟨a, ha⟩ := hsub; obtain ⟨y, hy⟩ := σ.surjective (c a)
    have ⟨m, hm⟩ : ∃ m : Fin 3, ![i, j, k] m = c a :=
      Fin.addCases (motive := fun y ↦ Fin.append ![i, j, k] ![p, q, r, s] y = c a → _)
        (fun m hm ↦ ⟨m, by rwa [Fin.append_left] at hm⟩)
        (fun b hb ↦ absurd (by rw [Fin.append_right] at hb; rw [← hb]; fin_cases b <;> simp) ha)
        y hy
    rw [AlternatingMap.map_eq_zero_of_eq _ _ (i := Fin.castAdd 4 m) (j := Fin.natAdd 3 a)
        (by rw [Fin.append_left, Fin.append_right]; change (![b7 i, b7 j, b7 k] m) = b7 (c a)
            rw [← hm]; fin_cases m <;> rfl)
        (by intro he; have hv := congrArg Fin.val he; simp at hv; omega),
      show wedge4_7 p q r s (b7 ∘ c) = 0 by
        rw [wedge4_7, alternatingFormEquiv_ιMulti_apply]
        refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
        simp only [Matrix.of_apply, Function.comp_apply]
        fin_cases b <;> exact b7.orthonormal.2 fun he ↦ ha (by simp [he])]

private theorem stdCayleyForm_eq_sum14 :
    stdCayleyForm =
      e4 0 1 2 3 + e4 0 1 4 5 + e4 0 1 6 7 + e4 0 2 4 6 - e4 0 2 5 7 - e4 0 3 4 7 - e4 0 3 5 6 +
      e4 4 5 6 7 + e4 2 3 6 7 + e4 2 3 4 5 + e4 1 3 5 7 - e4 1 3 4 6 - e4 1 2 5 6 - e4 1 2 4 7 := by
  have hwsub : ∀ {m : ℕ} (f g : V8 [⋀^Fin m]→L[ℝ] ℝ),
      spin7Eta.wedge (f - g) = spin7Eta.wedge f - spin7Eta.wedge g := fun f g ↦ by
    rw [sub_eq_add_neg, ContinuousAlternatingMap.wedge_add_right, ← neg_one_smul ℝ g,
      ContinuousAlternatingMap.wedge_smul_right, neg_one_smul ℝ (spin7Eta.wedge g),
      ← sub_eq_add_neg]
  rw [stdCayleyForm_def, cayleyG2Form]
  simp only [map_add, map_sub, star7_wedge3_7_of_perm 0 1 2 3 4 5 6,
    star7_wedge3_7_of_perm 0 3 4 1 2 5 6, star7_wedge3_7_of_perm 0 5 6 1 2 3 4,
    star7_wedge3_7_of_perm 1 3 5 0 2 4 6, star7_wedge3_7_of_perm 1 4 6 0 2 3 5,
    star7_wedge3_7_of_perm 2 3 6 0 1 4 5, star7_wedge3_7_of_perm 2 4 5 0 1 3 6,
    compCLM_add, compCLM_sub, ContinuousAlternatingMap.wedge_add_right, hwsub,
    eta_wedge_pullback_wedge3_7, pullback_wedge4_7]; abel

private theorem inner_b8_eq (i j : Fin 8) : ⟪b8 i, b8 j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, real_inner_self_eq_norm_sq, b8.orthonormal.1, one_pow]
  · simp only [h, ↓reduceIte]; exact b8.orthonormal.2 h

private theorem curryLeft_e4 (p q r s a : Fin 8) :
    (e4 p q r s).curryLeft (b8 a) =
      (if a = p then e3 q r s else 0) - (if a = q then e3 p r s else 0) +
      (if a = r then e3 p q s else 0) - (if a = s then e3 p q r else 0) := by
  rw [e4, ← alternatingFormEquiv_koszulDifferential, koszulDifferential_ιMulti, Fin.sum_univ_four]
  have hr : (0 : Fin 4).removeNth ![b8 p, b8 q, b8 r, b8 s] = ![b8 q, b8 r, b8 s] ∧
      (1 : Fin 4).removeNth ![b8 p, b8 q, b8 r, b8 s] = ![b8 p, b8 r, b8 s] ∧
      (2 : Fin 4).removeNth ![b8 p, b8 q, b8 r, b8 s] = ![b8 p, b8 q, b8 s] ∧
      (3 : Fin 4).removeNth ![b8 p, b8 q, b8 r, b8 s] = ![b8 p, b8 q, b8 r] :=
    ⟨by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl,
     by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩
  simp only [map_add, map_smul, innerₗ_apply_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  change (((-1 : ℝ) ^ 0 * ⟪b8 a, b8 p⟫) • e3 q r s + ((-1 : ℝ) ^ 1 * ⟪b8 a, b8 q⟫) • e3 p r s +
    ((-1 : ℝ) ^ 2 * ⟪b8 a, b8 r⟫) • e3 p q s + ((-1 : ℝ) ^ 3 * ⟪b8 a, b8 s⟫) • e3 p q r) = _
  simp only [pow_zero, pow_one, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    show (-1 : ℝ) ^ 3 = -1 by norm_num, inner_b8_eq, mul_smul, one_smul, ite_smul, zero_smul]
  module

private theorem curryLeft_e3 (p q r a : Fin 8) :
    (e3 p q r).curryLeft (b8 a) =
      (if a = p then e2 q r else 0) - (if a = q then e2 p r else 0) +
      (if a = r then e2 p q else 0) := by
  rw [e3, ← alternatingFormEquiv_koszulDifferential, koszulDifferential_ιMulti, Fin.sum_univ_three]
  have hr : (0 : Fin 3).removeNth ![b8 p, b8 q, b8 r] = ![b8 q, b8 r] ∧
      (1 : Fin 3).removeNth ![b8 p, b8 q, b8 r] = ![b8 p, b8 r] ∧
      (2 : Fin 3).removeNth ![b8 p, b8 q, b8 r] = ![b8 p, b8 q] :=
    ⟨by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl,
     by funext i; fin_cases i <;> rfl⟩
  simp only [map_add, map_smul, innerₗ_apply_apply, hr.1, hr.2.1, hr.2.2]
  change (((-1 : ℝ) ^ 0 * ⟪b8 a, b8 p⟫) • e2 q r + ((-1 : ℝ) ^ 1 * ⟪b8 a, b8 q⟫) • e2 p r +
    ((-1 : ℝ) ^ 2 * ⟪b8 a, b8 r⟫) • e2 p q) = _
  simp only [pow_zero, pow_one, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    inner_b8_eq, mul_smul, one_smul, ite_smul, zero_smul]; module

private theorem curryLeft_add {k : ℕ} (u : V8) (α β : V8 [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (α + β).curryLeft u = α.curryLeft u + β.curryLeft u := by ext v; simp

private theorem curryLeft_sub {k : ℕ} (u : V8) (α β : V8 [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (α - β).curryLeft u = α.curryLeft u - β.curryLeft u := by ext v; simp

private theorem curryLeft_neg {k : ℕ} (u : V8) (α : V8 [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (-α).curryLeft u = -(α.curryLeft u) := by ext v; simp

private abbrev QuadProp (x : V8 [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  spin7WedgeStarTwo (spin7WedgeStarTwo x) = 2 • spin7WedgeStarTwo x + 3 • x

private theorem quad_of_block4 {v₀ v₁ v₂ v₃ : V8 [⋀^Fin 2]→L[ℝ] ℝ}
    (h0 : spin7WedgeStarTwo v₀ = v₁ + v₂ + v₃) (h1 : spin7WedgeStarTwo v₁ = v₀ + v₂ + v₃)
    (h2 : spin7WedgeStarTwo v₂ = v₀ + v₁ + v₃) (h3 : spin7WedgeStarTwo v₃ = v₀ + v₁ + v₂) :
    QuadProp v₀ ∧ QuadProp v₁ ∧ QuadProp v₂ ∧ QuadProp v₃ :=
  ⟨by rw [QuadProp, h0, map_add, map_add, h1, h2, h3]; module,
   by rw [QuadProp, h1, map_add, map_add, h0, h2, h3]; module,
   by rw [QuadProp, h2, map_add, map_add, h0, h1, h3]; module,
   by rw [QuadProp, h3, map_add, map_add, h0, h1, h2]; module⟩

private theorem spin7WedgeStarTwo_e2_eval (i j : Fin 8) :
    spin7WedgeStarTwo (e2 i j) = (stdCayleyForm.curryLeft (b8 i)).curryLeft (b8 j) :=
  spin7WedgeStarTwo_ιMulti (b8 i) (b8 j)

private theorem quad_of_neg {x : V8 [⋀^Fin 2]→L[ℝ] ℝ} (hx : QuadProp (-x)) : QuadProp x := by
  dsimp only [QuadProp] at hx ⊢
  simp only [map_neg, smul_neg] at hx; exact neg_injective (by rw [hx]; abel)

private theorem quad_blocks_all :
    (QuadProp (e2 0 1) ∧ QuadProp (e2 2 3) ∧ QuadProp (e2 4 5) ∧ QuadProp (e2 6 7)) ∧
    (QuadProp (e2 0 2) ∧ QuadProp (-e2 1 3) ∧ QuadProp (e2 4 6) ∧ QuadProp (-e2 5 7)) ∧
    (QuadProp (e2 0 3) ∧ QuadProp (e2 1 2) ∧ QuadProp (-e2 4 7) ∧ QuadProp (-e2 5 6)) ∧
    (QuadProp (e2 0 4) ∧ QuadProp (-e2 1 5) ∧ QuadProp (-e2 2 6) ∧ QuadProp (e2 3 7)) ∧
    (QuadProp (e2 0 5) ∧ QuadProp (e2 1 4) ∧ QuadProp (e2 2 7) ∧ QuadProp (e2 3 6)) ∧
    (QuadProp (e2 0 6) ∧ QuadProp (-e2 1 7) ∧ QuadProp (e2 2 4) ∧ QuadProp (-e2 3 5)) ∧
    (QuadProp (e2 0 7) ∧ QuadProp (e2 1 6) ∧ QuadProp (-e2 2 5) ∧ QuadProp (-e2 3 4)) := by
  refine ⟨quad_of_block4 ?_ ?_ ?_ ?_, quad_of_block4 ?_ ?_ ?_ ?_, quad_of_block4 ?_ ?_ ?_ ?_,
    quad_of_block4 ?_ ?_ ?_ ?_, quad_of_block4 ?_ ?_ ?_ ?_, quad_of_block4 ?_ ?_ ?_ ?_,
    quad_of_block4 ?_ ?_ ?_ ?_⟩
  all_goals
    try rw [map_neg]
    rw [spin7WedgeStarTwo_e2_eval, stdCayleyForm_eq_sum14]
    simp only [curryLeft_add, curryLeft_sub, curryLeft_neg, curryLeft_e4, Fin.reduceEq,
      ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub]
    simp only [curryLeft_e3, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub]
  all_goals abel

private theorem spin7WedgeStarTwo_sq_e2_of_lt {i j : Fin 8} (hij : i < j) :
    QuadProp (e2 i j) := by
  have hlt : i.val < j.val := hij
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := quad_blocks_all
  fin_cases i <;> fin_cases j <;> dsimp only at hlt
  all_goals first
    | omega
    | exact hb1.1 | exact hb1.2.1 | exact hb1.2.2.1 | exact hb1.2.2.2
    | exact hb2.1 | exact quad_of_neg hb2.2.1 | exact hb2.2.2.1 | exact quad_of_neg hb2.2.2.2
    | exact hb3.1 | exact hb3.2.1 | exact quad_of_neg hb3.2.2.1 | exact quad_of_neg hb3.2.2.2
    | exact hb4.1 | exact quad_of_neg hb4.2.1 | exact quad_of_neg hb4.2.2.1 | exact hb4.2.2.2
    | exact hb5.1 | exact hb5.2.1 | exact hb5.2.2.1 | exact hb5.2.2.2
    | exact hb6.1 | exact quad_of_neg hb6.2.1 | exact hb6.2.2.1 | exact quad_of_neg hb6.2.2.2
    | exact hb7.1 | exact hb7.2.1 | exact quad_of_neg hb7.2.2.1 | exact quad_of_neg hb7.2.2.2

/-- Minimal polynomial identity `(T - 3)(T + 1) = 0` for `T = spin7WedgeStarTwo`:
`T (T β) = 2 • T β + 3 • β` for all `2`-forms `β` on `ℝ⁸`. -/
theorem spin7WedgeStarTwo_sq (β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) :
    spin7WedgeStarTwo (spin7WedgeStarTwo β) = 2 • spin7WedgeStarTwo β + 3 • β := by
  have heq : spin7WedgeStarTwo ∘ₗ spin7WedgeStarTwo =
      2 • spin7WedgeStarTwo + 3 • LinearMap.id := by
    let e : Module.Basis (powersetCard (Fin 8) 2) ℝ (V8 [⋀^Fin 2]→L[ℝ] ℝ) :=
      (b8.toBasis.exteriorPower 2).map (alternatingFormEquiv V8 2)
    refine e.ext fun s ↦ ?_
    set f := powersetCard.ofFinEmbEquiv.symm s
    rw [show e s = e2 (f 0) (f 1) by
      simp only [e, e2, Module.Basis.map_apply, exteriorPower.basis_apply,
        exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]; congr 2]
    exact spin7WedgeStarTwo_sq_e2_of_lt (f.strictMono (by decide))
  exact LinearMap.congr_fun heq β

/-- The `7`-dimensional `Spin(7)`-submodule `Λ²₇(ℝ⁸) = ker (T - 3)`. -/
def spin7LambdaTwo7 : Submodule ℝ ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) :=
  Module.End.eigenspace spin7WedgeStarTwo 3

/-- The `21`-dimensional `Spin(7)`-submodule `Λ²₂₁(ℝ⁸) = ker (T + 1)`. -/
def spin7LambdaTwo21 : Submodule ℝ ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) :=
  Module.End.eigenspace spin7WedgeStarTwo (-1)

theorem spin7LambdaTwo7_def :
    spin7LambdaTwo7 = Module.End.eigenspace spin7WedgeStarTwo 3 := by rfl

theorem spin7LambdaTwo21_def :
    spin7LambdaTwo21 = Module.End.eigenspace spin7WedgeStarTwo (-1) := by rfl

section DegreeTwo
variable (β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ)

@[simp, grind =] theorem mem_spin7LambdaTwo7_iff :
    β ∈ spin7LambdaTwo7 ↔ spin7WedgeStarTwo β = (3 : ℝ) • β := by simp [spin7LambdaTwo7]

@[simp, grind =] theorem mem_spin7LambdaTwo21_iff :
    β ∈ spin7LambdaTwo21 ↔ spin7WedgeStarTwo β = -β := by simp [spin7LambdaTwo21]

/-- Orthogonal projection `Λ² → Λ²₇`, given by `β ↦ (1/4) • (β + T β)`. -/
def projSpin7Two7 :
    ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
      ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) :=
  (1 / 4 : ℝ) • (LinearMap.id + spin7WedgeStarTwo)

/-- Orthogonal projection `Λ² → Λ²₂₁`, given by `β ↦ (1/4) • (3 β - T β)`. -/
def projSpin7Two21 :
    ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
      ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) :=
  (1 / 4 : ℝ) • ((3 : ℝ) • LinearMap.id - spin7WedgeStarTwo)

theorem projSpin7Two7_def :
    projSpin7Two7 = (1 / 4 : ℝ) • (LinearMap.id + spin7WedgeStarTwo) := by rfl

theorem projSpin7Two21_def :
    projSpin7Two21 = (1 / 4 : ℝ) • ((3 : ℝ) • LinearMap.id - spin7WedgeStarTwo) := by rfl

@[grind =] theorem projSpin7Two7_apply :
    projSpin7Two7 β = (1 / 4 : ℝ) • (β + spin7WedgeStarTwo β) := by rfl

@[grind =] theorem projSpin7Two21_apply :
    projSpin7Two21 β = (1 / 4 : ℝ) • ((3 : ℝ) • β - spin7WedgeStarTwo β) := by rfl

theorem projSpin7Two7_add_projSpin7Two21 : projSpin7Two7 β + projSpin7Two21 β = β := by
  simp only [projSpin7Two7_apply, projSpin7Two21_apply]; module

theorem projSpin7Two7_mem : projSpin7Two7 β ∈ spin7LambdaTwo7 := by
  rw [mem_spin7LambdaTwo7_iff, projSpin7Two7_apply, map_smul, map_add, spin7WedgeStarTwo_sq]; module

theorem projSpin7Two21_mem : projSpin7Two21 β ∈ spin7LambdaTwo21 := by
  rw [mem_spin7LambdaTwo21_iff, projSpin7Two21_apply, map_smul, map_sub, map_smul,
    spin7WedgeStarTwo_sq]; module

@[simp, grind =] theorem projSpin7Two7_idem :
    projSpin7Two7 (projSpin7Two7 β) = projSpin7Two7 β := by
  rw [projSpin7Two7_apply (projSpin7Two7 β), (mem_spin7LambdaTwo7_iff _).mp (projSpin7Two7_mem β)]
  module

@[simp, grind =] theorem projSpin7Two21_idem :
    projSpin7Two21 (projSpin7Two21 β) = projSpin7Two21 β := by
  rw [projSpin7Two21_apply (projSpin7Two21 β),
    (mem_spin7LambdaTwo21_iff _).mp (projSpin7Two21_mem β)]; module

end DegreeTwo

/-- `Λ²₇` and `Λ²₂₁` are orthogonal under `alternatingFormInner`. -/
theorem alternatingFormInner_spin7LambdaTwo7_two21
    {α β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : α ∈ spin7LambdaTwo7) (hβ : β ∈ spin7LambdaTwo21) :
    alternatingFormInner (EuclideanSpace ℝ (Fin 8)) 2 α β = 0 := by
  have h := alternatingFormInner_spin7WedgeStarTwo_left α β
  rw [(mem_spin7LambdaTwo7_iff _).mp hα, (mem_spin7LambdaTwo21_iff _).mp hβ] at h
  simp only [map_smul, LinearMap.smul_apply, map_neg, smul_eq_mul] at h; linarith

/-- Complementary direct-sum decomposition `Λ²(ℝ⁸) = Λ²₇ ⊕ Λ²₂₁`. -/
theorem isCompl_spin7LambdaTwo7_two21 : IsCompl spin7LambdaTwo7 spin7LambdaTwo21 := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro β ⟨h7, h21⟩
    have h3 : (3 : ℝ) • β = -β :=
      ((mem_spin7LambdaTwo7_iff _).mp h7).symm.trans ((mem_spin7LambdaTwo21_iff _).mp h21)
    exact (smul_eq_zero.mp (show (4 : ℝ) • β = 0 by
      calc (4 : ℝ) • β = (3 : ℝ) • β + β := by module
        _ = -β + β := by rw [h3]
        _ = 0 := by module)).resolve_left (by norm_num)
  · rw [codisjoint_iff, Submodule.eq_top_iff']; intro β; rw [← projSpin7Two7_add_projSpin7Two21 β]
    exact Submodule.add_mem_sup (projSpin7Two7_mem β) (projSpin7Two21_mem β)

private theorem finrank_form2_v8 : finrank ℝ (V8 [⋀^Fin 2]→L[ℝ] ℝ) = 28 := by
  rw [← (alternatingFormEquiv V8 2).finrank_eq, exteriorPower.finrank_eq,
    finrank_euclideanSpace_fin]; decide

/-- `dim ℝ Λ²₇(ℝ⁸) = 7`. -/
theorem finrank_spin7LambdaTwo7 : finrank ℝ spin7LambdaTwo7 = 7 := by
  have hrange : LinearMap.range projSpin7Two7 = spin7LambdaTwo7 := by
    ext β; refine ⟨fun ⟨α, hα⟩ ↦ hα ▸ projSpin7Two7_mem α, fun hβ ↦ ⟨β, ?_⟩⟩
    rw [projSpin7Two7_apply, (mem_spin7LambdaTwo7_iff _).mp hβ]; module
  have hidem : projSpin7Two7 * projSpin7Two7 = (1 : ℝ) • projSpin7Two7 :=
    LinearMap.ext fun β ↦ by rw [one_smul]; exact projSpin7Two7_idem β
  have htr := TauCeti.LinearMap.trace_eq_mul_finrank_range hidem
  have htr_val : LinearMap.trace ℝ (V8 [⋀^Fin 2]→L[ℝ] ℝ) projSpin7Two7 = 7 := by
    simp only [projSpin7Two7, map_smul, map_add, LinearMap.trace_id, trace_spin7WedgeStarTwo,
      add_zero, smul_eq_mul, finrank_form2_v8]; norm_num
  rw [hrange, one_mul, htr_val] at htr; exact_mod_cast htr.symm

/-- `dim ℝ Λ²₂₁(ℝ⁸) = 21`. -/
theorem finrank_spin7LambdaTwo21 : finrank ℝ spin7LambdaTwo21 = 21 := by
  have hsum := Submodule.finrank_add_eq_of_isCompl isCompl_spin7LambdaTwo7_two21
  rw [finrank_spin7LambdaTwo7, finrank_form2_v8] at hsum; omega

/-- Non-vacuity witness: `Λ²₇(ℝ⁸)` contains a nonzero `2`-form. -/
theorem exists_mem_spin7LambdaTwo7_ne_zero :
    ∃ β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ, β ∈ spin7LambdaTwo7 ∧ β ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ by
    have h7 := finrank_spin7LambdaTwo7; rw [h, finrank_bot] at h7; omega

/-- Non-vacuity witness: `Λ²₂₁(ℝ⁸)` contains a nonzero `2`-form. -/
theorem exists_mem_spin7LambdaTwo21_ne_zero :
    ∃ β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ, β ∈ spin7LambdaTwo21 ∧ β ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ by
    have h21 := finrank_spin7LambdaTwo21; rw [h, finrank_bot] at h21; omega

/-- Negative witness: `Λ²₇(ℝ⁸)` is a proper submodule of `Λ²(ℝ⁸)`. -/
theorem exists_not_mem_spin7LambdaTwo7 :
    ∃ β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ, β ∉ spin7LambdaTwo7 := by
  obtain ⟨β, h21, hne⟩ := exists_mem_spin7LambdaTwo21_ne_zero
  exact ⟨β, fun h7 ↦ hne (isCompl_spin7LambdaTwo7_two21.disjoint.le_bot ⟨h7, h21⟩)⟩

/-- Negative witness: `Λ²₂₁(ℝ⁸)` is a proper submodule of `Λ²(ℝ⁸)`. -/
theorem exists_not_mem_spin7LambdaTwo21 :
    ∃ β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ, β ∉ spin7LambdaTwo21 := by
  obtain ⟨β, h7, hne⟩ := exists_mem_spin7LambdaTwo7_ne_zero
  exact ⟨β, fun h21 ↦ hne (isCompl_spin7LambdaTwo7_two21.disjoint.le_bot ⟨h7, h21⟩)⟩

/-- The linear equivalence `β ↦ β ∧ Φ₀` from `2`-forms to `6`-forms on `ℝ⁸`. -/
def spin7WedgeTwoEquiv :
    ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) ≃ₗ[ℝ]
      ((EuclideanSpace ℝ (Fin 8)) [⋀^Fin 6]→L[ℝ] ℝ) where
  toFun β := β.wedge stdCayleyForm
  invFun γ :=
    let η := spin7HodgeStar (by omega : 6 + 2 = 8) γ
    (1 / 3 : ℝ) • (spin7WedgeStarTwo η - 2 • η)
  map_add' _ _ := ContinuousAlternatingMap.wedge_add_left _ _ _
  map_smul' _ _ := by simp [ContinuousAlternatingMap.wedge_smul_left]
  left_inv β := by
    dsimp only
    change (1 / 3 : ℝ) • (spin7WedgeStarTwo (spin7WedgeStarTwo β) - 2 • spin7WedgeStarTwo β) = β
    rw [spin7WedgeStarTwo_sq]; module
  right_inv γ := by
    dsimp only; apply (spin7HodgeStar (by omega : 6 + 2 = 8)).injective
    set η := spin7HodgeStar (by omega : 6 + 2 = 8) γ
    change spin7WedgeStarTwo ((1 / 3 : ℝ) • (spin7WedgeStarTwo η - 2 • η)) = η
    rw [map_smul, map_sub, map_nsmul, spin7WedgeStarTwo_sq]; module

@[simp, grind =] theorem spin7WedgeTwoEquiv_apply
    (β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) :
    spin7WedgeTwoEquiv β = β.wedge stdCayleyForm := by rfl

@[simp, grind =] theorem spin7WedgeTwoEquiv_symm_apply
    (γ : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 6]→L[ℝ] ℝ) :
    spin7WedgeTwoEquiv.symm γ = (1 / 3 : ℝ) • (spin7WedgeStarTwo
      (spin7HodgeStar (by omega : 6 + 2 = 8) γ) - 2 • spin7HodgeStar (by omega : 6 + 2 = 8) γ) := by
  rfl

/-- Wedging a `2`-form with `Φ₀` is injective: `β ∧ Φ₀ = 0 ↔ β = 0`. -/
theorem wedge_stdCayleyForm_eq_zero_iff (β : (EuclideanSpace ℝ (Fin 8)) [⋀^Fin 2]→L[ℝ] ℝ) :
    β.wedge stdCayleyForm = 0 ↔ β = 0 := spin7WedgeTwoEquiv.map_eq_zero_iff

end SpecialHolonomy
