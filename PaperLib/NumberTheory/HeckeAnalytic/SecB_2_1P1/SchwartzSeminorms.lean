module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.SchwartzBruhat
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Fréchet Locally Convex Topology and Continuous Operators on $\mathcal{S}(\mathbb{R}_{>0})$

This module upgrades `MeasureTheory.SchwartzBruhatPos` from an algebraic $\mathbb{C}$-vector space
to a complete, Hausdorff, first-countable, locally convex topological vector space over both `ℝ`
and `ℂ`, proves that its topology is defined by the intrinsic seminorm family
`schwartzBruhatPosSeminormFamily`, establishes the topological/uniform isomorphism with
$\mathcal{S}(\mathbb{R}, \mathbb{C})$, and constructs the canonical continuous linear operators on
$\mathcal{S}(\mathbb{R}_{>0})$.

## Main declarations

- **Euler–derivative intertwining and seminorm laws**:
  `MeasureTheory.eulerHomogOp_iterate_schwartzBruhatPos_eq_iteratedDeriv`,
  `MeasureTheory.iteratedDeriv_schwartzBruhatPosEquivSchwartz_eq`,
  `MeasureTheory.schwartzBruhatPosSeminorm_zero`,
  `MeasureTheory.schwartzBruhatPosSeminorm_add_le`,
  `MeasureTheory.schwartzBruhatPosSeminorm_neg`,
  `MeasureTheory.schwartzBruhatPosSeminorm_smul`,
  `MeasureTheory.schwartzBruhatPosSeminormObj`,
  `MeasureTheory.schwartzBruhatPosSeminormFamily`.
- **Bilateral seminorm equivalence with `𝓢(ℝ, ℂ)`**:
  `MeasureTheory.schwartzMap_seminorm_le_schwartzBruhatPosSeminorm`,
  `MeasureTheory.schwartzBruhatPosSeminorm_le_schwartzMap_seminorm`.
- **Uniform, locally convex, and complete Fréchet structure on `SchwartzBruhatPos`**:
  `MeasureTheory.SchwartzBruhatPos.instUniformSpace`,
  `MeasureTheory.SchwartzBruhatPos.instIsUniformAddGroup`,
  `MeasureTheory.SchwartzBruhatPos.instIsTopologicalAddGroup`,
  `MeasureTheory.schwartzBruhatPos_withSeminorms`,
  `MeasureTheory.SchwartzBruhatPos.instContinuousSMulComplex`,
  `MeasureTheory.SchwartzBruhatPos.instContinuousSMulReal`,
  `MeasureTheory.SchwartzBruhatPos.instT2Space`,
  `MeasureTheory.SchwartzBruhatPos.instFirstCountableTopology`,
  `MeasureTheory.SchwartzBruhatPos.instCompleteSpace`,
  `MeasureTheory.SchwartzBruhatPos.instLocallyConvexSpaceReal`,
  `MeasureTheory.SchwartzBruhatPos.instLocallyConvexSpaceComplex`.
- **Topological equivalences and canonical continuous operators**:
  `MeasureTheory.schwartzBruhatPosEquivSchwartzCLE`,
  `MeasureTheory.schwartzBruhatPosEquivSchwartzUniformEquiv`,
  `MeasureTheory.SchwartzBruhatPos.eulerHomogOpCLM`,
  `MeasureTheory.SchwartzBruhatPos.mulLeftCLM`,
  `MeasureTheory.SchwartzBruhatPos.invCLE`.
- **Concrete non-triviality and convergence witnesses**:
  `MeasureTheory.schwartzBruhatPosGauss`,
  `MeasureTheory.schwartzBruhatPosGauss_ne_zero`,
  `MeasureTheory.schwartzBruhatPosSeminorm_zero_zero_gauss_pos`,
  `MeasureTheory.tendsto_inv_nat_smul_schwartzBruhatPos`.

## Source correspondence

Formalizes the Fréchet locally convex topological vector space structure of
$\mathcal{S}(\mathbb{R}_{>0})$, the bilateral equivalence between the intrinsic Euler/log
seminorms `schwartzBruhatPosSeminorm` and the Schwartz seminorms of `𝓢(ℝ, ℂ)`, completeness and
`WithSeminorms`, and the continuous linear operators $\vartheta = t (d/dt)$, positive dilations,
and multiplicative inversion $t \mapsto t^{-1}$.
-/

@[expose] public section

open Filter Set Real Complex SchwartzMap
open scoped Topology ContDiff Uniformity

namespace MeasureTheory

/-! ### Euler–Derivative Intertwining and Seminorm Axioms -/

section SeminormLaws

private lemma eulerHomogOp_iterate_zero_fun (m : ℕ) :
    eulerHomogOp^[m] (0 : ℝ → ℂ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [eulerHomogOp_iterate_succ, ih, eulerHomogOp_zero]

/-- On `(0, ∞)`, `eulerHomogOp^[m] φ t` equals `iteratedDeriv m` of the Schwartz exponential
pullback evaluated at `Real.log t`. -/
theorem eulerHomogOp_iterate_schwartzBruhatPos_eq_iteratedDeriv (m : ℕ)
    (φ : SchwartzBruhatPos) {t : ℝ} (ht : 0 < t) :
    eulerHomogOp^[m] (φ : ℝ → ℂ) t =
      iteratedDeriv m (schwartzBruhatPosEquivSchwartz φ) (Real.log t) := by
  have heq : (fun u : ℝ ↦ (φ : ℝ → ℂ) (Real.exp u)) = schwartzBruhatPosEquivSchwartz φ :=
    funext fun u ↦ (schwartzBruhatPosEquivSchwartz_apply φ u).symm
  calc
    eulerHomogOp^[m] (φ : ℝ → ℂ) t
      = eulerHomogOp^[m] (φ : ℝ → ℂ) (Real.exp (Real.log t)) := by rw [Real.exp_log ht]
    _ = iteratedDeriv m (fun u : ℝ ↦ (φ : ℝ → ℂ) (Real.exp u)) (Real.log t) :=
        eulerHomogOp_iterate_comp_exp_infty m φ.contDiffOn (Real.log t)
    _ = iteratedDeriv m (schwartzBruhatPosEquivSchwartz φ) (Real.log t) := by rw [heq]

/-- For every `x : ℝ`, `iteratedDeriv m (schwartzBruhatPosEquivSchwartz φ) x` equals
`eulerHomogOp^[m] φ (Real.exp x)`. -/
theorem iteratedDeriv_schwartzBruhatPosEquivSchwartz_eq (m : ℕ)
    (φ : SchwartzBruhatPos) (x : ℝ) :
    iteratedDeriv m (schwartzBruhatPosEquivSchwartz φ) x =
      eulerHomogOp^[m] (φ : ℝ → ℂ) (Real.exp x) := by
  have h := eulerHomogOp_iterate_schwartzBruhatPos_eq_iteratedDeriv m φ (Real.exp_pos x)
  rw [Real.log_exp] at h
  exact h.symm

/-- Every `schwartzBruhatPosSeminorm m N` vanishes at `0 : SchwartzBruhatPos`. -/
@[simp]
theorem schwartzBruhatPosSeminorm_zero (m N : ℕ) :
    schwartzBruhatPosSeminorm m N 0 = 0 := by
  refine le_antisymm ?_ (schwartzBruhatPosSeminorm_nonneg m N 0)
  refine schwartzBruhatPosSeminorm_le_bound m N 0 fun t _ ↦ ?_
  have hcoe : ((0 : SchwartzBruhatPos) : ℝ → ℂ) = 0 := rfl
  rw [hcoe, eulerHomogOp_iterate_zero_fun m, Pi.zero_apply, norm_zero, mul_zero]

/-- Subadditivity of `schwartzBruhatPosSeminorm m N` on `SchwartzBruhatPos`. -/
theorem schwartzBruhatPosSeminorm_add_le (m N : ℕ) (φ₁ φ₂ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminorm m N (φ₁ + φ₂) ≤
      schwartzBruhatPosSeminorm m N φ₁ + schwartzBruhatPosSeminorm m N φ₂ := by
  refine schwartzBruhatPosSeminorm_le_bound m N (φ₁ + φ₂) fun t ht ↦ ?_
  let ψ₁ := schwartzBruhatPosEquivSchwartz φ₁
  let ψ₂ := schwartzBruhatPosEquivSchwartz φ₂
  have hadd : iteratedDeriv m (schwartzBruhatPosEquivSchwartz (φ₁ + φ₂)) (Real.log t) =
      iteratedDeriv m ψ₁ (Real.log t) + iteratedDeriv m ψ₂ (Real.log t) := by
    rw [map_add]
    exact iteratedDeriv_add ((ψ₁.smooth ⊤).contDiffAt.of_le (mod_cast le_top))
      ((ψ₂.smooth ⊤).contDiffAt.of_le (mod_cast le_top))
  rw [eulerHomogOp_iterate_schwartzBruhatPos_eq_iteratedDeriv m (φ₁ + φ₂) ht, hadd,
    ← eulerHomogOp_iterate_schwartzBruhatPos_eq_iteratedDeriv m φ₁ ht,
    ← eulerHomogOp_iterate_schwartzBruhatPos_eq_iteratedDeriv m φ₂ ht]
  calc
    (1 + |Real.log t| ^ N) *
        ‖eulerHomogOp^[m] (φ₁ : ℝ → ℂ) t + eulerHomogOp^[m] (φ₂ : ℝ → ℂ) t‖
      ≤ (1 + |Real.log t| ^ N) *
          (‖eulerHomogOp^[m] (φ₁ : ℝ → ℂ) t‖ + ‖eulerHomogOp^[m] (φ₂ : ℝ → ℂ) t‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] (φ₁ : ℝ → ℂ) t‖ +
          (1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] (φ₂ : ℝ → ℂ) t‖ := by ring
    _ ≤ schwartzBruhatPosSeminorm m N φ₁ + schwartzBruhatPosSeminorm m N φ₂ :=
        add_le_add (le_schwartzBruhatPosSeminorm m N φ₁ ht)
          (le_schwartzBruhatPosSeminorm m N φ₂ ht)

/-- Submultiplicative scaling inequality for `schwartzBruhatPosSeminorm m N`. -/
theorem schwartzBruhatPosSeminorm_smul_le (m N : ℕ) (c : ℂ) (φ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminorm m N (c • φ) ≤ ‖c‖ * schwartzBruhatPosSeminorm m N φ := by
  refine schwartzBruhatPosSeminorm_le_bound m N (c • φ) fun t ht ↦ ?_
  have hcoe : ((c • φ : SchwartzBruhatPos) : ℝ → ℂ) = c • (φ : ℝ → ℂ) := rfl
  rw [hcoe, eulerHomogOp_iterate_const_smul, Pi.smul_apply, norm_smul,
    ← mul_assoc, mul_comm (1 + |Real.log t| ^ N) ‖c‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_schwartzBruhatPosSeminorm m N φ ht) (norm_nonneg c)

/-- The `(m, N)`-th seminorm on `SchwartzBruhatPos` as a `Seminorm ℂ SchwartzBruhatPos`. -/
noncomputable def schwartzBruhatPosSeminormObj (m N : ℕ) : Seminorm ℂ SchwartzBruhatPos :=
  Seminorm.ofSMulLE (schwartzBruhatPosSeminorm m N)
    (schwartzBruhatPosSeminorm_zero m N)
    (schwartzBruhatPosSeminorm_add_le m N)
    (schwartzBruhatPosSeminorm_smul_le m N)

@[simp]
theorem schwartzBruhatPosSeminormObj_apply (m N : ℕ) (φ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminormObj m N φ = schwartzBruhatPosSeminorm m N φ := rfl

/-- Negation invariance of `schwartzBruhatPosSeminorm m N`. -/
@[simp]
theorem schwartzBruhatPosSeminorm_neg (m N : ℕ) (φ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminorm m N (-φ) = schwartzBruhatPosSeminorm m N φ :=
  map_neg_eq_map (schwartzBruhatPosSeminormObj m N) φ

/-- Scalar homogeneity of `schwartzBruhatPosSeminorm m N` over `ℂ`. -/
@[simp]
theorem schwartzBruhatPosSeminorm_smul (m N : ℕ) (c : ℂ) (φ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminorm m N (c • φ) = ‖c‖ * schwartzBruhatPosSeminorm m N φ :=
  map_smul_eq_mul (schwartzBruhatPosSeminormObj m N) c φ

/-- The countable family of intrinsic seminorms `(m, N) ↦ schwartzBruhatPosSeminormObj m N`
defining the Fréchet topology on `SchwartzBruhatPos`. -/
noncomputable def schwartzBruhatPosSeminormFamily :
    SeminormFamily ℂ SchwartzBruhatPos (ℕ × ℕ) :=
  fun p ↦ schwartzBruhatPosSeminormObj p.1 p.2

@[simp]
theorem schwartzBruhatPosSeminormFamily_apply (m N : ℕ) :
    schwartzBruhatPosSeminormFamily (m, N) = schwartzBruhatPosSeminormObj m N := rfl

@[simp]
theorem schwartzBruhatPosSeminormFamily_apply_zero :
    schwartzBruhatPosSeminormFamily 0 = schwartzBruhatPosSeminormObj 0 0 := rfl

end SeminormLaws

/-! ### Bilateral Comparison with `𝓢(ℝ, ℂ)` Seminorms -/

section BilateralBounds

/-- Each `SchwartzMap` seminorm of the exponential pullback is bounded by the corresponding
intrinsic seminorm of `SchwartzBruhatPos` (with index swap `(N, m) ↔ (m, N)`). -/
theorem schwartzMap_seminorm_le_schwartzBruhatPosSeminorm (m N : ℕ) (φ : SchwartzBruhatPos) :
    SchwartzMap.seminorm ℂ N m (schwartzBruhatPosEquivSchwartz φ) ≤
      schwartzBruhatPosSeminorm m N φ := by
  refine (schwartzBruhatPosEquivSchwartz φ).seminorm_le_bound' ℂ N m
    (schwartzBruhatPosSeminorm_nonneg m N φ) fun x ↦ ?_
  rw [iteratedDeriv_schwartzBruhatPosEquivSchwartz_eq m φ x]
  have hx : |x| ^ N ≤ 1 + |Real.log (Real.exp x)| ^ N := by
    rw [Real.log_exp]; exact le_add_of_nonneg_left zero_le_one
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
    (le_schwartzBruhatPosSeminorm m N φ (Real.exp_pos x))

/-- Each intrinsic seminorm `schwartzBruhatPosSeminorm m N φ` is bounded by the sum of two
`SchwartzMap` seminorms of `schwartzBruhatPosEquivSchwartz φ`. -/
theorem schwartzBruhatPosSeminorm_le_schwartzMap_seminorm (m N : ℕ) (φ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminorm m N φ ≤
      SchwartzMap.seminorm ℂ 0 m (schwartzBruhatPosEquivSchwartz φ) +
        SchwartzMap.seminorm ℂ N m (schwartzBruhatPosEquivSchwartz φ) := by
  refine schwartzBruhatPosSeminorm_le_bound m N φ fun t ht ↦ ?_
  rw [eulerHomogOp_iterate_schwartzBruhatPos_eq_iteratedDeriv m φ ht, add_mul, one_mul]
  have h0 := (schwartzBruhatPosEquivSchwartz φ).le_seminorm' ℂ 0 m (Real.log t)
  rw [pow_zero, one_mul] at h0
  exact add_le_add h0 ((schwartzBruhatPosEquivSchwartz φ).le_seminorm' ℂ N m (Real.log t))

end BilateralBounds

/-! ### Uniform, Locally Convex, and Complete Fréchet Structure on `SchwartzBruhatPos` -/

namespace SchwartzBruhatPos

/-- Uniform space structure on `SchwartzBruhatPos`, pulled back from `𝓢(ℝ, ℂ)` along the
canonical linear isomorphism `schwartzBruhatPosEquivSchwartz`. -/
noncomputable instance instUniformSpace : UniformSpace SchwartzBruhatPos :=
  UniformSpace.comap schwartzBruhatPosEquivSchwartz inferInstance

/-- `SchwartzBruhatPos` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup SchwartzBruhatPos :=
  IsUniformAddGroup.comap schwartzBruhatPosEquivSchwartz.toAddMonoidHom

/-- `SchwartzBruhatPos` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup SchwartzBruhatPos :=
  inferInstance

/-- `schwartzBruhatPosEquivSchwartz` is a uniform embedding into `𝓢(ℝ, ℂ)`. -/
theorem isUniformEmbedding_equivSchwartz :
    IsUniformEmbedding (schwartzBruhatPosEquivSchwartz : SchwartzBruhatPos → 𝓢(ℝ, ℂ)) :=
  isUniformEmbedding_comap schwartzBruhatPosEquivSchwartz.injective

end SchwartzBruhatPos

/-- The topology on `SchwartzBruhatPos` is induced by the countable seminorm family
`schwartzBruhatPosSeminormFamily`. -/
theorem schwartzBruhatPos_withSeminorms :
    WithSeminorms schwartzBruhatPosSeminormFamily := by
  have hind : WithSeminorms
      ((schwartzSeminormFamily ℂ ℝ ℂ).comp schwartzBruhatPosEquivSchwartz.toLinearMap) :=
    SchwartzBruhatPos.isUniformEmbedding_equivSchwartz.isInducing.withSeminorms
      (schwartz_withSeminorms ℂ ℝ ℂ)
  refine hind.congr ?_ ?_
  · rintro ⟨m, N⟩
    refine ⟨{(0, m), (N, m)}, 2, fun φ ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_coe, id_eq,
      schwartzBruhatPosSeminormFamily_apply, schwartzBruhatPosSeminormObj_apply]
    let s : Finset (ℕ × ℕ) := {(0, m), (N, m)}
    let fam : SeminormFamily ℂ SchwartzBruhatPos (ℕ × ℕ) :=
      (schwartzSeminormFamily ℂ ℝ ℂ).comp schwartzBruhatPosEquivSchwartz.toLinearMap
    have h0 : SchwartzMap.seminorm ℂ 0 m (schwartzBruhatPosEquivSchwartz φ) ≤ (s.sup fam) φ := by
      have hle := Seminorm.le_def.1 (Finset.le_sup (f := fam) (by simp [s] : (0, m) ∈ s)) φ
      simpa only [fam, SeminormFamily.comp_apply, Seminorm.comp_apply,
        LinearEquiv.coe_coe, schwartzSeminormFamily_apply] using hle
    have hN : SchwartzMap.seminorm ℂ N m (schwartzBruhatPosEquivSchwartz φ) ≤ (s.sup fam) φ := by
      have hle := Seminorm.le_def.1 (Finset.le_sup (f := fam) (by simp [s] : (N, m) ∈ s)) φ
      simpa only [fam, SeminormFamily.comp_apply, Seminorm.comp_apply,
        LinearEquiv.coe_coe, schwartzSeminormFamily_apply] using hle
    refine (schwartzBruhatPosSeminorm_le_schwartzMap_seminorm m N φ).trans ?_
    simp only [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_ofNat]
    linarith
  · rintro ⟨N, m⟩
    refine ⟨{(m, N)}, 1, fun φ ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_coe, id_eq,
      SeminormFamily.comp_apply, LinearEquiv.coe_coe, schwartzSeminormFamily_apply,
      Finset.sup_singleton, one_smul, schwartzBruhatPosSeminormFamily_apply,
      schwartzBruhatPosSeminormObj_apply]
    exact schwartzMap_seminorm_le_schwartzBruhatPosSeminorm m N φ

namespace SchwartzBruhatPos

/-- Complex scalar multiplication on `SchwartzBruhatPos` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ SchwartzBruhatPos :=
  schwartzBruhatPos_withSeminorms.continuousSMul

/-- Real scalar multiplication on `SchwartzBruhatPos` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ SchwartzBruhatPos where
  continuous_smul := by
    have hcomp : (fun p : ℝ × SchwartzBruhatPos ↦ p.1 • p.2) =
        fun p : ℝ × SchwartzBruhatPos ↦ (p.1 : ℂ) • p.2 := by
      ext p t; rfl
    rw [hcomp]
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- `SchwartzBruhatPos` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space SchwartzBruhatPos :=
  T2Space.of_injective_continuous schwartzBruhatPosEquivSchwartz.injective
    isUniformEmbedding_equivSchwartz.isInducing.continuous

/-- `SchwartzBruhatPos` is first countable. -/
instance instFirstCountableTopology : FirstCountableTopology SchwartzBruhatPos :=
  schwartzBruhatPos_withSeminorms.firstCountableTopology

/-- `SchwartzBruhatPos` is complete as a uniform space, via `schwartzBruhatPosEquivSchwartz`
and `SchwartzMap.instCompleteSpace`. -/
instance instCompleteSpace : CompleteSpace SchwartzBruhatPos :=
  (completeSpace_congr (e := schwartzBruhatPosEquivSchwartz.toEquiv)
    isUniformEmbedding_equivSchwartz).2 inferInstance

/-- `SchwartzBruhatPos` is a real locally convex topological vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ SchwartzBruhatPos :=
  schwartzBruhatPos_withSeminorms.toLocallyConvexSpace

open scoped ComplexOrder in
/-- `SchwartzBruhatPos` is a complex locally convex topological vector space. -/
instance instLocallyConvexSpaceComplex : LocallyConvexSpace ℂ SchwartzBruhatPos where
  convex_basis x := by
    simpa only [convex_RCLike_iff_convex_real] using
      LocallyConvexSpace.convex_basis (𝕜 := ℝ) x

end SchwartzBruhatPos

/-! ### Topological Equivalences and Canonical Continuous Operators -/

section EquivalencesAndOperators

/-- Canonical continuous `ℂ`-linear equivalence `SchwartzBruhatPos ≃L[ℂ] 𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzBruhatPosEquivSchwartzCLE : SchwartzBruhatPos ≃L[ℂ] 𝓢(ℝ, ℂ) where
  toLinearEquiv := schwartzBruhatPosEquivSchwartz
  continuous_toFun := SchwartzBruhatPos.isUniformEmbedding_equivSchwartz.isInducing.continuous
  continuous_invFun :=
    SchwartzBruhatPos.isUniformEmbedding_equivSchwartz.isInducing.continuous_iff.2 <| by
      have hid : ((schwartzBruhatPosEquivSchwartz : SchwartzBruhatPos → 𝓢(ℝ, ℂ)) ∘
          (schwartzBruhatPosEquivSchwartz.symm : 𝓢(ℝ, ℂ) → SchwartzBruhatPos)) = id := by
        ext ψ x; simp
      change Continuous ((schwartzBruhatPosEquivSchwartz : SchwartzBruhatPos → 𝓢(ℝ, ℂ)) ∘
        (schwartzBruhatPosEquivSchwartz.symm : 𝓢(ℝ, ℂ) → SchwartzBruhatPos))
      rw [hid]
      exact continuous_id

@[simp]
theorem schwartzBruhatPosEquivSchwartzCLE_toLinearEquiv :
    schwartzBruhatPosEquivSchwartzCLE.toLinearEquiv = schwartzBruhatPosEquivSchwartz := rfl

@[simp]
theorem schwartzBruhatPosEquivSchwartzCLE_apply (φ : SchwartzBruhatPos) (x : ℝ) :
    schwartzBruhatPosEquivSchwartzCLE φ x = φ (Real.exp x) :=
  schwartzBruhatPosEquivSchwartz_apply φ x

@[simp]
theorem schwartzBruhatPosEquivSchwartzCLE_symm_apply_of_pos (ψ : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    schwartzBruhatPosEquivSchwartzCLE.symm ψ t = ψ (Real.log t) :=
  schwartzBruhatPosEquivSchwartz_symm_apply_of_pos ψ ht

@[simp]
theorem schwartzBruhatPosEquivSchwartzCLE_symm_apply_of_nonpos (ψ : 𝓢(ℝ, ℂ)) {t : ℝ}
    (ht : t ≤ 0) :
    schwartzBruhatPosEquivSchwartzCLE.symm ψ t = 0 :=
  schwartzBruhatPosEquivSchwartz_symm_apply_of_nonpos ψ ht

/-- Canonical uniform isomorphism `SchwartzBruhatPos ≃ᵤ 𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzBruhatPosEquivSchwartzUniformEquiv : SchwartzBruhatPos ≃ᵤ 𝓢(ℝ, ℂ) :=
  Equiv.toUniformEquivOfIsUniformInducing schwartzBruhatPosEquivSchwartz.toEquiv
    SchwartzBruhatPos.isUniformEmbedding_equivSchwartz.isUniformInducing

@[simp]
theorem schwartzBruhatPosEquivSchwartzUniformEquiv_apply (φ : SchwartzBruhatPos) (x : ℝ) :
    schwartzBruhatPosEquivSchwartzUniformEquiv φ x = φ (Real.exp x) :=
  schwartzBruhatPosEquivSchwartz_apply φ x

@[simp]
theorem schwartzBruhatPosEquivSchwartzUniformEquiv_symm_apply_of_pos (ψ : 𝓢(ℝ, ℂ)) {t : ℝ}
    (ht : 0 < t) :
    schwartzBruhatPosEquivSchwartzUniformEquiv.symm ψ t = ψ (Real.log t) :=
  schwartzBruhatPosEquivSchwartz_symm_apply_of_pos ψ ht

namespace SchwartzBruhatPos

/-- For `φ : SchwartzBruhatPos`, `eulerHomogOp φ` vanishes on `(-∞, 0]`. -/
theorem eulerHomogOp_eq_zero_of_nonpos (φ : SchwartzBruhatPos) {t : ℝ} (ht : t ≤ 0) :
    MeasureTheory.eulerHomogOp (φ : ℝ → ℂ) t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [eulerHomogOp_apply, zero_smul]
  · have hloc : (φ : ℝ → ℂ) =ᶠ[𝓝 t] 0 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ φ.eq_zero_of_nonpos (le_of_lt hx)
    rw [eulerHomogOp_apply, hloc.deriv_eq, Pi.zero_def, deriv_const', smul_zero]

/-- Euler's homogeneity operator `ϑ = t (d / dt)` as a continuous `ℂ`-linear endomorphism of
`SchwartzBruhatPos`. -/
noncomputable def eulerHomogOpCLM : SchwartzBruhatPos →L[ℂ] SchwartzBruhatPos where
  toFun φ :=
    { toFun := MeasureTheory.eulerHomogOp (φ : ℝ → ℂ)
      isSchwartzBruhatPos' := φ.isSchwartzBruhatPos.eulerHomogOp
      eq_zero_of_nonpos' := fun _ ht ↦ eulerHomogOp_eq_zero_of_nonpos φ ht }
  map_add' φ₁ φ₂ := by
    ext t ht
    change MeasureTheory.eulerHomogOp ((φ₁ + φ₂ : SchwartzBruhatPos) : ℝ → ℂ) t =
      MeasureTheory.eulerHomogOp (φ₁ : ℝ → ℂ) t + MeasureTheory.eulerHomogOp (φ₂ : ℝ → ℂ) t
    have hcoe : ((φ₁ + φ₂ : SchwartzBruhatPos) : ℝ → ℂ) = (φ₁ : ℝ → ℂ) + (φ₂ : ℝ → ℂ) := rfl
    rw [hcoe]
    exact eulerHomogOp_add
      ((φ₁.contDiffOn.differentiableOn (by simp) t ht).differentiableAt (isOpen_Ioi.mem_nhds ht))
      ((φ₂.contDiffOn.differentiableOn (by simp) t ht).differentiableAt (isOpen_Ioi.mem_nhds ht))
  map_smul' c φ := by
    ext t _
    have hcoe : ((c • φ : SchwartzBruhatPos) : ℝ → ℂ) = c • (φ : ℝ → ℂ) := rfl
    change MeasureTheory.eulerHomogOp ((c • φ : SchwartzBruhatPos) : ℝ → ℂ) t =
      c • MeasureTheory.eulerHomogOp (φ : ℝ → ℂ) t
    rw [hcoe, eulerHomogOp_const_smul, Pi.smul_apply]
  cont := by
    refine isUniformEmbedding_equivSchwartz.isInducing.continuous_iff.2 ?_
    have hcomp : ((schwartzBruhatPosEquivSchwartz : SchwartzBruhatPos → 𝓢(ℝ, ℂ)) ∘
        fun φ : SchwartzBruhatPos ↦
          ({ toFun := MeasureTheory.eulerHomogOp (φ : ℝ → ℂ)
             isSchwartzBruhatPos' := φ.isSchwartzBruhatPos.eulerHomogOp
             eq_zero_of_nonpos' := fun _ ht ↦ eulerHomogOp_eq_zero_of_nonpos φ ht } :
            SchwartzBruhatPos)) =
        (SchwartzMap.derivCLM ℂ ℂ) ∘ schwartzBruhatPosEquivSchwartzCLE := by
      ext φ x
      dsimp only [Function.comp_apply]
      rw [schwartzBruhatPosEquivSchwartz_apply, SchwartzMap.derivCLM_apply]
      change MeasureTheory.eulerHomogOp (φ : ℝ → ℂ) (Real.exp x) =
        deriv (schwartzBruhatPosEquivSchwartz φ) x
      rw [← eulerHomogOp_iterate_one (φ : ℝ → ℂ),
        ← iteratedDeriv_schwartzBruhatPosEquivSchwartz_eq 1 φ x, iteratedDeriv_one]
    rw [hcomp]
    exact (SchwartzMap.derivCLM ℂ ℂ).continuous.comp schwartzBruhatPosEquivSchwartzCLE.continuous

@[simp]
theorem eulerHomogOpCLM_coe (φ : SchwartzBruhatPos) :
    (eulerHomogOpCLM φ : ℝ → ℂ) = MeasureTheory.eulerHomogOp (φ : ℝ → ℂ) := rfl

@[simp]
theorem eulerHomogOpCLM_apply (φ : SchwartzBruhatPos) (t : ℝ) :
    eulerHomogOpCLM φ t = MeasureTheory.eulerHomogOp (φ : ℝ → ℂ) t := rfl

/-- Intertwining identity: `schwartzBruhatPosEquivSchwartzCLE` conjugates `eulerHomogOpCLM` to
`SchwartzMap.derivCLM ℂ ℂ`. -/
theorem schwartzBruhatPosEquivSchwartzCLE_eulerHomogOpCLM (φ : SchwartzBruhatPos) :
    schwartzBruhatPosEquivSchwartzCLE (eulerHomogOpCLM φ) =
      SchwartzMap.derivCLM ℂ ℂ (schwartzBruhatPosEquivSchwartzCLE φ) := by
  ext x
  rw [schwartzBruhatPosEquivSchwartzCLE_apply, eulerHomogOpCLM_apply, SchwartzMap.derivCLM_apply]
  change MeasureTheory.eulerHomogOp (φ : ℝ → ℂ) (Real.exp x) =
    deriv (schwartzBruhatPosEquivSchwartz φ) x
  rw [← eulerHomogOp_iterate_one (φ : ℝ → ℂ),
    ← iteratedDeriv_schwartzBruhatPosEquivSchwartz_eq 1 φ x, iteratedDeriv_one]

/-- Iterates of `eulerHomogOpCLM` agree pointwise with `MeasureTheory.eulerHomogOp^[n]`. -/
@[simp]
theorem eulerHomogOpCLM_iterate_coe (n : ℕ) (φ : SchwartzBruhatPos) :
    ((eulerHomogOpCLM^[n] φ : SchwartzBruhatPos) : ℝ → ℂ) =
      MeasureTheory.eulerHomogOp^[n] (φ : ℝ → ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', eulerHomogOpCLM_coe, ih, ← eulerHomogOp_iterate_succ]

/-- Exact seminorm identity for `eulerHomogOpCLM`: the `(m, N)` seminorm of `eulerHomogOpCLM φ`
equals the `(m + 1, N)` seminorm of `φ`. -/
@[simp]
theorem schwartzBruhatPosSeminorm_eulerHomogOpCLM (m N : ℕ) (φ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminorm m N (eulerHomogOpCLM φ) = schwartzBruhatPosSeminorm (m + 1) N φ := by
  refine le_antisymm ?_ ?_
  · refine schwartzBruhatPosSeminorm_le_bound m N (eulerHomogOpCLM φ) fun t ht ↦ ?_
    simpa only [eulerHomogOpCLM_coe, ← eulerHomogOp_iterate_succ'] using
      le_schwartzBruhatPosSeminorm (m + 1) N φ ht
  · refine schwartzBruhatPosSeminorm_le_bound (m + 1) N φ fun t ht ↦ ?_
    simpa only [eulerHomogOpCLM_coe, ← eulerHomogOp_iterate_succ'] using
      le_schwartzBruhatPosSeminorm m N (eulerHomogOpCLM φ) ht

/-- Positive multiplicative dilation `φ ↦ (t ↦ φ (c * t))` (`c > 0`) as a continuous
`ℂ`-linear endomorphism of `SchwartzBruhatPos`. -/
noncomputable def mulLeftCLM {c : ℝ} (hc : 0 < c) :
    SchwartzBruhatPos →L[ℂ] SchwartzBruhatPos where
  toFun φ :=
    { toFun := fun t ↦ φ (c * t)
      isSchwartzBruhatPos' := φ.isSchwartzBruhatPos.comp_mul_left hc
      eq_zero_of_nonpos' := fun _ ht ↦
        φ.eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le ht) }
  map_add' φ₁ φ₂ := by ext t _; rfl
  map_smul' a φ := by ext t _; rfl
  cont := by
    refine isUniformEmbedding_equivSchwartz.isInducing.continuous_iff.2 ?_
    have hcomp : ((schwartzBruhatPosEquivSchwartz : SchwartzBruhatPos → 𝓢(ℝ, ℂ)) ∘
        fun φ : SchwartzBruhatPos ↦
          ({ toFun := fun t ↦ φ (c * t)
             isSchwartzBruhatPos' := φ.isSchwartzBruhatPos.comp_mul_left hc
             eq_zero_of_nonpos' := fun _ ht ↦
               φ.eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le ht) } :
            SchwartzBruhatPos)) =
        (SchwartzMap.compSubConstCLM ℂ (-Real.log c)) ∘ schwartzBruhatPosEquivSchwartzCLE := by
      ext φ x
      dsimp only [Function.comp_apply]
      rw [schwartzBruhatPosEquivSchwartz_apply, SchwartzMap.compSubConstCLM_apply]
      change φ (c * Real.exp x) =
        (schwartzBruhatPosEquivSchwartz φ) (x - (-Real.log c))
      rw [schwartzBruhatPosEquivSchwartz_apply, sub_neg_eq_add, add_comm, Real.exp_add,
        Real.exp_log hc]
    rw [hcomp]
    exact (SchwartzMap.compSubConstCLM ℂ (-Real.log c)).continuous.comp
      schwartzBruhatPosEquivSchwartzCLE.continuous

@[simp]
theorem mulLeftCLM_apply {c : ℝ} (hc : 0 < c) (φ : SchwartzBruhatPos) (t : ℝ) :
    mulLeftCLM hc φ t = φ (c * t) := rfl

/-- Intertwining identity: `schwartzBruhatPosEquivSchwartzCLE` conjugates positive dilation
`mulLeftCLM hc` to translation `SchwartzMap.compSubConstCLM ℂ (-Real.log c)`. -/
theorem schwartzBruhatPosEquivSchwartzCLE_mulLeftCLM {c : ℝ} (hc : 0 < c)
    (φ : SchwartzBruhatPos) :
    schwartzBruhatPosEquivSchwartzCLE (mulLeftCLM hc φ) =
      (schwartzBruhatPosEquivSchwartzCLE φ).compSubConstCLM ℂ (-Real.log c) := by
  ext x
  rw [schwartzBruhatPosEquivSchwartzCLE_apply, mulLeftCLM_apply,
    SchwartzMap.compSubConstCLM_apply, schwartzBruhatPosEquivSchwartzCLE_apply,
    sub_neg_eq_add, add_comm, Real.exp_add, Real.exp_log hc]

/-- Multiplicative inversion `φ ↦ (t ↦ φ t⁻¹)` as an involutive continuous `ℂ`-linear
automorphism of `SchwartzBruhatPos`. -/
noncomputable def invCLE : SchwartzBruhatPos ≃L[ℂ] SchwartzBruhatPos where
  toFun φ :=
    { toFun := fun t ↦ φ t⁻¹
      isSchwartzBruhatPos' := (isSchwartzBruhatPos_comp_inv_iff φ).2 φ.isSchwartzBruhatPos
      eq_zero_of_nonpos' := fun _ ht ↦ φ.eq_zero_of_nonpos (inv_nonpos.2 ht) }
  invFun φ :=
    { toFun := fun t ↦ φ t⁻¹
      isSchwartzBruhatPos' := (isSchwartzBruhatPos_comp_inv_iff φ).2 φ.isSchwartzBruhatPos
      eq_zero_of_nonpos' := fun _ ht ↦ φ.eq_zero_of_nonpos (inv_nonpos.2 ht) }
  left_inv φ := by ext t _; change φ t⁻¹⁻¹ = φ t; rw [inv_inv]
  right_inv φ := by ext t _; change φ t⁻¹⁻¹ = φ t; rw [inv_inv]
  map_add' φ₁ φ₂ := by ext t _; rfl
  map_smul' c φ := by ext t _; rfl
  continuous_toFun := by
    refine isUniformEmbedding_equivSchwartz.isInducing.continuous_iff.2 ?_
    have hcomp : ((schwartzBruhatPosEquivSchwartz : SchwartzBruhatPos → 𝓢(ℝ, ℂ)) ∘
        fun φ : SchwartzBruhatPos ↦
          ({ toFun := fun t ↦ φ t⁻¹
             isSchwartzBruhatPos' := (isSchwartzBruhatPos_comp_inv_iff φ).2 φ.isSchwartzBruhatPos
             eq_zero_of_nonpos' := fun _ ht ↦ φ.eq_zero_of_nonpos (inv_nonpos.2 ht) } :
            SchwartzBruhatPos)) =
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)) ∘
          schwartzBruhatPosEquivSchwartzCLE := by
      ext φ x
      dsimp only [Function.comp_apply]
      rw [schwartzBruhatPosEquivSchwartz_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        ContinuousLinearEquiv.neg_apply]
      change φ (Real.exp x)⁻¹ = schwartzBruhatPosEquivSchwartz φ (-x)
      rw [schwartzBruhatPosEquivSchwartz_apply, Real.exp_neg]
    rw [hcomp]
    exact (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.neg ℝ)).continuous.comp schwartzBruhatPosEquivSchwartzCLE.continuous
  continuous_invFun := by
    refine isUniformEmbedding_equivSchwartz.isInducing.continuous_iff.2 ?_
    have hcomp : ((schwartzBruhatPosEquivSchwartz : SchwartzBruhatPos → 𝓢(ℝ, ℂ)) ∘
        fun φ : SchwartzBruhatPos ↦
          ({ toFun := fun t ↦ φ t⁻¹
             isSchwartzBruhatPos' := (isSchwartzBruhatPos_comp_inv_iff φ).2 φ.isSchwartzBruhatPos
             eq_zero_of_nonpos' := fun _ ht ↦ φ.eq_zero_of_nonpos (inv_nonpos.2 ht) } :
            SchwartzBruhatPos)) =
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)) ∘
          schwartzBruhatPosEquivSchwartzCLE := by
      ext φ x
      dsimp only [Function.comp_apply]
      rw [schwartzBruhatPosEquivSchwartz_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        ContinuousLinearEquiv.neg_apply]
      change φ (Real.exp x)⁻¹ = schwartzBruhatPosEquivSchwartz φ (-x)
      rw [schwartzBruhatPosEquivSchwartz_apply, Real.exp_neg]
    rw [hcomp]
    exact (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.neg ℝ)).continuous.comp schwartzBruhatPosEquivSchwartzCLE.continuous

@[simp]
theorem invCLE_apply (φ : SchwartzBruhatPos) (t : ℝ) : invCLE φ t = φ t⁻¹ := rfl

@[simp]
theorem invCLE_symm : invCLE.symm = invCLE := rfl

/-- Intertwining identity: `schwartzBruhatPosEquivSchwartzCLE` conjugates `invCLE` to the
argument-negation automorphism on `𝓢(ℝ, ℂ)`. -/
theorem schwartzBruhatPosEquivSchwartzCLE_invCLE (φ : SchwartzBruhatPos) :
    schwartzBruhatPosEquivSchwartzCLE (invCLE φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)
        (schwartzBruhatPosEquivSchwartzCLE φ) := by
  ext x
  rw [schwartzBruhatPosEquivSchwartzCLE_apply, invCLE_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.neg_apply, schwartzBruhatPosEquivSchwartzCLE_apply, Real.exp_neg]

private lemma schwartzBruhatPosSeminorm_invCLE_le (m N : ℕ) (φ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminorm m N (invCLE φ) ≤ schwartzBruhatPosSeminorm m N φ := by
  refine schwartzBruhatPosSeminorm_le_bound m N (invCLE φ) fun t ht ↦ ?_
  have hcoe : ((invCLE φ : SchwartzBruhatPos) : ℝ → ℂ) = fun u ↦ (φ : ℝ → ℂ) u⁻¹ := rfl
  rw [hcoe, eulerHomogOp_iterate_comp_inv, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, show |Real.log t| = |Real.log t⁻¹| by rw [Real.log_inv, abs_neg]]
  exact le_schwartzBruhatPosSeminorm m N φ (inv_pos.2 ht)

/-- Inversion `invCLE` is an exact isometry for every intrinsic seminorm
`schwartzBruhatPosSeminorm m N`. -/
@[simp]
theorem schwartzBruhatPosSeminorm_invCLE (m N : ℕ) (φ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminorm m N (invCLE φ) = schwartzBruhatPosSeminorm m N φ := by
  refine le_antisymm (schwartzBruhatPosSeminorm_invCLE_le m N φ) ?_
  have hback := schwartzBruhatPosSeminorm_invCLE_le m N (invCLE φ)
  have hinv : invCLE (invCLE φ) = φ := by
    ext t _
    change φ t⁻¹⁻¹ = φ t
    rw [inv_inv]
  rwa [hinv] at hback

end SchwartzBruhatPos

end EquivalencesAndOperators

/-! ### Non-Triviality and Topological Convergence Witnesses -/

section Witnesses

/-- Explicit non-zero log-Gaussian witness `t ↦ exp (-(log t)^2)` (for `t > 0`, extended by `0`
for `t ≤ 0`) in `SchwartzBruhatPos`. -/
noncomputable def schwartzBruhatPosGauss : SchwartzBruhatPos where
  toFun := logPushforward (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ))
  isSchwartzBruhatPos' := by
    have hSB : IsSchwartzBruhatPos (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) :=
      ((hasForwardSemiExpDecay_iff _).1
        ((hasExpDecayPos_iff _).1 hasExpDecayPos_exp_neg_log_sq).1).1
    obtain ⟨ψ, hψ⟩ :=
      (isSchwartzBruhatPos_iff_expPullback_schwartz
        (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ))).1 hSB
    refine (isSchwartzBruhatPos_iff_expPullback_schwartz
      (logPushforward (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ)))).2 ⟨ψ, fun x ↦ ?_⟩
    rw [logPushforward_apply_of_pos _ (Real.exp_pos x), Real.log_exp, ← hψ x, Real.log_exp]
  eq_zero_of_nonpos' := fun _ ht ↦ logPushforward_apply_of_nonpos _ ht

@[simp]
theorem schwartzBruhatPosGauss_apply_of_pos {t : ℝ} (ht : 0 < t) :
    schwartzBruhatPosGauss t = (Real.exp (-(Real.log t) ^ 2) : ℂ) := by
  change logPushforward (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ)) t = _
  exact logPushforward_apply_of_pos _ ht

@[simp]
theorem schwartzBruhatPosGauss_apply_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    schwartzBruhatPosGauss t = 0 := by
  change logPushforward (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ)) t = 0
  exact logPushforward_apply_of_nonpos _ ht

/-- The log-Gaussian element `schwartzBruhatPosGauss` is nonzero in `SchwartzBruhatPos`. -/
theorem schwartzBruhatPosGauss_ne_zero : schwartzBruhatPosGauss ≠ 0 := by
  intro h
  have h1 : schwartzBruhatPosGauss 1 = (0 : SchwartzBruhatPos) 1 := congrArg (fun φ ↦ φ 1) h
  rw [schwartzBruhatPosGauss_apply_of_pos zero_lt_one, Real.log_one] at h1
  norm_num at h1

/-- The `(0, 0)`-seminorm strictly separates `schwartzBruhatPosGauss` from `0`. -/
theorem schwartzBruhatPosSeminorm_zero_zero_gauss_pos :
    0 < schwartzBruhatPosSeminorm 0 0 schwartzBruhatPosGauss := by
  have hle := le_schwartzBruhatPosSeminorm 0 0 schwartzBruhatPosGauss zero_lt_one
  rw [eulerHomogOp_iterate_zero, schwartzBruhatPosGauss_apply_of_pos zero_lt_one,
    Real.log_one, abs_zero, pow_zero] at hle
  norm_num at hle
  linarith

/-- Concrete topological convergence witness in the Fréchet topology of `SchwartzBruhatPos`:
the rescaled log-Gaussians `((n + 1 : ℝ)⁻¹ : ℂ) • schwartzBruhatPosGauss` converge to `0`. -/
theorem tendsto_inv_nat_smul_schwartzBruhatPos :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℂ) • schwartzBruhatPosGauss) atTop (𝓝 0) := by
  have ht_real : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp ht_real
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_zero] using hcomp
  simpa only [zero_smul] using ht.smul (tendsto_const_nhds (x := schwartzBruhatPosGauss))

end Witnesses

end MeasureTheory
