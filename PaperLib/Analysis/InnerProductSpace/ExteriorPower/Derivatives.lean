module

public import PaperLib.Analysis.InnerProductSpace.ExteriorPower.DisjointnessAngle
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap

import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Exterior-power Lie derivatives, rank-one powers, variance bounds, and Plücker transfer

This module develops the infinitesimal (`lieMap`) and rank-one perturbation calculus on real
exterior powers `⋀[ℝ]^k E`, eigenbasis diagonalization and spectral-gap estimates, global
operator variance bounds for rank-one random operators, and Plücker--Grassmann metric bounds.

## Main declarations

* `exteriorPower.inner_lieMap_left_of_isSymmetric`, `exteriorPower.lieMapCLM`,
  `exteriorPower.isSelfAdjoint_lieMapCLM`, `exteriorPower.integral_lieMapCLM`:
  self-adjointness and Bochner expectation commutation of the exterior-power Lie action.
* `exteriorPower.map_one_add_smulRight`, `exteriorPower.mapCLM`,
  `exteriorPower.map_one_add_smul_rankOne`, `exteriorPower.mapCLM_one_add_smul_rankOne`,
  `exteriorPower.lieMap_rankOne_sq`, `exteriorPower.lieMap_rankOne_pow`,
  `exteriorPower.lieMapCLM_rankOne_sq`, `exteriorPower.lieMapCLM_rankOne_pow`:
  linearization of rank-one exterior perturbations and power collapse for rank-one Lie actions.
* `OrthonormalBasis.lieMap_apply_exteriorPower`, `OrthonormalBasis.lieMapCLM_apply_exteriorPower`,
  `exteriorPower.lieMapCLM_nonneg_of_nonneg`, `exteriorPower.lieMapCLM_le_smul_one_of_le`,
  `exteriorPower.lieMapCLM_rankOne_nonneg`, `exteriorPower.lieMapCLM_rankOne_le`,
  `exteriorPower.lieMapCLM_rankOne_pow_le`, `exteriorPower.integral_sub_integral_lieMapCLM_sq_le`,
  `exteriorPower.norm_integral_sub_integral_lieMapCLM_sq_le`:
  eigenbasis diagonalization, sharp rank-one Loewner bounds without a factor of `k`, and global
  operator variance bounds for random rank-one ensembles.
* `OrthonormalBasis.topExteriorBlade`,
  `OrthonormalBasis.inner_lieMapCLM_le_of_mem_orthogonal_topExteriorBlade`,
  `exteriorPower.norm_sq_starProjection_orthogonal_lieMap`:
  top exterior blade, spectral gap `(μ₁ - Δ)` on the orthogonal complement, and orthogonal
  variance identity.
* `exteriorPower.inner_ιMulti_eq_det_overlap`,
  `Submodule.one_sub_inner_ιMulti_sq_eq_one_sub_prod_cosPrincipalAngles`,
  `Submodule.directedProjectionGap_sq_le_one_sub_inner_ιMulti_sq`,
  `Submodule.one_sub_inner_ιMulti_sq_le_sq_sinThetaFrobenius`,
  `Submodule.sq_sinThetaFrobenius_le_tan_sq_of_inner_ιMulti_ne_zero`:
  Plücker--Grassmann metric bounds connecting decomposable blade overlaps, principal cosines,
  directed projection gaps, and Frobenius sines.
* `exteriorPower.witness_finThree_exteriorTwo`, `exteriorPower.witness_finThree_pluckerTwo`:
  non-vacuity witnesses on `EuclideanSpace ℝ (Fin 3)` in degree `k = 2`.
-/

@[expose] public noncomputable section

open Module Matrix
open scoped RealInnerProductSpace

/-! ### 1. Self-adjointness and expectation commutation of `lieMap` -/

namespace exteriorPower

section SymmetryAndCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Symmetric endomorphisms act symmetrically on exterior powers: if `A.IsSymmetric`, then
`⟪lieMap k A x, y⟫ = ⟪x, lieMap k A y⟫`. -/
theorem inner_lieMap_left_of_isSymmetric {k : ℕ} {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (x y : ⋀[ℝ]^k E) :
    ⟪lieMap k A x, y⟫ = ⟪x, lieMap k A y⟫ := by
  have key (v w : Fin k → E) :
      ⟪lieMap k A (ιMulti ℝ k v), ιMulti ℝ k w⟫ =
        ⟪ιMulti ℝ k v, lieMap k A (ιMulti ℝ k w)⟫ := by
    let G : Matrix (Fin k) (Fin k) ℝ := .of fun i j ↦ ⟪v j, w i⟫
    let B : Matrix (Fin k) (Fin k) ℝ := .of fun i j ↦ ⟪v j, A (w i)⟫
    have hcol (j : Fin k) : (Matrix.of fun i c ↦ ⟪Function.update v j (A (v j)) c, w i⟫) =
        G.updateCol j fun i ↦ B i j := by
      ext i c; rcases eq_or_ne c j with rfl | h
      · simp [G, B, hA (v c) (w i)]
      · simp [G, B, h]
    have hrow (i : Fin k) : (Matrix.of fun r c ↦ ⟪v c, Function.update w i (A (w i)) r⟫) =
        G.updateRow i (B i) := by
      ext r c; rcases eq_or_ne r i with rfl | h
      · simp [G, B]
      · simp [G, B, h]
    simp only [lieMap_apply_ιMulti, sum_inner, inner_sum, inner_ιMulti_ιMulti, hcol, hrow,
      Matrix.sum_det_updateCol_eq_trace_adjugate_mul,
      Matrix.sum_det_updateRow_eq_trace_adjugate_mul]
  have hbil : (innerₗ (⋀[ℝ]^k E)).compl₁₂ (lieMap k A) LinearMap.id =
      (innerₗ (⋀[ℝ]^k E)).compl₂ (lieMap k A) :=
    linearMap_ext (AlternatingMap.ext fun v ↦ linearMap_ext (AlternatingMap.ext fun w ↦ by
      simpa only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply,
        LinearMap.compl₂_apply, LinearMap.id_apply, innerₗ_apply_apply] using key v w))
  simpa using LinearMap.congr_fun₂ hbil x y

/-- Symmetric endomorphisms induce symmetric `lieMap` operators on exterior powers. -/
theorem isSymmetric_lieMap {k : ℕ} {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) :
    (lieMap k A).IsSymmetric :=
  fun x y ↦ inner_lieMap_left_of_isSymmetric hA x y

/-- Continuous linear map lifting `A ↦ lieMap k A` on a finite-dimensional real inner product
space. -/
def lieMapCLM (k : ℕ) : (E →L[ℝ] E) →L[ℝ] ((⋀[ℝ]^k E) →L[ℝ] (⋀[ℝ]^k E)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (lieMap k A.toLinearMap)
      map_add' := fun A B ↦ by
        apply ContinuousLinearMap.coe_injective; simp [ContinuousLinearMap.toLinearMap_add]
      map_smul' := fun c A ↦ by
        apply ContinuousLinearMap.coe_injective; simp [ContinuousLinearMap.toLinearMap_smul] }

/-- Definitional formula for `exteriorPower.lieMapCLM`. -/
theorem lieMapCLM_def (k : ℕ) (A : E →L[ℝ] E) :
    lieMapCLM k A = LinearMap.toContinuousLinearMap (lieMap k A.toLinearMap) := rfl

/-- Underlying linear map of `exteriorPower.lieMapCLM k A`. -/
@[simp]
theorem toLinearMap_lieMapCLM (k : ℕ) (A : E →L[ℝ] E) :
    (lieMapCLM k A).toLinearMap = lieMap k A.toLinearMap := rfl

/-- Pointwise action of `exteriorPower.lieMapCLM`. -/
@[simp, grind =]
theorem lieMapCLM_apply (k : ℕ) (A : E →L[ℝ] E) (x : ⋀[ℝ]^k E) :
    lieMapCLM k A x = lieMap k A.toLinearMap x := rfl

/-- The identity operator acts on `⋀[ℝ]^k E` via `lieMapCLM k 1` as multiplication by `k`. -/
@[simp]
theorem lieMapCLM_one (k : ℕ) :
    lieMapCLM k (1 : E →L[ℝ] E) = (k : ℝ) • (1 : (⋀[ℝ]^k E) →L[ℝ] (⋀[ℝ]^k E)) := by
  apply ContinuousLinearMap.coe_injective
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp [Function.update_eq_self, Nat.cast_smul_eq_nsmul]

/-- Self-adjointness passes from `A` to `lieMapCLM k A`. -/
theorem isSelfAdjoint_lieMapCLM {k : ℕ} {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (lieMapCLM k A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hA ⊢
  rw [toLinearMap_lieMapCLM]; exact isSymmetric_lieMap hA

/-- `lieMapCLM k` commutes with the Bochner integral of integrable operator-valued maps. -/
theorem integral_lieMapCLM {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (k : ℕ) {A : Ω → E →L[ℝ] E} (hA : MeasureTheory.Integrable A μ) :
    ∫ ω, lieMapCLM k (A ω) ∂μ = lieMapCLM k (∫ ω, A ω ∂μ) :=
  (lieMapCLM k (E := E)).integral_comp_comm hA

end SymmetryAndCLM

/-! ### 2. Rank-one exterior perturbations and powers -/

section RankOnePerturbations

/-- First-order exactness of rank-one exterior perturbations: adding a rank-one map
`l.smulRight u` to the identity on `M` changes `map k` by `lieMap k (l.smulRight u)`, because all
multilinear terms with at least two `u`-valued slots vanish by alternation. -/
theorem map_one_add_smulRight {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (u : M) (l : Module.Dual R M) :
    map k (LinearMap.id + l.smulRight u) = LinearMap.id + lieMap k (l.smulRight u) := by
  classical
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, map_apply_ιMulti, LinearMap.add_apply,
    LinearMap.id_apply, lieMap_apply_ιMulti]
  let h : Fin k → M := fun i ↦ (l.smulRight u) (v i)
  have hv : (LinearMap.id (R := R) (M := M) + l.smulRight u) ∘ v = v + h := by ext i; simp [h]
  rw [hv]
  change (ιMulti R k).toMultilinearMap (v + h) = _
  rw [(ιMulti R k).toMultilinearMap.map_add_eq_map_add_linearDeriv_add v h]
  have hderiv : (ιMulti R k).toMultilinearMap.linearDeriv v h =
      ∑ i : Fin k, ιMulti R k (Function.update v i ((l.smulRight u) (v i))) := by simp [h]
  have hhigh : ∑ s : Finset (Fin k) with 2 ≤ s.card,
      (ιMulti R k).toMultilinearMap (s.piecewise h v) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_filter] at hs
    obtain ⟨i, his, j, hjs, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hs.2)
    let w := s.piecewise h v
    have hwi : w i = l (v i) • u := by simp [w, Finset.piecewise_eq_of_mem _ _ _ his, h]
    have hwj : w j = l (v j) • u := by simp [w, Finset.piecewise_eq_of_mem _ _ _ hjs, h]
    have hupd : w = Function.update (Function.update w j (l (v j) • u)) i (l (v i) • u) := by
      ext r; rcases eq_or_ne r i with rfl | hri
      · simp [hwi]
      · rcases eq_or_ne r j with rfl | hrj
        · simp [hwj, hri]
        · simp [hri, hrj]
    have hzero : ιMulti R k w =
        l (v i) • l (v j) • ιMulti R k (Function.update (Function.update w j u) i u) := by
      conv_lhs => rw [hupd]
      rw [AlternatingMap.map_update_smul, Function.update_comm hij.symm]
      rw [AlternatingMap.map_update_smul, Function.update_comm hij]
    have hsame : Function.update (Function.update w j u) i u i =
        Function.update (Function.update w j u) i u j := by simp [hij.symm]
    change ιMulti R k w = 0
    rw [hzero, (ιMulti R k).map_eq_zero_of_eq _ hsame hij, smul_zero, smul_zero]
  rw [hderiv, hhigh, add_zero]; rfl

section MapCLM

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Continuous linear map induced on `⋀[ℝ]^k E` by a continuous linear map `f : E →L[ℝ] F`
between finite-dimensional real inner product spaces. -/
def mapCLM (k : ℕ) (f : E →L[ℝ] F) : (⋀[ℝ]^k E) →L[ℝ] (⋀[ℝ]^k F) :=
  LinearMap.toContinuousLinearMap (map k f.toLinearMap)

/-- Definitional formula for `exteriorPower.mapCLM`. -/
theorem mapCLM_def (k : ℕ) (f : E →L[ℝ] F) :
    mapCLM k f = LinearMap.toContinuousLinearMap (map k f.toLinearMap) := rfl

/-- Underlying linear map of `exteriorPower.mapCLM k f`. -/
@[simp]
theorem toLinearMap_mapCLM (k : ℕ) (f : E →L[ℝ] F) :
    (mapCLM k f).toLinearMap = map k f.toLinearMap := rfl

/-- Pointwise evaluation of `exteriorPower.mapCLM`. -/
@[simp, grind =]
theorem mapCLM_apply (k : ℕ) (f : E →L[ℝ] F) (x : ⋀[ℝ]^k E) :
    mapCLM k f x = map k f.toLinearMap x := rfl

/-- `mapCLM k` sends the identity to the identity. -/
@[simp]
theorem mapCLM_id (k : ℕ) :
    mapCLM k (1 : E →L[ℝ] E) = 1 := by
  apply ContinuousLinearMap.coe_injective
  rw [toLinearMap_mapCLM, ContinuousLinearMap.toLinearMap_one]; exact map_id

/-- `mapCLM k` preserves composition. -/
@[simp]
theorem mapCLM_comp (k : ℕ) (g : F →L[ℝ] G) (f : E →L[ℝ] F) :
    mapCLM k (g ∘L f) = mapCLM k g ∘L mapCLM k f := by
  apply ContinuousLinearMap.coe_injective
  rw [toLinearMap_mapCLM, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, toLinearMap_mapCLM, toLinearMap_mapCLM]
  exact map_comp f.toLinearMap g.toLinearMap

end MapCLM

section RankOneInner

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rank-one perturbation identity on `⋀[ℝ]^k E` for `LinearMap.id + η • rankOne ℝ x x`. -/
theorem map_one_add_smul_rankOne (k : ℕ) (η : ℝ) (x : E) :
    map k (LinearMap.id + η • (rankOne ℝ x x : E →ₗ[ℝ] E)) =
      LinearMap.id + η • lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) := by
  have hsmul : η • (rankOne ℝ x x : E →ₗ[ℝ] E) = (η • innerₛₗ ℝ x).smulRight x := by
    ext v; simp [smul_smul]
  rw [hsmul, map_one_add_smulRight, ← hsmul, map_smul]

/-- Continuous-linear rank-one perturbation identity on `⋀[ℝ]^k E` for `1 + η • rankOne ℝ x x`. -/
theorem mapCLM_one_add_smul_rankOne [FiniteDimensional ℝ E] (k : ℕ) (η : ℝ) (x : E) :
    mapCLM k (1 + η • rankOne ℝ x x) = 1 + η • lieMapCLM k (rankOne ℝ x x) := by
  apply ContinuousLinearMap.coe_injective
  simp only [toLinearMap_mapCLM, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_one, ContinuousLinearMap.toLinearMap_smul,
    toLinearMap_lieMapCLM]
  exact map_one_add_smul_rankOne k η x

/-- Squaring `lieMap k (l.smulRight u)` yields `l u • lieMap k (l.smulRight u)`. -/
theorem lieMap_smulRight_sq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (u : M) (l : Module.Dual R M) :
    lieMap k (l.smulRight u) * lieMap k (l.smulRight u) = l u • lieMap k (l.smulRight u) := by
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    lieMap_apply_ιMulti, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have hupd : Function.update (Function.update v i ((l.smulRight u) (v i))) i
        ((l.smulRight u) (Function.update v i ((l.smulRight u) (v i)) i)) =
        Function.update v i ((l (v i) * l u) • u) := by
      ext r; rcases eq_or_ne r i with rfl | hri
      · simp [LinearMap.smulRight_apply, smul_smul, mul_comm]
      · simp [hri]
    have hupd' :
        Function.update v i ((l.smulRight u) (v i)) = Function.update v i (l (v i) • u) := rfl
    rw [hupd, hupd', AlternatingMap.map_update_smul, AlternatingMap.map_update_smul, smul_smul,
      mul_comm (l (v i)) (l u)]
  · intro j _ hji
    have hsame : Function.update (Function.update v i ((l.smulRight u) (v i))) j
        ((l.smulRight u) (Function.update v i ((l.smulRight u) (v i)) j)) =
        Function.update (Function.update v i (l (v i) • u)) j (l (v j) • u) := by
      ext r; rcases eq_or_ne r j with rfl | hrj
      · simp [Function.update_of_ne hji, LinearMap.smulRight_apply]
      · rcases eq_or_ne r i with rfl | hri <;> simp [*]
    rw [hsame, AlternatingMap.map_update_smul, Function.update_comm hji.symm,
      AlternatingMap.map_update_smul]
    have heq : Function.update (Function.update v j u) i u i =
        Function.update (Function.update v j u) i u j := by simp [hji]
    rw [(ιMulti R k).map_eq_zero_of_eq _ heq hji.symm, smul_zero, smul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- For a rank-one operator `R = rankOne ℝ x x`,
`lieMap k R * lieMap k R = ‖x‖ ^ 2 • lieMap k R`. -/
theorem lieMap_rankOne_sq (k : ℕ) (x : E) :
    lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) * lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) =
      ‖x‖ ^ 2 • lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) := by
  simpa [InnerProductSpace.toLinearMap_rankOne, real_inner_self_eq_norm_sq] using
    lieMap_smulRight_sq k x (innerₛₗ ℝ x)

/-- Positive powers of `lieMap k (rankOne ℝ x x)` collapse to scalar multiples of itself. -/
theorem lieMap_rankOne_pow (k ℓ : ℕ) (x : E) :
    lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) ^ (ℓ + 1) =
      (‖x‖ ^ 2) ^ ℓ • lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    calc lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) ^ (ℓ + 1 + 1)
        = lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) ^ (ℓ + 1) *
            lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) := pow_succ _ (ℓ + 1)
      _ = ((‖x‖ ^ 2) ^ ℓ • lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E)) *
            lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) := by rw [ih]
      _ = (‖x‖ ^ 2) ^ ℓ • (lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) *
            lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E)) := smul_mul_assoc _ _ _
      _ = (‖x‖ ^ 2) ^ ℓ • (‖x‖ ^ 2 • lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E)) := by
            rw [lieMap_rankOne_sq]
      _ = (‖x‖ ^ 2) ^ (ℓ + 1) • lieMap k (rankOne ℝ x x : E →ₗ[ℝ] E) := by
            rw [smul_smul, ← pow_succ]

/-- Continuous-linear square identity for `lieMapCLM k (rankOne ℝ x x)`. -/
theorem lieMapCLM_rankOne_sq [FiniteDimensional ℝ E] (k : ℕ) (x : E) :
    lieMapCLM k (rankOne ℝ x x) * lieMapCLM k (rankOne ℝ x x) =
      ‖x‖ ^ 2 • lieMapCLM k (rankOne ℝ x x) := by
  apply ContinuousLinearMap.coe_injective
  rw [ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_smul,
    toLinearMap_lieMapCLM]; exact lieMap_rankOne_sq k x

/-- Continuous-linear positive-power collapse for `lieMapCLM k (rankOne ℝ x x)`. -/
theorem lieMapCLM_rankOne_pow [FiniteDimensional ℝ E] (k ℓ : ℕ) (x : E) :
    lieMapCLM k (rankOne ℝ x x) ^ (ℓ + 1) = (‖x‖ ^ 2) ^ ℓ • lieMapCLM k (rankOne ℝ x x) := by
  apply ContinuousLinearMap.coe_injective
  simp only [ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.toLinearMap_smul,
    toLinearMap_lieMapCLM]; exact lieMap_rankOne_pow k ℓ x

end RankOneInner

end RankOnePerturbations

end exteriorPower

/-! ### 3. Eigenbasis diagonalization, Loewner order, and global variance bounds -/

section EigenbasisAndLoewner

namespace OrthonormalBasis

open exteriorPower

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [LinearOrder ι]

omit [FiniteDimensional ℝ E] in
/-- An operator diagonalized by an orthonormal basis `b` with eigenvalues `lam` acts diagonally
on the induced basis `b.toBasis.exteriorPower k` of `⋀[ℝ]^k E`, with eigenvalue
`∑ i ∈ I.val, lam i` on the `I`-th blade. -/
theorem lieMap_apply_exteriorPower (b : OrthonormalBasis ι ℝ E) (k : ℕ) {A : E →ₗ[ℝ] E}
    {lam : ι → ℝ} (hA : ∀ i, A (b i) = lam i • b i) (I : Set.powersetCard ι k) :
    lieMap k A (b.toBasis.exteriorPower k I) =
      (∑ i ∈ I.val, lam i) • b.toBasis.exteriorPower k I := by
  classical
  let e : Fin k ↪o ι := Set.powersetCard.ofFinEmbEquiv.symm I
  have he : b.toBasis.exteriorPower k I = ιMulti ℝ k (b ∘ e) := by
    rw [basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis]
  have hsum : ∑ r : Fin k, lam (e r) = ∑ i ∈ I.val, lam i := by
    have himage : Finset.univ.image (e : Fin k → ι) = I.val := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.powersetCard.mem_coe_iff,
        ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I i, Set.mem_range]
      rfl
    rw [← himage, Finset.sum_image fun r _ s _ h ↦ e.injective h]
  rw [he, lieMap_apply_ιMulti, ← hsum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hupd : Function.update (b ∘ e) r (A ((b ∘ e) r)) =
      Function.update (b ∘ e) r (lam (e r) • (b ∘ e) r) := by
    ext s
    rcases eq_or_ne s r with rfl | hs
    · simp [Function.comp_apply, hA]
    · simp [hs]
  rw [hupd, AlternatingMap.map_update_smul, Function.update_eq_self]

/-- Continuous-linear eigenbasis diagonalization of `lieMapCLM k A` on
`b.toBasis.exteriorPower k`. -/
theorem lieMapCLM_apply_exteriorPower (b : OrthonormalBasis ι ℝ E) (k : ℕ) {A : E →L[ℝ] E}
    {lam : ι → ℝ} (hA : ∀ i, A (b i) = lam i • b i) (I : Set.powersetCard ι k) :
    lieMapCLM k A (b.toBasis.exteriorPower k I) =
      (∑ i ∈ I.val, lam i) • b.toBasis.exteriorPower k I :=
  b.lieMap_apply_exteriorPower k hA I

/-- Continuous-linear eigenbasis diagonalization of `lieMapCLM k A` on `b.exteriorPower k`. -/
theorem lieMapCLM_apply_exteriorPower_basis (b : OrthonormalBasis ι ℝ E) (k : ℕ) {A : E →L[ℝ] E}
    {lam : ι → ℝ} (hA : ∀ i, A (b i) = lam i • b i) (I : Set.powersetCard ι k) :
    lieMapCLM k A (b.exteriorPower k I) = (∑ i ∈ I.val, lam i) • b.exteriorPower k I := by
  have h : b.exteriorPower k I = b.toBasis.exteriorPower k I := by
    rw [← OrthonormalBasis.coe_toBasis, b.toBasis_exteriorPower k]
  rw [h]
  exact b.lieMapCLM_apply_exteriorPower k hA I

/-- Bilinear expansion of `⟪ξ, lieMapCLM k A η⟫` in the orthonormal exterior basis
`b.exteriorPower k` when `b` diagonalizes `A`. -/
theorem inner_lieMapCLM_eq_sum (b : OrthonormalBasis ι ℝ E) (k : ℕ) {A : E →L[ℝ] E}
    {lam : ι → ℝ} (hA : ∀ i, A (b i) = lam i • b i) (ξ η : ⋀[ℝ]^k E) :
    ⟪ξ, lieMapCLM k A η⟫ =
      ∑ I : Set.powersetCard ι k,
        (∑ i ∈ I.val, lam i) *
          ((b.exteriorPower k).repr ξ I * (b.exteriorPower k).repr η I) := by
  let B := b.exteriorPower k
  have hη : lieMapCLM k A η = ∑ I : Set.powersetCard ι k,
      (B.repr η I * ∑ i ∈ I.val, lam i) • B I := by
    conv_lhs => rw [← B.sum_repr η]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [b.lieMapCLM_apply_exteriorPower_basis k hA I, smul_smul]
  conv_lhs => rw [← B.sum_repr ξ, hη]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp B.orthonormal]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_eq_single I (fun J _ hJI ↦ by simp [hJI])
    (fun hI ↦ False.elim (hI (Finset.mem_univ I)))]
  simp only [↓reduceIte, mul_one]
  ring

/-- Quadratic-form expansion of `⟪ξ, lieMapCLM k A ξ⟫` when `b` diagonalizes `A`. -/
theorem inner_lieMapCLM_self_eq_sum (b : OrthonormalBasis ι ℝ E) (k : ℕ) {A : E →L[ℝ] E}
    {lam : ι → ℝ} (hA : ∀ i, A (b i) = lam i • b i) (ξ : ⋀[ℝ]^k E) :
    ⟪ξ, lieMapCLM k A ξ⟫ =
      ∑ I : Set.powersetCard ι k,
        (∑ i ∈ I.val, lam i) * ((b.exteriorPower k).repr ξ I) ^ 2 := by
  simpa [pow_two] using b.inner_lieMapCLM_eq_sum k hA ξ ξ

end OrthonormalBasis

namespace exteriorPower

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `lieMapCLM k` preserves positivity in the Loewner order: `0 ≤ A → 0 ≤ lieMapCLM k A`. -/
theorem lieMapCLM_nonneg_of_nonneg {k : ℕ} {A : E →L[ℝ] E} (hA : 0 ≤ A) :
    0 ≤ lieMapCLM k A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hA
  have hAsa : IsSelfAdjoint A := hA.isSelfAdjoint
  let hsym := hAsa.isSymmetric
  let b := hsym.eigenvectorBasis rfl
  let lam := hsym.eigenvalues rfl
  have hlam0 : ∀ i, 0 ≤ lam i := fun i ↦ hA.toLinearMap.nonneg_eigenvalues rfl i
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_lieMapCLM hAsa, fun ξ ↦ ?_⟩
  rw [real_inner_comm,
    b.inner_lieMapCLM_self_eq_sum k (fun i ↦ hsym.apply_eigenvectorBasis rfl i)]
  exact Finset.sum_nonneg fun I _ ↦
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ hlam0 i) (sq_nonneg _)

/-- `lieMapCLM k` is monotone with respect to the Loewner order. -/
theorem lieMapCLM_mono {k : ℕ} {A B : E →L[ℝ] E} (hAB : A ≤ B) :
    lieMapCLM k A ≤ lieMapCLM k B := by
  rw [← sub_nonneg, ← map_sub]
  exact lieMapCLM_nonneg_of_nonneg (sub_nonneg.mpr hAB)

/-- Upper Loewner scaling bound: if `0 ≤ A ≤ L • 1`, then `lieMapCLM k A ≤ ((k : ℝ) * L) • 1`. -/
theorem lieMapCLM_le_smul_one_of_le {k : ℕ} {A : E →L[ℝ] E} {L : ℝ}
    (hA : 0 ≤ A) (hAL : A ≤ L • (1 : E →L[ℝ] E)) :
    lieMapCLM k A ≤ ((k : ℝ) * L) • (1 : (⋀[ℝ]^k E) →L[ℝ] (⋀[ℝ]^k E)) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hA
  have hAsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hlamL : ∀ i : Fin (finrank ℝ E), hAsa.isSymmetric.eigenvalues rfl i ≤ L :=
    (ContinuousLinearMap.le_smul_one_iff_forall_eigenvalues_le hAsa rfl).mp hAL
  let b := hAsa.isSymmetric.eigenvectorBasis rfl
  let lam := hAsa.isSymmetric.eigenvalues rfl
  rw [ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn
    (isSelfAdjoint_lieMapCLM hAsa), ContinuousLinearMap.upperFormBoundOn_iff]
  intro ξ _
  rw [RCLike.re_to_real, real_inner_comm,
    b.inner_lieMapCLM_self_eq_sum k (fun i ↦ hAsa.isSymmetric.apply_eigenvectorBasis rfl i)]
  have hnorm : ((k : ℝ) * L) * ‖ξ‖ ^ 2 =
      ∑ I : Set.powersetCard (Fin (finrank ℝ E)) k,
        ((k : ℝ) * L) * ((b.exteriorPower k).repr ξ I) ^ 2 := by
    rw [← Finset.mul_sum, ← (b.exteriorPower k).sum_sq_norm_inner_right ξ]
    simp [OrthonormalBasis.repr_apply_apply]
  rw [hnorm]
  refine Finset.sum_le_sum fun I _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ∑ i ∈ I.val, lam i ≤ ∑ _i ∈ I.val, L := Finset.sum_le_sum fun i _ ↦ hlamL i
    _ = (k : ℝ) * L := by simp

/-- Every rank-one exterior Lie action `lieMapCLM k (rankOne ℝ x x)` is positive in the Loewner
order. -/
theorem lieMapCLM_rankOne_nonneg (k : ℕ) (x : E) :
    0 ≤ lieMapCLM k (rankOne ℝ x x) :=
  lieMapCLM_nonneg_of_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self x))

/-- Sharp rank-one exterior Loewner bound: `lieMapCLM k (rankOne ℝ x x) ≤ ‖x‖ ^ 2 • 1`, with NO
factor of `k`. -/
theorem lieMapCLM_rankOne_le (k : ℕ) (x : E) :
    lieMapCLM k (rankOne ℝ x x) ≤ ‖x‖ ^ 2 • (1 : (⋀[ℝ]^k E) →L[ℝ] (⋀[ℝ]^k E)) := by
  let T := lieMapCLM k (rankOne ℝ x x)
  have hTnonneg : 0 ≤ T := lieMapCLM_rankOne_nonneg k x
  have hTpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hTnonneg
  have hTsa : IsSelfAdjoint T := hTpos.isSelfAdjoint
  rw [ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn hTsa,
    ContinuousLinearMap.upperFormBoundOn_iff]
  intro ξ _
  rw [RCLike.re_to_real]
  have hquad0 : 0 ≤ ⟪T ξ, ξ⟫ := hTpos.inner_nonneg_left ξ
  have hnorm_sq : ‖T ξ‖ ^ 2 = ‖x‖ ^ 2 * ⟪T ξ, ξ⟫ := by
    calc ‖T ξ‖ ^ 2 = ⟪T ξ, T ξ⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪ξ, T (T ξ)⟫ := hTpos.inner_left_eq_inner_right ξ (T ξ)
      _ = ⟪T (T ξ), ξ⟫ := real_inner_comm _ _
      _ = ⟪(T * T) ξ, ξ⟫ := by rw [mul_apply_eq_comp]
      _ = ‖x‖ ^ 2 * ⟪T ξ, ξ⟫ := by
            rw [lieMapCLM_rankOne_sq, _root_.smul_apply, real_inner_smul_left]
  have hcs : ⟪T ξ, ξ⟫ ^ 2 ≤ ‖x‖ ^ 2 * ⟪T ξ, ξ⟫ * ‖ξ‖ ^ 2 := by
    calc ⟪T ξ, ξ⟫ ^ 2 ≤ (‖T ξ‖ * ‖ξ‖) ^ 2 := by
          rw [sq_le_sq, abs_mul, abs_norm, abs_norm]
          exact abs_real_inner_le_norm (T ξ) ξ
      _ = ‖T ξ‖ ^ 2 * ‖ξ‖ ^ 2 := mul_pow _ _ 2
      _ = ‖x‖ ^ 2 * ⟪T ξ, ξ⟫ * ‖ξ‖ ^ 2 := by rw [hnorm_sq]
  rcases hquad0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · nlinarith

/-- If `‖x‖ ^ 2 ≤ L`, then
`(lieMapCLM k (rankOne ℝ x x)) ^ (ℓ + 1) ≤ L ^ ℓ • lieMapCLM k (rankOne ℝ x x)`. -/
theorem lieMapCLM_rankOne_pow_le {k ℓ : ℕ} {x : E} {L : ℝ} (hxL : ‖x‖ ^ 2 ≤ L) :
    lieMapCLM k (rankOne ℝ x x) ^ (ℓ + 1) ≤ L ^ ℓ • lieMapCLM k (rankOne ℝ x x) := by
  rw [lieMapCLM_rankOne_pow]
  exact smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hxL ℓ)
    (lieMapCLM_rankOne_nonneg k x)

section VarianceBound

open MeasureTheory

private lemma integral_nonneg_of_ae_nonneg {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : Ω → H →L[ℝ] H} (hF : Integrable F μ) (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ F ω) :
    0 ≤ ∫ ω, F ω ∂μ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · let Lu : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ H u)
    let Lv : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H v)
    conv_lhs => rw [real_inner_comm]
    change Lu (∫ ω, F ω ∂μ) = Lv (∫ ω, F ω ∂μ)
    rw [← Lu.integral_comp_comm hF, ← Lv.integral_comp_comm hF]
    refine integral_congr_ae (hnonneg.mono fun ω hω ↦ ?_)
    have hsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hω).isSymmetric
    simpa [Lu, Lv, real_inner_comm] using hsym u v
  · let Lu : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H u)
    rw [real_inner_comm]
    change 0 ≤ Lu (∫ ω, F ω ∂μ)
    rw [← Lu.integral_comp_comm hF]
    refine integral_nonneg_of_ae (hnonneg.mono fun ω hω ↦ ?_)
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hω
    simpa [Lu] using hpos.inner_nonneg_right u

private lemma integral_le_integral_of_ae_le {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F G : Ω → H →L[ℝ] H} (hF : Integrable F μ) (hG : Integrable G μ)
    (hle : ∀ᵐ ω ∂μ, F ω ≤ G ω) :
    ∫ ω, F ω ∂μ ≤ ∫ ω, G ω ∂μ := by
  rw [← sub_nonneg, ← integral_sub hG hF]
  exact integral_nonneg_of_ae_nonneg (hG.sub hF) (hle.mono fun _ h ↦ sub_nonneg.mpr h)

omit [FiniteDimensional ℝ E] in
/-- `rankOne ℝ x x` depends continuously on `x : E`, hence preserves strong a.e.-measurability. -/
theorem aestronglyMeasurable_rankOne_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) :
    AEStronglyMeasurable (fun ω ↦ rankOne ℝ (X ω) (X ω)) μ := by
  have hcont : Continuous fun x : E ↦ rankOne ℝ x x := by
    rw [Metric.continuous_iff]
    intro y ε hε
    let B : ℝ := 2 * ‖y‖ + 2
    have hB : 0 < B := by positivity
    refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun x hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    have hxy1 : ‖x - y‖ ≤ 1 := (lt_min_iff.mp hxy).1.le
    have hxyε : ‖x - y‖ < ε / B := (lt_min_iff.mp hxy).2
    have hx_le : ‖x‖ ≤ ‖y‖ + 1 := by
      calc ‖x‖ = ‖y + (x - y)‖ := by abel_nf
        _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
        _ ≤ ‖y‖ + 1 := by linarith
    have hdiff : rankOne ℝ x x - rankOne ℝ y y =
        rankOne ℝ (x - y) x + rankOne ℝ y (x - y) := by
      ext z; simp [rankOne_apply]
    calc ‖rankOne ℝ x x - rankOne ℝ y y‖
        = ‖rankOne ℝ (x - y) x + rankOne ℝ y (x - y)‖ := by rw [hdiff]
      _ ≤ ‖rankOne ℝ (x - y) x‖ + ‖rankOne ℝ y (x - y)‖ := norm_add_le _ _
      _ = ‖x - y‖ * ‖x‖ + ‖y‖ * ‖x - y‖ := by rw [norm_rankOne, norm_rankOne]
      _ ≤ ‖x - y‖ * (‖y‖ + 1) + ‖y‖ * ‖x - y‖ := by gcongr
      _ ≤ ‖x - y‖ * B := by
            have : ‖x - y‖ * (‖y‖ + 1) + ‖y‖ * ‖x - y‖ = ‖x - y‖ * (2 * ‖y‖ + 1) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) (norm_nonneg _)
      _ < (ε / B) * B := mul_lt_mul_of_pos_right hxyε hB
      _ = ε := div_mul_cancel₀ ε hB.ne'
  exact hcont.comp_aestronglyMeasurable hX

private lemma integrable_of_aestronglyMeasurable_of_ae_norm_le {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup V]
    {f : Ω → V} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) :
    Integrable f μ :=
  Integrable.mono' (integrable_const C) hf hC

private lemma sq_nonneg_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    0 ≤ T ^ 2 := by
  have hsq : T ^ 2 = ContinuousLinearMap.adjoint T ∘L T := by
    rw [pow_two, ContinuousLinearMap.mul_def, hT.adjoint_eq]
  rw [hsq]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

private lemma sq_norm_le_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {C : ℝ} (hC : ‖T‖ ≤ C) : ‖T ^ 2‖ ≤ C ^ 2 := by
  calc ‖T ^ 2‖ = ‖T * T‖ := by rw [pow_two]
    _ ≤ ‖T‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * C := mul_self_le_mul_self (norm_nonneg _) hC
    _ = C ^ 2 := (pow_two _).symm

private lemma integral_sub_sq_le_of_isSelfAdjoint {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : Ω → H →L[ℝ] H} {M : H →L[ℝ] H} {C : ℝ}
    (hTmeas : AEStronglyMeasurable T μ) (hTnorm : ∀ᵐ ω ∂μ, ‖T ω‖ ≤ C)
    (hTint_eq : ∫ ω, T ω ∂μ = M) (hTsa : ∀ ω, IsSelfAdjoint (T ω)) (hMsa : IsSelfAdjoint M) :
    0 ≤ ∫ ω, (T ω - M) ^ 2 ∂μ ∧
      Integrable (fun ω ↦ T ω ^ 2) μ ∧
      ∫ ω, (T ω - M) ^ 2 ∂μ ≤ ∫ ω, T ω ^ 2 ∂μ := by
  let mulOp := ContinuousLinearMap.mul ℝ (H →L[ℝ] H)
  have hTint : Integrable T μ := integrable_of_aestronglyMeasurable_of_ae_norm_le hTmeas hTnorm
  have hT2int : Integrable (fun ω ↦ T ω ^ 2) μ :=
    integrable_of_aestronglyMeasurable_of_ae_norm_le (hTmeas.pow 2)
      (hTnorm.mono fun _ hω ↦ sq_norm_le_sq _ hω)
  have hDint : Integrable (fun ω ↦ (T ω - M) ^ 2) μ :=
    integrable_of_aestronglyMeasurable_of_ae_norm_le
      ((hTmeas.sub aestronglyMeasurable_const).pow 2)
      (hTnorm.mono fun ω hω ↦ sq_norm_le_sq _ (C := C + ‖M‖)
        (by linarith [norm_sub_le (T ω) M]))
  have h0_le : 0 ≤ ∫ ω, (T ω - M) ^ 2 ∂μ := integral_nonneg_of_ae_nonneg hDint
    (ae_of_all _ fun ω ↦ sq_nonneg_of_isSelfAdjoint ((hTsa ω).sub hMsa))
  have hTMint : Integrable (fun ω ↦ T ω * M) μ := (mulOp.flip M).integrable_comp hTint
  have hMTint : Integrable (fun ω ↦ M * T ω) μ := (mulOp M).integrable_comp hTint
  have hTM : ∫ ω, T ω * M ∂μ = M ^ 2 := by
    have hcomm := (mulOp.flip M).integral_comp_comm hTint
    change ∫ ω, T ω * M ∂μ = (∫ ω, T ω ∂μ) * M at hcomm
    rw [hcomm, hTint_eq, pow_two]
  have hMT : ∫ ω, M * T ω ∂μ = M ^ 2 := by
    have hcomm := (mulOp M).integral_comp_comm hTint
    change ∫ ω, M * T ω ∂μ = M * (∫ ω, T ω ∂μ) at hcomm
    rw [hcomm, hTint_eq, pow_two]
  have hconst : ∫ _ : Ω, M ^ 2 ∂μ = M ^ 2 := by simp
  have hsub1 : Integrable (fun ω ↦ T ω ^ 2 - T ω * M) μ := hT2int.sub hTMint
  have hsub2 : Integrable (fun ω ↦ T ω ^ 2 - T ω * M - M * T ω) μ := hsub1.sub hMTint
  have hexpand : (fun ω ↦ (T ω - M) ^ 2) = fun ω ↦ T ω ^ 2 - T ω * M - M * T ω + M ^ 2 := by
    ext ω; simp only [pow_two, sub_mul, mul_sub]; abel_nf
  have hvar : ∫ ω, (T ω - M) ^ 2 ∂μ = (∫ ω, T ω ^ 2 ∂μ) - M ^ 2 := by
    rw [hexpand, integral_add hsub2 (integrable_const _), integral_sub hsub1 hMTint,
      integral_sub hT2int hTMint, hTM, hMT, hconst]
    abel_nf
  exact ⟨h0_le, hT2int, by rw [hvar]; exact sub_le_self _ (sq_nonneg_of_isSelfAdjoint hMsa)⟩

/-- **Global operator variance bound on exterior powers**: if `A ω = rankOne ℝ (X ω) (X ω)` is
a.e.-strongly measurable with `‖X ω‖ ^ 2 ≤ L` a.s. on a probability space `(Ω, μ)` and
`S = ∫ ω, A ω ∂μ`, then
`0 ≤ ∫ ω, (lieMapCLM k (A ω) - lieMapCLM k S) ^ 2 ∂μ ≤ L • lieMapCLM k S`. -/
theorem integral_sub_integral_lieMapCLM_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (k : ℕ) {X : Ω → E}
    (hA : AEStronglyMeasurable (fun ω ↦ rankOne ℝ (X ω) (X ω)) μ)
    {L : ℝ} (hbound : ∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ L) :
    let A : Ω → E →L[ℝ] E := fun ω ↦ rankOne ℝ (X ω) (X ω)
    let S : E →L[ℝ] E := ∫ ω, A ω ∂μ
    0 ≤ ∫ ω, (lieMapCLM k (A ω) - lieMapCLM k S) ^ 2 ∂μ ∧
      ∫ ω, (lieMapCLM k (A ω) - lieMapCLM k S) ^ 2 ∂μ ≤ L • lieMapCLM k S := by
  intro A S
  let T : Ω → (⋀[ℝ]^k E) →L[ℝ] (⋀[ℝ]^k E) := fun ω ↦ lieMapCLM k (A ω)
  let M : (⋀[ℝ]^k E) →L[ℝ] (⋀[ℝ]^k E) := lieMapCLM k S
  have hAnorm : ∀ᵐ ω ∂μ, ‖A ω‖ ≤ L := hbound.mono fun ω hω ↦ by
    simpa only [A, norm_rankOne, ← sq] using hω
  have hAint : Integrable A μ := integrable_of_aestronglyMeasurable_of_ae_norm_le hA hAnorm
  have hTmeas : AEStronglyMeasurable T μ :=
    (lieMapCLM k (E := E)).continuous.comp_aestronglyMeasurable hA
  have hTnorm : ∀ᵐ ω ∂μ, ‖T ω‖ ≤ ‖lieMapCLM k (E := E)‖ * L :=
    hAnorm.mono fun ω hω ↦ ((lieMapCLM k (E := E)).le_opNorm (A ω)).trans
      (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
  have hTint : Integrable T μ := integrable_of_aestronglyMeasurable_of_ae_norm_le hTmeas hTnorm
  have hTint_eq : ∫ ω, T ω ∂μ = M := integral_lieMapCLM k hAint
  have hTsa : ∀ ω, IsSelfAdjoint (T ω) := fun ω ↦
    isSelfAdjoint_lieMapCLM (isPositive_rankOne_self (X ω)).isSelfAdjoint
  have hAsa : IsSelfAdjoint S :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (integral_nonneg_of_ae_nonneg hAint
      (ae_of_all _ fun ω ↦ ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (isPositive_rankOne_self (X ω))))).isSelfAdjoint
  obtain ⟨h0_le, hT2int, hvar_le⟩ := integral_sub_sq_le_of_isSelfAdjoint hTmeas hTnorm hTint_eq
    hTsa (isSelfAdjoint_lieMapCLM hAsa)
  have hle_second : ∫ ω, T ω ^ 2 ∂μ ≤ L • M := by
    have hT2_ae : ∀ᵐ ω ∂μ, T ω ^ 2 ≤ L • T ω := hbound.mono fun ω hω ↦ by
      simpa only [pow_one] using lieMapCLM_rankOne_pow_le (k := k) (ℓ := 1) hω
    calc ∫ ω, T ω ^ 2 ∂μ ≤ ∫ ω, L • T ω ∂μ :=
          integral_le_integral_of_ae_le hT2int (hTint.smul L) hT2_ae
      _ = L • ∫ ω, T ω ∂μ := integral_smul L T
      _ = L • M := by rw [hTint_eq]
  exact ⟨h0_le, hvar_le.trans hle_second⟩

/-- Operator-norm consequence of the global variance operator bound:
`‖∫ ω, (lieMapCLM k (A ω) - lieMapCLM k S) ^ 2 ∂μ‖ ≤ L * ‖lieMapCLM k S‖`. -/
theorem norm_integral_sub_integral_lieMapCLM_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (k : ℕ) {X : Ω → E}
    (hA : AEStronglyMeasurable (fun ω ↦ rankOne ℝ (X ω) (X ω)) μ)
    {L : ℝ} (hbound : ∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ L) :
    let A : Ω → E →L[ℝ] E := fun ω ↦ rankOne ℝ (X ω) (X ω)
    let S : E →L[ℝ] E := ∫ ω, A ω ∂μ
    ‖∫ ω, (lieMapCLM k (A ω) - lieMapCLM k S) ^ 2 ∂μ‖ ≤ L * ‖lieMapCLM k S‖ := by
  intro A S
  have ⟨h0, hle⟩ := integral_sub_integral_lieMapCLM_sq_le k hA hbound
  have hL0 : 0 ≤ L := by
    obtain ⟨ω, hω⟩ := hbound.exists
    exact (sq_nonneg _).trans hω
  have hLM_le : L • lieMapCLM k S ≤ (L * ‖lieMapCLM k S‖) •
      (1 : (⋀[ℝ]^k E) →L[ℝ] (⋀[ℝ]^k E)) := by
    have hM0 : 0 ≤ lieMapCLM k S := by
      have hAnorm : ∀ᵐ ω ∂μ, ‖A ω‖ ≤ L := hbound.mono fun ω hω ↦ by
        simpa only [A, norm_rankOne, ← sq] using hω
      have hAint : Integrable A μ := integrable_of_aestronglyMeasurable_of_ae_norm_le hA hAnorm
      exact lieMapCLM_nonneg_of_nonneg (integral_nonneg_of_ae_nonneg hAint
        (ae_of_all _ fun ω ↦ ContinuousLinearMap.nonneg_iff_isPositive.mpr
          (isPositive_rankOne_self (X ω))))
    have h1 := (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hM0 (norm_nonneg _)).mp
      le_rfl
    simpa [smul_smul] using smul_le_smul_of_nonneg_left h1 hL0
  exact (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg h0
    (mul_nonneg hL0 (norm_nonneg _))).mpr (hle.trans hLM_le)

end VarianceBound

end exteriorPower

end EigenbasisAndLoewner

/-! ### 4. Top-2 spectral gap and orthogonal variance identity -/

section TopBladeAndVariance

namespace OrthonormalBasis

open exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The index set `{0, ..., k - 1}` in `Set.powersetCard (Fin p) k` for `k ≤ p`. -/
def topExteriorIndex {p k : ℕ} (hk : k ≤ p) : Set.powersetCard (Fin p) k :=
  ⟨Finset.univ.map ⟨fun i : Fin k ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩, by simp⟩

@[simp]
theorem mem_topExteriorIndex_iff {p k : ℕ} (hk : k ≤ p) (i : Fin p) :
    i ∈ (topExteriorIndex hk).val ↔ i.1 < k := by
  simp only [topExteriorIndex, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩

/-- The top `k`-blade `b₀ ∧ ⋯ ∧ b_{k-1}` associated to an orthonormal basis `b` of `E` indexed
by `Fin p` with `k ≤ p`. -/
def topExteriorBlade {p k : ℕ} (b : OrthonormalBasis (Fin p) ℝ E) (hk : k ≤ p) : ⋀[ℝ]^k E :=
  ιMulti ℝ k fun i : Fin k ↦ b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

/-- Definitional formula for `OrthonormalBasis.topExteriorBlade`. -/
theorem topExteriorBlade_def {p k : ℕ} (b : OrthonormalBasis (Fin p) ℝ E) (hk : k ≤ p) :
    b.topExteriorBlade hk = ιMulti ℝ k fun i : Fin k ↦ b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ :=
  rfl

/-- `OrthonormalBasis.topExteriorBlade` is independent of the proof `k ≤ p`. -/
theorem topExteriorBlade_congr {p k : ℕ} (b : OrthonormalBasis (Fin p) ℝ E) (hk₁ hk₂ : k ≤ p) :
    b.topExteriorBlade hk₁ = b.topExteriorBlade hk₂ :=
  congrArg b.topExteriorBlade (Subsingleton.elim hk₁ hk₂)

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- `b.topExteriorBlade hk` is the basis element
`b.toBasis.exteriorPower k (topExteriorIndex hk)`. -/
theorem topExteriorBlade_eq_toBasis_exteriorPower {p k : ℕ} (b : OrthonormalBasis (Fin p) ℝ E)
    (hk : k ≤ p) :
    b.topExteriorBlade hk = b.toBasis.exteriorPower k (topExteriorIndex hk) := by
  let f : Fin k ↪o Fin p :=
    ⟨⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩,
      @fun _ _ ↦ Iff.rfl⟩
  have he : Set.powersetCard.ofFinEmbEquiv.symm (topExteriorIndex hk) = f := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    ext i
    have hfun := (Finset.orderEmbOfFin_unique (topExteriorIndex hk).prop
      (fun r ↦ by rw [mem_topExteriorIndex_iff]; exact r.2) f.strictMono).symm
    exact congrArg Fin.val (congrFun hfun i)
  rw [basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis, he]; rfl

/-- `b.topExteriorBlade hk` is the orthonormal basis element
`b.exteriorPower k (topExteriorIndex hk)`. -/
theorem topExteriorBlade_eq_exteriorPower {p k : ℕ} (b : OrthonormalBasis (Fin p) ℝ E)
    (hk : k ≤ p) :
    b.topExteriorBlade hk = b.exteriorPower k (topExteriorIndex hk) := by
  have h : b.exteriorPower k (topExteriorIndex hk) =
      b.toBasis.exteriorPower k (topExteriorIndex hk) := by
    rw [← OrthonormalBasis.coe_toBasis, b.toBasis_exteriorPower k]
  rw [h]; exact b.topExteriorBlade_eq_toBasis_exteriorPower hk

/-- Every top exterior blade has unit norm. -/
@[simp]
theorem norm_topExteriorBlade {p k : ℕ} (b : OrthonormalBasis (Fin p) ℝ E) (hk : k ≤ p) :
    ‖b.topExteriorBlade hk‖ = 1 := by
  rw [b.topExteriorBlade_eq_exteriorPower hk, (b.exteriorPower k).norm_eq_one]

/-- When `b` diagonalizes `A` with eigenvalues `lam`, `b.topExteriorBlade hk` is an eigenvector of
`lieMapCLM k A` with eigenvalue `∑ i : Fin k, lam ⟨i.1, ...⟩`. -/
theorem lieMapCLM_topExteriorBlade {p k : ℕ} (b : OrthonormalBasis (Fin p) ℝ E) (hk : k ≤ p)
    {A : E →L[ℝ] E} {lam : Fin p → ℝ} (hA : ∀ i, A (b i) = lam i • b i) :
    lieMapCLM k A (b.topExteriorBlade hk) =
      (∑ i : Fin k, lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) • b.topExteriorBlade hk := by
  rw [b.topExteriorBlade_eq_toBasis_exteriorPower hk, b.lieMapCLM_apply_exteriorPower k hA]
  congr 1
  have himage : Finset.univ.image (fun i : Fin k ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ : Fin p)) =
      (topExteriorIndex hk).val := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_topExteriorIndex_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩
  rw [← himage, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)]

/-- **Top-2 spectral gap on exterior powers**: if `b` diagonalizes `A` with nonincreasing
eigenvalues `lam`, `1 ≤ k`, and `k < p`, then `μ₁ = ∑_{i < k} lam i` is an eigenvalue on
`ω_⋆ = b.topExteriorBlade hkp.le`, and on `(span ℝ {ω_⋆})ᗮ` the quadratic form of `lieMapCLM k A`
is bounded above by `(μ₁ - Δ) * ‖ξ‖ ^ 2`, where `Δ = lam (k - 1) - lam k`. -/
theorem inner_lieMapCLM_le_of_mem_orthogonal_topExteriorBlade {p k : ℕ}
    (b : OrthonormalBasis (Fin p) ℝ E) {A : E →L[ℝ] E} {lam : Fin p → ℝ}
    (hA : ∀ i, A (b i) = lam i • b i) (hlam : Antitone lam) (hk₁ : 1 ≤ k) (hkp : k < p)
    {ξ : ⋀[ℝ]^k E} (hξ : ξ ∈ (Submodule.span ℝ {b.topExteriorBlade hkp.le})ᗮ) :
    ⟪ξ, lieMapCLM k A ξ⟫ ≤
      ((∑ i : Fin k, lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hkp.le⟩) -
        (lam ⟨k - 1, by omega⟩ - lam ⟨k, hkp⟩)) * ‖ξ‖ ^ 2 := by
  classical
  let I₀ := topExteriorIndex hkp.le
  let μ₁ := ∑ i : Fin k, lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hkp.le⟩
  let Δ := lam ⟨k - 1, by omega⟩ - lam ⟨k, hkp⟩
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hlam (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hμ₁ : ∑ i ∈ I₀.val, lam i = μ₁ := by
    have himage : Finset.univ.image (fun i : Fin k ↦
        (⟨i.1, Nat.lt_of_lt_of_le i.2 hkp.le⟩ : Fin p)) = I₀.val := by
      ext j
      simp only [I₀, Finset.mem_image, Finset.mem_univ, true_and, mem_topExteriorIndex_iff]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩
    rw [← himage, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)]
  have hrepr0 : (b.exteriorPower k).repr ξ I₀ = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, ← b.topExteriorBlade_eq_exteriorPower hkp.le,
      real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hξ
  have hgap : ∀ I : Set.powersetCard (Fin p) k, I ≠ I₀ → ∑ i ∈ I.val, lam i ≤ μ₁ - Δ := by
    intro I hI
    have hne : I.val ≠ I₀.val := fun h ↦ hI (Subtype.ext h)
    have hcard_eq : (I₀.val \ I.val).card = (I.val \ I₀.val).card := by
      have h1 := Finset.card_sdiff_add_card_inter I₀.val I.val
      have h2 := Finset.card_sdiff_add_card_inter I.val I₀.val
      rw [Finset.inter_comm I.val I₀.val] at h2
      have hc1 : I₀.val.card = k := I₀.prop
      have hc2 : I.val.card = k := I.prop
      omega
    have hm_pos : 1 ≤ (I.val \ I₀.val).card := by
      rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.sdiff_nonempty]
      exact fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.prop, I₀.prop]))
    have hhi : ∑ _i ∈ I₀.val \ I.val, lam ⟨k - 1, by omega⟩ ≤
        ∑ i ∈ I₀.val \ I.val, lam i := by
      refine Finset.sum_le_sum fun i hi ↦ hlam ?_
      rw [Finset.mem_sdiff, mem_topExteriorIndex_iff] at hi
      exact Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi.1)
    have hlo : ∑ j ∈ I.val \ I₀.val, lam j ≤
        ∑ _j ∈ I.val \ I₀.val, lam ⟨k, hkp⟩ := by
      refine Finset.sum_le_sum fun j hj ↦ hlam ?_
      rw [Finset.mem_sdiff, mem_topExteriorIndex_iff, not_lt] at hj
      exact Fin.mk_le_mk.mpr hj.2
    have hmΔ : Δ ≤ ((I.val \ I₀.val).card : ℝ) * Δ := by
      have hm1 : (1 : ℝ) ≤ ((I.val \ I₀.val).card : ℝ) := by exact_mod_cast hm_pos
      nlinarith
    have hdiff : ∑ i ∈ I₀.val \ I.val, lam i - ∑ j ∈ I.val \ I₀.val, lam j =
        μ₁ - ∑ j ∈ I.val, lam j := by rw [Finset.sum_sdiff_sub_sum_sdiff, hμ₁]
    rw [Finset.sum_const, nsmul_eq_mul] at hhi hlo
    rw [hcard_eq] at hhi
    dsimp only [Δ] at hmΔ ⊢; linarith
  rw [b.inner_lieMapCLM_self_eq_sum k hA ξ]
  have hnorm : (μ₁ - Δ) * ‖ξ‖ ^ 2 =
      ∑ I : Set.powersetCard (Fin p) k, (μ₁ - Δ) * ((b.exteriorPower k).repr ξ I) ^ 2 := by
    rw [← Finset.mul_sum, ← (b.exteriorPower k).sum_sq_norm_inner_right ξ]
    simp [OrthonormalBasis.repr_apply_apply]
  rw [hnorm]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  by_cases hI : I = I₀
  · subst hI; simp [hrepr0]
  · exact mul_le_mul_of_nonneg_right (hgap I hI) (sq_nonneg _)

end OrthonormalBasis

namespace exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Orthogonal variance identity**: projecting `lieMapCLM k D (b.topExteriorBlade hk)` onto the
orthogonal complement of `b.topExteriorBlade hk` has squared norm equal to the sum of squared
off-diagonal matrix entries `∑_{i < k} ∑_{j ≥ k} ⟪b j, D (b i)⟫ ^ 2`. -/
theorem norm_sq_starProjection_orthogonal_lieMap {p k : ℕ}
    (b : OrthonormalBasis (Fin p) ℝ E) (hk : k ≤ p) (D : E →L[ℝ] E) :
    ‖(Submodule.span ℝ {b.topExteriorBlade hk})ᗮ.starProjection
        (lieMapCLM k D (b.topExteriorBlade hk))‖ ^ 2 =
      ∑ i : {i : Fin p // i.1 < k}, ∑ j : {j : Fin p // k ≤ j.1}, ⟪b j.1, D (b i.1)⟫ ^ 2 := by
  classical
  let ω₀ := b.topExteriorBlade hk
  let S := Submodule.span ℝ {ω₀}
  let v₀ : Fin k → E := fun r ↦ b ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩
  let w : Fin k → {j : Fin p // k ≤ j.1} → Fin k → E := fun r j ↦ Function.update v₀ r (b j.1)
  have hw_orth : ∀ (r : Fin k) (j : {j : Fin p // k ≤ j.1}), ιMulti ℝ k (w r j) ∈ Sᗮ := by
    intro r j
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    change ⟪ιMulti ℝ k v₀, ιMulti ℝ k (w r j)⟫ = 0
    rw [inner_ιMulti_ιMulti]
    refine Matrix.det_eq_zero_of_row_eq_zero r fun c ↦ ?_
    simp only [Matrix.of_apply, w, Function.update_self]
    refine b.orthonormal.inner_eq_zero fun h ↦ ?_
    have hc : (⟨c.1, Nat.lt_of_lt_of_le c.2 hk⟩ : Fin p).1 < k := c.2
    rw [h] at hc; exact Nat.not_lt.mpr j.2 hc
  have hP_w : ∀ (r : Fin k) (j : {j : Fin p // k ≤ j.1}),
      Sᗮ.starProjection (ιMulti ℝ k (w r j)) = ιMulti ℝ k (w r j) :=
    fun r j ↦ Submodule.starProjection_eq_self_iff.mpr (hw_orth r j)
  have hP_ω : Sᗮ.starProjection ω₀ = 0 :=
    Sᗮ.starProjection_apply_eq_zero_iff.mpr (by
      rw [Submodule.orthogonal_orthogonal]; exact Submodule.subset_span (Set.mem_singleton ω₀))
  have hinner_w : ∀ (r₁ r₂ : Fin k) (j₁ j₂ : {j : Fin p // k ≤ j.1}),
      ⟪ιMulti ℝ k (w r₁ j₁), ιMulti ℝ k (w r₂ j₂)⟫ =
        if (r₁ = r₂ ∧ j₁ = j₂) then 1 else 0 := by
    intro r₁ r₂ j₁ j₂
    by_cases h : r₁ = r₂ ∧ j₁ = j₂
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, inner_ιMulti_self]
      have hon : Orthonormal ℝ (w r₁ j₁) := by
        rw [orthonormal_iff_ite]; intro a c
        by_cases har₁ : a = r₁ <;> by_cases hcr₁ : c = r₁
        · subst har₁; subst hcr₁; simp [w]
        · have hne : j₁.1 ≠ ⟨c.1, Nat.lt_of_lt_of_le c.2 hk⟩ := fun h ↦
            absurd (j₁.2.trans_eq (congrArg Fin.val h)) (Nat.not_le_of_lt c.2)
          simp [w, har₁, hcr₁, Ne.symm hcr₁, v₀, b.orthonormal.inner_eq_zero hne]
        · have hne : ⟨a.1, Nat.lt_of_lt_of_le a.2 hk⟩ ≠ j₁.1 := fun h ↦
            absurd ((congrArg Fin.val h) ▸ a.2) (Nat.not_lt_of_ge j₁.2)
          simp [w, har₁, hcr₁, v₀, b.orthonormal.inner_eq_zero hne]
        · simp only [w, Function.update_of_ne har₁, Function.update_of_ne hcr₁, v₀]
          by_cases hac : a = c
          · subst hac; simp [b.orthonormal.1]
          · simp only [hac, ↓reduceIte]
            exact b.orthonormal.inner_eq_zero (fun h ↦ hac (Fin.ext (Fin.mk.inj h)))
      rw [Matrix.gram_eq_one_iff_orthonormal.mpr hon, Matrix.det_one]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')), inner_ιMulti_ιMulti]
      by_cases hj : j₁ = j₂
      · subst hj
        have hr : r₁ ≠ r₂ := fun hr' ↦ h ⟨hr', rfl⟩
        refine Matrix.det_eq_zero_of_row_eq_zero r₁ fun c ↦ ?_
        simp only [Matrix.of_apply, w, Function.update_of_ne hr, v₀]
        rcases eq_or_ne c r₁ with rfl | hcr₁
        · simp only [Function.update_self]
          exact b.orthonormal.inner_eq_zero fun heq ↦
            absurd ((congrArg Fin.val heq) ▸ c.2) (Nat.not_lt_of_ge j₁.2)
        · simp only [Function.update_of_ne hcr₁]
          exact b.orthonormal.inner_eq_zero (fun heq ↦ hcr₁ (Fin.ext (Fin.mk.inj heq)))
      · refine Matrix.det_eq_zero_of_row_eq_zero r₂ fun c ↦ ?_
        simp only [Matrix.of_apply, w, Function.update_self]
        rcases eq_or_ne c r₁ with rfl | hcr₁
        · simp only [Function.update_self]
          exact b.orthonormal.inner_eq_zero (fun heq ↦ hj (Subtype.ext heq))
        · simp only [Function.update_of_ne hcr₁, v₀]
          exact b.orthonormal.inner_eq_zero fun heq ↦
            absurd ((congrArg Fin.val heq) ▸ c.2) (Nat.not_lt_of_ge j₂.2)
  have hproj_eq : Sᗮ.starProjection (lieMapCLM k D ω₀) =
      ∑ r : Fin k, ∑ j : {j : Fin p // k ≤ j.1},
        ⟪b j.1, D (v₀ r)⟫ • ιMulti ℝ k (w r j) := by
    have hlie : lieMapCLM k D ω₀ =
        ∑ r : Fin k, ∑ j : Fin p,
          ⟪b j, D (v₀ r)⟫ • ιMulti ℝ k (Function.update v₀ r (b j)) := by
      rw [lieMapCLM_apply, show ω₀ = ιMulti ℝ k v₀ from rfl, lieMap_apply_ιMulti]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hD : D (v₀ r) = ∑ j : Fin p, ⟪b j, D (v₀ r)⟫ • b j := by
        simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr (D (v₀ r))).symm
      conv_lhs => rw [ContinuousLinearMap.coe_coe, hD, AlternatingMap.map_update_sum]
      exact Finset.sum_congr rfl fun j _ ↦ AlternatingMap.map_update_smul _ _ _ _ _
    rw [hlie, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p ↦ k ≤ j.1)]
    have hlt0 : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ k ≤ j.1),
        Sᗮ.starProjection (⟪b j, D (v₀ r)⟫ • ιMulti ℝ k (Function.update v₀ r (b j))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter, not_le] at hj
      let s : Fin k := ⟨j.1, hj.2⟩
      by_cases hsr : s = r
      · have hjb : b j = v₀ r := by dsimp [v₀]; rw [← hsr]
        rw [hjb, Function.update_eq_self, map_smul, show ιMulti ℝ k v₀ = ω₀ from rfl,
          hP_ω, smul_zero]
      · have heq : Function.update v₀ r (b j) r = Function.update v₀ r (b j) s := by
          rw [Function.update_self, Function.update_of_ne hsr]
        rw [(ιMulti ℝ k).map_eq_zero_of_eq _ heq (Ne.symm hsr), smul_zero, map_zero]
    rw [hlt0, add_zero, Finset.sum_subtype (Finset.univ.filter (fun j : Fin p ↦ k ≤ j.1))
      (p := fun j : Fin p ↦ k ≤ j.1) (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hP_w r j]
  rw [hproj_eq, ← real_inner_self_eq_norm_sq, sum_inner]
  have hterm : ∑ r : Fin k, ⟪∑ j : {j : Fin p // k ≤ j.1},
        ⟪b j.1, D (v₀ r)⟫ • ιMulti ℝ k (w r j),
      ∑ r' : Fin k, ∑ j' : {j : Fin p // k ≤ j.1},
        ⟪b j'.1, D (v₀ r')⟫ • ιMulti ℝ k (w r' j')⟫ =
      ∑ r : Fin k, ∑ j : {j : Fin p // k ≤ j.1}, ⟪b j.1, D (v₀ r)⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single r]
    · rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right, hinner_w]; simp [pow_two]
      · intro j' _ hj'
        rw [real_inner_smul_left, real_inner_smul_right, hinner_w]
        split_ifs with h
        · exact False.elim (hj' h.2.symm)
        · simp
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
    · intro r' _ hr'
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, hinner_w]
      split_ifs with h
      · exact False.elim (hr' h.1.symm)
      · simp
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  rw [hterm]
  let e : Fin k ≃ {i : Fin p // i.1 < k} :=
    { toFun := fun r ↦ ⟨⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, r.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  exact Fintype.sum_equiv e _ _ fun r ↦ by simp [e, v₀]

end exteriorPower

end TopBladeAndVariance

/-! ### 5. Plücker--Grassmann metric bounds -/

section PluckerGrassmann

namespace exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Inner product of two real decomposable `k`-blades expressed as the determinant of the overlap
matrix `(⟪q i, u j⟫)ᵢⱼ`. -/
theorem inner_ιMulti_eq_det_overlap {k : ℕ} (q u : Fin k → E) :
    ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ = (Matrix.of fun i j ↦ ⟪q i, u j⟫).det := by
  rw [inner_ιMulti_ιMulti, ← Matrix.det_transpose]
  congr 1

end exteriorPower

namespace Submodule

open exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma prod_one_sub_le_sum_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have ha0' : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have ha1' : ∀ j ∈ s, a j ≤ 1 := fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj)
    have hP0 : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg ha0'
    have hP1 : ∏ j ∈ s, a j ≤ 1 := Finset.prod_le_one₀ ha0' ha1'
    have hai1 : a i ≤ 1 := ha1 i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert his, Finset.sum_insert his]
    have h1 : 1 - a i * ∏ j ∈ s, a j = (1 - a i) + a i * (1 - ∏ j ∈ s, a j) := by ring
    have h2 : a i * (1 - ∏ j ∈ s, a j) ≤ 1 - ∏ j ∈ s, a j := by
      nlinarith [sub_nonneg.mpr hP1]
    linarith [ih ha0' ha1']

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hx' : ∀ j ∈ s, 0 ≤ x j := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    have hxi : 0 ≤ x i := hx i (Finset.mem_insert_self i s)
    have hP : 1 ≤ ∏ j ∈ s, (1 + x j) :=
      Finset.one_le_prod₀ fun j hj ↦ by linarith [hx' j hj]
    rw [Finset.sum_insert his, Finset.prod_insert his]
    nlinarith [ih hx']

private lemma inner_ιMulti_sq_eq_prod_cosPrincipalAngles {k : ℕ} {q u : Fin k → E}
    (hq : Orthonormal ℝ q) (hu : Orthonormal ℝ u) :
    ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2 =
      ∏ i : Fin k, TauCeti.cosPrincipalAngles hq hu i ^ 2 := by
  let A : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    TauCeti.overlapOperator ℝ q u
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  have hmat : A.toMatrix e.toBasis e.toBasis = Matrix.of fun i j ↦ ⟪q i, u j⟫ := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply,
      TauCeti.overlapOperator_single, one_smul, EuclideanSpace.inner_single_left,
      TauCeti.analysisMap_apply]
    simp [Matrix.of_apply]
  have hdet1 : A.normDet = |⟪ιMulti ℝ k q, ιMulti ℝ k u⟫| := by
    rw [A.normDet_eq_norm_det_toMatrix e e, hmat, Real.norm_eq_abs, inner_ιMulti_eq_det_overlap]
  have hdet2 : A.normDet = ∏ i : Fin k, TauCeti.cosPrincipalAngles hq hu i := by
    rw [A.normDet_eq_prod_singularValues, finrank_euclideanSpace_fin,
      ← Fin.prod_univ_eq_prod_range, TauCeti.cosPrincipalAngles_def]
  calc ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2
      = |⟪ιMulti ℝ k q, ιMulti ℝ k u⟫| ^ 2 := (sq_abs _).symm
    _ = A.normDet ^ 2 := by rw [hdet1]
    _ = (∏ i : Fin k, TauCeti.cosPrincipalAngles hq hu i) ^ 2 := by rw [hdet2]
    _ = ∏ i : Fin k, TauCeti.cosPrincipalAngles hq hu i ^ 2 := (Finset.prod_pow _ _ _).symm

/-- Plücker overlap defect `1 - ⟪q₀ ∧ ⋯ ∧ q_{k-1}, u₀ ∧ ⋯ ∧ u_{k-1}⟫ ^ 2` expressed via the
product of squared principal cosines `1 - ∏ i, cos θᵢ ^ 2`. -/
theorem one_sub_inner_ιMulti_sq_eq_one_sub_prod_cosPrincipalAngles {k : ℕ} {q u : Fin k → E}
    (hq : Orthonormal ℝ q) (hu : Orthonormal ℝ u) :
    1 - ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2 =
      1 - ∏ i : Fin k, TauCeti.cosPrincipalAngles hq hu i ^ 2 := by
  rw [inner_ιMulti_sq_eq_prod_cosPrincipalAngles hq hu]

/-- Subspace-level form of `one_sub_inner_ιMulti_sq_eq_one_sub_prod_cosPrincipalAngles` using
`Submodule.principalCosines`. -/
theorem one_sub_inner_ιMulti_sq_eq_one_sub_prod_principalCosines {k : ℕ} {q u : Fin k → E}
    (hq : Orthonormal ℝ q) (hu : Orthonormal ℝ u) :
    1 - ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2 =
      1 - ∏ i : Fin k,
        (Submodule.span ℝ (Set.range q)).principalCosines
          (Submodule.span ℝ (Set.range u)) i ^ 2 := by
  rw [one_sub_inner_ιMulti_sq_eq_one_sub_prod_cosPrincipalAngles hq hu,
    hq.principalCosines_eq_cosPrincipalAngles hu rfl rfl]

/-- **Plücker control of the directed projection gap**:
`‖Uᗮ.starProjection ∘L Q.subtypeL‖ ^ 2 ≤ 1 - ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2`. -/
theorem directedProjectionGap_sq_le_one_sub_inner_ιMulti_sq {k : ℕ} {q u : Fin k → E}
    (hq : Orthonormal ℝ q) (hu : Orthonormal ℝ u) :
    ‖(Submodule.span ℝ (Set.range u))ᗮ.starProjection ∘L
        (Submodule.span ℝ (Set.range q)).subtypeL‖ ^ 2 ≤
      1 - ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2 := by
  let Q := Submodule.span ℝ (Set.range q)
  let U := Submodule.span ℝ (Set.range u)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hQ : Q = ⊥ := by simp [Q]
    have h0 : Uᗮ.starProjection ∘L Q.subtypeL = 0 := by
      ext x; simp [show (x : E) = 0 by simpa [hQ] using x.2]
    have hdet : ⟪ιMulti ℝ 0 q, ιMulti ℝ 0 u⟫ = 1 := by simp [inner_ιMulti_eq_det_overlap]
    rw [h0, norm_zero, zero_pow two_ne_zero, hdet, one_pow, sub_self]
  · have hfinQ : finrank ℝ Q = k := by
      rw [finrank_span_eq_card hq.linearIndependent, Fintype.card_fin]
    let C : Q →ₗ[ℝ] E := U.starProjection.toLinearMap ∘ₗ Q.subtype
    have hCsin : C.singularValues = Q.principalCosines U := by
      have h1 := U.principalCosines_range_eq_singularValues (X := Q.subtypeL) Q.subtypeₗᵢ.isometry
      have hCeq : ((U.starProjection ∘L Q.subtypeL : Q →L[ℝ] E) : Q →ₗ[ℝ] E) = C := rfl
      rw [Submodule.toLinearMap_subtypeL, Submodule.range_subtype, hCeq] at h1
      exact h1.symm
    have hCcos : C.singularValues = TauCeti.cosPrincipalAngles hq hu := by
      rw [hCsin, hq.principalCosines_eq_cosPrincipalAngles hu rfl rfl]
    let c₀ := TauCeti.cosPrincipalAngles hq hu (k - 1)
    have hlower : ∀ x : Q, c₀ ^ 2 * ‖x‖ ^ 2 ≤ ‖C x‖ ^ 2 := by
      intro x
      have hC_apply : ‖C x‖ ^ 2 = ∑ i : Fin (finrank ℝ Q),
          C.singularValues i ^ 2 * (C.rightSingularBasis.repr x i) ^ 2 := by
        calc ‖C x‖ ^ 2 = ⟪C x, C x⟫ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪x, (LinearMap.adjoint C ∘ₗ C) x⟫ := by
                change ⟪C x, C x⟫ = ⟪x, LinearMap.adjoint C (C x)⟫
                rw [← LinearMap.adjoint_inner_right]
          _ = ∑ i : Fin (finrank ℝ Q),
                C.singularValues i ^ 2 * (C.rightSingularBasis.repr x i) ^ 2 := by
                conv_lhs => rw [← C.rightSingularBasis.sum_repr x]
                simp only [map_sum, map_smul, LinearMap.adjoint_comp_self_rightSingularBasis,
                  RCLike.ofReal_real_eq_id, id_eq, sum_inner, inner_sum, real_inner_smul_left,
                  real_inner_smul_right, orthonormal_iff_ite.mp C.rightSingularBasis.orthonormal]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
                  (fun hi ↦ False.elim (hi (Finset.mem_univ _)))]
                simp only [↓reduceIte, mul_one]; ring
      have hnormx : c₀ ^ 2 * ‖x‖ ^ 2 =
          ∑ i : Fin (finrank ℝ Q), c₀ ^ 2 * (C.rightSingularBasis.repr x i) ^ 2 := by
        rw [← Finset.mul_sum, ← C.rightSingularBasis.sum_sq_norm_inner_right x]
        simp [OrthonormalBasis.repr_apply_apply]
      rw [hC_apply, hnormx]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa only [c₀, ← hCcos] using C.sq_singularValues_antitone (by omega : (i : ℕ) ≤ k - 1)
    have hprod_le : ∏ i : Fin k, TauCeti.cosPrincipalAngles hq hu i ^ 2 ≤ c₀ ^ 2 := by
      let k₀ : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
      have hc0 : c₀ = TauCeti.cosPrincipalAngles hq hu k₀ := rfl
      rw [hc0, ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin k ↦ TauCeti.cosPrincipalAngles hq hu i ^ 2) (Finset.mem_univ k₀)]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦
          TauCeti.sq_cosPrincipalAngles_le_one hq hu i)
    have h1mc0 : 0 ≤ 1 - c₀ ^ 2 := by
      linarith [TauCeti.sq_cosPrincipalAngles_le_one hq hu (k - 1)]
    have hbound : ∀ x : Q, ‖(Uᗮ.starProjection ∘L Q.subtypeL) x‖ ≤ √(1 - c₀ ^ 2) * ‖x‖ := by
      intro x
      have hpy := U.norm_sq_eq_add_norm_sq_starProjection (x : E)
      have hl : c₀ ^ 2 * ‖x‖ ^ 2 ≤ ‖U.starProjection (x : E)‖ ^ 2 := hlower x
      have hsq : ‖(Uᗮ.starProjection ∘L Q.subtypeL) x‖ ^ 2 ≤ (√(1 - c₀ ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1mc0]
        change ‖Uᗮ.starProjection (x : E)‖ ^ 2 ≤ (1 - c₀ ^ 2) * ‖x‖ ^ 2
        have hxnorm : ‖(x : E)‖ = ‖x‖ := rfl
        rw [hxnorm] at hpy; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 hsq
    calc ‖Uᗮ.starProjection ∘L Q.subtypeL‖ ^ 2
        ≤ (√(1 - c₀ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound) 2
      _ = 1 - c₀ ^ 2 := Real.sq_sqrt h1mc0
      _ ≤ 1 - ∏ i : Fin k, TauCeti.cosPrincipalAngles hq hu i ^ 2 := sub_le_sub_left hprod_le 1
      _ = 1 - ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2 :=
            (one_sub_inner_ιMulti_sq_eq_one_sub_prod_cosPrincipalAngles hq hu).symm

/-- **Plücker lower bound on Frobenius sine**:
`1 - ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2 ≤ Q.sinThetaFrobenius U ^ 2`. -/
theorem one_sub_inner_ιMulti_sq_le_sq_sinThetaFrobenius {k : ℕ} {q u : Fin k → E}
    (hq : Orthonormal ℝ q) (hu : Orthonormal ℝ u) :
    1 - ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2 ≤
      (Submodule.span ℝ (Set.range q)).sinThetaFrobenius
        (Submodule.span ℝ (Set.range u)) ^ 2 := by
  let Q := Submodule.span ℝ (Set.range q)
  let U := Submodule.span ℝ (Set.range u)
  have hcomm : Q.sinThetaFrobenius U = U.sinThetaFrobenius Q := Q.sinThetaFrobenius_comm U
    (by rw [finrank_span_eq_card hq.linearIndependent, finrank_span_eq_card hu.linearIndependent])
  have hfrob : Q.sinThetaFrobenius U ^ 2 =
      ∑ i : Fin k, (1 - TauCeti.cosPrincipalAngles hq hu i ^ 2) := by
    rw [hcomm, Q.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal U hq hu rfl rfl,
      TauCeti.sinThetaSq_def, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
  rw [one_sub_inner_ιMulti_sq_eq_one_sub_prod_cosPrincipalAngles hq hu, hfrob]
  exact prod_one_sub_le_sum_one_sub Finset.univ
    (fun i : Fin k ↦ TauCeti.cosPrincipalAngles hq hu i ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ TauCeti.sq_cosPrincipalAngles_le_one hq hu i)

/-- **Plücker--tangent upper bound on Frobenius sine**: whenever
`⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ≠ 0`,
`Q.sinThetaFrobenius U ^ 2 ≤ (1 - ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2) /`
`⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2`. -/
theorem sq_sinThetaFrobenius_le_tan_sq_of_inner_ιMulti_ne_zero {k : ℕ} {q u : Fin k → E}
    (hq : Orthonormal ℝ q) (hu : Orthonormal ℝ u)
    (hne : ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ≠ 0) :
    (Submodule.span ℝ (Set.range q)).sinThetaFrobenius (Submodule.span ℝ (Set.range u)) ^ 2 ≤
      (1 - ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2) / ⟪ιMulti ℝ k q, ιMulti ℝ k u⟫ ^ 2 := by
  let Q := Submodule.span ℝ (Set.range q)
  let U := Submodule.span ℝ (Set.range u)
  let a : Fin k → ℝ := fun i ↦ TauCeti.cosPrincipalAngles hq hu i ^ 2
  have hPpos : 0 < ∏ i : Fin k, a i := by
    rw [← inner_ιMulti_sq_eq_prod_cosPrincipalAngles hq hu]; exact sq_pos_of_ne_zero hne
  have ha_pos : ∀ i : Fin k, 0 < a i := fun i ↦ by
    by_contra hle
    have h0 : a i = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    linarith [Finset.prod_eq_zero (Finset.mem_univ i) h0]
  have ha_le1 : ∀ i : Fin k, a i ≤ 1 := fun i ↦ TauCeti.sq_cosPrincipalAngles_le_one hq hu i
  have hcomm : Q.sinThetaFrobenius U = U.sinThetaFrobenius Q := Q.sinThetaFrobenius_comm U
    (by rw [finrank_span_eq_card hq.linearIndependent, finrank_span_eq_card hu.linearIndependent])
  have hfrob : Q.sinThetaFrobenius U ^ 2 = ∑ i : Fin k, (1 - a i) := by
    rw [hcomm, Q.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal U hq hu rfl rfl,
      TauCeti.sinThetaSq_def, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ i : Fin k, 1 - a i ≤ (a i)⁻¹ - 1 := fun i ↦ by
    have h1 : 0 ≤ 1 - a i := sub_nonneg.mpr (ha_le1 i)
    have h2 : (1 - a i) * a i ≤ (1 - a i) * 1 := mul_le_mul_of_nonneg_left (ha_le1 i) h1
    rw [mul_one] at h2
    exact ((le_div_iff₀ (ha_pos i)).mpr h2).trans_eq (by field_simp [(ha_pos i).ne'])
  have hbern := one_add_sum_le_prod_one_add Finset.univ (fun i : Fin k ↦ (a i)⁻¹ - 1) fun i _ ↦
    by linarith [one_le_inv₀ (ha_pos i) |>.mpr (ha_le1 i)]
  have hprod_inv : ∏ i : Fin k, (1 + ((a i)⁻¹ - 1)) = (∏ i : Fin k, a i)⁻¹ := by
    simp [Finset.prod_inv_distrib]
  rw [hprod_inv] at hbern
  have hsum_le : ∑ i : Fin k, (1 - a i) ≤ (∏ i : Fin k, a i)⁻¹ - 1 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by linarith)
  have hdiv_eq : (∏ i : Fin k, a i)⁻¹ - 1 = (1 - ∏ i : Fin k, a i) / ∏ i : Fin k, a i := by
    field_simp [hPpos.ne']
  rw [hfrob]
  exact hsum_le.trans_eq
    (by rw [hdiv_eq]; dsimp only [a]; rw [inner_ιMulti_sq_eq_prod_cosPrincipalAngles hq hu])

end Submodule

end PluckerGrassmann

/-! ### 6. Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 3)` (`k = 2`) -/

section Witness

namespace exteriorPower

open InnerProductSpace

private lemma witness_diag_apply (lam : Fin 3 → ℝ) (i : Fin 3) :
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal lam))
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      lam i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext j
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Matrix.diagonal_mulVec_single,
    PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, PiLp.single_apply]
  split_ifs with h <;> simp [h]

private lemma witness_D_inner (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    ⟪EuclideanSpace.basisFun (Fin 3) ℝ j,
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
          (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫ = M j i := by
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
    EuclideanSpace.inner_single_left]
  simp [Matrix.mulVec_single]

private lemma witness_inner_b_toLp (i : Fin 3) (v : Fin 3 → ℝ) :
    ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, WithLp.toLp 2 v⟫ = v i := by
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp

private lemma witness_inner_toLp (v w : Fin 3 → ℝ) :
    ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [mul_comm]

private lemma witness_lam_antitone : Antitone (![5, 3, 1] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num

private lemma witness_h4_of (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hk : 2 ≤ 3) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : ∀ i j : Fin 3, ⟪EuclideanSpace.basisFun (Fin 3) ℝ j,
      D (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫ = M j i)
    (hval : M 2 0 ^ 2 + M 2 1 ^ 2 = 61) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let ω₀ := b.topExteriorBlade (k := 2) hk
    ‖(Submodule.span ℝ {ω₀})ᗮ.starProjection (lieMapCLM 2 D ω₀)‖ ^ 2 = 61 := by
  intro b ω₀
  rw [norm_sq_starProjection_orthogonal_lieMap b hk D]
  have h1 : (Finset.univ : Finset {i : Fin 3 // i.1 < 2}) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have h2 : (Finset.univ : Finset {j : Fin 3 // 2 ≤ j.1}) = {⟨2, by decide⟩} := by decide
  rw [h1, h2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton]
  dsimp only [b]
  rw [hD 0 2, hD 1 2, hval]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`k = 2`) instantiating eigenbasis
diagonalization, the top-2 spectral gap `(μ₁ - Δ = 6)`, the sharp rank-one Loewner and power
collapse laws, and the orthogonal variance identity. -/
theorem witness_finThree_exteriorTwo :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let lam : Fin 3 → ℝ := ![5, 3, 1]
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal lam))
    let ω₀ := b.topExteriorBlade (k := 2) (by decide : 2 ≤ 3)
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else 2 * (i.1 : ℝ) + (j.1 : ℝ) + 1
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
    lieMapCLM 2 A ω₀ = (8 : ℝ) • ω₀ ∧
      (∀ ξ ∈ (Submodule.span ℝ {ω₀})ᗮ, ⟪ξ, lieMapCLM 2 A ξ⟫ ≤ 6 * ‖ξ‖ ^ 2) ∧
      (0 ≤ lieMapCLM 2 (rankOne ℝ x x) ∧
        lieMapCLM 2 (rankOne ℝ x x) ≤ (2 : ℝ) • 1 ∧
        lieMapCLM 2 (rankOne ℝ x x) ^ 2 = (2 : ℝ) • lieMapCLM 2 (rankOne ℝ x x)) ∧
      ‖(Submodule.span ℝ {ω₀})ᗮ.starProjection (lieMapCLM 2 D ω₀)‖ ^ 2 = 61 := by
  intro b lam A ω₀ x M D
  have hAb : ∀ i : Fin 3, A (b i) = lam i • b i := witness_diag_apply lam
  have h1 : lieMapCLM 2 A ω₀ = (8 : ℝ) • ω₀ := by
    have h := b.lieMapCLM_topExteriorBlade (k := 2) (by decide : 2 ≤ 3) hAb
    rw [b.topExteriorBlade_congr _ (by decide : 2 ≤ 3)] at h
    have hc : (∑ i : Fin 2, lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by decide)⟩) = 8 := by
      rw [Fin.sum_univ_two]; dsimp [lam]; norm_num
    change lieMapCLM 2 A ω₀ = (∑ i : Fin 2, lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by decide)⟩) • ω₀
      at h
    rw [h, hc]
  have h2 : ∀ ξ ∈ (Submodule.span ℝ {ω₀})ᗮ, ⟪ξ, lieMapCLM 2 A ξ⟫ ≤ 6 * ‖ξ‖ ^ 2 := by
    intro ξ hξ
    have hklt : 2 < 3 := by decide
    have hξ' : ξ ∈ (Submodule.span ℝ {b.topExteriorBlade hklt.le})ᗮ := by
      rwa [← b.topExteriorBlade_congr _ hklt.le]
    have h := b.inner_lieMapCLM_le_of_mem_orthogonal_topExteriorBlade hAb witness_lam_antitone
      (by decide) hklt hξ'
    have hc : (∑ i : Fin 2, lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hklt.le⟩) -
        (lam ⟨2 - 1, by decide⟩ - lam ⟨2, hklt⟩) = 6 := by
      rw [Fin.sum_univ_two]; dsimp [lam]; norm_num
    rwa [hc] at h
  have hxnorm : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; dsimp [x]; norm_num
  have h3 : 0 ≤ lieMapCLM 2 (rankOne ℝ x x) ∧
      lieMapCLM 2 (rankOne ℝ x x) ≤ (2 : ℝ) • 1 ∧
      lieMapCLM 2 (rankOne ℝ x x) ^ 2 = (2 : ℝ) • lieMapCLM 2 (rankOne ℝ x x) :=
    ⟨lieMapCLM_rankOne_nonneg 2 x,
      (lieMapCLM_rankOne_le 2 x).trans_eq (congrArg (· • 1) hxnorm),
      (lieMapCLM_rankOne_pow 2 1 x).trans
        (congrArg (· • lieMapCLM 2 (rankOne ℝ x x)) ((pow_one _).trans hxnorm))⟩
  have h4 : ‖(Submodule.span ℝ {ω₀})ᗮ.starProjection (lieMapCLM 2 D ω₀)‖ ^ 2 = 61 :=
    witness_h4_of D (by decide : 2 ≤ 3) M (witness_D_inner M) (by simp [M]; norm_num)
  exact ⟨h1, h2, h3, h4⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`k = 2`) instantiating the Plücker overlap
determinant, Frobenius sine, directed projection gap bound, and Plücker--tangent inequality. -/
theorem witness_finThree_pluckerTwo :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let q : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![b 0, b 1]
    let u : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![b 0, WithLp.toLp 2 ![0, (3 / 5 : ℝ), (4 / 5 : ℝ)]]
    ⟪ιMulti ℝ 2 q, ιMulti ℝ 2 u⟫ = (3 / 5 : ℝ) ∧
      (Submodule.span ℝ (Set.range q)).sinThetaFrobenius
          (Submodule.span ℝ (Set.range u)) ^ 2 = (16 / 25 : ℝ) ∧
      ‖(Submodule.span ℝ (Set.range u))ᗮ.starProjection ∘L
          (Submodule.span ℝ (Set.range q)).subtypeL‖ ^ 2 ≤
        1 - ⟪ιMulti ℝ 2 q, ιMulti ℝ 2 u⟫ ^ 2 ∧
      (Submodule.span ℝ (Set.range q)).sinThetaFrobenius
          (Submodule.span ℝ (Set.range u)) ^ 2 ≤
        (1 - ⟪ιMulti ℝ 2 q, ιMulti ℝ 2 u⟫ ^ 2) / ⟪ιMulti ℝ 2 q, ιMulti ℝ 2 u⟫ ^ 2 := by
  intro b q u
  have hb00 : ⟪b 0, b 0⟫ = 1 := by simp
  have hb01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hb10 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hb0u1 : ⟪b 0, u 1⟫ = 0 := by dsimp [u]; rw [witness_inner_b_toLp]; norm_num
  have hb1u1 : ⟪b 1, u 1⟫ = 3 / 5 := by dsimp [u]; rw [witness_inner_b_toLp]; norm_num
  have hq : Orthonormal ℝ q := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> dsimp [q] <;> simp [hb01, hb10]
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> dsimp [u]
    · exact hb00
    · exact hb0u1
    · rw [real_inner_comm]; exact hb0u1
    · rw [witness_inner_toLp]; norm_num
  have hqu : ⟪ιMulti ℝ 2 q, ιMulti ℝ 2 u⟫ = (3 / 5 : ℝ) := by
    rw [inner_ιMulti_eq_det_overlap, Matrix.det_fin_two]
    change ⟪q 0, u 0⟫ * ⟪q 1, u 1⟫ - ⟪q 0, u 1⟫ * ⟪q 1, u 0⟫ = 3 / 5
    dsimp [q]; change ⟪b 0, b 0⟫ * ⟪b 1, u 1⟫ - ⟪b 0, u 1⟫ * ⟪b 1, b 0⟫ = 3 / 5
    rw [hb00, hb1u1, hb0u1, hb10]; norm_num
  have hne : ⟪ιMulti ℝ 2 q, ιMulti ℝ 2 u⟫ ≠ 0 := by rw [hqu]; norm_num
  have hfrob : (Submodule.span ℝ (Set.range q)).sinThetaFrobenius
      (Submodule.span ℝ (Set.range u)) ^ 2 = (16 / 25 : ℝ) := by
    have hcomm := (Submodule.span ℝ (Set.range q)).sinThetaFrobenius_comm
      (Submodule.span ℝ (Set.range u)) (by
        rw [finrank_span_eq_card hq.linearIndependent, finrank_span_eq_card hu.linearIndependent])
    rw [hcomm, (Submodule.span ℝ (Set.range q)).sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal
      (Submodule.span ℝ (Set.range u)) hq hu rfl rfl,
      TauCeti.sinThetaSq_eq_card_sub_sum_norm_inner_sq, Fintype.card_fin]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs]
    dsimp [q]; change ↑2 - (|⟪b 0, b 0⟫| ^ 2 + |⟪b 1, b 0⟫| ^ 2 +
      (|⟪b 0, u 1⟫| ^ 2 + |⟪b 1, u 1⟫| ^ 2)) = (16 / 25 : ℝ)
    rw [hb00, hb10, hb0u1, hb1u1]; norm_num
  exact ⟨hqu, hfrob,
    Submodule.directedProjectionGap_sq_le_one_sub_inner_ιMulti_sq hq hu,
    Submodule.sq_sinThetaFrobenius_le_tan_sq_of_inner_ιMulti_ne_zero hq hu hne⟩

end exteriorPower

end Witness
