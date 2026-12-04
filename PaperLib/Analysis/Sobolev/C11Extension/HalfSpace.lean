module

public import PaperLib.Analysis.EllipticPDE.DirichletHaar
public import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ShiftedMollification
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Three-Term Hestenes $W^{2,2}$ Half-Space Extension in Arbitrary Dimension

This module generalizes the three-term Hestenes reflection operator and bounded $W^{2,2}$ extension
from the open upper half-space
`upperHalfSpace hn = {x : EuclideanSpace ℝ (Fin n) | 0 < x ⟨0, hn⟩}` to `ℝⁿ` for every `n ≥ 1`.

## Main declarations

* `SobolevExtension.hestenesReflect3`: three-term Hestenes reflection across `{x₀ = 0}` in `ℝⁿ`
  (`n ≥ 1`), with `SobolevExtension.hestenesReflect3_def`,
  `SobolevExtension.hestenesReflect3_of_nonneg`, `SobolevExtension.hestenesReflect3_add`,
  `SobolevExtension.hestenesReflect3_smul`, and `SobolevExtension.hestenesReflect3_coord_zero`.
* `SobolevExtension.exists_wkp2_halfSpace_extension_norm_le`: every $u \in W^{2,2}(\mathbb{R}^n_+)$
  vanishing almost everywhere outside a compact set $K$ extends to $w \in W^{2,2}(\mathbb{R}^n)$
  with $w|_{\mathbb{R}^n_+} = u$ and $\lVert w \rVert_{W^{2,2}(\mathbb{R}^n)} \le C \lVert u
  \rVert_{W^{2,2}(\mathbb{R}^n_+)}$ for a constant $C > 0$ depending only on $n$.
* `SobolevExtension.exists_wkp2_upperHalfSpace_extension_witness`: active nontrivial 2D witness
  exercising `SobolevExtension.exists_wkp2_halfSpace_extension_norm_le` on a compactly supported
  bump whose support meets the boundary hyperplane `{x₀ = 0}`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Distributions Topology

namespace SobolevExtension

/-! ### Three-term Hestenes reflection in `ℝⁿ` -/

section Reflection

/-- Continuous linear equivalence splitting off the `0`-th coordinate of `ℝⁿ` (`n ≥ 1`) into
`ℝ × ℝ^{n - 1}`. -/
private def splitProdEquiv {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n - 1)) :=
  (DirichletW2p.splitFirstEquiv hn).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1))))

private lemma splitProdEquiv_apply {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    splitProdEquiv hn x = WithLp.ofLp (DirichletW2p.splitFirstEquiv hn x) :=
  rfl

private lemma splitProdEquiv_fst {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    (splitProdEquiv hn x).1 = x ⟨0, hn⟩ :=
  DirichletW2p.splitFirstEquiv_fst hn x

private lemma splitProdEquiv_symm_apply {n : ℕ} (hn : 0 < n)
    (p : ℝ × EuclideanSpace ℝ (Fin (n - 1))) :
    (splitProdEquiv hn).symm p = (DirichletW2p.splitFirstEquiv hn).symm (WithLp.toLp 2 p) :=
  rfl

/-- Three-term Hestenes reflection across `{x₀ = 0}` in `ℝⁿ` (`n ≥ 1`), extending functions on
`{x₀ ≥ 0}` by weighted reflections at `-a_j x₀` (`a_j < 0`). -/
def hestenesReflect3 {n : ℕ} (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.HalfSpaceExtension.halfSpaceReflection 3
    (fun y ↦ f ((DirichletW2p.splitFirstEquiv hn).symm (WithLp.toLp 2 y)))
    (WithLp.ofLp (DirichletW2p.splitFirstEquiv hn x))

/-- Definitional unfolding of `SobolevExtension.hestenesReflect3`. -/
theorem hestenesReflect3_def {n : ℕ} (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hestenesReflect3 hn f x =
      TauCeti.HalfSpaceExtension.halfSpaceReflection 3
        (fun y ↦ f ((DirichletW2p.splitFirstEquiv hn).symm (WithLp.toLp 2 y)))
        (WithLp.ofLp (DirichletW2p.splitFirstEquiv hn x)) := by
  rfl

/-- On `{x₀ ≥ 0}`, three-term Hestenes reflection agrees with the input function. -/
@[simp, grind =]
theorem hestenesReflect3_of_nonneg {n : ℕ} (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 ≤ x ⟨0, hn⟩) :
    hestenesReflect3 hn f x = f x := by
  rw [hestenesReflect3_def]
  have hx0 : 0 ≤ (WithLp.ofLp (DirichletW2p.splitFirstEquiv hn x)).1 := by
    simpa [WithLp.ofLp_fst, DirichletW2p.splitFirstEquiv_fst] using hx
  rw [TauCeti.HalfSpaceExtension.halfSpaceReflection_of_nonneg 3 _ hx0]
  simp only [WithLp.toLp_ofLp, LinearIsometryEquiv.symm_apply_apply]

/-- Three-term Hestenes reflection is additive in the input function. -/
theorem hestenesReflect3_add {n : ℕ} (hn : 0 < n) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    hestenesReflect3 hn (f + g) = hestenesReflect3 hn f + hestenesReflect3 hn g := by
  ext x
  simp only [hestenesReflect3_def, Pi.add_apply]
  exact congrFun (TauCeti.HalfSpaceExtension.halfSpaceReflection_add 3
    (fun y ↦ f ((DirichletW2p.splitFirstEquiv hn).symm (WithLp.toLp 2 y)))
    (fun y ↦ g ((DirichletW2p.splitFirstEquiv hn).symm (WithLp.toLp 2 y))))
    (WithLp.ofLp (DirichletW2p.splitFirstEquiv hn x))

/-- Three-term Hestenes reflection commutes with real scalar multiplication. -/
theorem hestenesReflect3_smul {n : ℕ} (hn : 0 < n) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hestenesReflect3 hn (c • f) = c • hestenesReflect3 hn f := by
  ext x
  simp only [hestenesReflect3_def, Pi.smul_apply, smul_eq_mul]
  exact congrFun (TauCeti.HalfSpaceExtension.halfSpaceReflection_smul 3 c
    (fun y ↦ f ((DirichletW2p.splitFirstEquiv hn).symm (WithLp.toLp 2 y))))
    (WithLp.ofLp (DirichletW2p.splitFirstEquiv hn x))

/-- Three-term Hestenes reflection reproduces the `0`-th linear coordinate function on all of
`ℝⁿ`. -/
theorem hestenesReflect3_coord_zero {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    hestenesReflect3 hn (fun y ↦ y ⟨0, hn⟩) x = x ⟨0, hn⟩ := by
  by_cases hx0 : 0 ≤ x ⟨0, hn⟩
  · exact hestenesReflect3_of_nonneg hn (fun y ↦ y ⟨0, hn⟩) hx0
  · have hneg : (WithLp.ofLp (DirichletW2p.splitFirstEquiv hn x)).1 < 0 := by
      simpa [WithLp.ofLp_fst, DirichletW2p.splitFirstEquiv_fst] using not_le.mp hx0
    rw [hestenesReflect3_def, TauCeti.HalfSpaceExtension.halfSpaceReflection_of_neg 3 _ hneg]
    simp only [TauCeti.HalfSpaceExtension.timeScale_apply,
      DirichletW2p.splitFirstEquiv_symm_zero,
      WithLp.ofLp_fst, DirichletW2p.splitFirstEquiv_fst, smul_eq_mul]
    calc ∑ j : Fin 3, higherReflectionCoeff 3 j * (higherReflectionNode j * x ⟨0, hn⟩)
        = (∑ j : Fin 3, higherReflectionCoeff 3 j * higherReflectionNode j ^ 1) * x ⟨0, hn⟩ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_one, mul_assoc]
      _ = 1 * x ⟨0, hn⟩ := by
          rw [TauCeti.sum_higherReflectionCoeff_mul_pow (k := 3) (i := 1) (by omega)]
      _ = x ⟨0, hn⟩ := one_mul _

private def lowerHalfSpace {n : ℕ} (hn : 0 < n) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨{x : EuclideanSpace ℝ (Fin n) | x ⟨0, hn⟩ < 0},
    isOpen_lt (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous continuous_const⟩

private lemma mem_lowerHalfSpace {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (lowerHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) ↔ x ⟨0, hn⟩ < 0 :=
  Iff.rfl

/-- Scaling the `0`-th coordinate of `ℝⁿ` (`n ≥ 1`) by a nonzero scalar `a`. -/
private def scaleZeroCLE {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (splitProdEquiv hn).trans
    ({ toFun := fun p ↦ (a * p.1, p.2)
       invFun := fun p ↦ (a⁻¹ * p.1, p.2)
       left_inv := fun p ↦ by ext <;> simp [ha]
       right_inv := fun p ↦ by ext <;> simp [ha]
       map_add' := fun p q ↦ by ext <;> simp [mul_add]
       map_smul' := fun c p ↦ by ext <;> simp [mul_left_comm]
       continuous_toFun := (continuous_const.mul continuous_fst).prodMk continuous_snd
       continuous_invFun := (continuous_const.mul continuous_fst).prodMk continuous_snd } :
      (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    |>.trans (splitProdEquiv hn).symm

private lemma splitProdEquiv_scaleZeroCLE {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    splitProdEquiv hn (scaleZeroCLE hn a ha x) =
      TauCeti.HalfSpaceExtension.timeScale a (splitProdEquiv hn x) := by
  ext <;> simp [scaleZeroCLE]

private lemma scaleZeroCLE_coord_zero {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaleZeroCLE hn a ha x ⟨0, hn⟩ = a * x ⟨0, hn⟩ := by
  have h1 := congrArg Prod.fst (splitProdEquiv_scaleZeroCLE hn a ha x)
  simpa [splitProdEquiv_fst] using h1

private lemma volume_hyperplane_zero_eq_zero {n : ℕ} (hn : 0 < n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {x | x ⟨0, hn⟩ = 0} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ∈ S := by
      rw [htop]; trivial
    simp [S] at hmem
  have hset : {x : EuclideanSpace ℝ (Fin n) | x ⟨0, hn⟩ = 0} = (S : Set _) := by
    ext x; simp [S]
  rw [hset]
  exact Measure.addHaar_submodule volume S hne

end Reflection

/-! ### Bounded `W^{2,2}` extension from `upperHalfSpace` to `ℝⁿ` -/

section HalfSpaceExtension

private lemma exists_hestenesReflect3_wkp_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2,
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] hestenesReflect3 hn φ ∧
        ‖w‖ ≤ C * ‖Wkp.restrictL (le_top : DirichletW2p.upperHalfSpace hn ≤ ⊤) 2
          (Wkp.ofTestFunctionₗ (mu := (volume : Measure _)) (p := 2) 2 φ)‖ := by
  let H := DirichletW2p.upperHalfSpace hn
  let L := lowerHalfSpace hn
  let S : Fin 3 → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun j ↦ scaleZeroCLE hn (higherReflectionNode j) (higherReflectionNode_neg j).ne
  have hSmaps : ∀ j : Fin 3, MapsTo (S j) (L : Set _) (H : Set _) := fun j x hx ↦ by
    change S j x ∈ (DirichletW2p.upperHalfSpace hn : Set _)
    rw [DirichletW2p.mem_upperHalfSpace, scaleZeroCLE_coord_zero]
    exact mul_pos_of_neg_of_neg (higherReflectionNode_neg j) ((mem_lowerHalfSpace hn x).1 hx)
  have hdet_pos : ∀ j : Fin 3, 0 < |(S j).toContinuousLinearMap.det| := fun j ↦
    abs_pos.2 (LinearEquiv.isUnit_det' (S j).toLinearEquiv).ne_zero
  have hmap : ∀ j : Fin 3,
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (L : Set _)).map (S j) ≤
        (ENNReal.ofReal |(S j).toContinuousLinearMap.det|)⁻¹ •
          (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (H : Set _) := fun j ↦
    map_restrict_le_smul_restrict_of_differentiableOn volume L.isOpen
      (S j).differentiable.differentiableOn (S j).injective.injOn (hSmaps j) (hdet_pos j)
      fun x _ ↦ by rw [(S j).fderiv]
  let cJ : Fin 3 → ℝ := fun j ↦
    |higherReflectionCoeff 3 j| * (1 + ‖(S j).toContinuousLinearMap‖) ^ 2 *
      ((ENNReal.ofReal |(S j).toContinuousLinearMap.det|)⁻¹ ^
        ((1 : ℝ≥0∞) / 2).toReal).toReal
  let K0 : ℝ := 1 + ∑ j : Fin 3, cJ j
  have hK0_pos : 0 < K0 := by
    have hsum : 0 ≤ ∑ j : Fin 3, cJ j := Finset.sum_nonneg fun j _ ↦ by
      dsimp only [cJ]; positivity
    linarith
  refine ⟨3 * K0, by positivity, fun φ ↦ ?_⟩
  have hφ_cd : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff
  have href_cd : ContDiff ℝ 2 (hestenesReflect3 hn φ) := by
    have hcomp : ContDiffOn ℝ 2
        (fun y : ℝ × EuclideanSpace ℝ (Fin (n - 1)) ↦
          (φ : EuclideanSpace ℝ (Fin n) → ℝ) ((splitProdEquiv hn).symm y))
        (TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin (n - 1)))) :=
      ((hφ_cd.of_le (by simp)).comp (splitProdEquiv hn).symm.contDiff).contDiffOn
    have hfull := (TauCeti.HalfSpaceExtension.contDiff_halfSpaceReflection
      (n := 2) (K := 3) (by omega) _ hcomp).comp (splitProdEquiv hn).contDiff
    have heq : hestenesReflect3 hn (φ : EuclideanSpace ℝ (Fin n) → ℝ) =
        (TauCeti.HalfSpaceExtension.halfSpaceReflection 3
          fun y ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) ((splitProdEquiv hn).symm y)) ∘
          ⇑(splitProdEquiv hn) := by
      ext x; rw [hestenesReflect3_def]; rfl
    rw [heq]
    exact hfull
  let uH : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) H 2 2 :=
    Wkp.restrictL (le_top : H ≤ ⊤) 2
      (Wkp.ofTestFunctionₗ (mu := (volume : Measure _)) (p := 2) 2 φ)
  have huH_val : (Wkp.value 2 uH : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (H : Set _)]
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (le_top : H ≤ ⊤) 2 φ
  have hφ_mem : ∀ m ≤ 2,
      MemLp (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
        (volume.restrict (H : Set _)) :=
    Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 uH (hφ_cd.of_le (by simp)).contDiffOn huH_val
  have hφ_lp : ∀ m ≤ 2,
      lpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2 (volume.restrict (H : Set _))
        ≤ ‖uH‖ :=
    Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 uH (hφ_cd.of_le (by simp)).contDiffOn huH_val
  have hderiv_bound : ∀ m ≤ 2,
      MemLp (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2 (volume : Measure _) ∧
      lpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2 (volume : Measure _) ≤ K0 * ‖uH‖ := by
    intro m hm
    have heq_up : iteratedFDeriv ℝ m (hestenesReflect3 hn φ) =ᵐ[volume.restrict (H : Set _)]
        iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with x hx
      have hev : hestenesReflect3 hn φ =ᶠ[𝓝 x] (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
        filter_upwards [H.isOpen.mem_nhds hx] with y hy
        exact hestenesReflect3_of_nonneg hn φ
          (le_of_lt ((DirichletW2p.mem_upperHalfSpace hn y).1 hy))
      exact (hev.iteratedFDeriv ℝ m).self_of_nhds
    have hnorm_up : eLpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2
          (volume.restrict (H : Set _)) =
        eLpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume.restrict (H : Set _)) :=
      eLpNorm_congr_ae heq_up
    have heq_low : ∀ x ∈ (L : Set _),
        iteratedFDeriv ℝ m (hestenesReflect3 hn φ) x =
          ∑ j : Fin 3, higherReflectionCoeff 3 j •
            (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ) (S j x)).compContinuousLinearMap
              (fun _ ↦ (S j).toContinuousLinearMap) := fun x hx ↦ by
      have hev : hestenesReflect3 hn φ =ᶠ[𝓝 x]
          fun y ↦ ∑ j : Fin 3, higherReflectionCoeff 3 j •
            (φ : EuclideanSpace ℝ (Fin n) → ℝ) (S j y) := by
        filter_upwards [L.isOpen.mem_nhds hx] with y hy
        have hy0 : (WithLp.ofLp (DirichletW2p.splitFirstEquiv hn y)).1 < 0 := by
          simpa [WithLp.ofLp_fst, DirichletW2p.splitFirstEquiv_fst] using
            (mem_lowerHalfSpace hn y).1 hy
        rw [hestenesReflect3_def, TauCeti.HalfSpaceExtension.halfSpaceReflection_of_neg 3 _ hy0]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hSj : (DirichletW2p.splitFirstEquiv hn).symm (WithLp.toLp 2
            (TauCeti.HalfSpaceExtension.timeScale (higherReflectionNode j)
              (WithLp.ofLp (DirichletW2p.splitFirstEquiv hn y)))) = S j y := by
          rw [← splitProdEquiv_symm_apply hn, ← splitProdEquiv_apply hn,
            ← splitProdEquiv_scaleZeroCLE hn, (splitProdEquiv hn).symm_apply_apply]
        rw [hSj]
      rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
      have hsum_cd : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          ContDiffAt ℝ m (fun y ↦ higherReflectionCoeff 3 j •
            (φ : EuclideanSpace ℝ (Fin n) → ℝ) (S j y)) x :=
        fun j _ ↦ ((hφ_cd.of_le (by simp)).comp (S j).contDiff).const_smul _ |>.contDiffAt
      rw [iteratedFDeriv_fun_sum_apply hsum_cd]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change iteratedFDeriv ℝ m (higherReflectionCoeff 3 j •
        ((φ : EuclideanSpace ℝ (Fin n) → ℝ) ∘ S j)) x = _
      rw [iteratedFDeriv_const_smul_apply
        (((hφ_cd.of_le (by simp)).comp (S j).contDiff).contDiffAt)]
      congr 1
      exact (S j).toContinuousLinearMap.iteratedFDeriv_comp_right hφ_cd x (by simp)
    let term : Fin 3 → EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) [×m]→L[ℝ] ℝ) := fun j x ↦
      higherReflectionCoeff 3 j •
        (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ) (S j x)).compContinuousLinearMap
          (fun _ ↦ (S j).toContinuousLinearMap)
    have hterm_meas : ∀ j : Fin 3,
        AEStronglyMeasurable (term j) (volume.restrict (L : Set _)) := fun j ↦ by
      have h1 : Continuous (fun x ↦
          iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ) (S j x)) :=
        (hφ_cd.continuous_iteratedFDeriv (by simp)).comp (S j).continuous
      have h2 : Continuous (term j) := Continuous.const_smul
        ((ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin m ↦ (S j).toContinuousLinearMap)).continuous.comp h1)
        (higherReflectionCoeff 3 j)
      exact h2.aestronglyMeasurable
    have hterm_le : ∀ j : Fin 3,
        eLpNorm (term j) 2 (volume.restrict (L : Set _)) ≤
          ENNReal.ofReal (cJ j) *
            eLpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
              (volume.restrict (H : Set _)) := fun j ↦ by
      have hpt : ∀ x, ‖term j x‖ ≤
          (|higherReflectionCoeff 3 j| *
            (1 + ‖(S j).toContinuousLinearMap‖) ^ 2) *
            ‖iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ) (S j x)‖ := fun x ↦ by
        dsimp only [term]
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hbase : ‖(S j).toContinuousLinearMap‖ ≤
            1 + ‖(S j).toContinuousLinearMap‖ := by linarith
        calc ‖(S j).toContinuousLinearMap‖ ^ m
            ≤ (1 + ‖(S j).toContinuousLinearMap‖) ^ m :=
              pow_le_pow_left₀ (norm_nonneg _) hbase m
          _ ≤ (1 + ‖(S j).toContinuousLinearMap‖) ^ 2 :=
              pow_le_pow_right₀ (by linarith [norm_nonneg (S j).toContinuousLinearMap])
                hm
      have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hterm_meas j) (Eventually.of_forall hpt) 2
      have h2 := eLpNorm_comp_le_of_map_le_smul
        (g := iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ))
        (S j).continuous.aemeasurable (hmap j) 2
      have hstep : eLpNorm (term j) 2 (volume.restrict (L : Set _)) ≤
          ENNReal.ofReal (|higherReflectionCoeff 3 j| *
            (1 + ‖(S j).toContinuousLinearMap‖) ^ 2) *
          ((ENNReal.ofReal |(S j).toContinuousLinearMap.det|)⁻¹ ^
              ((1 : ℝ≥0∞) / 2).toReal *
            eLpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
              (volume.restrict (H : Set _))) :=
        h1.trans (by gcongr; exact h2)
      refine hstep.trans ?_
      rw [← mul_assoc]
      have hfin : (ENNReal.ofReal |(S j).toContinuousLinearMap.det|)⁻¹ ^
          ((1 : ℝ≥0∞) / 2).toReal ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (hdet_pos j)).ne')
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
    have hnorm_low : eLpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2
          (volume.restrict (L : Set _)) ≤
        (∑ j : Fin 3, ENNReal.ofReal (cJ j)) *
          eLpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
            (volume.restrict (H : Set _)) := by
      have hcongr : eLpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2
            (volume.restrict (L : Set _)) =
          eLpNorm ((term 0 + term 1) + term 2) 2 (volume.restrict (L : Set _)) := by
        refine eLpNorm_congr_ae ((ae_restrict_mem L.isOpen.measurableSet).mono ?_)
        intro x hx
        rw [heq_low x hx, Fin.sum_univ_three]
        rfl
      rw [hcongr]
      have htri1 := eLpNorm_add_le (f := term 0 + term 1) (g := term 2)
        (μ := volume.restrict (L : Set _)) one_le_two
      have htri2 := eLpNorm_add_le (f := term 0) (g := term 1)
        (μ := volume.restrict (L : Set _)) one_le_two
      have hsum_le : eLpNorm ((term 0 + term 1) + term 2) 2 (volume.restrict (L : Set _)) ≤
          eLpNorm (term 0) 2 (volume.restrict (L : Set _)) +
          eLpNorm (term 1) 2 (volume.restrict (L : Set _)) +
          eLpNorm (term 2) 2 (volume.restrict (L : Set _)) :=
        htri1.trans (add_le_add htri2 le_rfl)
      refine hsum_le.trans ?_
      rw [Fin.sum_univ_three, add_mul, add_mul]
      exact add_le_add (add_le_add (hterm_le 0) (hterm_le 1)) (hterm_le 2)
    have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((H : Set _) ∪ (L : Set _)) = volume := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      have hcompl : {x : EuclideanSpace ℝ (Fin n) | x ∉ ((H : Set _) ∪ (L : Set _))} =
          {x : EuclideanSpace ℝ (Fin n) | x ⟨0, hn⟩ = 0} := by
        ext x
        dsimp only [H, L]
        constructor
        · intro hx
          have h1 : ¬ 0 < x ⟨0, hn⟩ :=
            fun h ↦ hx (Or.inl ((DirichletW2p.mem_upperHalfSpace hn x).2 h))
          have h2 : ¬ x ⟨0, hn⟩ < 0 :=
            fun h ↦ hx (Or.inr ((mem_lowerHalfSpace hn x).2 h))
          exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        · rintro (hx : x ⟨0, hn⟩ = 0) (h | h)
          · exact lt_irrefl 0 (hx ▸ (DirichletW2p.mem_upperHalfSpace hn x).1 h)
          · exact lt_irrefl 0 (hx ▸ (mem_lowerHalfSpace hn x).1 h)
      rw [hcompl]
      exact volume_hyperplane_zero_eq_zero hn
    have htotal : eLpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2 (volume : Measure _) ≤
        ENNReal.ofReal K0 *
          eLpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
            (volume.restrict (H : Set _)) := by
      calc eLpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2 (volume : Measure _)
          = eLpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2
              ((volume : Measure _).restrict ((H : Set _) ∪ (L : Set _))) := by rw [hvol_eq]
        _ ≤ eLpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2
              (volume.restrict (H : Set _) + volume.restrict (L : Set _)) :=
              eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)
        _ ≤ eLpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2
              (volume.restrict (H : Set _)) +
              eLpNorm (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2
                (volume.restrict (L : Set _)) :=
              eLpNorm_add_measure_le _ one_le_two
        _ ≤ 1 * eLpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
              (volume.restrict (H : Set _)) +
              (∑ j : Fin 3, ENNReal.ofReal (cJ j)) *
                eLpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
                  (volume.restrict (H : Set _)) := by
              rw [hnorm_up, one_mul]
              exact add_le_add le_rfl hnorm_low
        _ = ENNReal.ofReal K0 *
              eLpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
                (volume.restrict (H : Set _)) := by
              rw [← add_mul]
              congr 1
              rw [show K0 = 1 + ∑ j : Fin 3, cJ j from rfl,
                ENNReal.ofReal_add zero_le_one
                  (Finset.sum_nonneg fun j _ ↦ by dsimp [cJ]; positivity),
                ENNReal.ofReal_one,
                ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by dsimp [cJ]; positivity]
    have hmem_ref : MemLp (iteratedFDeriv ℝ m (hestenesReflect3 hn φ)) 2 (volume : Measure _) :=
      lt_of_le_of_lt htotal
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ_mem m hm).eLpNorm_lt_top)
    refine ⟨hmem_ref, ?_⟩
    rw [lpNorm]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hφ_mem m hm).eLpNorm_ne_top) htotal).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0_pos.le]
    exact mul_le_mul_of_nonneg_left (hφ_lp m hm) hK0_pos.le
  have htop_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) = volume := by simp
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := (volume : Measure _))
    (Omega := ⊤) (p := 2) 2 href_cd.contDiffOn fun i hi ↦ by
      rw [htop_vol]; exact (hderiv_bound i hi).1
  refine ⟨w, by simpa [htop_vol] using hw, ?_⟩
  have hnorm_w := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 w href_cd.contDiffOn hw
  rw [htop_vol] at hnorm_w
  have hsum_le : ∑ i ∈ Finset.range 3,
      lpNorm (iteratedFDeriv ℝ i (hestenesReflect3 hn φ)) 2 (volume : Measure _) ≤
      ∑ _i ∈ Finset.range 3, K0 * ‖uH‖ :=
    Finset.sum_le_sum fun i hi ↦
      (hderiv_bound i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2
  refine hnorm_w.trans (hsum_le.trans ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  change 3 * (K0 * ‖uH‖) ≤ 3 * K0 * ‖uH‖
  rw [mul_assoc]

/-- **Bounded three-term Hestenes $W^{2,2}$ extension from the upper half-space to $\mathbb{R}^n$**
for any dimension `n ≥ 1`: every $u \in W^{2,2}(\mathbb{R}^n_+)$ vanishing almost everywhere outside
a compact set $K$ extends to $w \in W^{2,2}(\mathbb{R}^n)$ with $w|_{\mathbb{R}^n_+} = u$ and
$\lVert w \rVert_{W^{2,2}(\mathbb{R}^n)} \le C \lVert u \rVert_{W^{2,2}(\mathbb{R}^n_+)}$ for a
constant $C > 0$ independent of $K$ and $u$. -/
theorem exists_wkp2_halfSpace_extension_norm_le {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set (EuclideanSpace ℝ (Fin n))}, IsCompact K →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (DirichletW2p.upperHalfSpace hn) 2 2,
        (∀ᵐ x ∂(volume : Measure _).restrict (DirichletW2p.upperHalfSpace hn : Set _),
          x ∉ K → Wkp.value 2 u x = 0) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
            (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 2,
          Wkp.restrictL le_top 2 w = u ∧ ‖w‖ ≤ C * ‖u‖ := by
  let H := DirichletW2p.upperHalfSpace hn
  obtain ⟨C, hC_pos, hext⟩ := exists_hestenesReflect3_wkp_bound hn
  refine ⟨C, hC_pos, fun {K} hK u hu ↦ ?_⟩
  let bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun k ↦
    { rIn := 1 / (2 * ((k : ℝ) + 1))
      rOut := 1 / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hk]
        linarith }
  let shift : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    (2 / ((k : ℝ) + 1)) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have hphi_tend : Tendsto (fun k : ℕ ↦ (bump k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hshift_tend : Tendsto shift atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa only [mul_one_div, mul_zero] using h0
    simpa [shift] using h1.smul_const (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))
  have hball : ∀ k : ℕ, ∀ x ∈ (H : Set (EuclideanSpace ℝ (Fin n))),
      closedBall (x + shift k) (bump k).rOut ⊆ (H : Set _) ∨
      Disjoint (closedBall (x + shift k) (bump k).rOut) K := fun k x hx ↦ by
    left
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have hcoord_le : |(y - (x + shift k)) ⟨0, hn⟩| ≤ ‖y - (x + shift k)‖ := by
      simpa using PiLp.norm_apply_le (y - (x + shift k)) ⟨0, hn⟩
    have hdiff : (y - (x + shift k)) ⟨0, hn⟩ = y ⟨0, hn⟩ - (x ⟨0, hn⟩ + 2 / ((k : ℝ) + 1)) := by
      simp [shift]
    rw [hdiff] at hcoord_le
    have hle : -(1 / ((k : ℝ) + 1)) ≤ y ⟨0, hn⟩ - (x ⟨0, hn⟩ + 2 / ((k : ℝ) + 1)) :=
      (abs_le.mp (hcoord_le.trans hy)).1
    have hxpos : 0 < x ⟨0, hn⟩ := (DirichletW2p.mem_upperHalfSpace hn x).1 hx
    have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : (2 : ℝ) / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
    change y ∈ (DirichletW2p.upperHalfSpace hn : Set _)
    rw [DirichletW2p.mem_upperHalfSpace]
    linarith
  have hmem := Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift (by simp)
    hK hphi_tend hshift_tend hball 2 u hu
  rw [mem_closure_iff_seq_limit] at hmem
  obtain ⟨v, hv_range, hv_tend⟩ := hmem
  choose φ hφ using hv_range
  choose W hW_val hW_norm using fun k ↦ hext (φ k)
  have hW_res : ∀ k, Wkp.restrictL (le_top : H ≤ ⊤) 2 (W k) = v k := fun k ↦ by
    rw [← hφ k]
    refine Wkp.ext 2 (Lp.ext ?_)
    have htop_ae : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
        (∀ᵐ x ∂volume, P x) → ∀ᵐ x ∂volume.restrict H, P x :=
      fun h ↦ ae_restrict_of_ae h
    filter_upwards [Wkp.value_restrictL_ae (le_top : H ≤ ⊤) 2 (W k),
      htop_ae (hW_val k),
      Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (le_top : H ≤ ⊤) 2 (φ k),
      ae_restrict_mem H.isOpen.measurableSet] with x h1 h2 h3 hx
    rw [h1, h2, h3]
    exact hestenesReflect3_of_nonneg hn (φ k)
      (le_of_lt ((DirichletW2p.mem_upperHalfSpace hn x).1 hx))
  have hW_diff : ∀ k m, ‖W k - W m‖ ≤ C * ‖v k - v m‖ := fun k m ↦ by
    obtain ⟨Wdiff, hWdiff_val, hWdiff_norm⟩ := hext (φ k - φ m)
    have hEq : W k - W m = Wdiff := by
      refine Wkp.ext 2 (Lp.ext ?_)
      have hsub_ae : (Wkp.value 2 (W k - W m) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
          fun x ↦ Wkp.value 2 (W k) x - Wkp.value 2 (W m) x := by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
        exact Lp.coeFn_sub (Wkp.value 2 (W k)) (Wkp.value 2 (W m))
      have hae_top : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
          (∀ᵐ x ∂volume, P x) →
            ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _), P x :=
        fun h ↦ by simpa using h
      filter_upwards [hsub_ae, hae_top (hW_val k), hae_top (hW_val m),
        hae_top hWdiff_val] with x hsub h1 h2 h3
      rw [hsub, h1, h2, h3]
      have hsubfun : ((φ k - φ m : 𝓓((⊤ : Opens _), ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) =
          (φ k : EuclideanSpace ℝ (Fin n) → ℝ) +
            (-1 : ℝ) • (φ m : EuclideanSpace ℝ (Fin n) → ℝ) := by
        ext y; simp [sub_eq_add_neg]
      rw [hsubfun, hestenesReflect3_add, hestenesReflect3_smul]
      simp [sub_eq_add_neg]
    rw [hEq, ← hφ k, ← hφ m]
    simpa only [map_sub] using hWdiff_norm
  have hW_cauchy : CauchySeq W := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv_tend.cauchySeq (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have h2 : ‖v k - v m‖ < ε / C := by simpa [dist_eq_norm] using hN k hk m hm
    calc ‖W k - W m‖ ≤ C * ‖v k - v m‖ := hW_diff k m
      _ < C * (ε / C) := mul_lt_mul_of_pos_left h2 hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hW_cauchy
  refine ⟨w, ?_, ?_⟩
  · have hres_tend := ((Wkp.restrictL (le_top : H ≤ ⊤) 2).continuous.tendsto w).comp hw_tend
    have hres_eq : (fun k ↦ Wkp.restrictL (le_top : H ≤ ⊤) 2 (W k)) = v := funext hW_res
    rw [Function.comp_def, hres_eq] at hres_tend
    exact tendsto_nhds_unique hres_tend hv_tend
  · refine le_of_tendsto_of_tendsto ((continuous_norm.tendsto w).comp hw_tend)
      (tendsto_const_nhds.mul ((continuous_norm.tendsto u).comp hv_tend))
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← hφ k]
    exact hW_norm k

end HalfSpaceExtension

/-! ### Active 2D positive witness -/

section Witness

/-- **Active nontrivial 2D half-space extension witness.**
Restricting a smooth compactly supported bump centered at the origin (whose support meets the
boundary `{x₀ = 0}`) to `upperHalfSpace` produces a nonzero $u \in W^{2,2}(\mathbb{R}^2_+)$
admitting a bounded global extension $w \in W^{2,2}(\mathbb{R}^2)$ with $w|_{\mathbb{R}^2_+} = u$,
$0 < \lVert u \rVert \le \lVert w \rVert \le C \lVert u \rVert$. -/
theorem exists_wkp2_upperHalfSpace_extension_witness :
    let hn : 0 < 2 := by norm_num
    let H := DirichletW2p.upperHalfSpace hn
    ∃ (C : ℝ) (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) H 2 2)
      (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2 2),
      0 < C ∧ 0 < ‖u‖ ∧ Wkp.restrictL le_top 2 w = u ∧ ‖w‖ ≤ C * ‖u‖ ∧ 0 < ‖w‖ := by
  intro hn H
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨β, β.contDiff, β.hasCompactSupport, subset_univ _⟩
  let u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) H 2 2 :=
    Wkp.restrictL le_top 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)
  have hu_ae : (Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (H : Set _)]
      (β : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (le_top : H ≤ ⊤) 2 φ
  have hu_zero : ∀ᵐ x ∂volume.restrict (H : Set _),
      x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → Wkp.value 2 u x = 0 := by
    filter_upwards [hu_ae] with x hx hnot
    rw [hx]
    rw [mem_closedBall, dist_zero_right] at hnot
    refine β.zero_of_le_dist ?_
    simpa [β] using (not_le.mp hnot).le
  have hu_pos : 0 < ‖u‖ := by
    by_contra hle
    have h0 : u = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    have hval0 : Wkp.value 2 u = 0 := by
      rw [← Wkp.valueL_apply, h0, map_zero]
    have hβ0 : ∀ᵐ x ∂volume.restrict (H : Set _), β x = 0 := by
      filter_upwards [hu_ae, show (Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          volume.restrict (H : Set _)] 0 from hval0 ▸ Lp.coeFn_zero _ _ _] with x h1 h2
      exact h1.symm.trans h2
    let W : Set (EuclideanSpace ℝ (Fin 2)) := (H : Set _) ∩ ball 0 (1 / 2)
    have hW_open : IsOpen W := H.isOpen.inter isOpen_ball
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • EuclideanSpace.single 0 1
    have hx₀W : x₀ ∈ W := by
      refine ⟨?_, ?_⟩
      · rw [DirichletW2p.mem_upperHalfSpace]; simp [x₀]
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
          PiLp.norm_single, norm_one, mul_one]
        norm_num
    have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x₀, hx₀W⟩
    have hnull : volume.restrict (H : Set _) W = 0 :=
      measure_mono_null (fun x hx ↦ by
        have h1 : β x = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hx.2)
        simp only [mem_ofPred_eq, h1, one_ne_zero, not_false_eq_true]) (ae_iff.mp hβ0)
    rw [Measure.restrict_apply hW_open.measurableSet, inter_eq_left.mpr inter_subset_left] at hnull
    exact hW_pos.ne' hnull
  obtain ⟨C, hC_pos, hext⟩ := exists_wkp2_halfSpace_extension_norm_le hn
  obtain ⟨w, hw_res, hw_norm⟩ := hext (isCompact_closedBall 0 1) u hu_zero
  have hw_pos : 0 < ‖w‖ := by
    have hle : ‖u‖ ≤ ‖w‖ := by
      rw [← hw_res]
      exact Wkp.norm_restrictL_le le_top 2 w
    exact hu_pos.trans_le hle
  exact ⟨C, u, w, hC_pos, hu_pos, hw_res, hw_norm, hw_pos⟩

end Witness

end SobolevExtension
