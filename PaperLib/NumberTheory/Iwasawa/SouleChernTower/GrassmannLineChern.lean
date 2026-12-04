/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cohomology.EvenRing
public import PaperLib.AlgebraicTopology.Cohomology.ProjectiveSpaceRing
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch
public import TauCeti.Topology.Grassmannian.Tautological
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Topology.Grassmannian.Plucker
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.Topology.VectorBundle.Thom.Bijective

/-!
# Grassmannian Bundle Operations, First Chern Class, and Segre Tensor Additivity

Constructs continuous Grassmannian operations (`orthoComplement`, `extPowerGrassmann`,
`tensorGrassmann`) via the star-projection closed embedding and the Cauchy–Binet formula,
transports `TauCeti.complexEulerClass` to integral singular cohomology `H²(-; ℤ)`, and proves
`firstChernLine` unit-multiple comparison on `ℂPⁿ` and Segre tensor additivity
`c₁(L₁ ⊗ L₂) = c₁(L₁) + c₁(L₂)` under standard Lean axioms.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §3.1.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies **76**,
  Princeton University Press, 1974, §5 and §14.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Matrix Module MonoidalCategory
open CartesianMonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch
open scoped BigOperators DirectSum Matrix

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern

/-- Universe-0 `ULift ℤ` coefficient object in `ModuleCat.{0} ℤ`. -/
abbrev uliftIntMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Canonical monoidal unit `𝟙_ (ModuleCat.{0} ℤ)` used across singular cup-product modules. -/
abbrev intUnitMod : ModuleCat.{0} ℤ := 𝟙_ (ModuleCat.{0} ℤ)
local notation "mZ" => intUnitMod
local notation "mUZ" => uliftIntMod
attribute [local instance high] ModuleCat.instLinear
section GrassmannOps
/-- The orthogonal projection map `V ↦ V.toEuclidean.starProjection` on `finiteGrassmannian ℂ r N`
is a closed embedding (`\label{thm:sct-ccc-ops}`). -/
theorem isClosedEmbedding_starProjection_toEuclidean (r N : ℕ) :
    IsClosedEmbedding
      (fun V : finiteGrassmannian ℂ r N ↦ V.toEuclidean.starProjection) :=
  (finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ) (r := r) (N := N))
    |>.isClosedEmbedding fun V W h ↦ finiteGrassmannian.toEuclidean_injective <| by
      dsimp only at h
      rw [← Submodule.range_starProjection V.toEuclidean,
        ← Submodule.range_starProjection W.toEuclidean, h]
/-- Explicit orthogonal complement of an `r`-plane in `ℂ^N` (`\label{thm:sct-ccc-ops}`). -/
def orthoComplement {r N : ℕ} (V : finiteGrassmannian ℂ r N) :
    finiteGrassmannian ℂ (N - r) N :=
  ⟨V.toEuclideanᗮ.map (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap, by
    rw [LinearEquiv.finrank_map_eq, finrank_orthogonal_toEuclidean]⟩
/-- The Euclidean subspace of `orthoComplement V` is `V.toEuclideanᗮ`
(`\label{thm:sct-ccc-ops}`). -/
@[simp] theorem toEuclidean_orthoComplement {r N : ℕ} (V : finiteGrassmannian ℂ r N) :
    (orthoComplement V).toEuclidean = V.toEuclideanᗮ := by
  ext x; simp only [finiteGrassmannian.mem_toEuclidean, orthoComplement, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ (WithLp.ofLp_injective 2 hxy) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
/-- Continuity of `orthoComplement` (`\label{thm:sct-ccc-ops}`). -/
@[fun_prop] theorem continuous_orthoComplement (r N : ℕ) :
    Continuous (orthoComplement (r := r) (N := N)) := by
  refine (isClosedEmbedding_starProjection_toEuclidean (N - r) N).continuous_iff.mpr ?_
  refine (finiteGrassmannian.continuous_one_sub_starProjection_toEuclidean (𝕜 := ℂ) (r := r)
    (N := N)).congr fun V ↦ ?_
  change 1 - V.toEuclidean.starProjection = (orthoComplement V).toEuclidean.starProjection
  rw [toEuclidean_orthoComplement, Submodule.starProjection_orthogonal']

/-- Orthogonal projection of the image `T(L)` of a 1-dimensional subspace `L` under a continuous
linear map `T` that is injective on `L`, expressed as a continuous formula in `Q = T ∘ P_L`. -/
private lemma starProjection_map_line_eq {M K : ℕ}
    (T : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin K))
    (L : Submodule ℂ (EuclideanSpace ℂ (Fin M))) (hL : finrank ℂ L = 1)
    (hT : ∀ v ∈ L, T v = 0 → v = 0) :
    let Q : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin K) := T.comp L.starProjection
    let d : ℝ := ∑ i : Fin M, ‖Q (EuclideanSpace.single i (1 : ℂ))‖ ^ 2
    0 < d ∧
      (L.map T.toLinearMap).starProjection =
        ((d⁻¹ : ℝ) : ℂ) • ∑ i : Fin M,
          ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ (Fin K))
            (EuclideanSpace ℂ (Fin K))
            (innerSL ℂ (Q (EuclideanSpace.single i (1 : ℂ))))
            (Q (EuclideanSpace.single i (1 : ℂ))) := by
  intro Q d
  have hne : L ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hL; omega
  obtain ⟨v₀, hv₀L, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let v : EuclideanSpace ℂ (Fin M) := (‖v₀‖⁻¹ : ℂ) • v₀
  have hvL : v ∈ L := L.smul_mem _ hv₀L
  have hvNorm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hv₀ne), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀ne)]
  have hvNe : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hvNorm; norm_num at hvNorm
  have hLspan : L = ℂ ∙ v := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)) ?_).symm
    rw [finrank_span_singleton hvNe, hL]
  have hTvNe : T v ≠ 0 := fun h ↦ hvNe (hT v hvL h)
  have hTLspan : L.map T.toLinearMap = ℂ ∙ (T v) := by
    rw [hLspan, Submodule.map_span, Set.image_singleton]; rfl
  have hQapply (x : EuclideanSpace ℂ (Fin M)) : Q x = inner ℂ v x • T v := by
    change T (L.starProjection x) = _
    have hPL : L.starProjection = (ℂ ∙ v).starProjection := by
      have hCong (U₁ U₂ : Submodule ℂ (EuclideanSpace ℂ (Fin M))) (h : U₁ = U₂) :
          U₁.starProjection = U₂.starProjection := by subst h; rfl
      exact hCong _ _ hLspan
    rw [hPL, Submodule.starProjection_singleton, hvNorm]
    simp [map_smul]
  have hSumSq : ∑ i : Fin M, ‖inner ℂ v (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 = 1 := by
    let hb := EuclideanSpace.basisFun (Fin M) ℂ
    have hparse := hb.sum_sq_norm_inner_right v
    have hEq : ∑ i : Fin M, ‖inner ℂ v (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 =
        ∑ i : Fin M, ‖inner ℂ (hb i) v‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : hb i = EuclideanSpace.single i (1 : ℂ) := by
        ext j; simp [hb, EuclideanSpace.basisFun_apply]
      rw [hbi, ← inner_conj_symm, RCLike.norm_conj]
    rw [hEq, hparse, hvNorm, one_pow]
  have hdEq : d = ‖T v‖ ^ 2 := by
    have hterm (i : Fin M) : ‖Q (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 =
        ‖inner ℂ v (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 * ‖T v‖ ^ 2 := by
      rw [hQapply, norm_smul, mul_pow]
    simp only [d, hterm, ← Finset.sum_mul, hSumSq, one_mul]
  have hdPos : 0 < d := by rw [hdEq]; exact pow_pos (norm_pos_iff.mpr hTvNe) 2
  refine ⟨hdPos, ?_⟩
  have hPTL : (L.map T.toLinearMap).starProjection = (ℂ ∙ T v).starProjection := by
    have hCong (U₁ U₂ : Submodule ℂ (EuclideanSpace ℂ (Fin K))) (h : U₁ = U₂) :
        U₁.starProjection = U₂.starProjection := by subst h; rfl
    exact hCong _ _ hTLspan
  rw [hPTL]
  ext y
  rw [Submodule.starProjection_singleton, smul_apply, sum_apply]
  have htermY (i : Fin M) :
      (ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ (Fin K)) (EuclideanSpace ℂ (Fin K))
        (innerSL ℂ (Q (EuclideanSpace.single i (1 : ℂ))))
        (Q (EuclideanSpace.single i (1 : ℂ)))) y =
      ((‖inner ℂ v (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) •
        (inner ℂ (T v) y • T v) := by
    change inner ℂ (Q (EuclideanSpace.single i (1 : ℂ))) y •
        Q (EuclideanSpace.single i (1 : ℂ)) = _
    rw [hQapply, inner_smul_left, smul_smul, smul_smul]
    congr 1
    have hmul : starRingEnd ℂ (inner ℂ v (EuclideanSpace.single i (1 : ℂ))) *
          inner ℂ v (EuclideanSpace.single i (1 : ℂ)) =
        ((‖inner ℂ v (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (starRingEnd ℂ (inner ℂ v (EuclideanSpace.single i (1 : ℂ))) * inner ℂ (T v) y) *
          inner ℂ v (EuclideanSpace.single i (1 : ℂ))
        = (starRingEnd ℂ (inner ℂ v (EuclideanSpace.single i (1 : ℂ))) *
            inner ℂ v (EuclideanSpace.single i (1 : ℂ))) * inner ℂ (T v) y := by ring
      _ = ((‖inner ℂ v (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) * inner ℂ (T v) y := by
            rw [hmul]
  simp only [htermY]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hSumSq, Complex.ofReal_one, one_smul,
    hdEq, smul_smul, div_eq_inv_mul, Complex.ofReal_inv]
  rfl
/-- Continuity criterion for a family of rank-1 subspaces `x ↦ T(x)(L(x))` under a continuous
family of continuous linear maps `T` injective on `L(x)`. -/
theorem continuous_mapLine {X : Type*} [TopologicalSpace X] {M K : ℕ}
    {T : X → EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin K)} (hTcont : Continuous T)
    {L : X → finiteGrassmannian ℂ 1 M} (hLcont : Continuous L)
    (hTinj : ∀ x, ∀ v ∈ (L x).toEuclidean, T x v = 0 → v = 0)
    (g : X → finiteGrassmannian ℂ 1 K)
    (hg : ∀ x, (g x).toEuclidean = (L x).toEuclidean.map (T x).toLinearMap) :
    Continuous g := by
  refine (isClosedEmbedding_starProjection_toEuclidean 1 K).continuous_iff.mpr ?_
  let Q : X → EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin K) :=
    fun x ↦ (T x).comp (L x).toEuclidean.starProjection
  have hQcont : Continuous Q := hTcont.clm_comp
    ((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp hLcont)
  have hContSum : ∀ {M' : Type} [TopologicalSpace M'] [AddCommMonoid M'] [ContinuousAdd M']
      (f : Fin M → X → M'), (∀ i, Continuous (f i)) → Continuous fun x ↦ ∑ i, f i x := by
    intro M' _ _ _ f hf
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert a s ha ih =>
      exact (continuous_add.comp ((hf a).prodMk ih)).congr fun x ↦ by
        dsimp only [Function.comp_apply]; rw [Finset.sum_insert ha]
  let d : X → ℝ := fun x ↦ ∑ i : Fin M, ‖Q x (EuclideanSpace.single i (1 : ℂ))‖ ^ 2
  have hdCont : Continuous d := hContSum _ fun i ↦
    ((hQcont.clm_apply continuous_const).norm).pow 2
  let S : X → EuclideanSpace ℂ (Fin K) →L[ℂ] EuclideanSpace ℂ (Fin K) :=
    fun x ↦ ∑ i : Fin M, ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ (Fin K))
      (EuclideanSpace ℂ (Fin K)) (innerSL ℂ (Q x (EuclideanSpace.single i (1 : ℂ))))
      (Q x (EuclideanSpace.single i (1 : ℂ)))
  have hScont : Continuous S := hContSum _ fun i ↦
    ((ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ (Fin K))
      (EuclideanSpace ℂ (Fin K))).continuous.comp
        ((innerSL ℂ).continuous.comp (hQcont.clm_apply continuous_const))).clm_apply
      (hQcont.clm_apply continuous_const)
  have hdNe (x : X) : d x ≠ 0 :=
    (starProjection_map_line_eq (T x) (L x).toEuclidean (finrank_toEuclidean (L x))
      (hTinj x)).1.ne'
  have hCont : Continuous (fun x ↦ (((d x)⁻¹ : ℝ) : ℂ) • S x) :=
    (Complex.continuous_ofReal.comp (hdCont.inv₀ hdNe)).smul hScont
  refine hCont.congr fun x ↦ ?_
  change (((d x)⁻¹ : ℝ) : ℂ) • S x = (g x).toEuclidean.starProjection
  rw [hg x]
  exact (starProjection_map_line_eq (T x) (L x).toEuclidean (finrank_toEuclidean (L x))
    (hTinj x)).2.symm
/-- **Cauchy–Binet Determinant Formula**: for `A : Matrix (Fin k) (Fin n) R` and
`B : Matrix (Fin n) (Fin k) R` over a commutative ring `R`,
`det (A * B) = ∑ s : {s : Finset (Fin n) // s.card = k}, det (A_s) * det (B_s)`
(`\label{lem:sct-ccc-cb}`). -/
theorem cauchyBinet_det {R : Type*} [CommRing R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) :
    (A * B).det = ∑ s : {s : Finset (Fin n) // s.card = k},
      (A.submatrix id (s.1.orderEmbOfFin s.2)).det *
        (B.submatrix (s.1.orderEmbOfFin s.2) id).det := by
  classical
  have hAB : (A * B).det = ∑ σ : Fin k → Fin n,
      (∏ i : Fin k, A i (σ i)) * (Matrix.of fun i j ↦ B (σ i) j).det := by
    have hrow : A * B = Matrix.of fun i ↦ ∑ j : Fin n, A i j • (B j) := by
      ext i m; simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrow]
    change (Matrix.detRowAlternating (n := Fin k) (R := R)).toMultilinearMap
        (fun i ↦ ∑ j : Fin n, A i j • B j) = _
    have hml := MultilinearMap.map_sum_finset
      (Matrix.detRowAlternating (n := Fin k) (R := R)).toMultilinearMap
      (fun i (j : Fin n) ↦ A i j • B j) (fun _ ↦ Finset.univ)
    rw [hml, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]; rfl
  rw [hAB]
  have hzero : ∀ σ : Fin k → Fin n, ¬ Function.Injective σ →
      (∏ i : Fin k, A i (σ i)) * (Matrix.of fun i j ↦ B (σ i) j).det = 0 := fun σ hσ ↦ by
    have hex : ∃ i j : Fin k, i ≠ j ∧ σ i = σ j := by
      by_contra h; push Not at h
      exact hσ fun i j hij ↦ by by_contra hne; exact h i j hne hij
    obtain ⟨i, j, hij, hEq⟩ := hex
    have hdet : (Matrix.of fun a b ↦ B (σ a) b).det = 0 :=
      Matrix.det_zero_of_row_eq hij (funext fun b ↦ congrArg (fun r ↦ B r b) hEq)
    rw [hdet, mul_zero]
  rw [← Finset.sum_subset (Finset.filter_subset (fun σ : Fin k → Fin n ↦ Function.Injective σ) _)
      fun σ _ hσ ↦ hzero σ (by simpa [Finset.mem_filter] using hσ)]
  let e : (Σ s : {s : Finset (Fin n) // s.card = k}, Equiv.Perm (Fin k)) ≃
      {σ : Fin k → Fin n // Function.Injective σ} :=
    { toFun := fun ⟨s, τ⟩ ↦ ⟨fun i ↦ s.1.orderEmbOfFin s.2 (τ i),
        (s.1.orderEmbOfFin s.2).injective.comp τ.injective⟩
      invFun := fun ⟨σ, hσ⟩ ↦
        let s : {s : Finset (Fin n) // s.card = k} :=
          ⟨Finset.univ.image σ, by rw [Finset.card_image_of_injective _ hσ, Finset.card_fin]⟩
        ⟨s, Equiv.ofBijective
          (fun i ↦ (s.1.orderIsoOfFin s.2).symm
            ⟨σ i, Finset.mem_image_of_mem σ (Finset.mem_univ i)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b hab ↦ hσ <| congrArg Subtype.val <|
              (s.1.orderIsoOfFin s.2).symm.injective hab, rfl⟩)⟩
      left_inv := fun ⟨s, τ⟩ ↦ by
        have hs : Finset.univ.image (fun i ↦ s.1.orderEmbOfFin s.2 (τ i)) = s.1 := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem s.1 s.2 (τ i)
          · intro hx
            let j := (s.1.orderIsoOfFin s.2).symm ⟨x, hx⟩
            refine ⟨τ.symm j, ?_⟩
            rw [Equiv.apply_symm_apply]
            exact congrArg Subtype.val ((s.1.orderIsoOfFin s.2).apply_symm_apply ⟨x, hx⟩)
        let s' : {s : Finset (Fin n) // s.card = k} :=
          ⟨Finset.univ.image (fun i ↦ s.1.orderEmbOfFin s.2 (τ i)), by rw [hs, s.2]⟩
        have hs' : s' = s := Subtype.ext hs
        refine Sigma.ext hs' ?_
        have hperm : ∀ (s₁ s₂ : {s : Finset (Fin n) // s.card = k}) (h : s₁ = s₂)
            (p₁ p₂ : Equiv.Perm (Fin k)),
            (∀ i, s₁.1.orderEmbOfFin s₁.2 (p₁ i) = s₂.1.orderEmbOfFin s₂.2 (p₂ i)) →
            HEq p₁ p₂ := by
          rintro s₁ _ rfl p₁ p₂ hp
          exact heq_of_eq (Equiv.ext fun i ↦ (s₁.1.orderEmbOfFin s₁.2).injective (hp i))
        refine hperm s' s hs' _ τ fun i ↦ ?_
        change (s'.1.orderEmbOfFin s'.2) ((s'.1.orderIsoOfFin s'.2).symm _) = _
        exact congrArg Subtype.val ((s'.1.orderIsoOfFin s'.2).apply_symm_apply _)
      right_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        let hcard : (Finset.univ.image σ).card = k := by
          rw [Finset.card_image_of_injective _ hσ, Finset.card_fin]
        exact congrArg Subtype.val (((Finset.univ.image σ).orderIsoOfFin hcard).apply_symm_apply
          ⟨σ i, Finset.mem_image_of_mem σ (Finset.mem_univ i)⟩) }
  have hbij : ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin n ↦ Function.Injective σ),
      (∏ i : Fin k, A i (σ i)) * (Matrix.of fun i j ↦ B (σ i) j).det =
    ∑ x : (Σ s : {s : Finset (Fin n) // s.card = k}, Equiv.Perm (Fin k)),
      (∏ i : Fin k, A i ((e x).1 i)) * (Matrix.of fun i j ↦ B ((e x).1 i) j).det :=
    (Finset.sum_nbij (fun x ↦ (e x).1)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e x).2⟩)
      (fun x _ y _ h ↦ e.injective (Subtype.ext h))
      (fun σ hσ ↦ ⟨e.symm ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply _)⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.det_apply, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun τ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hsub : (Matrix.of fun i j ↦ B (s.1.orderEmbOfFin s.2 (τ i)) j) =
      (B.submatrix (s.1.orderEmbOfFin s.2) id).submatrix τ id := by
    ext i j; rfl
  have hprod : ∏ i, A i (s.1.orderEmbOfFin s.2 (τ i)) =
      ∏ i, A.submatrix id (s.1.orderEmbOfFin s.2) (τ⁻¹ i) i :=
    (Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.submatrix_apply]).trans
      (Equiv.prod_comp τ fun j ↦ A.submatrix id (s.1.orderEmbOfFin s.2) (τ⁻¹ j) j)
  rw [hsub, Matrix.det_permute, hprod, Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def,
    zsmul_eq_mul]
  ring
/-- Canonical `k`-subset enumeration `Fin (n.choose k) ≃ {s : Finset (Fin n) // s.card = k}`. -/
def kSubsetEquiv (k n : ℕ) : {s : Finset (Fin n) // s.card = k} ≃ Fin (n.choose k) :=
  Fintype.equivFinOfCardEq <| by
    have hEq : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card =
        Fintype.card {s : Finset (Fin n) // s.card = k} := by
      rw [Fintype.card_subtype, Finset.powersetCard_eq_filter, Finset.powerset_univ]
    rw [← hEq, Finset.card_powersetCard, Finset.card_fin]
/-- `k`-th compound matrix `C_k(A)` of a matrix `A : Matrix (Fin r) (Fin N) R`
(`\label{def:sct-ccc-compound}`). -/
def compoundMatrix {R : Type*} [CommRing R] (k : ℕ) {r N : ℕ}
    (A : Matrix (Fin r) (Fin N) R) : Matrix (Fin (r.choose k)) (Fin (N.choose k)) R :=
  Matrix.of fun I J ↦
    (A.submatrix (((kSubsetEquiv k r).symm I).1.orderEmbOfFin ((kSubsetEquiv k r).symm I).2)
      (((kSubsetEquiv k N).symm J).1.orderEmbOfFin ((kSubsetEquiv k N).symm J).2)).det
@[simp] theorem compoundMatrix_apply {R : Type*} [CommRing R] (k : ℕ) {r N : ℕ}
    (A : Matrix (Fin r) (Fin N) R) (I : Fin (r.choose k)) (J : Fin (N.choose k)) :
    compoundMatrix k A I J =
      (A.submatrix (((kSubsetEquiv k r).symm I).1.orderEmbOfFin ((kSubsetEquiv k r).symm I).2)
        (((kSubsetEquiv k N).symm J).1.orderEmbOfFin ((kSubsetEquiv k N).symm J).2)).det := by
  rfl
/-- Multiplicativity of compound matrices: `C_k(A * B) = C_k(A) * C_k(B)`
(`\label{lem:sct-ccc-cb}`). -/
theorem compoundMatrix_mul {R : Type*} [CommRing R] (k : ℕ) {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) R) (B : Matrix (Fin b) (Fin c) R) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.mul_apply]
  have hsub : (A * B).submatrix
      (((kSubsetEquiv k a).symm I).1.orderEmbOfFin ((kSubsetEquiv k a).symm I).2)
      (((kSubsetEquiv k c).symm J).1.orderEmbOfFin ((kSubsetEquiv k c).symm J).2) =
      A.submatrix (((kSubsetEquiv k a).symm I).1.orderEmbOfFin ((kSubsetEquiv k a).symm I).2) id *
      B.submatrix id (((kSubsetEquiv k c).symm J).1.orderEmbOfFin ((kSubsetEquiv k c).symm J).2) :=
    by ext i j; simp [Matrix.mul_apply]
  rw [hsub, cauchyBinet_det, ← Equiv.sum_comp (kSubsetEquiv k b).symm]
  refine Finset.sum_congr rfl fun K _ ↦ rfl
/-- `C_k(1) = 1` (`\label{lem:sct-ccc-cb}`). -/
theorem compoundMatrix_one {R : Type*} [CommRing R] (k r : ℕ) :
    compoundMatrix k (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have hEq : (1 : Matrix (Fin r) (Fin r) R).submatrix
        (((kSubsetEquiv k r).symm I).1.orderEmbOfFin ((kSubsetEquiv k r).symm I).2)
        (((kSubsetEquiv k r).symm I).1.orderEmbOfFin ((kSubsetEquiv k r).symm I).2) = 1 := by
      ext a b; simp [Matrix.one_apply]
    rw [hEq, Matrix.det_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIJ]
    have hne : ((kSubsetEquiv k r).symm I).1 ≠ ((kSubsetEquiv k r).symm J).1 := fun h ↦
      hIJ ((kSubsetEquiv k r).symm.injective (Subtype.ext h))
    have hex : ∃ a : Fin k, ((kSubsetEquiv k r).symm I).1.orderEmbOfFin
        ((kSubsetEquiv k r).symm I).2 a ∉ ((kSubsetEquiv k r).symm J).1 := by
      by_contra hall; push Not at hall
      have hsub : ((kSubsetEquiv k r).symm I).1 ⊆ ((kSubsetEquiv k r).symm J).1 := by
        intro x hx
        let a := (((kSubsetEquiv k r).symm I).1.orderIsoOfFin
          ((kSubsetEquiv k r).symm I).2).symm ⟨x, hx⟩
        have ha : ((kSubsetEquiv k r).symm I).1.orderEmbOfFin
            ((kSubsetEquiv k r).symm I).2 a = x :=
          congrArg Subtype.val ((((kSubsetEquiv k r).symm I).1.orderIsoOfFin
            ((kSubsetEquiv k r).symm I).2).apply_symm_apply ⟨x, hx⟩)
        exact ha ▸ hall a
      exact hne (Finset.eq_of_subset_of_card_le hsub
        (by rw [((kSubsetEquiv k r).symm I).2, ((kSubsetEquiv k r).symm J).2]))
    obtain ⟨a, ha⟩ := hex
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    refine ite_eq_right_iff.mpr fun hEq ↦ absurd ?_ ha
    rw [hEq]; exact Finset.orderEmbOfFin_mem _ _ b
/-- Conjugate transpose commutes with compound matrices: `C_k(Aᴴ) = C_k(A)ᴴ`. -/
private lemma compoundMatrix_conjTranspose (k : ℕ) {r N : ℕ}
    (A : Matrix (Fin r) (Fin N) ℂ) :
    compoundMatrix k Aᴴ = (compoundMatrix k A)ᴴ := by
  ext J I
  simp only [compoundMatrix, Matrix.of_apply, Matrix.conjTranspose_apply,
    ← Matrix.det_conjTranspose]
  rfl
/-- `k`-th exterior power of an orthonormal frame (`\label{def:sct-ccc-ext}`). -/
def extFrame (k : ℕ) {r N : ℕ} (f : finiteOrthonormalFrame ℂ r N) :
    finiteOrthonormalFrame ℂ (r.choose k) (N.choose k) :=
  ⟨fun I J ↦ compoundMatrix k (Matrix.of f.1) I J, by
    rw [orthonormal_iff_ite]
    intro I J
    have hGram : Matrix.of f.1 * (Matrix.of f.1)ᴴ = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      have horth := orthonormal_iff_ite.mp f.2 b a
      rw [PiLp.inner_apply] at horth
      simpa only [Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.inner_apply,
        RCLike.star_def, mul_comm, eq_comm] using horth
    have hComp : compoundMatrix k (Matrix.of f.1) * (compoundMatrix k (Matrix.of f.1))ᴴ = 1 := by
      rw [← compoundMatrix_conjTranspose, ← compoundMatrix_mul, hGram, compoundMatrix_one]
    have hJI := congrFun (congrFun hComp J) I
    rw [Matrix.mul_apply, Matrix.one_apply] at hJI
    rw [PiLp.inner_apply]
    simpa only [RCLike.inner_apply, Matrix.conjTranspose_apply, RCLike.star_def, mul_comm,
      eq_comm] using hJI⟩
private lemma extFrame_smul (k : ℕ) {r N : ℕ} (A : unitaryGroup (Fin r) ℂ)
    (f : finiteOrthonormalFrame ℂ r N) :
    (extFrame k (A • f)).1 =
      (compoundMatrix k A.1 * Matrix.of (extFrame k f).1) := by
  have hM : Matrix.of (A • f).1 = A.1 * Matrix.of f.1 := by
    ext i j
    change (∑ t : Fin r, A.1 i t • f.1 t) j = ∑ t : Fin r, A.1 i t * f.1 t j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ext I J
  change compoundMatrix k (Matrix.of (A • f).1) I J = _
  rw [hM, compoundMatrix_mul]; rfl
private lemma frameSpan_extFrame_smul (k : ℕ) {r N : ℕ} (A : unitaryGroup (Fin r) ℂ)
    (f : finiteOrthonormalFrame ℂ r N) :
    frameSpan (extFrame k (A • f)).toFullRankFrame =
      frameSpan (extFrame k f).toFullRankFrame := by
  refine Subtype.ext <| Submodule.eq_of_le_of_finrank_eq ?_
    ((frameSpan _).2.trans (frameSpan _).2.symm)
  rw [coe_frameSpan, coe_frameSpan, coe_toFullRankFrame, coe_toFullRankFrame, Submodule.span_le]
  rintro _ ⟨I, rfl⟩
  have hrow : (extFrame k (A • f)).1 I =
      ∑ K : Fin (r.choose k), compoundMatrix k A.1 I K • (extFrame k f).1 K := by
    ext J
    have h := congrFun (congrFun (extFrame_smul k A f) I) J
    simpa only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h
  rw [hrow]
  exact Submodule.sum_mem _ fun K _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, rfl⟩)
/-- **Exterior Power Grassmannian Map** `Λ^k : Gr_r(ℂ^N) → Gr_{C(r,k)}(ℂ^{C(N,k)})`
(`\label{def:sct-ccc-ext}`). -/
def extPowerGrassmann (k : ℕ) {r N : ℕ} (V : finiteGrassmannian ℂ r N) :
    finiteGrassmannian ℂ (r.choose k) (N.choose k) :=
  frameSpan (extFrame k (frameSpan_toFullRankFrame_surjective V).choose).toFullRankFrame

/-- Evaluation of `extPowerGrassmann` on the span of any orthonormal frame
(`\label{thm:sct-ccc-ops}`). -/
@[simp] theorem extPowerGrassmann_frameSpan (k : ℕ) {r N : ℕ}
    (f : finiteOrthonormalFrame ℂ r N) :
    extPowerGrassmann k (frameSpan f.toFullRankFrame) =
      frameSpan (extFrame k f).toFullRankFrame := by
  let g := (frameSpan_toFullRankFrame_surjective (frameSpan f.toFullRankFrame)).choose
  have hg : frameSpan g.toFullRankFrame = frameSpan f.toFullRankFrame :=
    (frameSpan_toFullRankFrame_surjective (frameSpan f.toFullRankFrame)).choose_spec
  obtain ⟨A, hA⟩ := frameSpan_toFullRankFrame_eq_iff.mp hg
  change frameSpan (extFrame k g).toFullRankFrame = frameSpan (extFrame k f).toFullRankFrame
  rw [← hA]
  exact (frameSpan_extFrame_smul k A g).symm

/-- Continuity of `extPowerGrassmann k` (`\label{thm:sct-ccc-ops}`). -/
@[fun_prop] theorem continuous_extPowerGrassmann (k r N : ℕ) :
    Continuous (extPowerGrassmann k (r := r) (N := N)) := by
  refine (isQuotientMap_frameSpan_toFullRankFrame (𝕜 := ℂ) (r := r) (N := N)).continuous_iff.mpr ?_
  have hContF : Continuous (fun f : finiteOrthonormalFrame ℂ r N ↦
      (extFrame k f).toFullRankFrame) := by
    refine Continuous.subtype_mk (continuous_pi fun I ↦ continuous_pi fun J ↦ ?_) _
    have hEq : (fun f : finiteOrthonormalFrame ℂ r N ↦ (extFrame k f).toFullRankFrame.1 I J) =
        fun f ↦ Matrix.det (fun a b : Fin k ↦
          f.1 (((kSubsetEquiv k r).symm I).1.orderEmbOfFin ((kSubsetEquiv k r).symm I).2 a)
            (((kSubsetEquiv k N).symm J).1.orderEmbOfFin ((kSubsetEquiv k N).symm J).2 b)) :=
      funext fun f ↦ by rw [coe_toFullRankFrame]; rfl
    rw [hEq]
    refine Continuous.matrix_det (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  exact (continuous_frameSpan.comp hContF).congr fun f ↦ (extPowerGrassmann_frameSpan k f).symm

/-- Kronecker product of two coordinate vectors. -/
def kronVec {N M : ℕ} (v : Fin N → ℂ) (w : Fin M → ℂ) : Fin (N * M) → ℂ :=
  fun k ↦ v (finProdFinEquiv.symm k).1 * w (finProdFinEquiv.symm k).2
@[simp] theorem kronVec_apply {N M : ℕ} (v : Fin N → ℂ) (w : Fin M → ℂ) (k : Fin (N * M)) :
    kronVec v w k = v (finProdFinEquiv.symm k).1 * w (finProdFinEquiv.symm k).2 := by rfl
@[simp] theorem extFrame_apply (k : ℕ) {r N : ℕ} (f : finiteOrthonormalFrame ℂ r N)
    (I : Fin (r.choose k)) (J : Fin (N.choose k)) :
    (extFrame k f).1 I J = compoundMatrix k (Matrix.of f.1) I J := by rfl

/-- Kronecker product of two orthonormal frames (`\label{def:sct-ccc-tensor}`). -/
def kronFrame {a b N M : ℕ} (f : finiteOrthonormalFrame ℂ a N)
    (g : finiteOrthonormalFrame ℂ b M) : finiteOrthonormalFrame ℂ (a * b) (N * M) :=
  ⟨fun p ↦ kronVec (f.1 (finProdFinEquiv.symm p).1) (g.1 (finProdFinEquiv.symm p).2), by
    rw [orthonormal_iff_ite]
    intro p q
    rw [PiLp.inner_apply, ← Equiv.sum_comp finProdFinEquiv]
    simp only [kronVec, Equiv.symm_apply_apply, RCLike.inner_apply, map_mul]
    have hfact : ∑ x : Fin N × Fin M,
        (f.1 (finProdFinEquiv.symm q).1 x.1 * g.1 (finProdFinEquiv.symm q).2 x.2) *
          ((starRingEnd ℂ) (f.1 (finProdFinEquiv.symm p).1 x.1) *
            (starRingEnd ℂ) (g.1 (finProdFinEquiv.symm p).2 x.2)) =
        (∑ i : Fin N, f.1 (finProdFinEquiv.symm q).1 i *
            (starRingEnd ℂ) (f.1 (finProdFinEquiv.symm p).1 i)) *
          (∑ j : Fin M, g.1 (finProdFinEquiv.symm q).2 j *
            (starRingEnd ℂ) (g.1 (finProdFinEquiv.symm p).2 j)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfact]
    have hf := orthonormal_iff_ite.mp f.2 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
    have hg := orthonormal_iff_ite.mp g.2 (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
    rw [PiLp.inner_apply] at hf hg
    simp only [RCLike.inner_apply] at hf hg
    rw [hf, hg]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      have hne : (finProdFinEquiv.symm p).1 ≠ (finProdFinEquiv.symm q).1 ∨
          (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := by
        by_contra h; push Not at h
        exact hpq (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2))
      rcases hne with h1 | h2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]⟩
@[simp] theorem kronFrame_apply {a b N M : ℕ} (f : finiteOrthonormalFrame ℂ a N)
    (g : finiteOrthonormalFrame ℂ b M) (p : Fin (a * b)) :
    (kronFrame f g).1 p =
      kronVec (f.1 (finProdFinEquiv.symm p).1) (g.1 (finProdFinEquiv.symm p).2) := by rfl

private lemma frameSpan_kronFrame_smul {a b N M : ℕ}
    (A : unitaryGroup (Fin a) ℂ) (B : unitaryGroup (Fin b) ℂ)
    (f : finiteOrthonormalFrame ℂ a N) (g : finiteOrthonormalFrame ℂ b M) :
    frameSpan (kronFrame (A • f) (B • g)).toFullRankFrame =
      frameSpan (kronFrame f g).toFullRankFrame := by
  refine Subtype.ext <| Submodule.eq_of_le_of_finrank_eq ?_
    ((frameSpan _).2.trans (frameSpan _).2.symm)
  rw [coe_frameSpan, coe_frameSpan, coe_toFullRankFrame, coe_toFullRankFrame, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  set i := (finProdFinEquiv.symm p).1; set j := (finProdFinEquiv.symm p).2
  have hvec : (kronFrame (A • f) (B • g)).1 p =
      ∑ q : Fin (a * b),
        (A.1 i (finProdFinEquiv.symm q).1 * B.1 j (finProdFinEquiv.symm q).2) •
          (kronFrame f g).1 q := by
    ext k
    simp only [kronFrame, kronVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    change (∑ s : Fin a, A.1 i s • f.1 s) (finProdFinEquiv.symm k).1 *
        (∑ t : Fin b, B.1 j t • g.1 t) (finProdFinEquiv.symm k).2 = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hvec]
  exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

/-- **Tensor Product Grassmannian Map** `⊗ : Gr_a(ℂ^N) × Gr_b(ℂ^M) → Gr_{ab}(ℂ^{NM})`
(`\label{def:sct-ccc-tensor}`). -/
def tensorGrassmann {a b N M : ℕ} (V : finiteGrassmannian ℂ a N) (W : finiteGrassmannian ℂ b M) :
    finiteGrassmannian ℂ (a * b) (N * M) :=
  frameSpan (kronFrame (frameSpan_toFullRankFrame_surjective V).choose
    (frameSpan_toFullRankFrame_surjective W).choose).toFullRankFrame

/-- Evaluation of `tensorGrassmann` on spans of orthonormal frames
(`\label{thm:sct-ccc-ops}`). -/
@[simp] theorem tensorGrassmann_frameSpan {a b N M : ℕ}
    (f : finiteOrthonormalFrame ℂ a N) (g : finiteOrthonormalFrame ℂ b M) :
    tensorGrassmann (frameSpan f.toFullRankFrame) (frameSpan g.toFullRankFrame) =
      frameSpan (kronFrame f g).toFullRankFrame := by
  let f' := (frameSpan_toFullRankFrame_surjective (frameSpan f.toFullRankFrame)).choose
  let g' := (frameSpan_toFullRankFrame_surjective (frameSpan g.toFullRankFrame)).choose
  have hf' : frameSpan f'.toFullRankFrame = frameSpan f.toFullRankFrame :=
    (frameSpan_toFullRankFrame_surjective _).choose_spec
  have hg' : frameSpan g'.toFullRankFrame = frameSpan g.toFullRankFrame :=
    (frameSpan_toFullRankFrame_surjective _).choose_spec
  obtain ⟨A, hA⟩ := frameSpan_toFullRankFrame_eq_iff.mp hf'
  obtain ⟨B, hB⟩ := frameSpan_toFullRankFrame_eq_iff.mp hg'
  change frameSpan (kronFrame f' g').toFullRankFrame = frameSpan (kronFrame f g).toFullRankFrame
  rw [← hA, ← hB]
  exact (frameSpan_kronFrame_smul A B f' g').symm

/-- Every pure Kronecker product `kronVec v w` with `v ∈ V` and `w ∈ W` belongs to
`tensorGrassmann V W` (`\label{thm:sct-ccc-ops}`). -/
theorem kronVec_mem_tensorGrassmann {a b N M : ℕ} (V : finiteGrassmannian ℂ a N)
    (W : finiteGrassmannian ℂ b M) {v : Fin N → ℂ} {w : Fin M → ℂ}
    (hv : v ∈ V.1) (hw : w ∈ W.1) : kronVec v w ∈ (tensorGrassmann V W).1 := by
  obtain ⟨f, rfl⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨g, rfl⟩ := frameSpan_toFullRankFrame_surjective W
  rw [tensorGrassmann_frameSpan, coe_frameSpan, coe_toFullRankFrame]
  rw [coe_frameSpan, coe_toFullRankFrame, Submodule.mem_span_range_iff_exists_fun] at hv hw
  obtain ⟨c, rfl⟩ := hv; obtain ⟨d, rfl⟩ := hw
  have hvec : kronVec (∑ i : Fin a, c i • f.1 i) (∑ j : Fin b, d j • g.1 j) =
      ∑ q : Fin (a * b), (c (finProdFinEquiv.symm q).1 * d (finProdFinEquiv.symm q).2) •
        (kronFrame f g).1 q := by
    ext k
    simp only [kronVec, kronFrame, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvec]
  exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

/-- Joint continuity of `tensorGrassmann` (`\label{thm:sct-ccc-ops}`). -/
@[fun_prop] theorem continuous_tensorGrassmann (a b N M : ℕ) :
    Continuous (fun p : finiteGrassmannian ℂ a N × finiteGrassmannian ℂ b M ↦
      tensorGrassmann p.1 p.2) := by
  have hq : IsQuotientMap (Prod.map
      (fun f : finiteOrthonormalFrame ℂ a N ↦ frameSpan f.toFullRankFrame)
      (fun g : finiteOrthonormalFrame ℂ b M ↦ frameSpan g.toFullRankFrame)) := by
    refine IsClosedMap.isQuotientMap ?_ ?_ ?_
    · exact ((continuous_frameSpan.comp continuous_toFullRankFrame).prodMap
        (continuous_frameSpan.comp continuous_toFullRankFrame)).isClosedMap
    · exact (continuous_frameSpan.comp continuous_toFullRankFrame).prodMap
        (continuous_frameSpan.comp continuous_toFullRankFrame)
    · exact frameSpan_toFullRankFrame_surjective.prodMap frameSpan_toFullRankFrame_surjective
  refine hq.continuous_iff.mpr ?_
  have hContF : Continuous (fun p : finiteOrthonormalFrame ℂ a N × finiteOrthonormalFrame ℂ b M ↦
      (kronFrame p.1 p.2).toFullRankFrame) := by
    refine Continuous.subtype_mk (continuous_pi fun q ↦ continuous_pi fun k ↦ ?_) _
    have hEq : (fun p : finiteOrthonormalFrame ℂ a N × finiteOrthonormalFrame ℂ b M ↦
        (kronFrame p.1 p.2).toFullRankFrame.1 q k) =
        fun p ↦ p.1.1 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm k).1 *
          p.2.1 (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm k).2 :=
      funext fun p ↦ by rw [coe_toFullRankFrame]; rfl
    rw [hEq]
    have h1 : Continuous (fun p : finiteOrthonormalFrame ℂ a N × finiteOrthonormalFrame ℂ b M ↦
        p.1.1 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm k).1) :=
      (continuous_apply _).comp ((continuous_apply _).comp
        (continuous_subtype_val.comp continuous_fst))
    have h2 : Continuous (fun p : finiteOrthonormalFrame ℂ a N × finiteOrthonormalFrame ℂ b M ↦
        p.2.1 (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm k).2) :=
      (continuous_apply _).comp ((continuous_apply _).comp
        (continuous_subtype_val.comp continuous_snd))
    exact h1.mul h2
  exact (continuous_frameSpan.comp hContF).congr fun ⟨f, g⟩ ↦
    (tensorGrassmann_frameSpan f g).symm

end GrassmannOps

/-! ### 2. `ULift ℤ ≃ ℤ` Cohomology Bridge, `firstChernLine`, and Segre Additivity -/

section PreIntBridge

attribute [local instance high] Linear.preadditiveIntLinear

/-- Singular cohomology with `ULift.{0} ℤ` coefficients under `Linear.preadditiveIntLinear`. -/
abbrev preIntCohom (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℤ := X.singularCohomology mUZ ℤ mUZ n

/-- Induced cohomology map under `Linear.preadditiveIntLinear`. -/
abbrev preIntCohomMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    preIntCohom Y n ⟶ preIntCohom X n :=
  TopCat.singularCohomologyMap (R := mUZ) (k := ℤ) (M := mUZ) f n

/-- Relative singular cohomology with `ULift.{0} ℤ` coefficients under
`Linear.preadditiveIntLinear`. -/
abbrev preIntPairCohom (P : TopPair.{0}) (n : ℕ) : ModuleCat.{0} ℤ :=
  P.singularCohomology mUZ ℤ mUZ n

private abbrev preIntYonedaObj (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (M : ModuleCat.{0} ℤ) :=
  K.linearYonedaObj ℤ M
private abbrev preIntYonedaFunctor (M : ModuleCat.{0} ℤ) :=
  TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) ℤ M
private abbrev preIntPairCohomMap {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) :
    preIntPairCohom Q n ⟶ preIntPairCohom P n :=
  TopPair.singularCohomologyMap (R := mUZ) (k := ℤ) (M := mUZ) f n
private abbrev preIntPairCohomπ (P : TopPair.{0}) (n : ℕ) :
    preIntPairCohom P n ⟶ preIntCohom P.fst n := P.singularCohomologyπ mUZ ℤ mUZ n
private abbrev preIntIsThomClass {B : Type} [TopologicalSpace B]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type)
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [∀ b, Zero (E b)] (u : preIntPairCohom (thomPair F E) (finrank ℝ F)) : Prop :=
  IsThomClass F E u
private lemma preIntIsThomClass_fiber {B : Type} [TopologicalSpace B]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type)
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [∀ b, Zero (E b)] {u : preIntPairCohom (thomPair F E) (finrank ℝ F)}
    (hu : preIntIsThomClass F E u) (b : B) :
    Submodule.span ℤ {preIntPairCohomMap (fiberThomPairMap F E b) (finrank ℝ F) u} = ⊤ :=
  (isThomClass_iff.mp hu).2 b

private lemma preIntComplexEuler_tautLine (n : ℕ)
    [hVB : VectorBundle ℝ ℂ (ComplexProjectiveSpace.TautologicalLine n)]
    (hEq : hVB = VectorBundle.restrictScalars ℝ ℂ ℂ (ComplexProjectiveSpace.TautologicalLine n)) :
    TauCeti.complexEulerClass ℂ (ComplexProjectiveSpace.TautologicalLine n) (r := 0)
        (finrank_self ℂ) =
      preIntCohomMap (zeroSectionHom ℂ (ComplexProjectiveSpace.TautologicalLine n)) 2
        (preIntPairCohomπ (thomPair ℂ (ComplexProjectiveSpace.TautologicalLine n)) 2
          ((VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
            (VectorBundleOrientation.complex ℂ
              (ComplexProjectiveSpace.TautologicalLine n))).thomClass
            Complex.finrank_real_complex)) := by
  subst hEq
  let : VectorBundle ℝ ℂ (ComplexProjectiveSpace.TautologicalLine n) :=
    VectorBundle.restrictScalars ℝ ℂ ℂ (ComplexProjectiveSpace.TautologicalLine n)
  rw [TauCeti.complexEulerClass_def, VectorBundleOrientation.eulerClass_def,
    TauCeti.eulerClass_def]; rfl

end PreIntBridge

section FirstChernLine

attribute [local instance high] ModuleCat.hasColimitsOfShape

/-- Canonical isomorphism `𝟙_ (ModuleCat.{0} ℤ) ≅ ModuleCat.of ℤ (ULift.{0} ℤ)`. -/
def uliftIntIso : mZ ≅ mUZ :=
  (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso

private lemma int_smul_eq {A : Type*} [AddCommGroup A] (m₁ m₂ : Module ℤ A) (r : ℤ) (a : A) :
    @HSMul.hSMul ℤ A A (@instHSMul _ _ m₁.toSMul) r a =
      @HSMul.hSMul ℤ A A (@instHSMul _ _ m₂.toSMul) r a := by
  cases Subsingleton.elim m₁ m₂; rfl

private lemma bilinear_zsmul_left {R M N P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P] (F : M →ₗ[R] N →ₗ[R] P)
    (r : ℤ) (x : M) (y : N) : F (r • x) y = r • F x y :=
  ({ toFun := fun a ↦ F a y, map_zero' := by rw [map_zero]; rfl
     map_add' := fun a b ↦ by rw [map_add]; rfl } : M →+ P).map_zsmul r x
private lemma bilinear_smul_left {R M N P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P] (F : M →ₗ[R] N →ₗ[R] P)
    (r : R) (x : M) (y : N) : F (r • x) y = r • F x y := by rw [F.map_smul]; rfl
private def linearIntChangeIso (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (M : ModuleCat.{0} ℤ) :
    preIntYonedaObj K M ≅ K.linearYonedaObj ℤ M :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦
    { hom := ModuleCat.ofHom (X := (preIntYonedaObj K M).X n) (Y := (K.linearYonedaObj ℤ M).X n)
        ⟨⟨fun f ↦ f, fun _ _ ↦ rfl⟩, fun r f ↦
          int_smul_eq ((preIntYonedaObj K M).X n).isModule ((K.linearYonedaObj ℤ M).X n).isModule
            r f⟩
      inv := ModuleCat.ofHom (X := (K.linearYonedaObj ℤ M).X n) (Y := (preIntYonedaObj K M).X n)
        ⟨⟨fun f ↦ f, fun _ _ ↦ rfl⟩, fun r f ↦
          int_smul_eq ((K.linearYonedaObj ℤ M).X n).isModule ((preIntYonedaObj K M).X n).isModule
            r f⟩
      hom_inv_id := rfl, inv_hom_id := rfl }) (fun _ _ _ ↦ rfl)
private def uliftIntBridgeIso {K₁ K₂ : ChainComplex (ModuleCat.{0} ℤ) ℕ} (e : K₂ ≅ K₁) :
    preIntYonedaObj K₁ mUZ ≅ K₂.linearYonedaObj ℤ mZ :=
  linearIntChangeIso K₁ mUZ ≪≫ ((TauCeti.ChainComplex.linearYonedaFunctor ℤ mUZ).mapIso e.op) ≪≫
    ({ hom := K₂.linearYonedaObjMap ℤ uliftIntIso.inv
       inv := K₂.linearYonedaObjMap ℤ uliftIntIso.hom
       hom_inv_id := by
         rw [← _root_.ChainComplex.linearYonedaObjMap_comp, Iso.inv_hom_id,
           _root_.ChainComplex.linearYonedaObjMap_id]
       inv_hom_id := by
         rw [← _root_.ChainComplex.linearYonedaObjMap_comp, Iso.hom_inv_id,
           _root_.ChainComplex.linearYonedaObjMap_id] } :
      K₂.linearYonedaObj ℤ mUZ ≅ K₂.linearYonedaObj ℤ mZ)
private lemma uliftIntBridgeIso_nat {A₁ A₂ B₁ B₂ : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (eA : A₂ ≅ A₁) (eB : B₂ ≅ B₁) (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (hsq : f₂ ≫ eB.hom = eA.hom ≫ f₁) :
    (preIntYonedaFunctor mUZ).map f₁.op ≫ (uliftIntBridgeIso eA).hom =
      (uliftIntBridgeIso eB).hom ≫ (TauCeti.ChainComplex.linearYonedaFunctor ℤ mZ).map f₂.op := by
  ext d (φ : B₁.X d ⟶ mUZ)
  have hd : f₂.f d ≫ eB.hom.f d = eA.hom.f d ≫ f₁.f d := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun ψ : A₂ ⟶ B₁ ↦ ψ.f d) hsq
  change (A₂.linearYonedaObjMap ℤ uliftIntIso.inv).f d (eA.hom.f d ≫ f₁.f d ≫ φ) =
    f₂.f d ≫ (B₂.linearYonedaObjMap ℤ uliftIntIso.inv).f d (eB.hom.f d ≫ φ)
  rw [_root_.ChainComplex.linearYonedaObjMap_f_hom_apply,
    _root_.ChainComplex.linearYonedaObjMap_f_hom_apply]
  simp only [← Category.assoc, hd]; rfl
private def uliftIntCochainIso (X : TopCat.{0}) :
    preIntYonedaObj ((TopCat.toSSet.obj X).chainComplex mUZ) mUZ ≅
      X.singularCochainComplex mZ ℤ mZ :=
  uliftIntBridgeIso
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso uliftIntIso).app (TopCat.toSSet.obj X))
/-- Canonical natural isomorphism between `ULift.{0} ℤ`-coefficient singular cohomology
(`Linear.preadditiveIntLinear`) and `mZ`-coefficient singular cohomology (`ModuleCat.instLinear`)
(`\label{def:sct-ccc-c1}`). -/
def uliftIntCohomIso (X : TopCat.{0}) (n : ℕ) :
    preIntCohom X n ≅ X.singularCohomology mZ ℤ mZ n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
    (uliftIntCochainIso X)
/-- Naturality of `uliftIntCohomIso` in continuous maps. -/
theorem uliftIntCohomIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    preIntCohomMap f n ≫ (uliftIntCohomIso X n).hom =
      (uliftIntCohomIso Y n).hom ≫
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) f n := by
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (HomologicalComplex.homologyMap · n) <| uliftIntBridgeIso_nat _ _ _ _
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map uliftIntIso.hom).naturality
      (TopCat.toSSet.map f))
private def uliftIntPairCochainIso (P : TopPair.{0}) :
    preIntYonedaObj ((TopPair.toSSetPair.obj P).chainComplex mUZ) mUZ ≅
      P.singularCochainComplex mZ ℤ mZ :=
  uliftIntBridgeIso (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso uliftIntIso).app
    (TopPair.toSSetPair.obj P))
/-- Pair analogue of `uliftIntCohomIso`. -/
def uliftIntPairCohomIso (P : TopPair.{0}) (n : ℕ) :
    preIntPairCohom P n ≅ P.singularCohomology mZ ℤ mZ n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
    (uliftIntPairCochainIso P)
private lemma uliftIntPairCohomIso_naturality {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) :
    preIntPairCohomMap f n ≫ (uliftIntPairCohomIso P n).hom =
      (uliftIntPairCohomIso Q n).hom ≫
        TopPair.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) f n := by
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (HomologicalComplex.homologyMap · n) <| uliftIntBridgeIso_nat _ _ _ _
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map uliftIntIso.hom).naturality
      (TopPair.toSSetPair.map f))

private lemma uliftIntPairCohomIso_comp_pi (P : TopPair.{0}) (n : ℕ) :
    preIntPairCohomπ P n ≫ (uliftIntCohomIso P.fst n).hom =
      (uliftIntPairCohomIso P n).hom ≫ P.singularCohomologyπ mZ ℤ mZ n := by
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  refine congrArg (HomologicalComplex.homologyMap · n) <| uliftIntBridgeIso_nat _ _ _ _ ?_
  have h := (P.singularChainComplexπ_coefficient_naturality uliftIntIso.hom).symm
  rw [TauCeti.singularChainComplexFunctor_map_app] at h; exact h

/-- Canonical integral Euler class `e(L_ℝ) ∈ H²(B; ℤ)` of a complex line bundle `E → B`
(`\label{def:sct-ccc-c1}`). -/
def complexLineEuler {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E] (hF : finrank ℂ F = 1) :
    (TopCat.of B).singularCohomology mZ ℤ mZ 2 :=
  (uliftIntCohomIso (TopCat.of B) 2).hom (TauCeti.complexEulerClass F E (r := 0) hF)

/-- Explicit formula for `complexLineEuler` via `uliftIntCohomIso` and `complexEulerClass`. -/
theorem complexLineEuler_eq_ulift {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E] (hF : finrank ℂ F = 1) :
    complexLineEuler F E hF =
      (uliftIntCohomIso (TopCat.of B) 2).hom (TauCeti.complexEulerClass F E (r := 0) hF) := by
  unfold complexLineEuler; rfl

/-- Pullback naturality of `complexLineEuler` (`\label{thm:sct-ccc-c1}`). -/
theorem complexLineEuler_pullback {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℂ F] (E : B → Type) [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℂ F E] (hF : finrank ℂ F = 1) (f : C(B', B)) :
    complexLineEuler F ((⇑f) *ᵖ E) hF =
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (complexLineEuler F E hF) := by
  simp only [complexLineEuler, TauCeti.complexEulerClass_pullback]
  exact ConcreteCategory.congr_hom (uliftIntCohomIso_naturality (TopCat.ofHom f) 2) _

/-- Naturality of `complexLineEuler` under complex-linear fiberwise isomorphisms
(`\label{thm:sct-ccc-c1}`). -/
theorem complexLineEuler_eq_singularCohomologyMap_of_fiberwise {B B' : Type} [TopologicalSpace B]
    [TopologicalSpace B'] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] {E : B → Type}
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] (hF : finrank ℂ F = 1) {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']
    [FiniteDimensional ℂ F'] {E' : B' → Type} [TopologicalSpace (TotalSpace F' E')]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)]
    [∀ b, IsScalarTower ℝ ℂ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']
    [VectorBundle ℂ F' E'] (hF' : finrank ℂ F' = 1) {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℂ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.2)) :
    complexLineEuler F' E' hF' =
      TopCat.singularCohomologyMap (TopCat.ofHom g) 2 (complexLineEuler F E hF) := by
  simp only [complexLineEuler,
    TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise hF hF' hφ]
  exact ConcreteCategory.congr_hom (uliftIntCohomIso_naturality (TopCat.ofHom g) 2) _

/-- A nowhere-vanishing section kills `complexLineEuler` (`\label{thm:sct-ccc-c1}`). -/
theorem complexLineEuler_eq_zero_of_forall_ne_zero {B : Type} [TopologicalSpace B] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℂ F] (E : B → Type) [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℂ F E] (hF : finrank ℂ F = 1) {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hs₀ : ∀ b, s b ≠ 0) :
    complexLineEuler F E hF = 0 := by
  simp [complexLineEuler, TauCeti.complexEulerClass_eq_zero_of_forall_ne_zero F E hF hs hs₀]

/-- Universal first Chern class `c₁(γ¹_N) ∈ H²(Gr₁(ℂ^N); ℤ)` (`\label{def:sct-ccc-c1}`). -/
def univFirstChernLine (N : ℕ) :
    (TopCat.of (finiteGrassmannian ℂ 1 N)).singularCohomology mZ ℤ mZ 2 :=
  complexLineEuler (Fin 1 → ℂ) (Tautological ℂ 1 N) (finrank_fin_fun ℂ)

/-- First Chern class `c₁(f) ∈ H²(B; ℤ)` of a continuous classifying map `f : B → Gr₁(ℂ^N)`
(`\label{def:sct-ccc-c1}`). -/
def firstChernLine {B : Type} [TopologicalSpace B] {N : ℕ} (f : C(B, finiteGrassmannian ℂ 1 N)) :
    (TopCat.of B).singularCohomology mZ ℤ mZ 2 :=
  TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (univFirstChernLine N)

/-- Naturality of `firstChernLine` under precomposition (`\label{thm:sct-ccc-c1}`). -/
@[simp] theorem firstChernLine_comp {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    {N : ℕ} (f : C(B, finiteGrassmannian ℂ 1 N)) (g : C(B', B)) :
    firstChernLine (f.comp g) =
      TopCat.singularCohomologyMap (TopCat.ofHom g) 2 (firstChernLine f) := by
  have h : TopCat.ofHom (f.comp g) = TopCat.ofHom g ≫ TopCat.ofHom f := rfl
  simp only [firstChernLine, h, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- `firstChernLine f` equals `complexLineEuler` of the pulled-back tautological line bundle
(`\label{thm:sct-ccc-c1}`). -/
theorem firstChernLine_eq_complexLineEuler {B : Type} [TopologicalSpace B] {N : ℕ}
    (f : C(B, finiteGrassmannian ℂ 1 N)) :
    firstChernLine f = complexLineEuler (Fin 1 → ℂ) ((⇑f) *ᵖ (Tautological ℂ 1 N))
      (finrank_fin_fun ℂ) :=
  (complexLineEuler_pullback (Fin 1 → ℂ) (Tautological ℂ 1 N) (finrank_fin_fun ℂ) f).symm

/-- On `ℂPⁿ`, `complexLineEuler (TautologicalLine n)` equals `ε • complexProjectiveHyperplaneClass`
for a unit `ε ∈ {1, -1}` (`\label{thm:sct-ccc-c1}`). -/
theorem complexLineEuler_tautologicalLine_eq_unit_smul (n : ℕ) :
    ∃ ε : ℤ, IsUnit ε ∧
      complexLineEuler ℂ (ComplexProjectiveSpace.TautologicalLine n) (finrank_self ℂ) =
        ε • AlgebraicTopology.complexProjectiveHyperplaneClass n ℤ := by
  let : VectorBundle ℝ ℂ (ComplexProjectiveSpace.TautologicalLine n) :=
    VectorBundle.restrictScalars ℝ ℂ ℂ (ComplexProjectiveSpace.TautologicalLine n)
  let E := ComplexProjectiveSpace.TautologicalLine n
  let o := VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
    (VectorBundleOrientation.complex ℂ E)
  have hF2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  let u₁ : (thomPair ℂ E).singularCohomology mZ ℤ mZ (finrank ℝ ℂ) :=
    AlgebraicTopology.complexProjectiveThomClass n ℤ
  have hu₁ : IsThomClass ℂ E u₁ := AlgebraicTopology.isThomClass_complexProjectiveThomClass n ℤ
  let u₂Raw : preIntPairCohom (thomPair ℂ E) (finrank ℝ ℂ) := hF2 ▸ o.thomClass hF2
  have hu₂Raw : preIntIsThomClass ℂ E u₂Raw := o.isThomClass_thomClass hF2
  let u₂ : (thomPair ℂ E).singularCohomology mZ ℤ mZ (finrank ℝ ℂ) :=
    (uliftIntPairCohomIso (thomPair ℂ E) (finrank ℝ ℂ)).hom u₂Raw
  have hu₂ : IsThomClass ℂ E u₂ := by
    rw [isThomClass_iff]
    refine ⟨inferInstance, fun b ↦ ?_⟩
    have hnat := ConcreteCategory.congr_hom
      (uliftIntPairCohomIso_naturality (fiberThomPairMap ℂ E b) (finrank ℝ ℂ)) u₂Raw
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [← hnat]
    let e := (uliftIntPairCohomIso (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b)))
      (finrank ℝ ℂ)).toLinearEquiv
    refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
    have hy : e.symm y ∈ Submodule.span ℤ
        {preIntPairCohomMap (fiberThomPairMap ℂ E b) (finrank ℝ ℂ) u₂Raw} := by
      rw [preIntIsThomClass_fiber ℂ E hu₂Raw b]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨c, by
      have h1 := congrArg e hc; rw [e.apply_symm_apply, e.map_smul] at h1; exact h1⟩
  have hbij₁ := hu₁.bijective_thomMap (M := mZ) (by rw [hF2]) (p := 0) (m := finrank ℝ ℂ)
    (zero_add _)
  have hbij₂ := hu₂.bijective_thomMap (M := mZ) (by rw [hF2]) (p := 0) (m := finrank ℝ ℂ)
    (zero_add _)
  have h0bij := AlgebraicTopology.bijective_smul_complexProjectiveHyperplaneClass_pow n ℤ
    (k := 0) (Nat.zero_le n)
  simp only [TopCat.singularCupPow_zero] at h0bij
  have hOne (u : (thomPair ℂ E).singularCohomology mZ ℤ mZ (finrank ℝ ℂ)) :
      thomMap ℂ E mZ (finrank ℝ ℂ) 0 (finrank ℝ ℂ) (zero_add _) u
        ((TopCat.of (ComplexProjectiveSpace n)).singularCohomologyOne ℤ) = u := by
    rw [TopCat.singularCohomologyOne_def]; exact thomMap_one ℂ E (zero_add _) u
  obtain ⟨a₀, ha₀⟩ := hbij₁.2 u₂; obtain ⟨ε, hεa⟩ := h0bij.2 a₀; dsimp only at hεa
  have hu₂_eq : u₂ = ε • u₁ := by
    rw [← ha₀, ← hεa, LinearMap.map_smul, hOne]
    exact int_smul_eq _ (AddCommGroup.toIntModule _) ε u₁
  obtain ⟨b₀, hb₀⟩ := hbij₂.2 u₁; obtain ⟨δ, hδb⟩ := h0bij.2 b₀; dsimp only at hδb
  have hu₁_eq : u₁ = δ • u₂ := by
    rw [← hb₀, ← hδb, LinearMap.map_smul, hOne]
    exact int_smul_eq _ (AddCommGroup.toIntModule _) δ u₂
  have hUnit : IsUnit ε := by
    have hmul : δ * ε = 1 := h0bij.1 <| hbij₁.1 <| by
      dsimp only
      rw [LinearMap.map_smul, LinearMap.map_smul, hOne,
        int_smul_eq _ (AddCommGroup.toIntModule _), int_smul_eq _ (AddCommGroup.toIntModule _),
        one_zsmul, mul_zsmul, ← hu₂_eq, ← hu₁_eq]
    exact ⟨⟨ε, δ, (mul_comm ε δ).trans hmul, hmul⟩, rfl⟩
  refine ⟨ε, hUnit, ?_⟩
  have hcast : ∀ {d : ℕ} (hd : d = 2) (x : preIntPairCohom (thomPair ℂ E) d),
      (uliftIntCohomIso (TopCat.of (ComplexProjectiveSpace n)) 2).hom
          (preIntCohomMap (zeroSectionHom ℂ E) 2 (preIntPairCohomπ (thomPair ℂ E) 2 (hd ▸ x))) =
        TauCeti.eulerClass mZ ℤ mZ ℂ E 2
          (hd ▸ (uliftIntPairCohomIso (thomPair ℂ E) d).hom x) := by
    rintro d rfl x
    simp only [TauCeti.eulerClass_def, ConcreteCategory.comp_apply]
    have hnat1 := ConcreteCategory.congr_hom
      (uliftIntCohomIso_naturality (zeroSectionHom ℂ E) 2) (preIntPairCohomπ (thomPair ℂ E) 2 x)
    have hnat2 := ConcreteCategory.congr_hom
      (uliftIntPairCohomIso_comp_pi (thomPair ℂ E) 2) x
    simp only [ConcreteCategory.comp_apply] at hnat1 hnat2; rw [hnat1, hnat2]
  have hcast_smul : ∀ {d : ℕ} (hd : d = 2)
      (a b : (thomPair ℂ E).singularCohomology mZ ℤ mZ d), a = ε • b →
      (hd ▸ a : (thomPair ℂ E).singularCohomology mZ ℤ mZ 2) = ε • (hd ▸ b) := by
    rintro d rfl a b h; exact h
  have h2cast := hcast_smul hF2 u₂ u₁ hu₂_eq
  have hraw : o.thomClass hF2 = (hF2 ▸ u₂Raw : preIntPairCohom (thomPair ℂ E) 2) := by
    have haux : ∀ {d : ℕ} (hd : d = 2) (x : preIntPairCohom (thomPair ℂ E) 2),
        x = (hd ▸ (hd.symm ▸ x : preIntPairCohom (thomPair ℂ E) d)) := by
      rintro d rfl x; rfl
    exact haux hF2 (o.thomClass hF2)
  rw [complexLineEuler, preIntComplexEuler_tautLine n rfl, hraw, hcast hF2 u₂Raw, h2cast,
    map_zsmul, AlgebraicTopology.complexProjectiveHyperplaneClass_def]; rfl

/-- `firstChernLine (grassmannianHomeomorph n)` agrees with `complexLineEuler (TautologicalLine n)`
(`\label{thm:sct-ccc-c1}`). -/
theorem firstChernLine_grassmannianHomeomorph (n : ℕ) :
    firstChernLine ⟨ComplexProjectiveSpace.grassmannianHomeomorph n,
        (ComplexProjectiveSpace.grassmannianHomeomorph n).continuous⟩ =
      complexLineEuler ℂ (ComplexProjectiveSpace.TautologicalLine n) (finrank_self ℂ) := by
  let g : C(ComplexProjectiveSpace n, finiteGrassmannian ℂ 1 (n + 1)) :=
    ⟨ComplexProjectiveSpace.grassmannianHomeomorph n,
      (ComplexProjectiveSpace.grassmannianHomeomorph n).continuous⟩
  have hEqSub (p : ComplexProjectiveSpace n) :
      (ComplexProjectiveSpace.lineProjection p).range =
        (g p).toEuclidean.starProjection.range := by
    dsimp only [g]
    rw [ContinuousMap.coe_mk, ComplexProjectiveSpace.range_lineProjection,
      Submodule.range_starProjection, ComplexProjectiveSpace.toEuclidean_grassmannianHomeomorph]
  let φ : ∀ p, ComplexProjectiveSpace.TautologicalLine n p ≃L[ℂ]
      Tautological ℂ 1 (n + 1) (g p) := fun p ↦
    (LinearEquiv.ofEq _ _ (hEqSub p)).toContinuousLinearEquiv
  let pGr : finiteGrassmannian ℂ 1 (n + 1) →
      EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
    fun V ↦ V.toEuclidean.starProjection
  have hφ : Continuous fun v : TotalSpace ℂ (ComplexProjectiveSpace.TautologicalLine n) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (g v.proj) (φ v.proj v.2) := by
    rw [(isEmbedding_totalSpace_range (Fin 1 → ℂ) pGr).continuous_iff]
    have hE := (isEmbedding_totalSpace_range ℂ
      (ComplexProjectiveSpace.lineProjection (n := n))).continuous
    exact (g.continuous.comp (continuous_fst.comp hE)).prodMk (continuous_snd.comp hE)
  exact (complexLineEuler_eq_singularCohomologyMap_of_fiberwise (finrank_fin_fun ℂ)
    (finrank_self ℂ) (g := g) (φ := φ) hφ).symm

/-- For `k ≤ n`, cup powers of `-firstChernLine (grassmannianHomeomorph n)` freely generate
`H^{2k}(ℂPⁿ; ℤ)` over `ℤ` (`\label{thm:sct-ccc-c1}`). -/
theorem bijective_smul_cp_neg_firstChern_pow (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    let ξ := -(firstChernLine ⟨ComplexProjectiveSpace.grassmannianHomeomorph n,
      (ComplexProjectiveSpace.grassmannianHomeomorph n).continuous⟩)
    Function.Bijective (fun c : ℤ ↦
      c • (TopCat.of (ComplexProjectiveSpace n)).singularCupPow ℤ ξ k) := by
  intro ξ
  obtain ⟨ε, hε, hEq⟩ := complexLineEuler_tautologicalLine_eq_unit_smul n
  have hξ : ξ = (-ε) • AlgebraicTopology.complexProjectiveHyperplaneClass n ℤ := by
    simp only [ξ, firstChernLine_grassmannianHomeomorph, hEq]; rw [← neg_zsmul]
  have hpow : (TopCat.of (ComplexProjectiveSpace n)).singularCupPow ℤ ξ k =
      (-ε) ^ k • (TopCat.of (ComplexProjectiveSpace n)).singularCupPow ℤ
        (AlgebraicTopology.complexProjectiveHyperplaneClass n ℤ) k := by
    rw [hξ]; clear hξ hEq hk
    induction k with
    | zero => simp [TopCat.singularCupPow_zero]
    | succ m ih =>
      rw [TopCat.singularCupPow_succ, TopCat.singularCupPow_succ, ih, map_zsmul,
        bilinear_zsmul_left, smul_smul, ← pow_succ]
  obtain ⟨u, hu⟩ := hε.neg.pow k
  have hcomp : (fun c : ℤ ↦ c • (TopCat.of (ComplexProjectiveSpace n)).singularCupPow ℤ ξ k) =
      (fun c : ℤ ↦ c • (TopCat.of (ComplexProjectiveSpace n)).singularCupPow ℤ
        (AlgebraicTopology.complexProjectiveHyperplaneClass n ℤ) k) ∘
        (fun c : ℤ ↦ c * (u : ℤ)) := funext fun c ↦ by
    simp only [Function.comp_apply, hpow, smul_smul, hu]
  rw [hcomp]
  have hBase := (AlgebraicTopology.bijective_smul_complexProjectiveHyperplaneClass_pow n ℤ hk).comp
    (Units.mulRight_bijective u)
  convert hBase using 1; ext c
  exact int_smul_eq (AddCommGroup.toIntModule _) inferInstance (c * (u : ℤ)) _

/-- Every degree of `H_p(ℂPⁿ; ℤ)` is finitely generated over `ℤ`. -/
theorem finite_singularHomology_cp (n p : ℕ) :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).obj
      (TopCat.of (ComplexProjectiveSpace n))) := by
  rcases Nat.even_or_odd p with ⟨i, rfl⟩ | hp
  · rw [← two_mul]
    by_cases hi : i ≤ n
    · exact Module.Finite.equiv
        (ComplexProjectiveSpace.singularHomologyIso mZ hi).toLinearEquiv.symm
    · have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * i)).obj mZ).obj
          (TopCat.of (ComplexProjectiveSpace n))) := ModuleCat.subsingleton_of_isZero
        (ComplexProjectiveSpace.isZero_singularHomology_of_lt (n := n) (k := 2 * i) mZ (by omega))
      exact @Module.Finite.of_finite _ _ _ _ _ Finite.of_subsingleton
  · have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).obj
        (TopCat.of (ComplexProjectiveSpace n))) := ModuleCat.subsingleton_of_isZero
      (ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := n) mZ hp)
    exact @Module.Finite.of_finite _ _ _ _ _ Finite.of_subsingleton

/-- Degree-indexed fiber basis index family for `ℂP^r`: `PUnit` in even degrees `2j ≤ 2r` and
`PEmpty` elsewhere (`\label{def:sct-ccc-cpidx}`). -/
@[expose] def cpIdx (r : ℕ) (p : ℕ) : Type :=
  if Even p ∧ p ≤ 2 * r then PUnit.{1} else PEmpty.{1}

theorem cpIdx_eq_punit {r p : ℕ} (h : Even p ∧ p ≤ 2 * r) : cpIdx r p = PUnit.{1} := ite_eq_left h
theorem cpIdx_eq_pempty {r p : ℕ} (h : ¬(Even p ∧ p ≤ 2 * r)) : cpIdx r p = PEmpty.{1} :=
  ite_eq_right h

instance instDecidableEqCpIdx (r : ℕ) : ∀ p, DecidableEq (cpIdx r p) := fun p ↦ by
  unfold cpIdx; split_ifs <;> infer_instance

theorem finite_cpIdx (r p : ℕ) : Finite (cpIdx r p) := by
  unfold cpIdx; split_ifs <;> infer_instance

/-- Fiberwise basis verification on `ℂP^r` for powers of `-firstChernLine`
in `H^*(ℂP^r; ℤ)`. -/
theorem cp_basis_of_neg_firstChern (r p : ℕ) :
    let X := TopCat.of (ComplexProjectiveSpace r)
    let ξ := -(firstChernLine ⟨ComplexProjectiveSpace.grassmannianHomeomorph r,
      (ComplexProjectiveSpace.grassmannianHomeomorph r).continuous⟩)
    let b : cpIdx r p → X.singularCohomology mZ ℤ mZ p :=
      if h : Even p ∧ p ≤ 2 * r then
        fun _ ↦ (show 2 * (p / 2) = p by obtain ⟨⟨k, hk⟩, _⟩ := h; omega) ▸
          X.singularCupPow ℤ ξ (p / 2)
      else fun i ↦ PEmpty.elim (by simpa [cpIdx, h] using i)
    LinearIndependent ℤ b ∧ ⊤ ≤ Submodule.span ℤ (Set.range b) := by
  intro X ξ b
  by_cases h : Even p ∧ p ≤ 2 * r
  · have hEq : 2 * (p / 2) = p := by obtain ⟨⟨k, hk⟩, _⟩ := h; omega
    have hTy : cpIdx r p = PUnit.{1} := by simp [cpIdx, h]
    let u0 : cpIdx r p := hTy ▸ PUnit.unit
    have hbij : Function.Bijective (fun c : ℤ ↦ c • b u0) := by
      have h0 := bijective_smul_cp_neg_firstChern_pow r (k := p / 2) (by omega)
      have hcast : ∀ {d : ℕ} (hd : d = p) (v : X.singularCohomology mZ ℤ mZ d),
          Function.Bijective (fun c : ℤ ↦ c • v) →
          Function.Bijective (fun c : ℤ ↦ c • (hd ▸ v : X.singularCohomology mZ ℤ mZ p)) := by
        rintro d rfl v hv; exact hv
      have h1 := hcast hEq (X.singularCupPow ℤ ξ (p / 2)) h0
      convert h1 using 2; simp [b, h]
    let : Unique (cpIdx r p) := hTy ▸ inferInstance
    refine ⟨?_, fun y _ ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro g hg i
      rw [Fintype.sum_unique] at hg
      have hi : i = default := Subsingleton.elim _ _
      have hu : default = u0 := Subsingleton.elim _ _
      rw [hi]
      exact hbij.1 (show g default • b u0 = (0 : ℤ) • b u0 by
        rw [← hu, int_smul_eq (AddCommGroup.toIntModule _) inferInstance, hg, zero_zsmul])
    · obtain ⟨c, hc⟩ := hbij.2 y
      have hu : default = u0 := Subsingleton.elim _ _
      exact (Submodule.mem_span_range_iff_exists_fun ℤ).2
        ⟨fun _ ↦ c, by
          rw [Fintype.sum_unique, hu, ← int_smul_eq (AddCommGroup.toIntModule _) inferInstance]
          exact hc⟩
  · have hSub : Subsingleton (X.singularCohomology mZ ℤ mZ p) := by
      rw [not_and_or, Nat.not_even_iff_odd, not_le] at h
      exact ModuleCat.subsingleton_of_isZero <| h.elim
        (ComplexProjectiveSpace.isZero_singularCohomology_of_odd mZ mZ)
        (ComplexProjectiveSpace.isZero_singularCohomology_of_lt mZ mZ)
    have : IsEmpty (cpIdx r p) := by unfold cpIdx; simp only [h, ↓reduceIte]; exact inferInstance
    refine ⟨linearIndependent_empty_type, fun y _ ↦ ?_⟩
    rw [hSub.elim y 0]; exact Submodule.zero_mem _

/-- Invariance of `firstChernLine` under a constant injective linear map between ambient spaces. -/
private lemma firstChernLine_eq_of_linearInj {B : Type} [TopologicalSpace B] {A C : ℕ}
    (f : C(B, finiteGrassmannian ℂ 1 A)) (h : C(B, finiteGrassmannian ℂ 1 C))
    (T : (Fin A → ℂ) →ₗ[ℂ] (Fin C → ℂ)) (hTinj : Function.Injective T)
    (hTmem : ∀ b v, v ∈ (f b).1 → T v ∈ (h b).1) :
    firstChernLine h = firstChernLine f := by
  rw [firstChernLine_eq_complexLineEuler, firstChernLine_eq_complexLineEuler]
  let φ : ∀ b : B, ((⇑f) *ᵖ (Tautological ℂ 1 A)) b ≃L[ℂ]
      ((⇑h) *ᵖ (Tautological ℂ 1 C)) b := fun b ↦ by
    let L : Tautological ℂ 1 A (f b) →ₗ[ℂ] Tautological ℂ 1 C (h b) :=
      { toFun := fun v ↦ ⟨WithLp.toLp 2 (T (WithLp.ofLp v.1)), by
          rw [Submodule.range_starProjection, finiteGrassmannian.mem_toEuclidean, WithLp.ofLp_toLp]
          exact hTmem b _ (by simpa [Submodule.range_starProjection] using v.2)⟩
        map_add' := fun _ _ ↦ Subtype.ext <| WithLp.ofLp_injective 2 (map_add T _ _)
        map_smul' := fun _ _ ↦ Subtype.ext <| WithLp.ofLp_injective 2 (map_smul T _ _) }
    have hInj : Function.Injective L := fun u v huv ↦ Subtype.ext <| WithLp.ofLp_injective 2 <|
      hTinj (by simpa [L] using congrArg (fun z : Tautological ℂ 1 C _ ↦ WithLp.ofLp z.1) huv)
    have hFr : finrank ℂ (Tautological ℂ 1 A (f b)) = finrank ℂ (Tautological ℂ 1 C (h b)) := by
      rw [(tautologicalEquiv ℂ 1 A _).finrank_eq, (f b).2,
        (tautologicalEquiv ℂ 1 C _).finrank_eq, (h b).2]
    exact (LinearEquiv.ofBijective L
      ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFr).1 hInj⟩)
        |>.toContinuousLinearEquiv
  let pC : finiteGrassmannian ℂ 1 C →
      EuclideanSpace ℂ (Fin C) →L[ℂ] EuclideanSpace ℂ (Fin C) :=
    fun V ↦ V.toEuclidean.starProjection
  let pA : finiteGrassmannian ℂ 1 A →
      EuclideanSpace ℂ (Fin A) →L[ℂ] EuclideanSpace ℂ (Fin A) :=
    fun V ↦ V.toEuclidean.starProjection
  have hφ : Continuous fun v : TotalSpace (Fin 1 → ℂ) ((⇑f) *ᵖ (Tautological ℂ 1 A)) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := (⇑h) *ᵖ (Tautological ℂ 1 C))
        v.proj (φ v.proj v.2) := by
    rw [(inducing_pullbackTotalSpaceEmbedding (B := _) (F := Fin 1 → ℂ)
      (E := Tautological ℂ 1 C) (⇑h)).continuous_iff, continuous_prodMk]
    refine ⟨FiberBundle.continuous_proj _ _, ?_⟩
    rw [(isEmbedding_totalSpace_range (Fin 1 → ℂ) pC).continuous_iff]
    have hE := (isEmbedding_totalSpace_range (Fin 1 → ℂ) pA).continuous.comp
      (Pullback.continuous_lift (Fin 1 → ℂ) (Tautological ℂ 1 A) (⇑f))
    exact (h.continuous.comp (FiberBundle.continuous_proj _ _)).prodMk
      ((PiLp.continuous_toLp 2 _).comp ((LinearMap.continuous_of_finiteDimensional T).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hE))))
  exact ((complexLineEuler_eq_singularCohomologyMap_of_fiberwise (finrank_fin_fun ℂ)
    (finrank_fin_fun ℂ) (g := ContinuousMap.id _) (φ := φ) hφ).trans
    (by rw [show TopCat.ofHom (ContinuousMap.id _) = 𝟙 (TopCat.of B) from rfl,
          TopCat.singularCohomologyMap_id, ModuleCat.id_apply])).symm

/-- **Segre Tensor Additivity of `firstChernLine`** on `Gr₁(ℂ^N) × Gr₁(ℂ^M)`:
`c₁(γ₁^N ⊗ γ₁^M) = pr₁^* c₁(γ₁^N) + pr₂^* c₁(γ₁^M)` (`\label{thm:sct-ccc-c1}`). -/
theorem firstChernLine_tensorGrassmann_univ (N M : ℕ) :
    firstChernLine ⟨fun p : finiteGrassmannian ℂ 1 N × finiteGrassmannian ℂ 1 M ↦
        tensorGrassmann p.1 p.2, continuous_tensorGrassmann 1 1 N M⟩ =
      TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 2 (univFirstChernLine N) +
      TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 2 (univFirstChernLine M) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hEmpty : IsEmpty (finiteGrassmannian ℂ 1 0) := ⟨fun V ↦ by
      have h := V.2; have hle := Submodule.finrank_le V.1
      rw [finrank_fin_fun] at hle; omega⟩
    have : IsEmpty (finiteGrassmannian ℂ 1 0 × finiteGrassmannian ℂ 1 M) :=
      isEmpty_prod.mpr (Or.inl hEmpty)
    exact (ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_isEmpty mZ ℤ mZ _ 2)).elim _ _
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · have hEmpty : IsEmpty (finiteGrassmannian ℂ 1 0) := ⟨fun V ↦ by
      have h := V.2; have hle := Submodule.finrank_le V.1
      rw [finrank_fin_fun] at hle; omega⟩
    have : IsEmpty (finiteGrassmannian ℂ 1 N × finiteGrassmannian ℂ 1 0) :=
      isEmpty_prod.mpr (Or.inr hEmpty)
    exact (ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_isEmpty mZ ℤ mZ _ 2)).elim _ _
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  let eN := ComplexProjectiveSpace.grassmannianHomeomorph n
  let eM := ComplexProjectiveSpace.grassmannianHomeomorph m
  let eNM := eN.prodCongr eM
  let X := TopCat.of (ComplexProjectiveSpace n)
  let Y := TopCat.of (ComplexProjectiveSpace m)
  let XY : TopCat.{0} := X ⊗ Y
  let fNM : XY ⟶
      TopCat.of (finiteGrassmannian ℂ 1 (n + 1) × finiteGrassmannian ℂ 1 (m + 1)) :=
    TopCat.ofHom ⟨eNM, eNM.continuous⟩
  let fNMInv : TopCat.of (finiteGrassmannian ℂ 1 (n + 1) × finiteGrassmannian ℂ 1 (m + 1)) ⟶
      XY :=
    TopCat.ofHom ⟨eNM.symm, eNM.symm.continuous⟩
  have hIso : IsIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) fNM 2) :=
    ⟨⟨TopCat.singularCohomologyMap fNMInv 2,
      by rw [← TopCat.singularCohomologyMap_comp,
           show fNMInv ≫ fNM = 𝟙 _ from TopCat.ext fun x ↦ eNM.apply_symm_apply x,
           TopCat.singularCohomologyMap_id],
      by rw [← TopCat.singularCohomologyMap_comp,
           show fNM ≫ fNMInv = 𝟙 _ from TopCat.ext fun x ↦ eNM.symm_apply_apply x,
           TopCat.singularCohomologyMap_id]⟩⟩
  apply ((ConcreteCategory.isIso_iff_bijective _).1 hIso).1
  rw [map_add]
  let pr₁ : XY ⟶ X := CartesianMonoidalCategory.fst X Y
  let pr₂ : XY ⟶ Y := CartesianMonoidalCategory.snd X Y
  let gN : C(ComplexProjectiveSpace n, finiteGrassmannian ℂ 1 (n + 1)) := ⟨eN, eN.continuous⟩
  let gM : C(ComplexProjectiveSpace m, finiteGrassmannian ℂ 1 (m + 1)) := ⟨eM, eM.continuous⟩
  let ξN : X.singularCohomology mZ ℤ mZ 2 := firstChernLine gN
  let ξM : Y.singularCohomology mZ ℤ mZ 2 := firstChernLine gM
  let segMap : C(finiteGrassmannian ℂ 1 (n + 1) × finiteGrassmannian ℂ 1 (m + 1),
      finiteGrassmannian ℂ 1 ((n + 1) * (m + 1))) :=
    ⟨fun p ↦ tensorGrassmann p.1 p.2, continuous_tensorGrassmann 1 1 (n + 1) (m + 1)⟩
  let seg : C(↑XY, finiteGrassmannian ℂ 1 ((n + 1) * (m + 1))) := segMap.comp fNM.hom
  have hLhs : TopCat.singularCohomologyMap fNM 2 (firstChernLine segMap) = firstChernLine seg :=
    (firstChernLine_comp segMap fNM.hom).symm
  have hR1 : TopCat.singularCohomologyMap fNM 2
      (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 2
        (univFirstChernLine (n + 1))) = TopCat.singularCohomologyMap pr₁ 2 ξN := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    simp only [ξN, firstChernLine, ← ConcreteCategory.comp_apply,
      ← TopCat.singularCohomologyMap_comp]
    have h : fNM ≫ TopCat.ofHom ContinuousMap.fst = pr₁ ≫ TopCat.ofHom gN :=
      TopCat.ext fun _ ↦ rfl
    rw [h]
  have hR2 : TopCat.singularCohomologyMap fNM 2
      (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 2
        (univFirstChernLine (m + 1))) = TopCat.singularCohomologyMap pr₂ 2 ξM := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    simp only [ξM, firstChernLine, ← ConcreteCategory.comp_apply,
      ← TopCat.singularCohomologyMap_comp]
    have h : fNM ≫ TopCat.ofHom ContinuousMap.snd = pr₂ ≫ TopCat.ofHom gM :=
      TopCat.ext fun _ ↦ rfl
    rw [h]
  rw [hLhs, hR1, hR2]
  -- Apply Leray-Hirsch to `pr₁ : X × Y → X` with fiber `Y = ℂP^m`.
  let c : ∀ p, cpIdx m p → XY.singularCohomology mZ ℤ mZ p := fun p i ↦
    if h : Even p ∧ p ≤ 2 * m then
      TopCat.singularCohomologyMap pr₂ p
        ((show 2 * (p / 2) = p by obtain ⟨⟨k, hk⟩, _⟩ := h; omega) ▸
          Y.singularCupPow ℤ (-ξM) (p / 2))
    else PEmpty.elim (by simpa [cpIdx, h] using i)
  let htr : LocalTrivOver pr₁ Y Set.univ :=
    ⟨(Homeomorph.Set.univ (ComplexProjectiveSpace n × ComplexProjectiveSpace m)).trans
      ((Homeomorph.Set.univ (ComplexProjectiveSpace n)).symm.prodCongr (Homeomorph.refl _)),
      fun _ ↦ rfl⟩
  have hLH := lerayHirschMap_bijective_of_compactSpace (k := ℤ) (E := XY) (B := X) (F := Y)
    pr₁ 2 c (fun p _ ↦ finite_cpIdx m p) (fun p _ ↦ finite_singularHomology_cp m p) fun _ ↦
    ⟨Set.univ, isOpen_univ, Set.mem_univ _, htr, fun x p ↦ by
      have hfib : htr.fiberIncl x ≫ pr₂ = 𝟙 Y := TopCat.ext fun y ↦ by
        rw [ConcreteCategory.comp_apply, LocalTrivOver.fiberIncl_apply]; rfl
      have hcp : (fun i : cpIdx m p ↦ TopCat.singularCohomologyMap (htr.fiberIncl x) p (c p i)) =
          (if h : Even p ∧ p ≤ 2 * m then
            fun _ ↦ (show 2 * (p / 2) = p by obtain ⟨⟨k, hk⟩, _⟩ := h; omega) ▸
              Y.singularCupPow ℤ (-ξM) (p / 2)
          else fun i ↦ PEmpty.elim (by simpa [cpIdx, h] using i)) := funext fun i ↦ by
        dsimp only [c]; split_ifs with h
        · rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hfib,
            TopCat.singularCohomologyMap_id, ModuleCat.id_apply]
        · exact PEmpty.elim (by simpa [cpIdx, h] using i)
      rw [hcp]; exact cp_basis_of_neg_firstChern m p⟩
  -- Decompose `firstChernLine seg` as `pr₁^*(a₂) + pr₁^*(a₀) ⌣ pr₂^*(-ξM)`.
  let cp0 : cpIdx m 0 := (show cpIdx m 0 = PUnit.{1} by simp [cpIdx]) ▸ PUnit.unit
  let cp2 : 1 ≤ m → cpIdx m 2 := fun hm ↦
    (show cpIdx m 2 = PUnit.{1} by simp [cpIdx, even_two]; omega) ▸ PUnit.unit
  obtain ⟨z, hz⟩ := hLH.2 (firstChernLine seg)
  have hzExp : firstChernLine seg =
      TopCat.singularCohomologyMap pr₁ 2 (z ⟨⟨(0, 2), rfl⟩, cp0⟩) +
      (if hm : 1 ≤ m then
        XY.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom 0 2 2 rfl
          (TopCat.singularCohomologyMap pr₁ 0 (z ⟨⟨(2, 0), rfl⟩, cp2 hm⟩))
          (TopCat.singularCohomologyMap pr₂ 2 (-ξM))
      else 0) := hz.symm.trans <| by
    conv_lhs => rw [← DirectSum.sum_support_of z]
    rw [map_sum]
    let j0 : LHIdx (cpIdx m) 2 := ⟨⟨(0, 2), rfl⟩, cp0⟩
    have hsupp : ∀ j : LHIdx (cpIdx m) 2, j = j0 ∨
        (∃ hm : 1 ≤ m, j = ⟨⟨(2, 0), rfl⟩, cp2 hm⟩) := fun ⟨⟨⟨p, q⟩, hpq⟩, i⟩ ↦ by
      have hp2 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      rcases hp2 with rfl | rfl | rfl
      · obtain rfl : q = 2 := by omega
        left; refine Sigma.ext (Subtype.ext rfl) (heq_of_eq ?_)
        have : Subsingleton (cpIdx m 0) :=
          (show cpIdx m 0 = PUnit.{1} by simp [cpIdx]) ▸ inferInstance
        exact Subsingleton.elim _ _
      · exfalso; have : ¬ Even (1 : ℕ) := by decide
        exact PEmpty.elim (by simpa [cpIdx, this] using i)
      · obtain rfl : q = 0 := by omega
        by_cases hm : 1 ≤ m
        · right; refine ⟨hm, Sigma.ext (Subtype.ext rfl) (heq_of_eq ?_)⟩
          have : Subsingleton (cpIdx m 2) :=
            (show cpIdx m 2 = PUnit.{1} by simp [cpIdx, even_two]; omega) ▸ inferInstance
          exact Subsingleton.elim _ _
        · exfalso; have h2 : ¬ (Even (2 : ℕ) ∧ 2 ≤ 2 * m) := by omega
          simp only [cpIdx, h2, ↓reduceIte] at i; exact i.elim
    have hT0 : lerayHirschMap pr₁ 2 c (DirectSum.of _ j0 (z j0)) =
        TopCat.singularCohomologyMap pr₁ 2 (z j0) := by
      rw [← DirectSum.lof_eq_of ℤ, lerayHirschMap_lof]
      have hc0 : c 0 j0.2 = XY.singularCohomologyOne ℤ := by
        dsimp only [c]; split_ifs with h
        · change TopCat.singularCohomologyMap pr₂ 0 (Y.singularCupPow ℤ (-ξM) 0) = _
          rw [TopCat.singularCupPow_zero, TopCat.singularCohomologyMap_singularCohomologyOne]
        · exact absurd ⟨Even.zero, Nat.zero_le _⟩ h
      rw [hc0]
      simpa only [eqToHom_refl, ModuleCat.id_apply] using
        XY.singularCup_singularCohomologyOne_right ℤ rfl
          (TopCat.singularCohomologyMap pr₁ 2 (z j0))
    by_cases hm : 1 ≤ m
    · simp only [hm, ↓reduceDIte]
      let j2 : LHIdx (cpIdx m) 2 := ⟨⟨(2, 0), rfl⟩, cp2 hm⟩
      have hne : j0 ≠ j2 := fun h ↦ by
        have := congrArg (fun x : LHIdx (cpIdx m) 2 ↦ x.1.1.1) h; simp [j0, j2] at this
      have hT2 : lerayHirschMap pr₁ 2 c (DirectSum.of _ j2 (z j2)) =
          XY.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom 0 2 2 rfl
            (TopCat.singularCohomologyMap pr₁ 0 (z j2))
            (TopCat.singularCohomologyMap pr₂ 2 (-ξM)) := by
        rw [← DirectSum.lof_eq_of ℤ, lerayHirschMap_lof]
        have hc2 : c 2 j2.2 = TopCat.singularCohomologyMap pr₂ 2 (-ξM) := by
          dsimp only [c]; split_ifs with h
          · rw [TopCat.singularCupPow_one]; rfl
          · exact absurd ⟨even_two, by omega⟩ h
        rw [hc2]
      have hsub : z.support ⊆ ({j0, j2} : Finset (LHIdx (cpIdx m) 2)) := fun j _ ↦ by
        rcases hsupp j with rfl | ⟨_, rfl⟩ <;> simp [j0, j2]
      rw [Finset.sum_subset hsub fun j _ hjnot ↦ by
        rw [DFinsupp.notMem_support_iff.mp hjnot, map_zero, map_zero],
        Finset.sum_pair hne, hT0, hT2]
    · simp only [hm, ↓reduceDIte, add_zero]
      have hsub : z.support ⊆ ({j0} : Finset (LHIdx (cpIdx m) 2)) := fun j _ ↦ by
        rcases hsupp j with rfl | ⟨hm', _⟩
        · simp
        · exact absurd hm' hm
      rw [Finset.sum_subset hsub fun j _ hjnot ↦ by
        rw [DFinsupp.notMem_support_iff.mp hjnot, map_zero, map_zero],
        Finset.sum_singleton, hT0]
  -- Evaluate `a₂` and `a₀` by restricting to the two coordinate slices `i₁ : X → X × Y` and
  -- `i₂ : Y → X × Y` through `basePoint`.
  let p₀ : ComplexProjectiveSpace n := ComplexProjectiveSpace.basePoint n
  let q₀ : ComplexProjectiveSpace m := ComplexProjectiveSpace.basePoint m
  let i₁ : X ⟶ XY := TopCat.ofHom ⟨fun x ↦ (x, q₀), continuous_id.prodMk continuous_const⟩
  let i₂ : Y ⟶ XY := TopCat.ofHom ⟨fun y ↦ (p₀, y), continuous_const.prodMk continuous_id⟩
  have h0bijX := AlgebraicTopology.bijective_smul_complexProjectiveHyperplaneClass_pow n ℤ
    (k := 0) (Nat.zero_le n)
  simp only [TopCat.singularCupPow_zero] at h0bijX
  -- Fiberwise isomorphism `seg ∘ i₁ ≃ gN` and `seg ∘ i₂ ≃ gM` via Kronecker with `e₀`.
  have he0 {k : ℕ} : (Pi.single 0 (1 : ℂ) : Fin (k + 1) → ℂ) ∈
      (ComplexProjectiveSpace.grassmannianHomeomorph k (ComplexProjectiveSpace.basePoint k)).1 := by
    have hmem : WithLp.toLp 2 (Pi.single 0 (1 : ℂ) : Fin (k + 1) → ℂ) ∈
        (ComplexProjectiveSpace.grassmannianHomeomorph k
          (ComplexProjectiveSpace.basePoint k)).toEuclidean := by
      rw [ComplexProjectiveSpace.toEuclidean_grassmannianHomeomorph,
        ComplexProjectiveSpace.basePoint_def, ComplexProjectiveSpace.lineSubmodule_mk,
        Submodule.mem_span_singleton]
      exact ⟨1, by simp [EuclideanSpace.single]⟩
    exact finiteGrassmannian.mem_toEuclidean.mp hmem
  have hi₁_seg : TopCat.singularCohomologyMap i₁ 2 (firstChernLine seg) = ξN := by
    change TopCat.singularCohomologyMap (TopCat.ofHom i₁.hom) 2 (firstChernLine seg) = ξN
    rw [← firstChernLine_comp]
    let T₁ : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin ((n + 1) * (m + 1)) → ℂ) :=
      { toFun := fun v ↦ kronVec v (Pi.single 0 1)
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [kronVec, add_mul]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [kronVec, mul_assoc] }
    exact firstChernLine_eq_of_linearInj gN (seg.comp i₁.hom) T₁
      (fun u v huv ↦ funext fun a ↦ by
        simpa [T₁, kronVec] using congrFun huv (finProdFinEquiv (a, 0)))
      fun x v hv ↦ kronVec_mem_tensorGrassmann (eN x) (eM q₀) hv he0
  have hi₂_seg : TopCat.singularCohomologyMap i₂ 2 (firstChernLine seg) = ξM := by
    change TopCat.singularCohomologyMap (TopCat.ofHom i₂.hom) 2 (firstChernLine seg) = ξM
    rw [← firstChernLine_comp]
    let T₂ : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin ((n + 1) * (m + 1)) → ℂ) :=
      { toFun := fun w ↦ kronVec (Pi.single 0 1) w
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [kronVec, mul_add]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [kronVec]; ring }
    exact firstChernLine_eq_of_linearInj gM (seg.comp i₂.hom) T₂
      (fun u v huv ↦ funext fun b ↦ by
        simpa [T₂, kronVec] using congrFun huv (finProdFinEquiv (0, b)))
      fun y w hw ↦ kronVec_mem_tensorGrassmann (eN p₀) (eM y) he0 hw
  -- Compute the two coefficients from `hi₁_seg` and `hi₂_seg`.
  have hpr₁i₁ : i₁ ≫ pr₁ = 𝟙 X := TopCat.ext fun _ ↦ rfl
  have hpr₂i₂ : i₂ ≫ pr₂ = 𝟙 Y := TopCat.ext fun _ ↦ rfl
  have hConstZero {A B : TopCat.{0}} (b₀ : B) (f : A ⟶ B) (hf : ∀ a, f a = b₀)
      (y : B.singularCohomology mZ ℤ mZ 2) : TopCat.singularCohomologyMap f 2 y = 0 := by
    let pt := TopCat.of PUnit.{1}
    let f2 : pt ⟶ B := TopCat.ofHom (ContinuousMap.const pt b₀)
    have hfac : f = TopCat.ofHom (ContinuousMap.const _ PUnit.unit) ≫ f2 := TopCat.ext hf
    have hzero : TopCat.singularCohomologyMap f2 2 y = 0 :=
      (ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_contractibleSpace
        mZ ℤ mZ pt (n := 2) (by omega))).elim _ _
    rw [hfac, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hzero, map_zero]
  have hpr₂i₁_zero : ∀ y : Y.singularCohomology mZ ℤ mZ 2,
      TopCat.singularCohomologyMap i₁ 2 (TopCat.singularCohomologyMap pr₂ 2 y) = 0 := fun y ↦ by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    exact hConstZero q₀ (i₁ ≫ pr₂) (fun _ ↦ rfl) y
  have hpr₁i₂_zero : ∀ x : X.singularCohomology mZ ℤ mZ 2,
      TopCat.singularCohomologyMap i₂ 2 (TopCat.singularCohomologyMap pr₁ 2 x) = 0 := fun x ↦ by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    exact hConstZero p₀ (i₂ ≫ pr₁) (fun _ ↦ rfl) x
  have ha₂ : z ⟨⟨(0, 2), rfl⟩, cp0⟩ = ξN := by
    have h1 := hi₁_seg.symm.trans (congrArg (TopCat.singularCohomologyMap i₁ 2) hzExp)
    rw [map_add, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      hpr₁i₁, TopCat.singularCohomologyMap_id, ModuleCat.id_apply] at h1
    have h2 : TopCat.singularCohomologyMap i₁ 2
        (if hm : 1 ≤ m then XY.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom 0 2 2 rfl
          (TopCat.singularCohomologyMap pr₁ 0 (z ⟨⟨(2, 0), rfl⟩, cp2 hm⟩))
          (TopCat.singularCohomologyMap pr₂ 2 (-ξM))
        else 0) = 0 := by
      split_ifs with hm
      · rw [← TopCat.singularCup_naturality, hpr₂i₁_zero, map_zero]
      · exact map_zero _
    rw [h2, add_zero] at h1; exact h1.symm
  rw [hzExp, ha₂]
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceDIte]
    obtain ⟨b, hb⟩ := h0bijX.2 (z ⟨⟨(2, 0), rfl⟩, cp2 hm⟩); dsimp only at hb
    have hCupL (y : XY.singularCohomology mZ ℤ mZ 2) :
        XY.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom 0 2 2 rfl
          (TopCat.singularCohomologyMap pr₁ 0 (z ⟨⟨(2, 0), rfl⟩, cp2 hm⟩)) y = b • y := by
      rw [← hb, LinearMap.map_smul, TopCat.singularCohomologyMap_singularCohomologyOne,
        bilinear_smul_left, XY.singularCup_singularCohomologyOne_left ℤ rfl]
      exact int_smul_eq _ (AddCommGroup.toIntModule _) b y
    rw [hCupL]
    have hbEq : b = -1 := by
      have h1 := hi₂_seg.symm.trans (congrArg (TopCat.singularCohomologyMap i₂ 2) hzExp)
      simp only [hm, ↓reduceDIte] at h1
      rw [map_add, hpr₁i₂_zero, zero_add, hCupL, map_zsmul, ← ConcreteCategory.comp_apply,
        ← TopCat.singularCohomologyMap_comp, hpr₂i₂, TopCat.singularCohomologyMap_id,
        ModuleCat.id_apply] at h1
      have hbijM := bijective_smul_cp_neg_firstChern_pow m (k := 1) hm
      change Function.Bijective (fun c : ℤ ↦ c • Y.singularCupPow ℤ (-ξM) 1) at hbijM
      have hpow1 : Y.singularCupPow ℤ (-ξM) 1 = -ξM := by rw [TopCat.singularCupPow_one]; rfl
      simp only [hpow1] at hbijM
      exact hbijM.1 (h1.symm.trans (by dsimp only; rw [neg_one_zsmul, neg_neg]))
    rw [hbEq, neg_one_zsmul, map_neg, neg_neg]
  · simp only [hm, ↓reduceDIte]; obtain rfl : m = 0 := by omega
    have h0M : ξM = 0 := (ModuleCat.subsingleton_of_isZero
      (ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := 0) mZ mZ (m := 2)
        (by omega))).elim _ _
    rw [h0M, map_zero]

/-- General **Tensor Additivity of `firstChernLine`**: for any space `B` and line bundles
`f : C(B, Gr₁(ℂ^N))`, `g : C(B, Gr₁(ℂ^M))`, `c₁(f ⊗ g) = c₁(f) + c₁(g)`
(`\label{thm:sct-ccc-c1}`). -/
theorem firstChernLine_tensor {B : Type} [TopologicalSpace B] {N M : ℕ}
    (f : C(B, finiteGrassmannian ℂ 1 N)) (g : C(B, finiteGrassmannian ℂ 1 M)) :
    firstChernLine ⟨fun b ↦ tensorGrassmann (f b) (g b),
        (continuous_tensorGrassmann 1 1 N M).comp (f.continuous.prodMk g.continuous)⟩ =
      firstChernLine f + firstChernLine g := by
  let fg : C(B, finiteGrassmannian ℂ 1 N × finiteGrassmannian ℂ 1 M) :=
    ⟨fun b ↦ (f b, g b), f.continuous.prodMk g.continuous⟩
  have hcomp : (⟨fun b ↦ tensorGrassmann (f b) (g b), (continuous_tensorGrassmann 1 1 N M).comp
      (f.continuous.prodMk g.continuous)⟩ : C(B, finiteGrassmannian ℂ 1 (N * M))) =
      (⟨fun p ↦ tensorGrassmann p.1 p.2, continuous_tensorGrassmann 1 1 N M⟩ : C(_, _)).comp fg :=
    rfl
  rw [hcomp, firstChernLine_comp, firstChernLine_tensorGrassmann_univ, map_add]
  simp only [firstChernLine, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
  rfl
end FirstChernLine
section GroundWitness
/-- Ground witness: `firstChernLine` of the tautological line on `ℂP¹` is nonzero and vanishes on
`ℂP⁰` (`\label{prop:sct-glc-ground}`). -/
theorem ground_and_sharpness_grassmannLineChern :
    firstChernLine ⟨ComplexProjectiveSpace.grassmannianHomeomorph 1,
        (ComplexProjectiveSpace.grassmannianHomeomorph 1).continuous⟩ ≠ 0 ∧
      firstChernLine ⟨ComplexProjectiveSpace.grassmannianHomeomorph 0,
        (ComplexProjectiveSpace.grassmannianHomeomorph 0).continuous⟩ = 0 := by
  refine ⟨fun h0 ↦ ?_, (ModuleCat.subsingleton_of_isZero
    (ComplexProjectiveSpace.isZero_singularCohomology_of_lt
      (n := 0) mZ mZ (m := 2) (by omega))).elim _ _⟩
  have hbij := bijective_smul_cp_neg_firstChern_pow 1 (k := 1) le_rfl
  have hpow1 : (TopCat.of (ComplexProjectiveSpace 1)).singularCupPow ℤ (-(firstChernLine
      ⟨ComplexProjectiveSpace.grassmannianHomeomorph 1,
        (ComplexProjectiveSpace.grassmannianHomeomorph 1).continuous⟩)) 1 = 0 := by
    rw [TopCat.singularCupPow_one, h0, neg_zero, map_zero]
  exact one_ne_zero (hbij.1 (show (1 : ℤ) • _ = (0 : ℤ) • _ by rw [hpow1, zsmul_zero, zsmul_zero]))
end GroundWitness
end PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
