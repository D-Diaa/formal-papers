module

public import PaperLib.Analysis.BanachLocalTheory.SymmetricJohnPosition

import PaperLib.Analysis.BanachLocalTheory.BlockSimplexVolume
import PaperLib.Analysis.BanachLocalTheory.TensorLowerBounds
import PaperLib.Geometry.IsotropicConvex.MeanNorm
import PaperLib.Geometry.Symmetrization.MeanWidthBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Volume Radius and Volume Ratio of Three-Fold Projective Tensors

This module establishes sharp two-sided asymptotics for the normalized pullback unit-ball volume
and the volume ratio of the three-fold `PiLp` projective tensor product
`PaperLib.PiLpProjectiveTriple p q r ι ι ι` over `ℝ` for exponents `1 ≤ p ≤ q ≤ 2 ≤ r ≤ ∞` under
standard Lean axioms:

1. **Normalized volume bounds (`PiLp.exists_volume_rpow_piLpProjectiveTriple_bounds`)**: proves
   `c * n ^ (-2 - r⁻¹) ≤ vol(Φ_{p, q, r}⁻¹(B)) ^ (1 / n^3) ≤ C * n ^ (-2 - r⁻¹)`.
   The lower bound embeds the block $\ell_1$-of-$\ell_\infty$ simplex
   `PaperLib.MeasureTheory.blockSupSimplex` into the pullback ball via Hölder comparison on
   $\ell^r(\iota) \hookrightarrow \ell^\infty(\iota)$ and
   `PaperLib.MeasureTheory.volume_real_blockSupSimplex_rpow_lower_bound`.
   The upper bound transports the pullback ball
   to a convex body in `EuclideanSpace ℝ (Fin (n ^ 3))` and combines Urysohn's inequality
   (`ConvexBody.volumeRadius_le_meanRadius`), the spherical–Gaussian support-function identity
   (`ConvexBody.integral_innerSupportFun_stdGaussian_eq`), the Gaussian norm lower bound
   (`ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian`), the Gaussian trilinear
   expectation bound (`PiLp.integral_finiteMultilinearNorm_two_two_two_stdGaussian_le`), and
   the Euclidean unit ball radius scaling
   (`NormedSpace.exists_euclidean_unitBall_volume_rpow_bounds`).
2. **Asymptotic volume ratio formula
   (`PiLp.exists_volumeRatio_piLpProjectiveTriple_asymp_opNorm`)**:
   combines the symmetric John-position volume ratio scaling theorem
   (`PiLp.exists_volumeRatio_piLpProjectiveTriple_bounds`) with
   `PiLp.exists_volume_rpow_piLpProjectiveTriple_bounds` to establish
   `c₁ * n ^ (-1/2 - r⁻¹) * ‖id_{p, q, r}‖ ≤ volumeRatio(Π_{p, q, r}) ≤`
   `c₂ * n ^ (-1/2 - r⁻¹) * ‖id_{p, q, r}‖`.

## Main declarations

- `PiLp.exists_volume_rpow_piLpProjectiveTriple_bounds`: sharp $\Theta(n^{-2 - r^{-1}})$ bounds
  for the normalized volume of the pullback unit ball.
- `PiLp.exists_volumeRatio_piLpProjectiveTriple_asymp_opNorm`: sharp
  $\Theta(n^{-1/2 - r^{-1}} \|\mathrm{id}_{p, q, r}\|)$ volume ratio asymptotics.
-/

public section

namespace PiLp

open MeasureTheory ProbabilityTheory
open PaperLib
open scoped ENNReal InnerProductSpace NNReal PiLp Real RealInnerProductSpace

section Helpers

private noncomputable def elemTriple {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : PiLp r (fun _ : ι₃ ↦ ℝ)) :
    PiLpProjectiveTriple p q r ι₁ ι₂ ι₃ :=
  ⟨(⟨u ⊗ₜ[ℝ] v⟩ :
      TauCeti.ProjectiveTensor ℝ (PiLp p (fun _ : ι₁ ↦ ℝ)) (PiLp q (fun _ : ι₂ ↦ ℝ))) ⊗ₜ[ℝ]
    w⟩

private lemma norm_elemTriple {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : PiLp r (fun _ : ι₃ ↦ ℝ)) :
    ‖elemTriple u v w‖ = ‖u‖ * ‖v‖ * ‖w‖ := by
  simp [elemTriple, TauCeti.ProjectiveTensor.norm_mk_tmul]

private lemma elemTriple_sum_right {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ α : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (s : Finset α)
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : α → PiLp r (fun _ : ι₃ ↦ ℝ)) :
    elemTriple u v (∑ a ∈ s, w a) = ∑ a ∈ s, elemTriple u v (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [elemTriple, TauCeti.ProjectiveTensor.mk_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, elemTriple, TensorProduct.tmul_add,
      TauCeti.ProjectiveTensor.mk_add] at ih ⊢
    exact congrArg (_ + ·) ih

private lemma elemTriple_smul_right {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (c : ℝ)
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : PiLp r (fun _ : ι₃ ↦ ℝ)) :
    elemTriple u v (c • w) = c • elemTriple u v w := by
  rw [elemTriple, elemTriple, TensorProduct.tmul_smul, TauCeti.ProjectiveTensor.mk_smul]

private noncomputable def pairBilin {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    (a : ι × ι × ι → ℝ) :
    PiLp r (fun _ : ι ↦ ℝ) →ₗ[ℝ]
      (PiLp p (fun _ : ι ↦ ℝ) →ₗ[ℝ] PiLp q (fun _ : ι ↦ ℝ) →ₗ[ℝ] ℝ) where
  toFun w :=
    LinearMap.mk₂ ℝ
      (fun u v ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) * u.ofLp i * v.ofLp j * w.ofLp k)
      (fun u₁ u₂ v ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib])
      (fun c u v ↦ by simp [smul_eq_mul, mul_left_comm _ c, mul_assoc, ← Finset.mul_sum])
      (fun u v₁ v₂ ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib])
      (fun c u v ↦ by simp [smul_eq_mul, mul_left_comm _ c, mul_assoc, ← Finset.mul_sum])
  map_add' w₁ w₂ := by
    ext u v
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    ext u v
    simp [smul_eq_mul, mul_left_comm _ c, mul_assoc, ← Finset.mul_sum]

private noncomputable def outerBilin {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : ι × ι × ι → ℝ) :
    TauCeti.ProjectiveTensor ℝ
        (PiLp p (fun _ : ι ↦ ℝ)) (PiLp q (fun _ : ι ↦ ℝ)) →ₗ[ℝ]
      PiLp r (fun _ : ι ↦ ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun z w ↦ TensorProduct.lift (pairBilin a w) z.toTensorProduct)
    (fun z₁ z₂ w ↦ by simp [TauCeti.ProjectiveTensor.toTensorProduct_add, map_add])
    (fun c z w ↦ by simp [TauCeti.ProjectiveTensor.toTensorProduct_smul, map_smul])
    (fun z w₁ w₂ ↦ by
      simp only [map_add]
      generalize z.toTensorProduct = u
      induction u using TensorProduct.inductionOn with
      | tmul u v => simp
      | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel)
    (fun c z w ↦ by
      simp only [map_smul]
      generalize z.toTensorProduct = u
      induction u using TensorProduct.inductionOn with
      | tmul u v => simp [smul_eq_mul]
      | add t₁ t₂ ih₁ ih₂ => simp only [map_add, smul_add, ih₁, ih₂])

private noncomputable def tripleFunctionalOfArray {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (a : ι × ι × ι → ℝ) : PiLpProjectiveTriple p q r ι ι ι →ₗ[ℝ] ℝ where
  toFun t := TensorProduct.lift (outerBilin a) t.toTensorProduct
  map_add' t₁ t₂ := by simp [TauCeti.ProjectiveTensor.toTensorProduct_add, map_add]
  map_smul' c t := by simp [TauCeti.ProjectiveTensor.toTensorProduct_smul, map_smul]

private lemma tripleFunctionalOfArray_tmul {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (a : ι × ι × ι → ℝ) (u : PiLp p (fun _ : ι ↦ ℝ)) (v : PiLp q (fun _ : ι ↦ ℝ))
    (w : PiLp r (fun _ : ι ↦ ℝ)) :
    tripleFunctionalOfArray a (elemTriple u v w) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) * u i * v j * w k := by
  simp [tripleFunctionalOfArray, outerBilin, pairBilin, elemTriple]

private lemma tripleFunctionalOfArray_basisEquiv {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (a : ι × ι × ι → ℝ) (b : EuclideanSpace ℝ (ι × ι × ι)) :
    tripleFunctionalOfArray a (piLpProjectiveTripleBasisEquiv p q r ι ι ι b) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) * b (i, j, k) := by
  classical
  rw [piLpProjectiveTripleBasisEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, show (⟨(⟨PiLp.single p i (1 : ℝ) ⊗ₜ[ℝ] PiLp.single q j (1 : ℝ)⟩ :
      TauCeti.ProjectiveTensor ℝ (PiLp p (fun _ : ι ↦ ℝ)) (PiLp q (fun _ : ι ↦ ℝ))) ⊗ₜ[ℝ]
      PiLp.single r k (1 : ℝ)⟩ : PiLpProjectiveTriple p q r ι ι ι) =
    elemTriple (PiLp.single p i (1 : ℝ)) (PiLp.single q j (1 : ℝ))
      (PiLp.single r k (1 : ℝ)) from rfl,
    tripleFunctionalOfArray_tmul, smul_eq_mul]
  let ei : PiLp p (fun _ : ι ↦ ℝ) := PiLp.single p i (1 : ℝ)
  let ej : PiLp q (fun _ : ι ↦ ℝ) := PiLp.single q j (1 : ℝ)
  let ek : PiLp r (fun _ : ι ↦ ℝ) := PiLp.single r k (1 : ℝ)
  have hsingle : (∑ i' : ι, ∑ j' : ι, ∑ k' : ι, a (i', j', k') * ei i' * ej j' * ek k') =
      a (i, j, k) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp [ei, ej, ek]
        · intro k' _ hk'; simp [ek, hk']
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j' _ hj'; simp [ej, hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'; simp [ei, hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsingle, mul_comm]

private lemma norm_pairBilin_le {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (a : ι × ι × ι → ℝ)
    (w : PiLp r (fun _ : ι ↦ ℝ)) (u : PiLp p (fun _ : ι ↦ ℝ)) (v : PiLp q (fun _ : ι ↦ ℝ)) :
    ‖pairBilin a w u v‖ ≤
      (MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) * ‖w‖) *
        ‖u‖ * ‖v‖ := by
  have hpqr : ∀ m : Fin 3, 1 ≤ (![p, q, r] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> dsimp <;> exact Fact.out
  have hmul := MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod
    hpqr (trilinearOfArray a) ![u.ofLp, v.ofLp, w.ofLp]
  have hprod : (∏ m : Fin 3,
      ‖(WithLp.toLp (![p, q, r] m) (![u.ofLp, v.ofLp, w.ofLp] m) :
        PiLp (![p, q, r] m) (fun _ : ι ↦ ℝ))‖) = ‖u‖ * ‖v‖ * ‖w‖ := by
    rw [Fin.prod_univ_three]
    rfl
  change ‖trilinearOfArray a ![u.ofLp, v.ofLp, w.ofLp]‖ ≤ _
  calc ‖trilinearOfArray a ![u.ofLp, v.ofLp, w.ofLp]‖
      ≤ MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) *
          ∏ m : Fin 3, ‖(WithLp.toLp (![p, q, r] m) (![u.ofLp, v.ofLp, w.ofLp] m) :
            PiLp (![p, q, r] m) (fun _ : ι ↦ ℝ))‖ := hmul
    _ = MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) *
          (‖u‖ * ‖v‖ * ‖w‖) := by rw [hprod]
    _ = (MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) * ‖w‖) *
          ‖u‖ * ‖v‖ := by ring

private lemma norm_tripleFunctionalOfArray_le {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (a : ι × ι × ι → ℝ)
    (t : PiLpProjectiveTriple p q r ι ι ι) :
    ‖tripleFunctionalOfArray a t‖ ≤
      MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) * ‖t‖ := by
  set M := MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a)
  have hM_nonneg : 0 ≤ M :=
    MultilinearMap.finiteMultilinearNorm_nonneg ![p, q, r] (trilinearOfArray a)
  have hinner : ∀ (z : TauCeti.ProjectiveTensor ℝ
        (PiLp p (fun _ : ι ↦ ℝ)) (PiLp q (fun _ : ι ↦ ℝ)))
      (w : PiLp r (fun _ : ι ↦ ℝ)),
      normSeminorm ℝ ℝ (TensorProduct.lift (outerBilin a) (z ⊗ₜ[ℝ] w)) ≤
        M * (‖z‖ * ‖w‖) := by
    intro z w
    rw [TensorProduct.lift.tmul]
    have hpair : ∀ (u : PiLp p (fun _ : ι ↦ ℝ)) (v : PiLp q (fun _ : ι ↦ ℝ)),
        normSeminorm ℝ ℝ (TensorProduct.lift (pairBilin a w) (u ⊗ₜ[ℝ] v)) ≤
          (M * ‖w‖) * (‖u‖ * ‖v‖) := by
      intro u v
      rw [TensorProduct.lift.tmul, coe_normSeminorm]
      exact (norm_pairBilin_le a w u v).trans_eq (by ring)
    have hlift_z := TensorProduct.apply_le_mul_projectiveSeminorm
      (mul_nonneg hM_nonneg (norm_nonneg w)) hpair z.toTensorProduct
    change ‖TensorProduct.lift (pairBilin a w) z.toTensorProduct‖ ≤ _ at hlift_z
    rw [← TauCeti.ProjectiveTensor.norm_def] at hlift_z
    exact hlift_z.trans_eq (by ring)
  have hlift_t := TensorProduct.apply_le_mul_projectiveSeminorm hM_nonneg hinner t.toTensorProduct
  change ‖tripleFunctionalOfArray a t‖ ≤
    M * TensorProduct.projectiveSeminorm ℝ _ _ t.toTensorProduct at hlift_t
  rwa [← TauCeti.ProjectiveTensor.norm_def] at hlift_t

private lemma finiteMultilinearNorm_le_rpow_mul_two_two_two {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hq2 : q ≤ 2) (h2r : 2 ≤ r)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ (ι → ℝ)) ℝ) :
    MultilinearMap.finiteMultilinearNorm ![p, q, r] T ≤
      (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) *
        MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T := by
  have hpqr : ∀ m : Fin 3, 1 ≤ (![p, q, r] : Fin 3 → ℝ≥0∞) m := by
    intro m
    fin_cases m
    · exact hp
    · exact hp.trans hpq
    · exact (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans h2r
  have hp2 : ∀ m : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> norm_num
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine (MultilinearMap.finiteMultilinearNorm_le_iff hpqr T).mpr fun x hx ↦ ?_
  have hx0_p : ‖(WithLp.toLp p (x 0) : PiLp p (fun _ : ι ↦ ℝ))‖ ≤ 1 := hx 0
  have hx1_q : ‖(WithLp.toLp q (x 1) : PiLp q (fun _ : ι ↦ ℝ))‖ ≤ 1 := hx 1
  have hx2_r : ‖(WithLp.toLp r (x 2) : PiLp r (fun _ : ι ↦ ℝ))‖ ≤ 1 := hx 2
  have hx0 : ‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))‖ ≤ 1 :=
    (PiLp.norm_toLp_le_of_le hp (hpq.trans hq2) (x 0)).trans hx0_p
  have hx1 : ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))‖ ≤ 1 :=
    (PiLp.norm_toLp_le_of_le (hp.trans hpq) hq2 (x 1)).trans hx1_q
  have hx2 : ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖ ≤
      (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by
    have hmon := PiLp.card_rpow_mul_norm_toLp_le_of_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) h2r (x 2)
    have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by rw [ENNReal.toReal_inv]; norm_num
    rw [h2inv] at hmon
    have hr_bound : (Fintype.card ι : ℝ) ^ (-(r⁻¹).toReal) *
        ‖(WithLp.toLp r (x 2) : PiLp r (fun _ : ι ↦ ℝ))‖ ≤
        (Fintype.card ι : ℝ) ^ (-(r⁻¹).toReal) :=
      mul_le_of_le_one_right (Real.rpow_nonneg hN_pos.le _) hx2_r
    calc ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖
        = (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) *
            ((Fintype.card ι : ℝ) ^ (-(1 / 2 : ℝ)) *
              ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖) := by
          rw [← mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ (-(r⁻¹).toReal) :=
          mul_le_mul_of_nonneg_left (hmon.trans hr_bound) (Real.rpow_nonneg hN_pos.le _)
      _ = (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by
          rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
  have hmul := MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod hp2 T x
  rw [Fin.prod_univ_three] at hmul
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hmul
  have hprod : ‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
      ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
      ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖ ≤
      (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by
    calc ‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
          ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
          ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖
        ≤ 1 * 1 * (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by gcongr
      _ = (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by ring
  calc ‖T x‖
      ≤ MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T *
          (‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
            ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
            ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖) := hmul
    _ ≤ MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T *
          (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) :=
        mul_le_mul_of_nonneg_left hprod (MultilinearMap.finiteMultilinearNorm_nonneg _ _)
    _ = (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) *
          MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T := mul_comm _ _

private lemma finiteMultilinearNorm_two_two_two_le_norm {ι : Type*} [Fintype ι]
    (g : EuclideanSpace ℝ (ι × ι × ι)) :
    MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp) ≤ ‖g‖ := by
  have hp2 : ∀ m : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> norm_num
  refine (MultilinearMap.finiteMultilinearNorm_le_iff hp2 _).mpr fun x hx ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (x 0)
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (x 1)
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (x 2)
  let pvec : EuclideanSpace ℝ (ι × ι × ι) :=
    WithLp.toLp 2 (fun p : ι × ι × ι ↦ u.ofLp p.1 * v.ofLp p.2.1 * w.ofLp p.2.2)
  have hinner : ⟪pvec, g⟫_ℝ = trilinearOfArray g.ofLp ![u.ofLp, v.ofLp, w.ofLp] := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [pvec, trilinearOfArray_apply, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hpvec_norm : ‖pvec‖ = ‖u‖ * ‖v‖ * ‖w‖ := by
    have hsq : ‖pvec‖ ^ 2 = (‖u‖ * ‖v‖ * ‖w‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [pvec]
      calc ∑ i : ι, ∑ j : ι, ∑ k : ι, (u.ofLp i * v.ofLp j * w.ofLp k) ^ 2
          = ∑ i : ι, ∑ j : ι, ∑ k : ι, u.ofLp i ^ 2 * v.ofLp j ^ 2 * w.ofLp k ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ i : ι, u.ofLp i ^ 2) * (∑ j : ι, v.ofLp j ^ 2) * (∑ k : ι, w.ofLp k ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (‖u‖ * ‖v‖ * ‖w‖) ^ 2 := by
            rw [← EuclideanSpace.real_norm_sq_eq u, ← EuclideanSpace.real_norm_sq_eq v,
              ← EuclideanSpace.real_norm_sq_eq w]
            ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hx_eq : x = ![u.ofLp, v.ofLp, w.ofLp] := by
    ext m i
    fin_cases m <;> rfl
  have hu : ‖u‖ ≤ 1 := hx 0
  have hv : ‖v‖ ≤ 1 := hx 1
  have hw : ‖w‖ ≤ 1 := hx 2
  rw [hx_eq, ← hinner]
  calc ‖⟪pvec, g⟫_ℝ‖ ≤ ‖pvec‖ * ‖g‖ := abs_real_inner_le_norm _ _
    _ = (‖u‖ * ‖v‖ * ‖w‖) * ‖g‖ := by rw [hpvec_norm]
    _ ≤ (1 * 1 * 1) * ‖g‖ := by gcongr
    _ = ‖g‖ := by ring

private lemma lipschitzWith_one_finiteMultilinearNorm_two_two_two {ι : Type*} [Fintype ι] :
    LipschitzWith 1 (fun g : EuclideanSpace ℝ (ι × ι × ι) ↦
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp)) := by
  have hp2 : ∀ m : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> norm_num
  have hsub : ∀ g₁ g₂ : EuclideanSpace ℝ (ι × ι × ι),
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₁.ofLp) -
        MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₂.ofLp) ≤
      ‖g₁ - g₂‖ := by
    intro g₁ g₂
    rw [sub_le_iff_le_add']
    refine (MultilinearMap.finiteMultilinearNorm_le_iff hp2 _).mpr fun x hx ↦ ?_
    have h1 : trilinearOfArray g₁.ofLp x =
        trilinearOfArray g₂.ofLp x + trilinearOfArray (g₁ - g₂).ofLp x := by
      simp only [trilinearOfArray_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    have hprod : ∏ m : Fin 3, ‖(WithLp.toLp (![2, 2, 2] m) (x m) :
        PiLp (![2, 2, 2] m) (fun _ : ι ↦ ℝ))‖ ≤ 1 :=
      Finset.prod_le_one₀
        (fun m _ ↦ by
          fin_cases m
          · exact norm_nonneg (WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))
          · exact norm_nonneg (WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))
          · exact norm_nonneg (WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ)))
        (fun m _ ↦ hx m)
    have h2 : ‖trilinearOfArray g₂.ofLp x‖ ≤
        MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₂.ofLp) :=
      (MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod
        hp2 (trilinearOfArray g₂.ofLp) x).trans
        (mul_le_of_le_one_right (MultilinearMap.finiteMultilinearNorm_nonneg _ _) hprod)
    have h3 : ‖trilinearOfArray (g₁ - g₂).ofLp x‖ ≤ ‖g₁ - g₂‖ :=
      (MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod
        hp2 (trilinearOfArray (g₁ - g₂).ofLp) x).trans
        ((mul_le_of_le_one_right
          (MultilinearMap.finiteMultilinearNorm_nonneg _ _) hprod).trans
          (finiteMultilinearNorm_two_two_two_le_norm (g₁ - g₂)))
    calc ‖trilinearOfArray g₁.ofLp x‖
        = ‖trilinearOfArray g₂.ofLp x + trilinearOfArray (g₁ - g₂).ofLp x‖ := by rw [h1]
      _ ≤ ‖trilinearOfArray g₂.ofLp x‖ + ‖trilinearOfArray (g₁ - g₂).ofLp x‖ := norm_add_le _ _
      _ ≤ MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₂.ofLp) +
            ‖g₁ - g₂‖ := add_le_add h2 h3
  refine lipschitzWith_iff_dist_le_mul.mpr fun g₁ g₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  exact ⟨hsub g₁ g₂, by simpa only [dist_eq_norm, norm_sub_rev] using hsub g₂ g₁⟩

private lemma piLpProjectiveTriple_volume_rpow_lower {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = n)
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (h2r : 2 ≤ r) :
    (2 / Real.exp 1) * (n : ℝ) ^ (-2 - (r⁻¹).toReal) ≤
      (MeasureTheory.volume.real
        (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹'
          Metric.closedBall 0 1)) ^ (1 / (n ^ 3 : ℝ)) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let R : ℝ := (n : ℝ) ^ (-(r⁻¹).toReal)
  have hR : 0 ≤ R := Real.rpow_nonneg hn_pos.le _
  let e₁ : (ι × ι) ≃ Fin (n ^ 2) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, hcard, sq])
  let e₂ : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let eIdx : (ι × ι × ι) ≃ (Σ _ : Fin (n ^ 2), Fin n) :=
    (Equiv.prodAssoc ι ι ι).symm.trans
      ((e₁.prodCongr e₂).trans (Equiv.sigmaEquivProd (Fin (n ^ 2)) (Fin n)).symm)
  let eCurry : (Fin (n ^ 2) → Fin n → ℝ) ≃ᵐ ((Σ _ : Fin (n ^ 2), Fin n) → ℝ) :=
    (MeasurableEquiv.piCurry (fun (_ : Fin (n ^ 2)) (_ : Fin n) ↦ ℝ)).symm
  let ePerm : ((Σ _ : Fin (n ^ 2), Fin n) → ℝ) ≃ᵐ ((ι × ι × ι) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin (n ^ 2), Fin n ↦ ℝ) eIdx).symm
  let eLp : ((ι × ι × ι) → ℝ) ≃ᵐ EuclideanSpace ℝ (ι × ι × ι) :=
    MeasurableEquiv.toLp 2 (ι × ι × ι → ℝ)
  let T : (Fin (n ^ 2) → Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (ι × ι × ι) :=
    eCurry.trans (ePerm.trans eLp)
  have hT_apply : ∀ (x : Fin (n ^ 2) → Fin n → ℝ) (t : ι × ι × ι),
      (T x).ofLp t = x (e₁ (t.1, t.2.1)) (e₂ t.2.2) := by
    intro x t
    change ((MeasurableEquiv.toLp 2 (ι × ι × ι → ℝ)) (ePerm (eCurry x))).ofLp t = _
    rw [MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp]
    change (Equiv.piCongrLeft (fun _ : Σ _ : Fin (n ^ 2), Fin n ↦ ℝ) eIdx).symm
      (eCurry x) t = _
    rw [Equiv.piCongrLeft_symm_apply]
    change ((MeasurableEquiv.piCurry (fun (_ : Fin (n ^ 2)) (_ : Fin n) ↦ ℝ)).symm x)
      (eIdx t) = _
    rw [MeasurableEquiv.coe_piCurry_symm]
    rfl
  have h1 : MeasurePreserving eCurry
      (volume : Measure (Fin (n ^ 2) → Fin n → ℝ))
      (Measure.pi fun _ : (Σ _ : Fin (n ^ 2), Fin n) ↦ (volume : Measure ℝ)) := by
    have hc := (TauCeti.measurePreserving_piCurry
      (fun (_ : Fin (n ^ 2)) (_ : Fin n) ↦ (volume : Measure ℝ))).symm
      (MeasurableEquiv.piCurry (fun (_ : Fin (n ^ 2)) (_ : Fin n) ↦ ℝ))
    simpa only [volume_pi] using hc
  have h2 : MeasurePreserving ePerm
      (Measure.pi fun _ : (Σ _ : Fin (n ^ 2), Fin n) ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : ι × ι × ι ↦ (volume : Measure ℝ)) :=
    (measurePreserving_piCongrLeft
      (fun _ : Σ _ : Fin (n ^ 2), Fin n ↦ (volume : Measure ℝ)) eIdx).symm _
  have h3 : MeasurePreserving eLp
      (Measure.pi fun _ : ι × ι × ι ↦ (volume : Measure ℝ))
      (volume : Measure (EuclideanSpace ℝ (ι × ι × ι))) := by
    rw [← volume_pi]
    convert (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι × ι × ι)).symm
      (MeasurableEquiv.toLp 2 (ι × ι × ι → ℝ)).symm using 1
    simp [eLp]
  have hT_mp : MeasurePreserving T volume volume := h3.comp (h2.comp h1)
  let K : Set (EuclideanSpace ℝ (ι × ι × ι)) :=
    PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹' Metric.closedBall 0 1
  have hsub : PaperLib.MeasureTheory.blockSupSimplex (n ^ 2) n R ⊆ T ⁻¹' K := by
    intro x hx
    rw [PaperLib.MeasureTheory.mem_blockSupSimplex] at hx
    let a : EuclideanSpace ℝ (ι × ι × ι) := T x
    let w : ι → ι → PiLp r (fun _ : ι ↦ ℝ) :=
      fun i j ↦ WithLp.toLp r (fun k : ι ↦ a (i, j, k))
    have hdecomp : piLpProjectiveTripleBasisEquiv p q r ι ι ι a =
        ∑ i : ι, ∑ j : ι,
          elemTriple (PiLp.single p i (1 : ℝ)) (PiLp.single q j (1 : ℝ)) (w i j) := by
      rw [piLpProjectiveTripleBasisEquiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hw : w i j = ∑ k : ι, a (i, j, k) • PiLp.single r k (1 : ℝ) := by
        ext k; simp [w, Finset.sum_apply, Pi.single_apply]
      rw [hw, elemTriple_sum_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [elemTriple_smul_right]; rfl
    have htri : ‖piLpProjectiveTripleBasisEquiv p q r ι ι ι a‖ ≤
        ∑ ij : ι × ι, ‖w ij.1 ij.2‖ := by
      rw [hdecomp, ← Fintype.sum_prod_type (f := fun ij : ι × ι ↦
        elemTriple (PiLp.single p ij.1 (1 : ℝ)) (PiLp.single q ij.2 (1 : ℝ)) (w ij.1 ij.2))]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
      rw [norm_elemTriple, PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, abs_one,
        one_mul, one_mul]
    have hw_le : ∀ i j : ι, ‖w i j‖ ≤ (n : ℝ) ^ (r⁻¹).toReal * ‖x (e₁ (i, j))‖ := by
      intro i j
      have hmon := PiLp.card_rpow_mul_norm_toLp_le_of_le
        ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans h2r) (le_top : r ≤ ⊤) (fun k : ι ↦ a (i, j, k))
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, neg_zero, Real.rpow_zero, one_mul,
        hcard, PiLp.norm_toLp] at hmon
      have hsup : ‖(fun k : ι ↦ a (i, j, k))‖ ≤ ‖x (e₁ (i, j))‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ ?_
        rw [show a (i, j, k) = x (e₁ (i, j)) (e₂ k) from hT_apply x (i, j, k)]
        exact norm_le_pi_norm (x (e₁ (i, j))) (e₂ k)
      calc ‖w i j‖
          = (n : ℝ) ^ (r⁻¹).toReal * ((n : ℝ) ^ (-(r⁻¹).toReal) * ‖w i j‖) := by
            rw [← mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (n : ℝ) ^ (r⁻¹).toReal * ‖(fun k : ι ↦ a (i, j, k))‖ :=
            mul_le_mul_of_nonneg_left hmon (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (n : ℝ) ^ (r⁻¹).toReal * ‖x (e₁ (i, j))‖ :=
            mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hn_pos.le _)
    have hnorm_le : ‖piLpProjectiveTripleBasisEquiv p q r ι ι ι a‖ ≤ 1 := by
      calc ‖piLpProjectiveTripleBasisEquiv p q r ι ι ι a‖
          ≤ ∑ ij : ι × ι, ‖w ij.1 ij.2‖ := htri
        _ ≤ ∑ ij : ι × ι, (n : ℝ) ^ (r⁻¹).toReal * ‖x (e₁ ij)‖ :=
            Finset.sum_le_sum fun ij _ ↦ hw_le ij.1 ij.2
        _ = (n : ℝ) ^ (r⁻¹).toReal * ∑ ij : ι × ι, ‖x (e₁ ij)‖ := by rw [← Finset.mul_sum]
        _ = (n : ℝ) ^ (r⁻¹).toReal * ∑ b : Fin (n ^ 2), ‖x b‖ := by
            rw [Equiv.sum_comp e₁ (fun b ↦ ‖x b‖)]
        _ ≤ (n : ℝ) ^ (r⁻¹).toReal * R :=
            mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hn_pos.le _)
        _ = 1 := by
            dsimp only [R]
            rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    exact mem_closedBall_zero_iff.mpr hnorm_le
  let e₀ := (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι).toContinuousLinearEquiv
  have hK_meas : MeasurableSet K :=
    (Metric.isClosed_closedBall.preimage e₀.continuous).measurableSet
  have hK_compact : IsCompact K := by
    have himg : K = e₀.symm '' Metric.closedBall (0 : PiLpProjectiveTriple p q r ι ι ι) 1 := by
      ext y; simp only [K, Set.mem_preimage, Set.mem_image]
      refine ⟨fun hy ↦ ⟨e₀ y, hy, e₀.symm_apply_apply y⟩, fun ⟨z, hz, hzy⟩ ↦ ?_⟩
      change e₀ y ∈ Metric.closedBall 0 1
      rw [← hzy, e₀.apply_symm_apply]
      exact hz
    rw [himg]
    exact (isCompact_closedBall _ _).image e₀.symm.continuous
  have hvol_le : volume (PaperLib.MeasureTheory.blockSupSimplex (n ^ 2) n R) ≤ volume K := by
    calc volume (PaperLib.MeasureTheory.blockSupSimplex (n ^ 2) n R)
        ≤ volume (T ⁻¹' K) := measure_mono hsub
      _ = volume K := hT_mp.measure_preimage hK_meas.nullMeasurableSet
  have hvol_real_le :
      MeasureTheory.volume.real (PaperLib.MeasureTheory.blockSupSimplex (n ^ 2) n R) ≤
        MeasureTheory.volume.real K := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono hK_compact.measure_lt_top.ne hvol_le
  have hrpow_le :
      (MeasureTheory.volume.real (PaperLib.MeasureTheory.blockSupSimplex (n ^ 2) n R)) ^
          (1 / (n ^ 3 : ℝ)) ≤
        (MeasureTheory.volume.real K) ^ (1 / (n ^ 3 : ℝ)) :=
    Real.rpow_le_rpow measureReal_nonneg hvol_real_le (by positivity)
  have hpow3 : ((n ^ 2 * n : ℕ) : ℝ) = (n ^ 3 : ℝ) := by push_cast; ring
  have hcoef : (2 / (Real.exp 1 * ((n ^ 2 : ℕ) : ℝ))) * R =
      (2 / Real.exp 1) * (n : ℝ) ^ (-2 : ℝ) * R := by
    have hpow2 : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    rw [hpow2, Nat.cast_pow]; ring
  have hsimp := PaperLib.MeasureTheory.volume_real_blockSupSimplex_rpow_lower_bound
    (n ^ 2) n (one_le_pow₀ hn) hn hR
  rw [hpow3, hcoef] at hsimp
  calc (2 / Real.exp 1) * (n : ℝ) ^ (-2 - (r⁻¹).toReal)
      = (2 / Real.exp 1) * ((n : ℝ) ^ (-2 : ℝ) * R) := by
        dsimp only [R]; rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
    _ = (2 / Real.exp 1) * (n : ℝ) ^ (-2 : ℝ) * R := by ring
    _ ≤ (MeasureTheory.volume.real (PaperLib.MeasureTheory.blockSupSimplex (n ^ 2) n R)) ^
          (1 / (n ^ 3 : ℝ)) := hsimp
    _ ≤ (MeasureTheory.volume.real K) ^ (1 / (n ^ 3 : ℝ)) := hrpow_le

private lemma piLpProjectiveTriple_volume_rpow_upper.{u} (C₀ c₀ : ℝ)
    (hC₀_pos : 0 < C₀) (hc₀_pos : 0 < c₀)
    (hgauss : ∀ (ι : Type u) [Fintype ι] [Nonempty ι] [DecidableEq ι],
      ∫ g : EuclideanSpace ℝ (ι × ι × ι),
        MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp)
          ∂stdGaussian (EuclideanSpace ℝ (ι × ι × ι)) ≤ C₀ * Real.sqrt (Fintype.card ι))
    (hball : ∀ (d : ℕ), 1 ≤ d →
      c₀ * Real.sqrt d ≤
        (MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
          (-(1 / (d : ℝ))))
    {n : ℕ} (hn : 1 ≤ n)
    {ι : Type u} [Fintype ι] (hcard : Fintype.card ι = n)
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq2 : q ≤ 2) (h2r : 2 ≤ r) :
    (MeasureTheory.volume.real
      (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹'
        Metric.closedBall 0 1)) ^ (1 / (n ^ 3 : ℝ)) ≤
      (Real.sqrt 2 * C₀ * c₀⁻¹) * (n : ℝ) ^ (-2 - (r⁻¹).toReal) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
  let E := EuclideanSpace ℝ (Fin (n ^ 3))
  let E' := EuclideanSpace ℝ (ι × ι × ι)
  have hE_nontriv : Nontrivial E := by
    refine (Module.finrank_pos_iff (R := ℝ)).mp ?_
    rw [finrank_euclideanSpace_fin]
    exact hd_pos
  let eIdx : (ι × ι × ι) ≃ Fin (n ^ 3) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, hcard, pow_three])
  let eProd : E ≃ₗᵢ[ℝ] E' := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx.symm
  let e₀ : E' ≃L[ℝ] PiLpProjectiveTriple p q r ι ι ι :=
    (piLpProjectiveTripleBasisEquiv p q r ι ι ι).toContinuousLinearEquiv
  let eAll : E ≃L[ℝ] PiLpProjectiveTriple p q r ι ι ι := eProd.toContinuousLinearEquiv.trans e₀
  let K : Set E' :=
    PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹' Metric.closedBall 0 1
  let K_fin : Set E := eProd ⁻¹' K
  have hK_fin_conv : Convex ℝ K_fin := by
    have hpre : K_fin = eAll ⁻¹' Metric.closedBall (0 : PiLpProjectiveTriple p q r ι ι ι) 1 := by
      ext y; rfl
    rw [hpre]
    exact (convex_closedBall (0 : PiLpProjectiveTriple p q r ι ι ι) 1).linear_preimage
      eAll.toLinearMap
  have hK_fin_comp : IsCompact K_fin := by
    have himg :
        K_fin = eAll.symm '' Metric.closedBall (0 : PiLpProjectiveTriple p q r ι ι ι) 1 := by
      ext y
      simp only [K_fin, K, Set.mem_preimage, Set.mem_image]
      refine ⟨fun hy ↦ ⟨eAll y, hy, eAll.symm_apply_apply y⟩, fun ⟨z, hz, hzy⟩ ↦ ?_⟩
      change eAll y ∈ Metric.closedBall 0 1
      rw [← hzy, eAll.apply_symm_apply]
      exact hz
    rw [himg]
    exact (isCompact_closedBall _ _).image eAll.symm.continuous
  have hK_fin_ne : K_fin.Nonempty := ⟨0, by simp [K_fin, K]⟩
  let KB : ConvexBody E := ⟨K_fin, hK_fin_conv, hK_fin_comp, hK_fin_ne⟩
  have hK_meas : MeasurableSet K :=
    (Metric.isClosed_closedBall.preimage e₀.continuous).measurableSet
  have hvol_eq : MeasureTheory.volume.real (KB : Set E) = MeasureTheory.volume.real K := by
    change MeasureTheory.volume.real K_fin = MeasureTheory.volume.real K
    rw [measureReal_def, measureReal_def, eProd.measurePreserving.measure_preimage
      hK_meas.nullMeasurableSet]
  let F : E' → ℝ := fun g' ↦
    MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g'.ofLp)
  have hsup_pt : ∀ g : E,
      KB.innerSupportFun g ≤ (n : ℝ) ^ (1 / 2 - (r⁻¹).toReal) * F (eProd g) := by
    intro g
    refine KB.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    let g' : E' := eProd g
    let a : E' := eProd y
    have haK : a ∈ K := hy
    have ha_norm : ‖piLpProjectiveTripleBasisEquiv p q r ι ι ι a‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp haK
    have hinner_eq : ⟪y, g⟫_ℝ =
        tripleFunctionalOfArray (p := p) (q := q) (r := r) g'.ofLp
          (piLpProjectiveTripleBasisEquiv p q r ι ι ι a) := by
      calc ⟪y, g⟫_ℝ
          = ⟪a, g'⟫_ℝ := (eProd.inner_map_map y g).symm
        _ = ∑ t : ι × ι × ι, a t * g'.ofLp t := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp [a, g', RCLike.inner_apply, conj_trivial, mul_comm]
        _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, g'.ofLp (i, j, k) * a (i, j, k) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ = tripleFunctionalOfArray (p := p) (q := q) (r := r) g'.ofLp
              (piLpProjectiveTripleBasisEquiv p q r ι ι ι a) :=
            (tripleFunctionalOfArray_basisEquiv g'.ofLp a).symm
    have hle_tf : ⟪y, g⟫_ℝ ≤
        MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray g'.ofLp) := by
      rw [hinner_eq]
      calc tripleFunctionalOfArray (p := p) (q := q) (r := r) g'.ofLp
            (piLpProjectiveTripleBasisEquiv p q r ι ι ι a)
          ≤ ‖tripleFunctionalOfArray (p := p) (q := q) (r := r) g'.ofLp
              (piLpProjectiveTripleBasisEquiv p q r ι ι ι a)‖ := le_abs_self _
        _ ≤ MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray g'.ofLp) *
              ‖piLpProjectiveTripleBasisEquiv p q r ι ι ι a‖ :=
            norm_tripleFunctionalOfArray_le g'.ofLp _
        _ ≤ MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray g'.ofLp) * 1 :=
            mul_le_mul_of_nonneg_left ha_norm
              (MultilinearMap.finiteMultilinearNorm_nonneg _ _)
        _ = MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray g'.ofLp) :=
            mul_one _
    have hcomp := finiteMultilinearNorm_le_rpow_mul_two_two_two hp hpq hq2 h2r
      (trilinearOfArray g'.ofLp)
    rw [hcard] at hcomp
    exact hle_tf.trans hcomp
  have hE_norm_int : Integrable (fun g : E ↦ ‖g‖) (stdGaussian E) := by
    simpa using ConvexBody.integrable_stdGaussian_norm_pow (E := E) (k := 1) one_ne_zero
  have hKB_int : Integrable KB.innerSupportFun (stdGaussian E) := by
    refine (hE_norm_int.const_mul KB.circumradius).mono'
      KB.continuous_innerSupportFun.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ ?_)
    have hlip := KB.abs_innerSupportFun_sub_le_circumradius_mul_norm g 0
    simpa [Real.norm_eq_abs] using hlip
  have hF_cont : Continuous F := lipschitzWith_one_finiteMultilinearNorm_two_two_two.continuous
  have hF_int : Integrable (fun g : E ↦ F (eProd g)) (stdGaussian E) := by
    refine hE_norm_int.mono' (hF_cont.comp eProd.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (MultilinearMap.finiteMultilinearNorm_nonneg _ _)]
    exact (finiteMultilinearNorm_two_two_two_le_norm (eProd g)).trans_eq (eProd.norm_map g)
  have hint_mono : ∫ g : E, KB.innerSupportFun g ∂stdGaussian E ≤
      (n : ℝ) ^ (1 / 2 - (r⁻¹).toReal) * ∫ g : E, F (eProd g) ∂stdGaussian E := by
    calc ∫ g : E, KB.innerSupportFun g ∂stdGaussian E
        ≤ ∫ g : E, (n : ℝ) ^ (1 / 2 - (r⁻¹).toReal) * F (eProd g) ∂stdGaussian E :=
          integral_mono hKB_int (hF_int.const_mul _) hsup_pt
      _ = (n : ℝ) ^ (1 / 2 - (r⁻¹).toReal) * ∫ g : E, F (eProd g) ∂stdGaussian E :=
          integral_const_mul _ _
  have hmap_int : ∫ g : E, F (eProd g) ∂stdGaussian E = ∫ g' : E', F g' ∂stdGaussian E' := by
    rw [← ProbabilityTheory.stdGaussian_map eProd]
    exact (integral_map eProd.continuous.aemeasurable hF_cont.aestronglyMeasurable).symm
  have hgauss_n := hgauss ι
  rw [hcard] at hgauss_n
  have hnorm_low : Real.sqrt ((n : ℝ) ^ 3 / 2) ≤ ∫ g : E, ‖g‖ ∂stdGaussian E := by
    have hlow := ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian (E := E)
    have hfr : (Module.finrank ℝ E : ℝ) = (n : ℝ) ^ 3 := by
      rw [finrank_euclideanSpace_fin]; push_cast; ring
    rwa [hfr] at hlow
  have hurysohn :
      Real.sqrt ((n : ℝ) ^ 3 / 2) * KB.volumeRadius ≤ C₀ * (n : ℝ) ^ (1 - (r⁻¹).toReal) := by
    calc Real.sqrt ((n : ℝ) ^ 3 / 2) * KB.volumeRadius
        ≤ Real.sqrt ((n : ℝ) ^ 3 / 2) * KB.meanRadius :=
          mul_le_mul_of_nonneg_left KB.volumeRadius_le_meanRadius (Real.sqrt_nonneg _)
      _ ≤ (∫ g : E, ‖g‖ ∂stdGaussian E) * KB.meanRadius :=
          mul_le_mul_of_nonneg_right hnorm_low KB.meanRadius_nonneg
      _ = ∫ g : E, KB.innerSupportFun g ∂stdGaussian E :=
          KB.integral_innerSupportFun_stdGaussian_eq.symm
      _ ≤ (n : ℝ) ^ (1 / 2 - (r⁻¹).toReal) * ∫ g : E, F (eProd g) ∂stdGaussian E := hint_mono
      _ = (n : ℝ) ^ (1 / 2 - (r⁻¹).toReal) * ∫ g' : E', F g' ∂stdGaussian E' := by rw [hmap_int]
      _ ≤ (n : ℝ) ^ (1 / 2 - (r⁻¹).toReal) * (C₀ * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hgauss_n (Real.rpow_nonneg hn_pos.le _)
      _ = C₀ * (n : ℝ) ^ (1 - (r⁻¹).toReal) := by
          rw [Real.sqrt_eq_rpow]
          calc (n : ℝ) ^ (1 / 2 - (r⁻¹).toReal) * (C₀ * (n : ℝ) ^ (1 / 2 : ℝ))
              = C₀ * ((n : ℝ) ^ (1 / 2 - (r⁻¹).toReal) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = C₀ * (n : ℝ) ^ (1 / 2 - (r⁻¹).toReal + 1 / 2) := by
                rw [← Real.rpow_add hn_pos]
            _ = C₀ * (n : ℝ) ^ (1 - (r⁻¹).toReal) := by congr 2; ring
  have hsqrt_id : Real.sqrt ((n : ℝ) ^ 3 / 2) = (n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt 2 := by
    have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt ((n : ℝ) ^ 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [hpow, Real.sqrt_div (pow_nonneg hn_pos.le 3)]
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) ^ 3 / 2) := Real.sqrt_pos.mpr (by positivity)
  have hvr_le : KB.volumeRadius ≤ (Real.sqrt 2 * C₀) * (n : ℝ) ^ (-1 / 2 - (r⁻¹).toReal) := by
    rw [← le_div_iff₀' hsqrt_pos] at hurysohn
    refine hurysohn.trans_eq ?_
    rw [hsqrt_id, div_div_eq_mul_div, mul_comm (C₀ * _), div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le]
    calc Real.sqrt 2 * (C₀ * (n : ℝ) ^ (1 - (r⁻¹).toReal)) * (n : ℝ) ^ (-(3 / 2 : ℝ))
        = (Real.sqrt 2 * C₀) * ((n : ℝ) ^ (1 - (r⁻¹).toReal) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
          ring
      _ = (Real.sqrt 2 * C₀) * (n : ℝ) ^ (1 - (r⁻¹).toReal + -(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]
      _ = (Real.sqrt 2 * C₀) * (n : ℝ) ^ (-1 / 2 - (r⁻¹).toReal) := by congr 2; ring
  let B_vol : ℝ := MeasureTheory.volume.real (Metric.closedBall (0 : E) 1)
  have hB_pos : 0 < B_vol := by
    dsimp only [B_vol]
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      Metric.isBounded_closedBall.measure_lt_top.ne
  have hball_d := hball (n ^ 3) hd_pos
  have hsqrt_cube : Real.sqrt ((n ^ 3 : ℕ) : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    push_cast
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [hsqrt_cube] at hball_d
  have hB_rpow_le : B_vol ^ (1 / (n ^ 3 : ℝ)) ≤ c₀⁻¹ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hpow_neg : B_vol ^ (1 / (n ^ 3 : ℝ)) =
        (B_vol ^ (-(1 / ((n ^ 3 : ℕ) : ℝ))))⁻¹ := by
      push_cast
      rw [Real.rpow_neg hB_pos.le, inv_inv]
    rw [hpow_neg]
    have hpos_lhs : 0 < c₀ * (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    refine (inv_anti₀ hpos_lhs hball_d).trans_eq ?_
    rw [mul_inv, Real.rpow_neg hn_pos.le]
  have hvol_split :
      (MeasureTheory.volume.real K) ^ (1 / (n ^ 3 : ℝ)) =
        KB.volumeRadius * B_vol ^ (1 / (n ^ 3 : ℝ)) := by
    have hfr : ((Module.finrank ℝ E : ℝ)⁻¹) = 1 / (n ^ 3 : ℝ) := by
      rw [finrank_euclideanSpace_fin, one_div]
      push_cast
      rfl
    rw [← hvol_eq, KB.volumeRadius_def, hfr, Real.div_rpow measureReal_nonneg hB_pos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hB_pos _).ne']
  rw [hvol_split]
  calc KB.volumeRadius * B_vol ^ (1 / (n ^ 3 : ℝ))
      ≤ ((Real.sqrt 2 * C₀) * (n : ℝ) ^ (-1 / 2 - (r⁻¹).toReal)) *
          (c₀⁻¹ * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul hvr_le hB_rpow_le (Real.rpow_nonneg hB_pos.le _) (by positivity)
    _ = (Real.sqrt 2 * C₀ * c₀⁻¹) *
          ((n : ℝ) ^ (-1 / 2 - (r⁻¹).toReal) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
    _ = (Real.sqrt 2 * C₀ * c₀⁻¹) * (n : ℝ) ^ (-2 - (r⁻¹).toReal) := by
        rw [← Real.rpow_add hn_pos]
        congr 2; ring

end Helpers

section MainTheorems

/-- **Normalized pullback ball volume bounds for three-fold `PiLp` projective tensor products.**
There exist universal constants `0 < c ≤ C` such that for every `n ≥ 1`, every finite index type
`ι` with `Fintype.card ι = n`, and all exponents `1 ≤ p ≤ q ≤ 2 ≤ r ≤ ∞`, the normalized
`n ^ 3`-dimensional volume of the pullback closed unit ball in `EuclideanSpace ℝ (ι × ι × ι)`
is within `[c, C]` of `n ^ (-2 - (r⁻¹).toReal)`. -/
theorem exists_volume_rpow_piLpProjectiveTriple_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (ι : Type*) [Fintype ι], Fintype.card ι = n →
          ∀ (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)],
            1 ≤ p → p ≤ q → q ≤ 2 → 2 ≤ r →
              c * (n : ℝ) ^ (-2 - (r⁻¹).toReal) ≤
                (MeasureTheory.volume.real
                  (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹'
                    Metric.closedBall 0 1)) ^ (1 / (n ^ 3 : ℝ)) ∧
              (MeasureTheory.volume.real
                (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹'
                  Metric.closedBall 0 1)) ^ (1 / (n ^ 3 : ℝ)) ≤
                C * (n : ℝ) ^ (-2 - (r⁻¹).toReal) := by
  obtain ⟨C₀, hC₀_pos, hgauss⟩ := integral_finiteMultilinearNorm_two_two_two_stdGaussian_le
  obtain ⟨c₀, _, hc₀_pos, _, hball⟩ := NormedSpace.exists_euclidean_unitBall_volume_rpow_bounds
  let c : ℝ := 2 / Real.exp 1
  let C : ℝ := Real.sqrt 2 * C₀ * c₀⁻¹
  have hc_pos : 0 < c := by positivity
  have hcC : c ≤ C := by
    have hf12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have hu := piLpProjectiveTriple_volume_rpow_upper C₀ c₀ hC₀_pos hc₀_pos hgauss
      (fun d hd ↦ (hball d hd).1) (n := 1) le_rfl (ι := PUnit) Fintype.card_punit
      (p := 2) (q := 2) (r := 2) (by norm_num) le_rfl le_rfl le_rfl
    have hl := piLpProjectiveTriple_volume_rpow_lower
      (n := 1) le_rfl Fintype.card_punit (p := 2) (q := 2) (r := 2) le_rfl
    have hle := hl.trans hu
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
    exact hle
  exact ⟨c, C, hc_pos, hcC, fun n hn ι _ hcard p q r _ _ _ hp hpq hq2 h2r ↦
    ⟨piLpProjectiveTriple_volume_rpow_lower hn hcard h2r,
      piLpProjectiveTriple_volume_rpow_upper C₀ c₀ hC₀_pos hc₀_pos hgauss
        (fun d hd ↦ (hball d hd).1) hn hcard hp hpq hq2 h2r⟩⟩

/-- **Asymptotic volume ratio formula for three-fold `PiLp` projective tensor products.** There
exist universal constants `0 < c₁ ≤ c₂` such that for every `n ≥ 1`, every finite index type `ι`
with `Fintype.card ι = n`, and all exponents `1 ≤ p ≤ q ≤ 2 ≤ r ≤ ∞`, the volume ratio of
`PaperLib.PiLpProjectiveTriple p q r ι ι ι` is within `[c₁, c₂]` of
`n ^ (-1 / 2 - (r⁻¹).toReal) * ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖`. -/
theorem exists_volumeRatio_piLpProjectiveTriple_asymp_opNorm :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (ι : Type*) [Fintype ι], Fintype.card ι = n →
          ∀ (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)],
            1 ≤ p → p ≤ q → q ≤ 2 → 2 ≤ r →
              c₁ * (n : ℝ) ^ (-1 / 2 - (r⁻¹).toReal) *
                  ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ ≤
                NormedSpace.volumeRatio (PaperLib.PiLpProjectiveTriple p q r ι ι ι) ∧
              NormedSpace.volumeRatio (PaperLib.PiLpProjectiveTriple p q r ι ι ι) ≤
                c₂ * (n : ℝ) ^ (-1 / 2 - (r⁻¹).toReal) *
                  ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := by
  obtain ⟨a₁, a₂, ha₁, ha₁₂, hvr⟩ := PiLp.exists_volumeRatio_piLpProjectiveTriple_bounds
  obtain ⟨b₁, b₂, hb₁, hb₁₂, hvol⟩ := exists_volume_rpow_piLpProjectiveTriple_bounds
  refine ⟨a₁ * b₁, a₂ * b₂, mul_pos ha₁ hb₁,
    mul_le_mul ha₁₂ hb₁₂ hb₁.le (ha₁.trans_le ha₁₂).le, ?_⟩
  intro n hn ι _ hcard p q r _ _ _ hp hpq hq2 h2r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha₂ : 0 ≤ a₂ := (ha₁.trans_le ha₁₂).le
  obtain ⟨hvr_low, hvr_up⟩ := hvr n hn ι hcard p q r
  obtain ⟨hvol_low, hvol_up⟩ := hvol n hn ι hcard p q r hp hpq hq2 h2r
  have hexp : (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-2 - (r⁻¹).toReal) =
      (n : ℝ) ^ (-1 / 2 - (r⁻¹).toReal) := by
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  constructor
  · calc (a₁ * b₁) * (n : ℝ) ^ (-1 / 2 - (r⁻¹).toReal) *
          ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖
        = a₁ * (n : ℝ) ^ (3 / 2 : ℝ) * (b₁ * (n : ℝ) ^ (-2 - (r⁻¹).toReal)) *
            ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := by rw [← hexp]; ring
      _ ≤ a₁ * (n : ℝ) ^ (3 / 2 : ℝ) *
            (MeasureTheory.volume.real
              (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹'
                Metric.closedBall 0 1)) ^ (1 / (n ^ 3 : ℝ)) *
            ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := by gcongr
      _ ≤ NormedSpace.volumeRatio (PaperLib.PiLpProjectiveTriple p q r ι ι ι) := hvr_low
  · calc NormedSpace.volumeRatio (PaperLib.PiLpProjectiveTriple p q r ι ι ι)
        ≤ a₂ * (n : ℝ) ^ (3 / 2 : ℝ) *
            (MeasureTheory.volume.real
              (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹'
                Metric.closedBall 0 1)) ^ (1 / (n ^ 3 : ℝ)) *
            ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := hvr_up
      _ ≤ a₂ * (n : ℝ) ^ (3 / 2 : ℝ) * (b₂ * (n : ℝ) ^ (-2 - (r⁻¹).toReal)) *
            ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := by gcongr
      _ = (a₂ * b₂) * (n : ℝ) ^ (-1 / 2 - (r⁻¹).toReal) *
            ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := by rw [← hexp]; ring

end MainTheorems

end PiLp
