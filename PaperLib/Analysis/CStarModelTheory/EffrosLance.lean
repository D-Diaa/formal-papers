module

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.CStarModelTheory.LocalLifting
public import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.OperatorSpace.Choi
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Effros–Lance Injectivity for Unital CPAP $C^*$-Algebras

This module establishes the Effros–Lance theorem that every unital complex $C^*$-algebra $B$ with
the unital completely positive approximation property (`CStarAlgebra.HasUnitalCPAP`) generates an
injective enveloping von Neumann algebra $\pi(B)''$ in every unital $\ast$-representation $\pi$ on
a complex Hilbert space.

## Main declarations

* `CStarAlgebra.isInjective_vonNeumannAlgebra_of_hasUnitalCPAP`: Effros–Lance injectivity of
  `π.toNonUnitalStarAlgHom.vonNeumannAlgebra` under `HasUnitalCPAP B`.
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace NNReal Topology
open Filter Metric TauCeti

namespace CStarAlgebra

/-! ### 1. Operator norm and weak-operator closure utilities -/

section Utilities

private lemma norm_one_le_one_cstar {B : Type*} [CStarAlgebra B] : ‖(1 : B)‖ ≤ 1 := by
  by_cases h1 : (1 : B) = 0; · simp [h1]
  have h0 := CStarRing.norm_star_mul_self (x := (1 : B)); simp only [star_one, mul_one] at h0
  exact (mul_eq_zero.mp (by linarith : ‖(1 : B)‖ * (‖(1 : B)‖ - 1) = 0)).elim
    (fun ha ↦ absurd (norm_eq_zero.mp ha) h1) fun hb ↦ by linarith [sub_eq_zero.mp hb]

private lemma isClosed_image_ofCLM_vonNeumannAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (N : Set (H →L[ℂ] H))) := by
  rw [show (N : Set (H →L[ℂ] H)) = (N.commutant : Set (H →L[ℂ] H)).centralizer by
    rw [← VonNeumannAlgebra.coe_commutant, N.commutant_commutant]]
  exact (N.commutant : Set (H →L[ℂ] H)).isClosed_image_ofCLM_centralizer

private lemma mem_closure_ofCLM_ball_of_mem_adjoin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ VonNeumannAlgebra.adjoin (S : Set (H →L[ℂ] H))) (hT1 : ‖T‖ ≤ 1) :
    ContinuousLinearMapWOT.ofCLM T ∈
      closure (ContinuousLinearMapWOT.ofCLM '' ((S : Set (H →L[ℂ] H)) ∩ closedBall 0 1)) := by
  have hN_cc := VonNeumannAlgebra.coe_adjoin_of_star_subset (StarMemClass.star_coe_eq S).subset
  have hTsot : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T ∈
      closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        ((S : Set (H →L[ℂ] H)) ∩ closedBall 0 1)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
    exact ⟨T, ⟨hN_cc ▸ hT, mem_closedBall_zero_iff.mpr hT1⟩, rfl⟩
  simpa [Set.image_image] using image_closure_subset_closure_image
    (ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM
      (𝕜₁ := ℂ) (𝕜₂ := ℂ) (σ := RingHom.id ℂ) (E := H) (F := H)) ⟨_, hTsot, rfl⟩

private lemma inner_nonneg_of_clm_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (hT : 0 ≤ T) (v : H) :
    0 ≤ ⟪v, T v⟫_ℂ := by
  have ⟨hre_eq, hre⟩ := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT) v
  rw [← inner_conj_symm, ← hre_eq, Complex.conj_ofReal]; exact Complex.nonneg_iff.mpr ⟨hre, rfl⟩

private lemma re_inner_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
  simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) u

private lemma starAlgHom_monotone {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (π : A →⋆ₐ[ℂ] B) : Monotone π := fun x y hxy ↦ by
  rw [← sub_nonneg, CStarAlgebra.nonneg_iff_eq_star_mul_self] at hxy ⊢
  obtain ⟨s, hs⟩ := hxy; exact ⟨π s, by rw [← map_sub, hs, map_mul, map_star]⟩

end Utilities

/-! ### 2. Effros–Lance injectivity of the universal GNS von Neumann algebra -/

section UniversalInjectivity

private lemma cpap_approx_ucp_commutator {B H : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (hι_iso : ∀ b : B, ‖ι b‖ = ‖b‖) {F : Finset B} {ε : ℝ} {k : ℕ}
    (ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ))
    (η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) B)
    (h1 : ∀ b ∈ F, ‖η (ψ b) - b‖ < ε) (h2 : ∀ b ∈ F, ‖η (ψ (star b)) - star b‖ < ε)
    (h3 : ∀ b ∈ F, ‖η (ψ (star b * b)) - star b * b‖ < ε)
    (h4 : ∀ b ∈ F, ‖η (ψ (b * star b)) - b * star b‖ < ε) :
    ∃ Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ T, ‖Φ T‖ ≤ ‖T‖) ∧
      (∀ T' ∈ ι.toNonUnitalStarAlgHom.vonNeumannAlgebra.commutant, Φ T' = T') ∧
      (∀ b ∈ F, ∀ T, ‖Φ T * ι b - ι b * Φ T‖ ≤ 2 * Real.sqrt ((2 * ‖b‖ + 1) * ε) * ‖T‖) := by
  let M_u := ι.toNonUnitalStarAlgHom.vonNeumannAlgebra
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (CompletelyPositiveMap.choiMatrix_nonneg η.toCompletelyPositiveMap)
  let V : Fin k → Fin k → (H →L[ℂ] H) := fun r i ↦ ι ((R : Matrix (Fin k) (Fin k) B) r i)
  have hV_mem (r i : Fin k) : V r i ∈ M_u :=
    NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra ι.toNonUnitalStarAlgHom _
  have hη_rep (X : CStarMatrix (Fin k) (Fin k) ℂ) : ι (η X) = ∑ r : Fin k, ∑ i : Fin k,
      ∑ j : Fin k, ((X : Matrix (Fin k) (Fin k) ℂ) i j) • (star (V r i) * V r j) := by
    have hX := CStarMatrix.apply_eq_sum_choiMatrix η.toCompletelyPositiveMap.toLinearMap X
    have hRij (i j : Fin k) : CStarMatrix.choiMatrix η.toCompletelyPositiveMap.toLinearMap i j =
        ∑ r : Fin k, star ((R : Matrix _ _ B) r i) * (R : Matrix _ _ B) r j := by
      rw [congrArg (fun M : CStarMatrix (Fin k) (Fin k) B ↦ M i j) hR, CStarMatrix.mul_apply]
      rfl
    change ι (η.toCompletelyPositiveMap.toLinearMap X) = _; rw [hX]
    simp_rw [hRij, Finset.smul_sum, map_sum, map_smul, map_mul, map_star]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  let Φlin : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    ∑ r : Fin k, ∑ i : Fin k, (VonNeumannAlgebra.cpConj (V r i)).toLinearMap
  have hΦ_apply (T : H →L[ℂ] H) :
      Φlin T = ∑ r : Fin k, ∑ i : Fin k, star (V r i) * T * V r i := by
    simp only [Φlin, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ext w; change (VonNeumannAlgebra.cpConj (V r i) T) w = (star (V r i) * T * V r i) w
    rw [VonNeumannAlgebra.cpConj_apply, ContinuousLinearMap.star_eq_adjoint]; rfl
  let Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    { toLinearMap := Φlin
      map_cstarMatrix_nonneg' := fun m M hM ↦ by
        have hMmap : M.map Φlin =
            ∑ r : Fin k, ∑ i : Fin k, M.map (VonNeumannAlgebra.cpConj (V r i)) := by
          ext a b
          simp only [Φlin, CStarMatrix.map_apply, CStarMatrix.sum_apply, LinearMap.sum_apply]
          rfl
        rw [hMmap]
        exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦
          (VonNeumannAlgebra.cpConj (V r i)).map_cstarMatrix_nonneg M hM }
  have hsum1 : (∑ r : Fin k, ∑ i : Fin k, star (V r i) * V r i) = 1 := by
    rw [← show ι (η 1) = 1 by rw [η.map_one, map_one], hη_rep 1]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have h1ij (j : Fin k) : ((1 : CStarMatrix (Fin k) (Fin k) ℂ) : Matrix _ _ ℂ) i j =
        if i = j then 1 else 0 := Matrix.one_apply
    symm; simp [h1ij]
  have hΦ1 : Φ 1 = 1 := by change Φlin 1 = 1; rw [hΦ_apply]; simp_rw [mul_one]; exact hsum1
  have hΦ_fix : ∀ T' ∈ M_u.commutant, Φ T' = T' := fun T' hT' ↦ by
    change Φlin T' = T'; rw [hΦ_apply]
    have hterm (r i : Fin k) : star (V r i) * T' * V r i = (star (V r i) * V r i) * T' := by
      rw [mul_assoc, ← VonNeumannAlgebra.mem_commutant_iff.mp hT' (V r i) (hV_mem r i),
        ← mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul]; rw [hsum1, one_mul]
  have hΦ_norm (T : H →L[ℂ] H) : ‖Φ T‖ ≤ ‖T‖ := by
    have h := Φ.norm_apply_le T; rw [hΦ1] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg T) norm_one_le_one_cstar)
  refine ⟨Φ, hΦ_norm, hΦ_fix, fun b hb T ↦ ?_⟩
  let ψe (x : B) (i j : Fin k) : ℂ := (ψ x : Matrix (Fin k) (Fin k) ℂ) i j
  let D : B → Fin k → Fin k → (H →L[ℂ] H) := fun x r i ↦
    V r i * ι x - ∑ j : Fin k, ψe x i j • V r j
  have hD_quad (x : B) : (∑ r : Fin k, ∑ i : Fin k, star (D x r i) * D x r i) =
      ι (star x * x - star x * η (ψ x) - star (η (ψ x)) * x + η (star (ψ x) * ψ x)) := by
    have h1 (r i : Fin k) : star (D x r i) * D x r i = ι (star x) * (star (V r i) * V r i) * ι x
        - ∑ j : Fin k, ψe x i j • (ι (star x) * (star (V r i) * V r j))
        - ∑ j : Fin k, star (ψe x i j) • ((star (V r j) * V r i) * ι x)
        + ∑ j : Fin k, ∑ l : Fin k, (star (ψe x i j) * ψe x i l) • (star (V r j) * V r l) := by
      dsimp only [D]; rw [star_sub, star_mul, map_star, star_sum]; simp_rw [star_smul]
      rw [sub_mul, mul_sub, mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.sum_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [show (∑ l : Fin k, ∑ j : Fin k, (star (ψe x i j) * ψe x i l) • (star (V r j) * V r l)) =
        ∑ j : Fin k, ∑ l : Fin k, (star (ψe x i j) * ψe x i l) • (star (V r j) * V r l) from
        Finset.sum_comm]; abel
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : (∑ r : Fin k, ∑ i : Fin k, ι (star x) * (star (V r i) * V r i) * ι x) =
        ι (star x * x) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [hsum1, mul_one, ← map_mul]
    have hB : (∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        ψe x i j • (ι (star x) * (star (V r i) * V r j))) = ι (star x * η (ψ x)) := by
      simp_rw [show ∀ r i j, ψe x i j • (ι (star x) * (star (V r i) * V r j)) =
        ι (star x) * (ψe x i j • (star (V r i) * V r j)) from
        fun _ _ _ ↦ (mul_smul_comm _ _ _).symm, ← Finset.mul_sum]
      change ι (star x) * ∑ r, ∑ i, ∑ j, ((ψ x : Matrix _ _ ℂ) i j) • (star (V r i) * V r j) = _
      rw [← hη_rep (ψ x), ← map_mul]
    have hC : (∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        star (ψe x i j) • ((star (V r j) * V r i) * ι x)) = ι (star (η (ψ x)) * x) := by
      have hstar_η : ι (star (η (ψ x))) =
          ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, star (ψe x i j) • (star (V r j) * V r i) := by
        rw [map_star, hη_rep (ψ x), star_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [star_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [star_smul, star_mul, star_star]
      simp_rw [show ∀ r i j, star (ψe x i j) • ((star (V r j) * V r i) * ι x) =
        (star (ψe x i j) • (star (V r j) * V r i)) * ι x from
        fun _ _ _ ↦ (smul_mul_assoc _ _ _).symm, ← Finset.sum_mul]; rw [← hstar_η, ← map_mul]
    have hE : (∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
        (star (ψe x i j) * ψe x i l) • (star (V r j) * V r l)) = ι (η (star (ψ x) * ψ x)) := by
      rw [hη_rep (star (ψ x) * ψ x)]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hjl : ((star (ψ x) * ψ x : CStarMatrix _ _ ℂ) : Matrix _ _ ℂ) j l =
          ∑ i : Fin k, star (ψe x i j) * ψe x i l := Matrix.mul_apply
      rw [hjl, Finset.sum_smul]
    rw [hA, hB, hC, hE, map_add, map_sub, map_sub]
  have hD_norm_sq {x : B} (hx1 : ‖η (ψ x) - x‖ < ε)
      (hx3 : ‖η (ψ (star x * x)) - star x * x‖ < ε) :
      ‖∑ r : Fin k, ∑ i : Fin k, star (D x r i) * D x r i‖ ≤ (2 * ‖x‖ + 1) * ε := by
    have hnn : 0 ≤ ∑ r : Fin k, ∑ i : Fin k, star (D x r i) * D x r i :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ star_mul_self_nonneg (D x r i)
    have hks : η (star (ψ x) * ψ x) ≤ η (ψ (star x * x)) := sub_nonneg.mp <| map_sub η _ _ ▸
      UCPMap.map_nonneg η (sub_nonneg.mpr (CompletelyPositiveMapClass.star_map_mul_map_le ψ x))
    let rhs : B := star x * x - star x * η (ψ x) - star (η (ψ x)) * x + η (ψ (star x * x))
    have hle : (∑ r : Fin k, ∑ i : Fin k, star (D x r i) * D x r i) ≤ ι rhs := by
      rw [hD_quad x]; refine starAlgHom_monotone ι <| sub_nonneg.mp ?_
      rw [show rhs - (star x * x - star x * η (ψ x) - star (η (ψ x)) * x + η (star (ψ x) * ψ x)) =
        η (ψ (star x * x)) - η (star (ψ x) * ψ x) by dsimp only [rhs]; abel]
      exact sub_nonneg.mpr hks
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnn).trans ?_
    rw [hι_iso, show rhs = star x * (x - η (ψ x)) + star (x - η (ψ x)) * x +
        (η (ψ (star x * x)) - star x * x) by
      dsimp only [rhs]; rw [mul_sub, star_sub, sub_mul]; abel]
    have hb1 : ‖star x * (x - η (ψ x))‖ ≤ ‖x‖ * ε := (norm_mul_le _ _).trans
      (by rw [norm_star, norm_sub_rev]; exact mul_le_mul_of_nonneg_left hx1.le (norm_nonneg x))
    have hb2 : ‖star (x - η (ψ x)) * x‖ ≤ ε * ‖x‖ := (norm_mul_le _ _).trans
      (by rw [norm_star, norm_sub_rev]; exact mul_le_mul_of_nonneg_right hx1.le (norm_nonneg x))
    have htri := (norm_add_le (star x * (x - η (ψ x)) + star (x - η (ψ x)) * x)
      (η (ψ (star x * x)) - star x * x)).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hΦ_star (S : H →L[ℂ] H) : star (Φ S) = Φ (star S) := by
    change star (Φlin S) = Φlin (star S); rw [hΦ_apply, hΦ_apply, star_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_mul, star_star, mul_assoc]
  have hcomm_decomp : Φ T * ι b - ι b * Φ T =
      (∑ r : Fin k, ∑ i : Fin k, star (V r i) * T * D b r i) -
        star (∑ r : Fin k, ∑ i : Fin k, star (V r i) * star T * D (star b) r i) := by
    have hS (x : B) (S : H →L[ℂ] H) :
        (∑ r : Fin k, ∑ i : Fin k, star (V r i) * S * D x r i) =
          Φ S * ι x -
            ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, ψe x i j • (star (V r i) * S * V r j) := by
      change _ = Φlin S * ι x - _; rw [hΦ_apply]
      simp_rw [D, mul_sub, Finset.mul_sum, mul_smul_comm, ← mul_assoc, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
    rw [hS b T, hS (star b) (star T), star_sub, star_mul, ← map_star, star_star, hΦ_star (star T),
      star_star]
    suffices hmid :
        (∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, ψe b i j • (star (V r i) * T * V r j)) =
        star (∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
          ψe (star b) i j • (star (V r i) * star T * V r j)) by rw [← hmid]; abel
    rw [star_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    conv_rhs => rw [star_sum]; arg 2; ext l; rw [star_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hψ_star : star (ψe (star b) j i) = ψe b i j := by
      dsimp only [ψe]; rw [ψ.map_star b]
      change star (star ((ψ b : Matrix _ _ ℂ) i j)) = _; exact star_star _
    rw [star_smul, star_mul, star_mul, star_star, star_star, hψ_star, ← mul_assoc]
  have hpiece (x : B) (hx1 : ‖η (ψ x) - x‖ < ε) (hx3 : ‖η (ψ (star x * x)) - star x * x‖ < ε)
      (S : H →L[ℂ] H) : ‖∑ r : Fin k, ∑ i : Fin k, star (V r i) * S * D x r i‖ ≤
        ‖S‖ * Real.sqrt ((2 * ‖x‖ + 1) * ε) := by
    have hε0 : 0 ≤ (2 * ‖x‖ + 1) * ε := by
      have : 0 ≤ ε := (norm_nonneg _).trans hx1.le; positivity
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η₀ ↦ ?_
    let v : H := (∑ r : Fin k, ∑ i : Fin k, star (V r i) * S * D x r i) η₀
    by_cases hv0 : v = 0; · change ‖v‖ ≤ _; rw [hv0, norm_zero]; positivity
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hinner_eq : ⟪v, v⟫_ℂ =
        ∑ p : Fin k × Fin k, ⟪(star S * V p.1 p.2) v, D x p.1 p.2 η₀⟫_ℂ := by
      have hv_sum : v = ∑ r : Fin k, ∑ i : Fin k, (star (V r i) * S * D x r i) η₀ := by
        dsimp only [v]; simp only [sum_apply]
      conv_lhs => arg 3; rw [hv_sum]
      rw [Fintype.sum_prod_type]; simp only [inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪v, (star (V r i)) (S (D x r i η₀))⟫_ℂ = ⟪(star S) (V r i v), D x r i η₀⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hV_sq : (∑ p : Fin k × Fin k, ‖(star S * V p.1 p.2) v‖ ^ 2) ≤ (‖S‖ * ‖v‖) ^ 2 := by
      calc _ ≤ ∑ p : Fin k × Fin k, (‖S‖ * ‖V p.1 p.2 v‖) ^ 2 := Finset.sum_le_sum fun p _ ↦ by
              have hle : ‖(star S * V p.1 p.2) v‖ ≤ ‖S‖ * ‖V p.1 p.2 v‖ := by
                simpa [norm_star] using (star S).le_opNorm (V p.1 p.2 v)
              nlinarith [norm_nonneg ((star S * V p.1 p.2) v), norm_nonneg S,
                norm_nonneg (V p.1 p.2 v)]
        _ = ‖S‖ ^ 2 * (⟪v, Φlin 1 v⟫_ℂ).re := by
              simp_rw [mul_pow, ← Finset.mul_sum]; congr 1; rw [hΦ_apply, Fintype.sum_prod_type]
              simp only [sum_apply, inner_sum, Complex.re_sum]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_one, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
                ContinuousLinearMap.adjoint_inner_right, re_inner_self_eq_norm_sq]
        _ = (‖S‖ * ‖v‖) ^ 2 := by
              rw [show Φlin 1 = 1 from hΦ1, one_apply_eq_self, re_inner_self_eq_norm_sq]; ring
    have hD_sq : (∑ p : Fin k × Fin k, ‖D x p.1 p.2 η₀‖ ^ 2) ≤
        (Real.sqrt ((2 * ‖x‖ + 1) * ε) * ‖η₀‖) ^ 2 := by
      have hsum_eq : (∑ p : Fin k × Fin k, ‖D x p.1 p.2 η₀‖ ^ 2) =
          (⟪η₀, (∑ r : Fin k, ∑ i : Fin k, star (D x r i) * D x r i) η₀⟫_ℂ).re := by
        rw [Fintype.sum_prod_type]; simp only [sum_apply, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, re_inner_self_eq_norm_sq]
      rw [hsum_eq, mul_pow, Real.sq_sqrt hε0]
      calc _ ≤ ‖η₀‖ * (‖∑ r : Fin k, ∑ i : Fin k, star (D x r i) * D x r i‖ * ‖η₀‖) :=
              (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((∑ r, ∑ i, star (D x r i) * D x r i).le_opNorm η₀)
                  (norm_nonneg η₀)))
        _ ≤ ‖η₀‖ * (((2 * ‖x‖ + 1) * ε) * ‖η₀‖) := by gcongr; exact hD_norm_sq hx1 hx3
        _ = (2 * ‖x‖ + 1) * ε * ‖η₀‖ ^ 2 := by ring
    have hcs_sq : (∑ p : Fin k × Fin k, ‖(star S * V p.1 p.2) v‖ * ‖D x p.1 p.2 η₀‖) ^ 2 ≤
        (‖S‖ * Real.sqrt ((2 * ‖x‖ + 1) * ε) * ‖η₀‖ * ‖v‖) ^ 2 :=
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans <|
        (mul_le_mul hV_sq hD_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans_eq
          (by ring)
    have hv_norm_eq : ‖v‖ * ‖v‖ = ‖⟪v, v⟫_ℂ‖ := by
      rw [← sq, ← re_inner_self_eq_norm_sq v]
      have heq : ⟪v, v⟫_ℂ = ((⟪v, v⟫_ℂ).re : ℂ) := Complex.ext rfl (inner_self_im (𝕜 := ℂ) v)
      conv_rhs => rw [heq, Complex.norm_real,
        Real.norm_of_nonneg (by simpa using inner_self_nonneg (𝕜 := ℂ) (x := v))]
    refine le_of_mul_le_mul_right ?_ hvn
    calc ‖v‖ * ‖v‖ = ‖∑ p : Fin k × Fin k, ⟪(star S * V p.1 p.2) v, D x p.1 p.2 η₀⟫_ℂ‖ :=
          hv_norm_eq.trans (by rw [hinner_eq])
      _ ≤ ∑ p : Fin k × Fin k, ‖(star S * V p.1 p.2) v‖ * ‖D x p.1 p.2 η₀‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ norm_inner_le_norm _ _)
      _ ≤ ‖S‖ * Real.sqrt ((2 * ‖x‖ + 1) * ε) * ‖η₀‖ * ‖v‖ :=
          le_of_sq_le_sq hcs_sq (by positivity)
  have h1_bd : ‖∑ r : Fin k, ∑ i : Fin k, star (V r i) * T * D b r i‖ ≤
      ‖T‖ * Real.sqrt ((2 * ‖b‖ + 1) * ε) :=
    hpiece b (h1 b hb) (h3 b hb) T
  have h2_bd : ‖star (∑ r : Fin k, ∑ i : Fin k, star (V r i) * star T * D (star b) r i)‖ ≤
      ‖star T‖ * Real.sqrt ((2 * ‖star b‖ + 1) * ε) := by
    rw [norm_star]
    exact hpiece (star b) (h2 b hb) (by rw [star_star]; exact h4 b hb) (star T)
  rw [hcomm_decomp]
  calc _ ≤ ‖T‖ * Real.sqrt ((2 * ‖b‖ + 1) * ε) +
        ‖star T‖ * Real.sqrt ((2 * ‖star b‖ + 1) * ε) :=
      (norm_sub_le _ _).trans (add_le_add h1_bd h2_bd)
    _ = 2 * Real.sqrt ((2 * ‖b‖ + 1) * ε) * ‖T‖ := by rw [norm_star, norm_star]; ring

private lemma isInjective_of_approx_ucp_commutator {B H : Type*} [CStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hex : ∀ (F : Finset B) {ε : ℝ}, 0 < ε → ∃ Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H),
      (∀ T, ‖Φ T‖ ≤ ‖T‖) ∧
      (∀ T' ∈ ι.toNonUnitalStarAlgHom.vonNeumannAlgebra.commutant, Φ T' = T') ∧
      (∀ b ∈ F, ∀ T, ‖Φ T * ι b - ι b * Φ T‖ ≤ 2 * ε * ‖T‖)) :
    ι.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective := by
  classical
  let M_u := ι.toNonUnitalStarAlgHom.vonNeumannAlgebra
  let α := Finset B × OrderDual {r : ℝ // 0 < r}
  have : Nonempty α := ⟨(∅, OrderDual.toDual ⟨1, zero_lt_one⟩)⟩
  choose Φp hΦ_norm hΦ_fix hΦ_comm using fun p : α ↦ hex p.1 (OrderDual.ofDual p.2).2
  let 𝒰 : Ultrafilter α := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter α) ≤ atTop := Ultrafilter.of_le atTop
  have hex_lim (T : H →L[ℂ] H) : ∃ S : H →L[ℂ] H, ‖S‖ ≤ ‖T‖ ∧
      Tendsto (fun p ↦ ContinuousLinearMapWOT.ofCLM (Φp p T)) (𝒰 : Filter α)
        (𝓝 (ContinuousLinearMapWOT.ofCLM S)) := by
    let K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' closedBall (0 : H →L[ℂ] H) ‖T‖
    have hmem : K ∈ 𝒰.map (fun p ↦ ContinuousLinearMapWOT.ofCLM (Φp p T)) :=
      Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun p ↦
        ⟨Φp p T, mem_closedBall_zero_iff.mpr (hΦ_norm p T), rfl⟩)
    obtain ⟨w, ⟨S, hSball, rfl⟩, hw⟩ :=
      (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 ‖T‖).ultrafilter_le_nhds _
        (le_principal_iff.mpr hmem)
    exact ⟨S, mem_closedBall_zero_iff.mp hSball, by rwa [Ultrafilter.coe_map] at hw⟩
  choose Efun hE_norm hE_lim using hex_lim
  let E : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    { toLinearMap :=
        { toFun := Efun
          map_add' := fun T S ↦ ContinuousLinearMapWOT.ofCLM_injective <|
            tendsto_nhds_unique (hE_lim (T + S)) <| by
              simpa only [map_add, ContinuousLinearMapWOT.ofCLM_add] using
                (hE_lim T).add (hE_lim S)
          map_smul' := fun c T ↦ ContinuousLinearMapWOT.ofCLM_injective <|
            tendsto_nhds_unique (hE_lim (c • T)) <| by
              simpa only [map_smul, ContinuousLinearMapWOT.ofCLM_smul, RingHom.id_apply] using
                (hE_lim T).const_smul c }
      map_cstarMatrix_nonneg' := fun k Y hY ↦ by
        rw [PaperLib.CStarMatrix.clm_nonneg_iff]; intro v
        have hsum_t (s : Finset (Fin k)) {f : Fin k → α → ℂ} {c : Fin k → ℂ}
            (hf : ∀ i ∈ s, Tendsto (f i) (𝒰 : Filter α) (𝓝 (c i))) :
            Tendsto (fun p ↦ ∑ i ∈ s, f i p) (𝒰 : Filter α) (𝓝 (∑ i ∈ s, c i)) := by
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
          | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (hf a (Finset.mem_insert_self a s)).add
              (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        have htend := hsum_t Finset.univ fun i _ ↦ hsum_t Finset.univ fun j _ ↦
          (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
            (hE_lim (Y i j))) (v j) (v i)
        have hcl : IsClosed (Set.Ici (0 : ℂ)) := by
          rw [show Set.Ici (0 : ℂ) = {z : ℂ | 0 ≤ z.re ∧ z.im = 0} by
            ext z; simp [Complex.nonneg_iff, eq_comm]]
          exact (isClosed_Ici.preimage Complex.continuous_re).inter
            (isClosed_singleton.preimage Complex.continuous_im)
        exact hcl.mem_of_tendsto htend (Filter.Eventually.of_forall fun p ↦
          PaperLib.CStarMatrix.clm_nonneg_iff.mp
            ((Φp p).map_cstarMatrix_nonneg Y hY) v) }
  have hE_mem : ∀ T : H →L[ℂ] H, E T ∈ M_u.commutant := fun T ↦ by
    rw [NonUnitalStarAlgHom.commutant_vonNeumannAlgebra, NonUnitalStarAlgHom.mem_commutant_iff]
    intro b; refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
    have hlhs : Tendsto (fun p ↦ ⟪ξ, (Φp p T * ι b) η⟫_ℂ) (𝒰 : Filter α)
        (𝓝 ⟪ξ, (Efun T * ι b) η⟫_ℂ) :=
      (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp (hE_lim T)) (ι b η) ξ
    have hrhs : Tendsto (fun p ↦ ⟪ξ, (ι b * Φp p T) η⟫_ℂ) (𝒰 : Filter α)
        (𝓝 ⟪ξ, (ι b * Efun T) η⟫_ℂ) := by
      have h0 := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
        (hE_lim T)) η ((ι b).adjoint ξ)
      exact (h0.congr fun p ↦ by
        change ⟪(ι b).adjoint ξ, Φp p T η⟫_ℂ = ⟪ξ, ι b (Φp p T η)⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_left]).trans_eq (by
        congr 1; change ⟪(ι b).adjoint ξ, Efun T η⟫_ℂ = ⟪ξ, ι b (Efun T η)⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_left])
    have hdiff : Tendsto (fun p ↦ ⟪ξ, (Φp p T * ι b - ι b * Φp p T) η⟫_ℂ) (𝒰 : Filter α)
        (𝓝 (⟪ξ, (E T * ι b) η⟫_ℂ - ⟪ξ, (ι b * E T) η⟫_ℂ)) :=
      (hlhs.sub hrhs).congr fun p ↦ by simp only [sub_apply, inner_sub_right]
    have hzero : Tendsto (fun p ↦ ⟪ξ, (Φp p T * ι b - ι b * Φp p T) η⟫_ℂ) (𝒰 : Filter α)
        (𝓝 0) := Metric.tendsto_nhds.mpr fun δ hδ ↦ by
      let denom : ℝ := 2 * (‖T‖ + 1) * (‖ξ‖ + 1) * (‖η‖ + 1) + 1
      have hdenom : 0 < denom := by positivity
      refine h𝒰_le (Filter.eventually_atTop.mpr
        ⟨({b}, OrderDual.toDual ⟨δ / denom, div_pos hδ hdenom⟩), fun p hp ↦ ?_⟩)
      rw [dist_zero_right]
      have hbd := hΦ_comm p b (hp.1 (Finset.mem_singleton_self b)) T
      have hp2 : (OrderDual.ofDual p.2).1 ≤ δ / denom := hp.2
      have hp_pos : 0 < (OrderDual.ofDual p.2).1 := (OrderDual.ofDual p.2).2
      calc _ ≤ ‖ξ‖ * ((2 * (OrderDual.ofDual p.2).1 * ‖T‖) * ‖η‖) :=
              (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                (((Φp p T * ι b - ι b * Φp p T).le_opNorm η).trans
                  (mul_le_mul_of_nonneg_right hbd (norm_nonneg η))) (norm_nonneg ξ))
        _ ≤ (‖ξ‖ + 1) * ((2 * (δ / denom) * (‖T‖ + 1)) * (‖η‖ + 1)) := by
              gcongr <;> linarith [norm_nonneg ξ, norm_nonneg T, norm_nonneg η]
        _ < (δ / denom) * denom := by
              rw [show (‖ξ‖ + 1) * ((2 * (δ / denom) * (‖T‖ + 1)) * (‖η‖ + 1)) =
                (δ / denom) * (2 * (‖T‖ + 1) * (‖ξ‖ + 1) * (‖η‖ + 1)) by ring]
              gcongr; linarith
        _ = δ := div_mul_cancel₀ δ hdenom.ne'
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)
  have hE_fix : ∀ T' ∈ M_u.commutant, E T' = T' := fun T' hT' ↦
    ContinuousLinearMapWOT.ofCLM_injective <| tendsto_nhds_unique (hE_lim T')
      (tendsto_const_nhds.congr fun p ↦
        congrArg ContinuousLinearMapWOT.ofCLM (hΦ_fix p T' hT').symm)
  exact (VonNeumannAlgebra.connes_injective_commutant_iff_proof M_u).mpr
    (PaperLib.VonNeumannAlgebra.isInjective_of_ucp_projection E hE_mem hE_fix)

private lemma isInjective_universalGelfandNaimarkRep
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (hB : HasUnitalCPAP B) :
    (unitalGelfandNaimarkRep B).toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective := by
  classical
  refine isInjective_of_approx_ucp_commutator (unitalGelfandNaimarkRep B) fun F ε hε ↦ ?_
  let F' : Finset B :=
    F ∪ F.image star ∪ F.image (fun b ↦ star b * b) ∪ F.image (fun b ↦ b * star b)
  let C : ℝ := 1 + ∑ b ∈ F, (2 * ‖b‖ + 1)
  have hC_pos : 0 < C := by
    linarith [Finset.sum_nonneg (s := F) fun b _ ↦ show (0 : ℝ) ≤ 2 * ‖b‖ + 1 by positivity]
  let δ : ℝ := min ε (ε ^ 2 / C)
  have hδ : 0 < δ := lt_min hε (div_pos (sq_pos_of_pos hε) hC_pos)
  obtain ⟨k, ψ, η, happrox⟩ := hB F' δ hδ
  obtain ⟨Φ, hΦ_norm, hΦ_fix, hΦ_comm⟩ := cpap_approx_ucp_commutator (unitalGelfandNaimarkRep B)
    (norm_unitalGelfandNaimarkRep B) ψ η
    (fun b hb ↦ happrox b (by simp [F', hb])) (fun b hb ↦ happrox (star b) (by simp [F', hb]))
    (fun b hb ↦ happrox (star b * b)
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))))
    (fun b hb ↦ happrox (b * star b) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)))
  refine ⟨Φ, hΦ_norm, hΦ_fix, fun b hb T ↦ (hΦ_comm b hb T).trans ?_⟩
  have hterm_le : 2 * ‖b‖ + 1 ≤ C := by
    linarith [Finset.single_le_sum (f := fun x : B ↦ 2 * ‖x‖ + 1) (fun _ _ ↦ by positivity) hb]
  have hsqrt_le : Real.sqrt ((2 * ‖b‖ + 1) * δ) ≤ ε :=
    (Real.sqrt_le_sqrt ((mul_le_mul hterm_le (min_le_right _ _) hδ.le hC_pos.le).trans_eq
      (mul_div_cancel₀ _ hC_pos.ne'))).trans_eq (Real.sqrt_sq hε.le)
  gcongr

end UniversalInjectivity

/-! ### 3. Representation independence and Effros–Lance injectivity theorem -/

section RepresentationIndependence

private lemma apply_mem_cyclicSubspace_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) {t : H →L[ℂ] H}
    (ht : t ∈ M) (ξ : H) {u : H} (hu : u ∈ M.cyclicSubspace ξ) : t u ∈ M.cyclicSubspace ξ := by
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp
    (M.starProjection_cyclicSubspace_mem_commutant ξ) t ht
  rw [← Submodule.starProjection_eq_self_iff.mpr hu, ← mul_apply_eq_comp, hc, mul_apply_eq_comp]
  exact Submodule.starProjection_apply_mem _ _

private lemma cyclicSubspace_vonNeumannAlgebra_eq {B H : Type*} [CStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ξ : H) : (π.toNonUnitalStarAlgHom.vonNeumannAlgebra.cyclicSubspace ξ : Set H) =
      closure (Set.range (fun b : B ↦ π b ξ)) := by
  let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra; rw [M.coe_cyclicSubspace ξ]
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · rintro _ ⟨T, hTM, rfl⟩; let S : StarSubalgebra ℂ (H →L[ℂ] H) := π.range
    have hM_cc := VonNeumannAlgebra.coe_adjoin_of_star_subset (StarMemClass.star_coe_eq S).subset
    have hTsot : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T ∈
        closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
          (S : Set (H →L[ℂ] H))) := by
      rw [S.closure_image_toPointwiseConvergenceCLM]; exact ⟨T, hM_cc ▸ hTM, rfl⟩
    have hmem := image_closure_subset_closure_image
      (continuous_eval_const ξ : Continuous fun A : H →Lₚₜ[ℂ] H ↦ (A : H →L[ℂ] H) ξ)
      ⟨_, hTsot, rfl⟩
    have himg : (fun A : H →Lₚₜ[ℂ] H ↦ (A : H →L[ℂ] H) ξ) ''
        (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
          (S : Set (H →L[ℂ] H))) = Set.range (fun b : B ↦ π b ξ) := by
      ext v; exact ⟨by rintro ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩; exact ⟨b, rfl⟩,
        by rintro ⟨b, rfl⟩; exact ⟨_, ⟨π b, ⟨b, rfl⟩, rfl⟩, rfl⟩⟩
    rwa [himg] at hmem
  · rintro _ ⟨b, rfl⟩
    exact ⟨π b, NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra π.toNonUnitalStarAlgHom b, rfl⟩

private lemma exists_maximal_orth_cyclic_family {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (M : VonNeumannAlgebra H) :
    ∃ S : Set H, S.Nonempty ∧ (∀ ξ ∈ S, ξ ≠ 0) ∧
      (∀ ξ ∈ S, ∀ η ∈ S, ξ ≠ η → ∀ u ∈ M.cyclicSubspace ξ, ∀ v ∈ M.cyclicSubspace η,
        ⟪u, v⟫_ℂ = 0) ∧ ⊤ ≤ (⨆ s : S, M.cyclicSubspace s.1).topologicalClosure := by
  let P : Set (Set H) := {I | (∀ ξ ∈ I, ξ ≠ 0) ∧ ∀ ξ ∈ I, ∀ η ∈ I, ξ ≠ η →
    ∀ u ∈ M.cyclicSubspace ξ, ∀ v ∈ M.cyclicSubspace η, ⟪u, v⟫_ℂ = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun C hCP hCchain ↦
    ⟨⋃₀ C, ⟨by rintro ξ ⟨I, hIC, hξI⟩; exact (hCP hIC).1 ξ hξI,
      by rintro ξ ⟨I₁, hI₁, hξ₁⟩ η ⟨I₂, hI₂, hη₂⟩ hne u hu v hv
         rcases hCchain.total hI₁ hI₂ with h | h
         · exact (hCP hI₂).2 ξ (h hξ₁) η hη₂ hne u hu v hv
         · exact (hCP hI₁).2 ξ hξ₁ η (h hη₂) hne u hu v hv⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H)
    have h0 := hSmax ⟨by simp [hemp, hξ₀], by simp [hemp]⟩
      (Set.subset_insert ξ₀ S) (Set.mem_insert ξ₀ S); simp [hemp] at h0
  refine ⟨S, hSne, hSP.1, hSP.2, ?_⟩
  let W : Submodule ℂ H := (⨆ s : S, M.cyclicSubspace s.1).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  by_contra htop
  obtain ⟨η, hηW, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦
    htop ((W.orthogonal_eq_bot_iff.mp h) ▸ le_rfl)
  have hη_not_S : η ∉ S := fun hηS ↦ hη0 (inner_self_eq_zero.mp ((W.mem_orthogonal η).mp hηW η
    (Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem ⟨η, hηS⟩
      (M.self_mem_cyclicSubspace η)))))
  have horth_η : ∀ ξ ∈ S, ∀ u ∈ M.cyclicSubspace ξ, ∀ v ∈ M.cyclicSubspace η, ⟪u, v⟫_ℂ = 0 := by
    intro ξ hξ u hu v hv
    have hv_cl : v ∈ closure ((fun x : H →L[ℂ] H ↦ x η) '' (M : Set (H →L[ℂ] H))) := by
      have hv_mem : v ∈ (M.cyclicSubspace η : Set H) := hv
      rwa [M.coe_cyclicSubspace η] at hv_mem
    refine closure_minimal ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hv_cl
    rintro _ ⟨T, hTM, rfl⟩
    change ⟪u, T η⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact (W.mem_orthogonal η).mp hηW ((star T) u) (Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem ⟨ξ, hξ⟩
        (apply_mem_cyclicSubspace_of_mem M (star_mem hTM) ξ hu)))
  exact hη_not_S <| hSmax ⟨by
      rintro ξ (rfl | hξS)
      · exact hη0
      · exact hSP.1 ξ hξS, by
    rintro ξ (rfl | hξS) ζ (rfl | hζS) hne u hu v hv
    · exact (hne rfl).elim
    · rw [← inner_conj_symm, horth_η ζ hζS v hv u hu, map_zero]
    · exact horth_η ξ hξS u hu v hv
    · exact hSP.2 ξ hξS ζ hζS hne u hu v hv⟩ (Set.subset_insert η S) (Set.mem_insert η S)

private noncomputable def ampliationStarAlgHom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Type*) :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (lp (fun _ : S ↦ H) 2 →L[ℂ] lp (fun _ : S ↦ H) 2) where
  toFun := lp.ampliation S 2
  map_one' := lp.ampliation_one
  map_mul' := lp.ampliation_mul
  map_zero' := map_zero (lp.ampliation S 2)
  map_add' := map_add (lp.ampliation S 2)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      lp.ampliation_one]
  map_star' T := (lp.star_ampliation T).symm

private lemma isInjective_ampliation_vonNeumannAlgebra {B H : Type*} [CStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ι : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hM : ι.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective) {S : Type*} [Nonempty S] :
    ((ampliationStarAlgHom S).comp ι).toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective := by
  classical
  let H_tilde := lp (fun _ : S ↦ H) 2; let amp := ampliationStarAlgHom (H := H) S
  let ι_tilde := amp.comp ι; let M_u := ι.toNonUnitalStarAlgHom.vonNeumannAlgebra
  let M_tilde := ι_tilde.toNonUnitalStarAlgHom.vonNeumannAlgebra
  have hamp_inj : Function.Injective amp := lp.ampliation_injective
  let B₁ : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' closedBall (0 : H →L[ℂ] H) 1
  let amp_wot : (H →WOT[ℂ] H) → (H_tilde →WOT[ℂ] H_tilde) := fun A ↦
    ContinuousLinearMapWOT.ofCLM (amp (ContinuousLinearMapWOT.toCLM A))
  have hamp_wot_cont : ContinuousOn amp_wot B₁ := fun A hA ↦
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun η ξ ↦ by
      have hsumm : Summable (fun s : S ↦ ‖ξ s‖ * ‖η s‖) :=
        lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) ξ η
      let f : (H →WOT[ℂ] H) → ℂ :=
        fun X ↦ ∑' s : S, ⟪ξ s, (ContinuousLinearMapWOT.toCLM X) (η s)⟫_ℂ
      have hf_eq (X : H →WOT[ℂ] H) : ⟪ξ, (amp_wot X) η⟫_ℂ = f X := by
        change ⟪ξ, amp (ContinuousLinearMapWOT.toCLM X) η⟫_ℂ = _
        exact lp.inner_ampliation_apply (ContinuousLinearMapWOT.toCLM X) η ξ
      change Tendsto (fun X : H →WOT[ℂ] H ↦ ⟪ξ, (amp_wot X) η⟫_ℂ) (𝓝[B₁] A)
        (𝓝 ⟪ξ, (amp_wot A) η⟫_ℂ)
      simp_rw [hf_eq]
      have hcont : ContinuousOn f B₁ := continuousOn_tsum (u := fun s : S ↦ ‖ξ s‖ * ‖η s‖)
        (fun s ↦ (ContinuousLinearMapWOT.continuous_inner_apply
          (continuous_id : Continuous fun X : H →WOT[ℂ] H ↦ X) (η s) (ξ s)).continuousOn)
        hsumm fun s _ hX ↦ by
          rcases hX with ⟨T, hT, rfl⟩; rw [mem_closedBall, dist_zero_right] at hT
          change ‖⟪ξ s, T (η s)⟫_ℂ‖ ≤ ‖ξ s‖ * ‖η s‖
          calc _ ≤ ‖ξ s‖ * (‖T‖ * ‖η s‖) := (norm_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
            _ ≤ ‖ξ s‖ * (1 * ‖η s‖) := by gcongr
            _ = ‖ξ s‖ * ‖η s‖ := by ring
      exact hcont A hA
  have hadj_u : VonNeumannAlgebra.adjoin (ι.range : Set (H →L[ℂ] H)) = M_u := rfl
  have hadj_tilde :
      VonNeumannAlgebra.adjoin (ι_tilde.range : Set (H_tilde →L[ℂ] H_tilde)) = M_tilde := rfl
  have hamp_sub : ∀ T ∈ M_u, amp T ∈ M_tilde := by
    have hcl := isClosed_image_ofCLM_vonNeumannAlgebra M_tilde
    have hball : ∀ T ∈ M_u, ‖T‖ ≤ 1 → amp T ∈ M_tilde := fun T hT hT1 ↦ by
      have hTwot := mem_closure_ofCLM_ball_of_mem_adjoin ι.range (hadj_u.symm ▸ hT) hT1
      have hmem := ContinuousOn.image_closure
        (hamp_wot_cont.mono <| closure_minimal (Set.image_mono Set.inter_subset_right)
          (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 1).isClosed)
        ⟨ContinuousLinearMapWOT.ofCLM T, hTwot, rfl⟩
      have hsub : amp_wot '' (ContinuousLinearMapWOT.ofCLM ''
          ((ι.range : Set (H →L[ℂ] H)) ∩ closedBall 0 1)) ⊆
          ContinuousLinearMapWOT.ofCLM '' (M_tilde : Set (H_tilde →L[ℂ] H_tilde)) := by
        rintro _ ⟨_, ⟨_, ⟨⟨b, rfl⟩, _⟩, rfl⟩, rfl⟩
        exact ⟨amp (ι b),
          NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra ι_tilde.toNonUnitalStarAlgHom b, rfl⟩
      exact ContinuousLinearMapWOT.ofCLM_injective.mem_set_image.mp
        (hcl.closure_eq ▸ closure_mono hsub hmem)
    intro T hT; by_cases hT0 : T = 0; · subst hT0; rw [map_zero]; exact M_tilde.zero_mem
    have hn : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    have h1 : amp (((‖T‖⁻¹ : ℝ) : ℂ) • T) ∈ M_tilde := hball _ (SMulMemClass.smul_mem _ hT) <| by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    have h2 := SMulMemClass.smul_mem ((‖T‖ : ℝ) : ℂ) h1
    rwa [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne',
      Complex.ofReal_one, one_smul] at h2
  have hamp_surj : ∀ y ∈ M_tilde, ∃ x ∈ M_u, amp x = y := by
    let K₁ : Set (H →WOT[ℂ] H) :=
      ContinuousLinearMapWOT.ofCLM '' ((M_u : Set (H →L[ℂ] H)) ∩ closedBall 0 1)
    have himg_cl : IsClosed (amp_wot '' K₁) :=
      ((M_u.isCompact_image_ofCLM_inter_closedBall 0 1).image_of_continuousOn
        (hamp_wot_cont.mono (Set.image_mono Set.inter_subset_right))).isClosed
    have hball_sub : ∀ y ∈ M_tilde, ‖y‖ ≤ 1 → ∃ x ∈ M_u, amp x = y := fun y hy hy1 ↦ by
      have hy_cl := mem_closure_ofCLM_ball_of_mem_adjoin ι_tilde.range (hadj_tilde.symm ▸ hy) hy1
      have hsub : ContinuousLinearMapWOT.ofCLM ''
          ((ι_tilde.range : Set (H_tilde →L[ℂ] H_tilde)) ∩ closedBall 0 1) ⊆ amp_wot '' K₁ := by
        rintro _ ⟨_, ⟨⟨b, rfl⟩, hb1⟩, rfl⟩; rw [mem_closedBall, dist_zero_right] at hb1
        have hnb : ‖ι b‖ ≤ 1 := by
          rwa [← NonUnitalStarAlgHom.norm_map amp.toNonUnitalStarAlgHom hamp_inj (ι b)]
        exact ⟨ContinuousLinearMapWOT.ofCLM (ι b), ⟨ι b,
          ⟨NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra ι.toNonUnitalStarAlgHom b,
            mem_closedBall_zero_iff.mpr hnb⟩, rfl⟩, rfl⟩
      rcases himg_cl.closure_eq ▸ closure_mono hsub hy_cl with ⟨_, ⟨x, ⟨hx, _⟩, rfl⟩, hEq⟩
      exact ⟨x, hx, ContinuousLinearMapWOT.ofCLM_injective hEq⟩
    intro y hy; by_cases hy0 : y = 0; · subst hy0; exact ⟨0, M_u.zero_mem, map_zero amp⟩
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    obtain ⟨x₁, hx₁, hamp_x₁⟩ := hball_sub (((‖y‖⁻¹ : ℝ) : ℂ) • y) (SMulMemClass.smul_mem _ hy)
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hny.le),
            inv_mul_cancel₀ hny.ne'])
    refine ⟨((‖y‖ : ℝ) : ℂ) • x₁, SMulMemClass.smul_mem _ hx₁, ?_⟩
    rw [map_smul, hamp_x₁, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hny.ne',
      Complex.ofReal_one, one_smul]
  let ampHom : M_u →⋆ₐ[ℂ] M_tilde :=
    { toFun := fun T ↦ ⟨amp T.1, hamp_sub T.1 T.2⟩, map_one' := Subtype.ext (map_one amp),
      map_mul' := fun T₁ T₂ ↦ Subtype.ext (map_mul amp T₁.1 T₂.1),
      map_zero' := Subtype.ext (map_zero amp),
      map_add' := fun T₁ T₂ ↦ Subtype.ext (map_add amp T₁.1 T₂.1),
      commutes' := fun c ↦ Subtype.ext (amp.commutes c),
      map_star' := fun T ↦ Subtype.ext (map_star amp T.1) }
  exact PaperLib.VonNeumannAlgebra.IsInjective.of_starAlgEquiv hM <|
    StarAlgEquiv.ofBijective ampHom
    ⟨fun T₁ T₂ h ↦ Subtype.ext (hamp_inj (congrArg Subtype.val h)),
     fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := hamp_surj y hy; exact ⟨⟨x, hx⟩, rfl⟩⟩

private lemma lpCoordIso_memℓp {ι : Type*} (E F : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (J : ∀ i, E i →ₗᵢ[ℂ] F i) (w : lp E 2) : Memℓp (fun i ↦ J i (w i)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  convert (lp.memℓp w).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal) using 1
  funext i; rw [LinearIsometry.norm_map]

private noncomputable def lpCoordIso {ι : Type*} (E F : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (J : ∀ i, E i →ₗᵢ[ℂ] F i) : lp E 2 →ₗᵢ[ℂ] lp F 2 where
  toFun w := ⟨fun i ↦ J i (w i), lpCoordIso_memℓp E F J w⟩
  map_add' w₁ w₂ := Subtype.ext <| funext fun i ↦ map_add (J i) (w₁ i) (w₂ i)
  map_smul' c w := Subtype.ext <| funext fun i ↦ map_smul (J i) c (w i)
  norm_map' w := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsq : ‖(⟨fun i ↦ J i (w i), lpCoordIso_memℓp E F J w⟩ : lp F 2)‖ ^
        (2 : ℝ≥0∞).toReal = ‖w‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
      congr 1; funext i; rw [LinearIsometry.norm_map]
    rw [h2] at hsq; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using hsq)

private lemma lpCoordIso_apply {ι : Type*} (E F : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (J : ∀ i, E i →ₗᵢ[ℂ] F i) (w : lp E 2) (i : ι) : lpCoordIso E F J w i = J i (w i) := rfl

private noncomputable def singleUniversalIsometry {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [DecidableEq (StateIndex B)] (ω : StateIndex B) :
    ω.1.GNS →ₗᵢ[ℂ] UniversalGNSSpace B where
  toFun := lp.single (E := fun ν : StateIndex B ↦ ν.1.GNS) 2 ω
  map_add' := lp.single_add (E := fun ν : StateIndex B ↦ ν.1.GNS) 2 ω
  map_smul' := lp.single_smul (E := fun ν : StateIndex B ↦ ν.1.GNS) 2 ω
  norm_map' := lp.norm_single (E := fun ν : StateIndex B ↦ ν.1.GNS) (by norm_num) ω

private lemma unitalGelfandNaimarkRep_singleUniversalIsometry {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [DecidableEq (StateIndex B)]
    (b : B) (ω : StateIndex B) (u : ω.1.GNS) :
    unitalGelfandNaimarkRep B b (singleUniversalIsometry ω u) =
      singleUniversalIsometry ω (ω.1.gnsStarAlgHom b u) := by
  refine Subtype.ext <| funext fun ν ↦ ?_; rw [unitalGelfandNaimarkRep_apply]
  by_cases hν : ν = ω
  · subst hν
    change ν.1.gnsStarAlgHom b ((lp.single (E := fun μ : StateIndex B ↦ μ.1.GNS) 2 ν u) ν) =
      (lp.single (E := fun μ : StateIndex B ↦ μ.1.GNS) 2 ν (ν.1.gnsStarAlgHom b u)) ν
    rw [lp.single_apply_self (E := fun μ : StateIndex B ↦ μ.1.GNS) 2 ν u,
      lp.single_apply_self (E := fun μ : StateIndex B ↦ μ.1.GNS) 2 ν _]
  · change ν.1.gnsStarAlgHom b ((lp.single (E := fun μ : StateIndex B ↦ μ.1.GNS) 2 ω u) ν) =
      (lp.single (E := fun μ : StateIndex B ↦ μ.1.GNS) 2 ω (ω.1.gnsStarAlgHom b u)) ν
    rw [lp.single_apply_ne (E := fun μ : StateIndex B ↦ μ.1.GNS) 2 ω u hν,
      lp.single_apply_ne (E := fun μ : StateIndex B ↦ μ.1.GNS) 2 ω _ hν, map_zero]

private lemma exists_cyclicGNSIso {B H : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0) :
    ∃ J : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.cyclicSubspace ξ →ₗᵢ[ℂ] UniversalGNSSpace B,
      ∀ (b : B) (v : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.cyclicSubspace ξ),
        unitalGelfandNaimarkRep B b (J v) = J ⟨π b v.1,
          apply_mem_cyclicSubspace_of_mem π.toNonUnitalStarAlgHom.vonNeumannAlgebra
            (NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra
              π.toNonUnitalStarAlgHom b) ξ v.2⟩ := by
  classical
  let K := π.toNonUnitalStarAlgHom.vonNeumannAlgebra.cyclicSubspace ξ
  have : CompleteSpace K :=
    (π.toNonUnitalStarAlgHom.vonNeumannAlgebra.isClosed_cyclicSubspace ξ).completeSpace_coe
  let ξhat : H := ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ; have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hξhat_norm : ‖ξhat‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have hξhat_mem : ξhat ∈ K :=
    K.smul_mem _ (π.toNonUnitalStarAlgHom.vonNeumannAlgebra.self_mem_cyclicSubspace ξ)
  let ω : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    { toFun := fun b ↦ ⟪ξhat, π b ξhat⟫_ℂ
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    fun b hb ↦ inner_nonneg_of_clm_nonneg
      (by simpa [map_zero] using starAlgHom_monotone π hb) ξhat
  have hω_norm : ‖(PositiveContinuousLinearMap.ofClass ω : B →L[ℂ] ℂ)‖ = 1 :=
    Complex.ofReal_injective <|
      (ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp ω.monotone).trans <| by
        change ⟪ξhat, π 1 ξhat⟫_ℂ = 1
        rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξhat_norm]; norm_num
  let idx : StateIndex B := ⟨ω, hω_norm⟩
  let πK_op (b : B) : K →L[ℂ] K :=
    { toFun := fun x ↦ ⟨π b x.1, apply_mem_cyclicSubspace_of_mem _
        (NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra π.toNonUnitalStarAlgHom b) ξ x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (π b) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (π b) c x.1)
      cont := (π b).continuous.subtype_map fun x hx ↦ apply_mem_cyclicSubspace_of_mem _
        (NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra π.toNonUnitalStarAlgHom b) ξ hx }
  let πK : B →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := πK_op
      map_one' := ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
        change π 1 x.1 = x.1; rw [map_one, one_apply_eq_self]
      map_mul' := fun a b ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
        change π (a * b) x.1 = π a (π b x.1); rw [map_mul, mul_apply_eq_comp]
      map_zero' := ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
        change π 0 x.1 = 0; rw [map_zero, zero_apply]
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
        change π (a + b) x.1 = π a x.1 + π b x.1; rw [map_add, add_apply]
      commutes' := fun c ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
        change π (algebraMap ℂ B c) x.1 = c • x.1
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_apply, one_apply_eq_self]
      map_star' := fun a ↦ ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        change ⟪(y : H), π (star a) x.1⟫_ℂ = ⟪π a y.1, x.1⟫_ℂ
        rw [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right] }
  have hcyc : DenseRange (fun b : B ↦ πK b ⟨ξhat, hξhat_mem⟩) := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro y
    have hy : y.1 ∈ closure (Set.range (fun b : B ↦ π b ξ)) := by
      rw [← cyclicSubspace_vonNeumannAlgebra_eq π ξ]; exact y.2
    rw [Metric.mem_closure_iff] at hy ⊢; intro ε hε; obtain ⟨_, ⟨b, rfl⟩, hdist⟩ := hy ε hε
    refine ⟨πK (((‖ξ‖ : ℝ) : ℂ) • b) ⟨ξhat, hξhat_mem⟩, ⟨_, rfl⟩, ?_⟩; rw [Subtype.dist_eq]
    have hact : ((πK (((‖ξ‖ : ℝ) : ℂ) • b) ⟨ξhat, hξhat_mem⟩ : K) : H) = π b ξ := by
      change π (((‖ξ‖ : ℝ) : ℂ) • b) (((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ) = π b ξ
      rw [map_smul, map_smul, smul_apply, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    rwa [hact]
  let U : idx.1.GNS ≃ₗᵢ[ℂ] K :=
    ω.gnsEquiv πK.toNonUnitalStarAlgHom ⟨ξhat, hξhat_mem⟩ hcyc fun _ ↦ rfl
  refine ⟨(singleUniversalIsometry idx).comp U.symm.toLinearIsometry, fun b v ↦ ?_⟩
  change unitalGelfandNaimarkRep B b (singleUniversalIsometry idx (U.symm v)) =
    singleUniversalIsometry idx (U.symm (πK b v))
  rw [unitalGelfandNaimarkRep_singleUniversalIsometry]
  exact congrArg (singleUniversalIsometry idx)
    (ω.gnsEquiv_symm_intertwines_unital πK ⟨ξhat, hξhat_mem⟩ hcyc (fun _ ↦ rfl) b v).symm

private lemma exists_hilbertSumIntertwiner {B H U_space ι : Type*} [CStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup U_space] [InnerProductSpace ℂ U_space] [CompleteSpace U_space]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (ι_u : B →⋆ₐ[ℂ] (U_space →L[ℂ] U_space))
    (K : ι → Submodule ℂ H)
    (hHilb : IsHilbertSum ℂ (fun i ↦ K i) (fun i ↦ (K i).subtypeₗᵢ))
    (hinv : ∀ b i, ∀ v : K i, π b v.1 ∈ K i)
    (hJ : ∀ i : ι, ∃ J : K i →ₗᵢ[ℂ] U_space,
      ∀ (b : B) (v : K i), ι_u b (J v) = J ⟨π b v.1, hinv b i v⟩) :
    ∃ V₀ : H →ₗᵢ[ℂ] lp (fun _ : ι ↦ U_space) 2,
      ∀ b x, ((ampliationStarAlgHom ι).comp ι_u) b (V₀ x) = V₀ (π b x) := by
  let W : H ≃ₗᵢ[ℂ] lp (fun i : ι ↦ K i) 2 := hHilb.linearIsometryEquiv
  choose J hJ_inter using hJ
  let V₀ : H →ₗᵢ[ℂ] lp (fun _ : ι ↦ U_space) 2 :=
    (lpCoordIso (fun i : ι ↦ K i) (fun _ : ι ↦ U_space) J).comp W.toLinearIsometry
  have hmem_πw (b : B) (w : lp (fun i : ι ↦ K i) 2) :
      Memℓp (fun i : ι ↦ (⟨π b (w i).1, hinv b i (w i)⟩ : K i)) 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]; simp_rw [h2, Real.rpow_two]
    have hw_sum : Summable (fun i : ι ↦ ‖w i‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp w).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
      (hw_sum.mul_left (‖π b‖ ^ 2))
    have hle : ‖(⟨π b (w i).1, hinv b i (w i)⟩ : K i)‖ ≤ ‖π b‖ * ‖w i‖ := (π b).le_opNorm (w i).1
    nlinarith [norm_nonneg (⟨π b (w i).1, hinv b i (w i)⟩ : K i), norm_nonneg (π b),
      norm_nonneg (w i)]
  have hw_eq (b : B) (x : H) :
      W (π b x) = ⟨fun i ↦ ⟨π b (W x i).1, hinv b i (W x i)⟩, hmem_πw b (W x)⟩ := by
    apply W.symm.injective; rw [W.symm_apply_apply]
    have h1 := (π b).hasSum (hHilb.hasSum_linearIsometryEquiv_symm (W x))
    rw [W.symm_apply_apply] at h1
    exact h1.unique (hHilb.hasSum_linearIsometryEquiv_symm
      ⟨fun i ↦ ⟨π b (W x i).1, hinv b i (W x i)⟩, hmem_πw b (W x)⟩)
  refine ⟨V₀, fun b x ↦ Subtype.ext <| funext fun i ↦ ?_⟩
  rw [show ((ampliationStarAlgHom ι).comp ι_u) b (V₀ x) i = ι_u b (V₀ x i) from
        lp.ampliation_apply_apply (ι_u b) (V₀ x) i,
    show V₀ x i = J i (W x i) from lpCoordIso_apply _ _ J (W x) i,
    show V₀ (π b x) i = J i (W (π b x) i) from lpCoordIso_apply _ _ J (W (π b x)) i,
    congr_fun (congrArg Subtype.val (hw_eq b x)) i, hJ_inter i b (W x i)]

private lemma exists_cyclicEmbedding {B H : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) (hSne0 : ∀ ξ ∈ S, ξ ≠ 0)
    (hSorth : ∀ ξ ∈ S, ∀ η ∈ S, ξ ≠ η →
      ∀ u ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra.cyclicSubspace ξ,
      ∀ v ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra.cyclicSubspace η, ⟪u, v⟫_ℂ = 0)
    (hStotal : ⊤ ≤ (⨆ s : S,
      π.toNonUnitalStarAlgHom.vonNeumannAlgebra.cyclicSubspace s.1).topologicalClosure) :
    ∃ V₀ : H →ₗᵢ[ℂ] lp (fun _ : S ↦ UniversalGNSSpace B) 2,
      ∀ b x, ((ampliationStarAlgHom S).comp (unitalGelfandNaimarkRep B)) b (V₀ x) =
        V₀ (π b x) := by
  classical
  let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra
  let K : S → Submodule ℂ H := fun s ↦ M.cyclicSubspace s.1
  have (s : S) : CompleteSpace (K s) := (M.isClosed_cyclicSubspace s.1).completeSpace_coe
  exact exists_hilbertSumIntertwiner π (unitalGelfandNaimarkRep B) K
    (IsHilbertSum.mkInternal K (fun s₁ s₂ hne u v ↦
      hSorth s₁.1 s₁.2 s₂.1 s₂.2 (Subtype.coe_ne_coe.mpr hne) u.1 u.2 v.1 v.2) hStotal)
    (fun b s v ↦ apply_mem_cyclicSubspace_of_mem M
      (NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra π.toNonUnitalStarAlgHom b) s.1 v.2)
    (fun s ↦ exists_cyclicGNSIso π (hSne0 s.1 s.2))

private lemma isInjective_intertwined_vonNeumannAlgebra {B H K : Type*} [CStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hρ : ρ.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective)
    (V₀ : H →ₗᵢ[ℂ] K) (hintertwine : ∀ b x, ρ b (V₀ x) = V₀ (π b x)) :
    π.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective := by
  let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra
  let M_K := ρ.toNonUnitalStarAlgHom.vonNeumannAlgebra
  let L : Submodule ℂ K := LinearMap.range V₀.toLinearMap; let eV : H ≃ₗᵢ[ℂ] L := V₀.equivRange
  have : CompleteSpace L := V₀.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  have : L.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace L
  have hpL_comm : L.starProjection ∈ M_K.commutant := by
    rw [NonUnitalStarAlgHom.commutant_vonNeumannAlgebra, NonUnitalStarAlgHom.mem_commutant_iff]
    intro b; have hinv (a : B) : ∀ y ∈ L, ρ a y ∈ L := by
      rintro _ ⟨x, rfl⟩; exact ⟨π a x, (hintertwine a x).symm⟩
    have hPTP (a : B) : L.starProjection * ρ a * L.starProjection = ρ a * L.starProjection :=
      ContinuousLinearMap.ext fun y ↦ Submodule.starProjection_eq_self_iff.mpr
        (hinv a _ (Submodule.starProjection_apply_mem L y))
    have h := congrArg star (hPTP (star b))
    simp only [map_star, star_mul, star_star, (isSelfAdjoint_starProjection L).star_eq,
      mul_assoc] at h
    exact (by simpa [mul_assoc] using h.symm :
      L.starProjection * ρ b = L.starProjection * ρ b * L.starProjection).trans (hPTP b)
  let M_L : VonNeumannAlgebra L := M.mapLinearIsometryEquiv eV
  let N_L : VonNeumannAlgebra L := (M_K.commutant.reduceVNA L hpL_comm).commutant
  have hcomp_gens (b : B) : VonNeumannAlgebra.compSub L (ρ b) = eV.conjStarAlgEquiv (π b) := by
    refine ContinuousLinearMap.ext fun l ↦ ?_; obtain ⟨x, rfl⟩ := eV.surjective l
    rw [VonNeumannAlgebra.compSub_apply, show eV.conjStarAlgEquiv (π b) (eV x) = eV (π b x) by
      change eV (π b (eV.symm (eV x))) = eV (π b x); rw [eV.symm_apply_apply],
      show (eV x : K) = V₀ x from rfl, hintertwine b x,
      show V₀ (π b x) = (eV (π b x) : K) from rfl]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (eV (π b x))
  have hML_le_NL : M_L ≤ N_L := by
    rw [show M_L = VonNeumannAlgebra.adjoin (eV.conjStarAlgEquiv '' (π.range : Set _)) from
      VonNeumannAlgebra.mapLinearIsometryEquiv_adjoin eV (π.range : Set (H →L[ℂ] H)),
      VonNeumannAlgebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩; change eV.conjStarAlgEquiv (π b) ∈ N_L
    let Z := VonNeumannAlgebra.commSpanClosure M_K L
    have hzM := (VonNeumannAlgebra.commSpanClosure_starProjection_mem M_K L hpL_comm).1
    let S_b : M_K.reduceVNA Z hzM := ⟨VonNeumannAlgebra.compSub Z (ρ b),
      VonNeumannAlgebra.compSub_mem_reduceVNA hzM
        (NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra ρ.toNonUnitalStarAlgHom b)⟩
    suffices hcomm_eq : (VonNeumannAlgebra.compressionCommutantEquiv M_K L hpL_comm S_b).1 =
        eV.conjStarAlgEquiv (π b) by
      rw [← hcomm_eq]; exact (VonNeumannAlgebra.compressionCommutantEquiv M_K L hpL_comm S_b).2
    rw [VonNeumannAlgebra.compressionCommutantEquiv_apply, ← hcomp_gens b]
    refine ContinuousLinearMap.ext fun l ↦ ?_
    rw [VonNeumannAlgebra.compSub_apply, VonNeumannAlgebra.compSub_apply,
      VonNeumannAlgebra.liftSub_compSub]
    have hZl : Z.starProjection l.1 = l.1 := Submodule.starProjection_eq_self_iff.mpr
      (VonNeumannAlgebra.le_commSpanClosure M_K L l.2)
    have hZρl : Z.starProjection (ρ b l.1) = ρ b l.1 := by
      obtain ⟨x, rfl⟩ := eV.surjective l
      rw [show (eV x : K) = V₀ x from rfl, hintertwine b x]
      exact Submodule.starProjection_eq_self_iff.mpr
        (VonNeumannAlgebra.le_commSpanClosure M_K L ⟨π b x, rfl⟩)
    change _ = _; rw [show (Z.starProjection * ρ b * Z.starProjection) l.1 =
      Z.starProjection (ρ b (Z.starProjection l.1)) from rfl, hZl, hZρl]
  have hML_closed := isClosed_image_ofCLM_vonNeumannAlgebra M_L
  have hadj_K : VonNeumannAlgebra.adjoin (ρ.range : Set (K →L[ℂ] K)) = M_K := rfl
  have hNL_le_ML : N_L ≤ M_L := fun x hx ↦ by
    obtain ⟨S₀, hS₀⟩ := (VonNeumannAlgebra.compressionCommutantEquiv M_K L hpL_comm).surjective
      ⟨x, hx⟩
    have hx_eq : x = VonNeumannAlgebra.compSub L
        (VonNeumannAlgebra.liftSub (VonNeumannAlgebra.commSpanClosure M_K L) S₀.1) :=
      (congrArg Subtype.val hS₀.symm).trans
        (VonNeumannAlgebra.compressionCommutantEquiv_apply M_K L hpL_comm S₀)
    rw [hx_eq]
    have hball (A : K →L[ℂ] K) (hAM : A ∈ M_K) (hA1 : ‖A‖ ≤ 1) :
        VonNeumannAlgebra.compSub L A ∈ M_L := by
      have hAwot := mem_closure_ofCLM_ball_of_mem_adjoin ρ.range (hadj_K.symm ▸ hAM) hA1
      let f_wot : (K →WOT[ℂ] K) → (L →WOT[ℂ] L) := fun W₀ ↦
        ContinuousLinearMapWOT.ofCLM
          (VonNeumannAlgebra.compSub L (ContinuousLinearMapWOT.toCLM W₀))
      have hf_cont : Continuous f_wot := continuous_iff_continuousAt.mpr fun W₀ ↦
        ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun l₂ l₁ ↦ by
          have h1 := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
            (tendsto_id (x := 𝓝 W₀))) l₂.1 l₁.1
          have hi (B₀ : K →WOT[ℂ] K) : ⟪l₁, f_wot B₀ l₂⟫_ℂ = ⟪l₁.1, B₀ l₂.1⟫_ℂ := by
            change ⟪l₁, VonNeumannAlgebra.compSub L (ContinuousLinearMapWOT.toCLM B₀) l₂⟫_ℂ = _
            rw [VonNeumannAlgebra.compSub_apply,
              Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]; rfl
          exact (h1.congr fun B₀ ↦ (hi B₀).symm).trans_eq (by rw [hi W₀])
      have hsub_ML : f_wot '' (ContinuousLinearMapWOT.ofCLM ''
          ((ρ.range : Set (K →L[ℂ] K)) ∩ closedBall 0 1)) ⊆
          ContinuousLinearMapWOT.ofCLM '' (M_L : Set (L →L[ℂ] L)) := by
        rintro _ ⟨_, ⟨_, ⟨⟨b, rfl⟩, _⟩, rfl⟩, rfl⟩
        refine ⟨eV.conjStarAlgEquiv (π b), ?_,
          congrArg ContinuousLinearMapWOT.ofCLM (hcomp_gens b).symm⟩
        change eV.conjStarAlgEquiv (π b) ∈ M.mapLinearIsometryEquiv eV
        rw [VonNeumannAlgebra.mem_mapLinearIsometryEquiv_iff,
          eV.conjStarAlgEquiv.symm_apply_apply]
        exact NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra π.toNonUnitalStarAlgHom b
      exact ContinuousLinearMapWOT.ofCLM_injective.mem_set_image.mp <| hML_closed.closure_eq ▸
        closure_mono hsub_ML (image_closure_subset_closure_image hf_cont ⟨_, hAwot, rfl⟩)
    let T := VonNeumannAlgebra.liftSub (VonNeumannAlgebra.commSpanClosure M_K L) S₀.1
    have hTM : T ∈ M_K := VonNeumannAlgebra.mem_reduceVNA_iff.mp S₀.2
    let c : ℝ := ‖T‖ + 1; have hc : 0 < c := by positivity
    let T₁ : K →L[ℂ] K := ((c⁻¹ : ℝ) : ℂ) • T
    have hT₁_norm : ‖T₁‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      exact inv_mul_le_one_of_le₀ (by linarith) hc.le
    rw [show VonNeumannAlgebra.compSub L T = ((c : ℝ) : ℂ) • VonNeumannAlgebra.compSub L T₁ by
      rw [← VonNeumannAlgebra.compSub_smul]; congr 1
      simp only [T₁, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
        Complex.ofReal_one, one_smul]]
    exact SMulMemClass.smul_mem _ (hball T₁ (SMulMemClass.smul_mem _ hTM) hT₁_norm)
  have hML_inj : M_L.IsInjective := by
    rw [le_antisymm hML_le_NL hNL_le_ML]; exact hρ.commutant_reduceVNA hpL_comm
  exact (VonNeumannAlgebra.isInjective_mapLinearIsometryEquiv_iff eV).mp hML_inj

private lemma isInjective_of_isInjective_universal {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B]
    (hMu : (unitalGelfandNaimarkRep B).toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective := by
  let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have : Subsingleton (H →L[ℂ] H) := inferInstance
    have hbot : M = ⊥ := by ext T; simp [Subsingleton.elim T 0]
    change M.IsInjective; rw [hbot]; exact VonNeumannAlgebra.isInjective_bot
  · obtain ⟨S, hSne, hSne0, hSorth, hStotal⟩ := exists_maximal_orth_cyclic_family M
    have : Nonempty S := hSne.to_subtype
    obtain ⟨V₀, hintertwine⟩ := exists_cyclicEmbedding π S hSne0 hSorth hStotal
    exact isInjective_intertwined_vonNeumannAlgebra π
      ((ampliationStarAlgHom S).comp (unitalGelfandNaimarkRep B))
      (isInjective_ampliation_vonNeumannAlgebra (unitalGelfandNaimarkRep B) hMu (S := S))
      V₀ hintertwine

/-- **Effros–Lance theorem for unital CPAP.** If a unital complex $C^*$-algebra $B$ has the
unital completely positive approximation property (`CStarAlgebra.HasUnitalCPAP`), then for every
unital $\ast$-representation $\pi : B \to_{\star} \mathcal{B}(H)$ on a complex Hilbert space $H$,
the generated von Neumann algebra $\pi(B)''$ is injective. -/
theorem isInjective_vonNeumannAlgebra_of_hasUnitalCPAP
    {B : Type*} [CStarAlgebra B] (hB : HasUnitalCPAP B)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    π.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact isInjective_of_isInjective_universal (isInjective_universalGelfandNaimarkRep hB) π

end RepresentationIndependence

end CStarAlgebra

