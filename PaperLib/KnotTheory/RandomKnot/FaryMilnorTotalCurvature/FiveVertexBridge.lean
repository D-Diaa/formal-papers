module

public import PaperLib.KnotTheory.RandomKnot.FaryMilnorTotalCurvature.CroftonBridgeBound

import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Data.Fin.Basic
import TauCeti.Geometry.Polygon.Basic
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Five-Vertex One-Bridge Theorem

This module proves that every simple spatial polygon with at most five vertices admits a generic
height direction with at most one local maximum, hence has polygonal bridge number `1`. As a
corollary, any knot type with polygonal bridge number at least `2` has polygonal stick number at
least `6`. All results are proved under standard Lean axioms.

## Main declarations

- `polygonalBridgeCount_le_one_of_le_five`: every simple spatial polygon with at most five vertices
  has bridge count at most `1`.
- `polygonalBridgeNumber_eq_one_of_le_five`: every nonempty simple spatial polygon with at most
  five vertices has bridge number `1`.
- `six_le_polygonalStickNumber_of_two_le_bridgeNumber`: every simple spatial polygon with bridge
  number at least `2` has stick number at least `6`.
-/

namespace PaperLib.KnotTheory.RandomKnot

public section

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

private theorem three_le_ne_finRotate {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : i ≠ finRotate n i := by
  intro h; have hv := congrArg Fin.val h
  rw [Fin.coe_finRotate_eq_ite] at hv; split_ifs at hv <;> omega

private theorem finRotate_succ_apply_eq {m : ℕ} (i : Fin (m + 1)) :
    finRotate (m + 1) i = i + 1 := by
  cases m with
  | zero => rw [Fin.eq_zero i]; rfl
  | succ k =>
    rw [Fin.ext_iff, Fin.coe_finRotate_eq_ite, Fin.val_add_eq_ite, Fin.val_one_of_two_le (by omega)]
    split_ifs <;> omega

/-! ## Section 5: Five-Vertex One-Bridge Theorem -/

private theorem inner_add_smul_sign_preserve {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {m : ℕ} [NeZero m] (w p : V) (e : Fin m → V) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ k : Fin m,
      (⟪e k, w⟫_ℝ = 0 → ⟪e k, w + ε • p⟫_ℝ = ε * ⟪e k, p⟫_ℝ) ∧
      (0 < ⟪e k, w⟫_ℝ → 0 < ⟪e k, w + ε • p⟫_ℝ) ∧
      (⟪e k, w⟫_ℝ < 0 → ⟪e k, w + ε • p⟫_ℝ < 0) := by
  let f : Fin m → ℝ := fun k ↦
    if ⟪e k, w⟫_ℝ = 0 ∨ ⟪e k, p⟫_ℝ = 0 then 1 else |⟪e k, w⟫_ℝ| / (2 * |⟪e k, p⟫_ℝ|)
  let ε₀ := Finset.univ.inf' Finset.univ_nonempty f
  have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff _).2 fun k _ ↦ by
    dsimp only [f]; split_ifs with hk
    · exact one_pos
    · push Not at hk; exact div_pos (abs_pos.mpr hk.1) (mul_pos two_pos (abs_pos.mpr hk.2))
  refine ⟨ε₀, hε₀, fun ε hε hεle k ↦ ?_⟩
  have hlin : ⟪e k, w + ε • p⟫_ℝ = ⟪e k, w⟫_ℝ + ε * ⟪e k, p⟫_ℝ := by
    simp [inner_add_right, inner_smul_right]
  refine ⟨fun hw0 ↦ by rw [hlin, hw0, zero_add], fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [hlin]; by_cases hp : ⟪e k, p⟫_ℝ = 0
    · simp [hp, hpos]
    · have hle : ε ≤ |⟪e k, w⟫_ℝ| / (2 * |⟪e k, p⟫_ℝ|) := by
        simpa [f, hpos.ne', hp] using hεle.trans (Finset.inf'_le f (Finset.mem_univ k))
      have hpabs : 0 < |⟪e k, p⟫_ℝ| := abs_pos.mpr hp
      have hbd : ε * |⟪e k, p⟫_ℝ| ≤ ⟪e k, w⟫_ℝ / 2 :=
        (mul_le_mul_of_nonneg_right hle hpabs.le).trans_eq (by
          rw [abs_of_pos hpos]; field_simp [hpabs.ne'])
      nlinarith [neg_abs_le ⟪e k, p⟫_ℝ]
  · rw [hlin]; by_cases hp : ⟪e k, p⟫_ℝ = 0
    · simp [hp, hneg]
    · have hle : ε ≤ |⟪e k, w⟫_ℝ| / (2 * |⟪e k, p⟫_ℝ|) := by
        simpa [f, hneg.ne, hp] using hεle.trans (Finset.inf'_le f (Finset.mem_univ k))
      have hpabs : 0 < |⟪e k, p⟫_ℝ| := abs_pos.mpr hp
      have hbd : ε * |⟪e k, p⟫_ℝ| ≤ -⟪e k, w⟫_ℝ / 2 :=
        (mul_le_mul_of_nonneg_right hle hpabs.le).trans_eq (by
          rw [abs_of_neg hneg]; field_simp [hpabs.ne'])
      nlinarith [le_abs_self ⟪e k, p⟫_ℝ]

private theorem rot5_props (k : ℕ) (P : Polygon (EuclideanSpace ℝ (Fin 3)) 5) :
    polygonalBridgeCount (Polygon.rotate^[k] P) = polygonalBridgeCount P ∧
      (P.IsSimple ℝ → (Polygon.rotate^[k] P).IsSimple ℝ) ∧
      (∀ m : Fin 5, polyEdgeVec (Polygon.rotate^[k] P) m =
        polyEdgeVec P (⟨k % 5, Nat.mod_lt _ (by decide)⟩ + m)) := by
  induction k generalizing P with
  | zero =>
    refine ⟨rfl, id, fun m ↦ ?_⟩
    congr 1; ext; simp
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih P.rotate
    refine ⟨h1.trans (polygonalBridgeCount_rotate P),
      fun h ↦ h2 ((Polygon.isSimple_rotate_iff P).mpr h), fun m ↦ ?_⟩
    rw [Function.iterate_succ_apply, h3 m, polyEdgeVec_rotate, finRotate_succ_apply_eq]
    congr 1; ext
    simp only [Fin.val_add, Fin.val_one_of_two_le (by decide : 2 ≤ 5), Nat.mod_add_mod]
    omega

private theorem localMaxCount_five_eq_boolCard {Q : Polygon (EuclideanSpace ℝ (Fin 3)) 5}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsGenericHeightDir Q u) (i : Fin 5) :
    polygonalLocalMaxCount Q u =
      (Finset.univ.filter fun k : Fin 5 ↦
        decide (0 < ⟪polyEdgeVec Q (i + k), u⟫_ℝ) = true ∧
        decide (0 < ⟪polyEdgeVec Q (i + (k + 1)), u⟫_ℝ) = false).card := by
  classical rw [polygonalLocalMaxCount_eq_card]
  refine Finset.card_equiv (Equiv.addLeft i).symm fun k ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.addLeft_symm_apply,
    finRotate_succ_apply_eq, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  have hk : i + (-i + k) = k := add_neg_cancel_left i k
  have hk1 : i + (-i + k + 1) = k + 1 := by rw [← add_assoc, hk]
  rw [hk, hk1]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h ((isGenericHeightDir_iff _ _).mp hu (k + 1))⟩

private theorem localMaxCount_five_eq_one_of_signs {Q : Polygon (EuclideanSpace ℝ (Fin 3)) 5}
    {w p : EuclideanSpace ℝ (Fin 3)} (hp : IsGenericHeightDir Q p) (b : Fin 5 → Bool)
    (hdec : ∀ k : Fin 5, decide (0 < if ⟪polyEdgeVec Q k, w⟫_ℝ = 0
      then ⟪polyEdgeVec Q k, p⟫_ℝ else ⟪polyEdgeVec Q k, w⟫_ℝ) = b k)
    (hc : (Finset.univ.filter fun k : Fin 5 ↦ b k = true ∧ b (k + 1) = false).card = 1) :
    polygonalBridgeCount Q ≤ 1 := by
  obtain ⟨ε, hεpos, hε⟩ := inner_add_smul_sign_preserve w p (polyEdgeVec Q)
  let u := w + ε • p
  have hgen : IsGenericHeightDir Q u := (isGenericHeightDir_iff _ _).mpr fun k ↦ by
    rcases lt_trichotomy ⟪polyEdgeVec Q k, w⟫_ℝ 0 with hk | hk | hk
    · exact (hε ε hεpos le_rfl k).2.2 hk |>.ne
    · rw [(hε ε hεpos le_rfl k).1 hk]
      exact mul_ne_zero hεpos.ne' ((isGenericHeightDir_iff _ _).mp hp k)
    · exact (hε ε hεpos le_rfl k).2.1 hk |>.ne'
  have hu0 : u ≠ 0 := fun h ↦ by
    have := (isGenericHeightDir_iff _ _).mp hgen 0; simp [h] at this
  refine (polygonalBridgeCount_le_of_isGeneric hu0 hgen).trans_eq ?_
  rw [localMaxCount_five_eq_boolCard hgen 0]
  have hs : ∀ k : Fin 5, decide (0 < ⟪polyEdgeVec Q (0 + k), u⟫_ℝ) = b k := fun k ↦ by
    rw [zero_add, ← hdec k]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    rcases lt_trichotomy ⟪polyEdgeVec Q k, w⟫_ℝ 0 with hk | hk | hk
    · simp only [hk.ne, ↓reduceIte]
      exact iff_of_false ((hε ε hεpos le_rfl k).2.2 hk).not_gt hk.not_gt
    · simp only [hk, ↓reduceIte]; rw [(hε ε hεpos le_rfl k).1 hk]
      exact ⟨fun h ↦ pos_of_mul_pos_right h hεpos.le, fun h ↦ mul_pos hεpos h⟩
    · simp only [hk.ne', ↓reduceIte]; exact iff_of_true ((hε ε hεpos le_rfl k).2.1 hk) hk
  convert hc using 2; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hs k, ← hs (k + 1), (add_assoc (0 : Fin 5) k 1).symm]

private theorem bridgeCount_le_one_of_totalCurvature_lt_four_pi {n : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hP : P.HasNondegenerateEdges)
    (hlt : polygonalTotalCurvature P < 4 * Real.pi) : polygonalBridgeCount P ≤ 1 := by
  let E3 := EuclideanSpace ℝ (Fin 3); let μ := TauCeti.Probability.uniformSphereMeasure E3
  have hint : ∫ u : ↥(Metric.sphere (0 : E3) 1),
      (polygonalLocalMaxCount P (u : E3) : ℝ) ∂μ < 2 := by
    have hmul : 2 * Real.pi * ∫ u : ↥(Metric.sphere (0 : E3) 1),
        (polygonalLocalMaxCount P (u : E3) : ℝ) ∂μ < 2 * Real.pi * 2 := by
      rw [polygonalTotalCurvature_croftonIntegral_eq P hP]; linarith
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  by_contra hgt
  have hae : (fun _ : ↥(Metric.sphere (0 : E3) 1) ↦ (2 : ℝ)) ≤ᵐ[μ]
      fun u ↦ (polygonalLocalMaxCount P (u : E3) : ℝ) := by
    filter_upwards [ae_isGenericHeightDir_uniformSphereMeasure P hP] with u hu
    have := polygonalBridgeCount_le_of_isGeneric (Metric.ne_of_mem_sphere u.2 one_ne_zero) hu
    exact_mod_cast (by omega : 2 ≤ polygonalLocalMaxCount P (u : E3))
  have h2 : (2 : ℝ) ≤ ∫ u : ↥(Metric.sphere (0 : E3) 1),
      (polygonalLocalMaxCount P (u : E3) : ℝ) ∂μ := by
    calc (2 : ℝ) = ∫ _ : ↥(Metric.sphere (0 : E3) 1), (2 : ℝ) ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const 2) (integrable_polygonalLocalMaxCount P) hae
  linarith

private theorem bridgeCount_le_one_of_five_dep {Q : Polygon (EuclideanSpace ℝ (Fin 3)) 5}
    (hQ : Q.IsSimple ℝ) (i : Fin 5)
    (hdep : ¬ LinearIndependent ℝ ![polyEdgeVec Q i, polyEdgeVec Q (finRotate 5 i)]) :
    polygonalBridgeCount Q ≤ 1 := by
  have he0 := polyEdgeVec_ne_zero_of_hasNondegenerateEdges hQ.hasNondegenerateEdges i
  have he1 := polyEdgeVec_ne_zero_of_hasNondegenerateEdges hQ.hasNondegenerateEdges (finRotate 5 i)
  rw [LinearIndependent.pair_iff' he0] at hdep; push Not at hdep
  rcases hdep with ⟨r, hr⟩
  have hrpos : 0 < r := by
    rcases lt_trichotomy r 0 with hrneg | rfl | hrpos
    · exfalso; have hpi : polyTurningAngle Q i = Real.pi := by
        rw [polyTurningAngle_apply, InnerProductGeometry.angle_eq_pi_iff]
        exact ⟨he0, r, hrneg, hr.symm⟩
      linarith [polyTurningAngle_lt_pi_of_isSimple hQ i]
    · exact absurd (by simpa using hr.symm) he1
    · exact hrpos
  have hang0 : polyTurningAngle Q i = 0 := by
    rw [polyTurningAngle_apply, InnerProductGeometry.angle_eq_zero_iff]
    exact ⟨he0, r, hrpos, hr.symm⟩
  have hcurv : polygonalTotalCurvature Q < 4 * Real.pi := by
    rw [polygonalTotalCurvature_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hang0,
      zero_add]
    have hne : (Finset.univ.erase i : Finset (Fin 5)).Nonempty :=
      ⟨finRotate 5 i, Finset.mem_erase.mpr ⟨three_le_ne_finRotate hQ.three_le i |>.symm,
        Finset.mem_univ _⟩⟩
    have hsum := Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ polyTurningAngle_lt_pi_of_isSimple hQ j
    have hcard : (Finset.univ.erase i : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simpa [hcard, Nat.cast_ofNat] using hsum
  exact bridgeCount_le_one_of_totalCurvature_lt_four_pi hQ.hasNondegenerateEdges hcurv

private noncomputable def crossVec3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private theorem inner_crossVec3 (u v z : EuclideanSpace ℝ (Fin 3)) :
    ⟪z, crossVec3 u v⟫_ℝ = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, z] := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [crossVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial,
    Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
  ring

private theorem left_inner_crossVec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, crossVec3 u v⟫_ℝ = 0 ∧ ⟪v, crossVec3 u v⟫_ℝ = 0 := by
  constructor <;> (rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [crossVec3]; ring)

private theorem crossVec3_ne_zero {u v : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![u, v]) : crossVec3 u v ≠ 0 := by
  intro hw
  have h12 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [crossVec3] using congrArg (fun x ↦ x 0) hw
  have h20 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [crossVec3] using congrArg (fun x ↦ x 1) hw
  have h01 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [crossVec3] using congrArg (fun x ↦ x 2) hw
  have hu0 : u ≠ 0 := fun h ↦ hli.ne_zero 0 (by simp [h])
  have hli' : ∀ a : ℝ, a • u ≠ v := (LinearIndependent.pair_iff' hu0).mp hli
  have hc : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra h; push Not at h; apply hu0; ext i; fin_cases i <;> simp [h]
  rcases hc with h0 | h1 | h2
  · refine hli' (v 0 / u 0) ?_; ext i; fin_cases i <;> [simp [div_mul_cancel₀ _ h0];
      (simp; field_simp; linarith); (simp; field_simp; linarith)]
  · refine hli' (v 1 / u 1) ?_; ext i; fin_cases i <;> [(simp; field_simp; linarith);
      simp [div_mul_cancel₀ _ h1]; (simp; field_simp; linarith)]
  · refine hli' (v 2 / u 2) ?_; ext i; fin_cases i <;> [(simp; field_simp; linarith);
      (simp; field_simp; linarith); simp [div_mul_cancel₀ _ h2]]

private theorem exists_perturbed_generic_pos_pair {Q : Polygon (EuclideanSpace ℝ (Fin 3)) 5}
    (hQ : Q.HasNondegenerateEdges)
    (hli : LinearIndependent ℝ ![polyEdgeVec Q 0, polyEdgeVec Q 1]) :
    ∃ p : EuclideanSpace ℝ (Fin 3), IsGenericHeightDir Q p ∧
      0 < ⟪polyEdgeVec Q 0, p⟫_ℝ ∧ 0 < ⟪polyEdgeVec Q 1, p⟫_ℝ := by
  let e0 := polyEdgeVec Q 0; let e1 := polyEdgeVec Q 1
  let v0 : EuclideanSpace ℝ (Fin 3) := ‖e1‖ ^ 2 • e0 - ⟪e0, e1⟫_ℝ • e1
  let v1 : EuclideanSpace ℝ (Fin 3) := ‖e0‖ ^ 2 • e1 - ⟪e0, e1⟫_ℝ • e0
  have h10 : ⟪e1, v0⟫_ℝ = 0 := by
    simp only [v0, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  have h01 : ⟪e0, v1⟫_ℝ = 0 := by
    simp only [v1, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hlag : ‖crossVec3 e0 e1‖ ^ 2 + ⟪e0, e1⟫_ℝ ^ 2 = ‖e0‖ ^ 2 * ‖e1‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, crossVec3,
      Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hcs : ⟪e0, e1⟫_ℝ ^ 2 < ‖e0‖ ^ 2 * ‖e1‖ ^ 2 := by
    have hcr := sq_pos_iff.mpr (norm_ne_zero_iff.mpr (crossVec3_ne_zero hli))
    linarith
  have hv0_pos : 0 < ⟪e0, v0⟫_ℝ := by
    simp only [v0, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; linarith
  have hv1_pos : 0 < ⟪e1, v1⟫_ℝ := by
    have hcs' : ⟪e0, e1⟫_ℝ * ⟪e1, e0⟫_ℝ < ‖e0‖ ^ 2 * ‖e1‖ ^ 2 := by
      simpa [real_inner_comm e0 e1, sq] using hcs
    simp only [v1, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; linarith
  let p0 := v0 + v1
  have hp0_0 : 0 < ⟪e0, p0⟫_ℝ := by simp only [p0, inner_add_right, h01, add_zero, hv0_pos]
  have hp0_1 : 0 < ⟪e1, p0⟫_ℝ := by simp only [p0, inner_add_right, h10, zero_add, hv1_pos]
  obtain ⟨q, hq⟩ := exists_isGenericHeightDir_sphere Q hQ
  obtain ⟨δ, hδpos, hδ⟩ :=
    inner_add_smul_sign_preserve p0 (q : EuclideanSpace ℝ (Fin 3)) (polyEdgeVec Q)
  refine ⟨p0 + δ • (q : EuclideanSpace ℝ (Fin 3)), (isGenericHeightDir_iff _ _).mpr fun k ↦ ?_,
    (hδ δ hδpos le_rfl 0).2.1 hp0_0, (hδ δ hδpos le_rfl 1).2.1 hp0_1⟩
  rcases lt_trichotomy ⟪polyEdgeVec Q k, p0⟫_ℝ 0 with hk | hk | hk
  · exact (hδ δ hδpos le_rfl k).2.2 hk |>.ne
  · rw [(hδ δ hδpos le_rfl k).1 hk]
    exact mul_ne_zero hδpos.ne' ((isGenericHeightDir_iff _ _).mp hq k)
  · exact (hδ δ hδpos le_rfl k).2.1 hk |>.ne'

private theorem bridgeCount_le_one_of_five_noncoplanar
    {Q : Polygon (EuclideanSpace ℝ (Fin 3)) 5} (hQ : Q.IsSimple ℝ)
    (hli : ∀ i : Fin 5, LinearIndependent ℝ ![polyEdgeVec Q i, polyEdgeVec Q (finRotate 5 i)])
    (hnc : ¬ ∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧ ∀ i : Fin 5, ⟪polyEdgeVec Q i, w⟫_ℝ = 0) :
    polygonalBridgeCount Q ≤ 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let D : Fin 5 → ℝ := fun i ↦
    b.det ![polyEdgeVec Q i, polyEdgeVec Q (i + 1), polyEdgeVec Q (i + 2)]
  have he4 : polyEdgeVec Q 4 = -(polyEdgeVec Q 0 + polyEdgeVec Q 1 + polyEdgeVec Q 2 +
      polyEdgeVec Q 3) := by
    have hs := sum_polyEdgeVec_eq_zero Q; rw [Fin.sum_univ_five] at hs
    exact eq_neg_of_add_eq_zero_right hs
  have hsumD : ∑ i : Fin 5, D i = 0 := by
    rw [Fin.sum_univ_five]; dsimp only [D, b]
    simp only [← inner_crossVec3, PiLp.inner_apply, Fin.sum_univ_three, crossVec3,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h4c : ∀ c : Fin 3, polyEdgeVec Q 4 c = -(polyEdgeVec Q 0 c + polyEdgeVec Q 1 c +
        polyEdgeVec Q 2 c + polyEdgeVec Q 3 c) := fun c ↦ by rw [he4]; simp
    rw [show (0 + 1 : Fin 5) = 1 from rfl, show (0 + 2 : Fin 5) = 2 from rfl,
      show (1 + 1 : Fin 5) = 2 from rfl, show (1 + 2 : Fin 5) = 3 from rfl,
      show (2 + 1 : Fin 5) = 3 from rfl, show (2 + 2 : Fin 5) = 4 from rfl,
      show (3 + 1 : Fin 5) = 4 from rfl, show (3 + 2 : Fin 5) = 0 from rfl,
      show (4 + 1 : Fin 5) = 0 from rfl, show (4 + 2 : Fin 5) = 1 from rfl,
      h4c 0, h4c 1, h4c 2]
    ring
  have hgood : ∃ i : Fin 5, D i * D (i + 4) ≤ 0 := by
    by_contra hall; push Not at hall
    have hne : ∀ k : Fin 5, D k ≠ 0 := fun k hk ↦ by simpa [hk] using hall k
    have h0' := hall 0; have h4' := hall 4; have h3' := hall 3; have h2' := hall 2
    rw [show (0 + 4 : Fin 5) = 4 from rfl] at h0'; rw [show (4 + 4 : Fin 5) = 3 from rfl] at h4'
    rw [show (3 + 4 : Fin 5) = 2 from rfl] at h3'; rw [show (2 + 4 : Fin 5) = 1 from rfl] at h2'
    have hsame : ∀ i : Fin 5, 0 < D i * D 0 := by
      have h0 : 0 < D 0 * D 0 := mul_self_pos.mpr (hne 0)
      have h4 : 0 < D 4 * D 0 := by simpa [mul_comm] using h0'
      have h3 : 0 < D 3 * D 0 := by
        have := mul_pos h4' h4; have := mul_self_pos.mpr (hne 4); nlinarith
      have h2 : 0 < D 2 * D 0 := by
        have := mul_pos h3' h3; have := mul_self_pos.mpr (hne 3); nlinarith
      have h1 : 0 < D 1 * D 0 := by
        have := mul_pos h2' h2; have := mul_self_pos.mpr (hne 2); nlinarith
      intro i; fin_cases i <;> assumption
    have hmul := Finset.sum_pos (fun i _ ↦ hsame i) Finset.univ_nonempty
    rw [← Finset.sum_mul, hsumD, zero_mul] at hmul; exact lt_irrefl 0 hmul
  obtain ⟨i, hi⟩ := hgood
  suffices hrot : ∀ (P : Polygon (EuclideanSpace ℝ (Fin 3)) 5), P.IsSimple ℝ →
      (∀ k : Fin 5, LinearIndependent ℝ ![polyEdgeVec P k, polyEdgeVec P (finRotate 5 k)]) →
      (¬ ∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧ ∀ k : Fin 5, ⟪polyEdgeVec P k, w⟫_ℝ = 0) →
      b.det ![polyEdgeVec P 0, polyEdgeVec P 1, polyEdgeVec P 2] *
        b.det ![polyEdgeVec P 4, polyEdgeVec P 0, polyEdgeVec P 1] ≤ 0 →
      polygonalBridgeCount P ≤ 1 by
    obtain ⟨hbr, hsimp, hvec⟩ := rot5_props i.1 Q; rw [← hbr]
    have hi' : (⟨i.1 % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    refine hrot _ (hsimp hQ) (fun m ↦ ?_) (fun ⟨w, hw0, hw⟩ ↦ hnc ⟨w, hw0, fun m ↦ ?_⟩) ?_
    · have hm := hli (i + m); rw [finRotate_succ_apply_eq] at hm ⊢
      rw [hvec m, hvec (m + 1), hi', add_assoc] at *; exact hm
    · have := hw (m - i); rwa [hvec, hi', add_sub_cancel] at this
    · rw [hvec 0, hvec 1, hvec 2, hvec 4, hi', add_zero]
      simpa only [D, add_assoc, show (4 + 1 : Fin 5) = 0 from rfl,
        show (4 + 2 : Fin 5) = 1 from rfl, add_zero] using hi
  intro P hP hliP hncP hle0
  let w := crossVec3 (polyEdgeVec P 0) (polyEdgeVec P 1)
  have hw0 := crossVec3_ne_zero (hliP 0)
  have hw01 := left_inner_crossVec3 (polyEdgeVec P 0) (polyEdgeVec P 1)
  have hx : ⟪polyEdgeVec P 2, w⟫_ℝ = b.det ![polyEdgeVec P 0, polyEdgeVec P 1, polyEdgeVec P 2] :=
    inner_crossVec3 _ _ _
  have hz : ⟪polyEdgeVec P 4, w⟫_ℝ =
      b.det ![polyEdgeVec P 4, polyEdgeVec P 0, polyEdgeVec P 1] := by
    rw [show b.det ![polyEdgeVec P 4, polyEdgeVec P 0, polyEdgeVec P 1] =
        ⟪polyEdgeVec P 1, crossVec3 (polyEdgeVec P 4) (polyEdgeVec P 0)⟫_ℝ from
      (inner_crossVec3 _ _ _).symm]
    simp [w, PiLp.inner_apply, Fin.sum_univ_three, crossVec3]; ring
  have hxz_ne : ⟪polyEdgeVec P 2, w⟫_ℝ ≠ 0 ∨ ⟪polyEdgeVec P 4, w⟫_ℝ ≠ 0 := by
    have hsum_w : ⟪polyEdgeVec P 2, w⟫_ℝ + ⟪polyEdgeVec P 3, w⟫_ℝ + ⟪polyEdgeVec P 4, w⟫_ℝ = 0 := by
      have hs := congrArg (fun v ↦ ⟪v, w⟫_ℝ) (sum_polyEdgeVec_eq_zero P)
      rw [Fin.sum_univ_five, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
        hw01.1, hw01.2, zero_add, zero_add, inner_zero_left] at hs; exact hs
    by_contra hno; push Not at hno
    exact hncP ⟨w, hw0, fun k ↦ by
      fin_cases k <;> dsimp <;> linarith [hw01.1, hw01.2, hno.1, hno.2]⟩
  have hxz : ⟪polyEdgeVec P 2, w⟫_ℝ * ⟪polyEdgeVec P 4, w⟫_ℝ ≤ 0 := by rwa [hx, hz]
  suffices hhalf : ∀ w' : EuclideanSpace ℝ (Fin 3),
      ⟪polyEdgeVec P 0, w'⟫_ℝ = 0 → ⟪polyEdgeVec P 1, w'⟫_ℝ = 0 →
      0 ≤ ⟪polyEdgeVec P 2, w'⟫_ℝ → ⟪polyEdgeVec P 4, w'⟫_ℝ ≤ 0 →
      (⟪polyEdgeVec P 2, w'⟫_ℝ ≠ 0 ∨ ⟪polyEdgeVec P 4, w'⟫_ℝ ≠ 0) →
      polygonalBridgeCount P ≤ 1 by
    rcases lt_trichotomy ⟪polyEdgeVec P 2, w⟫_ℝ 0 with hxneg | hx0 | hxpos
    · refine hhalf (-w) (by rw [inner_neg_right, hw01.1, neg_zero])
        (by rw [inner_neg_right, hw01.2, neg_zero]) (by rw [inner_neg_right]; linarith) ?_
        (Or.inl (by rw [inner_neg_right, neg_ne_zero]; exact hxneg.ne))
      rw [inner_neg_right, neg_nonpos]; exact nonneg_of_mul_nonpos_right hxz hxneg
    · have hzne := hxz_ne.resolve_left (not_not.mpr hx0)
      rcases lt_or_gt_of_ne hzne with hzlt | hzgt
      · exact hhalf w hw01.1 hw01.2 hx0.ge hzlt.le (Or.inr hzne)
      · exact hhalf (-w) (by rw [inner_neg_right, hw01.1, neg_zero])
          (by rw [inner_neg_right, hw01.2, neg_zero]) (by rw [inner_neg_right, hx0, neg_zero])
          (by rw [inner_neg_right]; linarith)
          (Or.inr (by rw [inner_neg_right, neg_ne_zero]; exact hzne))
    · exact hhalf w hw01.1 hw01.2 hxpos.le (nonpos_of_mul_nonpos_right hxz hxpos) hxz_ne
  intro w' hw'00 hw'01 hxge hzle hne'
  have hsum_w' :
      ⟪polyEdgeVec P 2, w'⟫_ℝ + ⟪polyEdgeVec P 3, w'⟫_ℝ + ⟪polyEdgeVec P 4, w'⟫_ℝ = 0 := by
    have hs := congrArg (fun v ↦ ⟪v, w'⟫_ℝ) (sum_polyEdgeVec_eq_zero P)
    rw [Fin.sum_univ_five, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      hw'00, hw'01, zero_add, zero_add, inner_zero_left] at hs; exact hs
  obtain ⟨p, hp, hp0, hp1⟩ := exists_perturbed_generic_pos_pair hP.hasNondegenerateEdges (hliP 0)
  have hcheck : ∀ {z : EuclideanSpace ℝ (Fin 3)} {b : Fin 5 → Bool},
      (Finset.univ.filter fun k : Fin 5 ↦ b k = true ∧ b (k + 1) = false).card = 1 →
      (∀ k : Fin 5, decide (0 < if ⟪polyEdgeVec P k, z⟫_ℝ = 0
        then ⟪polyEdgeVec P k, p⟫_ℝ else ⟪polyEdgeVec P k, z⟫_ℝ) = b k) →
      polygonalBridgeCount P ≤ 1 := fun hc hdec ↦ localMaxCount_five_eq_one_of_signs hp _ hdec hc
  have hdec_pos : ∀ {e z : EuclideanSpace ℝ (Fin 3)}, 0 < ⟪e, z⟫_ℝ →
      decide (0 < if ⟪e, z⟫_ℝ = 0 then ⟪e, p⟫_ℝ else ⟪e, z⟫_ℝ) = true := fun {e z} h ↦ by
    rw [ite_eq_right_iff.mpr fun hz ↦ absurd hz h.ne', decide_eq_true_eq]; exact h
  have hdec_neg : ∀ {e z : EuclideanSpace ℝ (Fin 3)}, ⟪e, z⟫_ℝ < 0 →
      decide (0 < if ⟪e, z⟫_ℝ = 0 then ⟪e, p⟫_ℝ else ⟪e, z⟫_ℝ) = false := fun {e z} h ↦ by
    rw [ite_eq_right_iff.mpr fun hz ↦ absurd hz h.ne, decide_eq_false_iff_not]; exact h.not_gt
  have hdec_zpos : ∀ {e z : EuclideanSpace ℝ (Fin 3)}, ⟪e, z⟫_ℝ = 0 → 0 < ⟪e, p⟫_ℝ →
      decide (0 < if ⟪e, z⟫_ℝ = 0 then ⟪e, p⟫_ℝ else ⟪e, z⟫_ℝ) = true := fun {e z} hz hp' ↦ by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, decide_eq_true_eq]; exact hp'
  have hdec_zneg : ∀ {e z : EuclideanSpace ℝ (Fin 3)}, ⟪e, z⟫_ℝ = 0 → ⟪e, p⟫_ℝ < 0 →
      decide (0 < if ⟪e, z⟫_ℝ = 0 then ⟪e, p⟫_ℝ else ⟪e, z⟫_ℝ) = false := fun {e z} hz hp' ↦ by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, decide_eq_false_iff_not]; exact hp'.not_gt
  rcases eq_or_lt_of_le hxge with hx0 | hxgt
  · have hzlt : ⟪polyEdgeVec P 4, w'⟫_ℝ < 0 :=
      lt_of_le_of_ne hzle (hne'.resolve_left (not_not.mpr hx0.symm))
    have hygt : 0 < ⟪polyEdgeVec P 3, w'⟫_ℝ := by linarith
    rcases lt_or_gt_of_ne ((isGenericHeightDir_iff _ _).mp hp 2) with hp2 | hp2
    · refine hcheck (z := -w') (b := ![true, true, false, false, true]) (by decide) fun k ↦ ?_
      fin_cases k <;> dsimp
      · exact hdec_zpos (by rw [inner_neg_right, hw'00, neg_zero]) hp0
      · exact hdec_zpos (by rw [inner_neg_right, hw'01, neg_zero]) hp1
      · exact hdec_zneg (by rw [inner_neg_right, ← hx0, neg_zero]) hp2
      · exact hdec_neg (by rw [inner_neg_right]; exact neg_lt_zero.mpr hygt)
      · exact hdec_pos (by rw [inner_neg_right]; exact neg_pos.mpr hzlt)
    · refine hcheck (z := w') (b := ![true, true, true, true, false]) (by decide) fun k ↦ ?_
      fin_cases k <;> dsimp
      · exact hdec_zpos hw'00 hp0
      · exact hdec_zpos hw'01 hp1
      · exact hdec_zpos hx0.symm hp2
      · exact hdec_pos hygt
      · exact hdec_neg hzlt
  · rcases eq_or_lt_of_le hzle with hz0 | hzlt
    · have hylt : ⟪polyEdgeVec P 3, w'⟫_ℝ < 0 := by linarith
      rcases lt_or_gt_of_ne ((isGenericHeightDir_iff _ _).mp hp 4) with hp4 | hp4
      · refine hcheck (z := w') (b := ![true, true, true, false, false]) (by decide) fun k ↦ ?_
        fin_cases k <;> dsimp
        · exact hdec_zpos hw'00 hp0
        · exact hdec_zpos hw'01 hp1
        · exact hdec_pos hxgt
        · exact hdec_neg hylt
        · exact hdec_zneg hz0 hp4
      · refine hcheck (z := -w') (b := ![true, true, false, true, true]) (by decide) fun k ↦ ?_
        fin_cases k <;> dsimp
        · exact hdec_zpos (by rw [inner_neg_right, hw'00, neg_zero]) hp0
        · exact hdec_zpos (by rw [inner_neg_right, hw'01, neg_zero]) hp1
        · exact hdec_neg (by rw [inner_neg_right]; exact neg_lt_zero.mpr hxgt)
        · exact hdec_pos (by rw [inner_neg_right]; exact neg_pos.mpr hylt)
        · exact hdec_zpos (by rw [inner_neg_right, hz0, neg_zero]) hp4
    · rcases lt_trichotomy ⟪polyEdgeVec P 3, w'⟫_ℝ 0 with hylt | hy0 | hygt
      · refine hcheck (z := w') (b := ![true, true, true, false, false]) (by decide) fun k ↦ ?_
        fin_cases k <;> dsimp
        · exact hdec_zpos hw'00 hp0
        · exact hdec_zpos hw'01 hp1
        · exact hdec_pos hxgt
        · exact hdec_neg hylt
        · exact hdec_neg hzlt
      · rcases lt_or_gt_of_ne ((isGenericHeightDir_iff _ _).mp hp 3) with hp3 | hp3
        · refine hcheck (z := w') (b := ![true, true, true, false, false]) (by decide) fun k ↦ ?_
          fin_cases k <;> dsimp
          · exact hdec_zpos hw'00 hp0
          · exact hdec_zpos hw'01 hp1
          · exact hdec_pos hxgt
          · exact hdec_zneg hy0 hp3
          · exact hdec_neg hzlt
        · refine hcheck (z := w') (b := ![true, true, true, true, false]) (by decide) fun k ↦ ?_
          fin_cases k <;> dsimp
          · exact hdec_zpos hw'00 hp0
          · exact hdec_zpos hw'01 hp1
          · exact hdec_pos hxgt
          · exact hdec_zpos hy0 hp3
          · exact hdec_neg hzlt
      · refine hcheck (z := w') (b := ![true, true, true, true, false]) (by decide) fun k ↦ ?_
        fin_cases k <;> dsimp
        · exact hdec_zpos hw'00 hp0
        · exact hdec_zpos hw'01 hp1
        · exact hdec_pos hxgt
        · exact hdec_pos hygt
        · exact hdec_neg hzlt

private noncomputable def det2 (u v : EuclideanSpace ℝ (Fin 3)) : ℝ := u 0 * v 1 - u 1 * v 0

private noncomputable def perp2 (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-u 1, u 0, 0]

private theorem inner_perp2 {u v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    ⟪v, perp2 u⟫_ℝ = det2 u v := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [perp2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hv,
    RCLike.inner_apply, conj_trivial, det2]; ring

private theorem det2_eq_zero_iff_smul {u v : EuclideanSpace ℝ (Fin 3)} (hu : u 2 = 0) (hv : v 2 = 0)
    (hu0 : u ≠ 0) : det2 u v = 0 → ∃ r : ℝ, v = r • u := by
  intro h
  have hc : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hu0; ext k; fin_cases k <;> simp [h0, hu]
  rcases hc with h0 | h1
  · refine ⟨v 0 / u 0, ?_⟩; ext k; fin_cases k <;> [simp [div_mul_cancel₀ _ h0];
      (simp; field_simp [h0]; linarith [show u 0 * v 1 - u 1 * v 0 = 0 from h]); simp [hu, hv]]
  · refine ⟨v 1 / u 1, ?_⟩; ext k; fin_cases k <;>
      [(simp; field_simp [h1]; linarith [show u 0 * v 1 - u 1 * v 0 = 0 from h]);
        simp [div_mul_cancel₀ _ h1]; simp [hu, hv]]

private theorem five_perp_tilt_count {P : Polygon (EuclideanSpace ℝ (Fin 3)) 5}
    (hP : P.HasNondegenerateEdges) (hPz : ∀ k : Fin 5, polyEdgeVec P k 2 = 0)
    (hall2 : ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → IsGenericHeightDir P u →
      2 ≤ polygonalLocalMaxCount P u)
    (i : Fin 5) (s0 b2 : Bool)
    (hdet1 : ⟪polyEdgeVec P (i + 1), perp2 (polyEdgeVec P i)⟫_ℝ ≠ 0)
    (hdet3 : ⟪polyEdgeVec P (i + 3), perp2 (polyEdgeVec P i)⟫_ℝ ≠ 0)
    (hdet4 : ⟪polyEdgeVec P (i + 4), perp2 (polyEdgeVec P i)⟫_ℝ ≠ 0)
    (h2 : (⟪polyEdgeVec P (i + 2), perp2 (polyEdgeVec P i)⟫_ℝ ≠ 0 ∧
        b2 = decide (0 < ⟪polyEdgeVec P (i + 2), perp2 (polyEdgeVec P i)⟫_ℝ)) ∨
      (⟪polyEdgeVec P (i + 2), perp2 (polyEdgeVec P i)⟫_ℝ = 0 ∧
        ∃ r : ℝ, r ≠ 0 ∧ polyEdgeVec P (i + 2) = r • polyEdgeVec P i ∧
          b2 = if 0 < r then s0 else !s0)) :
    let w := perp2 (polyEdgeVec P i)
    let b1 := decide (0 < ⟪polyEdgeVec P (i + 1), w⟫_ℝ)
    let b3 := decide (0 < ⟪polyEdgeVec P (i + 3), w⟫_ℝ)
    let b4 := decide (0 < ⟪polyEdgeVec P (i + 4), w⟫_ℝ)
    2 ≤ (if s0 && !b1 then 1 else 0) + (if b1 && !b2 then 1 else 0) +
      (if b2 && !b3 then 1 else 0) + (if b3 && !b4 then 1 else 0) +
      (if b4 && !s0 then 1 else 0) := by
  let w := perp2 (polyEdgeVec P i); let e0 := polyEdgeVec P i
  have he00 : 0 < ⟪e0, e0⟫_ℝ :=
    real_inner_self_pos.mpr (polyEdgeVec_ne_zero_of_hasNondegenerateEdges hP i)
  have hwi : ⟪e0, w⟫_ℝ = 0 := by rw [inner_perp2 (hPz i), det2]; ring
  let σ : ℝ := if s0 then 1 else -1
  have hσ0 : σ ≠ 0 := by cases s0 <;> simp [σ]
  obtain ⟨ε, hεpos, hε⟩ := inner_add_smul_sign_preserve w (σ • e0) (polyEdgeVec P)
  let u := w + ε • (σ • e0)
  have hui : ⟪e0, u⟫_ℝ = ε * σ * ⟪e0, e0⟫_ℝ := by
    rw [(hε ε hεpos le_rfl i).1 hwi, inner_smul_right]; ring
  have hkeep : ∀ k : Fin 5, ⟪polyEdgeVec P k, w⟫_ℝ ≠ 0 →
      (0 < ⟪polyEdgeVec P k, u⟫_ℝ ↔ 0 < ⟪polyEdgeVec P k, w⟫_ℝ) := fun k hk ↦ by
    rcases lt_or_gt_of_ne hk with hn | hp
    · exact iff_of_false ((hε ε hεpos le_rfl k).2.2 hn).not_gt hn.not_gt
    · exact iff_of_true ((hε ε hεpos le_rfl k).2.1 hp) hp
  have hu_ne : ∀ k : Fin 5, ⟪polyEdgeVec P k, w⟫_ℝ ≠ 0 → ⟪polyEdgeVec P k, u⟫_ℝ ≠ 0 := fun k hk ↦ by
    rcases lt_or_gt_of_ne hk with hn | hp
    exacts [(hε ε hεpos le_rfl k).2.2 hn |>.ne, (hε ε hεpos le_rfl k).2.1 hp |>.ne']
  have h2ne : ⟪polyEdgeVec P (i + 2), u⟫_ℝ ≠ 0 := by
    rcases h2 with ⟨h2w, _⟩ | ⟨h2w, r, hr0, hr, _⟩
    · exact hu_ne _ h2w
    · rw [(hε ε hεpos le_rfl (i + 2)).1 h2w, hr, real_inner_smul_left, real_inner_smul_right]
      exact mul_ne_zero hεpos.ne' (mul_ne_zero hr0 (mul_ne_zero hσ0 he00.ne'))
  have hgen : IsGenericHeightDir P u := (isGenericHeightDir_iff _ _).mpr fun k ↦ by
    obtain ⟨d, rfl⟩ : ∃ d : Fin 5, k = i + d := ⟨k - i, by abel⟩
    fin_cases d
    · dsimp; rw [add_zero, hui]; exact mul_ne_zero (mul_ne_zero hεpos.ne' hσ0) he00.ne'
    · exact hu_ne _ hdet1
    · exact h2ne
    · exact hu_ne _ hdet3
    · exact hu_ne _ hdet4
  have hu0 : u ≠ 0 := fun hu0 ↦ by
    have := (isGenericHeightDir_iff _ _).mp hgen i; simp [hu0] at this
  have hcnt2 := hall2 u hu0 hgen
  rw [localMaxCount_five_eq_boolCard hgen i, Finset.card_filter, Fin.sum_univ_five] at hcnt2
  have hd0 : decide (0 < ⟪polyEdgeVec P (i + 0), u⟫_ℝ) = s0 := by
    rw [add_zero, hui]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    cases hs0 : s0 <;> simp only [σ, hs0, Bool.false_eq_true, ↓reduceIte, iff_true, iff_false]
    · exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hεpos (by norm_num)) he00).not_gt
    · exact mul_pos (mul_pos hεpos one_pos) he00
  have hd1 :
      decide (0 < ⟪polyEdgeVec P (i + 1), u⟫_ℝ) = decide (0 < ⟪polyEdgeVec P (i + 1), w⟫_ℝ) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hkeep (i + 1) hdet1)
  have hd3 :
      decide (0 < ⟪polyEdgeVec P (i + 3), u⟫_ℝ) = decide (0 < ⟪polyEdgeVec P (i + 3), w⟫_ℝ) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hkeep (i + 3) hdet3)
  have hd4 :
      decide (0 < ⟪polyEdgeVec P (i + 4), u⟫_ℝ) = decide (0 < ⟪polyEdgeVec P (i + 4), w⟫_ℝ) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hkeep (i + 4) hdet4)
  have hd2 : decide (0 < ⟪polyEdgeVec P (i + 2), u⟫_ℝ) = b2 := by
    rcases h2 with ⟨h2w, rfl⟩ | ⟨h2w, r, hr0, hr, rfl⟩
    · exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hkeep (i + 2) h2w)
    · have hu2 : ⟪polyEdgeVec P (i + 2), u⟫_ℝ = ε * σ * r * ⟪e0, e0⟫_ℝ := by
        rw [(hε ε hεpos le_rfl (i + 2)).1 h2w, hr, real_inner_smul_left,
          real_inner_smul_right]; ring
      rw [hu2]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      by_cases hrp : 0 < r <;> cases hs0 : s0 <;> simp only [σ, hrp, hs0, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Bool.not_true, iff_true, iff_false]
      · have hpos : 0 < ε * r * ⟪e0, e0⟫_ℝ := mul_pos (mul_pos hεpos hrp) he00
        linarith
      · exact mul_pos (mul_pos (mul_pos hεpos one_pos) hrp) he00
      · have hrn : r < 0 := lt_of_le_of_ne (not_lt.mp hrp) hr0
        exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hεpos (by norm_num)) hrn) he00
      · have hrn : r < 0 := lt_of_le_of_ne (not_lt.mp hrp) hr0
        exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hεpos one_pos) hrn)
          he00).not_gt
  have hd5 : decide (0 < ⟪polyEdgeVec P (i + (4 + 1)), u⟫_ℝ) = s0 := by
    rw [show (4 + 1 : Fin 5) = 0 from rfl]; exact hd0
  rw [show (0 + 1 : Fin 5) = 1 from rfl, show (1 + 1 : Fin 5) = 2 from rfl,
    show (2 + 1 : Fin 5) = 3 from rfl, show (3 + 1 : Fin 5) = 4 from rfl] at hcnt2
  rw [hd0, hd1, hd2, hd3, hd4, hd5] at hcnt2
  simpa only [Bool.and_eq_true, Bool.not_eq_true'] using hcnt2

private theorem det2_cramer (u v w : EuclideanSpace ℝ (Fin 3))
    (hu : u 2 = 0) (hv : v 2 = 0) (hw : w 2 = 0) :
    det2 u v • w = det2 w v • u + det2 u w • v := by
  ext c; fin_cases c <;> simp [det2, hu, hv, hw] <;> ring

private theorem bridgeCount_le_one_of_five_coplanar
    {Q : Polygon (EuclideanSpace ℝ (Fin 3)) 5} (hQ : Q.IsSimple ℝ)
    (hli : ∀ i : Fin 5, LinearIndependent ℝ ![polyEdgeVec Q i, polyEdgeVec Q (finRotate 5 i)])
    {w₀ : EuclideanSpace ℝ (Fin 3)} (hw₀ : w₀ ≠ 0)
    (hco : ∀ i : Fin 5, ⟪polyEdgeVec Q i, w₀⟫_ℝ = 0) :
    polygonalBridgeCount Q ≤ 1 := by
  let w₁ : EuclideanSpace ℝ (Fin 3) := ‖w₀‖⁻¹ • w₀
  have hw₁ : w₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  let ez : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hez : ez ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [ez, Fin.sum_univ_three]
  obtain ⟨e, he⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) hw₁ hez
  let P := Q.map e; rw [← polygonalBridgeCount_map_linearIsometryEquiv e Q, show Q.map e =
    P from rfl]
  have hPsimple : P.IsSimple ℝ := by
    have hmap : Q.map (⇑e.toLinearMap.toAffineMap) = P := rfl
    rw [← hmap]; exact hQ.map (f := e.toLinearMap.toAffineMap) e.injective
  have he_vec : ∀ i : Fin 5, polyEdgeVec P i = e (polyEdgeVec Q i) := fun i ↦ by
    dsimp only [P]
    rw [polyEdgeVec_apply, polyEdgeVec_apply, Polygon.map_apply, Polygon.map_apply, map_sub]
  have hPli :
      ∀ i : Fin 5, LinearIndependent ℝ ![polyEdgeVec P i, polyEdgeVec P (finRotate 5 i)] := by
    intro i
    have hi : ![polyEdgeVec P i, polyEdgeVec P (finRotate 5 i)] =
        e ∘ ![polyEdgeVec Q i, polyEdgeVec Q (finRotate 5 i)] := by
      funext k; fin_cases k
      · exact he_vec i
      · exact he_vec (finRotate 5 i)
    rw [hi]; exact (hli i).map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hPz : ∀ i : Fin 5, polyEdgeVec P i 2 = 0 := fun i ↦ by
    have h2 : polyEdgeVec P i 2 = ⟪polyEdgeVec P i, ez⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [ez]
    rw [h2, ← he, he_vec i, e.inner_map_map, real_inner_smul_right, hco i, mul_zero]
  by_contra hgt
  have hall2 : ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → IsGenericHeightDir P u →
      2 ≤ polygonalLocalMaxCount P u := fun u hu0 hu ↦ by
    have := polygonalBridgeCount_le_of_isGeneric hu0 hu; omega
  have hev := polyEdgeVec_ne_zero_of_hasNondegenerateEdges hPsimple.hasNondegenerateEdges
  have hno_par : ∀ i : Fin 5, det2 (polyEdgeVec P i) (polyEdgeVec P (i + 2)) ≠ 0 := by
    intro i hdet
    obtain ⟨r, hr⟩ := det2_eq_zero_iff_smul (hPz i) (hPz (i + 2)) (hev i) hdet
    have hr0 : r ≠ 0 := by rintro rfl; exact hev (i + 2) (by simpa using hr)
    let w := perp2 (polyEdgeVec P i)
    have hwi : ⟪polyEdgeVec P i, w⟫_ℝ = 0 := by rw [inner_perp2 (hPz i), det2]; ring
    have hw2 : ⟪polyEdgeVec P (i + 2), w⟫_ℝ = 0 := by rw [hr, inner_smul_left, hwi, mul_zero]
    have hne_adj : ∀ k ∈ ({i + 1, i + 3, i + 4} : Finset (Fin 5)),
        ⟪polyEdgeVec P k, w⟫_ℝ ≠ 0 := by
      intro k hk hkw; rw [inner_perp2 (hPz k)] at hkw
      obtain ⟨s, hs⟩ := det2_eq_zero_iff_smul (hPz i) (hPz k) (hev i) hkw
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (LinearIndependent.pair_iff' (hev i)).mp
          (by simpa [finRotate_succ_apply_eq] using hPli i) s hs.symm
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · have : LinearIndependent ℝ ![polyEdgeVec P (i + 2), polyEdgeVec P (i + 3)] := by
            simpa [finRotate_succ_apply_eq, add_assoc] using hPli (i + 2)
          exact ((LinearIndependent.pair_iff' (hev (i + 2))).mp this) (s / r)
            (by rw [hr, smul_smul, div_mul_cancel₀ _ hr0, hs])
        · rw [Finset.mem_singleton] at hk; subst hk
          have hli4 := hPli (i + 4)
          rw [finRotate_succ_apply_eq, add_assoc, show (4 + 1 : Fin 5) = 0 from rfl,
            add_zero] at hli4
          have hs0 : s ≠ 0 := by rintro rfl; exact hev (i + 4) (by simpa using hs)
          exact ((LinearIndependent.pair_iff' (hev (i + 4))).mp hli4) s⁻¹
            (by rw [hs, smul_smul, inv_mul_cancel₀ hs0, one_smul])
    have hw1 := hne_adj (i + 1) (by simp); have hw3 := hne_adj (i + 3) (by simp)
    have hw4 := hne_adj (i + 4) (by simp)
    have hsum_w : ⟪polyEdgeVec P (i + 1), w⟫_ℝ + ⟪polyEdgeVec P (i + 3), w⟫_ℝ +
        ⟪polyEdgeVec P (i + 4), w⟫_ℝ = 0 := by
      have hs := congrArg (fun v ↦ ⟪v, w⟫_ℝ) (sum_polyEdgeVec_eq_zero P)
      have hequiv := Fintype.sum_equiv (Equiv.addLeft i) (fun k ↦ ⟪polyEdgeVec P (i + k), w⟫_ℝ)
        (fun k ↦ ⟪polyEdgeVec P k, w⟫_ℝ) fun _ ↦ rfl
      rw [sum_inner, inner_zero_left, ← hequiv, Fin.sum_univ_five] at hs
      simp only [add_zero, hwi, zero_add, hw2] at hs; linarith
    have hcT := five_perp_tilt_count hPsimple.hasNondegenerateEdges hPz hall2 i true
      (if 0 < r then true else false) hw1 hw3 hw4 (Or.inr ⟨hw2, r, hr0, hr, rfl⟩)
    have hcF := five_perp_tilt_count hPsimple.hasNondegenerateEdges hPz hall2 i false
      (if 0 < r then false else true) hw1 hw3 hw4 (Or.inr ⟨hw2, r, hr0, hr, rfl⟩)
    have hbool : ∀ (b1 b3 b4 : Bool) (hrp : Bool), ¬ (b1 = true ∧ b3 = true ∧ b4 = true) →
        ¬ (b1 = false ∧ b3 = false ∧ b4 = false) →
        (let b2T := if hrp then true else false
         let b2F := if hrp then false else true
         2 ≤ (if true && !b1 then 1 else 0) + (if b1 && !b2T then 1 else 0) +
           (if b2T && !b3 then 1 else 0) + (if b3 && !b4 then 1 else 0) +
           (if b4 && !true then 1 else 0) ∧
         2 ≤ (if false && !b1 then 1 else 0) + (if b1 && !b2F then 1 else 0) +
           (if b2F && !b3 then 1 else 0) + (if b3 && !b4 then 1 else 0) +
           (if b4 && !false then 1 else 0)) → False := by decide
    refine hbool (decide (0 < ⟪polyEdgeVec P (i + 1), w⟫_ℝ))
      (decide (0 < ⟪polyEdgeVec P (i + 3), w⟫_ℝ))
      (decide (0 < ⟪polyEdgeVec P (i + 4), w⟫_ℝ)) (decide (0 < r))
      (by rintro ⟨h1, h3, h4⟩; simp only [decide_eq_true_eq] at h1 h3 h4; linarith)
      (by rintro ⟨h1, h3, h4⟩; simp only [decide_eq_false_iff_not, not_lt] at h1 h3 h4
          linarith [lt_of_le_of_ne h1 hw1, lt_of_le_of_ne h3 hw3, lt_of_le_of_ne h4 hw4]) ?_
    by_cases hrp : 0 < r <;> simpa [w, hrp] using And.intro hcT hcF
  have h5 : ∀ x : Fin 5, (x + 4) + 1 = x := by decide
  have h32 : ∀ x : Fin 5, (x + 3) + 2 = x := by decide
  have halt : ∀ i : Fin 5,
      (0 < det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1)) ∧
       det2 (polyEdgeVec P i) (polyEdgeVec P (i + 2)) < 0 ∧
       0 < det2 (polyEdgeVec P i) (polyEdgeVec P (i + 3)) ∧
       det2 (polyEdgeVec P i) (polyEdgeVec P (i + 4)) < 0) ∨
      (det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1)) < 0 ∧
       0 < det2 (polyEdgeVec P i) (polyEdgeVec P (i + 2)) ∧
       det2 (polyEdgeVec P i) (polyEdgeVec P (i + 3)) < 0 ∧
       0 < det2 (polyEdgeVec P i) (polyEdgeVec P (i + 4))) := fun i ↦ by
    have hdet1 : det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1)) ≠ 0 := fun h ↦ by
      obtain ⟨r, hr⟩ := det2_eq_zero_iff_smul (hPz i) (hPz (i + 1)) (hev i) h
      exact (LinearIndependent.pair_iff' (hev i)).mp
        (by simpa [finRotate_succ_apply_eq] using hPli i) r hr.symm
    have hdet2 := hno_par i
    have hdet3 : det2 (polyEdgeVec P i) (polyEdgeVec P (i + 3)) ≠ 0 := fun h ↦ by
      obtain ⟨r, hr⟩ := det2_eq_zero_iff_smul (hPz i) (hPz (i + 3)) (hev i) h
      exact hno_par (i + 3) (by rw [h32 i, hr, det2]; simp; ring)
    have hdet4 : det2 (polyEdgeVec P i) (polyEdgeVec P (i + 4)) ≠ 0 := fun h ↦ by
      obtain ⟨r, hr⟩ := det2_eq_zero_iff_smul (hPz i) (hPz (i + 4)) (hev i) h
      have hr0 : r ≠ 0 := by rintro rfl; exact hev (i + 4) (by simpa using hr)
      have hli4 := hPli (i + 4)
      rw [finRotate_succ_apply_eq, add_assoc, show (4 + 1 : Fin 5) = 0 from rfl, add_zero] at hli4
      exact ((LinearIndependent.pair_iff' (hev (i + 4))).mp hli4) r⁻¹
        (by rw [hr, smul_smul, inv_mul_cancel₀ hr0, one_smul])
    have hw_eq : ∀ k, ⟪polyEdgeVec P k, perp2 (polyEdgeVec P i)⟫_ℝ =
        det2 (polyEdgeVec P i) (polyEdgeVec P k) := fun k ↦ inner_perp2 (hPz k)
    have hcT := five_perp_tilt_count hPsimple.hasNondegenerateEdges hPz hall2 i true
      (decide (0 < det2 (polyEdgeVec P i) (polyEdgeVec P (i + 2))))
      (hw_eq _ ▸ hdet1) (hw_eq _ ▸ hdet3) (hw_eq _ ▸ hdet4)
      (Or.inl ⟨hw_eq _ ▸ hdet2, by rw [hw_eq]⟩)
    have hcF := five_perp_tilt_count hPsimple.hasNondegenerateEdges hPz hall2 i false
      (decide (0 < det2 (polyEdgeVec P i) (polyEdgeVec P (i + 2))))
      (hw_eq _ ▸ hdet1) (hw_eq _ ▸ hdet3) (hw_eq _ ▸ hdet4)
      (Or.inl ⟨hw_eq _ ▸ hdet2, by rw [hw_eq]⟩)
    simp only [hw_eq] at hcT hcF
    have hbool : ∀ b1 b2 b3 b4 : Bool,
        (2 ≤ (if true && !b1 then 1 else 0) + (if b1 && !b2 then 1 else 0) +
           (if b2 && !b3 then 1 else 0) + (if b3 && !b4 then 1 else 0) +
           (if b4 && !true then 1 else 0) ∧
         2 ≤ (if false && !b1 then 1 else 0) + (if b1 && !b2 then 1 else 0) +
           (if b2 && !b3 then 1 else 0) + (if b3 && !b4 then 1 else 0) +
           (if b4 && !false then 1 else 0)) →
        (b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = false) ∨
        (b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true) := by decide
    rcases hbool _ _ _ _ ⟨hcT, hcF⟩ with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at h1 h2 h3 h4
      exact ⟨h1, lt_of_le_of_ne h2 hdet2, h3, lt_of_le_of_ne h4 hdet4⟩
    · right; simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at h1 h2 h3 h4
      exact ⟨lt_of_le_of_ne h1 hdet1, h2, lt_of_le_of_ne h3 hdet3, h4⟩
  let σ : ℝ := if 0 < det2 (polyEdgeVec P 0) (polyEdgeVec P 1) then 1 else -1
  have hσsq : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hsame : ∀ i : Fin 5, 0 < σ * det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1)) := by
    have hadj : ∀ i : Fin 5, 0 < (σ * det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1))) *
        (σ * det2 (polyEdgeVec P (i + 4)) (polyEdgeVec P ((i + 4) + 1))) := fun i ↦ by
      have hswap : det2 (polyEdgeVec P (i + 4)) (polyEdgeVec P ((i + 4) + 1)) =
          -det2 (polyEdgeVec P i) (polyEdgeVec P (i + 4)) := by
        rw [h5 i, det2, det2]; ring
      have heq : (σ * det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1))) *
          (σ * det2 (polyEdgeVec P (i + 4)) (polyEdgeVec P ((i + 4) + 1))) =
          -(det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1)) *
            det2 (polyEdgeVec P i) (polyEdgeVec P (i + 4))) := by
        rw [hswap]
        calc (σ * det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1))) *
              (σ * -det2 (polyEdgeVec P i) (polyEdgeVec P (i + 4)))
            = -((σ * σ) * (det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1)) *
                det2 (polyEdgeVec P i) (polyEdgeVec P (i + 4)))) := by ring
          _ = _ := by rw [hσsq, one_mul]
      rw [heq]; rcases halt i with ⟨h1, _, _, h4⟩ | ⟨h1, _, _, h4⟩ <;> nlinarith
    have h0 : 0 < σ * det2 (polyEdgeVec P 0) (polyEdgeVec P 1) := by
      dsimp only [σ]
      have h01 : (0 + 1 : Fin 5) = 1 := rfl
      rcases halt 0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h01] at h1 <;> split_ifs <;> linarith
    have h4 : 0 < σ * det2 (polyEdgeVec P 4) (polyEdgeVec P 0) := by
      have h04 := hadj 0
      rw [show (0 + 1 : Fin 5) = 1 from rfl, show (0 + 4 : Fin 5) = 4 from rfl,
        show (4 + 1 : Fin 5) = 0 from rfl] at h04
      exact pos_of_mul_pos_right h04 h0.le
    have h3 : 0 < σ * det2 (polyEdgeVec P 3) (polyEdgeVec P 4) := by
      have h43 := hadj 4
      rw [show (4 + 1 : Fin 5) = 0 from rfl, show (4 + 4 : Fin 5) = 3 from rfl,
        show (3 + 1 : Fin 5) = 4 from rfl] at h43
      exact pos_of_mul_pos_right h43 h4.le
    have h2 : 0 < σ * det2 (polyEdgeVec P 2) (polyEdgeVec P 3) := by
      have h32' := hadj 3
      rw [show (3 + 1 : Fin 5) = 4 from rfl, show (3 + 4 : Fin 5) = 2 from rfl,
        show (2 + 1 : Fin 5) = 3 from rfl] at h32'
      exact pos_of_mul_pos_right h32' h3.le
    have h1 : 0 < σ * det2 (polyEdgeVec P 1) (polyEdgeVec P 2) := by
      have h21 := hadj 2
      rw [show (2 + 1 : Fin 5) = 3 from rfl, show (2 + 4 : Fin 5) = 1 from rfl,
        show (1 + 1 : Fin 5) = 2 from rfl] at h21
      exact pos_of_mul_pos_right h21 h2.le
    intro i; fin_cases i <;> assumption
  let a : Fin 5 → ℝ := fun i ↦ σ * det2 (polyEdgeVec P i) (polyEdgeVec P (i + 1))
  let b : Fin 5 → ℝ := fun i ↦ -σ * det2 (polyEdgeVec P i) (polyEdgeVec P (i + 2))
  have ha_pos := hsame
  have hb_pos : ∀ i : Fin 5, 0 < b i := fun i ↦ by
    have hai := ha_pos i; rcases halt i with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · have := pos_of_mul_pos_left hai h1.le; dsimp only [b]; nlinarith
    · have := neg_of_mul_pos_left hai h1.le; dsimp only [b]; nlinarith
  have hplucker : ∀ k : Fin 5,
      b k * b (k + 1) = a k * a (k + 2) + b (k + 3) * a (k + 1) := fun k ↦ by
    have hident : det2 (polyEdgeVec P k) (polyEdgeVec P (k + 1)) *
          det2 (polyEdgeVec P (k + 2)) (polyEdgeVec P (k + 3)) -
        det2 (polyEdgeVec P k) (polyEdgeVec P (k + 2)) *
          det2 (polyEdgeVec P (k + 1)) (polyEdgeVec P (k + 3)) +
        det2 (polyEdgeVec P k) (polyEdgeVec P (k + 3)) *
          det2 (polyEdgeVec P (k + 1)) (polyEdgeVec P (k + 2)) = 0 := by simp only [det2]; ring
    have h3k' : det2 (polyEdgeVec P (k + 3)) (polyEdgeVec P ((k + 3) + 2)) =
        -det2 (polyEdgeVec P k) (polyEdgeVec P (k + 3)) := by
      rw [h32 k, det2, det2]; ring
    dsimp only [a, b]
    rw [show (k + 1) + 2 = k + 3 by abel, show (k + 2) + 1 = k + 3 by abel,
      show (k + 1) + 1 = k + 2 by abel, h3k']; nlinarith [hident, hσsq]
  obtain ⟨k0, _, hk0⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let k := k0 - 1
  have hk_min : ∀ j : Fin 5, a (k + 1) ≤ a j := fun j ↦ by
    simpa [k, sub_add_cancel] using hk0 j (Finset.mem_univ j)
  have hgt_mul : a k * a (k + 2) < b k * b (k + 1) := by
    have := hplucker k; have := mul_pos (hb_pos (k + 3)) (ha_pos (k + 1)); linarith
  have hex : ∃ m : Fin 5, a m < b m ∧ a (m + 1) < b m := by
    by_cases hbk : a k < b k
    · exact ⟨k, hbk, lt_of_le_of_lt (hk_min k) hbk⟩
    · have hle := le_of_not_gt hbk
      have hbk1 : a (k + 2) < b (k + 1) := by
        by_contra hno
        have := mul_le_mul hle (le_of_not_gt hno) (hb_pos (k + 1)).le (ha_pos k).le; linarith
      exact ⟨k + 1, lt_of_le_of_lt (hk_min (k + 2)) hbk1, by rw [add_assoc]; exact hbk1⟩
  obtain ⟨m, hm1, hm2⟩ := hex
  let s := (b m - a (m + 1)) / b m; let t := a m / b m
  have hbm := hb_pos m
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hbm.le,
    (div_le_one hbm).mpr (by linarith [ha_pos (m + 1)])⟩
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (ha_pos m).le hbm.le, (div_le_one hbm).mpr hm1.le⟩
  have hcramer : s • polyEdgeVec P m - t • polyEdgeVec P (m + 2) =
      polyEdgeVec P m + polyEdgeVec P (m + 1) := by
    have hcr := det2_cramer (polyEdgeVec P m) (polyEdgeVec P (m + 2)) (polyEdgeVec P (m + 1))
      (hPz m) (hPz (m + 2)) (hPz (m + 1))
    have hm12 : (m + 1) + 1 = m + 2 := by abel
    have hcr2 : b m • (polyEdgeVec P m + polyEdgeVec P (m + 1)) =
        (b m - a (m + 1)) • polyEdgeVec P m - a m • polyEdgeVec P (m + 2) := by
      ext c; fin_cases c
      · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hcr
        change det2 (polyEdgeVec P m) (polyEdgeVec P (m + 2)) * (polyEdgeVec P (m + 1) 0) =
          det2 (polyEdgeVec P (m + 1)) (polyEdgeVec P (m + 2)) * (polyEdgeVec P m 0) +
          det2 (polyEdgeVec P m) (polyEdgeVec P (m + 1)) * (polyEdgeVec P (m + 2) 0) at hc0
        change b m * (polyEdgeVec P m 0 + polyEdgeVec P (m + 1) 0) =
          (b m - a (m + 1)) * polyEdgeVec P m 0 - a m * polyEdgeVec P (m + 2) 0
        dsimp only [a, b]; rw [hm12]
        nlinarith [congrArg (σ * ·) hc0, hσsq]
      · have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hcr
        change det2 (polyEdgeVec P m) (polyEdgeVec P (m + 2)) * (polyEdgeVec P (m + 1) 1) =
          det2 (polyEdgeVec P (m + 1)) (polyEdgeVec P (m + 2)) * (polyEdgeVec P m 1) +
          det2 (polyEdgeVec P m) (polyEdgeVec P (m + 1)) * (polyEdgeVec P (m + 2) 1) at hc1
        change b m * (polyEdgeVec P m 1 + polyEdgeVec P (m + 1) 1) =
          (b m - a (m + 1)) * polyEdgeVec P m 1 - a m * polyEdgeVec P (m + 2) 1
        dsimp only [a, b]; rw [hm12]
        nlinarith [congrArg (σ * ·) hc1, hσsq]
      · change b m * (polyEdgeVec P m 2 + polyEdgeVec P (m + 1) 2) =
          (b m - a (m + 1)) * polyEdgeVec P m 2 - a m * polyEdgeVec P (m + 2) 2
        rw [hPz m, hPz (m + 1), hPz (m + 2)]; ring
    rw [← inv_smul_smul₀ hbm.ne' (s • polyEdgeVec P m - t • polyEdgeVec P (m + 2)),
      ← inv_smul_smul₀ hbm.ne' (polyEdgeVec P m + polyEdgeVec P (m + 1)), hcr2]
    congr 1; simp only [s, t, smul_sub, smul_smul, mul_div_cancel₀ _ hbm.ne']
  have hinter : P.edgePath ℝ m s = P.edgePath ℝ (m + 2) t := by
    change AffineMap.lineMap (P m) (P (finRotate 5 m)) s =
      AffineMap.lineMap (P (m + 2)) (P (finRotate 5 (m + 2))) t
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    have hm1eq : P (m + 2) - P m = polyEdgeVec P m + polyEdgeVec P (m + 1) := by
      have hm12 : (m + 1) + 1 = m + 2 := by abel
      rw [← hm12, polyEdgeVec_apply, polyEdgeVec_apply, finRotate_succ_apply_eq,
        finRotate_succ_apply_eq]; abel
    have hsub : ((1 - s) • P m + s • P (finRotate 5 m)) -
        ((1 - t) • P (m + 2) + t • P (finRotate 5 (m + 2))) =
        (s • polyEdgeVec P m - t • polyEdgeVec P (m + 2)) - (P (m + 2) - P m) := by
      rw [polyEdgeVec_apply, polyEdgeVec_apply]; module
    exact eq_of_sub_eq_zero (by rw [hsub, hcramer, hm1eq, sub_self])
  have hne_idx : m ≠ m + 2 := by fin_cases m <;> decide
  rcases hPsimple.eq_vertex_of_mem_edgeSet hne_idx ⟨s, hs_mem, rfl⟩ ⟨t, ht_mem, hinter.symm⟩
    with ⟨h0, _⟩ | ⟨h1, _⟩
  · rw [finRotate_succ_apply_eq] at h0; fin_cases m <;> exact absurd h0 (by decide)
  · rw [finRotate_succ_apply_eq] at h1; fin_cases m <;> exact absurd h1 (by decide)

private theorem bridgeCount_le_one_of_five {Q : Polygon (EuclideanSpace ℝ (Fin 3)) 5}
    (hQ : Q.IsSimple ℝ) : polygonalBridgeCount Q ≤ 1 := by
  by_cases hli : ∀ i : Fin 5, LinearIndependent ℝ ![polyEdgeVec Q i, polyEdgeVec Q (finRotate 5 i)]
  · by_cases hco : ∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧ ∀ i : Fin 5, ⟪polyEdgeVec Q i, w⟫_ℝ = 0
    · rcases hco with ⟨w, hw0, hw⟩; exact bridgeCount_le_one_of_five_coplanar hQ hli hw0 hw
    · exact bridgeCount_le_one_of_five_noncoplanar hQ hli hco
  · push Not at hli; rcases hli with ⟨i, hi⟩; exact bridgeCount_le_one_of_five_dep hQ i hi

/-- Every simple spatial polygon in `ℝ³` with at most five vertices has bridge count at most `1`. -/
theorem polygonalBridgeCount_le_one_of_le_five
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) (hP : P.numVertices ≤ 5) :
    polygonalBridgeCount P.toPolygon ≤ 1 := by
  rcases P with ⟨n, Q, hQ⟩; dsimp at hP
  rcases le_or_gt n 4 with hn4 | hn5
  · rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
      have hu0 : u ≠ 0 := by intro h; simpa [u] using congrArg (fun v ↦ v 0) h
      exact (polygonalBridgeCount_le_of_isGeneric hu0
        ((isGenericHeightDir_iff _ _).mpr fun i ↦ Fin.elim0 i)).trans
        ((polygonalLocalMaxCount_le Q u).trans (by omega))
    · have : NeZero n := ⟨by omega⟩
      have hcurv : polygonalTotalCurvature Q < 4 * Real.pi := by
        have := polygonalTotalCurvature_lt_of_isSimple hQ
        have : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
        nlinarith [Real.pi_pos]
      exact bridgeCount_le_one_of_totalCurvature_lt_four_pi hQ.hasNondegenerateEdges hcurv
  · have hn : n = 5 := by omega
    subst hn; exact bridgeCount_le_one_of_five hQ

/-- Every nonempty simple spatial polygon in `ℝ³` with at most five vertices has bridge number
`1`. -/
theorem polygonalBridgeNumber_eq_one_of_le_five
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) (h1 : 1 ≤ P.numVertices)
    (h5 : P.numVertices ≤ 5) : polygonalBridgeNumber P = 1 :=
  le_antisymm ((polygonalBridgeNumber_le_bridgeCount P).trans
    (polygonalBridgeCount_le_one_of_le_five P h5)) (one_le_polygonalBridgeNumber h1)

/-- Every nonempty simple spatial polygon in `ℝ³` with bridge number at least `2` has stick number
at least `6`. -/
theorem six_le_polygonalStickNumber_of_two_le_bridgeNumber
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))} (h1 : 1 ≤ P.numVertices)
    (h2 : 2 ≤ polygonalBridgeNumber P) : 6 ≤ polygonalStickNumber P := by
  refine le_polygonalStickNumber_of_combinatoriallyEquivalent fun Q hPQ ↦ ?_
  have hQ1 := (one_le_numVertices_iff_of_combinatoriallyEquivalent hPQ).1 h1
  by_contra hlt
  have hbr := polygonalBridgeNumber_eq_one_of_le_five Q hQ1 (by omega)
  rw [← polygonalBridgeNumber_eq_of_combinatoriallyEquivalent hPQ] at hbr; omega
end

end PaperLib.KnotTheory.RandomKnot
