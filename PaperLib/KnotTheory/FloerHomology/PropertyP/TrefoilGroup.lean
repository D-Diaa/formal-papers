module

public import TauCeti.KnotTheory.KnotGroup
public import TauCeti.KnotTheory.TorusKnot

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Non-Abelianity of the Right-Handed Trefoil Knot Group (under standard Lean axioms)

This module establishes the (under standard Lean axioms) knottedness and unknot-complement
separation
of the
right-handed `(2, 3)` torus knot (`TauCeti.rightHandedTrefoil`):

* Identifying `range rightHandedTrefoil` in `S³ ⊆ ℂ²` with the locus `√2 z³ = w²`
  (`TauCeti.mem_range_rightHandedTrefoil_iff`).
* Pulling back the six-sheeted `S₃` Vieta covering of nondegenerate depressed cubics along
  `S³ \ rightHandedTrefoil → DepressedCubicBase` to obtain a monodromy homomorphism
  `π₁(S³ \ rightHandedTrefoil) → S₃ᵐᵒᵖ` whose image contains both a `3`-cycle and a transposition,
  proving that the trefoil knot group is non-abelian
  (`TauCeti.exists_not_isMulCommutative_knotGroup_rightHandedTrefoil`).
* Deducing that the complement of `rightHandedTrefoil` in `S³` is not homeomorphic to the unknot
  complement (`TauCeti.isEmpty_compl_homeomorph_rightHandedTrefoil_unknot`) and that
  `rightHandedTrefoil` is not smoothly ambient isotopic to `unknot`
  (`TauCeti.not_smoothAmbientIsotopic_rightHandedTrefoil_unknot`).

## Main declarations

* `TauCeti.mem_range_rightHandedTrefoil_iff`,
  `TauCeti.exists_not_isMulCommutative_knotGroup_rightHandedTrefoil`,
  `TauCeti.isEmpty_compl_homeomorph_rightHandedTrefoil_unknot`,
  `TauCeti.not_smoothAmbientIsotopic_rightHandedTrefoil_unknot`.
-/

public section

noncomputable section

open Metric Polynomial Set Topology

namespace TauCeti

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-! ### Under standard Lean axioms, non-abelianity of the right-handed trefoil knot group and
unknot separation -/

section TrefoilNonAbelian

open scoped unitInterval

/-- The complex-coordinate characterization of the right-handed trefoil in `S³ ⊆ ℂ²`: a unit
vector `(z, w) ∈ S³` lies on `rightHandedTrefoil` if and only if `√2 z³ = w²`. -/
theorem mem_range_rightHandedTrefoil_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ range (rightHandedTrefoil : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      ((√2 : ℝ) : ℂ) * (complexProdToEuclideanFour.symm x).fst ^ 3 =
        (complexProdToEuclideanFour.symm x).snd ^ 2 := by
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hsne : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  constructor
  · rintro ⟨u, rfl⟩
    rw [rightHandedTrefoil_eq_torusKnot, complexProdToEuclideanFour_symm_torusKnot]
    simp only [WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      Complex.real_smul]
    push_cast
    field_simp [hsne]
  · intro heq
    set z : ℂ := (complexProdToEuclideanFour.symm x).fst
    set w : ℂ := (complexProdToEuclideanFour.symm x).snd
    have hnorm_pair : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
      have h1 : ‖complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp x.2
      have h2 := WithLp.prod_norm_sq_eq_of_L2
        (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4)))
      rw [h1, one_pow] at h2; exact h2.symm
    have hnorm_eq : √2 * ‖z‖ ^ 3 = ‖w‖ ^ 2 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le] using congrArg norm heq
    have hfactor : (‖z‖ - (√2)⁻¹) * (√2 * ‖z‖ ^ 2 + 2 * ‖z‖ + √2) = 0 := by
      have hid : (‖z‖ - (√2)⁻¹) * (√2 * ‖z‖ ^ 2 + 2 * ‖z‖ + √2) =
          √2 * ‖z‖ ^ 3 + ‖z‖ ^ 2 - 1 := by
        field_simp [hsqrt_pos.ne']; ring_nf; rw [hsq2]; ring
      linarith
    have hpos : 0 < √2 * ‖z‖ ^ 2 + 2 * ‖z‖ + √2 := by
      nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
    have hnz : ‖z‖ = (√2)⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hpos.ne')
    have hnw : ‖w‖ = (√2)⁻¹ := by
      have hnw_sq : ‖w‖ ^ 2 = ((√2)⁻¹) ^ 2 := by
        rw [hnz, inv_pow, hsq2] at hnorm_pair; rw [inv_pow, hsq2]; linarith
      exact (sq_eq_sq₀ (norm_nonneg w) (inv_nonneg.mpr hsqrt_pos.le)).mp hnw_sq
    set a : ℂ := ((√2 : ℝ) : ℂ) * z
    set b : ℂ := ((√2 : ℝ) : ℂ) * w
    have hna : ‖a‖ = 1 := by
      simp [a, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hnz, hsqrt_pos.ne']
    have hnb : ‖b‖ = 1 := by
      simp [b, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hnw, hsqrt_pos.ne']
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [hna]; norm_num)
    have hab : a ^ 3 = b ^ 2 := by
      have hsq2C : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
      calc a ^ 3 = ((√2 : ℝ) : ℂ) ^ 2 * (((√2 : ℝ) : ℂ) * z ^ 3) := by simp only [a]; ring
        _ = ((√2 : ℝ) : ℂ) ^ 2 * w ^ 2 := by rw [heq]
        _ = b ^ 2 := by simp only [b]; ring
    let u : Circle := ⟨b / a, mem_sphere_zero_iff_norm.mpr (by rw [norm_div, hnb, hna, div_one])⟩
    have hu2 : (u : ℂ) ^ 2 = a := by
      change (b / a) ^ 2 = a; rw [div_pow, ← hab]; field_simp [ha0]
    have hu3 : (u : ℂ) ^ 3 = b := by
      calc (u : ℂ) ^ 3 = (u : ℂ) * (u : ℂ) ^ 2 := by ring
        _ = (b / a) * a := by rw [hu2]
        _ = b := div_mul_cancel₀ b ha0
    refine ⟨u, Subtype.ext <| complexProdToEuclideanFour.symm.injective <|
      (WithLp.equiv 2 (ℂ × ℂ)).injective ?_⟩
    rw [rightHandedTrefoil_eq_torusKnot, complexProdToEuclideanFour_symm_torusKnot]
    refine Prod.ext ?_ ?_
    · change ((√2 : ℝ)⁻¹ : ℝ) • ((u : ℂ) ^ (2 : ℤ)) = z
      rw [zpow_two, Complex.real_smul, ← sq, hu2]
      simp [a]
    · change ((√2 : ℝ)⁻¹ : ℝ) • ((u : ℂ) ^ (3 : ℤ)) = w
      rw [show ((u : ℂ) ^ (3 : ℤ)) = (u : ℂ) ^ 3 from zpow_natCast _ 3, Complex.real_smul, hu3]
      simp [b]

private abbrev DepressedCubicRoots : Type :=
  {r : Fin 3 → ℂ // r 0 + r 1 + r 2 = 0 ∧ Function.Injective r}

private abbrev DepressedCubicBase : Type :=
  {pq : ℂ × ℂ // 4 * pq.1 ^ 3 + 27 * pq.2 ^ 2 ≠ 0}

private theorem depressedCubic_discriminant_eq {r : Fin 3 → ℂ} (hsum : r 0 + r 1 + r 2 = 0) :
    4 * (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) ^ 3 + 27 * (-(r 0 * r 1 * r 2)) ^ 2 =
      -((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) ^ 2 := by
  have hr2 : r 2 = -(r 0 + r 1) := eq_neg_of_add_eq_zero_right (by linear_combination hsum)
  rw [hr2]; ring

private def vietaMap (r : DepressedCubicRoots) : DepressedCubicBase :=
  ⟨(r.1 0 * r.1 1 + r.1 1 * r.1 2 + r.1 2 * r.1 0, -(r.1 0 * r.1 1 * r.1 2)), by
    rw [depressedCubic_discriminant_eq r.2.1]
    have h01 : r.1 0 - r.1 1 ≠ 0 := sub_ne_zero.mpr (r.2.2.ne (by decide))
    have h12 : r.1 1 - r.1 2 ≠ 0 := sub_ne_zero.mpr (r.2.2.ne (by decide))
    have h20 : r.1 2 - r.1 0 ≠ 0 := sub_ne_zero.mpr (r.2.2.ne (by decide))
    exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h01 h12) h20))⟩

private theorem continuous_vietaMap : Continuous vietaMap := by
  refine Continuous.subtype_mk ?_ _
  have hc (i : Fin 3) : Continuous (fun r : DepressedCubicRoots ↦ r.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact (((hc 0).mul (hc 1)).add ((hc 1).mul (hc 2)) |>.add
    ((hc 2).mul (hc 0))).prodMk ((((hc 0).mul (hc 1)).mul (hc 2)).neg)

private instance instMulActionPermDepressedCubicRoots :
    MulAction (Equiv.Perm (Fin 3)) DepressedCubicRoots where
  smul π r := ⟨fun i ↦ r.1 (π⁻¹ i),
    by
      have hsum : ∑ i : Fin 3, r.1 (π⁻¹ i) = ∑ i : Fin 3, r.1 i := Equiv.sum_comp π⁻¹ r.1
      simpa [Fin.sum_univ_three, add_assoc] using
        hsum.trans (by simpa [Fin.sum_univ_three, add_assoc] using r.2.1),
    r.2.2.comp π⁻¹.injective⟩
  one_smul _ := Subtype.ext (funext fun _ ↦ rfl)
  mul_smul _ _ _ := Subtype.ext (funext fun _ ↦ rfl)

private theorem smul_depressedCubicRoots_apply (π : Equiv.Perm (Fin 3))
    (r : DepressedCubicRoots) (i : Fin 3) : (π • r).1 i = r.1 (π⁻¹ i) := rfl

private instance instContinuousConstSMulPermDepressedCubicRoots :
    ContinuousConstSMul (Equiv.Perm (Fin 3)) DepressedCubicRoots where
  continuous_const_smul π := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_apply (π⁻¹ i)).comp continuous_subtype_val

private theorem prod_X_sub_C_eq_depressedCubic {r : Fin 3 → ℂ} (hsum : r 0 + r 1 + r 2 = 0) :
    ∏ i : Fin 3, (X - C (r i)) =
      X ^ 3 + C (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) * X + C (-(r 0 * r 1 * r 2)) := by
  have hr2 : r 2 = -(r 0 + r 1) := eq_neg_of_add_eq_zero_right (by linear_combination hsum)
  rw [Fin.prod_univ_three, hr2]; simp only [map_add, map_neg, map_mul]; ring

private theorem vietaMap_smul (π : Equiv.Perm (Fin 3)) (r : DepressedCubicRoots) :
    vietaMap (π • r) = vietaMap r := by
  have hpoly : ∏ i : Fin 3, (X - C ((π • r).1 i)) = ∏ i : Fin 3, (X - C (r.1 i)) :=
    Equiv.prod_comp π⁻¹ (fun i ↦ X - C (r.1 i))
  rw [prod_X_sub_C_eq_depressedCubic (π • r).2.1, prod_X_sub_C_eq_depressedCubic r.2.1] at hpoly
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simpa [vietaMap] using congrArg (fun P : ℂ[X] ↦ P.coeff 1) hpoly
  · simpa [vietaMap] using congrArg (fun P : ℂ[X] ↦ P.coeff 0) hpoly

private theorem vietaMap_eq_iff_mem_orbit {r₁ r₂ : DepressedCubicRoots} :
    vietaMap r₁ = vietaMap r₂ ↔ r₁ ∈ MulAction.orbit (Equiv.Perm (Fin 3)) r₂ := by
  constructor
  · intro h
    have hp : (vietaMap r₁).1.1 = (vietaMap r₂).1.1 := congrArg (fun x ↦ x.1.1) h
    have hq : (vietaMap r₁).1.2 = (vietaMap r₂).1.2 := congrArg (fun x ↦ x.1.2) h
    have hpoly : ∏ i : Fin 3, (X - C (r₁.1 i)) = ∏ i : Fin 3, (X - C (r₂.1 i)) := by
      rw [prod_X_sub_C_eq_depressedCubic r₁.2.1, prod_X_sub_C_eq_depressedCubic r₂.2.1]
      exact congrArg₂ (fun a b ↦ X ^ 3 + C a * X + C b) hp hq
    have hmem (i : Fin 3) : ∃ j : Fin 3, r₂.1 j = r₁.1 i := by
      have heval := congrArg (fun P : ℂ[X] ↦ P.eval (r₁.1 i)) hpoly
      simp only [eval_prod, eval_sub, eval_X, eval_C] at heval
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at heval
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp heval.symm
      exact ⟨j, (sub_eq_zero.mp hj).symm⟩
    choose f hf using hmem
    have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ r₁.2.2 (by rw [← hf i₁, ← hf i₂, heq])
    let e : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨e⁻¹, Subtype.ext (funext fun i ↦ ?_)⟩
    rw [smul_depressedCubicRoots_apply, inv_inv]; exact hf i
  · rintro ⟨π, rfl⟩; exact vietaMap_smul π r₂

private theorem surjective_vietaMap : Function.Surjective vietaMap := by
  rintro ⟨⟨p, q⟩, hdisc⟩
  let P : ℂ[X] := X ^ 3 + C p * X + C q
  have hPeq : P = X ^ 3 + (C p * X + C q) := by simp [P, add_assoc]
  have hPmonic : P.Monic := by
    rw [hPeq]
    refine (monic_X_pow 3).add_of_left (lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (degree_C_mul_X_le p) (by rw [degree_X_pow]; norm_num)
    · exact lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; norm_num)
  have hdeg : P.natDegree = 3 := by
    rw [hPeq, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_add_le (C p * X) (C q)) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (natDegree_mul_le (p := C p) (q := X))
        (by simp [natDegree_C, natDegree_X])
    · rw [natDegree_C]; norm_num
  have hcard : P.roots.card = 3 := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots, hdeg]
  obtain ⟨a, b, c, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hfac : P = (X - C a) * (X - C b) * (X - C c) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPmonic
      (hcard.trans hdeg.symm)
    rw [hroots] at hprod; simpa [mul_assoc] using hprod.symm
  have hexp : (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 + C (-(a + b + c)) * X ^ 2 + C (a * b + b * c + c * a) * X + C (-(a * b * c)) := by
    simp only [map_add, map_neg, map_mul]; ring
  rw [hexp] at hfac
  have hsum : a + b + c = 0 := by
    have hc2 := congrArg (fun Q : ℂ[X] ↦ Q.coeff 2) hfac
    simp only [P, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc2
    norm_num at hc2; linear_combination hc2
  have hp : a * b + b * c + c * a = p := by
    have hc1 := congrArg (fun Q : ℂ[X] ↦ Q.coeff 1) hfac
    simp only [P, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc1
    norm_num at hc1; exact hc1.symm
  have hq : -(a * b * c) = q := by
    have hc0 := congrArg (fun Q : ℂ[X] ↦ Q.coeff 0) hfac
    simp only [P, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc0
    norm_num at hc0; exact hc0.symm
  let r : Fin 3 → ℂ := ![a, b, c]
  have hrsum : r 0 + r 1 + r 2 = 0 := hsum
  have hvand : (a - b) * (b - c) * (c - a) ≠ 0 := by
    intro h0; apply hdisc
    have hd := depressedCubic_discriminant_eq hrsum
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hd
    rw [hp, hq, h0, zero_pow (by norm_num), neg_zero] at hd; exact hd
  have hab : a ≠ b := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hvand))
  have hbc : b ≠ c := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hvand))
  have hca : c ≠ a := sub_ne_zero.mp (right_ne_zero_of_mul hvand)
  have hrinj : Function.Injective r := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [r]
  exact ⟨⟨r, hrsum, hrinj⟩, Subtype.ext (Prod.ext hp hq)⟩

private theorem norm_le_of_depressedCubic_root {z p q : ℂ} (h : z ^ 3 + p * z + q = 0) :
    ‖z‖ ≤ max 1 (‖p‖ + ‖q‖) := by
  by_cases hz : ‖z‖ ≤ 1
  · exact hz.trans (le_max_left _ _)
  · push Not at hz
    have h1 : ‖z‖ ^ 3 ≤ ‖p‖ * ‖z‖ + ‖q‖ := by
      have heq : z ^ 3 = -(p * z + q) := eq_neg_of_add_eq_zero_left (by linear_combination h)
      calc ‖z‖ ^ 3 = ‖z ^ 3‖ := (norm_pow z 3).symm
        _ = ‖-(p * z + q)‖ := congrArg norm heq
        _ = ‖p * z + q‖ := norm_neg _
        _ ≤ ‖p * z‖ + ‖q‖ := norm_add_le _ _
        _ = ‖p‖ * ‖z‖ + ‖q‖ := by rw [norm_mul]
    have h2 : ‖z‖ ≤ ‖p‖ + ‖q‖ :=
      le_of_mul_le_mul_left (by nlinarith [norm_nonneg p, norm_nonneg q, sq_nonneg (‖z‖ - 1)])
        (by positivity : 0 < ‖z‖ ^ 2)
    exact h2.trans (le_max_right _ _)

private theorem isClosedMap_vietaMap : IsClosedMap vietaMap := by
  intro C hC
  rw [← isSeqClosed_iff_isClosed]
  intro yseq y hyseq hy
  choose xseq hxseqC hxe using hyseq
  have hlim : Filter.Tendsto (fun n ↦ (vietaMap (xseq n)).1) Filter.atTop (nhds y.1) :=
    ((continuous_subtype_val.tendsto y).comp hy).congr fun n ↦ by simp [hxe n]
  have hlim_p : Filter.Tendsto (fun n ↦ (vietaMap (xseq n)).1.1) Filter.atTop (nhds y.1.1) :=
    (continuous_fst.tendsto y.1).comp hlim
  have hlim_q : Filter.Tendsto (fun n ↦ (vietaMap (xseq n)).1.2) Filter.atTop (nhds y.1.2) :=
    (continuous_snd.tendsto y.1).comp hlim
  obtain ⟨Mp, hMp⟩ := (isBounded_range_of_tendsto _ hlim_p).subset_closedBall 0
  obtain ⟨Mq, hMq⟩ := (isBounded_range_of_tendsto _ hlim_q).subset_closedBall 0
  set R : ℝ := max 1 (Mp + Mq)
  have hmem_ball (n : ℕ) : (xseq n).1 ∈ closedBall (0 : Fin 3 → ℂ) R := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    intro i
    have hroot : (xseq n).1 i ^ 3 + (vietaMap (xseq n)).1.1 * (xseq n).1 i +
        (vietaMap (xseq n)).1.2 = 0 := by
      have heval := congrArg (fun P : ℂ[X] ↦ P.eval ((xseq n).1 i))
        (prod_X_sub_C_eq_depressedCubic (xseq n).2.1)
      simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_mul] at heval
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at heval; exact heval.symm
    have hnp : ‖(vietaMap (xseq n)).1.1‖ ≤ Mp := by
      simpa [mem_closedBall_zero_iff] using hMp (mem_range_self n)
    have hnq : ‖(vietaMap (xseq n)).1.2‖ ≤ Mq := by
      simpa [mem_closedBall_zero_iff] using hMq (mem_range_self n)
    exact (norm_le_of_depressedCubic_root hroot).trans (max_le_max_left 1 (add_le_add hnp hnq))
  obtain ⟨r, -, φ, hφ, hrlim⟩ :=
    (isCompact_closedBall (0 : Fin 3 → ℂ) R).tendsto_subseq hmem_ball
  have hcoord (i : Fin 3) : Filter.Tendsto (fun n ↦ (xseq (φ n)).1 i) Filter.atTop (nhds (r i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hrlim
  have hrsum : r 0 + r 1 + r 2 = 0 := by
    have h1 := ((hcoord 0).add (hcoord 1)).add (hcoord 2)
    have h0 : (fun n ↦ (xseq (φ n)).1 0 + (xseq (φ n)).1 1 + (xseq (φ n)).1 2) = fun _ ↦ 0 :=
      funext fun n ↦ (xseq (φ n)).2.1
    rw [h0] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hrp : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = y.1.1 :=
    tendsto_nhds_unique ((((hcoord 0).mul (hcoord 1)).add ((hcoord 1).mul (hcoord 2))).add
      ((hcoord 2).mul (hcoord 0))) (hlim_p.comp hφ.tendsto_atTop)
  have hrq : -(r 0 * r 1 * r 2) = y.1.2 :=
    tendsto_nhds_unique ((((hcoord 0).mul (hcoord 1)).mul (hcoord 2)).neg)
      (hlim_q.comp hφ.tendsto_atTop)
  have hvand : (r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0) ≠ 0 := by
    intro h0; apply y.2
    have hd := depressedCubic_discriminant_eq hrsum
    rw [hrp, hrq, h0, zero_pow (by norm_num), neg_zero] at hd; exact hd
  have hrinj : Function.Injective r := by
    have h01 : r 0 ≠ r 1 := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hvand))
    have h12 : r 1 ≠ r 2 := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hvand))
    have h20 : r 2 ≠ r 0 := sub_ne_zero.mp (right_ne_zero_of_mul hvand)
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨⟨r, hrsum, hrinj⟩, hC.mem_of_tendsto (tendsto_subtype_rng.mpr hrlim)
    (Filter.Eventually.of_forall fun n ↦ hxseqC (φ n)), Subtype.ext (Prod.ext hrp hrq)⟩

private theorem isQuotientCoveringMap_vietaMap :
    IsQuotientCoveringMap vietaMap (Equiv.Perm (Fin 3)) where
  toIsQuotientMap := isClosedMap_vietaMap.isQuotientMap continuous_vietaMap surjective_vietaMap
  continuous_const_smul := instContinuousConstSMulPermDepressedCubicRoots.continuous_const_smul
  apply_eq_iff_mem_orbit := vietaMap_eq_iff_mem_orbit
  disjoint e := by
    set d : ℝ := min (min (dist (e.1 0) (e.1 1)) (dist (e.1 1) (e.1 2))) (dist (e.1 2) (e.1 0))
    have hdpos : 0 < d := lt_min (lt_min (dist_pos.mpr (e.2.2.ne (by decide)))
      (dist_pos.mpr (e.2.2.ne (by decide)))) (dist_pos.mpr (e.2.2.ne (by decide)))
    have hdle (i j : Fin 3) (hij : i ≠ j) : d ≤ dist (e.1 i) (e.1 j) := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · rw [dist_comm]; exact min_le_right _ _
      · rw [dist_comm]; exact (min_le_left _ _).trans (min_le_left _ _)
      · exact absurd rfl hij
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
      · rw [dist_comm]; exact (min_le_left _ _).trans (min_le_right _ _)
      · exact absurd rfl hij
    let U : Set DepressedCubicRoots := {x | ∀ i : Fin 3, dist (x.1 i) (e.1 i) < d / 2}
    have hUopen : IsOpen U := by
      rw [show U = ⋂ i : Fin 3, {x : DepressedCubicRoots | dist (x.1 i) (e.1 i) < d / 2} by
        ext x; simp [U]]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt (((continuous_apply i).comp continuous_subtype_val).dist continuous_const)
          continuous_const
    refine ⟨U, hUopen.mem_nhds (fun i ↦ by simp [half_pos hdpos]), ?_⟩
    rintro π ⟨y, ⟨x, hxU, rfl⟩, hyU⟩
    refine Equiv.ext fun i ↦ by_contra fun hne ↦ ?_
    have h1 : dist (e.1 (π⁻¹ i)) (e.1 i) < d := calc
      dist (e.1 (π⁻¹ i)) (e.1 i)
          ≤ dist (e.1 (π⁻¹ i)) (x.1 (π⁻¹ i)) + dist (x.1 (π⁻¹ i)) (e.1 i) := dist_triangle _ _ _
      _ = dist (x.1 (π⁻¹ i)) (e.1 (π⁻¹ i)) + dist ((π • x).1 i) (e.1 i) := by rw [dist_comm]; rfl
      _ < d / 2 + d / 2 := add_lt_add (hxU (π⁻¹ i)) (hyU i)
      _ = d := add_halves d
    have h2 : d ≤ dist (e.1 (π⁻¹ i)) (e.1 i) := hdle (π⁻¹ i) i fun heq ↦ by
      have := congrArg π heq; exact hne (by simpa using this.symm)
    exact not_lt_of_ge h2 h1

private def sqrtSqrtTwo : ℝ := Real.sqrt (Real.sqrt 2)

private theorem sqrtSqrtTwo_pos : 0 < sqrtSqrtTwo :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

private theorem sqrtSqrtTwo_sq : sqrtSqrtTwo ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)

private def trefoilComplToCubicBase :
    C(↥(range (rightHandedTrefoil : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ,
      DepressedCubicBase) where
  toFun x :=
    let z : ℂ := (complexProdToEuclideanFour.symm (x.1 : EuclideanSpace ℝ (Fin 4))).fst
    let w : ℂ := (complexProdToEuclideanFour.symm (x.1 : EuclideanSpace ℝ (Fin 4))).snd
    ⟨(-(3 : ℂ) * z, ((2 / sqrtSqrtTwo : ℝ) : ℂ) * w), by
      have hne : ((√2 : ℝ) : ℂ) * z ^ 3 ≠ w ^ 2 := fun heq ↦
        x.2 ((mem_range_rightHandedTrefoil_iff x.1).mpr heq)
      have hα2 : ((sqrtSqrtTwo : ℝ) : ℂ) ^ 2 = ((√2 : ℝ) : ℂ) := by exact_mod_cast sqrtSqrtTwo_sq
      have hα0 : ((sqrtSqrtTwo : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqrtSqrtTwo_pos.ne'
      have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hident : 4 * (-(3 : ℂ) * z) ^ 3 + 27 * (((2 / sqrtSqrtTwo : ℝ) : ℂ) * w) ^ 2 =
          (108 : ℂ) / ((√2 : ℝ) : ℂ) * (w ^ 2 - ((√2 : ℝ) : ℂ) * z ^ 3) := by
        push_cast; rw [← hα2]; field_simp [hα0]; ring
      rw [hident]
      exact mul_ne_zero (div_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hne.symm)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcomp : Continuous (fun x : ↥(range (rightHandedTrefoil :
        Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ↦
        WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ
          (complexProdToEuclideanFour.symm (x.1 : EuclideanSpace ℝ (Fin 4)))) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).continuous.comp <|
        complexProdToEuclideanFour.symm.continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)
    exact (continuous_const.mul (continuous_fst.comp hcomp)).prodMk
      (continuous_const.mul (continuous_snd.comp hcomp))

private def mkTrefoilCompl (z w : ℂ) (hnorm : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1)
    (hne : ((√2 : ℝ) : ℂ) * z ^ 3 ≠ w ^ 2) :
    ↥(range (rightHandedTrefoil : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
  ⟨⟨complexProdToEuclideanFour (WithLp.toLp 2 (z, w)), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
      ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [hnorm]⟩, fun hmem ↦ by
    rw [mem_range_rightHandedTrefoil_iff] at hmem
    simp only [LinearIsometryEquiv.symm_apply_apply] at hmem; exact hne hmem⟩

private def trefoilBase1 :
    ↥(range (rightHandedTrefoil : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
  mkTrefoilCompl 0 (-1) (by norm_num) (by norm_num)

private def trefoilBase2 :
    ↥(range (rightHandedTrefoil : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
  mkTrefoilCompl (-1) 0 (by norm_num) (by simp)

private def trefoilConnectPath : Path trefoilBase1 trefoilBase2 where
  toFun t :=
    mkTrefoilCompl (-((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ))
      (-((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ))
      (by simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact Real.sin_sq_add_cos_sq _)
      (by
        intro heq
        have hre := congrArg Complex.re heq
        have hs0 : 0 ≤ Real.sin (Real.pi * (t : ℝ) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [t.2.1, Real.pi_pos])
            (by nlinarith [t.2.2, Real.pi_pos])
        have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hreal : -(Real.sqrt 2 * Real.sin (Real.pi * (t : ℝ) / 2) ^ 3) =
            Real.cos (Real.pi * (t : ℝ) / 2) ^ 2 := by
          have : ((((√2 : ℝ) : ℂ) * (-((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ)) ^ 3)).re =
              (((-((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ)) ^ 2)).re := hre
          norm_cast at this; linarith
        have hle0 : -(Real.sqrt 2 * Real.sin (Real.pi * (t : ℝ) / 2) ^ 3) ≤ 0 := by
          have : 0 ≤ Real.sqrt 2 * Real.sin (Real.pi * (t : ℝ) / 2) ^ 3 := by positivity
          linarith
        have hcos0 : Real.cos (Real.pi * (t : ℝ) / 2) ^ 2 = 0 :=
          le_antisymm (hreal ▸ hle0) (sq_nonneg _)
        have hsin0 : Real.sin (Real.pi * (t : ℝ) / 2) = 0 :=
          eq_zero_of_pow_eq_zero (by nlinarith : Real.sin (Real.pi * (t : ℝ) / 2) ^ 3 = 0)
        have hsum1 := Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ) / 2)
        rw [hsin0, hcos0] at hsum1; norm_num at hsum1)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have harg : Continuous (fun t : I ↦ Real.pi * (t : ℝ) / 2) := by fun_prop
    exact complexProdToEuclideanFour.continuous.comp <|
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.continuous.comp <|
        (Complex.continuous_ofReal.comp (Real.continuous_sin.comp harg)).neg.prodMk
          (Complex.continuous_ofReal.comp (Real.continuous_cos.comp harg)).neg
  source' := by apply Subtype.ext; apply Subtype.ext; simp [mkTrefoilCompl, trefoilBase1]
  target' := by apply Subtype.ext; apply Subtype.ext; simp [mkTrefoilCompl, trefoilBase2]

private def trefoilLoop1 : Path trefoilBase1 trefoilBase1 where
  toFun t :=
    mkTrefoilCompl 0 (-Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I))
      (by
        simp only [norm_zero, norm_neg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add]
        rw [show (2 : ℂ) * Real.pi * (t : ℝ) * Complex.I = ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) *
          Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow])
      (by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_sq]
        exact (pow_ne_zero 2 (Complex.exp_ne_zero _)).symm)
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (complexProdToEuclideanFour.continuous.comp <|
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.continuous.comp <|
          continuous_const.prodMk (by fun_prop)) _) _
  source' := by apply Subtype.ext; apply Subtype.ext; simp [mkTrefoilCompl, trefoilBase1]
  target' := by
    apply Subtype.ext; apply Subtype.ext
    simp [mkTrefoilCompl, trefoilBase1, Complex.exp_two_pi_mul_I]

private def trefoilLoop2 : Path trefoilBase2 trefoilBase2 where
  toFun t :=
    mkTrefoilCompl (-Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)) 0
      (by
        simp only [norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero]
        rw [show (2 : ℂ) * Real.pi * (t : ℝ) * Complex.I = ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) *
          Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow])
      (by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
          (pow_ne_zero 3 (neg_ne_zero.mpr (Complex.exp_ne_zero _))))
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (complexProdToEuclideanFour.continuous.comp <|
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.continuous.comp <|
          Continuous.prodMk (by fun_prop) continuous_const) _) _
  source' := by apply Subtype.ext; apply Subtype.ext; simp [mkTrefoilCompl, trefoilBase2]
  target' := by
    apply Subtype.ext; apply Subtype.ext
    simp [mkTrefoilCompl, trefoilBase2, Complex.exp_two_pi_mul_I]

private def omega3 : ℂ := Complex.exp (2 * Real.pi / 3 * Complex.I)

private theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3, ← Complex.exp_nat_mul,
    show (3 : ℕ) * (2 * (Real.pi : ℂ) / 3 * Complex.I) = 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_two_pi_mul_I]

private theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have him : omega3.im = 0 := by rw [h]; simp
  rw [omega3, show (2 : ℂ) * Real.pi / 3 * Complex.I = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private theorem one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 :=
  (mul_eq_zero.mp (by linear_combination omega3_cube : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0)
    ).resolve_left (sub_ne_zero.mpr omega3_ne_one)

private def trefoilRadius1 : ℝ := (2 / sqrtSqrtTwo) ^ ((1 : ℝ) / 3)

private theorem trefoilRadius1_pos : 0 < trefoilRadius1 :=
  Real.rpow_pos_of_pos (div_pos two_pos sqrtSqrtTwo_pos) _

private theorem trefoilRadius1_cube : trefoilRadius1 ^ 3 = 2 / sqrtSqrtTwo := by
  rw [trefoilRadius1, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos two_pos sqrtSqrtTwo_pos).le]
  norm_num

private def trefoilLift1 : C(I, DepressedCubicRoots) where
  toFun t :=
    let s : ℂ := ((trefoilRadius1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * (t : ℝ) / 3 * Complex.I)
    ⟨![s, s * omega3, s * omega3 ^ 2],
      by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc s + s * omega3 + s * omega3 ^ 2 = s * (1 + omega3 + omega3 ^ 2) := by ring
          _ = 0 := by rw [one_add_omega3_add_sq, mul_zero],
      by
        have hsne : s ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr trefoilRadius1_pos.ne') (Complex.exp_ne_zero _)
        have h12 : omega3 ≠ omega3 ^ 2 := fun h ↦ omega3_ne_one <| sub_eq_zero.mp <|
          (mul_eq_zero.mp (by linear_combination -h : omega3 * (omega3 - 1) = 0)).resolve_left
            (Complex.exp_ne_zero _)
        have h10 : omega3 ^ 2 ≠ 1 := fun h ↦ omega3_ne_one <| by
          calc omega3 = omega3 * omega3 ^ 2 := by rw [h, mul_one]
            _ = omega3 ^ 3 := by ring
            _ = 1 := omega3_cube
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hij
        · rfl
        · exact absurd (mul_left_cancel₀ hsne (by simpa using hij.symm)) omega3_ne_one
        · exact absurd (mul_left_cancel₀ hsne (by simpa using hij.symm)) h10
        · exact absurd (mul_left_cancel₀ hsne (by simpa using hij)) omega3_ne_one
        · rfl
        · exact absurd (mul_left_cancel₀ hsne hij) h12
        · exact absurd (mul_left_cancel₀ hsne (by simpa using hij)) h10
        · exact absurd (mul_left_cancel₀ hsne hij.symm) h12
        · rfl⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) _

private def trefoilLift2 : C(I, DepressedCubicRoots) where
  toFun t :=
    let s : ℂ := Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) *
      Complex.exp (Real.pi * (t : ℝ) * Complex.I)
    ⟨![0, s, -s],
      by simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val],
      by
        have hsne : s ≠ 0 :=
          mul_ne_zero (mul_ne_zero Complex.I_ne_zero
            (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
            (Complex.exp_ne_zero _)
        have hsneg : s ≠ -s := fun h ↦
          hsne ((mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * s = 0)).resolve_left
            (by norm_num))
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hij
        · rfl
        · exact absurd hij.symm hsne
        · exact absurd (neg_eq_zero.mp hij.symm) hsne
        · exact absurd hij hsne
        · rfl
        · exact absurd hij hsneg
        · exact absurd (neg_eq_zero.mp hij) hsne
        · exact absurd hij.symm hsneg
        · rfl⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) _

private def cycle3Perm : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2

private def swap12Perm : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2

private theorem vietaMap_comp_trefoilLift1 :
    vietaMap ∘ trefoilLift1 = trefoilLoop1.map trefoilComplToCubicBase.continuous := by
  ext t : 1
  change vietaMap (trefoilLift1 t) = trefoilComplToCubicBase (trefoilLoop1 t)
  apply Subtype.ext; apply Prod.ext
  · simp only [vietaMap, trefoilLift1, trefoilLoop1, trefoilComplToCubicBase, mkTrefoilCompl,
      ContinuousMap.coe_mk, Path.coe_mk_mk, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero]
    set s : ℂ := ((trefoilRadius1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * (t : ℝ) / 3 * Complex.I)
    calc s * (s * omega3) + s * omega3 * (s * omega3 ^ 2) + s * omega3 ^ 2 * s
        = s ^ 2 * omega3 * (1 + omega3 + omega3 ^ 2) := by ring
      _ = 0 := by rw [one_add_omega3_add_sq, mul_zero]
  · simp only [vietaMap, trefoilLift1, trefoilLoop1, trefoilComplToCubicBase, mkTrefoilCompl,
      ContinuousMap.coe_mk, Path.coe_mk_mk, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_snd,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set s : ℂ := ((trefoilRadius1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * (t : ℝ) / 3 * Complex.I)
    have hcube : s ^ 3 = ((2 / sqrtSqrtTwo : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I) := by
      simp only [s, mul_pow]
      have hr3 : ((trefoilRadius1 : ℝ) : ℂ) ^ 3 = ((2 / sqrtSqrtTwo : ℝ) : ℂ) := by
        exact_mod_cast trefoilRadius1_cube
      rw [hr3, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    calc -(s * (s * omega3) * (s * omega3 ^ 2)) = -(s ^ 3 * omega3 ^ 3) := by ring
      _ = -(s ^ 3) := by rw [omega3_cube, mul_one]
      _ = ((2 / sqrtSqrtTwo : ℝ) : ℂ) * (-Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)) := by
          rw [hcube]; ring

private theorem vietaMap_comp_trefoilLift2 :
    vietaMap ∘ trefoilLift2 = trefoilLoop2.map trefoilComplToCubicBase.continuous := by
  ext t : 1
  change vietaMap (trefoilLift2 t) = trefoilComplToCubicBase (trefoilLoop2 t)
  apply Subtype.ext; apply Prod.ext
  · simp only [vietaMap, trefoilLift2, trefoilLoop2, trefoilComplToCubicBase, mkTrefoilCompl,
      ContinuousMap.coe_mk, Path.coe_mk_mk, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, mul_zero, zero_add,
      add_zero]
    set s : ℂ := Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.exp (Real.pi * (t : ℝ) * Complex.I)
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hs2 : s ^ 2 = -(3 : ℂ) * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I) := by
      simp only [s, mul_pow, Complex.I_sq, hsq3, ← Complex.exp_nat_mul]
      congr 1
      · ring
      · congr 1; push_cast; ring
    calc s * -s = -(s ^ 2) := by ring
      _ = -(3 : ℂ) * (-Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)) := by rw [hs2]; ring
  · simp only [vietaMap, trefoilLift2, trefoilLoop2, trefoilComplToCubicBase, mkTrefoilCompl,
      ContinuousMap.coe_mk, Path.coe_mk_mk, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_snd,
      Matrix.cons_val_zero, zero_mul, neg_zero, mul_zero]

private theorem trefoilLift1_one : trefoilLift1 1 = cycle3Perm • trefoilLift1 0 := by
  have hc0 : cycle3Perm⁻¹ 0 = 1 := by decide
  have hc1 : cycle3Perm⁻¹ 1 = 2 := by decide
  have hc2 : cycle3Perm⁻¹ 2 = 0 := by decide
  apply Subtype.ext; ext i
  rw [smul_depressedCubicRoots_apply]
  fin_cases i
  · change (trefoilLift1 1).1 0 = (trefoilLift1 0).1 (cycle3Perm⁻¹ 0)
    rw [hc0]; simp [trefoilLift1, omega3]
  · change (trefoilLift1 1).1 1 = (trefoilLift1 0).1 (cycle3Perm⁻¹ 1)
    rw [hc1]; simp [trefoilLift1, omega3, sq, mul_assoc]
  · change (trefoilLift1 1).1 2 = (trefoilLift1 0).1 (cycle3Perm⁻¹ 2)
    rw [hc2]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    simp only [trefoilLift1, ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val, h0, h1,
      Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_div, zero_mul, mul_one,
      Complex.exp_zero]
    change ((trefoilRadius1 : ℝ) : ℂ) * omega3 * omega3 ^ 2 = ((trefoilRadius1 : ℝ) : ℂ)
    calc ((trefoilRadius1 : ℝ) : ℂ) * omega3 * omega3 ^ 2
        = ((trefoilRadius1 : ℝ) : ℂ) * omega3 ^ 3 := by ring
      _ = ((trefoilRadius1 : ℝ) : ℂ) := by rw [omega3_cube, mul_one]

private theorem trefoilLift2_one : trefoilLift2 1 = swap12Perm • trefoilLift2 0 := by
  have hs0 : swap12Perm⁻¹ 0 = 0 := by decide
  have hs1 : swap12Perm⁻¹ 1 = 2 := by decide
  have hs2 : swap12Perm⁻¹ 2 = 1 := by decide
  apply Subtype.ext; ext i
  rw [smul_depressedCubicRoots_apply]
  fin_cases i
  · change (trefoilLift2 1).1 0 = (trefoilLift2 0).1 (swap12Perm⁻¹ 0)
    rw [hs0]; simp [trefoilLift2]
  · change (trefoilLift2 1).1 1 = (trefoilLift2 0).1 (swap12Perm⁻¹ 1)
    rw [hs1]; simp [trefoilLift2, Complex.exp_pi_mul_I]
  · change (trefoilLift2 1).1 2 = (trefoilLift2 0).1 (swap12Perm⁻¹ 2)
    rw [hs2]; simp [trefoilLift2, Complex.exp_pi_mul_I]

private theorem not_commute_cycle3Perm_conj_swap12Perm (g : Equiv.Perm (Fin 3)) :
    cycle3Perm * (g * swap12Perm * g⁻¹) ≠ (g * swap12Perm * g⁻¹) * cycle3Perm := by
  decide +revert

/-- **The knot group of the right-handed trefoil is non-abelian.** Pulling back the `S₃` Vieta
covering of nondegenerate depressed cubics along `S³ \ rightHandedTrefoil → DepressedCubicBase`
maps `trefoilLoop1` to a `3`-cycle and the basepoint-conjugated loop `trefoilLoop2` to a
transposition in `S₃ᵐᵒᵖ`, which never commute. -/
theorem exists_not_isMulCommutative_knotGroup_rightHandedTrefoil :
    ∃ x : ↥(range (rightHandedTrefoil : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ,
      ¬ IsMulCommutative (rightHandedTrefoil.KnotGroup x) := by
  refine ⟨trefoilBase1, fun hcomm ↦ ?_⟩
  let b₁ : DepressedCubicBase := trefoilComplToCubicBase trefoilBase1
  let b₂ : DepressedCubicBase := trefoilComplToCubicBase trefoilBase2
  let e₁ : vietaMap ⁻¹' {b₁} := ⟨trefoilLift1 0, by
    change (vietaMap ∘ trefoilLift1) 0 = b₁; rw [vietaMap_comp_trefoilLift1]; simp [b₁]⟩
  let e₂ : vietaMap ⁻¹' {b₂} := ⟨trefoilLift2 0, by
    change (vietaMap ∘ trefoilLift2) 0 = b₂; rw [vietaMap_comp_trefoilLift2]; simp [b₂]⟩
  let hcov := isQuotientCoveringMap_vietaMap
  let pc : Path b₁ b₂ := trefoilConnectPath.map trefoilComplToCubicBase.continuous
  let e₂' : vietaMap ⁻¹' {b₂} := hcov.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk pc) e₁
  obtain ⟨g, hg⟩ := hcov.exists_toPermFiber_eq e₂ e₂'
  let γ₁ : rightHandedTrefoil.KnotGroup trefoilBase1 :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk trefoilLoop1)
  let γ₂ : rightHandedTrefoil.KnotGroup trefoilBase1 :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((trefoilConnectPath.trans trefoilLoop2).trans trefoilConnectPath.symm))
  let Φ : rightHandedTrefoil.KnotGroup trefoilBase1 →* (Equiv.Perm (Fin 3))ᵐᵒᵖ :=
    (hcov.fundamentalGroupToMulOpposite e₁).comp
      (FundamentalGroup.map trefoilComplToCubicBase trefoilBase1)
  have hΦ₁ : Φ γ₁ = MulOpposite.op cycle3Perm :=
    hcov.fundamentalGroupToMulOpposite_apply_mk_eq vietaMap_comp_trefoilLift1 rfl trefoilLift1_one
  have hloop2 : hcov.fundamentalGroupToMulOpposite e₂
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (trefoilLoop2.map trefoilComplToCubicBase.continuous))) = MulOpposite.op swap12Perm :=
    hcov.fundamentalGroupToMulOpposite_apply_mk_eq vietaMap_comp_trefoilLift2 rfl trefoilLift2_one
  have hloop2' : hcov.fundamentalGroupToMulOpposite e₂'
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (trefoilLoop2.map trefoilComplToCubicBase.continuous))) =
      MulOpposite.op (g * swap12Perm * g⁻¹) := by
    rw [← hg, hcov.fundamentalGroupToMulOpposite_toPermFiber, hloop2, MulOpposite.unop_op]
  have hΦ₂ : Φ γ₂ = MulOpposite.op (g * swap12Perm * g⁻¹) := by
    rw [show Φ γ₂ = hcov.fundamentalGroupToMulOpposite e₁
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((trefoilConnectPath.trans trefoilLoop2).trans trefoilConnectPath.symm).map
            trefoilComplToCubicBase.continuous))) from rfl,
      hcov.fundamentalGroupToMulOpposite_apply_eq_iff, MulOpposite.unop_op]
    have hmap : Path.Homotopic.Quotient.mk
        (((trefoilConnectPath.trans trefoilLoop2).trans trefoilConnectPath.symm).map
          trefoilComplToCubicBase.continuous) =
        ((Path.Homotopic.Quotient.mk pc).trans
          (Path.Homotopic.Quotient.mk (trefoilLoop2.map trefoilComplToCubicBase.continuous))).trans
          (Path.Homotopic.Quotient.mk pc).symm := by
      simp only [pc, Path.map_trans, Path.Homotopic.Quotient.mk_trans]; rfl
    change (g * swap12Perm * g⁻¹) • e₁.1 =
      (hcov.isCoveringMap.monodromy
        (Path.Homotopic.Quotient.mk
          (((trefoilConnectPath.trans trefoilLoop2).trans trefoilConnectPath.symm).map
            trefoilComplToCubicBase.continuous)) e₁ : DepressedCubicRoots)
    rw [hmap, hcov.isCoveringMap.monodromy_trans_apply, hcov.isCoveringMap.monodromy_trans_apply]
    have hmid : hcov.isCoveringMap.monodromy
        (Path.Homotopic.Quotient.mk (trefoilLoop2.map trefoilComplToCubicBase.continuous)) e₂' =
        hcov.toPermFiber b₂ (g * swap12Perm * g⁻¹) e₂' := by
      apply Subtype.ext
      have h' := hcov.fundamentalGroupToMulOpposite_apply_eq_iff.mp hloop2'
      rw [MulOpposite.unop_op] at h'; exact h'.symm
    change (g * swap12Perm * g⁻¹) • e₁.1 =
      (hcov.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk pc).symm
        (hcov.isCoveringMap.monodromy
          (Path.Homotopic.Quotient.mk (trefoilLoop2.map trefoilComplToCubicBase.continuous)) e₂') :
        DepressedCubicRoots)
    rw [hmid, hcov.monodromy_toPermFiber]
    have hback : hcov.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk pc).symm e₂' = e₁ := by
      change hcov.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk pc).symm
        (hcov.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk pc) e₁) = e₁
      rw [← hcov.isCoveringMap.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
        hcov.isCoveringMap.monodromy_refl]
      rfl
    rw [hback]; rfl
  have hmul : Φ γ₁ * Φ γ₂ = Φ γ₂ * Φ γ₁ := by
    rw [← map_mul, ← map_mul, hcomm.is_comm.comm]
  rw [hΦ₁, hΦ₂, ← MulOpposite.op_mul, ← MulOpposite.op_mul, MulOpposite.op_inj] at hmul
  exact not_commute_cycle3Perm_conj_swap12Perm g hmul.symm

/-- **Under standard Lean axioms, complement separation of the right-handed trefoil and the
unknot**: the complement
of `rightHandedTrefoil` in `S³` is not homeomorphic to the complement of `unknot`, because the
trefoil knot group is non-abelian while the unknot knot group is infinite cyclic. -/
theorem isEmpty_compl_homeomorph_rightHandedTrefoil_unknot :
    IsEmpty (↥(range (rightHandedTrefoil : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≃ₜ
      ↥(range (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_not_isMulCommutative_knotGroup_rightHandedTrefoil
  have hU : ∀ y, IsMulCommutative (unknot.KnotGroup y) := by
    rw [unknot_eq_greatCircle]
    exact SmoothCircleEmbedding.isMulCommutative_knotGroup_greatCircle complexToEuclideanFour
  let φ : rightHandedTrefoil.KnotGroup x ≃* unknot.KnotGroup (e x) :=
    FundamentalGroup.homeomorphMulEquiv e x
  exact hx ⟨⟨fun a b ↦ φ.injective (by rw [map_mul, map_mul, (hU (e x)).is_comm.comm])⟩⟩

/-- **Under standard Lean axioms, knottedness of the right-handed trefoil**: `rightHandedTrefoil`
is not smoothly
ambient isotopic to `unknot`. -/
theorem not_smoothAmbientIsotopic_rightHandedTrefoil_unknot :
    ¬ SmoothEmbedding.SmoothAmbientIsotopic rightHandedTrefoil unknot := by
  intro h
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.mp h
  have hK : rightHandedTrefoil.transDiffeomorph Φ.final = unknot :=
    SmoothEmbedding.ext fun z ↦ by simp [hΦ z]
  have hrange : Φ.final ''
      range (rightHandedTrefoil : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      range (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    rw [← SmoothEmbedding.range_transDiffeomorph, hK]
  exact isEmpty_compl_homeomorph_rightHandedTrefoil_unknot.false
    (Φ.final.toHomeomorph.subtype fun x ↦ by
      rw [mem_compl_iff, mem_compl_iff, ← hrange]
      exact Φ.final.toHomeomorph.injective.mem_set_image.not.symm)

end TrefoilNonAbelian

end TauCeti
