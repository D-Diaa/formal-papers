/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Positive-Definite Quadratic Forms, Ellipsoid Lattice-Point Bounds, and Minimal Vectors

This module develops geometry-of-numbers bounds for positive-definite real quadratic forms on
integer lattices `ι → ℤ` (for arbitrary finite index types `ι`):

1. **Quadratic Forms, Matrix Congruence, and Rayleigh Coercivity**: `realQuad`, `intVec`,
   `quadForm`, `quadForm_parallelogram`, `det_congr`, `int_unimodular_sq`, `posDef_congr`, and
   `posDef_rayleigh_exists` (every `A.PosDef` admits a strictly positive Rayleigh lower bound `μ`).
2. **Blichfeldt--Minkowski Packing, Box Confinement, and Ellipsoid Counting**: `even_card_inv`,
   `packing_mul_le`, `packing_card_le`, `halfBall_disjoint`, `boxPts`, `rayleigh_box_mem`,
   finiteness-based `ellipsoidPts`, `even_ellipsoid_card`, and `soule_real_bound`.
3. **Well-Rounded Forms and Voronoï's Parity Kissing Cap**: `WellRoundedForm`, `minVectors`,
   `IsLatticeMin`, `IsMinFrame`, `IsWellRounded`, `minVectors_ge`, and `voronoi_parity_cap`
   (`|M(A)| + 2 ≤ 2^(|ι| + 1)`).
4. **Root-Lattice Realizations and Sharpness Counterexamples**: `a2Gram`, `a3Gram`, `a2Form`,
   `a3Form`, exact kissing numbers (`z1_wellRounded_and_card_two`, `a2_card_six`,
   `a3_card_twelve`), and sharpness examples (`singular_unbounded`, `aniso_det_zero`,
   `closedBall_odd`, `a2_ball_seven`).

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* G. Voronoï (1908), *Nouvelles applications des paramètres continus à la théorie des formes
  quadratiques. Premier mémoire. Sur quelques propriétés des formes quadratiques positives
  parfaites*, J. Reine Angew. Math. 133, 97--178.
* C. Soulé (1999), *Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. 517,
  209--237, DOI 10.1515/crll.1999.095.
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.HermitianBallVol

/-! ### 1. Quadratic Forms, Congruence, and Rayleigh Coercivity -/

section QuadraticForms

/-- Real quadratic form `vᵀ A v = dotProduct v (A.mulVec v)` on `ι → ℝ`. -/
@[expose] def realQuad {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  dotProduct v (A.mulVec v)

/-- Entrywise coercion of an integer lattice vector `x : ι → ℤ` into `ι → ℝ`. -/
@[expose] def intVec {ι : Type*} (x : ι → ℤ) : ι → ℝ := fun i ↦ (x i : ℝ)

/-- Entrywise coercion `intVec` commutes with lattice vector negation. -/
@[scoped simp]
theorem intVec_neg {ι : Type*} (x : ι → ℤ) : intVec (-x) = -intVec x := by
  funext i
  simp [intVec]

/-- Lattice quadratic form `xᵀ A x` evaluated at an integer vector `x : ι → ℤ`. -/
@[expose] def quadForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℤ) : ℝ :=
  realQuad A (intVec x)

/-- Evaluating `quadForm A` at the zero lattice vector yields `0`. -/
@[scoped simp]
theorem quadForm_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : quadForm A 0 = 0 := by
  unfold quadForm realQuad intVec
  have hz : (fun i : ι ↦ (((0 : ι → ℤ) i : ℤ) : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
  rw [hz, mulVec_zero, dotProduct_zero]

/-- Antipodal invariance `(-x)ᵀ A (-x) = xᵀ A x` of `quadForm A` on integer vectors. -/
@[scoped simp]
theorem quadForm_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℤ) :
    quadForm A (-x) = quadForm A x := by
  unfold quadForm realQuad
  rw [intVec_neg, mulVec_neg, neg_dotProduct_neg]

/-- Integer scalar homogeneity `(k • x)ᵀ A (k • x) = k² (xᵀ A x)` of `quadForm A`. -/
theorem quadForm_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (k : ℤ) (x : ι → ℤ) :
    quadForm A (k • x) = (k : ℝ) ^ 2 * quadForm A x := by
  unfold quadForm realQuad intVec
  have hsmul : (fun i : ι ↦ (((k • x) i : ℤ) : ℝ)) = (k : ℝ) • fun i ↦ (x i : ℝ) :=
    funext fun i ↦ by simp [Pi.smul_apply]
  rw [hsmul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Matrix congruence identity `vᵀ (gᵀ A g) v = (g v)ᵀ A (g v)` on `ι → ℝ`. -/
theorem realQuad_congr {ι : Type*} [Fintype ι] (A g : Matrix ι ι ℝ) (v : ι → ℝ) :
    realQuad (gᵀ * A * g) v = realQuad A (g.mulVec v) := by
  unfold realQuad
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]

/-- Real parallelogram identity `(u + v)ᵀ A (u + v) + (u - v)ᵀ A (u - v) = 2 uᵀ A u + 2 vᵀ A v`. -/
private theorem real_para {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    realQuad A (u + v) + realQuad A (u - v) = 2 * realQuad A u + 2 * realQuad A v := by
  unfold realQuad
  rw [add_dotProduct, sub_dotProduct, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_add,
    dotProduct_sub, dotProduct_sub]
  ring

/-- Quadratic parallelogram law `(x + y)ᵀ A (x + y) + (x - y)ᵀ A (x - y) = 2 xᵀ A x + 2 yᵀ A y`. -/
theorem quadForm_parallelogram {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x y : ι → ℤ) :
    quadForm A (x + y) + quadForm A (x - y) = 2 * quadForm A x + 2 * quadForm A y := by
  unfold quadForm
  have hadd : intVec (x + y) = intVec x + intVec y := funext fun _ ↦ by simp [intVec]
  have hsub : intVec (x - y) = intVec x - intVec y := funext fun _ ↦ by simp [intVec]
  rw [hadd, hsub]
  exact real_para A (intVec x) (intVec y)

/-- Determinant congruence scaling `det(gᵀ A g) = (det g)² det A`. -/
theorem det_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (A g : Matrix ι ι ℝ) :
    (gᵀ * A * g).det = g.det ^ 2 * A.det := by
  rw [det_mul, det_mul, det_transpose]
  ring

/-- Every unimodular integer matrix `g` with `IsUnit g.det` satisfies `((g : ℝ).det)² = 1`. -/
theorem int_unimodular_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℤ}
    (hg : IsUnit g.det) :
    (g.map Int.cast : Matrix ι ι ℝ).det ^ 2 = 1 := by
  change ((Int.castRingHom ℝ).mapMatrix g).det ^ 2 = 1
  rw [← RingHom.map_det, Int.coe_castRingHom]
  rcases Int.isUnit_iff.mp hg with h1 | hm1
  · rw [h1]
    norm_num
  · rw [hm1]
    norm_num

/-- Invertible congruence `gᵀ A g` preserves `Matrix.PosDef`. -/
theorem posDef_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {A g : Matrix ι ι ℝ}
    (hA : A.PosDef) (hg : IsUnit g.det) : (gᵀ * A * g).PosDef := by
  have hinj : Function.Injective g.mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det g).mpr hg)
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hA.conjTranspose_mul_mul_same hinj

/-- Every positive-definite real matrix `A` satisfies a uniform Rayleigh lower bound
`μ * ∑ i, v i ^ 2 ≤ realQuad A v` for some `μ > 0`. -/
theorem posDef_rayleigh_exists {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ v : ι → ℝ, μ * (∑ i : ι, v i ^ 2) ≤ realQuad A v := by
  classical
  by_cases hne : Nonempty ι
  · let S : Set (ι → ℝ) := {v | ∑ i : ι, v i ^ 2 = 1}
    have hcont_sq : Continuous fun v : ι → ℝ ↦ ∑ i : ι, v i ^ 2 := by fun_prop
    have hclosed : IsClosed S := isClosed_singleton.preimage hcont_sq
    have hsub : S ⊆ Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1 := by
      intro v hv i _
      have hle : v i ^ 2 ≤ 1 := by
        have h1 := Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
        linarith [show ∑ j : ι, v j ^ 2 = 1 from hv]
      exact Set.mem_Icc.mpr (abs_le_of_sq_le_sq' (by simpa using hle) zero_le_one)
    have hcompact : IsCompact S := (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hclosed hsub
    obtain ⟨i₀⟩ := hne
    let e : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have he : e ∈ S := by simp [S, e]
    have hcont_q : Continuous fun v : ι → ℝ ↦ realQuad A v := by
      have hform : (fun v : ι → ℝ ↦ realQuad A v) =
          fun v ↦ ∑ i : ι, v i * ∑ j : ι, A i j * v j :=
        funext fun v ↦ by simp [realQuad, dotProduct, mulVec]
      rw [hform]
      fun_prop
    obtain ⟨v₀, hv₀S, hv₀_min⟩ := hcompact.exists_isMinOn ⟨e, he⟩ hcont_q.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hsum0 : ∑ i : ι, v₀ i ^ 2 = 0 := by simp [h0]
      rw [show ∑ i : ι, v₀ i ^ 2 = 1 from hv₀S] at hsum0
      norm_num at hsum0
    have hμ_pos : 0 < realQuad A v₀ := by
      simpa [realQuad] using hA.dotProduct_mulVec_pos hv₀_ne
    refine ⟨realQuad A v₀, hμ_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv
      simp [realQuad]
    · have hsq_pos : 0 < ∑ i : ι, v i ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))
      let r : ℝ := Real.sqrt (∑ i : ι, v i ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
      let w : ι → ℝ := r⁻¹ • v
      have hwS : w ∈ S := by
        change ∑ i : ι, (r⁻¹ * v i) ^ 2 = 1
        simp_rw [mul_pow, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ i : ι, v i ^ 2 := Real.sq_sqrt hsq_pos.le
        rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
      have hmin : realQuad A v₀ ≤ realQuad A w := hv₀_min hwS
      have hscale : realQuad A w = r⁻¹ ^ 2 * realQuad A v := by
        unfold realQuad
        simp [w, mulVec_smul, smul_dotProduct, dotProduct_smul]
        ring
      rw [hscale] at hmin
      have hr2 : r ^ 2 = ∑ i : ι, v i ^ 2 := Real.sq_sqrt hsq_pos.le
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg r)
      calc
        realQuad A v₀ * ∑ i : ι, v i ^ 2 = realQuad A v₀ * r ^ 2 := by rw [hr2]
        _ ≤ r⁻¹ ^ 2 * realQuad A v * r ^ 2 := hmul
        _ = realQuad A v := by
          rw [inv_pow, mul_assoc, mul_comm (realQuad A v), ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'), one_mul]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, one_pos, fun v ↦ ?_⟩
    simp [realQuad]

end QuadraticForms

/-! ### 2. Blichfeldt--Minkowski Packing, Box Confinement, and Ellipsoid Lattice Counting -/

section PackingAndEllipsoids

private theorem even_card_inv_aux {α : Type*} (f : α → α) (hinv : Function.Involutive f) :
    ∀ m : ℕ, ∀ S : Finset α, S.card = m →
      (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f x ≠ x) → Even S.card
  | 0, S, hcard, _, _ => by
    rw [hcard]
    exact ⟨0, rfl⟩
  | m + 1, S, hcard, hmem, hne => by
    classical
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x, hx⟩
    have hy_er : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
    let S' : Finset α := (S.erase x).erase (f x)
    have hcard1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
    have hcard2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hy_er
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hmem' : ∀ z ∈ S', f z ∈ S' := fun z hz ↦ by
      have hz1 := Finset.mem_erase.mp hz
      have hz2 := Finset.mem_erase.mp hz1.2
      refine Finset.mem_erase.mpr ⟨fun hfy ↦ hz2.1 ((hinv z).symm.trans
        ((congrArg f hfy).trans (hinv x))), Finset.mem_erase.mpr
          ⟨fun hfx ↦ hz1.1 ((hinv z).symm.trans (congrArg f hfx)), hmem z hz2.2⟩⟩
    have hne' : ∀ z ∈ S', f z ≠ z := fun z hz ↦
      hne z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    rcases even_card_inv_aux f hinv k S' (by omega) hmem' hne' with ⟨r, hr⟩
    exact ⟨r + 1, by omega⟩

/-- Any finite set `S : Finset α` preserved by a fixed-point-free involution `f` has even
cardinality. -/
theorem even_card_inv {α : Type*} (f : α → α) (hinv : Function.Involutive f)
    (S : Finset α) (hmem : ∀ x ∈ S, f x ∈ S) (hne : ∀ x ∈ S, f x ≠ x) :
    Even S.card :=
  even_card_inv_aux f hinv S.card S rfl hmem hne

/-- Discrete Blichfeldt--Minkowski packing product inequality `|S| * Vcell ≤ Vpack`. -/
theorem packing_mul_le {α : Type*} (S : Finset α) (cellVol : α → ℝ) (Vcell Vpack : ℝ)
    (hcell : ∀ x ∈ S, Vcell ≤ cellVol x) (hpack : ∑ x ∈ S, cellVol x ≤ Vpack) :
    (S.card : ℝ) * Vcell ≤ Vpack := by
  have hsum : (S.card : ℝ) * Vcell = ∑ _ ∈ S, Vcell := by rw [Finset.sum_const, nsmul_eq_mul]
  exact (hsum.le.trans (Finset.sum_le_sum hcell)).trans hpack

/-- Discrete Blichfeldt--Minkowski ratio bound `|S| ≤ Vpack / Vcell` under `0 < Vcell`. -/
theorem packing_card_le {α : Type*} (S : Finset α) (cellVol : α → ℝ) (Vcell Vpack : ℝ)
    (hpos : 0 < Vcell) (hcell : ∀ x ∈ S, Vcell ≤ cellVol x)
    (hpack : ∑ x ∈ S, cellVol x ≤ Vpack) : (S.card : ℝ) ≤ Vpack / Vcell :=
  (le_div_iff₀ hpos).mpr (packing_mul_le S cellVol Vcell Vpack hcell hpack)

/-- Geometric half-ellipsoid disjointness for positive semidefinite `A` under `m`-separation. -/
theorem halfBall_disjoint {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {x y z : ι → ℝ} (m : ℝ)
    (hsep : m ≤ realQuad A (y - x)) (hzx : realQuad A (z - x) < m / 4)
    (hzy : realQuad A (z - y) < m / 4) : False := by
  have hsymm : realQuad A (y - z) = realQuad A (z - y) := by
    unfold realQuad
    have hneg : y - z = -(z - y) := funext fun i ↦ by
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring
    rw [hneg, mulVec_neg, neg_dotProduct_neg]
  have hnonneg : 0 ≤ realQuad A ((z - x) - (y - z)) := by
    unfold realQuad
    simpa using hA.dotProduct_mulVec_nonneg ((z - x) - (y - z))
  have hpar := real_para A (z - x) (y - z)
  have hsum : (z - x) + (y - z) = y - x := funext fun i ↦ by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsum, hsymm] at hpar
  linarith

/-- Finite integer `ℓ^∞`-box `[-K, K]^ι` in `ι → ℤ`. -/
@[expose] def boxPts (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- Membership in `boxPts ι K` is equivalent to coordinatewise `|x i| ≤ K`. -/
@[scoped simp]
theorem mem_boxPts {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {x : ι → ℤ} :
    x ∈ boxPts ι K ↔ ∀ i : ι, |x i| ≤ (K : ℤ) := by
  unfold boxPts
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun _ ↦ by rw [Finset.mem_Icc, abs_le]

/-- Exact cardinality `(2 K + 1)^(Fintype.card ι)` of the integer cube `boxPts ι K`. -/
theorem card_boxPts (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) :
    (boxPts ι K).card = (2 * K + 1) ^ Fintype.card ι := by
  unfold boxPts
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  have hlen : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rw [hlen]

private theorem box_zero_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} :
    (0 : ι → ℤ) ∈ boxPts ι K ∧ ∀ {x : ι → ℤ}, x ∈ boxPts ι K → -x ∈ boxPts ι K := by
  refine ⟨mem_boxPts.mpr fun _ ↦ by simp, fun hx ↦ mem_boxPts.mpr fun i ↦ ?_⟩
  simpa using mem_boxPts.mp hx i

/-- Euclidean coordinate square sum `∑_i (x_i : ℝ)²` of an integer vector `x : ι → ℤ`. -/
@[expose] def vecSqSum {ι : Type*} [Fintype ι] (x : ι → ℤ) : ℝ := ∑ i : ι, (x i : ℝ) ^ 2

/-- Every nonzero integer lattice vector `x : ι → ℤ` satisfies `1 ≤ vecSqSum x`. -/
theorem vecSqSum_ge_one {ι : Type*} [Fintype ι] {x : ι → ℤ} (hx : x ≠ 0) : 1 ≤ vecSqSum x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1_int : (1 : ℤ) ≤ x i ^ 2 :=
    (Int.one_le_abs hi).trans (by simpa [sq_abs] using Int.le_self_sq |x i|)
  have h1 : (1 : ℝ) ≤ (x i : ℝ) ^ 2 := by exact_mod_cast h1_int
  exact h1.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j : ℝ)) (Finset.mem_univ i))

/-- Rayleigh single-coordinate bound `μ * (x i : ℝ)² ≤ B`. -/
theorem rayleigh_coord_le {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (μ B : ℝ) {x : ι → ℤ} (hμ : 0 ≤ μ)
    (hray : μ * vecSqSum x ≤ quadForm A x) (hB : quadForm A x ≤ B) (i : ι) :
    μ * (x i : ℝ) ^ 2 ≤ B := by
  have hsingle : (x i : ℝ) ^ 2 ≤ vecSqSum x :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j : ℝ)) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_left hsingle hμ).trans (hray.trans hB)

/-- Rayleigh box confinement: if `0 < μ`, `μ * vecSqSum x ≤ quadForm A x ≤ B`, and
`B < μ * ((K : ℝ) + 1)²`, then `x ∈ boxPts ι K`. -/
theorem rayleigh_box_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {A : Matrix ι ι ℝ}
    (μ B : ℝ) {x : ι → ℤ} (hμ : 0 < μ)
    (hray : μ * vecSqSum x ≤ quadForm A x) (hB : quadForm A x ≤ B)
    (hK : B < μ * ((K : ℝ) + 1) ^ 2) : x ∈ boxPts ι K := by
  rw [mem_boxPts]
  intro i
  by_contra hnot
  have hge_int : (K : ℤ) + 1 ≤ |x i| := by omega
  have hge_real : (K : ℝ) + 1 ≤ |(x i : ℝ)| := by
    have hcast : (((K : ℤ) + 1 : ℤ) : ℝ) ≤ ((|x i| : ℤ) : ℝ) := by exact_mod_cast hge_int
    simpa [Int.cast_abs] using hcast
  have hsq : ((K : ℝ) + 1) ^ 2 ≤ (x i : ℝ) ^ 2 := by
    have hsq_abs : ((K : ℝ) + 1) ^ 2 ≤ |(x i : ℝ)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge_real 2
    rwa [sq_abs] at hsq_abs
  linarith [rayleigh_coord_le μ B hμ.le hray hB i, mul_le_mul_of_nonneg_left hsq hμ.le]

/-- Nonzero integer lattice ellipsoid `{x : ι → ℤ | x ≠ 0 ∧ quadForm A x ≤ B}`. -/
@[expose] def ellipsoidSet {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (B : ℝ) : Set (ι → ℤ) :=
  {x | x ≠ 0 ∧ quadForm A x ≤ B}

/-- Finiteness of `ellipsoidSet A B` from any positive Rayleigh lower bound `0 < μ`. -/
theorem finite_ellipsoidSet_of_rayleigh {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hray : ∀ x : ι → ℤ, μ * vecSqSum x ≤ quadForm A x) (B : ℝ) :
    (ellipsoidSet A B).Finite := by
  classical
  let K : ℕ := Nat.floor (max B 0 / μ) + 1
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hlt_K : max B 0 / μ < (K : ℝ) := by
    dsimp [K]
    push_cast
    exact Nat.lt_floor_add_one (max B 0 / μ)
  have hlt_sq : (K : ℝ) < ((K : ℝ) + 1) ^ 2 := by nlinarith
  have hB_lt : B < μ * ((K : ℝ) + 1) ^ 2 := by
    have hB_le : B ≤ μ * (max B 0 / μ) := by
      rw [mul_div_cancel₀ _ hμ.ne']
      exact le_max_left B 0
    exact hB_le.trans_lt (mul_lt_mul_of_pos_left (hlt_K.trans hlt_sq) hμ)
  exact (boxPts ι K).finite_toSet.subset fun x hx ↦
    rayleigh_box_mem μ B hμ (hray x) hx.2 hB_lt

/-- Every positive-definite matrix `A` has only finitely many nonzero integer vectors in any
sublevel ellipsoid `quadForm A x ≤ B`. -/
theorem finite_ellipsoidSet {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (B : ℝ) : (ellipsoidSet A B).Finite := by
  obtain ⟨μ, hμ, hray⟩ := posDef_rayleigh_exists hA
  exact finite_ellipsoidSet_of_rayleigh hμ (fun x ↦ hray (intVec x)) B

/-- Finite set of all nonzero integer vectors `x : ι → ℤ` satisfying `quadForm A x ≤ B` for a
positive-definite matrix `A`. -/
noncomputable def ellipsoidPts {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (B : ℝ) : Finset (ι → ℤ) :=
  (finite_ellipsoidSet hA B).toFinset

/-- Characterization of membership in `ellipsoidPts hA B`. -/
@[scoped simp]
theorem mem_ellipsoidPts {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {B : ℝ} {x : ι → ℤ} :
    x ∈ ellipsoidPts hA B ↔ x ≠ 0 ∧ quadForm A x ≤ B :=
  Set.Finite.mem_toFinset _

/-- Antipodal negation `x ↦ -x` has no fixed points on nonzero vectors in `ι → ℤ`. -/
theorem neg_ne_self {ι : Type*} {x : ι → ℤ} (hx : x ≠ 0) : -x ≠ x := by
  intro heq
  apply hx
  funext i
  have hi : (-x) i = x i := congrFun heq i
  simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
  omega

/-- The nonzero lattice ellipsoid point set `ellipsoidPts hA B` always has even cardinality. -/
theorem even_ellipsoid_card {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (B : ℝ) : Even (ellipsoidPts hA B).card := by
  refine even_card_inv (fun x : ι → ℤ ↦ -x) neg_involutive (ellipsoidPts hA B) (fun x hx ↦ ?_)
    fun x hx ↦ neg_ne_self ((mem_ellipsoidPts hA).mp hx).1
  have hx' := (mem_ellipsoidPts hA).mp hx
  exact (mem_ellipsoidPts hA).mpr ⟨neg_ne_zero.mpr hx'.1, by rw [quadForm_neg]; exact hx'.2⟩

/-- Quantitative Rayleigh ellipsoid counting bound `((ellipsoidPts hA B).card : ℝ) + 1 ≤
(2 R + 1)^(Fintype.card ι)` whenever `0 < μ`, `0 ≤ R`, `μ * vecSqSum x ≤ quadForm A x`, and
`B ≤ μ * R²`. -/
theorem soule_real_bound {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (μ B R : ℝ) (hμ : 0 < μ) (hR : 0 ≤ R)
    (hray : ∀ x : ι → ℤ, μ * vecSqSum x ≤ quadForm A x) (hBR : B ≤ μ * R ^ 2) :
    ((ellipsoidPts hA B).card : ℝ) + 1 ≤ (2 * R + 1) ^ Fintype.card ι := by
  classical
  let M : ℕ := Nat.floor R
  have hsub : ellipsoidPts hA B ⊆ (boxPts ι M).erase 0 := fun x hx ↦ by
    rw [mem_ellipsoidPts hA] at hx
    refine Finset.mem_erase.mpr ⟨hx.1, mem_boxPts.mpr fun i ↦ ?_⟩
    have hcoord : μ * (x i : ℝ) ^ 2 ≤ μ * R ^ 2 :=
      (rayleigh_coord_le μ B hμ.le (hray x) hx.2 i).trans hBR
    have hsq : (x i : ℝ) ^ 2 ≤ R ^ 2 := le_of_mul_le_mul_left hcoord hμ
    have habs : |(x i : ℝ)| ≤ R := abs_le.mpr (abs_le_of_sq_le_sq' hsq hR)
    have hnat : ((x i).natAbs : ℝ) ≤ R := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact habs
    have hint : ((x i).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.le_floor hnat
    rwa [Int.natCast_natAbs] at hint
  have herase : ((boxPts ι M).erase 0).card + 1 = (2 * M + 1) ^ Fintype.card ι := by
    rw [Finset.card_erase_add_one box_zero_neg.1, card_boxPts]
  have hle := Finset.card_le_card hsub
  have hcard_real : ((ellipsoidPts hA B).card : ℝ) + 1 ≤ (2 * (M : ℝ) + 1) ^ Fintype.card ι := by
    exact_mod_cast (by omega : (ellipsoidPts hA B).card + 1 ≤ (2 * M + 1) ^ Fintype.card ι)
  exact hcard_real.trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hR]) (Fintype.card ι))

end PackingAndEllipsoids

/-! ### 3. Well-Rounded Forms and Voronoï's Parity Kissing Cap -/

section WellRoundedAndVoronoi

/-- Minimal nonzero integer vector set `{x : ι → ℤ | x ≠ 0 ∧ quadForm A x = m}`. -/
@[expose] def minVectorSet {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (m : ℝ) : Set (ι → ℤ) :=
  {x | x ≠ 0 ∧ quadForm A x = m}

/-- Finiteness of `minVectorSet A m` for any positive-definite matrix `A`. -/
theorem finite_minVectorSet {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (m : ℝ) : (minVectorSet A m).Finite :=
  (finite_ellipsoidSet hA m).subset fun _ hx ↦ ⟨hx.1, hx.2.le⟩

/-- Finite set `M(A, m) = {x : ι → ℤ | x ≠ 0 ∧ quadForm A x = m}` of minimal lattice vectors. -/
noncomputable def minVectors {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (m : ℝ) : Finset (ι → ℤ) :=
  (finite_minVectorSet hA m).toFinset

/-- Characterization of membership in `minVectors hA m`. -/
@[scoped simp]
theorem mem_minVectors {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {m : ℝ} {x : ι → ℤ} :
    x ∈ minVectors hA m ↔ x ≠ 0 ∧ quadForm A x = m :=
  Set.Finite.mem_toFinset _

/-- Real matrix whose `j`-th column is the integer frame vector `frameVec j`. -/
@[expose] def frameMat {ι : Type*} (frameVec : ι → ι → ℤ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (frameVec j i : ℝ)

/-- Predicate asserting that `m > 0` is a global positive lower bound on `quadForm A x` for all
nonzero integer vectors `x : ι → ℤ`. -/
@[expose] def IsLatticeMin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (m : ℝ) : Prop :=
  0 < m ∧ ∀ x : ι → ℤ, x ≠ 0 → m ≤ quadForm A x

/-- Predicate asserting that `frameVec` consists of minimal vectors of `A` at level `m` whose real
column matrix has nonzero determinant. -/
@[expose] def IsMinFrame {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (m : ℝ) (frameVec : ι → ι → ℤ) : Prop :=
  (∀ j : ι, frameVec j ∈ minVectors hA m) ∧ (frameMat frameVec).det ≠ 0

/-- Well-rounded positive-definite quadratic form configuration on `ι → ℤ`. -/
@[scoped ext]
structure WellRoundedForm (ι : Type*) [Fintype ι] where
  /-- Positive-definite real symmetric Gram matrix `A`. -/
  gram : Matrix ι ι ℝ
  /-- Proof that `gram` is positive definite. -/
  gramPosDef : gram.PosDef
  /-- Common minimal nonzero lattice quadratic value `m(A) > 0`. -/
  minNorm : ℝ
  /-- Indexed family of linearly independent integer minimal vectors. -/
  frameVec : ι → ι → ℤ

/-- Full well-roundedness predicate combining `IsLatticeMin` and `IsMinFrame`. -/
@[expose] def IsWellRounded {ι : Type*} [Fintype ι] [DecidableEq ι] (W : WellRoundedForm ι) :
    Prop :=
  IsLatticeMin W.gram W.minNorm ∧ IsMinFrame W.gramPosDef W.minNorm W.frameVec

/-- Under `IsLatticeMin A m`, `minVectors hA m` equals `ellipsoidPts hA m`. -/
theorem minVectors_eq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {m : ℝ} (hL : IsLatticeMin A m) :
    minVectors hA m = ellipsoidPts hA m := by
  ext x
  rw [mem_minVectors hA, mem_ellipsoidPts hA]
  exact ⟨fun hx ↦ ⟨hx.1, hx.2.le⟩, fun hx ↦ ⟨hx.1, le_antisymm hx.2 (hL.2 x hx.1)⟩⟩

/-- Antipodal invariance ensures `Even (minVectors hA m).card` for every positive-definite `A` and
scalar `m`. -/
theorem even_minVectors {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (m : ℝ) : Even (minVectors hA m).card := by
  refine even_card_inv (fun x : ι → ℤ ↦ -x) neg_involutive (minVectors hA m) (fun x hx ↦ ?_)
    fun x hx ↦ neg_ne_self ((mem_minVectors hA).mp hx).1
  have hx' := (mem_minVectors hA).mp hx
  exact (mem_minVectors hA).mpr ⟨neg_ne_zero.mpr hx'.1, by rw [quadForm_neg]; exact hx'.2⟩

private def stdUnit {ι : Type*} [DecidableEq ι] (j : ι) : ι → ℝ := fun l ↦ if l = j then 1 else 0

/-- Every configuration carrying an independent minimal frame in rank `Fintype.card ι` has at
least `2 * Fintype.card ι` minimal vectors. -/
theorem minVectors_ge_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {hA : A.PosDef} {m : ℝ} {frameVec : ι → ι → ℤ} (hF : IsMinFrame hA m frameVec) :
    2 * Fintype.card ι ≤ (minVectors hA m).card := by
  have hinj_mat : Function.Injective (frameMat frameVec).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det (frameMat frameVec)).mpr
      (isUnit_iff_ne_zero.mpr hF.2))
  have hcol : ∀ j : ι, (frameMat frameVec).mulVec (stdUnit j) = intVec (frameVec j) :=
    fun j ↦ funext fun i ↦ by simp [frameMat, mulVec, dotProduct, stdUnit, intVec]
  have hfr_inj : ∀ {j k : ι}, frameVec j = frameVec k → j = k := fun {j k} hab ↦ by
    by_contra hjk
    have hdiff : (frameMat frameVec).mulVec (stdUnit j - stdUnit k) = 0 := by
      rw [mulVec_sub, hcol j, hcol k, hab, sub_self]
    have hzero := congrFun (hinj_mat (hdiff.trans (mulVec_zero _).symm)) j
    simp [stdUnit, hjk] at hzero
  have hfr_neg : ∀ (j k : ι), frameVec j ≠ -frameVec k := fun j k hab ↦ by
    rcases eq_or_ne j k with rfl | hjk
    · exact neg_ne_self ((mem_minVectors hA).mp (hF.1 j)).1 hab.symm
    · have hsum : (frameMat frameVec).mulVec (stdUnit j + stdUnit k) = 0 := by
        rw [mulVec_add, hcol j, hcol k, hab]
        exact funext fun _ ↦ by simp [intVec]
      have hzero := congrFun (hinj_mat (hsum.trans (mulVec_zero _).symm)) j
      simp [stdUnit, hjk] at hzero
  let φ : ι ⊕ ι → ι → ℤ := Sum.elim frameVec fun j ↦ -frameVec j
  have hφ_inj : Function.Injective φ := by
    rintro (j | j) (k | k) hab
    · exact congrArg Sum.inl (hfr_inj hab)
    · exact False.elim (hfr_neg j k hab)
    · exact False.elim (hfr_neg k j hab.symm)
    · exact congrArg Sum.inr (hfr_inj (neg_inj.mp hab))
  have himg : Finset.univ.image φ ⊆ minVectors hA m := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j | j, _, rfl⟩
    · exact hF.1 j
    · have hjf := (mem_minVectors hA).mp (hF.1 j)
      refine (mem_minVectors hA).mpr ⟨neg_ne_zero.mpr hjf.1, ?_⟩
      dsimp only [φ, Sum.elim_inr]
      rw [quadForm_neg]
      exact hjf.2
  have hcard_img : (Finset.univ.image φ).card = 2 * Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_sum]
    omega
  rw [← hcard_img]
  exact Finset.card_le_card himg

/-- Every `WellRoundedForm ι` satisfying `IsWellRounded W` has at least `2 * Fintype.card ι`
minimal vectors. -/
theorem minVectors_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {W : WellRoundedForm ι}
    (hW : IsWellRounded W) :
    2 * Fintype.card ι ≤ (minVectors W.gramPosDef W.minNorm).card :=
  minVectors_ge_of_frame hW.2

private def evenProfile {ι : Type*} (x : ι → ℤ) : ι → Bool :=
  fun i ↦ decide (x i % 2 = 0)

private theorem half_even_vec {ι : Type*} {z : ι → ℤ} (hz : ∀ i, z i % 2 = 0) :
    ∃ u : ι → ℤ, z = (2 : ℤ) • u ∧ (z ≠ 0 → u ≠ 0) := by
  refine ⟨fun i ↦ z i / 2, funext fun i ↦ ?_, fun hzne hu0 ↦ hzne ?_⟩
  · have hi := hz i
    simpa [Pi.smul_apply, zsmul_eq_mul] using (by omega : z i = 2 * (z i / 2))
  · funext i
    have hi := hz i
    have hu := congrFun hu0 i
    simp only [Pi.zero_apply] at hu ⊢
    omega

/-- **Voronoï's Universal Parity Cap**: for any positive-definite `A` satisfying `IsLatticeMin A m`,
`(minVectors hA m).card + 2 ≤ 2^(Fintype.card ι + 1)` (attained with equality `2 + 2 = 4` on `ℤ`
and `6 + 2 = 8` on `A₂`). -/
theorem voronoi_parity_cap {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {m : ℝ} (hL : IsLatticeMin A m) :
    (minVectors hA m).card + 2 ≤ 2 ^ (Fintype.card ι + 1) := by
  classical
  let allEven : ι → Bool := fun _ ↦ true
  let nonzeroClasses : Finset (ι → Bool) := Finset.univ.erase allEven
  have hno_even : ∀ x ∈ minVectors hA m, evenProfile x ∈ nonzeroClasses := fun x hx ↦ by
    refine Finset.mem_erase.mpr ⟨fun hall ↦ ?_, Finset.mem_univ _⟩
    have hxf := (mem_minVectors hA).mp hx
    obtain ⟨u, hxu, hu_imp⟩ := half_even_vec (z := x) fun i ↦ by
      simpa [evenProfile, allEven] using congrFun hall i
    have hqu : m ≤ quadForm A u := hL.2 u (hu_imp hxf.1)
    have hqx : quadForm A x = 4 * quadForm A u := by
      rw [hxu, quadForm_smul]
      norm_num
    linarith [hL.1, hxf.2]
  have hfiber_le : ∀ c ∈ nonzeroClasses,
      ((minVectors hA m).filter (fun y ↦ evenProfile y = c)).card ≤ 2 := fun c _ ↦ by
    by_cases hne : ((minVectors hA m).filter (fun y ↦ evenProfile y = c)).Nonempty
    · rcases hne with ⟨x, hx⟩
      have hx_mem : x ∈ minVectors hA m := (Finset.mem_filter.mp hx).1
      have hxc : evenProfile x = c := (Finset.mem_filter.mp hx).2
      have hsub : (minVectors hA m).filter (fun y ↦ evenProfile y = c) ⊆ {x, -x} := fun y hy ↦ by
        have hy_mem : y ∈ minVectors hA m := (Finset.mem_filter.mp hy).1
        have hpar_eq : evenProfile y = evenProfile x := (Finset.mem_filter.mp hy).2.trans hxc.symm
        by_contra hnot
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        obtain ⟨u, hdiff_2, hu_imp⟩ := half_even_vec (z := x - y) fun i ↦ by
          have hi := congrFun hpar_eq i
          simp only [evenProfile, decide_eq_decide] at hi
          simp only [Pi.sub_apply]
          omega
        obtain ⟨v, hsum_2, hv_imp⟩ := half_even_vec (z := x + y) fun i ↦ by
          have hi := congrFun hpar_eq i
          simp only [evenProfile, decide_eq_decide] at hi
          simp only [Pi.add_apply]
          omega
        have hqu := hL.2 u (hu_imp fun h0 ↦ hnot.1 (sub_eq_zero.mp h0).symm)
        have hqv := hL.2 v (hv_imp fun h0 ↦ hnot.2 (eq_neg_of_add_eq_zero_right h0))
        have hqx := ((mem_minVectors hA).mp hx_mem).2
        have hqy := ((mem_minVectors hA).mp hy_mem).2
        have hpar := quadForm_parallelogram A x y
        rw [hsum_2, hdiff_2, quadForm_smul, quadForm_smul, hqx, hqy] at hpar
        norm_num at hpar
        linarith [hL.1]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le x {-x})
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hsum_le : (minVectors hA m).card ≤ ∑ _ ∈ nonzeroClasses, 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hno_even]
    exact Finset.sum_le_sum hfiber_le
  rw [Finset.sum_const, smul_eq_mul] at hsum_le
  have hclass_card : nonzeroClasses.card + 1 = 2 ^ Fintype.card ι := by
    have her := Finset.card_erase_add_one (Finset.mem_univ allEven)
    rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at her
  have hpow : 2 ^ (Fintype.card ι + 1) = 2 * 2 ^ Fintype.card ι := by ring
  omega

end WellRoundedAndVoronoi

/-! ### 4. Ground Realizations and Sharpness Examples -/

section GroundAndSharpness

private theorem real_sq_pos {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Fin m, v i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))

private theorem root_posDef {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G = Matrix.of fun i j ↦ if i = j then 2 else 1)
    (hsq : ∀ v : Fin m → ℝ, realQuad G v = (∑ i, v i ^ 2) + (∑ i, v i) ^ 2) :
    Matrix.PosDef G := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    rw [hG]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  · change 0 < realQuad G v
    rw [hsq v]
    linarith [real_sq_pos hv, sq_nonneg (∑ i, v i)]

/-- Real Gram matrix `[[2, 1], [1, 2]]` of the hexagonal root lattice `A₂`. -/
@[expose] def a2Gram : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Real Gram matrix `[[2, 1, 1], [1, 2, 1], [1, 1, 2]]` of the root lattice `A₃`. -/
@[expose] def a3Gram : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1

private theorem a2_real_sq (v : Fin 2 → ℝ) :
    realQuad a2Gram v = (∑ i : Fin 2, v i ^ 2) + (∑ i : Fin 2, v i) ^ 2 := by
  unfold realQuad a2Gram
  simp [Fin.sum_univ_two, dotProduct, mulVec]
  ring

private theorem a3_real_sq (v : Fin 3 → ℝ) :
    realQuad a3Gram v = (∑ i : Fin 3, v i ^ 2) + (∑ i : Fin 3, v i) ^ 2 := by
  unfold realQuad a3Gram
  simp [Fin.sum_univ_three, dotProduct, mulVec]
  ring

/-- Positive definiteness and determinant `det(A₂) = 3` of `a2Gram`. -/
theorem posDef_a2 : Matrix.PosDef a2Gram ∧ Matrix.det a2Gram = 3 := by
  refine ⟨root_posDef rfl a2_real_sq, ?_⟩
  unfold a2Gram
  rw [Matrix.det_fin_two]
  norm_num

/-- Positive definiteness and determinant `det(A₃) = 4` of `a3Gram`. -/
theorem posDef_a3 : Matrix.PosDef a3Gram ∧ Matrix.det a3Gram = 4 := by
  refine ⟨root_posDef rfl a3_real_sq, ?_⟩
  unfold a3Gram
  rw [Matrix.det_fin_three]
  norm_num

/-- Positive definiteness of the `1 × 1` identity Gram matrix. -/
theorem posDef_z1 : Matrix.PosDef (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp
  · simpa [dotProduct, sq] using real_sq_pos hv

/-- Rank-1 well-rounded lattice configuration `ℤ¹` (`gram = 1`, `minNorm = 1`). -/
@[expose] noncomputable def z1Form : WellRoundedForm (Fin 1) where
  gram := 1
  gramPosDef := posDef_z1
  minNorm := 1
  frameVec := fun _ _ ↦ 1

/-- Well-roundedness and exact kissing number `2` for `z1Form`, attaining Voronoï's rank-1 parity
cap `2 + 2 = 2^(1 + 1) = 4` with equality. -/
theorem z1_wellRounded_and_card_two :
    IsWellRounded z1Form ∧ (minVectors z1Form.gramPosDef 1).card = 2 := by
  have hL : IsLatticeMin (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    refine ⟨one_pos, fun x hx ↦ ?_⟩
    have hq : quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) x = vecSqSum x := by
      unfold quadForm realQuad intVec vecSqSum
      simp [dotProduct, sq]
    rw [hq]
    exact vecSqSum_ge_one hx
  have hF : IsMinFrame z1Form.gramPosDef 1 z1Form.frameVec := by
    refine ⟨fun j ↦ (mem_minVectors z1Form.gramPosDef).mpr ⟨?_, ?_⟩, ?_⟩
    · exact fun h0 ↦ by simpa [z1Form] using congrFun h0 j
    · unfold quadForm realQuad intVec z1Form
      simp [dotProduct]
    · have hm : frameMat z1Form.frameVec = 1 := by
        ext i j
        fin_cases i; fin_cases j
        simp [frameMat, z1Form]
      rw [hm, det_one]
      exact one_ne_zero
  refine ⟨⟨hL, hF⟩, ?_⟩
  have heq : minVectors z1Form.gramPosDef 1 =
      (boxPts (Fin 1) 1).filter (fun x : Fin 1 → ℤ ↦ x ≠ 0 ∧ x 0 ^ 2 = 1) := by
    ext x
    rw [mem_minVectors z1Form.gramPosDef, Finset.mem_filter]
    have hq : quadForm z1Form.gram x = (x 0 : ℝ) ^ 2 := by
      unfold quadForm realQuad intVec z1Form
      simp [dotProduct, sq]
    constructor
    · rintro ⟨hx0, hqx⟩
      rw [hq] at hqx
      have hx1 : x 0 ^ 2 = 1 := by exact_mod_cast hqx
      have hmem : x ∈ boxPts (Fin 1) 1 := by
        rw [mem_boxPts]
        intro i
        fin_cases i
        have hle1 : |x 0| ≤ 1 := by nlinarith [sq_abs (x 0)]
        exact hle1
      exact ⟨hmem, hx0, hx1⟩
    · rintro ⟨_, hx0, hx1⟩
      refine ⟨hx0, ?_⟩
      rw [hq]
      exact_mod_cast hx1
  rw [heq]
  decide

/-- Closed rank-2 well-rounded hexagonal lattice configuration `A₂` (`minNorm = 2`, `det = 3`). -/
@[expose] noncomputable def a2Form : WellRoundedForm (Fin 2) where
  gram := a2Gram
  gramPosDef := posDef_a2.1
  minNorm := 2
  frameVec := fun j i ↦ if i = j then 1 else 0

/-- Closed rank-3 well-rounded root-lattice configuration `A₃` (`minNorm = 2`, `det = 4`). -/
@[expose] noncomputable def a3Form : WellRoundedForm (Fin 3) where
  gram := a3Gram
  gramPosDef := posDef_a3.1
  minNorm := 2
  frameVec := fun j i ↦ if i = j then 1 else 0

private theorem root_minFrame {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (hsq : ∀ v : Fin m → ℝ, realQuad A v = (∑ i, v i ^ 2) + (∑ i, v i) ^ 2) :
    IsMinFrame hA 2 (fun j i ↦ if i = j then 1 else 0) := by
  let fr : Fin m → Fin m → ℤ := fun j i ↦ if i = j then 1 else 0
  refine ⟨fun j ↦ (mem_minVectors hA).mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun h0 ↦ by simpa [fr] using congrFun h0 j
  · change realQuad A (intVec (fr j)) = 2
    rw [hsq]
    have h1 : (∑ i : Fin m, intVec (fr j) i ^ 2) = 1 := by simp [intVec, fr]
    have h2 : (∑ i : Fin m, intVec (fr j) i) = 1 := by simp [intVec, fr]
    rw [h1, h2]
    norm_num
  · have hmat : frameMat fr = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [frameMat, fr]
      · simp [frameMat, fr, hij]
    rw [hmat, det_one]
    exact one_ne_zero

/-- Both `a2Form` and `a3Form` satisfy `IsLatticeMin`. -/
theorem latticeMin_pair : IsLatticeMin a2Form.gram 2 ∧ IsLatticeMin a3Form.gram 2 := by
  refine ⟨⟨by norm_num, fun x hx ↦ ?_⟩, ⟨by norm_num, fun x hx ↦ ?_⟩⟩
  · change (2 : ℝ) ≤ realQuad a2Gram (intVec x)
    rw [a2_real_sq]
    have hint : ((x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 : ℤ) : ℝ) =
        (∑ i : Fin 2, intVec x i ^ 2) + (∑ i : Fin 2, intVec x i) ^ 2 := by
      simp [Fin.sum_univ_two, intVec]
    rw [← hint]
    have hev : x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 = 2 * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) := by
      ring
    have hv := vecSqSum_ge_one hx
    unfold vecSqSum at hv
    rw [Fin.sum_univ_two] at hv
    have h1 : (1 : ℤ) ≤ x 0 ^ 2 + x 1 ^ 2 := by exact_mod_cast hv
    have hge1 : (1 : ℤ) ≤ x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      linarith [sq_nonneg (x 0 + x 1)]
    exact_mod_cast (by omega : (2 : ℤ) ≤ x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2)
  · change (2 : ℝ) ≤ realQuad a3Gram (intVec x)
    rw [a3_real_sq]
    have hint : ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 0 + x 1 + x 2) ^ 2 : ℤ) : ℝ) =
        (∑ i : Fin 3, intVec x i ^ 2) + (∑ i : Fin 3, intVec x i) ^ 2 := by
      simp [Fin.sum_univ_three, intVec]
    rw [← hint]
    have hev : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 0 + x 1 + x 2) ^ 2 =
        2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2) := by ring
    have hv := vecSqSum_ge_one hx
    unfold vecSqSum at hv
    rw [Fin.sum_univ_three] at hv
    have h1 : (1 : ℤ) ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by exact_mod_cast hv
    have hge1 : (1 : ℤ) ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 0 + x 1 + x 2) ^ 2 := by
      linarith [sq_nonneg (x 0 + x 1 + x 2)]
    exact_mod_cast (by omega : (2 : ℤ) ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 0 + x 1 + x 2) ^ 2)

/-- Both `a2Form` and `a3Form` satisfy `IsMinFrame`. -/
theorem minFrame_pair :
    IsMinFrame a2Form.gramPosDef 2 a2Form.frameVec ∧
      IsMinFrame a3Form.gramPosDef 2 a3Form.frameVec :=
  ⟨root_minFrame posDef_a2.1 a2_real_sq, root_minFrame posDef_a3.1 a3_real_sq⟩

/-- Both `a2Form` and `a3Form` satisfy `IsWellRounded`. -/
theorem wellRounded_pair : IsWellRounded a2Form ∧ IsWellRounded a3Form :=
  ⟨⟨latticeMin_pair.1, minFrame_pair.1⟩, ⟨latticeMin_pair.2, minFrame_pair.2⟩⟩

/-- Explicit field and frame-determinant evaluation on `a2Form` and `a3Form`. -/
theorem forms_ground_eval :
    a2Form.minNorm = 2 ∧ a2Form.frameVec 0 0 = 1 ∧ Matrix.det (frameMat a3Form.frameVec) = 1 := by
  refine ⟨by norm_num [a2Form], rfl, ?_⟩
  unfold frameMat a3Form
  rw [Matrix.det_fin_three]
  norm_num

private theorem root_minVectors_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (hsq : ∀ v : Fin m → ℝ, realQuad A v = (∑ i, v i ^ 2) + (∑ i, v i) ^ 2)
    (hq : ∀ x : Fin m → ℤ, quadForm A x =
      ((dotProduct x ((Matrix.of fun i j ↦ if i = j then (2 : ℤ) else 1).mulVec x) : ℤ) : ℝ)) :
    minVectors hA 2 = (boxPts (Fin m) 1).filter (fun x : Fin m → ℤ ↦
      x ≠ 0 ∧ dotProduct x ((Matrix.of fun i j ↦ if i = j then 2 else 1).mulVec x) = 2) := by
  ext x
  rw [mem_minVectors hA, Finset.mem_filter]
  have hray : (1 : ℝ) * vecSqSum x ≤ quadForm A x := by
    unfold quadForm vecSqSum
    rw [hsq]
    dsimp only [intVec]
    linarith [sq_nonneg (∑ i : Fin m, (x i : ℝ))]
  constructor
  · rintro ⟨hx0, hqx⟩
    have hbox : x ∈ boxPts (Fin m) 1 :=
      rayleigh_box_mem 1 2 (by norm_num) hray hqx.le (by norm_num)
    refine ⟨hbox, hx0, ?_⟩
    rw [hq x] at hqx
    exact_mod_cast hqx
  · rintro ⟨_, hx0, hqx⟩
    refine ⟨hx0, ?_⟩
    rw [hq x]
    exact_mod_cast hqx

/-- **Exact Kissing Number of `A₂`**: `(minVectors a2Form.gramPosDef 2).card = 6`, attaining
Voronoï's rank-2 parity upper bound `2^(2 + 1) - 2 = 6` with equality. -/
theorem a2_card_six : (minVectors a2Form.gramPosDef 2).card = 6 := by
  have heq := root_minVectors_eq a2Form.gramPosDef a2_real_sq fun x ↦ by
    unfold quadForm realQuad intVec a2Form a2Gram
    simp [Fin.sum_univ_two, dotProduct, mulVec]
  rw [heq]
  decide

/-- **Exact Kissing Number of `A₃`**: `(minVectors a3Form.gramPosDef 2).card = 12` (the 12 root
vectors of the face-centered cubic lattice `D₃ ≅ A₃`). -/
theorem a3_card_twelve : (minVectors a3Form.gramPosDef 2).card = 12 := by
  have heq := root_minVectors_eq a3Form.gramPosDef a3_real_sq fun x ↦ by
    unfold quadForm realQuad intVec a3Form a3Gram
    simp [Fin.sum_univ_three, dotProduct, mulVec]
  rw [heq]
  decide

/-- **Sharpness Example 1 (Singular Semidefinite Form)**: rank-1 matrix `[[1, 1], [1, 1]]`. -/
@[expose] def singularGram : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

/-- `singularGram` is positive semidefinite with `det = 0`. -/
theorem singular_semidef : Matrix.PosSemidef singularGram ∧ Matrix.det singularGram = 0 := by
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩, ?_⟩
  · ext i j
    simp [singularGram]
  · have hsq : dotProduct (star v) (singularGram.mulVec v) = (v 0 + v 1) ^ 2 := by
      unfold singularGram
      simp [Fin.sum_univ_two, dotProduct, mulVec]
      ring
    rw [hsq]
    exact sq_nonneg (v 0 + v 1)
  · unfold singularGram
    rw [Matrix.det_fin_two]
    norm_num

/-- Dropping positive definiteness breaks Rayleigh confinement and ellipsoid finiteness: for every
box bound `K : ℕ`, `singularGram` admits a nonzero integer vector outside `boxPts (Fin 2) K` with
quadratic value `0 ≤ 1`. -/
theorem singular_unbounded (K : ℕ) :
    ∃ x : Fin 2 → ℤ, x ≠ 0 ∧ x ∉ boxPts (Fin 2) K ∧ quadForm singularGram x ≤ 1 := by
  let x : Fin 2 → ℤ := ![(K : ℤ) + 1, -((K : ℤ) + 1)]
  refine ⟨x, fun h0 ↦ ?_, ?_, ?_⟩
  · have hc := congrFun h0 0
    simp only [x, Matrix.cons_val_zero, Pi.zero_apply] at hc
    omega
  · rw [mem_boxPts]
    intro hall
    have h0 := hall 0
    simp only [x, Matrix.cons_val_zero] at h0
    rw [abs_of_nonneg (by omega : 0 ≤ (K : ℤ) + 1)] at h0
    omega
  · unfold quadForm realQuad intVec singularGram x
    simp [Fin.sum_univ_two, dotProduct, mulVec]

/-- **Sharpness Example 2 (Non-Well-Rounded Anisotropic Form)**: diagonal matrix `diag(1, 9)`. -/
@[expose] def anisoGram : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 9]

/-- `anisoGram` is positive definite with nonzero integer minimum `1`. -/
theorem posDef_aniso :
    Matrix.PosDef anisoGram ∧ (∀ x : Fin 2 → ℤ, x ≠ 0 → 1 ≤ quadForm anisoGram x) := by
  refine ⟨Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩, fun x hx ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp [anisoGram]
    · simp [anisoGram, hij, Ne.symm hij]
  · have hsq : dotProduct (star v) (anisoGram.mulVec v) =
        (∑ i : Fin 2, v i ^ 2) + 8 * v 1 ^ 2 := by
      unfold anisoGram
      simp [Fin.sum_univ_two, dotProduct, mulVec]
      ring
    rw [hsq]
    linarith [real_sq_pos hv, sq_nonneg (v 1)]
  · have hform : quadForm anisoGram x = vecSqSum x + 8 * (x 1 : ℝ) ^ 2 := by
      unfold quadForm realQuad intVec vecSqSum anisoGram
      simp [Fin.sum_univ_two, dotProduct, mulVec]
      ring
    rw [hform]
    linarith [vecSqSum_ge_one hx, sq_nonneg (x 1 : ℝ)]

/-- Because every minimal vector of `anisoGram` (`quadForm anisoGram u ≤ 1`) has vanishing second
coordinate, any pair `u, v` of minimal vectors forms a singular `2 × 2` matrix (`det = 0`). -/
theorem aniso_det_zero {u v : Fin 2 → ℤ}
    (hu : quadForm anisoGram u ≤ 1) (hv : quadForm anisoGram v ≤ 1) :
    (Matrix.of fun i j : Fin 2 ↦ if j = 0 then (u i : ℝ) else (v i : ℝ)).det = 0 := by
  have hcoord : ∀ {w : Fin 2 → ℤ}, quadForm anisoGram w ≤ 1 → w 1 = 0 := fun {w} hw ↦ by
    have hform : quadForm anisoGram w = (w 0 : ℝ) ^ 2 + 9 * (w 1 : ℝ) ^ 2 := by
      unfold quadForm realQuad intVec anisoGram
      simp [Fin.sum_univ_two, dotProduct, mulVec]
      ring
    rw [hform] at hw
    have hsq_int : w 1 ^ 2 < 1 := by
      exact_mod_cast (by nlinarith [sq_nonneg (w 0 : ℝ), sq_nonneg (w 1 : ℝ)] : (w 1 : ℝ) ^ 2 < 1)
    by_contra hw1
    have hge : (1 : ℤ) ≤ w 1 ^ 2 :=
      (Int.one_le_abs hw1).trans (by simpa [sq_abs] using Int.le_self_sq |w 1|)
    omega
  rw [Matrix.det_fin_two]
  simp [hcoord hu, hcoord hv]

/-- **Sharpness Example 3 (Origin-Inclusive Closed Lattice Ball)**: integer lattice ball
`{x : ι → ℤ | quadForm A x ≤ B}` including `0`. -/
@[expose] def closedBallSet {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (B : ℝ) : Set (ι → ℤ) :=
  {x | quadForm A x ≤ B}

/-- Finiteness of `closedBallSet A B` for any positive-definite matrix `A`. -/
theorem finite_closedBallSet {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (B : ℝ) : (closedBallSet A B).Finite := by
  refine ((finite_ellipsoidSet hA B).insert 0).subset fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · exact Or.inr ⟨hx0, hx⟩

/-- Finite origin-inclusive closed lattice ball `{x : ι → ℤ | quadForm A x ≤ B}` for
positive-definite `A`. -/
noncomputable def closedBallPts {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (B : ℝ) : Finset (ι → ℤ) :=
  (finite_closedBallSet hA B).toFinset

/-- Characterization of membership in `closedBallPts hA B`. -/
@[scoped simp]
theorem mem_closedBallPts {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {B : ℝ} {x : ι → ℤ} :
    x ∈ closedBallPts hA B ↔ quadForm A x ≤ B :=
  Set.Finite.mem_toFinset _

/-- Dropping `x ≠ 0` breaks evenness: whenever `0 ≤ B`, `(closedBallPts hA B).card` equals
`(ellipsoidPts hA B).card + 1` and is odd (hence not even). -/
theorem closedBall_odd {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (B : ℝ) (hB : 0 ≤ B) :
    (closedBallPts hA B).card = (ellipsoidPts hA B).card + 1 ∧
      ¬ Even (closedBallPts hA B).card := by
  have hins : closedBallPts hA B = insert 0 (ellipsoidPts hA B) := by
    ext x
    rw [mem_closedBallPts hA, Finset.mem_insert, mem_ellipsoidPts hA]
    rcases eq_or_ne x 0 with rfl | hne
    · simp [hB]
    · simp [hne]
  have hnot : (0 : ι → ℤ) ∉ ellipsoidPts hA B := by simp [mem_ellipsoidPts hA]
  have hcard : (closedBallPts hA B).card = (ellipsoidPts hA B).card + 1 := by
    rw [hins, Finset.card_insert_of_notMem hnot]
  refine ⟨hcard, ?_⟩
  rw [hcard]
  rcases even_ellipsoid_card hA B with ⟨m, hm⟩
  rintro ⟨r, hr⟩
  omega

/-- Concrete evaluation on `A₂` at `B = 2`: `(closedBallPts posDef_a2.1 2).card = 7` (odd),
contrasting with `(minVectors a2Form.gramPosDef 2).card = 6` (even). -/
theorem a2_ball_seven :
    (closedBallPts posDef_a2.1 2).card = 7 ∧ ¬ Even (closedBallPts posDef_a2.1 2).card := by
  have hodd := closedBall_odd posDef_a2.1 2 (by norm_num)
  have heq : ellipsoidPts posDef_a2.1 2 = minVectors a2Form.gramPosDef 2 :=
    (minVectors_eq posDef_a2.1 latticeMin_pair.1).symm
  refine ⟨?_, hodd.2⟩
  rw [hodd.1, heq, a2_card_six]

end GroundAndSharpness

end PaperLib.Algebra.KTheory.HermitianBallVol
