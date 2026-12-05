module

public import PaperLib.Geometry.Incidence.PointConfiguration.Basic
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Explicit Realizable `(n_4)` Configurations Over `ℚ(√3)` and `ℚ(√5)`

Explicit realizations over the quadratic integer rings `ℤ[√3] = QuadraticAlgebra ℤ 3 0` and
`ℤ[φ] = QuadraticAlgebra ℤ 1 1` (embedded into `ℚ(√3)`, `ℚ(√5)`, and `ℝ`) of four fundamental
geometric `(n_4)` configurations in `ℙ ℝ (Fin 3 → ℝ)`:

1. **Bitmask verification framework**: `isGeomConfig_of_adjMask` and
   `isGeomConfig_and_isSelfPolarConfig_of_adjMask` lift decidable coordinate-ring incidence
   bitmasks (with distinct rows and columns) along any injective ring homomorphism `σ : R →+* K`.
2. **Quadratic fields and real embeddings**: `QSqrt3 := QuadraticAlgebra ℚ 3 0` and
   `QSqrt5 := QuadraticAlgebra ℚ 5 0`, together with irrationality proofs `not_isSquare_three_rat`
   and `not_isSquare_five_rat`, field embeddings `toReal3 : QSqrt3 →+* ℝ` and
   `toReal5 : QSqrt5 →+* ℝ`, and ring embeddings `z3ToQ3`, `zPhiToQ5`, `z3ToReal`, `zPhiToReal`.
3. **The `(18_4)` configuration over `ℚ(√5)`**: self-polar with respect to `I₃` (`L = P`), with
   explicit four-neighbor collinear cross-ratio equal to `φ = (1 + √5) / 2`
   (`exists_isGeomConfig_eighteen_four_real_crossRatio_phi`, used in gluing constructions).
4. **The Klein-symmetric `(22_4)` configuration `T_3` over `ℚ(√3)`** (realizing the `(22_4)`
   existence threshold of Cuntz 2018).
5. **The self-polar `(29_4)` configuration over `ℚ(√3)`**, polar with respect to `I₃`.
6. **The glued `(34_4)` configuration over `ℚ(√5)`**, obtained by combining `17` points/lines of
   the `(18_4)` configuration with a projective image under `G ∈ M₃(ℤ[φ]) ∩ GL(3, ℚ(√5))` and
   its adjugate transpose `adj(G)ᵀ`.

All proofs use only the standard Lean axioms.

## Main definitions

* `PaperLib.PointConfiguration.projPointOfRingVec`, `PaperLib.PointConfiguration.bitCountBelow`
* `PaperLib.PointConfiguration.ZSqrt3`, `PaperLib.PointConfiguration.QSqrt3`,
  `PaperLib.PointConfiguration.ZPhi`, `PaperLib.PointConfiguration.QSqrt5`,
  `PaperLib.PointConfiguration.toReal3`, `PaperLib.PointConfiguration.toReal5`,
  `PaperLib.PointConfiguration.z3ToQ3`, `PaperLib.PointConfiguration.zPhiToQ5`,
  `PaperLib.PointConfiguration.z3ToReal`, `PaperLib.PointConfiguration.zPhiToReal`

## Main results

* `PaperLib.PointConfiguration.ringHom_comp_ne_zero`,
  `PaperLib.PointConfiguration.projPointOfRingVec_injective`,
  `PaperLib.PointConfiguration.orthogonal_projPointOfRingVec_iff`,
  `PaperLib.PointConfiguration.card_filter_testBit_eq_bitCountBelow`,
  `PaperLib.PointConfiguration.projPointOfRingVec_injective_of_adjMask`,
  `PaperLib.PointConfiguration.isGeomConfig_of_adjMask`,
  `PaperLib.PointConfiguration.isGeomConfig_and_isSelfPolarConfig_of_adjMask`
* `PaperLib.PointConfiguration.not_isSquare_three_rat`,
  `PaperLib.PointConfiguration.not_isSquare_five_rat`,
  `PaperLib.PointConfiguration.toReal3_injective`,
  `PaperLib.PointConfiguration.toReal5_injective`,
  `PaperLib.PointConfiguration.z3ToQ3_injective`,
  `PaperLib.PointConfiguration.zPhiToQ5_injective`,
  `PaperLib.PointConfiguration.z3ToReal_injective`,
  `PaperLib.PointConfiguration.zPhiToReal_injective`
* `PaperLib.PointConfiguration.exists_isGeomConfig_eighteen_four_of_ringHom`,
  `PaperLib.PointConfiguration.exists_isGeomConfig_eighteen_four_real`,
  `PaperLib.PointConfiguration.exists_isGeomConfig_eighteen_four_real_crossRatio_phi`
* `PaperLib.PointConfiguration.exists_isGeomConfig_twentyTwo_four_of_ringHom`,
  `PaperLib.PointConfiguration.exists_isGeomConfig_twentyTwo_four_real`
* `PaperLib.PointConfiguration.exists_isGeomConfig_twentyNine_four_of_ringHom`,
  `PaperLib.PointConfiguration.exists_isGeomConfig_twentyNine_four_real`
* `PaperLib.PointConfiguration.exists_isGeomConfig_thirtyFour_four_of_ringHom`,
  `PaperLib.PointConfiguration.exists_isGeomConfig_thirtyFour_four_real`

## References

* J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations (n_4)* (2013),
  Comput. Geom 46, 532-540.
* M. Cuntz, *(22_4) and (26_4) configurations of lines* (2018), Ars Math. Contemp 14, 157-163.
* B. Grünbaum, *Configurations of Points and Lines* (2009), Graduate Studies in Mathematics 103.
-/

public section

open Finset Projectivization
open scoped LinearAlgebra.Projectivization Matrix Projectivization QuadraticAlgebra

namespace PaperLib.PointConfiguration

/-! ### 1. Generic Bitmask Verification for Ring-Embedded Configurations -/

section BitmaskCriterion

/-- Mapping a nonzero vector in `Fin 3 → R` along an injective ring homomorphism `σ : R →+* K`
produces a nonzero vector in `Fin 3 → K`. -/
theorem ringHom_comp_ne_zero {R K : Type*} [CommRing R] [Field K]
    (σ : R →+* K) (hσ : Function.Injective σ) {v : Fin 3 → R} (hv : v ≠ 0) :
    (σ ∘ v) ≠ 0 :=
  fun h ↦ hv (funext fun r ↦ hσ ((congrFun h r).trans (map_zero σ).symm))

/-- Projective point in `ℙ K (Fin 3 → K)` obtained by pushing `v : Fin 3 → R` along an injective
ring homomorphism `σ : R →+* K`. -/
def projPointOfRingVec {R K : Type*} [CommRing R] [Field K]
    (σ : R →+* K) (hσ : Function.Injective σ) {v : Fin 3 → R} (hv : v ≠ 0) :
    ℙ K (Fin 3 → K) :=
  mk K (σ ∘ v) (ringHom_comp_ne_zero σ hσ hv)

/-- Unfolding formula for `PaperLib.PointConfiguration.projPointOfRingVec`. -/
theorem projPointOfRingVec_apply {R K : Type*} [CommRing R] [Field K]
    (σ : R →+* K) (hσ : Function.Injective σ) {v : Fin 3 → R} (hv : v ≠ 0) :
    projPointOfRingVec σ hσ hv = mk K (σ ∘ v) (ringHom_comp_ne_zero σ hσ hv) := by rfl

/-- Pairwise non-vanishing cross products over `R` imply injectivity of the induced projective
points over any field `K` receiving an injective ring homomorphism `σ : R →+* K`. -/
theorem projPointOfRingVec_injective {R K : Type*} [CommRing R] [Field K]
    (σ : R →+* K) (hσ : Function.Injective σ) {n : ℕ}
    (vec : Fin n → Fin 3 → R) (hvec : ∀ i : Fin n, vec i ≠ 0)
    (hcp : ∀ i j : Fin n, i ≠ j → crossProduct (vec i) (vec j) ≠ 0) :
    Function.Injective (fun i ↦ projPointOfRingVec σ hσ (hvec i)) := by
  intro i j hij
  by_contra hne
  have hcpK : crossProduct (σ ∘ vec i) (σ ∘ vec j) = 0 :=
    (mk_eq_mk_iff_crossProduct_eq_zero _ _).mp hij
  refine hcp i j hne (funext fun r ↦ hσ ?_)
  have hr := congrFun hcpK r
  fin_cases r <;> simpa [crossProduct] using hr

/-- Orthogonality of pushed-forward projective points reduces to dot-product vanishing in `R`. -/
theorem orthogonal_projPointOfRingVec_iff {R K : Type*} [CommRing R] [Field K]
    (σ : R →+* K) (hσ : Function.Injective σ) {u v : Fin 3 → R} (hu : u ≠ 0) (hv : v ≠ 0) :
    (projPointOfRingVec σ hσ hu).orthogonal (projPointOfRingVec σ hσ hv) ↔ u ⬝ᵥ v = 0 := by
  rw [projPointOfRingVec_apply, projPointOfRingVec_apply, orthogonal_mk]
  have hdot : (σ ∘ u) ⬝ᵥ (σ ∘ v) = σ (u ⬝ᵥ v) := by
    simp only [dotProduct, Fin.sum_univ_three, Function.comp_apply, map_add, map_mul]
  rw [hdot, map_eq_zero_iff σ hσ]

/-- Recursive popcount of the lowest `k` bits of a natural-number bitmask. -/
def bitCountBelow (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitCountBelow m k + if m.testBit k then 1 else 0

/-- Base case `bitCountBelow m 0 = 0`. -/
@[simp]
theorem bitCountBelow_zero (m : ℕ) : bitCountBelow m 0 = 0 := by rfl

/-- Step recurrence for `bitCountBelow`. -/
@[simp]
theorem bitCountBelow_succ (m k : ℕ) :
    bitCountBelow m (k + 1) = bitCountBelow m k + if m.testBit k then 1 else 0 := by rfl

/-- Counting `Fin n` elements whose bit is set in `m` equals `bitCountBelow m n`. -/
theorem card_filter_testBit_eq_bitCountBelow (m n : ℕ) :
    #{j : Fin n | m.testBit j.1 = true} = bitCountBelow m n := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, bitCountBelow_succ, ← ih]
    simp

/-- Distinctness of incidence bitmask rows (bounded below `2 ^ n`) implies injectivity of the
induced projective point map `i ↦ projPointOfRingVec σ hσ (hpt0 i)`. -/
theorem projPointOfRingVec_injective_of_adjMask
    {R K : Type*} [CommRing R] [DecidableEq R] [Field K]
    (σ : R →+* K) (hσ : Function.Injective σ) {n : ℕ}
    (ptVec lnVec : Fin n → Fin 3 → R) (adjMask : Fin n → ℕ)
    (hpt0 : ∀ i : Fin n, ptVec i ≠ 0) (hln0 : ∀ j : Fin n, lnVec j ≠ 0)
    (hadj : ∀ i j : Fin n, decide (ptVec i ⬝ᵥ lnVec j = 0) = (adjMask i).testBit j.1)
    (hrow_lt : ∀ i : Fin n, adjMask i < 2 ^ n)
    (hrow_inj : ∀ i₁ i₂ : Fin n, i₁ < i₂ → adjMask i₁ ≠ adjMask i₂) :
    Function.Injective (fun i ↦ projPointOfRingVec σ hσ (hpt0 i)) := by
  intro i₁ i₂ heq
  by_contra hne
  have hmask_ne : adjMask i₁ ≠ adjMask i₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hrow_inj i₁ i₂ hlt
    · exact (hrow_inj i₂ i₁ hgt).symm
  apply hmask_ne
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < n
  · let j : Fin n := ⟨m, hm⟩
    have h1 := orthogonal_projPointOfRingVec_iff σ hσ (hpt0 i₁) (hln0 j)
    have h2 := orthogonal_projPointOfRingVec_iff σ hσ (hpt0 i₂) (hln0 j)
    have horth : (projPointOfRingVec σ hσ (hpt0 i₁)).orthogonal
          (projPointOfRingVec σ hσ (hln0 j)) ↔
        (projPointOfRingVec σ hσ (hpt0 i₂)).orthogonal
          (projPointOfRingVec σ hσ (hln0 j)) := by
      dsimp only at heq
      rw [heq]
    have hdot : ptVec i₁ ⬝ᵥ lnVec j = 0 ↔ ptVec i₂ ⬝ᵥ lnVec j = 0 :=
      h1.symm.trans (horth.trans h2)
    rw [← hadj i₁ j, ← hadj i₂ j]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hdot)
  · have hge : n ≤ m := Nat.le_of_not_lt hm
    have hpow1 : adjMask i₁ < 2 ^ m :=
      lt_of_lt_of_le (hrow_lt i₁) (Nat.pow_le_pow_right (by decide) hge)
    have hpow2 : adjMask i₂ < 2 ^ m :=
      lt_of_lt_of_le (hrow_lt i₂) (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_eq_false_of_lt hpow1, Nat.testBit_eq_false_of_lt hpow2]

/-- **Bitmask criterion for geometric `(n_k)` configurations**: if `ptVec` and `lnVec` over `R`
have nonzero entries and dot-product incidence matching `k`-regular row/column bitmasks `adjMask`
and `colMask` with pairwise distinct rows and columns, then pushing them forward along any
injective `σ : R →+* K` produces a geometric `(n_k)` configuration in `ℙ K (Fin 3 → K)`. -/
theorem isGeomConfig_of_adjMask {R K : Type*} [CommRing R] [DecidableEq R] [Field K]
    (σ : R →+* K) (hσ : Function.Injective σ) {n k : ℕ}
    (ptVec lnVec : Fin n → Fin 3 → R) (adjMask colMask : Fin n → ℕ)
    (hpt0 : ∀ i : Fin n, ptVec i ≠ 0) (hln0 : ∀ j : Fin n, lnVec j ≠ 0)
    (hadj : ∀ i j : Fin n, decide (ptVec i ⬝ᵥ lnVec j = 0) = (adjMask i).testBit j.1)
    (hadj_col : ∀ i j : Fin n, (adjMask i).testBit j.1 = (colMask j).testBit i.1)
    (hrow_lt : ∀ i : Fin n, adjMask i < 2 ^ n)
    (hcol_lt : ∀ j : Fin n, colMask j < 2 ^ n)
    (hrow_inj : ∀ i₁ i₂ : Fin n, i₁ < i₂ → adjMask i₁ ≠ adjMask i₂)
    (hcol_inj : ∀ j₁ j₂ : Fin n, j₁ < j₂ → colMask j₁ ≠ colMask j₂)
    (hrow : ∀ i : Fin n, bitCountBelow (adjMask i) n = k)
    (hcol : ∀ j : Fin n, bitCountBelow (colMask j) n = k) :
    let hpt_inj : Function.Injective (fun i ↦ projPointOfRingVec σ hσ (hpt0 i)) :=
      projPointOfRingVec_injective_of_adjMask σ hσ ptVec lnVec adjMask hpt0 hln0 hadj
        hrow_lt hrow_inj
    let hln_inj : Function.Injective (fun j ↦ projPointOfRingVec σ hσ (hln0 j)) :=
      projPointOfRingVec_injective_of_adjMask σ hσ lnVec ptVec colMask hln0 hpt0
        (fun j i ↦ by rw [dotProduct_comm, hadj i j, hadj_col i j]) hcol_lt hcol_inj
    IsGeomConfig n k
      (Finset.univ.map ⟨fun i ↦ projPointOfRingVec σ hσ (hpt0 i), hpt_inj⟩)
      (Finset.univ.map ⟨fun j ↦ projPointOfRingVec σ hσ (hln0 j), hln_inj⟩) := by
  classical
  intro hpt_inj hln_inj
  refine isGeomConfig_iff.mpr ⟨by simp, by simp, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_map.mp hp with ⟨i, _, rfl⟩
    rw [Finset.filter_map, Finset.card_map]
    refine (congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)).trans
      ((card_filter_testBit_eq_bitCountBelow (adjMask i) n).trans (hrow i))
    exact (orthogonal_projPointOfRingVec_iff σ hσ (hpt0 i) (hln0 j)).trans
      (by rw [← hadj i j, decide_eq_true_eq])
  · intro l hl
    rcases Finset.mem_map.mp hl with ⟨j, _, rfl⟩
    rw [Finset.filter_map, Finset.card_map]
    refine (congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)).trans
      ((card_filter_testBit_eq_bitCountBelow (colMask j) n).trans (hcol j))
    exact (orthogonal_projPointOfRingVec_iff σ hσ (hpt0 i) (hln0 j)).trans
      (by rw [← hadj_col i j, ← hadj i j, decide_eq_true_eq])

/-- **Self-polar bitmask criterion**: when `lnVec = ptVec` and `adjMask` is symmetric in
`isGeomConfig_of_adjMask`, the resulting point configuration `(P, P)` is both a geometric `(n_k)`
configuration and self-polar with respect to the identity matrix. -/
theorem isGeomConfig_and_isSelfPolarConfig_of_adjMask
    {R K : Type*} [CommRing R] [DecidableEq R] [Field K]
    (σ : R →+* K) (hσ : Function.Injective σ) {n k : ℕ}
    (ptVec : Fin n → Fin 3 → R) (adjMask : Fin n → ℕ)
    (hpt0 : ∀ i : Fin n, ptVec i ≠ 0)
    (hadj : ∀ i j : Fin n, decide (ptVec i ⬝ᵥ ptVec j = 0) = (adjMask i).testBit j.1)
    (hsym : ∀ i j : Fin n, (adjMask i).testBit j.1 = (adjMask j).testBit i.1)
    (hrow_lt : ∀ i : Fin n, adjMask i < 2 ^ n)
    (hrow_inj : ∀ i₁ i₂ : Fin n, i₁ < i₂ → adjMask i₁ ≠ adjMask i₂)
    (hrow : ∀ i : Fin n, bitCountBelow (adjMask i) n = k) :
    let hpt_inj : Function.Injective (fun i ↦ projPointOfRingVec σ hσ (hpt0 i)) :=
      projPointOfRingVec_injective_of_adjMask σ hσ ptVec ptVec adjMask hpt0 hpt0 hadj
        hrow_lt hrow_inj
    let P : Finset (ℙ K (Fin 3 → K)) :=
      Finset.univ.map ⟨fun i ↦ projPointOfRingVec σ hσ (hpt0 i), hpt_inj⟩
    IsGeomConfig n k P P ∧ IsPolarMatrixFor (1 : GL (Fin 3) K) P P := by
  classical
  intro hpt_inj P
  exact ⟨isGeomConfig_of_adjMask σ hσ ptVec ptVec adjMask adjMask hpt0 hpt0 hadj hsym
      hrow_lt hrow_lt hrow_inj hrow_inj hrow hrow,
    isPolarMatrixFor_iff.mpr ⟨by simp, by ext p; simp⟩⟩

end BitmaskCriterion

/-! ### 2. Quadratic Rings `ℤ[√3]`, `ℚ(√3)`, `ℤ[φ]`, `ℚ(√5)` and Real Embeddings -/

section QuadraticFields

/-- The quadratic integer ring `ℤ[√3] := QuadraticAlgebra ℤ 3 0`. -/
abbrev ZSqrt3 : Type := QuadraticAlgebra ℤ 3 0

/-- The quadratic number field `ℚ(√3) := QuadraticAlgebra ℚ 3 0`. -/
abbrev QSqrt3 : Type := QuadraticAlgebra ℚ 3 0

/-- The golden-ratio integer ring `ℤ[φ] := QuadraticAlgebra ℤ 1 1` where `φ² = 1 + φ`. -/
abbrev ZPhi : Type := QuadraticAlgebra ℤ 1 1

/-- The quadratic number field `ℚ(√5) := QuadraticAlgebra ℚ 5 0`. -/
abbrev QSqrt5 : Type := QuadraticAlgebra ℚ 5 0

private lemma not_isSquare_prime_rat (p : ℕ) (hp : Nat.Prime p) : ¬ IsSquare (p : ℚ) := by
  rintro ⟨r, hr⟩
  have hq : (p : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 := by
    have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hsq : (p : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * ((r.num : ℚ) / (r.den : ℚ)) := by
      rw [Rat.num_div_den]; exact hr
    field_simp [hd] at hsq
    linarith
  have hzi : (p : ℤ) * (r.den : ℤ) ^ 2 = r.num ^ 2 := by exact_mod_cast hq
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_num : (p : ℤ) ∣ r.num := hp_prime.dvd_of_dvd_pow ⟨(r.den : ℤ) ^ 2, hzi.symm⟩
  rcases hp_dvd_num with ⟨k, hk⟩
  have hde : (r.den : ℤ) ^ 2 = (p : ℤ) * k ^ 2 := by
    have hpk : (p : ℤ) * (r.den : ℤ) ^ 2 = (p : ℤ) * ((p : ℤ) * k ^ 2) := by
      rw [hzi, hk]; ring
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) hpk
  have hp_dvd_den : (p : ℕ) ∣ r.den :=
    Int.natCast_dvd_natCast.mp (hp_prime.dvd_of_dvd_pow ⟨k ^ 2, hde⟩)
  have hp_dvd_na : p ∣ r.num.natAbs := Int.natCast_dvd.mp ⟨k, hk⟩
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_na hp_dvd_den)

/-- `3` is not a square in `ℚ`. -/
theorem not_isSquare_three_rat : ¬ IsSquare (3 : ℚ) :=
  not_isSquare_prime_rat 3 (by norm_num)

/-- `5` is not a square in `ℚ`. -/
theorem not_isSquare_five_rat : ¬ IsSquare (5 : ℚ) :=
  not_isSquare_prime_rat 5 (by norm_num)

local instance instFactNotIsSquareThreeRat_qfc : Fact (¬ IsSquare (3 : ℚ)) :=
  ⟨not_isSquare_three_rat⟩

local instance instFactNotIsSquareFiveRat_qfc : Fact (¬ IsSquare (5 : ℚ)) :=
  ⟨not_isSquare_five_rat⟩

/-- Real field embedding `toReal3 : QSqrt3 →+* ℝ` sending `a + b ω ↦ a + b √3`. -/
noncomputable def toReal3 : QSqrt3 →+* ℝ :=
  (QuadraticAlgebra.lift
    ⟨Real.sqrt 3, by simp [Algebra.smul_def, ← sq]⟩).toRingHom

/-- Coordinate formula for `toReal3`. -/
@[simp]
theorem toReal3_mk (a b : ℚ) : toReal3 ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 3 := by
  change (a : ℚ) • (1 : ℝ) + (b : ℚ) • Real.sqrt 3 = _
  simp [Rat.smul_def]

/-- `toReal3 : QSqrt3 →+* ℝ` is injective (since `QSqrt3` is a field). -/
theorem toReal3_injective : Function.Injective toReal3 :=
  RingHom.injective toReal3

/-- Real field embedding `toReal5 : QSqrt5 →+* ℝ` sending `a + b ω ↦ a + b √5`. -/
noncomputable def toReal5 : QSqrt5 →+* ℝ :=
  (QuadraticAlgebra.lift
    ⟨Real.sqrt 5, by simp [Algebra.smul_def, ← sq]⟩).toRingHom

/-- Coordinate formula for `toReal5`. -/
@[simp]
theorem toReal5_mk (a b : ℚ) : toReal5 ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
  change (a : ℚ) • (1 : ℝ) + (b : ℚ) • Real.sqrt 5 = _
  simp [Rat.smul_def]

/-- `toReal5 : QSqrt5 →+* ℝ` is injective (since `QSqrt5` is a field). -/
theorem toReal5_injective : Function.Injective toReal5 :=
  RingHom.injective toReal5

/-- Canonical ring embedding `z3ToQ3 : ZSqrt3 →+* QSqrt3`. -/
def z3ToQ3 : ZSqrt3 →+* QSqrt3 where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Coordinate formula for `z3ToQ3`. -/
@[simp]
theorem z3ToQ3_mk (a b : ℤ) : z3ToQ3 ⟨a, b⟩ = ⟨a, b⟩ := by rfl

/-- `z3ToQ3 : ZSqrt3 →+* QSqrt3` is injective. -/
theorem z3ToQ3_injective : Function.Injective z3ToQ3 := fun _ _ h ↦ by
  ext
  · exact Int.cast_injective (congrArg QuadraticAlgebra.re h)
  · exact Int.cast_injective (congrArg QuadraticAlgebra.im h)

/-- Canonical ring embedding `zPhiToQ5 : ZPhi →+* QSqrt5` sending `a + b φ ↦ (a + b/2) + (b/2) √5`.
-/
def zPhiToQ5 : ZPhi →+* QSqrt5 where
  toFun z := ⟨(z.re : ℚ) + (z.im : ℚ) / 2, (z.im : ℚ) / 2⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp <;> ring

/-- Coordinate formula for `zPhiToQ5`. -/
@[simp]
theorem zPhiToQ5_mk (a b : ℤ) :
    zPhiToQ5 ⟨a, b⟩ = ⟨(a : ℚ) + (b : ℚ) / 2, (b : ℚ) / 2⟩ := by rfl

/-- `zPhiToQ5 : ZPhi →+* QSqrt5` is injective. -/
theorem zPhiToQ5_injective : Function.Injective zPhiToQ5 := fun x y h ↦ by
  have him : (x.im : ℚ) / 2 = (y.im : ℚ) / 2 := by
    simpa [zPhiToQ5] using congrArg QuadraticAlgebra.im h
  have himQ : (x.im : ℚ) = (y.im : ℚ) := by linarith
  have him' : x.im = y.im := Int.cast_injective himQ
  have hre : (x.re : ℚ) + (x.im : ℚ) / 2 = (y.re : ℚ) + (y.im : ℚ) / 2 := by
    simpa [zPhiToQ5] using congrArg QuadraticAlgebra.re h
  have hreQ : (x.re : ℚ) = (y.re : ℚ) := by linarith
  have hre' : x.re = y.re := Int.cast_injective hreQ
  exact QuadraticAlgebra.ext hre' him'

/-- Composite ring embedding `z3ToReal : ZSqrt3 →+* ℝ` sending `a + b √3 ↦ a + b √3`. -/
noncomputable def z3ToReal : ZSqrt3 →+* ℝ := toReal3.comp z3ToQ3

/-- Coordinate formula for `z3ToReal`. -/
@[simp]
theorem z3ToReal_mk (a b : ℤ) : z3ToReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 3 := by
  simp [z3ToReal]

/-- `z3ToReal : ZSqrt3 →+* ℝ` is injective. -/
theorem z3ToReal_injective : Function.Injective z3ToReal :=
  toReal3_injective.comp z3ToQ3_injective

/-- Composite ring embedding `zPhiToReal : ZPhi →+* ℝ` sending
`a + b φ ↦ a + b * ((1 + √5) / 2)`. -/
noncomputable def zPhiToReal : ZPhi →+* ℝ := toReal5.comp zPhiToQ5

/-- Coordinate formula for `zPhiToReal`. -/
@[simp]
theorem zPhiToReal_mk (a b : ℤ) :
    zPhiToReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * ((1 + Real.sqrt 5) / 2) := by
  simp only [zPhiToReal, RingHom.comp_apply, zPhiToQ5_mk, toReal5_mk]
  push_cast
  ring

/-- `zPhiToReal : ZPhi →+* ℝ` is injective. -/
theorem zPhiToReal_injective : Function.Injective zPhiToReal :=
  toReal5_injective.comp zPhiToQ5_injective

private def dotZPhiBool (u v : Fin 3 → ZPhi) : Bool :=
  (u 0).re * (v 0).re + (u 0).im * (v 0).im +
    ((u 1).re * (v 1).re + (u 1).im * (v 1).im) +
    ((u 2).re * (v 2).re + (u 2).im * (v 2).im) == 0 &&
  (u 0).re * (v 0).im + (u 0).im * (v 0).re + (u 0).im * (v 0).im +
    ((u 1).re * (v 1).im + (u 1).im * (v 1).re + (u 1).im * (v 1).im) +
    ((u 2).re * (v 2).im + (u 2).im * (v 2).re + (u 2).im * (v 2).im) == 0

private lemma dotZPhiBool_eq_decide (u v : Fin 3 → ZPhi) :
    dotZPhiBool u v = decide (u ⬝ᵥ v = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [dotZPhiBool, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    dotProduct, Fin.sum_univ_three, QuadraticAlgebra.ext_iff,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, one_mul]

private def dotZ3Bool (u v : Fin 3 → ZSqrt3) : Bool :=
  (u 0).re * (v 0).re + 3 * (u 0).im * (v 0).im +
    ((u 1).re * (v 1).re + 3 * (u 1).im * (v 1).im) +
    ((u 2).re * (v 2).re + 3 * (u 2).im * (v 2).im) == 0 &&
  (u 0).re * (v 0).im + (u 0).im * (v 0).re +
    ((u 1).re * (v 1).im + (u 1).im * (v 1).re) +
    ((u 2).re * (v 2).im + (u 2).im * (v 2).re) == 0

private lemma dotZ3Bool_eq_decide (u v : Fin 3 → ZSqrt3) :
    dotZ3Bool u v = decide (u ⬝ᵥ v = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [dotZ3Bool, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    dotProduct, Fin.sum_univ_three, QuadraticAlgebra.ext_iff,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, zero_mul, add_zero]

end QuadraticFields

/-! ### 3. Self-Polar `(18_4)` Configuration Over `ℚ(√5)` and Cross-Ratio `φ` -/

section Config18

private def pointVec18Z : Fin 18 → Fin 3 → ZPhi :=
  ![ ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩],
     ![⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩],
     ![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩],
     ![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩],
     ![⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩],
     ![⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩],
     ![⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩],
     ![⟨0, -1⟩, ⟨1, 1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
     ![⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩],
     ![⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩] ]

private def adjMask18 : Fin 18 → ℕ :=
  ![78336, 156672, 55296, 33984, 67968, 131904, 10280, 16920, 5168,
    16545, 4362, 8276, 1285, 2115, 646, 196620, 163857, 98338]

private lemma pointVec18Z_ne_zero : ∀ i : Fin 18, pointVec18Z i ≠ 0 := by decide

private lemma dotZPhiBool_18 :
    ∀ i j : Fin 18, dotZPhiBool (pointVec18Z i) (pointVec18Z j) = (adjMask18 i).testBit j.1 := by
  decide

private lemma dotProduct_pointVec18Z_eq_adjMask18 (i j : Fin 18) :
    decide (pointVec18Z i ⬝ᵥ pointVec18Z j = 0) = (adjMask18 i).testBit j.1 := by
  rw [← dotZPhiBool_eq_decide, dotZPhiBool_18]

private lemma adjMask18_symm :
    ∀ i j : Fin 18, (adjMask18 i).testBit j.1 = (adjMask18 j).testBit i.1 := by decide

private lemma adjMask18_lt : ∀ i : Fin 18, adjMask18 i < 2 ^ 18 := by decide

private lemma adjMask18_inj : ∀ i₁ i₂ : Fin 18, i₁ < i₂ → adjMask18 i₁ ≠ adjMask18 i₂ := by decide

private lemma adjMask18_deg : ∀ i : Fin 18, bitCountBelow (adjMask18 i) 18 = 4 := by decide

/-- Existence of a self-polar geometric `(18_4)` configuration over any field `K` receiving an
injective homomorphism from `ℤ[φ]`. -/
theorem exists_isGeomConfig_eighteen_four_of_ringHom {K : Type*} [Field K]
    (σ : ZPhi →+* K) (hσ : Function.Injective σ) :
    ∃ P : Finset (ℙ K (Fin 3 → K)), IsGeomConfig 18 4 P P ∧ IsSelfPolarConfig P P := by
  have h := isGeomConfig_and_isSelfPolarConfig_of_adjMask σ hσ pointVec18Z adjMask18
    pointVec18Z_ne_zero dotProduct_pointVec18Z_eq_adjMask18 adjMask18_symm
    adjMask18_lt adjMask18_inj adjMask18_deg
  exact ⟨_, h.1, ⟨1, h.2⟩⟩

/-- Existence of a geometric `(18_4)` configuration in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem exists_isGeomConfig_eighteen_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 18 4 P L := by
  obtain ⟨P, hcfg, -⟩ :=
    exists_isGeomConfig_eighteen_four_of_ringHom zPhiToReal zPhiToReal_injective
  exact ⟨P, P, hcfg⟩

/-- The self-polar `(18_4)` configuration over `ℝ` admits a point `p₀ ∈ P` whose four incident
configuration lines in `P` have collinear cross-ratio equal to the golden ratio `(1 + √5) / 2`. -/
theorem exists_isGeomConfig_eighteen_four_real_crossRatio_phi :
    ∃ (P : Finset (ℙ ℝ (Fin 3 → ℝ))) (p₀ : ℙ ℝ (Fin 3 → ℝ))
      (ℓ : Fin 4 → ℙ ℝ (Fin 3 → ℝ)),
      IsGeomConfig 18 4 P P ∧ IsSelfPolarConfig P P ∧ p₀ ∈ P ∧ Function.Injective ℓ ∧
      (∀ i, ℓ i ∈ P ∧ p₀.orthogonal (ℓ i)) ∧
      lineCrossRatio (finrank_submodule_dualLine p₀) (ℓ 0) (ℓ 1) (ℓ 2) (ℓ 3) =
        (((1 + Real.sqrt 5) / 2 : ℝ) : OnePoint ℝ) := by
  let pt : Fin 18 → ℙ ℝ (Fin 3 → ℝ) :=
    fun i ↦ projPointOfRingVec zPhiToReal zPhiToReal_injective (pointVec18Z_ne_zero i)
  have hpt_inj : Function.Injective pt :=
    projPointOfRingVec_injective_of_adjMask zPhiToReal zPhiToReal_injective
      pointVec18Z pointVec18Z adjMask18 pointVec18Z_ne_zero pointVec18Z_ne_zero
      dotProduct_pointVec18Z_eq_adjMask18 adjMask18_lt adjMask18_inj
  let ptEmb : Fin 18 ↪ ℙ ℝ (Fin 3 → ℝ) := ⟨pt, hpt_inj⟩
  let P : Finset (ℙ ℝ (Fin 3 → ℝ)) := Finset.univ.map ptEmb
  have h18 := isGeomConfig_and_isSelfPolarConfig_of_adjMask zPhiToReal zPhiToReal_injective
    pointVec18Z adjMask18 pointVec18Z_ne_zero dotProduct_pointVec18Z_eq_adjMask18 adjMask18_symm
    adjMask18_lt adjMask18_inj adjMask18_deg
  let idx : Fin 4 → Fin 18 := ![9, 13, 16, 12]
  have hidx_inj : Function.Injective idx := by decide
  let ℓ : Fin 4 → ℙ ℝ (Fin 3 → ℝ) := fun i ↦ pt (idx i)
  have hℓ_inj : Function.Injective ℓ := hpt_inj.comp hidx_inj
  have hinc : ∀ i : Fin 4, ℓ i ∈ P ∧ (pt 0).orthogonal (ℓ i) := fun i ↦ by
    refine ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [orthogonal_projPointOfRingVec_iff,
      ← decide_eq_true_eq (p := pointVec18Z 0 ⬝ᵥ pointVec18Z (idx i) = 0),
      ← dotZPhiBool_eq_decide]
    fin_cases i <;> decide
  have hnot : (mk ℝ (Pi.single 2 (1 : ℝ))
      (fun h ↦ by simpa using congrFun h 2)) ∉ dualLine (pt 0) := by
    dsimp only [pt]
    rw [mem_dualLine_iff, orthogonal_comm, projPointOfRingVec_apply, orthogonal_mk]
    simp [dotProduct, Pi.single_apply, pointVec18Z]
  have hinj := injOn_projFinTwo_dualLine (a := pt 0) (c₁ := 0) (c₂ := 1) (c₃ := 2)
    (by decide) (by decide) (by decide) hnot
  let vZ : Fin 4 → Fin 3 → ZPhi := fun i ↦ pointVec18Z (idx i)
  let vR : Fin 4 → Fin 3 → ℝ := fun i ↦ zPhiToReal ∘ vZ i
  have hvR : ∀ i : Fin 4, vR i ≠ 0 := fun i ↦
    ringHom_comp_ne_zero zPhiToReal zPhiToReal_injective (pointVec18Z_ne_zero (idx i))
  have hmk_eq : ∀ i : Fin 4, mk ℝ (vR i) (hvR i) = ℓ i := fun i ↦ by
    dsimp only [ℓ, pt, vR, vZ]
    rw [projPointOfRingVec_apply]
  have hvmem : ∀ i : Fin 4, vR i ∈ (dualLine (pt 0)).submodule := fun i ↦
    (Subspace.mem_submodule_iff (dualLine (pt 0)) (hvR i)).mpr
      (hmk_eq i ▸ mem_dualLine_iff.mpr (orthogonal_comm.mp (hinc i).2))
  let wZ : Fin 4 → Fin 2 → ZPhi := fun i r ↦ vZ i r.castSucc
  let wR : Fin 4 → Fin 2 → ℝ := fun i ↦ ![vR i 0, vR i 1]
  have hwR_eq : ∀ i : Fin 4, wR i = zPhiToReal ∘ wZ i := fun i ↦ by
    ext r; fin_cases r <;> rfl
  have hwR_ne : ∀ i : Fin 4, wR i ≠ 0 := fun i h ↦ by
    fin_cases i
    · have h0 := congrFun h 0; simp [wR, vR, vZ, idx, pointVec18Z] at h0
    · have h1 := congrFun h 1; simp [wR, vR, vZ, idx, pointVec18Z] at h1
    · have h1 := congrFun h 1; simp [wR, vR, vZ, idx, pointVec18Z] at h1
    · have h0 := congrFun h 0; simp [wR, vR, vZ, idx, pointVec18Z] at h0
  have hdet_map : ∀ i j : Fin 4,
      detFinTwo (wR i) (wR j) = zPhiToReal (detFinTwo (wZ i) (wZ j)) := fun i j ↦ by
    rw [hwR_eq i, hwR_eq j]
    simp [detFinTwo_def, map_sub, map_mul]
  have hdenZ : detFinTwo (wZ 0) (wZ 3) * detFinTwo (wZ 1) (wZ 2) = ⟨-4, -8⟩ := by
    simp only [detFinTwo_def]
    decide
  have hnumZ : detFinTwo (wZ 0) (wZ 2) * detFinTwo (wZ 1) (wZ 3) = ⟨-8, -12⟩ := by
    simp only [detFinTwo_def]
    decide
  have hmulZ : (⟨0, 1⟩ : ZPhi) * ⟨-4, -8⟩ = ⟨-8, -12⟩ := by decide
  have hden_val : detFinTwo (wR 0) (wR 3) * detFinTwo (wR 1) (wR 2) =
      zPhiToReal ⟨-4, -8⟩ := by
    rw [hdet_map, hdet_map, ← map_mul zPhiToReal, hdenZ]
  have hden_ne : detFinTwo (wR 0) (wR 3) * detFinTwo (wR 1) (wR 2) ≠ 0 := by
    rw [hden_val, zPhiToReal_mk]
    have hsqrt : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have hnum_val : detFinTwo (wR 0) (wR 2) * detFinTwo (wR 1) (wR 3) =
      ((1 + Real.sqrt 5) / 2) * (detFinTwo (wR 0) (wR 3) * detFinTwo (wR 1) (wR 2)) := by
    rw [hdet_map, hdet_map, ← map_mul zPhiToReal, hnumZ, hden_val]
    have hphi : zPhiToReal ⟨0, 1⟩ = (1 + Real.sqrt 5) / 2 := by simp
    rw [← hphi, ← map_mul zPhiToReal, hmulZ]
  refine ⟨P, pt 0, ℓ, h18.1, ⟨1, h18.2⟩, Finset.mem_map_of_mem _ (Finset.mem_univ _), hℓ_inj,
    hinc, ?_⟩
  rw [← hmk_eq 0, ← hmk_eq 1, ← hmk_eq 2, ← hmk_eq 3]
  rw [lineCrossRatio_proj_finTwo (finrank_submodule_dualLine (pt 0)) 0 1 hinj
      (hvR 0) (hvR 1) (hvR 2) (hvR 3) (hvmem 0) (hvmem 1) (hvmem 2) (hvmem 3)
      (hwR_ne 0) (hwR_ne 1) (hwR_ne 2) (hwR_ne 3),
    crossRatio_mk_eq_coe_of_ne_zero (hwR_ne 0) (hwR_ne 1) (hwR_ne 2) (hwR_ne 3) hden_ne]
  congr 1
  exact (div_eq_iff hden_ne).mpr hnum_val

end Config18

/-! ### 4. The Klein-Symmetric `(22_4)` Configuration `T_3` Over `ℚ(√3)` -/

section Config22

private def pointVecT3Z : Fin 22 → Fin 3 → ZSqrt3 :=
  ![ ![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩],
     ![⟨0, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩],
     ![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, -1⟩],
     ![⟨3, 0⟩, ⟨0, 0⟩, ⟨-3, 1⟩],
     ![⟨3, 0⟩, ⟨-3, 1⟩, ⟨0, 0⟩],
     ![⟨3, 0⟩, ⟨3, -1⟩, ⟨0, 0⟩],
     ![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
     ![⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩],
     ![⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨2, -1⟩, ⟨2, -1⟩],
     ![⟨1, 0⟩, ⟨-2, 1⟩, ⟨-2, 1⟩],
     ![⟨-1, 0⟩, ⟨2, -1⟩, ⟨-2, 1⟩],
     ![⟨-1, 0⟩, ⟨-2, 1⟩, ⟨2, -1⟩],
     ![⟨3, 0⟩, ⟨-3, 2⟩, ⟨3, 0⟩],
     ![⟨3, 0⟩, ⟨3, -2⟩, ⟨-3, 0⟩],
     ![⟨-3, 0⟩, ⟨-3, 2⟩, ⟨-3, 0⟩],
     ![⟨-3, 0⟩, ⟨3, -2⟩, ⟨3, 0⟩],
     ![⟨3, 0⟩, ⟨6, -3⟩, ⟨0, -1⟩],
     ![⟨3, 0⟩, ⟨-6, 3⟩, ⟨0, 1⟩],
     ![⟨-3, 0⟩, ⟨6, -3⟩, ⟨0, 1⟩],
     ![⟨-3, 0⟩, ⟨-6, 3⟩, ⟨0, -1⟩] ]

private def lineVecT3Z : Fin 22 → Fin 3 → ZSqrt3 :=
  ![ ![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩],
     ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
     ![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, 0⟩],
     ![⟨1, 0⟩, ⟨2, 1⟩, ⟨0, 0⟩],
     ![⟨2, 0⟩, ⟨9, 5⟩, ⟨-3, -1⟩],
     ![⟨2, 0⟩, ⟨-9, -5⟩, ⟨3, 1⟩],
     ![⟨-2, 0⟩, ⟨9, 5⟩, ⟨3, 1⟩],
     ![⟨-2, 0⟩, ⟨-9, -5⟩, ⟨-3, -1⟩],
     ![⟨2, 0⟩, ⟨3, 1⟩, ⟨-3, 1⟩],
     ![⟨2, 0⟩, ⟨-3, -1⟩, ⟨3, -1⟩],
     ![⟨-2, 0⟩, ⟨3, 1⟩, ⟨3, -1⟩],
     ![⟨-2, 0⟩, ⟨-3, -1⟩, ⟨-3, 1⟩],
     ![⟨2, 0⟩, ⟨1, 1⟩, ⟨-3, -1⟩],
     ![⟨2, 0⟩, ⟨-1, -1⟩, ⟨3, 1⟩],
     ![⟨-2, 0⟩, ⟨1, 1⟩, ⟨3, 1⟩],
     ![⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-3, -1⟩],
     ![⟨2, 0⟩, ⟨3, 1⟩, ⟨-1, -1⟩],
     ![⟨2, 0⟩, ⟨-3, -1⟩, ⟨1, 1⟩],
     ![⟨-2, 0⟩, ⟨3, 1⟩, ⟨1, 1⟩],
     ![⟨-2, 0⟩, ⟨-3, -1⟩, ⟨-1, -1⟩] ]

private def adjMaskT3 : Fin 22 → ℕ :=
  ![3264, 13056, 82240, 164480, 2368512, 1579008, 540677, 294921, 2162694, 1179658, 1114129,
    2228257, 278562, 557074, 266308, 532616, 1049860, 2099720, 133392, 67104, 41056, 20624]

private def colMaskT3 : Fin 22 → ℕ :=
  ![3264, 13056, 82240, 164480, 2368512, 1579008, 1064965, 2129929, 327686, 655370, 589841,
    393249, 2113570, 1081362, 2101316, 1056904, 525572, 264712, 20624, 41056, 67104, 133392]

private lemma pointVecT3Z_ne_zero : ∀ i : Fin 22, pointVecT3Z i ≠ 0 := by decide

private lemma lineVecT3Z_ne_zero : ∀ i : Fin 22, lineVecT3Z i ≠ 0 := by decide

private lemma dotZ3Bool_T3 :
    ∀ i j : Fin 22, dotZ3Bool (pointVecT3Z i) (lineVecT3Z j) = (adjMaskT3 i).testBit j.1 := by
  decide

private lemma dotProduct_T3Z_eq_adjMaskT3 (i j : Fin 22) :
    decide (pointVecT3Z i ⬝ᵥ lineVecT3Z j = 0) = (adjMaskT3 i).testBit j.1 := by
  rw [← dotZ3Bool_eq_decide, dotZ3Bool_T3]

private lemma adjMaskT3_col :
    ∀ i j : Fin 22, (adjMaskT3 i).testBit j.1 = (colMaskT3 j).testBit i.1 := by decide

private lemma adjMaskT3_lt : ∀ i : Fin 22, adjMaskT3 i < 2 ^ 22 := by decide

private lemma colMaskT3_lt : ∀ j : Fin 22, colMaskT3 j < 2 ^ 22 := by decide

private lemma adjMaskT3_inj : ∀ i₁ i₂ : Fin 22, i₁ < i₂ → adjMaskT3 i₁ ≠ adjMaskT3 i₂ := by decide

private lemma colMaskT3_inj : ∀ j₁ j₂ : Fin 22, j₁ < j₂ → colMaskT3 j₁ ≠ colMaskT3 j₂ := by decide

private lemma adjMaskT3_row_deg : ∀ i : Fin 22, bitCountBelow (adjMaskT3 i) 22 = 4 := by decide

private lemma colMaskT3_col_deg : ∀ j : Fin 22, bitCountBelow (colMaskT3 j) 22 = 4 := by decide

/-- Existence of the geometric `(22_4)` configuration `T_3` over any field `K` receiving an
injective homomorphism from `ℤ[√3]`. -/
theorem exists_isGeomConfig_twentyTwo_four_of_ringHom {K : Type*} [Field K]
    (σ : ZSqrt3 →+* K) (hσ : Function.Injective σ) :
    ∃ P L : Finset (ℙ K (Fin 3 → K)), IsGeomConfig 22 4 P L :=
  ⟨_, _, isGeomConfig_of_adjMask σ hσ pointVecT3Z lineVecT3Z adjMaskT3 colMaskT3
    pointVecT3Z_ne_zero lineVecT3Z_ne_zero dotProduct_T3Z_eq_adjMaskT3 adjMaskT3_col
    adjMaskT3_lt colMaskT3_lt adjMaskT3_inj colMaskT3_inj adjMaskT3_row_deg colMaskT3_col_deg⟩

/-- Existence of a geometric `(22_4)` configuration in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem exists_isGeomConfig_twentyTwo_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 22 4 P L :=
  exists_isGeomConfig_twentyTwo_four_of_ringHom z3ToReal z3ToReal_injective

end Config22

/-! ### 5. Self-Polar `(29_4)` Configuration Over `ℚ(√3)` -/

section Config29

private def pointVec29Z : Fin 29 → Fin 3 → ZSqrt3 :=
  ![ ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
     ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
     ![⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩],
     ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩],
     ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩],
     ![⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩],
     ![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩],
     ![⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩],
     ![⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩],
     ![⟨2, 0⟩, ⟨1, 1⟩, ⟨3, 1⟩],
     ![⟨2, 0⟩, ⟨1, 1⟩, ⟨-3, -1⟩],
     ![⟨2, 0⟩, ⟨-1, -1⟩, ⟨3, 1⟩],
     ![⟨2, 0⟩, ⟨-1, -1⟩, ⟨-3, -1⟩],
     ![⟨2, 0⟩, ⟨3, 1⟩, ⟨1, 1⟩],
     ![⟨2, 0⟩, ⟨3, 1⟩, ⟨-1, -1⟩],
     ![⟨2, 0⟩, ⟨-3, -1⟩, ⟨1, 1⟩],
     ![⟨2, 0⟩, ⟨-3, -1⟩, ⟨-1, -1⟩],
     ![⟨2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩],
     ![⟨2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩],
     ![⟨2, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩],
     ![⟨2, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩],
     ![⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩],
     ![⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩],
     ![⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩],
     ![⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩],
     ![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩],
     ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩] ]

private def adjMask29 : Fin 29 → ℕ :=
  ![30, 3089, 4617, 49157, 73731, 1392640, 696320, 25171968, 6292992, 75497732, 50331906,
    270532738, 138412164, 134479952, 268566568, 34603080, 67633200, 83902528, 41951264, 272695360,
    136347680, 135268608, 268964096, 33817216, 67241088, 8684544, 16974336, 3158016, 4737024]

private lemma pointVec29Z_ne_zero : ∀ i : Fin 29, pointVec29Z i ≠ 0 := by decide

private lemma dotZ3Bool_29 :
    ∀ i j : Fin 29, dotZ3Bool (pointVec29Z i) (pointVec29Z j) = (adjMask29 i).testBit j.1 := by
  decide

private lemma dotProduct_pointVec29Z_eq_adjMask29 (i j : Fin 29) :
    decide (pointVec29Z i ⬝ᵥ pointVec29Z j = 0) = (adjMask29 i).testBit j.1 := by
  rw [← dotZ3Bool_eq_decide, dotZ3Bool_29]

private lemma adjMask29_symm :
    ∀ i j : Fin 29, (adjMask29 i).testBit j.1 = (adjMask29 j).testBit i.1 := by decide

private lemma adjMask29_lt : ∀ i : Fin 29, adjMask29 i < 2 ^ 29 := by decide

private lemma adjMask29_inj : ∀ i₁ i₂ : Fin 29, i₁ < i₂ → adjMask29 i₁ ≠ adjMask29 i₂ := by decide

private lemma adjMask29_deg : ∀ i : Fin 29, bitCountBelow (adjMask29 i) 29 = 4 := by decide

/-- Existence of a self-polar geometric `(29_4)` configuration over any field `K` receiving an
injective homomorphism from `ℤ[√3]`. -/
theorem exists_isGeomConfig_twentyNine_four_of_ringHom {K : Type*} [Field K]
    (σ : ZSqrt3 →+* K) (hσ : Function.Injective σ) :
    ∃ P : Finset (ℙ K (Fin 3 → K)), IsGeomConfig 29 4 P P ∧ IsSelfPolarConfig P P := by
  have h := isGeomConfig_and_isSelfPolarConfig_of_adjMask σ hσ pointVec29Z adjMask29
    pointVec29Z_ne_zero dotProduct_pointVec29Z_eq_adjMask29 adjMask29_symm
    adjMask29_lt adjMask29_inj adjMask29_deg
  exact ⟨_, h.1, ⟨1, h.2⟩⟩

/-- Existence of a geometric `(29_4)` configuration in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem exists_isGeomConfig_twentyNine_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 29 4 P L := by
  obtain ⟨P, hcfg, -⟩ := exists_isGeomConfig_twentyNine_four_of_ringHom z3ToReal z3ToReal_injective
  exact ⟨P, P, hcfg⟩

end Config29

/-! ### 6. Glued `(34_4)` Configuration Over `ℚ(√5)` -/

section Config34

private def pointVec34Z : Fin 34 → Fin 3 → ZPhi :=
  ![ ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩],
     ![⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩],
     ![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩],
     ![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩],
     ![⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩],
     ![⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩],
     ![⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩],
     ![⟨0, -1⟩, ⟨1, 1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
     ![⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩],
     ![⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩],
     ![⟨0, -3⟩, ⟨-3, 0⟩, ⟨12, -6⟩],
     ![⟨-3, 3⟩, ⟨0, -5⟩, ⟨-8, 6⟩],
     ![⟨6, 0⟩, ⟨-2, -2⟩, ⟨0, -2⟩],
     ![⟨0, -3⟩, ⟨3, 0⟩, ⟨-12, 6⟩],
     ![⟨3, -3⟩, ⟨0, -1⟩, ⟨-4, 6⟩],
     ![⟨0, -3⟩, ⟨-5, -2⟩, ⟨12, -8⟩],
     ![⟨-3, 0⟩, ⟨-3, -5⟩, ⟨4, 0⟩],
     ![⟨-3, 3⟩, ⟨-2, -7⟩, ⟨-8, 4⟩],
     ![⟨6, 3⟩, ⟨-5, -2⟩, ⟨12, -8⟩],
     ![⟨-3, 0⟩, ⟨3, 1⟩, ⟨-8, 0⟩],
     ![⟨-3, -3⟩, ⟨2, 1⟩, ⟨-4, 8⟩],
     ![⟨-6, -3⟩, ⟨-1, 2⟩, ⟨12, -4⟩],
     ![⟨-3, 6⟩, ⟨-3, -5⟩, ⟨4, 0⟩],
     ![⟨-3, 3⟩, ⟨-2, -1⟩, ⟨4, -8⟩],
     ![⟨0, 3⟩, ⟨-1, 2⟩, ⟨12, -4⟩],
     ![⟨-3, 6⟩, ⟨3, 1⟩, ⟨-8, 0⟩],
     ![⟨-3, -3⟩, ⟨2, 7⟩, ⟨8, -4⟩] ]

private def lineVec34Z : Fin 34 → Fin 3 → ZPhi :=
  ![ ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩],
     ![⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩],
     ![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩],
     ![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩],
     ![⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩],
     ![⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
     ![⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩],
     ![⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩],
     ![⟨0, -1⟩, ⟨1, 1⟩, ⟨1, 0⟩],
     ![⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
     ![⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩],
     ![⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩],
     ![⟨12, 6⟩, ⟨42, -18⟩, ⟨9, -6⟩],
     ![⟨0, 0⟩, ⟨36, -12⟩, ⟨3, -6⟩],
     ![⟨6, -12⟩, ⟨36, -18⟩, ⟨9, 0⟩],
     ![⟨12, 6⟩, ⟨30, -18⟩, ⟨9, 6⟩],
     ![⟨0, 0⟩, ⟨-36, 24⟩, ⟨-15, -6⟩],
     ![⟨6, 18⟩, ⟨-30, 36⟩, ⟨0, 12⟩],
     ![⟨12, 6⟩, ⟨78, -30⟩, ⟨12, -12⟩],
     ![⟨-6, 12⟩, ⟨-36, 42⟩, ⟨-6, 12⟩],
     ![⟨-6, -18⟩, ⟨6, 0⟩, ⟨0, -6⟩],
     ![⟨12, 6⟩, ⟨66, -42⟩, ⟨24, 12⟩],
     ![⟨-6, 12⟩, ⟨-72, 42⟩, ⟨-24, -6⟩],
     ![⟨6, 18⟩, ⟨6, 0⟩, ⟨0, -6⟩],
     ![⟨-12, -6⟩, ⟨6, 6⟩, ⟨-6, -12⟩],
     ![⟨-6, 12⟩, ⟨-36, 30⟩, ⟨6, 24⟩],
     ![⟨-6, -18⟩, ⟨42, -36⟩, ⟨0, -24⟩],
     ![⟨-12, -6⟩, ⟨-6, -6⟩, ⟨6, 12⟩],
     ![⟨-6, 12⟩, ⟨-72, 30⟩, ⟨-12, 6⟩] ]

private def adjMask34 : Fin 34 → ℕ :=
  ![78336, 27648, 16992, 33984, 65952, 5140, 8460, 2584, 33562704, 2181, 4138, 268436098,
    536871969, 323, 98310, 4295049224, 49169, 10267656192, 3623878656, 2227175424, 4454350848,
    8644460544, 673710080, 1108869120, 338690048, 1084227840, 285868032, 542375936, 84150272,
    138547200, 42336256, 12885688320, 10738499584, 6444679168]

private lemma pointVec34Z_ne_zero : ∀ i : Fin 34, pointVec34Z i ≠ 0 := by decide

private lemma lineVec34Z_ne_zero : ∀ j : Fin 34, lineVec34Z j ≠ 0 := by decide

private lemma dotZPhiBool_34 :
    ∀ i j : Fin 34, dotZPhiBool (pointVec34Z i) (lineVec34Z j) = (adjMask34 i).testBit j.1 := by
  decide

private lemma dotProduct_34Z_eq_adjMask34 (i j : Fin 34) :
    decide (pointVec34Z i ⬝ᵥ lineVec34Z j = 0) = (adjMask34 i).testBit j.1 := by
  rw [← dotZPhiBool_eq_decide, dotZPhiBool_34]

private lemma adjMask34_symm :
    ∀ i j : Fin 34, (adjMask34 i).testBit j.1 = (adjMask34 j).testBit i.1 := by decide

private lemma adjMask34_lt : ∀ i : Fin 34, adjMask34 i < 2 ^ 34 := by decide

private lemma adjMask34_inj : ∀ i₁ i₂ : Fin 34, i₁ < i₂ → adjMask34 i₁ ≠ adjMask34 i₂ := by decide

private lemma adjMask34_deg : ∀ i : Fin 34, bitCountBelow (adjMask34 i) 34 = 4 := by decide

/-- Existence of a glued geometric `(34_4)` configuration over any field `K` receiving an
injective homomorphism from `ℤ[φ]`. -/
theorem exists_isGeomConfig_thirtyFour_four_of_ringHom {K : Type*} [Field K]
    (σ : ZPhi →+* K) (hσ : Function.Injective σ) :
    ∃ P L : Finset (ℙ K (Fin 3 → K)), IsGeomConfig 34 4 P L :=
  ⟨_, _, isGeomConfig_of_adjMask σ hσ pointVec34Z lineVec34Z adjMask34 adjMask34
    pointVec34Z_ne_zero lineVec34Z_ne_zero dotProduct_34Z_eq_adjMask34 adjMask34_symm
    adjMask34_lt adjMask34_lt adjMask34_inj adjMask34_inj adjMask34_deg adjMask34_deg⟩

/-- Existence of a geometric `(34_4)` configuration in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem exists_isGeomConfig_thirtyFour_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 34 4 P L :=
  exists_isGeomConfig_thirtyFour_four_of_ringHom zPhiToReal zPhiToReal_injective

end Config34

end PaperLib.PointConfiguration
