module

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Adjugate
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Order.Hom.PowersetCard

import PaperLib.LinearAlgebra.ExteriorPower.Coproduct
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.Order.Hom.PowersetCard

/-!
# Pfaffian Congruence-Minor Expansion, Co-Pfaffians, and Ishikawa–Wakayama Minor Summation

Characteristic-free algebraic identities for Pfaffians of rectangular congruences, sums of
alternating matrices, co-Pfaffian complementary minors, and the Ishikawa–Wakayama Pfaffian
minor-summation generating function over arbitrary commutative rings `R`:

* **Even-subset complements, powerset-card indexing, and shuffle signs**:
  `Matrix.EvenFinset.ofPowersetCard`, `Matrix.EvenFinset.powersetCardEquiv`,
  `Matrix.EvenFinset.compl`, and the even-subset shuffle sign `Matrix.evenComplSign`, together
  with scalar homogeneity `Matrix.principalSubPfaffian_smul`.
* **Rectangular congruence expansion of Pfaffians and principal sub-Pfaffians**: for any
  alternating `q × q` matrix `B` and rectangular `2r × q` matrix `P`, `(P * B * Pᵀ).pfaffian`
  expands over `(2r)`-element subsets of `Fin q` as the sum of maximal minors of `P` times the
  corresponding principal sub-Pfaffians of `B` (`Matrix.pfaffian_mul_mul_transpose`,
  `Matrix.pfaffian_transpose_mul_mul_rect`, `Matrix.principalSubPfaffian_mul_mul_transpose`).
* **Co-Pfaffian matrix, sum-of-alternating Pfaffian expansion, and Jacobi's complementary Pfaffian
  identity**: `Matrix.coPfaffian A = (pfaffianAdjugate A)ᵀ` satisfies
  `Aᵀ * coPfaffian A = A.pfaffian • 1`, evaluates to `symplecticBlockDiag m R` on the standard
  symplectic form, and satisfies the universal denominator-free complementary minor identity
  `evenComplSign S * A.pfaffian * (coPfaffian A).principalSubPfaffian S.compl =
  A.principalSubPfaffian S * A.pfaffian ^ (m - S.1.card / 2)` as well as the unit-Pfaffian form
  `A.pfaffian * evenComplSign S * (u • coPfaffian A).principalSubPfaffian S.compl =
  A.principalSubPfaffian S` (`u * A.pfaffian = 1`). Together with the exterior divided-power
  expansion `Matrix.pfaffian_add_of_isAlternating` of `(U + V).pfaffian`, this yields:
* **Ishikawa–Wakayama Pfaffian minor-summation formula**: for alternating `2m × 2m` matrices `A, B`
  with `u * A.pfaffian = 1`, any `2m × 2m` matrix `C`, and scalar `w : R` (or indeterminate `X ^ 2`
  in `Polynomial R`), `A.pfaffian * (u • coPfaffian A + w • (C * B * Cᵀ)).pfaffian` generates the
  weighted Cauchy–Binet-type minor sums of `A.principalSubPfaffian S * B.principalSubPfaffian S' *
  det (C[S, S'])` (`Matrix.pfaffian_coPfaffian_add_smul_mul_transpose`,
  `Matrix.coeff_pfaffian_coPfaffian_add_X_sq_smul`).

## Main declarations

* `Matrix.EvenFinset.ofPowersetCard`, `Matrix.EvenFinset.powersetCardEquiv`,
  `Matrix.EvenFinset.compl`, `Matrix.EvenFinset.complEquiv`, `Matrix.evenComplSign`,
  `Matrix.principalSubPfaffian_smul`: even-subset complements, fixed-cardinality equivalences, and
  shuffle signs.
* `Matrix.IsAlternating.mul_mul_transpose`, `Matrix.pfaffian_mul_mul_transpose`,
  `Matrix.pfaffian_mul_mul_transpose_evenFinset`, `Matrix.pfaffian_transpose_mul_mul_rect`,
  `Matrix.principalSubPfaffian_mul_mul_transpose_ofPowersetCard`,
  `Matrix.principalSubPfaffian_mul_mul_transpose`: rectangular congruence-minor expansions of
  Pfaffians and principal sub-Pfaffians.
* `Matrix.coPfaffian`, `Matrix.isAlternating_coPfaffian`, `Matrix.transpose_mul_coPfaffian`,
  `Matrix.coPfaffian_mul_transpose`, `Matrix.mul_coPfaffian_eq_neg`, `Matrix.coPfaffian_mul_eq_neg`,
  `Matrix.coPfaffian_eq_pfaffian_smul_inv_transpose`, `Matrix.coPfaffian_symplecticBlockDiag`,
  `Matrix.coPfaffian_blockDiagSkew2_of_sq_eq_one`, `Matrix.pfaffian_smul_coPfaffian_blockDiagSkew2`,
  `RingHom.map_coPfaffian`: co-Pfaffian matrix and symplectic evaluations.
* `Matrix.pfaffian_add_of_isAlternating`,
  `Matrix.pfaffian_mul_principalSubPfaffian_coPfaffian_compl`,
  `Matrix.pfaffian_mul_evenComplSign_principalSubPfaffian_coPfaffian`: Pfaffian of a sum of
  alternating matrices and Jacobi's complementary Pfaffian identities.
* `Matrix.pfaffian_coPfaffian_add_smul_mul_transpose`,
  `Matrix.pfaffian_coPfaffian_add_smul_mul_transpose_evenFinset`,
  `Matrix.coeff_pfaffian_coPfaffian_add_X_sq_smul`,
  `Matrix.coeff_pfaffian_coPfaffian_add_X_sq_smul_evenFinset`,
  `Matrix.coeff_pfaffian_coPfaffian_add_X_sq_smul_of_odd`: Ishikawa–Wakayama Pfaffian
  minor-summation generating-function and coefficient identities.
* `Matrix.exists_four_int_pfaffian_coPfaffian_add_smul_ne_zero`,
  `Matrix.exists_not_isAlternating_two_transpose_mul_coPfaffian_ne`: concrete `4 × 4` integer
  minor-sum witness and non-alternating sharpness witness.
-/

public section

noncomputable section

namespace Matrix

/-! ### 1. Even-Subset Complements, Powerset-Card Indexing, and Shuffle Signs -/

namespace EvenFinset

/-- View a `(2 * r)`-element subset `s : Set.powersetCard (Fin h) (2 * r)` as an `EvenFinset h`. -/
def ofPowersetCard {h r : ℕ} (s : Set.powersetCard (Fin h) (2 * r)) : EvenFinset h :=
  ⟨s.1, ⟨r, by have hs : s.1.card = 2 * r := s.2; omega⟩⟩

/-- Definitional unfolding of `Matrix.EvenFinset.ofPowersetCard`. -/
theorem ofPowersetCard_def {h r : ℕ} (s : Set.powersetCard (Fin h) (2 * r)) :
    ofPowersetCard s = ⟨s.1, ⟨r, by have hs : s.1.card = 2 * r := s.2; omega⟩⟩ := by rfl

@[simp, grind =]
theorem val_ofPowersetCard {h r : ℕ} (s : Set.powersetCard (Fin h) (2 * r)) :
    (ofPowersetCard s).1 = s.1 := by rfl

theorem card_ofPowersetCard {h r : ℕ} (s : Set.powersetCard (Fin h) (2 * r)) :
    (ofPowersetCard s).1.card = 2 * r := s.2

/-- Canonical equivalence between `Set.powersetCard (Fin h) (2 * r)` and the subtype
`{S : EvenFinset h // S.1.card = 2 * r}`. -/
def powersetCardEquiv (h r : ℕ) :
    Set.powersetCard (Fin h) (2 * r) ≃ {S : EvenFinset h // S.1.card = 2 * r} where
  toFun s := ⟨ofPowersetCard s, s.2⟩
  invFun S := ⟨S.1.1, S.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

@[simp, grind =]
theorem powersetCardEquiv_apply {h r : ℕ} (s : Set.powersetCard (Fin h) (2 * r)) :
    (powersetCardEquiv h r s).1 = ofPowersetCard s := by rfl

@[simp, grind =]
theorem powersetCardEquiv_symm_apply_val {h r : ℕ} (S : {S : EvenFinset h // S.1.card = 2 * r}) :
    ((powersetCardEquiv h r).symm S).1 = S.1.1 := by rfl

/-- The complement `Sᶜ` of an even-cardinality subset `S : EvenFinset (2 * m)` inside
`Fin (2 * m)`, which again has even cardinality `2 * m - S.1.card`. -/
def compl {m : ℕ} (S : EvenFinset (2 * m)) : EvenFinset (2 * m) :=
  ⟨S.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fin]
    obtain ⟨r, hr⟩ := S.2
    have hle : S.1.card ≤ 2 * m := by simpa using Finset.card_le_univ S.1
    exact ⟨m - r, by omega⟩⟩

/-- Definitional unfolding of `Matrix.EvenFinset.compl`. -/
theorem compl_def {m : ℕ} (S : EvenFinset (2 * m)) : S.compl.1 = S.1ᶜ := by rfl

@[simp, grind =]
theorem val_compl {m : ℕ} (S : EvenFinset (2 * m)) : S.compl.1 = S.1ᶜ := by rfl

@[simp, grind =]
theorem compl_compl {m : ℕ} (S : EvenFinset (2 * m)) : S.compl.compl = S :=
  Subtype.ext (_root_.compl_compl S.1)

@[simp, grind =]
theorem compl_empty {m : ℕ} : (empty : EvenFinset (2 * m)).compl = univ :=
  Subtype.ext Finset.compl_empty

@[simp, grind =]
theorem compl_univ {m : ℕ} : (univ : EvenFinset (2 * m)).compl = empty :=
  Subtype.ext Finset.compl_univ

/-- The cardinality of `S.compl` in `Fin (2 * m)` is `2 * m - S.1.card`. -/
theorem card_compl {m : ℕ} (S : EvenFinset (2 * m)) : S.compl.1.card = 2 * m - S.1.card := by
  rw [val_compl, Finset.card_compl, Fintype.card_fin]

/-- Half the cardinality of `S.compl` in `Fin (2 * m)` is `m - S.1.card / 2`. -/
theorem half_card_compl {m : ℕ} (S : EvenFinset (2 * m)) :
    S.compl.1.card / 2 = m - S.1.card / 2 := by
  rw [card_compl]
  obtain ⟨r, hr⟩ := S.2
  have hle : S.1.card ≤ 2 * m := by simpa using Finset.card_le_univ S.1
  omega

/-- Involutive equivalence on `EvenFinset (2 * m)` given by complementation. -/
def complEquiv (m : ℕ) : EvenFinset (2 * m) ≃ EvenFinset (2 * m) where
  toFun := compl
  invFun := compl
  left_inv := compl_compl
  right_inv := compl_compl

@[simp, grind =]
theorem complEquiv_apply {m : ℕ} (S : EvenFinset (2 * m)) : complEquiv m S = S.compl := by rfl

@[simp, grind =]
theorem complEquiv_symm {m : ℕ} : (complEquiv m).symm = complEquiv m := by rfl

end EvenFinset

section ShuffleSign

private lemma powersetCard_sign_cast_card {I : Type*} [LinearOrder I] [Fintype I]
    {n : ℕ} (T : Finset I) (hn : T.card = n) :
    Set.powersetCard.sign (⟨T, hn⟩ : Set.powersetCard I n) =
      Set.powersetCard.sign (⟨T, rfl⟩ : Set.powersetCard I T.card) := by
  subst hn; rfl

private lemma powersetCard_sign_compl_eq {I : Type*} [LinearOrder I] [Fintype I]
    {p q : ℕ} (hm : p + q = Fintype.card I) (t : Set.powersetCard I q) :
    Set.powersetCard.sign (Set.powersetCard.compl hm t) =
      (-1 : ℤˣ) ^ (p * q) * Set.powersetCard.sign t := by
  have hmul := Set.powersetCard.sign_mul_sign_compl hm t
  calc Set.powersetCard.sign (Set.powersetCard.compl hm t)
      = (Set.powersetCard.sign t * Set.powersetCard.sign t) *
          Set.powersetCard.sign (Set.powersetCard.compl hm t) := by
        rw [Int.units_mul_self, one_mul]
    _ = Set.powersetCard.sign t *
          (Set.powersetCard.sign t * Set.powersetCard.sign (Set.powersetCard.compl hm t)) :=
        mul_assoc _ _ _
    _ = (-1 : ℤˣ) ^ (p * q) * Set.powersetCard.sign t := by
        rw [hmul, mul_comm q p, mul_comm]

private lemma orderEmbOfFin_eq_castOrderIso {a b : ℕ} (hab : a = b) (U : Finset (Fin b))
    (hU : U = Finset.univ) (hc : U.card = a) :
    U.orderEmbOfFin hc = (Fin.castOrderIso hab).toOrderEmbedding := by
  subst hU
  exact (Finset.orderEmbOfFin_unique' hc (fun _ ↦ Finset.mem_univ _)).symm

/-- The **even-subset shuffle sign** `evenComplSign S : R` of an even subset
`S : EvenFinset (2 * m)` in any ring `R`, defined as the cast of the shuffle sign
`Set.powersetCard.sign ⟨S.1, rfl⟩` moving the elements of `S` (or equivalently `S.compl`, since
both have even cardinality) to the front of `Fin (2 * m)` in increasing order. -/
def evenComplSign {R : Type*} [Ring R] {m : ℕ} (S : EvenFinset (2 * m)) : R :=
  ((Set.powersetCard.sign (⟨S.1, rfl⟩ : Set.powersetCard (Fin (2 * m)) S.1.card) : ℤ) : R)

/-- Definitional unfolding of `Matrix.evenComplSign`. -/
theorem evenComplSign_def {R : Type*} [Ring R] {m : ℕ} (S : EvenFinset (2 * m)) :
    (evenComplSign S : R) =
      ((Set.powersetCard.sign (⟨S.1, rfl⟩ : Set.powersetCard (Fin (2 * m)) S.1.card) : ℤ) : R) := by
  rfl

/-- `evenComplSign S` squares to `1` in every ring `R`. -/
@[simp, grind =]
theorem evenComplSign_mul_self {R : Type*} [Ring R] {m : ℕ} (S : EvenFinset (2 * m)) :
    (evenComplSign S : R) * evenComplSign S = 1 := by
  rw [evenComplSign_def, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one]

/-- `evenComplSign S ^ 2 = 1` in every ring `R`. -/
@[simp, grind =]
theorem evenComplSign_sq {R : Type*} [Ring R] {m : ℕ} (S : EvenFinset (2 * m)) :
    (evenComplSign S : R) ^ 2 = 1 := by
  rw [sq, evenComplSign_mul_self]

/-- Because both `S` and `S.compl` have even cardinality, `evenComplSign S.compl = evenComplSign S`.
-/
@[simp, grind =]
theorem evenComplSign_compl {R : Type*} [Ring R] {m : ℕ} (S : EvenFinset (2 * m)) :
    (evenComplSign S.compl : R) = evenComplSign S := by
  rw [evenComplSign_def, evenComplSign_def]
  have hle : S.1.card ≤ 2 * m := by simpa using Finset.card_le_univ S.1
  have hm : S.compl.1.card + S.1.card = Fintype.card (Fin (2 * m)) := by
    rw [EvenFinset.card_compl, Fintype.card_fin]; omega
  let s : Set.powersetCard (Fin (2 * m)) S.1.card := ⟨S.1, rfl⟩
  have hcompl : (⟨S.compl.1, rfl⟩ : Set.powersetCard (Fin (2 * m)) S.compl.1.card) =
      Set.powersetCard.compl hm s := by
    ext i; simp [s]
  rw [hcompl, powersetCard_sign_compl_eq hm s]
  obtain ⟨r, hr⟩ := S.2
  have heven : Even (S.compl.1.card * S.1.card) := by
    rw [hr]; exact ⟨S.compl.1.card * r, by ring⟩
  rw [heven.neg_one_pow, one_mul]

/-- The shuffle sign of `EvenFinset.empty` is `1`. -/
@[simp, grind =]
theorem evenComplSign_empty {R : Type*} [Ring R] {m : ℕ} :
    (evenComplSign (EvenFinset.empty : EvenFinset (2 * m)) : R) = 1 := by
  rw [evenComplSign_def]
  let s₀ : Set.powersetCard (Fin (2 * m)) 0 := ⟨∅, Finset.card_empty⟩
  let t₀ : Set.powersetCard (Fin (2 * m)) (2 * m) := ⟨Finset.univ, Fintype.card_fin _⟩
  have hdisj : Disjoint s₀.val t₀.val := Finset.disjoint_empty_left _
  have hperm : Set.powersetCard.permOfDisjoint hdisj = 1 := by
    have hinj := ((Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin
      (Set.powersetCard.disjUnion hdisj).prop).injective
    refine Equiv.ext fun j ↦ hinj ?_
    rw [Set.powersetCard.orderEmbOfFin_permOfDisjoint s₀ t₀ hdisj j, Equiv.Perm.one_apply]
    have hemb1 := orderEmbOfFin_eq_castOrderIso (Nat.zero_add (2 * m))
      (Set.powersetCard.disjUnion hdisj).val (by ext x; simp [s₀, t₀])
      (Set.powersetCard.disjUnion hdisj).prop
    have hemb2 := orderEmbOfFin_eq_castOrderIso rfl t₀.val rfl t₀.prop
    rw [hemb1, hemb2]
    rcases h : finSumFinEquiv.symm j with a | b
    · exact Fin.elim0 a
    · have hj : j = finSumFinEquiv (.inr b) := by rw [← h, Equiv.apply_symm_apply]
      subst hj; simp
  have hsign0 : Set.powersetCard.sign s₀ = 1 := by
    rw [Set.powersetCard.sign_eq_permOfDisjoint_sign (by simp) s₀ t₀ hdisj, hperm, map_one]
  have hcast := powersetCard_sign_cast_card (∅ : Finset (Fin (2 * m))) Finset.card_empty
  change (((Set.powersetCard.sign ⟨∅, rfl⟩ : ℤˣ) : ℤ) : R) = 1
  rw [← hcast, hsign0, Units.val_one, Int.cast_one]

/-- The shuffle sign of `EvenFinset.univ` is `1`. -/
@[simp, grind =]
theorem evenComplSign_univ {R : Type*} [Ring R] {m : ℕ} :
    (evenComplSign (EvenFinset.univ : EvenFinset (2 * m)) : R) = 1 := by
  rw [← EvenFinset.compl_empty, evenComplSign_compl, evenComplSign_empty]

/-- Ring homomorphisms preserve `Matrix.evenComplSign`. -/
theorem map_evenComplSign {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {m : ℕ}
    (T : EvenFinset (2 * m)) :
    φ (evenComplSign T) = evenComplSign T := by
  simp [evenComplSign_def]

end ShuffleSign

section PrincipalSubPfaffianSmul

variable {R : Type*} [CommRing R]

private lemma isAlternating_pfaffian_eq {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : M.IsAlternating) :
    hM.pfaffian = M.pfaffian := by
  rw [hM.pfaffian_def, pfaffian_eq_of_isAlt hM.transpose_eq_neg hM.diag_eq_zero,
    LinearMap.IsAlt.pfaffian_eq_dividedPow_apply]
  have hω : hM.toAlternatingMap =
      (isAlt_toBilin'_of_isAlt hM.transpose_eq_neg hM.diag_eq_zero).toAlternatingMap := by
    ext v; simp [IsAlternating.toAlternatingMap_apply, LinearMap.IsAlt.toAlternatingMap_apply,
      toBilin'_apply']
  rw [hω]; congr 1; funext i; exact (Pi.basisFun_apply R (Fin (2 * m)) i).symm

/-- Scalar homogeneity of `Matrix.principalSubPfaffian`: scaling `U` by `c` scales the principal
sub-Pfaffian on `S : EvenFinset h` by `c ^ (S.1.card / 2)`. -/
@[simp, grind =]
theorem principalSubPfaffian_smul {h : ℕ} (c : R) (U : Matrix (Fin h) (Fin h) R)
    (S : EvenFinset h) :
    (c • U).principalSubPfaffian S = c ^ (S.1.card / 2) * U.principalSubPfaffian S := by
  rw [principalSubPfaffian_def, principalSubPfaffian_def]
  have hsm : (c • U).submatrix S.orderEmb S.orderEmb = c • U.submatrix S.orderEmb S.orderEmb := rfl
  rw [hsm, pfaffian_smul]

end PrincipalSubPfaffianSmul

/-! ### 2. Rectangular Congruence Expansion of Pfaffians and Principal Sub-Pfaffians -/

section RectangularCongruence

variable {R : Type*} [CommRing R]

/-- Right-transpose congruence `P * B * Pᵀ` preserves `Matrix.IsAlternating` for any rectangular
matrix `P`. -/
theorem IsAlternating.mul_mul_transpose {I J : Type*} [Fintype I]
    {B : Matrix I I R} (hB : B.IsAlternating) (P : Matrix J I R) :
    (P * B * Pᵀ).IsAlternating := by
  simpa [transpose_transpose] using hB.congr Pᵀ

private lemma dividedPowDual_exteriorPower_basis {q r : ℕ}
    {B : Matrix (Fin q) (Fin q) R} (hB : B.IsAlternating)
    (s' : Set.powersetCard (Fin q) (2 * r)) :
    exteriorPower.dividedPowDual (m := r)
        (isAlt_toBilin'_of_isAlt hB.transpose_eq_neg hB.diag_eq_zero)
        (((Pi.basisFun R (Fin q)).exteriorPower (2 * r)) s') =
      B.principalSubPfaffian (EvenFinset.ofPowersetCard s') := by
  let e : Fin (2 * r) ↪o Fin q := Set.powersetCard.ofFinEmbEquiv.symm s'
  let E : Matrix (Fin q) (Fin (2 * r)) R :=
    (1 : Matrix (Fin q) (Fin q) R).submatrix id e
  have hE_col : ∀ k : Fin (2 * r), Matrix.toLin' E (Pi.basisFun R (Fin (2 * r)) k) =
      Pi.basisFun R (Fin q) (e k) := by
    intro k; ext i
    rw [Pi.basisFun_apply, toLin'_apply, mulVec_single_one]
    simp [E, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  have hbasis : ((Pi.basisFun R (Fin q)).exteriorPower (2 * r)) s' =
      exteriorPower.map (2 * r) (Matrix.toLin' E)
        (exteriorPower.ιMulti R (2 * r) ⇑(Pi.basisFun R (Fin (2 * r)))) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
    congr 1; funext k; exact (hE_col k).symm
  have hform : (Matrix.toBilin' B).compl₁₂ (Matrix.toLin' E) (Matrix.toLin' E) =
      Matrix.toBilin' (B.submatrix e e) := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun R (Fin (2 * r)))
    intro k l
    change (Matrix.toBilin' B) (Matrix.toLin' E (Pi.basisFun R (Fin (2 * r)) k))
      (Matrix.toLin' E (Pi.basisFun R (Fin (2 * r)) l)) = _
    rw [hE_col k, hE_col l]
    simp [toBilin'_apply', Pi.basisFun_apply]
  let hBalt : LinearMap.IsAlt (Matrix.toBilin' B) :=
    isAlt_toBilin'_of_isAlt hB.transpose_eq_neg hB.diag_eq_zero
  rw [hbasis, ← LinearMap.comp_apply, ← exteriorPower.dividedPowDual_comp hBalt,
    ← LinearMap.IsAlt.pfaffian_def,
    LinearMap.IsAlt.pfaffian_congr _
      (isAlt_toBilin'_of_isAlt (hB.submatrix e).transpose_eq_neg (hB.submatrix e).diag_eq_zero)
      hform,
    ← pfaffian_eq_of_isAlt (hB.submatrix e).transpose_eq_neg (hB.submatrix e).diag_eq_zero,
    principalSubPfaffian_eq_of_strictMono B (EvenFinset.ofPowersetCard s') e.strictMono
      (fun k ↦ by
        have hk : e k ∈ Set.range e := ⟨k, rfl⟩
        rwa [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hk)
      s'.2]

/-- **Rectangular congruence-minor expansion of the Pfaffian.** For any alternating `q × q` matrix
`B` and rectangular `2r × q` matrix `P` over a commutative ring `R`, `(P * B * Pᵀ).pfaffian` equals
the sum over `(2r)`-element subsets `s'` of `Fin q` of the maximal minor `det (P[univ, s'])` times
the principal sub-Pfaffian `B.principalSubPfaffian s'`. -/
theorem pfaffian_mul_mul_transpose {q r : ℕ} {B : Matrix (Fin q) (Fin q) R}
    (hB : B.IsAlternating) (P : Matrix (Fin (2 * r)) (Fin q) R) :
    (P * B * Pᵀ).pfaffian =
      ∑ s' : Set.powersetCard (Fin q) (2 * r),
        (P.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s')).det *
          B.principalSubPfaffian (EvenFinset.ofPowersetCard s') := by
  have hM : (P * B * Pᵀ).IsAlternating := hB.mul_mul_transpose P
  let hBalt : LinearMap.IsAlt (Matrix.toBilin' B) :=
    isAlt_toBilin'_of_isAlt hB.transpose_eq_neg hB.diag_eq_zero
  have hbilin : Matrix.toBilin' (P * B * Pᵀ) =
      (Matrix.toBilin' B).compl₁₂ (Matrix.toLin' Pᵀ) (Matrix.toLin' Pᵀ) := by
    apply LinearMap.ext₂ fun x y ↦ ?_
    simp only [LinearMap.compl₁₂_apply, toBilin'_apply', toLin'_apply]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
  rw [pfaffian_eq_of_isAlt hM.transpose_eq_neg hM.diag_eq_zero,
    LinearMap.IsAlt.pfaffian_congr _ (hBalt.comp (Matrix.toLin' Pᵀ)) hbilin,
    LinearMap.IsAlt.pfaffian_def, exteriorPower.dividedPowDual_comp hBalt, LinearMap.comp_apply]
  let bDom := (Pi.basisFun R (Fin (2 * r))).exteriorPower (2 * r)
  let bCod := (Pi.basisFun R (Fin q)).exteriorPower (2 * r)
  let t₀ : Set.powersetCard (Fin (2 * r)) (2 * r) :=
    Set.powersetCard.ofFinEmbEquiv (RelEmbedding.refl (· ≤ ·) : Fin (2 * r) ↪o Fin (2 * r))
  have ht₀_symm : Set.powersetCard.ofFinEmbEquiv.symm t₀ =
      (RelEmbedding.refl (· ≤ ·) : Fin (2 * r) ↪o Fin (2 * r)) :=
    Equiv.symm_apply_apply _ _
  have htop : exteriorPower.ιMulti R (2 * r) ⇑(Pi.basisFun R (Fin (2 * r))) = bDom t₀ := by
    simp [bDom, exteriorPower.basis_apply, exteriorPower.ιMulti_family, ht₀_symm]
  rw [htop]
  have hexpand : exteriorPower.map (2 * r) (Matrix.toLin' Pᵀ) (bDom t₀) =
      ∑ s' : Set.powersetCard (Fin q) (2 * r),
        LinearMap.toMatrix bDom bCod (exteriorPower.map (2 * r) (Matrix.toLin' Pᵀ)) s' t₀ •
          bCod s' := by
    simp [LinearMap.toMatrix_apply]
  rw [hexpand, map_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [map_smul, smul_eq_mul, dividedPowDual_exteriorPower_basis hB s']
  congr 1
  rw [Module.Basis.toMatrix_exteriorPower_map, ht₀_symm, ← Matrix.toLin_eq_toLin',
    LinearMap.toMatrix_toLin]
  rfl

/-- `EvenFinset`-indexed form of `Matrix.pfaffian_mul_mul_transpose`. -/
theorem pfaffian_mul_mul_transpose_evenFinset {q r : ℕ} {B : Matrix (Fin q) (Fin q) R}
    (hB : B.IsAlternating) (P : Matrix (Fin (2 * r)) (Fin q) R) :
    (P * B * Pᵀ).pfaffian =
      ∑ S' : {S' : EvenFinset q // S'.1.card = 2 * r},
        (P.submatrix id (S'.1.1.orderEmbOfFin S'.2)).det * B.principalSubPfaffian S'.1 := by
  rw [pfaffian_mul_mul_transpose hB P, ← (EvenFinset.powersetCardEquiv q r).sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Transpose-on-the-left rectangular congruence expansion of `(Qᵀ * B * Q).pfaffian` for any
alternating `q × q` matrix `B` and `q × 2r` matrix `Q`. -/
theorem pfaffian_transpose_mul_mul_rect {q r : ℕ} {B : Matrix (Fin q) (Fin q) R}
    (hB : B.IsAlternating) (Q : Matrix (Fin q) (Fin (2 * r)) R) :
    (Qᵀ * B * Q).pfaffian =
      ∑ s' : Set.powersetCard (Fin q) (2 * r),
        (Q.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s') id).det *
          B.principalSubPfaffian (EvenFinset.ofPowersetCard s') := by
  have hQ : Qᵀ * B * Q = Qᵀ * B * (Qᵀ)ᵀ := by simp [transpose_transpose]
  rw [hQ, pfaffian_mul_mul_transpose hB Qᵀ]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [← det_transpose]; rfl

/-- **Principal sub-Pfaffian of a rectangular congruence (`Set.powersetCard` form).** For any
alternating `q × q` matrix `B`, rectangular `h × q` matrix `C`, and `s : Set.powersetCard (Fin h)
(2 * r)`, `(C * B * Cᵀ).principalSubPfaffian s` expands over `s' : Set.powersetCard (Fin q) (2 * r)`
as `det (C[s, s']) * B.principalSubPfaffian s'`. -/
theorem principalSubPfaffian_mul_mul_transpose_ofPowersetCard {h q r : ℕ}
    {B : Matrix (Fin q) (Fin q) R} (hB : B.IsAlternating) (C : Matrix (Fin h) (Fin q) R)
    (s : Set.powersetCard (Fin h) (2 * r)) :
    (C * B * Cᵀ).principalSubPfaffian (EvenFinset.ofPowersetCard s) =
      ∑ s' : Set.powersetCard (Fin q) (2 * r),
        (C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
          (Set.powersetCard.ofFinEmbEquiv.symm s')).det *
          B.principalSubPfaffian (EvenFinset.ofPowersetCard s') := by
  let e : Fin (2 * r) ↪o Fin h := Set.powersetCard.ofFinEmbEquiv.symm s
  rw [principalSubPfaffian_eq_of_strictMono (C * B * Cᵀ) (EvenFinset.ofPowersetCard s)
    e.strictMono (fun k ↦ by
      have hk : e k ∈ Set.range e := ⟨k, rfl⟩
      rwa [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hk) s.2]
  have hsub : (C * B * Cᵀ).submatrix e e = (C.submatrix e id) * B * (C.submatrix e id)ᵀ := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, pfaffian_mul_mul_transpose hB (C.submatrix e id)]
  rfl

/-- **Principal sub-Pfaffian of a rectangular congruence (`EvenFinset` form).** For any alternating
`q × q` matrix `B`, rectangular `h × q` matrix `C`, and `S : EvenFinset h`, the principal
sub-Pfaffian `(C * B * Cᵀ).principalSubPfaffian S` expands over all `S' : EvenFinset q` of matching
cardinality `2 * (S.1.card / 2)`. -/
theorem principalSubPfaffian_mul_mul_transpose {h q : ℕ} {B : Matrix (Fin q) (Fin q) R}
    (hB : B.IsAlternating) (C : Matrix (Fin h) (Fin q) R) (S : EvenFinset h) :
    (C * B * Cᵀ).principalSubPfaffian S =
      ∑ S' : {S' : EvenFinset q // S'.1.card = 2 * (S.1.card / 2)},
        (C.submatrix S.orderEmb (S'.1.1.orderEmbOfFin S'.2)).det *
          B.principalSubPfaffian S'.1 := by
  let r := S.1.card / 2
  have hcard : S.1.card = 2 * r := (Nat.mul_div_cancel' (even_iff_two_dvd.mp S.2)).symm
  let s : Set.powersetCard (Fin h) (2 * r) := ⟨S.1, hcard⟩
  have hS : S = EvenFinset.ofPowersetCard s := Subtype.ext rfl
  conv_lhs => rw [hS]
  rw [principalSubPfaffian_mul_mul_transpose_ofPowersetCard hB C s,
    ← (EvenFinset.powersetCardEquiv q r).sum_comp]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [EvenFinset.orderEmb_def]
  rfl

end RectangularCongruence

/-! ### 3. Co-Pfaffian Matrix, Sum-of-Alternating Pfaffians, and Jacobi Complementary Identity -/

section CoPfaffian

variable {R : Type*} [CommRing R]

/-- The **co-Pfaffian matrix** `coPfaffian A = (pfaffianAdjugate A)ᵀ` of a `2m × 2m` matrix `A`
over a commutative ring `R`, following Ishikawa–Wakayama (2006): its upper-triangular `(i, j)`
entry (`i < j`) is `(-1) ^ (j - i - 1) * A.principalSubPfaffian (univ \ {i, j})`, so that
`Aᵀ * coPfaffian A = A.pfaffian • 1` whenever `A` is alternating. -/
def coPfaffian {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  (pfaffianAdjugate A)ᵀ

/-- Definitional unfolding of `Matrix.coPfaffian`. -/
theorem coPfaffian_def {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    coPfaffian A = (pfaffianAdjugate A)ᵀ := by rfl

@[simp, grind =]
theorem coPfaffian_apply {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i j : Fin (2 * m)) : coPfaffian A i j = pfaffianAdjugate A j i := by rfl

/-- Because `pfaffianAdjugate A` is alternating for every matrix `A`,
`coPfaffian A = -pfaffianAdjugate A`. -/
theorem coPfaffian_eq_neg_pfaffianAdjugate {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    coPfaffian A = -pfaffianAdjugate A := (isAlternating_pfaffianAdjugate A).transpose_eq_neg

/-- `coPfaffian A` is alternating for every `2m × 2m` matrix `A`. -/
theorem isAlternating_coPfaffian {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (coPfaffian A).IsAlternating := (isAlternating_pfaffianAdjugate A).transpose

theorem coPfaffian_apply_diag {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i : Fin (2 * m)) : coPfaffian A i i = 0 := pfaffianAdjugate_apply_diag A i

/-- Strict upper-triangular entry formula for `Matrix.coPfaffian`: for `i < j`,
`coPfaffian A i j = (-1) ^ (j - i - 1) * A.principalSubPfaffian (univ \ {i, j})`. -/
theorem coPfaffian_apply_of_lt {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {i j : Fin (2 * m)} (hij : i < j) :
    coPfaffian A i j =
      (-1 : R) ^ ((j : ℕ) - (i : ℕ) - 1) *
        A.principalSubPfaffian
          (EvenFinset.univ.erasePair (EvenFinset.mem_univ i) (EvenFinset.mem_univ j) hij.ne) := by
  rw [coPfaffian_apply, pfaffianAdjugate_apply_of_gt A hij, EvenFinset.erasePair_comm]

/-- Strict lower-triangular entry formula for `Matrix.coPfaffian`: for `j < i`,
`coPfaffian A i j = -((-1) ^ (i - j - 1) * A.principalSubPfaffian (univ \ {j, i}))`. -/
theorem coPfaffian_apply_of_gt {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {i j : Fin (2 * m)} (hji : j < i) :
    coPfaffian A i j =
      -((-1 : R) ^ ((i : ℕ) - (j : ℕ) - 1) *
        A.principalSubPfaffian
          (EvenFinset.univ.erasePair (EvenFinset.mem_univ j) (EvenFinset.mem_univ i) hji.ne)) := by
  rw [coPfaffian_apply, pfaffianAdjugate_apply_of_lt A hji]

/-- Scalar homogeneity of `Matrix.coPfaffian` of degree `m - 1`. -/
theorem coPfaffian_smul {m : ℕ} (c : R) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    coPfaffian (c • A) = c ^ (m - 1) • coPfaffian A := by
  rw [coPfaffian_def, pfaffianAdjugate_smul, transpose_smul, ← coPfaffian_def]

/-- Left transpose-multiplication identity: `Aᵀ * coPfaffian A = A.pfaffian • 1` for alternating
`A`. -/
theorem transpose_mul_coPfaffian {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : A.IsAlternating) : Aᵀ * coPfaffian A = A.pfaffian • 1 := by
  rw [hA.transpose_eq_neg, coPfaffian_eq_neg_pfaffianAdjugate, neg_mul_neg, mul_pfaffianAdjugate hA]

/-- Right transpose-multiplication identity: `coPfaffian A * Aᵀ = A.pfaffian • 1` for alternating
`A`. -/
theorem coPfaffian_mul_transpose {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : A.IsAlternating) : coPfaffian A * Aᵀ = A.pfaffian • 1 := by
  rw [hA.transpose_eq_neg, coPfaffian_eq_neg_pfaffianAdjugate, neg_mul_neg, pfaffianAdjugate_mul hA]

/-- Direct multiplication identity: `A * coPfaffian A = -(A.pfaffian • 1)` for alternating `A`. -/
theorem mul_coPfaffian_eq_neg {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : A.IsAlternating) : A * coPfaffian A = -(A.pfaffian • 1) := by
  rw [coPfaffian_eq_neg_pfaffianAdjugate, mul_neg, mul_pfaffianAdjugate hA]

/-- Direct multiplication identity on the left: `coPfaffian A * A = -(A.pfaffian • 1)` for
alternating `A`. -/
theorem coPfaffian_mul_eq_neg {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : A.IsAlternating) : coPfaffian A * A = -(A.pfaffian • 1) := by
  rw [coPfaffian_eq_neg_pfaffianAdjugate, neg_mul, pfaffianAdjugate_mul hA]

/-- For any nonsingular alternating matrix `A` (`IsUnit A.det`),
`coPfaffian A = A.pfaffian • (A⁻¹)ᵀ`. -/
theorem coPfaffian_eq_pfaffian_smul_inv_transpose {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating) (hu : IsUnit A.det) :
    coPfaffian A = A.pfaffian • (A⁻¹)ᵀ := by
  rw [coPfaffian_def, pfaffianAdjugate_eq_pfaffian_smul_inv hA hu, transpose_smul]

end CoPfaffian

section CoPfaffianSymplectic

/-- The co-Pfaffian of the standard block-diagonal symplectic matrix `symplecticBlockDiag m R` is
itself. -/
@[simp, grind =]
theorem coPfaffian_symplecticBlockDiag (m : ℕ) (R : Type*) [CommRing R] :
    coPfaffian (symplecticBlockDiag m R) = symplecticBlockDiag m R := by
  let J := symplecticBlockDiag m R
  have hJ : J.IsAlternating := isAlternating_symplecticBlockDiag m R
  have hmul : J * Jᵀ = 1 := by
    rw [hJ.transpose_eq_neg, mul_neg, symplecticBlockDiag_mul_symplecticBlockDiag, neg_neg]
  have hpf : J.pfaffian = 1 := by
    rw [← isAlternating_pfaffian_eq hJ, pfaffian_symplecticBlockDiag]
  calc coPfaffian J
      = 1 * coPfaffian J := (Matrix.one_mul _).symm
    _ = (J * Jᵀ) * coPfaffian J := by rw [hmul]
    _ = J * (Jᵀ * coPfaffian J) := Matrix.mul_assoc _ _ _
    _ = J * (J.pfaffian • 1) := by rw [transpose_mul_coPfaffian hJ]
    _ = J := by rw [hpf, one_smul, Matrix.mul_one]

end CoPfaffianSymplectic

section CoPfaffian

variable {R : Type*} [CommRing R]

private lemma blockDiagSkew2_mul_transpose_of_sq_eq_one {m : ℕ} {w : Fin m → R}
    (hw : ∀ k, w k ^ 2 = 1) :
    blockDiagSkew2 w * (blockDiagSkew2 w)ᵀ = 1 := by
  have hD := isAlternating_blockDiagSkew2 w
  rw [hD.transpose_eq_neg, mul_neg]
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.one_apply]
  let k₀ : Fin (2 * m) := ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩
  rw [Finset.sum_eq_single k₀]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, blockDiagSkew2_apply]
      have hdiv : (i : ℕ) / 2 = (k₀ : ℕ) / 2 := by change _ = (2 * ((i : ℕ) / 2) + _) / 2; omega
      have hfin : (⟨(k₀ : ℕ) / 2, by omega⟩ : Fin m) = ⟨(i : ℕ) / 2, by omega⟩ := Fin.ext hdiv.symm
      rw [ite_eq_left_iff.mpr fun h ↦ (h hdiv).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hdiv.symm).elim, hfin]
      rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with h0 | h1
      · have hk1 : (k₀ : ℕ) % 2 = 1 := by
          change (2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2)) % 2 = 1; omega
        simp [h0, hk1, ← sq, hw]
      · have hk0 : (k₀ : ℕ) % 2 = 0 := by
          change (2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2)) % 2 = 0; omega
        simp [h1, hk0, ← sq, hw]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
      have h0 : blockDiagSkew2 w k₀ j = 0 := by
        by_cases hkj : k₀ = j
        · subst hkj; exact hD.diag_eq_zero k₀
        · have hne_div : (k₀ : ℕ) / 2 ≠ (j : ℕ) / 2 := by
            have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
            have hkj' : (k₀ : ℕ) ≠ (j : ℕ) := fun h ↦ hkj (Fin.ext h)
            change (2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2)) / 2 ≠ (j : ℕ) / 2
            change 2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2) ≠ (j : ℕ) at hkj'
            omega
          rw [blockDiagSkew2_apply, ite_eq_right_iff.mpr fun h ↦ (hne_div h).elim]
      rw [h0, mul_zero, neg_zero]
  · intro k _ hk
    have hne : (k : ℕ) ≠ 2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2) := fun h ↦ hk (Fin.ext h)
    have h0 : blockDiagSkew2 w i k = 0 := by
      rw [blockDiagSkew2_apply]; split_ifs <;> first | rfl | omega
    rw [h0, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim

/-- For any `w : Fin m → R` with `w k ^ 2 = 1` for all `k`,
`coPfaffian (blockDiagSkew2 w) = (blockDiagSkew2 w).pfaffian • blockDiagSkew2 w`. -/
theorem coPfaffian_blockDiagSkew2_of_sq_eq_one {m : ℕ} {w : Fin m → R}
    (hw : ∀ k, w k ^ 2 = 1) :
    coPfaffian (blockDiagSkew2 w) = (blockDiagSkew2 w).pfaffian • blockDiagSkew2 w := by
  let D := blockDiagSkew2 w
  calc coPfaffian D
      = 1 * coPfaffian D := (Matrix.one_mul _).symm
    _ = (D * Dᵀ) * coPfaffian D := by rw [blockDiagSkew2_mul_transpose_of_sq_eq_one hw]
    _ = D * (Dᵀ * coPfaffian D) := Matrix.mul_assoc _ _ _
    _ = D * (D.pfaffian • 1) := by rw [transpose_mul_coPfaffian (isAlternating_blockDiagSkew2 w)]
    _ = D.pfaffian • D := by rw [mul_smul_comm, Matrix.mul_one]

/-- For any `w : Fin m → R` with `w k ^ 2 = 1` for all `k`,
`(blockDiagSkew2 w).pfaffian • coPfaffian (blockDiagSkew2 w) = blockDiagSkew2 w`. -/
theorem pfaffian_smul_coPfaffian_blockDiagSkew2 {m : ℕ} {w : Fin m → R}
    (hw : ∀ k, w k ^ 2 = 1) :
    (blockDiagSkew2 w).pfaffian • coPfaffian (blockDiagSkew2 w) = blockDiagSkew2 w := by
  rw [coPfaffian_blockDiagSkew2_of_sq_eq_one hw, smul_smul, ← sq, pfaffian_blockDiagSkew2,
    ← Finset.prod_pow, Finset.prod_congr rfl fun k _ ↦ hw k, Finset.prod_const_one, one_smul]

end CoPfaffian

end Matrix

namespace RingHom

/-- Base-change naturality of `Matrix.coPfaffian` along a ring homomorphism `φ : R →+* S`. -/
theorem map_coPfaffian {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (Matrix.coPfaffian A).map φ = Matrix.coPfaffian (A.map φ) := by
  ext i j
  simpa [Matrix.coPfaffian_apply] using congr_fun (congr_fun (RingHom.map_pfaffianAdjugate φ A) j) i

end RingHom

namespace Matrix

section SumAndJacobi

variable {R : Type*} [CommRing R]

private lemma alternating_wedge_apply_powersetCard {M : Type*} [AddCommGroup M] [Module R M]
    {p q : ℕ} (φ : M [⋀^Fin p]→ₗ[R] R) (ψ : M [⋀^Fin q]→ₗ[R] R) (v : Fin (p + q) → M) :
    AlternatingMap.wedge φ ψ v =
      ∑ s : Set.powersetCard (Fin (p + q)) p,
        Set.powersetCard.sign s •
          (φ (v ∘ Set.powersetCard.ofFinEmbEquiv.symm s) *
            ψ (v ∘ Set.powersetCard.ofFinEmbEquiv.symm
              (Set.powersetCard.compl (by simp [Nat.add_comm]) s))) := by
  let L₁ : ⋀[R]^p M →ₗ[R] R := exteriorPower.alternatingMapLinearEquiv φ
  let L₂ : ⋀[R]^q M →ₗ[R] R := exteriorPower.alternatingMapLinearEquiv ψ
  let F : TensorProduct R (⋀[R]^p M) (⋀[R]^q M) →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map L₁ L₂
  have hF_tmul : ∀ x y, F (TensorProduct.mk R _ _ x y) = LinearMap.mul R R (L₁ x) (L₂ y) := by
    intro x y; simp [F]
  have hcomp : F.compAlternatingMap
      ((exteriorPower.coprod R M p q).compAlternatingMap (exteriorPower.ιMulti R (p + q))) =
      AlternatingMap.wedge φ ψ := by
    rw [exteriorPower.coprod_comp_ιMulti,
      AlternatingMap.compAlternatingMap_pairedWedge _ _ L₁ L₂ F hF_tmul]
    have hL₁ : L₁.compAlternatingMap (exteriorPower.ιMulti R p) = φ := by
      ext u; exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti φ u
    have hL₂ : L₂.compAlternatingMap (exteriorPower.ιMulti R q) = ψ := by
      ext u; exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti ψ u
    rw [hL₁, hL₂, AlternatingMap.wedge_def]
  have hv := congr_fun (congrArg DFunLike.coe hcomp) v
  simp only [LinearMap.compAlternatingMap_apply] at hv
  rw [← hv, exteriorPower.coprod_ιMulti, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  simp only [F, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul, L₁, L₂,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private lemma dividedPow_toAlternatingMap_basis_comp {n k : ℕ}
    {U : Matrix (Fin n) (Fin n) R} (hU : U.IsAlternating) (e : Fin (2 * k) ↪o Fin n) :
    AlternatingMap.dividedPow hU.toAlternatingMap k ((fun i : Fin n ↦ Pi.single i (1 : R)) ∘ e) =
      (U.submatrix e e).pfaffian := by
  let E : Matrix (Fin n) (Fin (2 * k)) R := (1 : Matrix (Fin n) (Fin n) R).submatrix id e
  have hE_col : ∀ j : Fin (2 * k), Matrix.toLin' E (Pi.single j 1) = Pi.single (e j) 1 := by
    intro j; ext i; rw [toLin'_apply, mulVec_single_one]
    simp [E, Pi.single_apply, Matrix.one_apply]
  have hcomp_ω : hU.toAlternatingMap.compLinearMap (Matrix.toLin' E) =
      (hU.submatrix e).toAlternatingMap := by
    ext v; simp only [AlternatingMap.compLinearMap_apply, IsAlternating.toAlternatingMap_apply]
    have hsub : U.submatrix e e = Eᵀ * U * E := by
      ext a b; simp [E, Matrix.mul_apply, Matrix.one_apply]
    rw [hsub, toLin'_apply, toLin'_apply]
    conv_rhs =>
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, transpose_transpose]
  rw [← isAlternating_pfaffian_eq (hU.submatrix e), IsAlternating.pfaffian_def, ← hcomp_ω,
    ← AlternatingMap.dividedPow_compLinearMap, AlternatingMap.compLinearMap_apply]
  congr 1; funext j; exact (hE_col j).symm

private lemma alternatingMap_finset_sum_apply {ι M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {k : ℕ} (s : Finset ι)
    (F : ι → M [⋀^Fin k]→ₗ[R] N) (v : Fin k → M) : (∑ i ∈ s, F i) v = ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Pfaffian of a sum of two alternating matrices.** Over any commutative ring `R`, for any
alternating `2m × 2m` matrices `U` and `V`,
`(U + V).pfaffian = ∑ S : EvenFinset (2 * m), evenComplSign S * U.principalSubPfaffian S.compl *
V.principalSubPfaffian S`. -/
theorem pfaffian_add_of_isAlternating {m : ℕ} {U V : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hU : U.IsAlternating) (hV : V.IsAlternating) :
    (U + V).pfaffian =
      ∑ S : EvenFinset (2 * m),
        evenComplSign S * U.principalSubPfaffian S.compl * V.principalSubPfaffian S := by
  have hUV : (U + V).IsAlternating := hU.add hV
  have hω : hUV.toAlternatingMap = hU.toAlternatingMap + hV.toAlternatingMap := by
    ext v; simp [IsAlternating.toAlternatingMap_apply, add_mulVec, dotProduct_add]
  rw [← isAlternating_pfaffian_eq hUV, IsAlternating.pfaffian_def, hω,
    AlternatingMap.dividedPow_add, alternatingMap_finset_sum_apply]
  let b : Fin (2 * m) → Fin (2 * m) → R := fun i ↦ Pi.single i 1
  let fiberFn : EvenFinset (2 * m) → Fin (m + 1) := fun S ↦
    ⟨S.compl.1.card / 2, by
      have hle : S.compl.1.card ≤ 2 * m := by simpa using Finset.card_le_univ S.compl.1
      omega⟩
  conv_rhs =>
    rw [← Finset.sum_fiberwise_of_maps_to (g := fiberFn) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdeg : 2 * i.1 + 2 * (m - i.1) = 2 * m := by omega
  let eFin : Fin (2 * i.1 + 2 * (m - i.1)) ≃o Fin (2 * m) := Fin.castOrderIso hdeg
  rw [AlternatingMap.domDomCongr_apply, alternating_wedge_apply_powersetCard]
  refine Finset.sum_bij
    (fun s _ ↦ (EvenFinset.ofPowersetCard
      (Set.powersetCard.ofFinEmbEquiv
        ((Set.powersetCard.ofFinEmbEquiv.symm s).trans eFin.toOrderEmbedding))).compl)
    (fun s _ ↦ by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Fin.ext (by simp [fiberFn])⟩)
    (fun s₁ _ s₂ _ heq ↦ by
      have hc := congrArg EvenFinset.compl heq
      rw [EvenFinset.compl_compl, EvenFinset.compl_compl] at hc
      have hemb := Set.powersetCard.ofFinEmbEquiv.injective
        (Subtype.ext (congrArg (fun S : EvenFinset (2 * m) ↦ S.1) hc))
      apply Set.powersetCard.ofFinEmbEquiv.symm.injective
      exact DFunLike.ext _ _ fun a ↦ eFin.injective (congrArg (fun f : _ ↪o _ ↦ f a) hemb))
    (fun S hS ↦ by
      have hScard : S.compl.1.card = 2 * i.1 := by
        have hfib : S.compl.1.card / 2 = i.1 := congrArg Fin.val (Finset.mem_filter.mp hS).2
        have hev := Nat.mul_div_cancel' (even_iff_two_dvd.mp S.compl.2)
        omega
      let g : Fin (2 * i.1) ↪o Fin (2 * i.1 + 2 * (m - i.1)) :=
        (S.compl.1.orderEmbOfFin hScard).trans eFin.symm.toOrderEmbedding
      refine ⟨Set.powersetCard.ofFinEmbEquiv g, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      have hg : g.trans eFin.toOrderEmbedding = S.compl.1.orderEmbOfFin hScard := by
        exact DFunLike.ext _ _ fun a ↦ by simp [g]
      have h2 : (Set.powersetCard.ofFinEmbEquiv (S.compl.1.orderEmbOfFin hScard)).1 =
          S.compl.1 := by
        change (Set.powersetCard.ofFinEmbEquiv
          (Set.powersetCard.ofFinEmbEquiv.symm ⟨S.compl.1, hScard⟩)).1 = S.compl.1
        rw [Equiv.apply_symm_apply]
      rw [EvenFinset.val_compl, EvenFinset.val_ofPowersetCard, Equiv.symm_apply_apply, hg, h2,
        EvenFinset.val_compl, _root_.compl_compl])
    fun s _ ↦ ?_
  let e₁ : Fin (2 * i.1) ↪o Fin (2 * m) :=
    (Set.powersetCard.ofFinEmbEquiv.symm s).trans eFin.toOrderEmbedding
  let t : Set.powersetCard (Fin (2 * i.1 + 2 * (m - i.1))) (2 * (m - i.1)) :=
    Set.powersetCard.compl (by simp [Nat.add_comm]) s
  let e₂ : Fin (2 * (m - i.1)) ↪o Fin (2 * m) :=
    (Set.powersetCard.ofFinEmbEquiv.symm t).trans eFin.toOrderEmbedding
  let s' : Set.powersetCard (Fin (2 * m)) (2 * i.1) := Set.powersetCard.ofFinEmbEquiv e₁
  let t' : Set.powersetCard (Fin (2 * m)) (2 * (m - i.1)) := Set.powersetCard.ofFinEmbEquiv e₂
  have hcomp₁ : (b ∘ ⇑(finCongr hdeg)) ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = b ∘ ⇑e₁ := rfl
  have hcomp₂ : (b ∘ ⇑(finCongr hdeg)) ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm t) = b ∘ ⇑e₂ := rfl
  rw [hcomp₁, hcomp₂, dividedPow_toAlternatingMap_basis_comp hU e₁,
    dividedPow_toAlternatingMap_basis_comp hV e₂]
  have hs'_symm : Set.powersetCard.ofFinEmbEquiv.symm s' = e₁ := Equiv.symm_apply_apply _ _
  have ht'_symm : Set.powersetCard.ofFinEmbEquiv.symm t' = e₂ := Equiv.symm_apply_apply _ _
  have hU_sub : (U.submatrix e₁ e₁).pfaffian =
      U.principalSubPfaffian (EvenFinset.ofPowersetCard s').compl.compl := by
    rw [EvenFinset.compl_compl]; symm
    exact principalSubPfaffian_eq_of_strictMono U (EvenFinset.ofPowersetCard s') e₁.strictMono
      (fun k ↦ by
        have hk : e₁ k ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm s') := by
          rw [hs'_symm]; exact ⟨k, rfl⟩
        rwa [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hk) s'.2
  have hcompl_st : (EvenFinset.ofPowersetCard s').compl = EvenFinset.ofPowersetCard t' := by
    apply Subtype.ext; ext x
    rw [EvenFinset.val_compl, EvenFinset.val_ofPowersetCard, EvenFinset.val_ofPowersetCard,
      Finset.mem_compl]
    change x ∉ s' ↔ x ∈ t'
    rw [← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,
      ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem, hs'_symm, ht'_symm]
    change x ∉ Set.range (⇑eFin ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) ↔
      x ∈ Set.range (⇑eFin ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm t))
    rw [Set.range_comp, Set.range_comp]
    conv_lhs => rw [← eFin.apply_symm_apply x]
    conv_rhs => rw [← eFin.apply_symm_apply x]
    rw [eFin.injective.mem_set_image, eFin.injective.mem_set_image,
      Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,
      Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    simp [t]
  have hV_sub : (V.submatrix e₂ e₂).pfaffian =
      V.principalSubPfaffian (EvenFinset.ofPowersetCard s').compl := by
    rw [hcompl_st]; symm
    exact principalSubPfaffian_eq_of_strictMono V (EvenFinset.ofPowersetCard t') e₂.strictMono
      (fun k ↦ by
        have hk : e₂ k ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm t') := by
          rw [ht'_symm]; exact ⟨k, rfl⟩
        rwa [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hk) t'.2
  have hdisj_st : Disjoint s.val t.val := by dsimp [t]; exact disjoint_compl_right
  have hdisj_st' : Disjoint s'.val t'.val := by
    change Disjoint (EvenFinset.ofPowersetCard s').1 (EvenFinset.ofPowersetCard t').1
    rw [← hcompl_st, EvenFinset.val_compl]; exact disjoint_compl_right
  have hperm_eq : Set.powersetCard.permOfDisjoint hdisj_st =
      Set.powersetCard.permOfDisjoint hdisj_st' := by
    have hemb1 := orderEmbOfFin_eq_castOrderIso rfl (Set.powersetCard.disjUnion hdisj_st).val
      (by ext y; simp [t]) (Set.powersetCard.disjUnion hdisj_st).prop
    have hemb2 := orderEmbOfFin_eq_castOrderIso hdeg (Set.powersetCard.disjUnion hdisj_st').val
      (by
        ext y
        rw [show (Set.powersetCard.disjUnion hdisj_st').val =
            s'.val.disjUnion t'.val hdisj_st' from rfl, Finset.mem_disjUnion]
        change y ∈ (EvenFinset.ofPowersetCard s').1 ∨ y ∈ (EvenFinset.ofPowersetCard t').1 ↔ _
        rw [← hcompl_st, EvenFinset.val_compl]
        simp only [Finset.mem_compl, Finset.mem_univ, iff_true]; tauto)
      (Set.powersetCard.disjUnion hdisj_st').prop
    refine Equiv.ext fun j ↦ eFin.injective ?_
    have hL := Set.powersetCard.orderEmbOfFin_permOfDisjoint s t hdisj_st j
    have hR := Set.powersetCard.orderEmbOfFin_permOfDisjoint s' t' hdisj_st' j
    rw [hemb1] at hL; rw [hemb2] at hR
    have hL' : Set.powersetCard.permOfDisjoint hdisj_st j =
        Sum.elim (Set.powersetCard.ofFinEmbEquiv.symm s)
          (Set.powersetCard.ofFinEmbEquiv.symm t) (finSumFinEquiv.symm j) := hL
    have hR' : eFin (Set.powersetCard.permOfDisjoint hdisj_st' j) =
        Sum.elim (Set.powersetCard.ofFinEmbEquiv.symm s')
          (Set.powersetCard.ofFinEmbEquiv.symm t') (finSumFinEquiv.symm j) := hR
    rw [hL', hR', hs'_symm, ht'_symm]
    rcases finSumFinEquiv.symm j with a | c <;> rfl
  have hsign : Set.powersetCard.sign s = Set.powersetCard.sign s' := by
    rw [Set.powersetCard.sign_eq_permOfDisjoint_sign (by simp) s t hdisj_st,
      Set.powersetCard.sign_eq_permOfDisjoint_sign (by rw [Fintype.card_fin]; exact hdeg)
        s' t' hdisj_st', hperm_eq]
  rw [hU_sub, hV_sub, hsign, evenComplSign_compl, evenComplSign_def]
  have hcast := powersetCard_sign_cast_card s'.1 s'.2
  change (Set.powersetCard.sign s' : ℤ) • (_ * _) =
    ((Set.powersetCard.sign ⟨s'.1, rfl⟩ : ℤ) : R) * _ * _
  rw [← hcast, zsmul_eq_mul, mul_assoc]

private def complShufflePerm {r q : ℕ} (S : EvenFinset (2 * (r + q))) (hS : S.1.card = 2 * r) :
    Equiv.Perm (Fin (2 * (r + q))) :=
  let hSc : S.compl.1.card = 2 * q := by rw [EvenFinset.card_compl, hS]; omega
  let s₁ : Set.powersetCard (Fin (2 * (r + q))) (2 * r) := ⟨S.1, hS⟩
  let s₂ : Set.powersetCard (Fin (2 * (r + q))) (2 * q) := ⟨S.compl.1, hSc⟩
  (finCongr (Nat.mul_add 2 r q).symm).permCongr
    (Set.powersetCard.permOfDisjoint (s := s₁) (t := s₂) disjoint_compl_right)

private lemma complShufflePerm_apply {r q : ℕ} (S : EvenFinset (2 * (r + q)))
    (hS : S.1.card = 2 * r) (hSc : S.compl.1.card = 2 * q)
    (j : Fin (2 * r + 2 * q)) :
    complShufflePerm S hS (finCongr (Nat.mul_add 2 r q).symm j) =
      Sum.elim (S.1.orderEmbOfFin hS) (S.compl.1.orderEmbOfFin hSc) (finSumFinEquiv.symm j) := by
  let s₁ : Set.powersetCard (Fin (2 * (r + q))) (2 * r) := ⟨S.1, hS⟩
  let s₂ : Set.powersetCard (Fin (2 * (r + q))) (2 * q) := ⟨S.compl.1, hSc⟩
  have hdisj : Disjoint s₁.val s₂.val := disjoint_compl_right
  have hembTot := orderEmbOfFin_eq_castOrderIso (Nat.mul_add 2 r q).symm
    (Set.powersetCard.disjUnion hdisj).val
    (by ext x; simp [s₁, s₂])
    (Set.powersetCard.disjUnion hdisj).prop
  have hj := Set.powersetCard.orderEmbOfFin_permOfDisjoint s₁ s₂ hdisj j
  rw [hembTot] at hj
  simpa [complShufflePerm, s₁, s₂, Equiv.permCongr_apply, Fin.castOrderIso] using hj

private lemma sign_complShufflePerm {r q : ℕ} (S : EvenFinset (2 * (r + q)))
    (hS : S.1.card = 2 * r) :
    ((Equiv.Perm.sign (complShufflePerm S hS) : ℤ) : R) = evenComplSign S := by
  have hSc : S.compl.1.card = 2 * q := by rw [EvenFinset.card_compl, hS]; omega
  let s₁ : Set.powersetCard (Fin (2 * (r + q))) (2 * r) := ⟨S.1, hS⟩
  let s₂ : Set.powersetCard (Fin (2 * (r + q))) (2 * q) := ⟨S.compl.1, hSc⟩
  have hdisj : Disjoint s₁.val s₂.val := disjoint_compl_right
  have hs1 : Equiv.Perm.sign (complShufflePerm S hS) =
      Equiv.Perm.sign (Set.powersetCard.permOfDisjoint hdisj) :=
    Equiv.Perm.sign_permCongr _ _
  have hs2 : Set.powersetCard.sign s₁ =
      Equiv.Perm.sign (Set.powersetCard.permOfDisjoint hdisj) :=
    Set.powersetCard.sign_eq_permOfDisjoint_sign
      (by rw [Fintype.card_fin]; exact (Nat.mul_add 2 r q).symm) s₁ s₂ hdisj
  rw [hs1, ← hs2, powersetCard_sign_cast_card S.1 hS, ← evenComplSign_def]

private lemma pfaffian_mul_coPfaffian_compl_sq_aux {r q : ℕ}
    {A : Matrix (Fin (2 * (r + q))) (Fin (2 * (r + q))) R} (hA : A.IsAlternating)
    (S : EvenFinset (2 * (r + q))) (hS : S.1.card = 2 * r) :
    evenComplSign S * A.pfaffian * ((coPfaffian A).principalSubPfaffian S.compl) ^ 2 =
      A.principalSubPfaffian S * A.pfaffian ^ q *
        (coPfaffian A).principalSubPfaffian S.compl := by
  have hSc : S.compl.1.card = 2 * q := by rw [EvenFinset.card_compl, hS]; omega
  let e₁ : Fin (2 * r) ↪o Fin (2 * (r + q)) := S.1.orderEmbOfFin hS
  let e₂ : Fin (2 * q) ↪o Fin (2 * (r + q)) := S.compl.1.orderEmbOfFin hSc
  let eTot : Fin (2 * r + 2 * q) ≃ Fin (2 * (r + q)) := finCongr (Nat.mul_add 2 r q).symm
  let σ : Equiv.Perm (Fin (2 * (r + q))) := complShufflePerm S hS
  let ψ_idx : Fin (2 * (r + q)) ≃ Fin (2 * r) ⊕ Fin (2 * q) := eTot.symm.trans finSumFinEquiv.symm
  let φ_idx : Fin (2 * r) ⊕ Fin (2 * q) ≃ Fin (2 * (r + q)) := ψ_idx.symm.trans σ
  have hφ_apply : ⇑φ_idx = Sum.elim e₁ e₂ := by
    ext x
    have hx : φ_idx x = σ (eTot (finSumFinEquiv x)) := rfl
    rw [hx, complShufflePerm_apply S hS hSc, Equiv.symm_apply_apply]
  have hφψ : φ_idx ∘ ψ_idx = ⇑σ := by ext x; simp [φ_idx, ψ_idx]
  let A_blk := A.submatrix φ_idx φ_idx
  let K_blk := (coPfaffian A).submatrix φ_idx φ_idx
  have hAK : A_blkᵀ * K_blk = A.pfaffian • 1 := by
    calc A_blkᵀ * K_blk
        = (Aᵀ).submatrix φ_idx φ_idx * (coPfaffian A).submatrix φ_idx φ_idx := rfl
      _ = (Aᵀ * coPfaffian A).submatrix φ_idx φ_idx :=
            submatrix_mul_equiv Aᵀ (coPfaffian A) φ_idx φ_idx φ_idx
      _ = ((A.pfaffian • (1 : Matrix (Fin (2 * (r + q))) (Fin (2 * (r + q))) R)).submatrix
            φ_idx φ_idx) := by rw [transpose_mul_coPfaffian hA]
      _ = A.pfaffian • 1 := by ext a b; simp [Matrix.one_apply]
  let A₁₁ := A.submatrix e₁ e₁
  let A₁₂ := A.submatrix e₁ e₂
  let A₂₁ := A.submatrix e₂ e₁
  let A₂₂ := A.submatrix e₂ e₂
  let K₁₁ := (coPfaffian A).submatrix e₁ e₁
  let K₁₂ := (coPfaffian A).submatrix e₁ e₂
  let K₂₁ := (coPfaffian A).submatrix e₂ e₁
  let K₂₂ := (coPfaffian A).submatrix e₂ e₂
  have hA_fb : A_blk = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext (a | b) (c | d) <;> simp [A_blk, hφ_apply, A₁₁, A₁₂, A₂₁, A₂₂]
  have hK_fb : K_blk = fromBlocks K₁₁ K₁₂ K₂₁ K₂₂ := by
    ext (a | b) (c | d) <;> simp [K_blk, hφ_apply, K₁₁, K₁₂, K₂₁, K₂₂]
  have hAK_fb : fromBlocks (A₁₁ᵀ * K₁₁ + A₂₁ᵀ * K₂₁) (A₁₁ᵀ * K₁₂ + A₂₁ᵀ * K₂₂)
      (A₁₂ᵀ * K₁₁ + A₂₂ᵀ * K₂₁) (A₁₂ᵀ * K₁₂ + A₂₂ᵀ * K₂₂) =
      fromBlocks (A.pfaffian • (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) R)) 0 0
        (A.pfaffian • (1 : Matrix (Fin (2 * q)) (Fin (2 * q)) R)) := by
    calc _ = (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ * fromBlocks K₁₁ K₁₂ K₂₁ K₂₂ := by
            rw [fromBlocks_transpose, fromBlocks_multiply]
      _ = A_blkᵀ * K_blk := by rw [← hA_fb, ← hK_fb]
      _ = A.pfaffian • 1 := hAK
      _ = _ := by rw [← fromBlocks_one, fromBlocks_smul]; simp
  have h12 : A₁₁ᵀ * K₁₂ + A₂₁ᵀ * K₂₂ = 0 := by simpa using congrArg toBlocks₁₂ hAK_fb
  have h22 : A₁₂ᵀ * K₁₂ + A₂₂ᵀ * K₂₂ = A.pfaffian • 1 := by simpa using congrArg toBlocks₂₂ hAK_fb
  let P_blk : Matrix (Fin (2 * r) ⊕ Fin (2 * q)) (Fin (2 * r) ⊕ Fin (2 * q)) R :=
    fromBlocks 1 K₁₂ 0 K₂₂
  have hA_blk_alt : A_blk.IsAlternating := hA.submatrix φ_idx
  have hK₂₂_alt : K₂₂.IsAlternating := (isAlternating_coPfaffian A).submatrix e₂
  have hA₁₁_neg : -A₁₁ᵀ = A₁₁ := by rw [(hA.submatrix e₁).transpose_eq_neg, neg_neg]
  have hA₁₂_neg : -A₁₂ᵀ = A₂₁ := by ext a b; simp [A₁₂, A₂₁, hA.apply_symm (e₂ a) (e₁ b)]
  have hPAP_blk : P_blkᵀ * A_blk * P_blk = fromBlocks A₁₁ 0 0 (A.pfaffian • K₂₂) := by
    have hAtP : A_blkᵀ * P_blk = fromBlocks A₁₁ᵀ 0 A₁₂ᵀ (A.pfaffian • 1) := by
      rw [hA_fb, fromBlocks_transpose, fromBlocks_multiply, h12, h22]; simp
    have hAP : A_blk * P_blk = fromBlocks A₁₁ 0 A₂₁ (-(A.pfaffian • 1)) := by
      calc A_blk * P_blk = -A_blkᵀ * P_blk := by rw [hA_blk_alt.transpose_eq_neg, neg_neg]
        _ = -(A_blkᵀ * P_blk) := neg_mul _ _
        _ = _ := by rw [hAtP, fromBlocks_neg, hA₁₁_neg, hA₁₂_neg, neg_zero]
    have h21_tr : K₁₂ᵀ * A₁₁ + K₂₂ᵀ * A₂₁ = 0 := by
      simpa [transpose_add, transpose_mul] using congrArg transpose h12
    have h22_smul : K₂₂ᵀ * -(A.pfaffian • 1) = A.pfaffian • K₂₂ := by
      rw [hK₂₂_alt.transpose_eq_neg, neg_mul_neg, mul_smul_comm, Matrix.mul_one]
    rw [Matrix.mul_assoc, hAP]
    change (fromBlocks 1 K₁₂ 0 K₂₂)ᵀ * fromBlocks A₁₁ 0 A₂₁ (-(A.pfaffian • 1)) = _
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp only [transpose_one, transpose_zero, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.mul_zero, zero_add, h21_tr, h22_smul]
  let P_fin := P_blk.submatrix ψ_idx ψ_idx
  have hA_fin : A_blk.submatrix ψ_idx ψ_idx = A.submatrix σ σ := by
    rw [submatrix_submatrix, hφψ]
  have hPAP_fin : P_finᵀ * (A.submatrix σ σ) * P_fin =
      (blockDiagFin A₁₁ (A.pfaffian • K₂₂)).submatrix
        (finCongr (Nat.mul_add 2 r q)) (finCongr (Nat.mul_add 2 r q)) := by
    calc P_finᵀ * (A.submatrix σ σ) * P_fin
        = (P_blkᵀ).submatrix ψ_idx ψ_idx * A_blk.submatrix ψ_idx ψ_idx *
            P_blk.submatrix ψ_idx ψ_idx := by rw [← hA_fin]; rfl
      _ = (P_blkᵀ * A_blk * P_blk).submatrix ψ_idx ψ_idx := by
            rw [submatrix_mul_equiv (P_blkᵀ) A_blk ψ_idx ψ_idx ψ_idx,
              submatrix_mul_equiv (P_blkᵀ * A_blk) P_blk ψ_idx ψ_idx ψ_idx]
      _ = (fromBlocks A₁₁ 0 0 (A.pfaffian • K₂₂)).submatrix ψ_idx ψ_idx := by rw [hPAP_blk]
      _ = _ := by rw [blockDiagFin_def, submatrix_submatrix]; ext x y; simp [ψ_idx, eTot]
  have hAσ_alt : (A.submatrix σ σ).IsAlternating := hA.submatrix σ
  have hlhs : (P_finᵀ * (A.submatrix σ σ) * P_fin).pfaffian =
      evenComplSign S * A.pfaffian * ((coPfaffian A).principalSubPfaffian S.compl) ^ 2 := by
    rw [pfaffian_transpose_mul_mul hAσ_alt.transpose_eq_neg hAσ_alt.diag_eq_zero P_fin,
      pfaffian_submatrix_perm_of_isAlt hA.transpose_eq_neg hA.diag_eq_zero σ]
    have hPdet : P_fin.det = ((coPfaffian A).principalSubPfaffian S.compl) ^ 2 := by
      rw [det_submatrix_equiv_self ψ_idx P_blk, det_fromBlocks_zero₂₁, det_one, one_mul,
        ← hK₂₂_alt.pfaffian_sq_eq_det, isAlternating_pfaffian_eq hK₂₂_alt,
        ← principalSubPfaffian_eq_of_strictMono (coPfaffian A) S.compl e₂.strictMono
          (fun k ↦ Finset.orderEmbOfFin_mem _ _ k) hSc]
    rw [hPdet, sign_complShufflePerm S hS]; ring
  have hrhs : (P_finᵀ * (A.submatrix σ σ) * P_fin).pfaffian =
      A.principalSubPfaffian S * A.pfaffian ^ q *
        (coPfaffian A).principalSubPfaffian S.compl := by
    rw [hPAP_fin, pfaffian_blockDiagFin, pfaffian_smul,
      ← principalSubPfaffian_eq_of_strictMono A S e₁.strictMono
        (fun k ↦ Finset.orderEmbOfFin_mem _ _ k) hS,
      ← principalSubPfaffian_eq_of_strictMono (coPfaffian A) S.compl e₂.strictMono
        (fun k ↦ Finset.orderEmbOfFin_mem _ _ k) hSc]
    ring
  exact hlhs.symm.trans hrhs

private lemma generic_coPfaffian_principalSubPfaffian_ne_zero {r q : ℕ}
    (S : EvenFinset (2 * (r + q))) (hS : S.1.card = 2 * r) :
    (coPfaffian (genericSkewMatrix ℤ (2 * (r + q)))).principalSubPfaffian S.compl ≠ 0 := by
  have hSc : S.compl.1.card = 2 * q := by rw [EvenFinset.card_compl, hS]; omega
  let e₂ : Fin (2 * q) ↪o Fin (2 * (r + q)) := S.compl.1.orderEmbOfFin hSc
  let eTot : Fin (2 * r + 2 * q) ≃ Fin (2 * (r + q)) := finCongr (Nat.mul_add 2 r q).symm
  let σ : Equiv.Perm (Fin (2 * (r + q))) := complShufflePerm S hS
  have hσ_inr : ∀ b : Fin (2 * q), σ.symm (e₂ b) = eTot (Fin.natAdd (2 * r) b) := by
    intro b
    apply σ.injective
    rw [Equiv.apply_symm_apply, complShufflePerm_apply S hS hSc]
    have hfs : finSumFinEquiv.symm (Fin.natAdd (2 * r) b) = Sum.inr b :=
      finSumFinEquiv.symm_apply_apply (Sum.inr b)
    rw [hfs]; rfl
  let J := symplecticBlockDiag (r + q) ℤ
  let A₀ : Matrix (Fin (2 * (r + q))) (Fin (2 * (r + q))) ℤ := J.submatrix σ.symm σ.symm
  have hJ_alt : J.IsAlternating := isAlternating_symplecticBlockDiag (r + q) ℤ
  have hA₀_alt : A₀.IsAlternating := hJ_alt.submatrix σ.symm
  let ev : MvPolynomial (StrictUpperIdx (2 * (r + q))) ℤ →+* ℤ :=
    MvPolynomial.eval (strictUpperOfMatrix A₀)
  intro hzero
  have hev_zero : ev ((coPfaffian (genericSkewMatrix ℤ (2 * (r + q)))).principalSubPfaffian
      S.compl) = 0 := by rw [hzero, map_zero]
  have hG_map : (genericSkewMatrix ℤ (2 * (r + q))).map ev = A₀ := by
    have hmap_alt : ((genericSkewMatrix ℤ (2 * (r + q))).map ev).IsAlternating :=
      (isAlternating_genericSkewMatrix ℤ (2 * (r + q))).map ev
    rw [← ofStrictUpper_strictUpperOfMatrix hmap_alt, ← ofStrictUpper_strictUpperOfMatrix hA₀_alt]
    congr 1; ext e
    simp [ev, genericSkewMatrix_apply_of_lt e.2, strictUpperOfMatrix_apply]
  rw [RingHom.map_principalSubPfaffian, RingHom.map_coPfaffian, hG_map] at hev_zero
  have hA₀_mul : A₀ * A₀ᵀ = 1 := by
    calc A₀ * A₀ᵀ
        = J.submatrix σ.symm σ.symm * (Jᵀ).submatrix σ.symm σ.symm := rfl
      _ = (J * Jᵀ).submatrix σ.symm σ.symm :=
            submatrix_mul_equiv J Jᵀ σ.symm σ.symm σ.symm
      _ = (1 : Matrix (Fin (2 * (r + q))) (Fin (2 * (r + q))) ℤ).submatrix σ.symm σ.symm := by
            rw [hJ_alt.transpose_eq_neg, mul_neg, symplecticBlockDiag_mul_symplecticBlockDiag,
              neg_neg]
      _ = 1 := submatrix_one_equiv _
  have hcoA₀ : coPfaffian A₀ = A₀.pfaffian • A₀ := by
    calc coPfaffian A₀
        = (A₀ * A₀ᵀ) * coPfaffian A₀ := by rw [hA₀_mul, Matrix.one_mul]
      _ = A₀ * (A₀ᵀ * coPfaffian A₀) := Matrix.mul_assoc _ _ _
      _ = A₀ * (A₀.pfaffian • 1) := by rw [transpose_mul_coPfaffian hA₀_alt]
      _ = A₀.pfaffian • A₀ := by rw [mul_smul_comm, Matrix.mul_one]
  have hA₀_pf : A₀.pfaffian = (Equiv.Perm.sign σ.symm : ℤ) := by
    rw [pfaffian_submatrix_perm_of_isAlt hJ_alt.transpose_eq_neg hJ_alt.diag_eq_zero σ.symm,
      ← isAlternating_pfaffian_eq hJ_alt, pfaffian_symplecticBlockDiag, mul_one, Int.cast_id]
  have hsub_J : A₀.submatrix e₂ e₂ = symplecticBlockDiag q ℤ := by
    ext a b
    simp only [A₀, submatrix_apply, hσ_inr, J, symplecticBlockDiag_apply]
    have ha_val : (eTot (Fin.natAdd (2 * r) a) : ℕ) = 2 * r + (a : ℕ) := rfl
    have hb_val : (eTot (Fin.natAdd (2 * r) b) : ℕ) = 2 * r + (b : ℕ) := rfl
    rw [ha_val, hb_val]
    have hda : (2 * r + (a : ℕ)) / 2 = r + (a : ℕ) / 2 := by omega
    have hdb : (2 * r + (b : ℕ)) / 2 = r + (b : ℕ) / 2 := by omega
    have hma : (2 * r + (a : ℕ)) % 2 = (a : ℕ) % 2 := by omega
    have hmb : (2 * r + (b : ℕ)) % 2 = (b : ℕ) % 2 := by omega
    simp only [hda, hdb, hma, hmb, Nat.add_left_cancel_iff]
  have hsm : (A₀.pfaffian • A₀).submatrix e₂ e₂ = A₀.pfaffian • (A₀.submatrix e₂ e₂) := rfl
  rw [hcoA₀, principalSubPfaffian_eq_of_strictMono _ S.compl e₂.strictMono
      (fun k ↦ Finset.orderEmbOfFin_mem _ _ k) hSc,
    hsm, hsub_J, pfaffian_smul,
    ← isAlternating_pfaffian_eq (isAlternating_symplecticBlockDiag q ℤ),
    pfaffian_symplecticBlockDiag, mul_one, hA₀_pf] at hev_zero
  exact (IsUnit.pow q (Equiv.Perm.sign σ.symm).isUnit).ne_zero hev_zero

/-- **Universal denominator-free Jacobi complementary Pfaffian identity.** Over any commutative
ring `R`, for any alternating `2m × 2m` matrix `A` and any even subset `S : EvenFinset (2 * m)`,
`evenComplSign S * A.pfaffian * (coPfaffian A).principalSubPfaffian S.compl =
A.principalSubPfaffian S * A.pfaffian ^ (m - S.1.card / 2)`. -/
theorem pfaffian_mul_principalSubPfaffian_coPfaffian_compl {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating)
    (S : EvenFinset (2 * m)) :
    evenComplSign S * A.pfaffian * (coPfaffian A).principalSubPfaffian S.compl =
      A.principalSubPfaffian S * A.pfaffian ^ (m - S.1.card / 2) := by
  suffices hgen : ∀ (m₀ r : ℕ) (_ : r ≤ m₀)
      (A' : Matrix (Fin (2 * m₀)) (Fin (2 * m₀)) R) (_ : A'.IsAlternating)
      (S' : EvenFinset (2 * m₀)) (_ : S'.1.card = 2 * r),
      evenComplSign S' * A'.pfaffian * (coPfaffian A').principalSubPfaffian S'.compl =
        A'.principalSubPfaffian S' * A'.pfaffian ^ (m₀ - r) by
    have hS : S.1.card = 2 * (S.1.card / 2) :=
      (Nat.mul_div_cancel' (even_iff_two_dvd.mp S.2)).symm
    have hle : S.1.card ≤ 2 * m := by simpa using Finset.card_le_univ S.1
    exact hgen m (S.1.card / 2) (by omega) A hA S hS
  intro m₀ r hrm A' hA' S' hS'
  obtain ⟨q, rfl⟩ : ∃ q, m₀ = r + q := ⟨m₀ - r, (Nat.add_sub_of_le hrm).symm⟩
  rw [Nat.add_sub_cancel_left]
  let G := genericSkewMatrix ℤ (2 * (r + q))
  have hG_sq := pfaffian_mul_coPfaffian_compl_sq_aux
    (isAlternating_genericSkewMatrix ℤ (2 * (r + q))) S' hS'
  rw [sq, ← mul_assoc] at hG_sq
  have hG_id := mul_right_cancel₀ (generic_coPfaffian_principalSubPfaffian_ne_zero S' hS') hG_sq
  let φ : MvPolynomial (StrictUpperIdx (2 * (r + q))) ℤ →+* R :=
    MvPolynomial.eval₂Hom (algebraMap ℤ R) (strictUpperOfMatrix A')
  have hGA : G.map φ = A' := by
    have hmap_alt : (G.map φ).IsAlternating :=
      (isAlternating_genericSkewMatrix ℤ (2 * (r + q))).map φ
    rw [← ofStrictUpper_strictUpperOfMatrix hmap_alt, ← ofStrictUpper_strictUpperOfMatrix hA']
    congr 1; ext e
    simp [G, φ, genericSkewMatrix_apply_of_lt e.2, strictUpperOfMatrix_apply]
  have hφ := congrArg φ hG_id
  simp only [G] at hGA
  simp only [map_mul, map_pow, map_evenComplSign, RingHom.map_pfaffian,
    RingHom.map_principalSubPfaffian, RingHom.map_coPfaffian] at hφ
  simpa only [hGA] using hφ

/-- **Jacobi's complementary Pfaffian identity (unit-Pfaffian form).** For any alternating
`2m × 2m` matrix `A` over a commutative ring `R` with `u * A.pfaffian = 1` and any
`S : EvenFinset (2 * m)`,
`A.pfaffian * evenComplSign S * (u • coPfaffian A).principalSubPfaffian S.compl =
A.principalSubPfaffian S`. -/
theorem pfaffian_mul_evenComplSign_principalSubPfaffian_coPfaffian {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating) {u : R}
    (hu : u * A.pfaffian = 1) (S : EvenFinset (2 * m)) :
    A.pfaffian * evenComplSign S * (u • coPfaffian A).principalSubPfaffian S.compl =
      A.principalSubPfaffian S := by
  rw [principalSubPfaffian_smul, EvenFinset.half_card_compl]
  calc A.pfaffian * evenComplSign S *
          (u ^ (m - S.1.card / 2) * (coPfaffian A).principalSubPfaffian S.compl)
      = u ^ (m - S.1.card / 2) *
          (evenComplSign S * A.pfaffian * (coPfaffian A).principalSubPfaffian S.compl) := by ring
    _ = u ^ (m - S.1.card / 2) *
          (A.principalSubPfaffian S * A.pfaffian ^ (m - S.1.card / 2)) := by
        rw [pfaffian_mul_principalSubPfaffian_coPfaffian_compl hA S]
    _ = A.principalSubPfaffian S * (u * A.pfaffian) ^ (m - S.1.card / 2) := by
        rw [mul_pow]; ring
    _ = A.principalSubPfaffian S := by rw [hu, one_pow, mul_one]

end SumAndJacobi

/-! ### 4. Ishikawa–Wakayama Pfaffian Minor-Summation Formula and Witnesses -/

section IshikawaWakayama

variable {R : Type*} [CommRing R]

/-- **Ishikawa–Wakayama Pfaffian minor-summation formula (`Set.powersetCard` form).** Let `A` and
`B` be alternating `2m × 2m` matrices over a commutative ring `R` with `u * A.pfaffian = 1`, let
`C` be any `2m × 2m` matrix over `R`, and let `w : R`. Then
`A.pfaffian * (u • coPfaffian A + w • (C * B * Cᵀ)).pfaffian` equals the generating sum over
`0 ≤ r ≤ m` and `2r`-element subsets `s, s'` of `w ^ r * Pf(A[s]) * Pf(B[s']) * det(C[s, s'])`. -/
theorem pfaffian_coPfaffian_add_smul_mul_transpose {m : ℕ}
    {A B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (C : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (hA : A.IsAlternating) (hB : B.IsAlternating) {u : R} (hu : u * A.pfaffian = 1) (w : R) :
    A.pfaffian * (u • coPfaffian A + w • (C * B * Cᵀ)).pfaffian =
      ∑ r ∈ Finset.range (m + 1),
        w ^ r *
          ∑ s : Set.powersetCard (Fin (2 * m)) (2 * r),
            ∑ s' : Set.powersetCard (Fin (2 * m)) (2 * r),
              A.principalSubPfaffian (EvenFinset.ofPowersetCard s) *
                B.principalSubPfaffian (EvenFinset.ofPowersetCard s') *
                (C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
                  (Set.powersetCard.ofFinEmbEquiv.symm s')).det := by
  have hU : (u • coPfaffian A).IsAlternating := (isAlternating_coPfaffian A).smul u
  have hV : (w • (C * B * Cᵀ)).IsAlternating := (hB.mul_mul_transpose C).smul w
  rw [pfaffian_add_of_isAlternating hU hV, Finset.mul_sum]
  have hsimp : ∀ S : EvenFinset (2 * m),
      A.pfaffian *
        (evenComplSign S * (u • coPfaffian A).principalSubPfaffian S.compl *
          (w • (C * B * Cᵀ)).principalSubPfaffian S) =
      w ^ (S.1.card / 2) *
        (A.principalSubPfaffian S * (C * B * Cᵀ).principalSubPfaffian S) := by
    intro S
    rw [principalSubPfaffian_smul w]
    calc A.pfaffian *
            (evenComplSign S * (u • coPfaffian A).principalSubPfaffian S.compl *
              (w ^ (S.1.card / 2) * (C * B * Cᵀ).principalSubPfaffian S))
        = (A.pfaffian * evenComplSign S * (u • coPfaffian A).principalSubPfaffian S.compl) *
            (w ^ (S.1.card / 2) * (C * B * Cᵀ).principalSubPfaffian S) := by ring
      _ = w ^ (S.1.card / 2) *
            (A.principalSubPfaffian S * (C * B * Cᵀ).principalSubPfaffian S) := by
          rw [pfaffian_mul_evenComplSign_principalSubPfaffian_coPfaffian hA hu S]; ring
  simp_rw [hsimp]
  let cardHalf : EvenFinset (2 * m) → ℕ := fun S ↦ S.1.card / 2
  have hmaps : ∀ S ∈ (Finset.univ : Finset (EvenFinset (2 * m))),
      cardHalf S ∈ Finset.range (m + 1) := by
    intro S _
    rw [Finset.mem_range]
    have hle : S.1.card ≤ 2 * m := by simpa using Finset.card_le_univ S.1
    dsimp [cardHalf]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hbij :
      (∑ S ∈ Finset.univ.filter (fun S : EvenFinset (2 * m) ↦ cardHalf S = r),
        w ^ cardHalf S * (A.principalSubPfaffian S * (C * B * Cᵀ).principalSubPfaffian S)) =
      w ^ r *
        ∑ s : Set.powersetCard (Fin (2 * m)) (2 * r),
          A.principalSubPfaffian (EvenFinset.ofPowersetCard s) *
            (C * B * Cᵀ).principalSubPfaffian (EvenFinset.ofPowersetCard s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S hS ↦ ⟨S.1, Set.powersetCard.mem_iff.mpr (by
        have h1 : S.1.card / 2 = r := (Finset.mem_filter.mp hS).2
        obtain ⟨t, ht⟩ := even_iff_two_dvd.mp S.2
        rw [ht, Nat.mul_div_right _ (by decide)] at h1; rw [ht, h1])⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun S₁ _ S₂ _ h ↦ Subtype.ext (congrArg (fun S : Set.powersetCard (Fin (2 * m)) (2 * r) ↦
        (S.1 : Finset (Fin (2 * m)))) h))
      (fun s _ ↦ ⟨EvenFinset.ofPowersetCard s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (EvenFinset.ofPowersetCard s).1.card / 2 = r
        rw [EvenFinset.card_ofPowersetCard]; omega⟩, Subtype.ext rfl⟩)
      fun S hS ↦ by congr 1; exact congrArg (w ^ ·) (Finset.mem_filter.mp hS).2
  rw [hbij]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [principalSubPfaffian_mul_mul_transpose_ofPowersetCard hB C s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  ring

/-- `EvenFinset`-indexed form of the Ishikawa–Wakayama Pfaffian minor-summation formula. -/
theorem pfaffian_coPfaffian_add_smul_mul_transpose_evenFinset {m : ℕ}
    {A B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (C : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (hA : A.IsAlternating) (hB : B.IsAlternating) {u : R} (hu : u * A.pfaffian = 1) (w : R) :
    A.pfaffian * (u • coPfaffian A + w • (C * B * Cᵀ)).pfaffian =
      ∑ r ∈ Finset.range (m + 1),
        w ^ r *
          ∑ S : {S : EvenFinset (2 * m) // S.1.card = 2 * r},
            ∑ S' : {S' : EvenFinset (2 * m) // S'.1.card = 2 * r},
              A.principalSubPfaffian S.1 * B.principalSubPfaffian S'.1 *
                (C.submatrix (S.1.1.orderEmbOfFin S.2) (S'.1.1.orderEmbOfFin S'.2)).det := by
  rw [pfaffian_coPfaffian_add_smul_mul_transpose C hA hB hu w]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [← (EvenFinset.powersetCardEquiv (2 * m) r).sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← (EvenFinset.powersetCardEquiv (2 * m) r).sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma poly_pfaffian_coPfaffian_add_X_sq_smul_eq_sum {m : ℕ}
    {A B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (C : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (hA : A.IsAlternating) (hB : B.IsAlternating) {u : R} (hu : u * A.pfaffian = 1) :
    Polynomial.C A.pfaffian *
        ((u • coPfaffian A).map Polynomial.C +
          (Polynomial.X : Polynomial R) ^ 2 • (C * B * Cᵀ).map Polynomial.C).pfaffian =
      ∑ x ∈ Finset.range (m + 1),
        Polynomial.monomial (2 * x)
          (∑ s : Set.powersetCard (Fin (2 * m)) (2 * x),
            ∑ s' : Set.powersetCard (Fin (2 * m)) (2 * x),
              A.principalSubPfaffian (EvenFinset.ofPowersetCard s) *
                B.principalSubPfaffian (EvenFinset.ofPowersetCard s') *
                (C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
                  (Set.powersetCard.ofFinEmbEquiv.symm s')).det) := by
  let φ : R →+* Polynomial R := Polynomial.C
  let A' := A.map φ
  let B' := B.map φ
  let C' := C.map φ
  have hA' : A'.IsAlternating := hA.map φ
  have hB' : B'.IsAlternating := hB.map φ
  have hpfA' : A'.pfaffian = Polynomial.C A.pfaffian := (RingHom.map_pfaffian φ A).symm
  have hu' : Polynomial.C u * A'.pfaffian = 1 := by
    rw [hpfA', ← map_mul, hu, map_one]
  have hco : (u • coPfaffian A).map Polynomial.C = Polynomial.C u • coPfaffian A' := by
    apply Matrix.ext; intro i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul]
    congr 1
    exact congr_fun (congr_fun (RingHom.map_coPfaffian φ A) i) j
  have hCBC : (C * B * Cᵀ).map Polynomial.C = C' * B' * C'ᵀ := by
    apply Matrix.ext; intro i j
    simp [φ, B', C', Matrix.mul_apply, map_sum, map_mul]
  rw [← hpfA', hco, hCBC,
    pfaffian_coPfaffian_add_smul_mul_transpose C' hA' hB' hu' ((Polynomial.X : Polynomial R) ^ 2)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsum_map :
      (∑ s : Set.powersetCard (Fin (2 * m)) (2 * x),
        ∑ s' : Set.powersetCard (Fin (2 * m)) (2 * x),
          A'.principalSubPfaffian (EvenFinset.ofPowersetCard s) *
            B'.principalSubPfaffian (EvenFinset.ofPowersetCard s') *
            (C'.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
              (Set.powersetCard.ofFinEmbEquiv.symm s')).det) =
      Polynomial.C
        (∑ s : Set.powersetCard (Fin (2 * m)) (2 * x),
          ∑ s' : Set.powersetCard (Fin (2 * m)) (2 * x),
            A.principalSubPfaffian (EvenFinset.ofPowersetCard s) *
              B.principalSubPfaffian (EvenFinset.ofPowersetCard s') *
              (C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
                (Set.powersetCard.ofFinEmbEquiv.symm s')).det) := by
    simp only [map_sum, map_mul, RingHom.map_principalSubPfaffian, RingHom.map_det]; rfl
  rw [hsum_map, ← pow_mul, mul_comm ((Polynomial.X : Polynomial R) ^ (2 * x)),
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma polynomial_finset_sum_coeff {ι S : Type*} [Semiring S] (s : Finset ι)
    (f : ι → Polynomial S) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- **Polynomial coefficient extraction of the Ishikawa–Wakayama generating Pfaffian (`2r`-th
coefficient, `Set.powersetCard` form).** For `r ≤ m`, the degree-`2r` coefficient of
`C(Pf A) * Pf(u • coPfaffian A + X² • (C * B * Cᵀ))` in `Polynomial R` equals the `2r`-minor sum.
-/
theorem coeff_pfaffian_coPfaffian_add_X_sq_smul {m r : ℕ} (hr : r ≤ m)
    {A B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (C : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (hA : A.IsAlternating) (hB : B.IsAlternating) {u : R} (hu : u * A.pfaffian = 1) :
    (Polynomial.C A.pfaffian *
        ((u • coPfaffian A).map Polynomial.C +
          (Polynomial.X : Polynomial R) ^ 2 • (C * B * Cᵀ).map Polynomial.C).pfaffian).coeff
        (2 * r) =
      ∑ s : Set.powersetCard (Fin (2 * m)) (2 * r),
        ∑ s' : Set.powersetCard (Fin (2 * m)) (2 * r),
          A.principalSubPfaffian (EvenFinset.ofPowersetCard s) *
            B.principalSubPfaffian (EvenFinset.ofPowersetCard s') *
            (C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
              (Set.powersetCard.ofFinEmbEquiv.symm s')).det := by
  rw [poly_pfaffian_coPfaffian_add_X_sq_smul_eq_sum C hA hB hu, polynomial_finset_sum_coeff,
    Finset.sum_eq_single r]
  · rw [Polynomial.coeff_monomial_same]
  · intro x _ hxr
    exact Polynomial.coeff_monomial_of_ne _ (by omega)
  · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim

/-- `EvenFinset`-indexed form of `Matrix.coeff_pfaffian_coPfaffian_add_X_sq_smul`. -/
theorem coeff_pfaffian_coPfaffian_add_X_sq_smul_evenFinset {m r : ℕ} (hr : r ≤ m)
    {A B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (C : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (hA : A.IsAlternating) (hB : B.IsAlternating) {u : R} (hu : u * A.pfaffian = 1) :
    (Polynomial.C A.pfaffian *
        ((u • coPfaffian A).map Polynomial.C +
          (Polynomial.X : Polynomial R) ^ 2 • (C * B * Cᵀ).map Polynomial.C).pfaffian).coeff
        (2 * r) =
      ∑ S : {S : EvenFinset (2 * m) // S.1.card = 2 * r},
        ∑ S' : {S' : EvenFinset (2 * m) // S'.1.card = 2 * r},
          A.principalSubPfaffian S.1 * B.principalSubPfaffian S'.1 *
            (C.submatrix (S.1.1.orderEmbOfFin S.2) (S'.1.1.orderEmbOfFin S'.2)).det := by
  rw [coeff_pfaffian_coPfaffian_add_X_sq_smul hr C hA hB hu,
    ← (EvenFinset.powersetCardEquiv (2 * m) r).sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← (EvenFinset.powersetCardEquiv (2 * m) r).sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- **Odd-degree vanishing of the Ishikawa–Wakayama generating Pfaffian.** Every odd coefficient
`k` of `C(Pf A) * Pf(u • coPfaffian A + X² • (C * B * Cᵀ))` in `Polynomial R` vanishes. -/
theorem coeff_pfaffian_coPfaffian_add_X_sq_smul_of_odd {m k : ℕ} (hk : Odd k)
    {A B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (C : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (hA : A.IsAlternating) (hB : B.IsAlternating) {u : R} (hu : u * A.pfaffian = 1) :
    (Polynomial.C A.pfaffian *
        ((u • coPfaffian A).map Polynomial.C +
          (Polynomial.X : Polynomial R) ^ 2 • (C * B * Cᵀ).map Polynomial.C).pfaffian).coeff k =
      0 := by
  rw [poly_pfaffian_coPfaffian_add_X_sq_smul_eq_sum C hA hB hu, polynomial_finset_sum_coeff]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  obtain ⟨t, rfl⟩ := hk
  exact Polynomial.coeff_monomial_of_ne _ (by omega)

end IshikawaWakayama

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete `4 × 4` integer witness on `A = B = symplecticBlockDiag 2 ℤ` and non-diagonal shear
matrix `C = 1 + E_{0,2} + E_{1,3}` verifying that all hypotheses of
`Matrix.pfaffian_coPfaffian_add_smul_mul_transpose` hold jointly with non-trivial minor sum `11`
at `w = 2`. -/
theorem exists_four_int_pfaffian_coPfaffian_add_smul_ne_zero :
    ∃ A B C : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ,
      A = symplecticBlockDiag 2 ℤ ∧
        A.IsAlternating ∧ B.IsAlternating ∧
        (1 : ℤ) * A.pfaffian = 1 ∧
        A.pfaffian * ((1 : ℤ) • coPfaffian A + (2 : ℤ) • (C * B * Cᵀ)).pfaffian = 11 := by
  let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ := symplecticBlockDiag 2 ℤ
  let C : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
    1 + Matrix.single 0 2 1 + Matrix.single 1 3 1
  have hA : A.IsAlternating := isAlternating_symplecticBlockDiag 2 ℤ
  have hpfA : A.pfaffian = 1 := by
    rw [← isAlternating_pfaffian_eq hA, pfaffian_symplecticBlockDiag]
  refine ⟨A, A, C, rfl, hA, hA, by rw [hpfA, mul_one], ?_⟩
  rw [hpfA, one_mul, one_smul, coPfaffian_symplecticBlockDiag, pfaffian_fin_four]
  have hmul : ∀ i j : Fin (2 * 2),
      (A + (2 : ℤ) • (C * A * Cᵀ)) i j =
        A i j + 2 * ∑ k : Fin (2 * 2), ∑ l : Fin (2 * 2), C i k * A k l * C j l := by
    intro i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    congr 1; congr 1
    rw [Finset.sum_comm]
  have hsum4 : ∀ f : Fin (2 * 2) → ℤ, (∑ k : Fin (2 * 2), f k) = f 0 + f 1 + f 2 + f 3 :=
    Fin.sum_univ_four
  rw [hmul 0 1, hmul 2 3, hmul 0 2, hmul 1 3, hmul 0 3, hmul 1 2]
  simp only [A, C, hsum4, symplecticBlockDiag_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  norm_num

/-- Hypothesis-sharpness witness: over any nontrivial commutative ring `R`, there exists a
non-alternating `2 × 2` matrix `A` for which `Aᵀ * coPfaffian A ≠ A.pfaffian • 1`. -/
theorem exists_not_isAlternating_two_transpose_mul_coPfaffian_ne {R : Type*} [CommRing R]
    [Nontrivial R] :
    ∃ A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R,
      ¬ A.IsAlternating ∧ Aᵀ * coPfaffian A ≠ A.pfaffian • 1 := by
  let A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R := 1
  refine ⟨A, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 : A 0 0 = 0 := h.diag_eq_zero 0
    simp [A] at h00
  · have h01 := congr_fun (congr_fun h 0) 1
    simp only [A, transpose_one, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, show (0 : Fin (2 * 1)) ≠ 1 by decide, ↓reduceIte, mul_zero] at h01
    rw [coPfaffian_apply, pfaffianAdjugate_fin_two] at h01
    simp at h01

end Witnesses

end Matrix
