module

public import PaperLib.AlgebraicGeometry.ModularCurve.AnalyticGenus
public import PaperLib.AlgebraicGeometry.ModularCurve.RationalIsogeny.Basic
public import PaperLib.AlgebraicGeometry.ModularCurve.RationalIsogeny.Moduli
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import PaperLib.AlgebraicGeometry.ModularCurve.CongruenceIndex
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

/-!
# Genus Evaluations and Explicit Rational Cyclic Isogenies at Mazur–Kenku Levels

This module formalizes exact genus evaluations for $X_0(N)$ across all 15 genus-zero and 11
sporadic Mazur–Kenku levels together with explicit base-case and sharpness results under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Genus evaluations for $X_0(N)$**: exact evaluations of `CongruenceSubgroup.gamma0Genus N`
   for all `N` in the genus-`0` list `{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 25}` and
   all `N` in the sporadic list `{11, 14, 15, 17, 19, 21, 27, 37, 43, 67, 163}`
   (`gamma0Genus_eq_zero_of_mem_mazurKenkuGenusZeroLevels` and
   `gamma0Genus_pos_of_mem_mazurKenkuSporadicLevels`).
2. **Base-case and sharpness theorems**: explicit rational cyclic `N`-isogeny witnesses at
   `N = 1, 2, 3`, non-cyclicity of `[11]` on `37a1` (`degree = 121 ∉ mazurKenkuAllLevels`), and
   existence of a cyclic `29`-isogeny over `AlgebraicClosure ℚ` (`29 ∉ mazurKenkuAllLevels`).

## Main declarations

* `WeierstrassCurve.mazurKenkuGenusZeroLevels`, `WeierstrassCurve.mazurKenkuSporadicLevels`,
  `WeierstrassCurve.mazurKenkuAllLevels`, `WeierstrassCurve.mazurKenkuSporadicCount`
* `WeierstrassCurve.gamma0Genus_eq_zero_of_mem_mazurKenkuGenusZeroLevels`,
  `WeierstrassCurve.gamma0Genus_pos_of_mem_mazurKenkuSporadicLevels`
* `WeierstrassCurve.admitsCyclicIsogeny_curve37a1_one`,
  `WeierstrassCurve.admitsCyclicIsogeny_shortCurve_two`,
  `WeierstrassCurve.admitsCyclicIsogeny_shortCurve_three`,
  `WeierstrassCurve.not_isCyclicOfDegree_mulByInt_curve37a1_eleven`,
  `WeierstrassCurve.admitsCyclicIsogeny_curve37a1_algClosure_twentyNine`
-/

public section

open TauCeti TauCeti.Isogeny

/-! ### Exact genus evaluations for $X_0(N)$ at all Mazur–Kenku levels -/

namespace CongruenceSubgroup

private theorem gamma0Genus_eq_of_counts (N : ℕ) [NeZero N] (g ψ ε₂ ε₃ εinf : ℕ)
    (hψ : N.dedekindPsi = ψ)
    (h₂ : Fintype.card {x : ZMod N // x ^ 2 + 1 = 0} = ε₂)
    (h₃ : Fintype.card {x : ZMod N // x ^ 2 - x + 1 = 0} = ε₃)
    (hinf : ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) = εinf)
    (hcalc : 12 * ((g : ℤ) - 1) = (ψ : ℤ) - 3 * ε₂ - 4 * ε₃ - 6 * εinf) :
    gamma0Genus N = g := by
  have h := twelve_mul_gamma0Genus_sub_one N
  rw [orderTwoEllipticCount_Gamma0, orderThreeEllipticCount_Gamma0, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, h₂, h₃, hψ, ← Nat.cast_sum, hinf] at h
  omega

theorem gamma0Genus_five : gamma0Genus 5 = 0 :=
  (gamma0Genus_prime_eq_zero_iff (by decide)).mpr (Or.inr <| Or.inr <| Or.inl rfl)

theorem gamma0Genus_six : gamma0Genus 6 = 0 :=
  gamma0Genus_eq_of_counts 6 0 12 0 0 4 (by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.dedekindPsi_mul_of_coprime (by decide),
      Nat.dedekindPsi_prime (by decide), Nat.dedekindPsi_prime (by decide)])
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_seven : gamma0Genus 7 = 0 :=
  (gamma0Genus_prime_eq_zero_iff (by decide)).mpr (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)

theorem gamma0Genus_eight : gamma0Genus 8 = 0 :=
  gamma0Genus_eq_of_counts 8 0 12 0 0 4 (by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.dedekindPsi_prime_pow (by decide) (by decide)]; rfl)
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_nine : gamma0Genus 9 = 0 :=
  gamma0Genus_eq_of_counts 9 0 12 0 0 4 (by
    rw [show (9 : ℕ) = 3 ^ 2 from rfl, Nat.dedekindPsi_prime_pow (by decide) (by decide)]; rfl)
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_ten : gamma0Genus 10 = 0 :=
  gamma0Genus_eq_of_counts 10 0 18 2 0 4 (by
    rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.dedekindPsi_mul_of_coprime (by decide),
      Nat.dedekindPsi_prime (by decide), Nat.dedekindPsi_prime (by decide)])
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_eleven : gamma0Genus 11 = 1 :=
  (gamma0Genus_prime_eq_one_iff (by decide)).mpr (Or.inl rfl)

theorem gamma0Genus_twelve : gamma0Genus 12 = 0 :=
  gamma0Genus_eq_of_counts 12 0 24 0 0 6 (by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, Nat.dedekindPsi_mul_of_coprime (by decide),
      Nat.dedekindPsi_prime_pow (by decide) (by decide), Nat.dedekindPsi_prime (by decide)]; rfl)
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_thirteen : gamma0Genus 13 = 0 :=
  (gamma0Genus_prime_eq_zero_iff (by decide)).mpr (Or.inr <| Or.inr <| Or.inr <| Or.inr rfl)

theorem gamma0Genus_fourteen : gamma0Genus 14 = 1 :=
  gamma0Genus_eq_of_counts 14 1 24 0 0 4 (by
    rw [show (14 : ℕ) = 2 * 7 from rfl, Nat.dedekindPsi_mul_of_coprime (by decide),
      Nat.dedekindPsi_prime (by decide), Nat.dedekindPsi_prime (by decide)])
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_fifteen : gamma0Genus 15 = 1 :=
  gamma0Genus_eq_of_counts 15 1 24 0 0 4 (by
    rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.dedekindPsi_mul_of_coprime (by decide),
      Nat.dedekindPsi_prime (by decide), Nat.dedekindPsi_prime (by decide)])
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_sixteen : gamma0Genus 16 = 0 :=
  gamma0Genus_eq_of_counts 16 0 24 0 0 6 (by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.dedekindPsi_prime_pow (by decide) (by decide)]; rfl)
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_seventeen : gamma0Genus 17 = 1 :=
  (gamma0Genus_prime_eq_one_iff (by decide)).mpr (Or.inr <| Or.inl rfl)

theorem gamma0Genus_eighteen : gamma0Genus 18 = 0 :=
  gamma0Genus_eq_of_counts 18 0 36 0 0 8 (by
    rw [show (18 : ℕ) = 2 * 3 ^ 2 from rfl, Nat.dedekindPsi_mul_of_coprime (by decide),
      Nat.dedekindPsi_prime (by decide), Nat.dedekindPsi_prime_pow (by decide) (by decide)]; rfl)
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_nineteen : gamma0Genus 19 = 1 :=
  (gamma0Genus_prime_eq_one_iff (by decide)).mpr (Or.inr <| Or.inr rfl)

theorem gamma0Genus_twentyOne : gamma0Genus 21 = 1 :=
  gamma0Genus_eq_of_counts 21 1 32 0 2 4 (by
    rw [show (21 : ℕ) = 3 * 7 from rfl, Nat.dedekindPsi_mul_of_coprime (by decide),
      Nat.dedekindPsi_prime (by decide), Nat.dedekindPsi_prime (by decide)])
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_twentyFive : gamma0Genus 25 = 0 :=
  gamma0Genus_eq_of_counts 25 0 30 2 0 6 (by
    rw [show (25 : ℕ) = 5 ^ 2 from rfl, Nat.dedekindPsi_prime_pow (by decide) (by decide)]; rfl)
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_twentySeven : gamma0Genus 27 = 1 :=
  gamma0Genus_eq_of_counts 27 1 36 0 0 6 (by
    rw [show (27 : ℕ) = 3 ^ 3 from rfl, Nat.dedekindPsi_prime_pow (by decide) (by decide)]; rfl)
    (by decide) (by decide) (by decide) (by decide)

theorem gamma0Genus_thirtySeven : gamma0Genus 37 = 2 := by
  rw [gamma0Genus_prime_eq_ite (by decide) (by decide)]; norm_num

theorem gamma0Genus_fortyThree : gamma0Genus 43 = 3 := by
  rw [gamma0Genus_prime_eq_ite (by decide) (by decide)]; norm_num

theorem gamma0Genus_sixtySeven : gamma0Genus 67 = 5 := by
  rw [gamma0Genus_prime_eq_ite (by decide) (by decide)]; norm_num

theorem gamma0Genus_oneSixtyThree : gamma0Genus 163 = 13 := by
  have hp : Nat.Prime 163 := by decide +kernel
  rw [gamma0Genus_prime_eq_ite hp (by decide)]; norm_num

end CongruenceSubgroup

/-! ### Mazur–Kenku classification levels and exact rational point counts -/

namespace WeierstrassCurve

/-- The 15 genus-zero levels `g₀(N) = 0` where `Y₀(N)(ℚ)` is infinite. -/
def mazurKenkuGenusZeroLevels : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 25}

/-- The 11 sporadic positive-genus levels `g₀(N) > 0` admitting rational cyclic `N`-isogenies. -/
def mazurKenkuSporadicLevels : Finset ℕ :=
  {11, 14, 15, 17, 19, 21, 27, 37, 43, 67, 163}

/-- The complete set of 26 levels `N` for which `Y₀(N)(ℚ)` is nonempty. -/
def mazurKenkuAllLevels : Finset ℕ := mazurKenkuGenusZeroLevels ∪ mazurKenkuSporadicLevels

@[simp] theorem mazurKenkuAllLevels_def :
    mazurKenkuAllLevels = mazurKenkuGenusZeroLevels ∪ mazurKenkuSporadicLevels := by
  unfold mazurKenkuAllLevels; rfl

/-- Exact cardinality `#Y₀(N)(ℚ)` for each sporadic level `N ∈ mazurKenkuSporadicLevels`. -/
def mazurKenkuSporadicCount (N : ℕ) : ℕ :=
  match N with
  | 11 => 3 | 14 => 2 | 15 => 4 | 17 => 2 | 19 => 1 | 21 => 4
  | 27 => 1 | 37 => 2 | 43 => 1 | 67 => 1 | 163 => 1 | _ => 0

@[simp] theorem mazurKenkuSporadicCount_eleven : mazurKenkuSporadicCount 11 = 3 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_fourteen : mazurKenkuSporadicCount 14 = 2 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_fifteen : mazurKenkuSporadicCount 15 = 4 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_seventeen : mazurKenkuSporadicCount 17 = 2 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_nineteen : mazurKenkuSporadicCount 19 = 1 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_twentyOne : mazurKenkuSporadicCount 21 = 4 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_twentySeven : mazurKenkuSporadicCount 27 = 1 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_thirtySeven : mazurKenkuSporadicCount 37 = 2 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_fortyThree : mazurKenkuSporadicCount 43 = 1 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_sixtySeven : mazurKenkuSporadicCount 67 = 1 := by
  unfold mazurKenkuSporadicCount; rfl

@[simp] theorem mazurKenkuSporadicCount_oneSixtyThree : mazurKenkuSporadicCount 163 = 1 := by
  unfold mazurKenkuSporadicCount; rfl

theorem mazurKenkuSporadicCount_pos_of_mem {N : ℕ} (hN : N ∈ mazurKenkuSporadicLevels) :
    0 < mazurKenkuSporadicCount N := by
  fin_cases hN <;> decide

/-- Every level in `mazurKenkuGenusZeroLevels` has `gamma0Genus N = 0`. -/
theorem gamma0Genus_eq_zero_of_mem_mazurKenkuGenusZeroLevels {N : ℕ}
    (hN : N ∈ mazurKenkuGenusZeroLevels) : CongruenceSubgroup.gamma0Genus N = 0 := by
  fin_cases hN
  · exact CongruenceSubgroup.gamma0Genus_one
  · exact CongruenceSubgroup.gamma0Genus_two
  · exact CongruenceSubgroup.gamma0Genus_three
  · exact CongruenceSubgroup.gamma0Genus_four
  · exact CongruenceSubgroup.gamma0Genus_five
  · exact CongruenceSubgroup.gamma0Genus_six
  · exact CongruenceSubgroup.gamma0Genus_seven
  · exact CongruenceSubgroup.gamma0Genus_eight
  · exact CongruenceSubgroup.gamma0Genus_nine
  · exact CongruenceSubgroup.gamma0Genus_ten
  · exact CongruenceSubgroup.gamma0Genus_twelve
  · exact CongruenceSubgroup.gamma0Genus_thirteen
  · exact CongruenceSubgroup.gamma0Genus_sixteen
  · exact CongruenceSubgroup.gamma0Genus_eighteen
  · exact CongruenceSubgroup.gamma0Genus_twentyFive

/-- Every level in `mazurKenkuSporadicLevels` has strictly positive genus `0 < gamma0Genus N`. -/
theorem gamma0Genus_pos_of_mem_mazurKenkuSporadicLevels {N : ℕ}
    (hN : N ∈ mazurKenkuSporadicLevels) : 0 < CongruenceSubgroup.gamma0Genus N := by
  fin_cases hN
  · simp [CongruenceSubgroup.gamma0Genus_eleven]
  · simp [CongruenceSubgroup.gamma0Genus_fourteen]
  · simp [CongruenceSubgroup.gamma0Genus_fifteen]
  · simp [CongruenceSubgroup.gamma0Genus_seventeen]
  · simp [CongruenceSubgroup.gamma0Genus_nineteen]
  · simp [CongruenceSubgroup.gamma0Genus_twentyOne]
  · simp [CongruenceSubgroup.gamma0Genus_twentySeven]
  · simp [CongruenceSubgroup.gamma0Genus_thirtySeven]
  · simp [CongruenceSubgroup.gamma0Genus_fortyThree]
  · simp [CongruenceSubgroup.gamma0Genus_sixtySeven]
  · simp [CongruenceSubgroup.gamma0Genus_oneSixtyThree]

/-! ### Base-case and sharpness theorems (standard Lean axioms) -/

/-- Base case `N = 1`: `curve37a1 / ℚ` admits a cyclic `1`-isogeny (standard axioms only). -/
theorem admitsCyclicIsogeny_curve37a1_one :
    (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).AdmitsCyclicIsogeny ℚ 1 := by
  rw [admitsCyclicIsogeny_iff]
  refine ⟨inferInstance, _, inferInstance, Isogeny.id _, ?_⟩
  exact IsCyclicOfDegree.of_squarefree (Isogeny.id _) (Isogeny.degree_id _) squarefree_one

/-- Base case `N = 2`: `y² = x³ + 1` over `ℚ` admits a cyclic `2`-isogeny via `veluDegTwo`
(standard axioms only). -/
theorem admitsCyclicIsogeny_shortCurve_two :
    (shortCurve (0 : ℚ) 1).AdmitsCyclicIsogeny ℚ 2 := by
  rw [admitsCyclicIsogeny_iff]
  have hΔ : (shortCurve (0 : ℚ) 1).IsElliptic := by
    rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; norm_num
  have hx₀ : (-1 : ℚ) ^ 3 + 0 * (-1) + 1 = 0 := by norm_num
  have hcod := isElliptic_veluDegTwoCodomain hΔ hx₀
  refine ⟨hΔ, _, hcod, veluDegTwo hx₀, ?_⟩
  exact IsCyclicOfDegree.of_prime_charZero (veluDegTwo hx₀) (by decide) (degree_veluDegTwo hΔ hx₀)

/-- Base case `N = 3`: `y² = x³ + 1` over `ℚ` admits a cyclic `3`-isogeny via `veluDegThree`
at `(0, ±1)` (standard axioms only). -/
theorem admitsCyclicIsogeny_shortCurve_three :
    (shortCurve (0 : ℚ) 1).AdmitsCyclicIsogeny ℚ 3 := by
  rw [admitsCyclicIsogeny_iff]
  have hΔ : (shortCurve (0 : ℚ) 1).IsElliptic := by
    rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; norm_num
  have hψ₃ : 3 * (0 : ℚ) ^ 4 + 6 * 0 * 0 ^ 2 + 12 * 1 * 0 - 0 ^ 2 = 0 := by norm_num
  have hcod := isElliptic_veluDegThreeCodomain hΔ hψ₃
  refine ⟨hΔ, _, hcod, veluDegThree hψ₃, ?_⟩
  exact IsCyclicOfDegree.of_prime_charZero (veluDegThree hψ₃) (by decide)
    (degree_veluDegThree hΔ hψ₃)

/-- **Sharpness (cyclicity hypothesis cannot be dropped):** multiplication by `11` on
`curve37a1 / ℚ` is a `ℚ`-isogeny of degree `121 ∉ mazurKenkuAllLevels`, and is not cyclic
(standard axioms only). -/
theorem not_isCyclicOfDegree_mulByInt_curve37a1_eleven (hn : (11 : ℤ) ≠ 0 := by decide) :
    let W := TauCeti.WorkedExamples.curve37a1.baseChange ℚ
    let φ := mulByIntIsogenyOfNeZero W.toAffine hn
    φ.degree = 121 ∧ 121 ∉ mazurKenkuAllLevels ∧ ¬ IsCyclicOfDegree φ 121 := by
  let W := TauCeti.WorkedExamples.curve37a1.baseChange ℚ
  let φ := mulByIntIsogenyOfNeZero W.toAffine hn
  refine ⟨by rw [degree_mulByIntIsogenyOfNeZero]; norm_num, by decide, fun hcyc ↦ ?_⟩
  let _ := Classical.decEq (AlgebraicClosure ℚ)
  let Kbar := AlgebraicClosure ℚ
  have hmap_eq : φ.map (algebraMap ℚ Kbar) =
      mulByIntIsogenyOfNeZero (W.toAffine.map (algebraMap ℚ Kbar)) (by decide : (11 : ℤ) ≠ 0) :=
    (mulByIntIsogeny_map W.toAffine (algebraMap ℚ Kbar) _).trans
      ((mulByIntIsogeny_inj (W.toAffine.map (algebraMap ℚ Kbar)) _ _).mpr rfl)
  have hcard : Nat.card (φ.map (algebraMap ℚ Kbar)).ker = 121 := by
    rw [card_ker_eq_degree, degree_map, degree_mulByIntIsogenyOfNeZero]; norm_num
  have : Finite (φ.map (algebraMap ℚ Kbar)).ker := Nat.finite_of_card_ne_zero (by omega)
  have hexp : AddMonoid.exponent (φ.map (algebraMap ℚ Kbar)).ker ∣ 11 := by
    rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    rintro ⟨x, hx⟩; rw [hmap_eq, mem_ker_mulByIntIsogenyOfNeZero_iff] at hx
    exact Subtype.ext (by simpa [← natCast_zsmul] using hx)
  have hcyc_exp := IsAddCyclic.iff_exponent_eq_card.mp hcyc.isAddCyclic_ker
  rw [hcyc_exp, hcard] at hexp
  exact absurd hexp (by decide)

/-- **Sharpness (base field `ℚ` cannot be replaced by `ℚ̄`):** over `AlgebraicClosure ℚ`,
`curve37a1` admits a cyclic `29`-isogeny even though `29 ∉ mazurKenkuAllLevels`
(standard axioms only). -/
theorem admitsCyclicIsogeny_curve37a1_algClosure_twentyNine :
    (TauCeti.WorkedExamples.curve37a1.baseChange (AlgebraicClosure ℚ)).AdmitsCyclicIsogeny
      (AlgebraicClosure ℚ) 29 ∧ 29 ∉ mazurKenkuAllLevels := by
  refine ⟨?_, by decide⟩
  rw [admitsCyclicIsogeny_iff]
  let _ := Classical.decEq (AlgebraicClosure ℚ)
  let Kbar := AlgebraicClosure ℚ
  let W : WeierstrassCurve Kbar := TauCeti.WorkedExamples.curve37a1.baseChange Kbar
  have hEll : W.IsElliptic :=
    TauCeti.WorkedExamples.isElliptic_baseChange_curve37a1_of_isUnit
      (IsUnit.mk0 (37 : Kbar) (by norm_num))
  let W' : WeierstrassCurve Kbar := W.toAffine⁄Kbar
  have hT : Nat.card (AddSubgroup.torsionBy W'.toAffine.Point (29 : ℤ)) = 29 ^ 2 := by
    have hcard := W'.natCard_torsionBy (n := (29 : ℤ)) (by norm_num)
    exact hcard
  have : Finite (AddSubgroup.torsionBy W'.toAffine.Point (29 : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hT]; norm_num)
  have := Fintype.ofFinite (AddSubgroup.torsionBy W'.toAffine.Point (29 : ℤ))
  have hnt : Nontrivial (AddSubgroup.torsionBy W'.toAffine.Point (29 : ℤ)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card, hT]; norm_num)
  obtain ⟨⟨P, hP⟩, hP0⟩ := exists_ne (0 : AddSubgroup.torsionBy W'.toAffine.Point (29 : ℤ))
  have hP_ne : P ≠ 0 := fun h0 ↦ hP0 (Subtype.ext h0)
  have h29P : (29 : ℕ) • P = 0 := by
    have hz : (29 : ℤ) • P = 0 := (Submodule.mem_torsionBy_iff (29 : ℤ) P).mp hP
    rwa [← natCast_zsmul]
  let G : AddSubgroup W'.toAffine.Point := AddSubgroup.zmultiples P
  have hcardG : Nat.card G = 29 := by
    have hdvd : Nat.card G ∣ 29 := by
      rw [Nat.card_zmultiples]; exact addOrderOf_dvd_of_nsmul_eq_zero h29P
    refine ((Nat.dvd_prime (by decide)).mp hdvd).resolve_left fun h1 ↦ ?_
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact hP_ne (congrArg Subtype.val
      (Subsingleton.elim (⟨P, AddSubgroup.mem_zmultiples P⟩ : G) 0))
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let φ := Affine.veluIsogeny W.toAffine G
  have hdeg : φ.degree = 29 := (Affine.degree_veluIsogeny W.toAffine G).trans hcardG
  refine ⟨hEll, Affine.veluCurve W.toAffine G, inferInstance, φ, ?_⟩
  exact IsCyclicOfDegree.of_prime_charZero φ (by decide) hdeg

end WeierstrassCurve
