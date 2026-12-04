module

public import PaperLib.KnotTheory.PDCode.Alternating
public import TauCeti.KnotTheory.Khovanov.EulerCharacteristic

/-!
# Planarity, Mirror Inversion, and Trefoil Khovanov Categorification

This module establishes mirror inversion of the enhanced state sum and graded Khovanov Euler
characteristic for planar oriented PD-codes, re-exports connectivity, face count, and planarity of
the standard three-crossing oriented PD-code `TauCeti.rightHandedTrefoilPDCode` and its mirror from
`PaperLib.KnotTheory.PDCode.Alternating`, and evaluates their graded Khovanov Euler
characteristics in factored Jones-specialization and expanded Laurent forms together with trefoil
chirality:

1. **Mirror inversion (`TauCeti.OrientedPDCode.enhancedStateSum_mirror`,
   `TauCeti.OrientedPDCode.khovanovEulerChar_mirror`)**: reflecting an oriented PD-code applies
   `LaurentPolynomial.invert` (`q ↦ q⁻¹`) to `enhancedStateSum` and hence to `khovanovEulerChar`
   over any nontrivial Noetherian commutative ring satisfying `HasRankNullity`.
2. **Planarity of the right-handed and left-handed trefoil diagrams (re-exported from
   `PaperLib.KnotTheory.PDCode.Alternating`: `TauCeti.faceCount_rightHandedTrefoilPDCode`,
   `TauCeti.isConnected_rightHandedTrefoilPDCode`, `TauCeti.isPlanar_rightHandedTrefoilPDCode`,
   `TauCeti.isPlanar_mirror_rightHandedTrefoilPDCode`)**:
   the underlying `4`-valent crossing graph of `rightHandedTrefoilPDCode` is connected with `5`
   faces (`3 + 2`), providing `IsPlanar` for both `rightHandedTrefoilPDCode` and its mirror.
3. **Trefoil graded Khovanov Euler characteristic and chirality
   (`TauCeti.OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode_eq_mul`,
   `TauCeti.OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode`,
   `TauCeti.OrientedPDCode.khovanovEulerChar_mirror_rightHandedTrefoilPDCode_eq_mul`,
   `TauCeti.OrientedPDCode.khovanovEulerChar_mirror_rightHandedTrefoilPDCode`,
   `TauCeti.OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode_ne_mirror`)**: explicit
   Laurent polynomial evaluations `(T + T⁻¹)(T² + T⁶ - T⁸) = T + T³ + T⁵ - T⁹` and
   `(T + T⁻¹)(T⁻² + T⁻⁶ - T⁻⁸) = T⁻¹ + T⁻³ + T⁻⁵ - T⁻⁹`, chirality
   `χ_q Kh(D_tref) ≠ χ_q Kh(D_tref.mirror)`, and concrete integral specialization over `ℤ`.

## Main declarations

- `TauCeti.OrientedPDCode.enhancedStateSum_mirror`,
  `TauCeti.OrientedPDCode.khovanovEulerChar_mirror`: mirror inversion of the enhanced state sum and
  graded Khovanov Euler characteristic.
- `TauCeti.faceCount_rightHandedTrefoilPDCode`,
  `TauCeti.isConnected_rightHandedTrefoilPDCode`,
  `TauCeti.isPlanar_rightHandedTrefoilPDCode`,
  `TauCeti.isPlanar_mirror_rightHandedTrefoilPDCode`: re-exported from
  `PaperLib.KnotTheory.PDCode.Alternating` (face count, connectivity, and planarity of the
  right-handed trefoil diagram and its mirror).
- `TauCeti.OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode_eq_mul`,
  `TauCeti.OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode`,
  `TauCeti.OrientedPDCode.khovanovEulerChar_mirror_rightHandedTrefoilPDCode_eq_mul`,
  `TauCeti.OrientedPDCode.khovanovEulerChar_mirror_rightHandedTrefoilPDCode`,
  `TauCeti.OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode_ne_mirror`,
  `TauCeti.OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode_int`: factored and expanded
  graded Khovanov Euler characteristics and chirality of the right-handed and left-handed trefoil
  diagrams.
-/

public section

namespace TauCeti

open LaurentPolynomial

namespace OrientedPDCode

universe u

/-- Evaluating a Laurent polynomial `p : ℤ[T;T⁻¹]` at `-genericUnit ℤ` (`t^(1/2) = -T`) commutes
with the Laurent inversion `invert : T ↦ T⁻¹`. -/
private theorem invert_eval₂_neg_genericUnit (p : ℤ[T;T⁻¹]) :
    invert (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-genericUnit ℤ) p) =
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-genericUnit ℤ) (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [eval₂_C_mul_T, map_mul, map_mul, invert_C, invert_T, eval₂_C_mul_T,
      Int.coe_castRingHom, map_intCast]
    congr 1
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_zpow, hk.neg.neg_zpow, genericUnit_zpow_val, genericUnit_zpow_val, invert_T]
    · rw [hk.neg_zpow, hk.neg.neg_zpow, Units.val_neg, Units.val_neg, genericUnit_zpow_val,
        genericUnit_zpow_val, map_neg, invert_T]

/-- Mirroring an oriented PD-code `D` applies `LaurentPolynomial.invert` (`T ↦ T⁻¹`) to its
enhanced state sum. -/
@[simp]
theorem enhancedStateSum_mirror {n : ℕ} (D : OrientedPDCode n) :
    D.mirror.enhancedStateSum = invert D.enhancedStateSum := by
  by_cases hpos : 0 < D.toPDCode.componentCount
  · have hpos' : 0 < D.mirror.toPDCode.componentCount := by
      simpa only [mirror_toPDCode, PDCode.componentCount_mirror] using hpos
    rw [enhancedStateSum_eq_mul_eval₂_jonesPolynomial D.mirror hpos',
      enhancedStateSum_eq_mul_eval₂_jonesPolynomial D hpos,
      jonesPolynomial_mirror, map_mul, invert_eval₂_neg_genericUnit]
    have hloop : invert (T 1 + T (-1) : ℤ[T;T⁻¹]) = T 1 + T (-1) := by
      simp [add_comm]
    rw [hloop]
  · have hn : n = 0 := by
      by_contra hn0
      exact hpos (D.toPDCode.componentCount_pos hn0)
    subst hn
    have hc0 : D.crossinglessComponentCount = 0 := by
      rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add] at hpos
      omega
    have hc0' : D.mirror.crossinglessComponentCount = 0 := by simpa using hc0
    rw [enhancedStateSum_eq_pow, enhancedStateSum_eq_pow, hc0, hc0', pow_zero, map_one]

/-- Over a nontrivial Noetherian commutative ring `R` satisfying `HasRankNullity`, mirroring a
planar oriented PD-code `D` applies `LaurentPolynomial.invert` (`q ↦ q⁻¹`) to its graded Khovanov
Euler characteristic `χ_q Kh(D; R)`. -/
theorem khovanovEulerChar_mirror {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (hMir : D.mirror.toPDCode.IsPlanar)
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    D.mirror.khovanovEulerChar hMir R = invert (D.khovanovEulerChar hD R) := by
  rw [khovanovEulerChar_eq_enhancedStateSum, khovanovEulerChar_eq_enhancedStateSum,
    enhancedStateSum_mirror]

/-! #### Graded Khovanov Euler characteristic and chirality of the trefoil -/

section TrefoilKhovanov

variable (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R]

/-- Factored Jones-specialization formula for the graded Khovanov Euler characteristic of the
right-handed trefoil over `R`:
`χ_q Kh(D_tref; R) = (T + T⁻¹) * (T² + T⁶ - T⁸)`. -/
theorem khovanovEulerChar_rightHandedTrefoilPDCode_eq_mul
    (hPlanar : rightHandedTrefoilPDCode.toPDCode.IsPlanar :=
      isPlanar_rightHandedTrefoilPDCode) :
    rightHandedTrefoilPDCode.khovanovEulerChar hPlanar R =
      (T 1 + T (-1)) * (T 2 + T 6 - T 8) := by
  rw [OrientedPDCode.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial _ hPlanar R
      (by simp), jonesPolynomial_rightHandedTrefoilPDCode]
  congr 1
  simp only [map_add, map_sub, eval₂_T, Even.neg_zpow (by decide : Even (2 : ℤ)),
    Even.neg_zpow (by decide : Even (6 : ℤ)), Even.neg_zpow (by decide : Even (8 : ℤ)),
    genericUnit_zpow_val]

/-- Expanded Laurent-polynomial formula for the graded Khovanov Euler characteristic of the
right-handed trefoil over `R`:
`χ_q Kh(D_tref; R) = T + T³ + T⁵ - T⁹`. -/
@[simp]
theorem khovanovEulerChar_rightHandedTrefoilPDCode
    (hPlanar : rightHandedTrefoilPDCode.toPDCode.IsPlanar :=
      isPlanar_rightHandedTrefoilPDCode) :
    rightHandedTrefoilPDCode.khovanovEulerChar hPlanar R =
      T 1 + T 3 + T 5 - T 9 := by
  rw [OrientedPDCode.khovanovEulerChar_eq_enhancedStateSum,
    enhancedStateSum_rightHandedTrefoilPDCode]

/-- Factored Jones-specialization formula for the graded Khovanov Euler characteristic of the
mirror (left-handed) trefoil diagram over `R`:
`χ_q Kh(D_tref.mirror; R) = (T + T⁻¹) * (T⁻² + T⁻⁶ - T⁻⁸)`. -/
theorem khovanovEulerChar_mirror_rightHandedTrefoilPDCode_eq_mul
    (hPlanarMir : rightHandedTrefoilPDCode.mirror.toPDCode.IsPlanar :=
      isPlanar_mirror_rightHandedTrefoilPDCode) :
    rightHandedTrefoilPDCode.mirror.khovanovEulerChar hPlanarMir R =
      (T 1 + T (-1)) * (T (-2) + T (-6) - T (-8)) := by
  rw [OrientedPDCode.khovanovEulerChar_mirror rightHandedTrefoilPDCode
      isPlanar_rightHandedTrefoilPDCode hPlanarMir R,
    khovanovEulerChar_rightHandedTrefoilPDCode_eq_mul R isPlanar_rightHandedTrefoilPDCode,
    map_mul]
  have hloop : invert (T 1 + T (-1) : ℤ[T;T⁻¹]) = T 1 + T (-1) := by
    simp [add_comm]
  rw [hloop]
  simp [invert_T]

/-- Expanded Laurent-polynomial formula for the graded Khovanov Euler characteristic of the
mirror (left-handed) trefoil diagram over `R`:
`χ_q Kh(D_tref.mirror; R) = T⁻¹ + T⁻³ + T⁻⁵ - T⁻⁹`. -/
theorem khovanovEulerChar_mirror_rightHandedTrefoilPDCode
    (hPlanarMir : rightHandedTrefoilPDCode.mirror.toPDCode.IsPlanar :=
      isPlanar_mirror_rightHandedTrefoilPDCode) :
    rightHandedTrefoilPDCode.mirror.khovanovEulerChar hPlanarMir R =
      T (-1) + T (-3) + T (-5) - T (-9) := by
  rw [OrientedPDCode.khovanovEulerChar_mirror rightHandedTrefoilPDCode
      isPlanar_rightHandedTrefoilPDCode hPlanarMir R,
    khovanovEulerChar_rightHandedTrefoilPDCode R isPlanar_rightHandedTrefoilPDCode]
  simp [invert_T]

/-- Khovanov Euler-characteristic chirality of the trefoil: over any nontrivial Noetherian
commutative ring `R` satisfying `HasRankNullity`, the right-handed trefoil diagram and its mirror
have distinct graded Khovanov Euler characteristics. -/
theorem khovanovEulerChar_rightHandedTrefoilPDCode_ne_mirror
    (hPlanar : rightHandedTrefoilPDCode.toPDCode.IsPlanar :=
      isPlanar_rightHandedTrefoilPDCode)
    (hPlanarMir : rightHandedTrefoilPDCode.mirror.toPDCode.IsPlanar :=
      isPlanar_mirror_rightHandedTrefoilPDCode) :
    rightHandedTrefoilPDCode.khovanovEulerChar hPlanar R ≠
      rightHandedTrefoilPDCode.mirror.khovanovEulerChar hPlanarMir R := by
  intro heq
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) heq
  rw [khovanovEulerChar_rightHandedTrefoilPDCode R hPlanar,
    khovanovEulerChar_mirror_rightHandedTrefoilPDCode R hPlanarMir] at hc
  simp at hc

end TrefoilKhovanov

/-- Concrete integral non-vacuity specialization: over `ℤ`, all typeclass hypotheses
(`[Nontrivial ℤ]`, `[IsNoetherianRing ℤ]`, `[HasRankNullity.{0} ℤ]`) are discharged automatically,
yielding `χ_q Kh(D_tref; ℤ) = T + T³ + T⁵ - T⁹` and
`χ_q Kh(D_tref; ℤ) ≠ χ_q Kh(D_tref.mirror; ℤ)`. -/
theorem khovanovEulerChar_rightHandedTrefoilPDCode_int :
    rightHandedTrefoilPDCode.khovanovEulerChar isPlanar_rightHandedTrefoilPDCode ℤ =
      T 1 + T 3 + T 5 - T 9 ∧
    rightHandedTrefoilPDCode.khovanovEulerChar isPlanar_rightHandedTrefoilPDCode ℤ ≠
      rightHandedTrefoilPDCode.mirror.khovanovEulerChar
        isPlanar_mirror_rightHandedTrefoilPDCode ℤ :=
  ⟨khovanovEulerChar_rightHandedTrefoilPDCode ℤ,
    khovanovEulerChar_rightHandedTrefoilPDCode_ne_mirror ℤ⟩

end OrientedPDCode

end TauCeti
