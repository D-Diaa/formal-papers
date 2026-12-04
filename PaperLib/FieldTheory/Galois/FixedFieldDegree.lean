module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import TauCeti.FieldTheory.Galois.FiniteIndex

import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Fixed-Field Degree Divisibility, Identification, and Infinite Extensions

For an arbitrary field extension `K / F` (without assuming `K / F` is finite-dimensional, normal,
or separable) and a finite automorphism subgroup `H ≤ (K ≃ₐ[F] K)`, Artin's theorem gives
`[K : K^H] = Nat.card H`. Building on `TauCeti.FieldTheory.Galois.FixedField`,
`TauCeti.FieldTheory.Galois.FiniteIndex`, and `Mathlib.FieldTheory.RatFunc.IntermediateField`, this
module develops:

1. **Degree divisibility and fixed-field identification**: for any intermediate field
   `L ≤ IntermediateField.fixedField H`, `Nat.card H ∣ Module.finrank L K`, and when
   `0 < Module.finrank L K` (excluding the degenerate infinite-dimensional totalized default
   `finrank = 0`), any of `Module.finrank L K ≤ Nat.card H`,
   `Module.finrank L K < 2 * Nat.card H`, or `Module.finrank L K = Nat.card H` forces
   `L = IntermediateField.fixedField H`, together with simple-adjunction `F⟮α⟯` and `RatFunc`
   numerator/denominator degree specializations.
2. **Relative finite-index identification**: for arbitrary subgroups `V ≤ U` of `K ≃ₐ[F] K` and
   intermediate fields `fixedField U ≤ L ≤ fixedField V`, divisibility of relative degrees into
   `V.relIndex U` and identification `L = fixedField V` when `V` is closed, `V.relIndex U ≠ 0`,
   and `V.relIndex U < 2 * (fixedField U).relfinrank L`.
3. **Infinite extensions and rational function fields**: `¬ FiniteDimensional F K` implies
   `¬ FiniteDimensional F (fixedField H)` and `⊥ < fixedField H` for every finite subgroup `H`.
   In particular, `⊥ < IntermediateField.fixedField H` for every finite
   `H ≤ (RatFunc F ≃ₐ[F] RatFunc F)`, whereas for the full group `⊤`,
   `IntermediateField.fixedField (⊤ : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)) = ⊥ ↔ Infinite F`.
4. **Non-triviality and sharpness witnesses**: positive identification witnesses on
   `GaloisField 2 2 / ZMod 2` and `RatFunc K / K`, a negative sharpness witness on
   `RatFunc (ZMod 2)` for the `0 < Module.finrank L K` guard, and a negative sharpness witness on
   `RatFunc ℚ` for `[Finite H]` via translations.

## Main declarations

- `IntermediateField.natCard_dvd_finrank_of_le_fixedField`,
  `IntermediateField.natCard_dvd_finrank_adjoin_simple`
- `IntermediateField.eq_fixedField_of_le_of_finrank_le`,
  `IntermediateField.eq_fixedField_of_le_of_finrank_lt_two_mul`,
  `IntermediateField.eq_fixedField_of_le_of_finrank_eq`,
  `IntermediateField.eq_fixedField_iff_finrank_eq_of_le`,
  `IntermediateField.eq_fixedField_iff_finrank_le_of_le`,
  `IntermediateField.eq_fixedField_iff_finrank_lt_two_mul_of_le`
- `IntermediateField.adjoin_simple_eq_fixedField_of_finrank_le`,
  `IntermediateField.adjoin_simple_eq_fixedField_of_finrank_lt_two_mul`,
  `IntermediateField.adjoin_simple_eq_fixedField_of_finrank_eq`
- `RatFunc.natCard_dvd_max_natDegree_of_mem_fixedField`,
  `RatFunc.adjoin_simple_eq_fixedField_of_max_natDegree_le`,
  `RatFunc.adjoin_simple_eq_fixedField_of_max_natDegree_lt_two_mul`,
  `RatFunc.adjoin_simple_eq_fixedField_of_max_natDegree_eq`
- `IntermediateField.relfinrank_dvd_relIndex_of_le`,
  `IntermediateField.relfinrank_top_dvd_relIndex_of_le`,
  `IntermediateField.eq_fixedField_of_le_of_relIndex_lt_two_mul`,
  `IntermediateField.eq_fixedField_of_le_of_relIndex_le`
- `IntermediateField.not_finiteDimensional_fixedField`,
  `IntermediateField.fixedField_ne_bot_of_not_finiteDimensional`,
  `IntermediateField.bot_lt_fixedField_of_not_finiteDimensional`
- `RatFunc.fixedField_ne_bot`, `RatFunc.bot_lt_fixedField`,
  `RatFunc.fixedField_top_eq_bot_of_infinite`, `RatFunc.fixedField_top_eq_bot_iff`
- `IntermediateField.bot_eq_fixedField_top_galoisField_two_two`,
  `RatFunc.exists_adjoin_simple_eq_fixedField_ratFunc`,
  `RatFunc.bot_ne_fixedField_top_zmod_two`, `RatFunc.fixedField_top_rat_eq_bot`
-/

@[expose] public section

open scoped IntermediateField

/-! ### 1. Degree Divisibility and Fixed-Field Identification for Finite Subgroups -/

namespace IntermediateField

section FiniteSubgroupDegree

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma finrank_fixedField_eq_natCard (H : Subgroup (K ≃ₐ[F] K)) [Finite H] :
    Module.finrank (fixedField H) K = Nat.card H := by
  have := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card H K

/-- For any intermediate field `L` contained in the fixed field of a finite automorphism subgroup
`H ≤ (K ≃ₐ[F] K)` (with no finite-dimensionality or Galois assumption on `K / F`), `Nat.card H`
divides `Module.finrank L K`. When `K / L` is infinite-dimensional, both `Module.finrank L K` and
the divisibility hold trivially with `0`. -/
theorem natCard_dvd_finrank_of_le_fixedField {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {L : IntermediateField F K} (hL : L ≤ fixedField H) :
    Nat.card H ∣ Module.finrank L K := by
  rw [← finrank_fixedField_eq_natCard H]
  exact finrank_dvd_of_le_left hL

/-- Simple-adjunction specialization of `IntermediateField.natCard_dvd_finrank_of_le_fixedField`:
if `α ∈ fixedField H` for a finite subgroup `H ≤ (K ≃ₐ[F] K)`, then `Nat.card H` divides
`Module.finrank F⟮α⟯ K`. -/
theorem natCard_dvd_finrank_adjoin_simple {H : Subgroup (K ≃ₐ[F] K)} [Finite H] {α : K}
    (hα : α ∈ fixedField H) :
    Nat.card H ∣ Module.finrank F⟮α⟯ K :=
  natCard_dvd_finrank_of_le_fixedField (adjoin_simple_le_iff.mpr hα)

/-- If `L ≤ fixedField H` for a finite subgroup `H ≤ (K ≃ₐ[F] K)` and `0 < Module.finrank L K ≤
Nat.card H`, then `L = fixedField H`. The positivity guard `0 < Module.finrank L K` is essential to
rule out infinite-dimensional extensions `K / L` where `Module.finrank L K` defaults to `0`. -/
theorem eq_fixedField_of_le_of_finrank_le {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {L : IntermediateField F K} (hL : L ≤ fixedField H) (hpos : 0 < Module.finrank L K)
    (hle : Module.finrank L K ≤ Nat.card H) :
    L = fixedField H := by
  have : FiniteDimensional L K := Module.finite_of_finrank_pos hpos
  rw [← finrank_fixedField_eq_natCard H] at hle
  exact eq_of_le_of_finrank_le' hL hle

/-- If `L ≤ fixedField H` for a finite subgroup `H ≤ (K ≃ₐ[F] K)` and `0 < Module.finrank L K <
2 * Nat.card H`, then `L = fixedField H`, because `Nat.card H ∣ Module.finrank L K` forces
`Module.finrank L K = Nat.card H`. -/
theorem eq_fixedField_of_le_of_finrank_lt_two_mul {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {L : IntermediateField F K} (hL : L ≤ fixedField H) (hpos : 0 < Module.finrank L K)
    (hlt : Module.finrank L K < 2 * Nat.card H) :
    L = fixedField H := by
  obtain ⟨k, hk⟩ := natCard_dvd_finrank_of_le_fixedField hL
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hk
    omega
  have hk_le : k ≤ 1 := by
    by_contra hk2
    have hge : 2 ≤ k := by omega
    have hmul : 2 * Nat.card H ≤ Nat.card H * k := by nlinarith
    omega
  have hk_eq : k = 1 := by omega
  exact eq_fixedField_of_le_of_finrank_le hL hpos (by rw [hk, hk_eq, mul_one])

/-- If `L ≤ fixedField H` for a finite subgroup `H ≤ (K ≃ₐ[F] K)` and
`Module.finrank L K = Nat.card H`, then `L = fixedField H`. Here `0 < Module.finrank L K` is
automatic because `H` is nonempty and finite. -/
theorem eq_fixedField_of_le_of_finrank_eq {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {L : IntermediateField F K} (hL : L ≤ fixedField H)
    (heq : Module.finrank L K = Nat.card H) :
    L = fixedField H :=
  eq_fixedField_of_le_of_finrank_le hL (heq ▸ Nat.card_pos) heq.le

/-- Equivalence characterization of `L = fixedField H` via exact degree `Nat.card H` when
`L ≤ fixedField H` and `H` is finite. -/
theorem eq_fixedField_iff_finrank_eq_of_le {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {L : IntermediateField F K} (hL : L ≤ fixedField H) :
    L = fixedField H ↔ Module.finrank L K = Nat.card H :=
  ⟨fun h ↦ h ▸ finrank_fixedField_eq_natCard H, eq_fixedField_of_le_of_finrank_eq hL⟩

/-- Equivalence characterization of `L = fixedField H` via `0 < Module.finrank L K ≤ Nat.card H`
when `L ≤ fixedField H` and `H` is finite. -/
theorem eq_fixedField_iff_finrank_le_of_le {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {L : IntermediateField F K} (hL : L ≤ fixedField H) :
    L = fixedField H ↔ 0 < Module.finrank L K ∧ Module.finrank L K ≤ Nat.card H :=
  ⟨fun h ↦ by rw [h, finrank_fixedField_eq_natCard H]; exact ⟨Nat.card_pos, le_rfl⟩,
    fun ⟨hpos, hle⟩ ↦ eq_fixedField_of_le_of_finrank_le hL hpos hle⟩

/-- Equivalence characterization of `L = fixedField H` via `0 < Module.finrank L K < 2 * Nat.card H`
when `L ≤ fixedField H` and `H` is finite. -/
theorem eq_fixedField_iff_finrank_lt_two_mul_of_le {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {L : IntermediateField F K} (hL : L ≤ fixedField H) :
    L = fixedField H ↔ 0 < Module.finrank L K ∧ Module.finrank L K < 2 * Nat.card H :=
  ⟨fun h ↦ by
    rw [h, finrank_fixedField_eq_natCard H]
    have hpos : 0 < Nat.card H := Nat.card_pos
    exact ⟨hpos, by omega⟩,
    fun ⟨hpos, hlt⟩ ↦ eq_fixedField_of_le_of_finrank_lt_two_mul hL hpos hlt⟩

/-- Simple-adjunction fixed-field identification from `0 < Module.finrank F⟮α⟯ K ≤ Nat.card H`. -/
theorem adjoin_simple_eq_fixedField_of_finrank_le {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {α : K} (hα : α ∈ fixedField H) (hpos : 0 < Module.finrank F⟮α⟯ K)
    (hle : Module.finrank F⟮α⟯ K ≤ Nat.card H) :
    F⟮α⟯ = fixedField H :=
  eq_fixedField_of_le_of_finrank_le (adjoin_simple_le_iff.mpr hα) hpos hle

/-- Simple-adjunction fixed-field identification from `0 < Module.finrank F⟮α⟯ K < 2 * Nat.card H`.
-/
theorem adjoin_simple_eq_fixedField_of_finrank_lt_two_mul {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {α : K} (hα : α ∈ fixedField H) (hpos : 0 < Module.finrank F⟮α⟯ K)
    (hlt : Module.finrank F⟮α⟯ K < 2 * Nat.card H) :
    F⟮α⟯ = fixedField H :=
  eq_fixedField_of_le_of_finrank_lt_two_mul (adjoin_simple_le_iff.mpr hα) hpos hlt

/-- Simple-adjunction fixed-field identification from `Module.finrank F⟮α⟯ K = Nat.card H`. -/
theorem adjoin_simple_eq_fixedField_of_finrank_eq {H : Subgroup (K ≃ₐ[F] K)} [Finite H]
    {α : K} (hα : α ∈ fixedField H) (heq : Module.finrank F⟮α⟯ K = Nat.card H) :
    F⟮α⟯ = fixedField H :=
  eq_fixedField_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hα) heq

end FiniteSubgroupDegree

/-! ### 2. Relative Finite-Index Fixed-Field Identification -/

section RelativeFiniteIndex

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- For subgroups `V ≤ U` of `K ≃ₐ[F] K` and an intermediate field `L` with
`fixedField U ≤ L ≤ fixedField V`, the degree `[L : K^U]` divides `V.relIndex U`. -/
theorem relfinrank_dvd_relIndex_of_le {U V : Subgroup (K ≃ₐ[F] K)} (hVU : V ≤ U)
    {L : IntermediateField F K} (hUL : fixedField U ≤ L) (hLV : L ≤ fixedField V) :
    (fixedField U).relfinrank L ∣ V.relIndex U :=
  (dvd_of_mul_right_eq _ (relfinrank_mul_relfinrank hUL hLV)).trans
    (relfinrank_fixedField_dvd_relIndex hVU)

/-- For subgroups `V ≤ U` of `K ≃ₐ[F] K` and an intermediate field `L` with
`fixedField U ≤ L ≤ fixedField V`, the upper relative degree `[K^V : L]` divides `V.relIndex U`.
-/
theorem relfinrank_top_dvd_relIndex_of_le {U V : Subgroup (K ≃ₐ[F] K)} (hVU : V ≤ U)
    {L : IntermediateField F K} (hUL : fixedField U ≤ L) :
    L.relfinrank (fixedField V) ∣ V.relIndex U :=
  (relfinrank_dvd_of_le_left (fixedField V) hUL).trans (relfinrank_fixedField_dvd_relIndex hVU)

/-- If `V ≤ U` has finite relative index `V.relIndex U ≠ 0`, `V` is closed
(`(fixedField V).fixingSubgroup = V`), `fixedField U ≤ L ≤ fixedField V`, and
`V.relIndex U < 2 * (fixedField U).relfinrank L`, then `L = fixedField V`. -/
theorem eq_fixedField_of_le_of_relIndex_lt_two_mul {U V : Subgroup (K ≃ₐ[F] K)} (hVU : V ≤ U)
    (hidx : V.relIndex U ≠ 0) (hV : (fixedField V).fixingSubgroup = V)
    {L : IntermediateField F K} (hUL : fixedField U ≤ L) (hLV : L ≤ fixedField V)
    (hlt : V.relIndex U < 2 * (fixedField U).relfinrank L) :
    L = fixedField V := by
  have hmul : (fixedField U).relfinrank L * L.relfinrank (fixedField V) = V.relIndex U := by
    rw [relfinrank_mul_relfinrank hUL hLV, relfinrank_fixedField_eq_relIndex hVU hV]
  have htop_pos : 0 < L.relfinrank (fixedField V) := by
    by_contra h0
    have h0' : L.relfinrank (fixedField V) = 0 := by omega
    rw [h0', mul_zero] at hmul
    exact hidx hmul.symm
  have htop_le : L.relfinrank (fixedField V) ≤ 1 := by
    by_contra h2
    have hge : 2 ≤ L.relfinrank (fixedField V) := by omega
    have hmul_ge : 2 * (fixedField U).relfinrank L ≤
        (fixedField U).relfinrank L * L.relfinrank (fixedField V) := by nlinarith
    omega
  have htop_eq : L.relfinrank (fixedField V) = 1 := by omega
  exact le_antisymm hLV (relfinrank_eq_one_iff.mp htop_eq)

/-- Specialization of `IntermediateField.eq_fixedField_of_le_of_relIndex_lt_two_mul` when
`V.relIndex U ≤ (fixedField U).relfinrank L`. -/
theorem eq_fixedField_of_le_of_relIndex_le {U V : Subgroup (K ≃ₐ[F] K)} (hVU : V ≤ U)
    (hidx : V.relIndex U ≠ 0) (hV : (fixedField V).fixingSubgroup = V)
    {L : IntermediateField F K} (hUL : fixedField U ≤ L) (hLV : L ≤ fixedField V)
    (hle : V.relIndex U ≤ (fixedField U).relfinrank L) :
    L = fixedField V := by
  have hpos : 0 < (fixedField U).relfinrank L := lt_of_lt_of_le (Nat.pos_of_ne_zero hidx) hle
  exact eq_fixedField_of_le_of_relIndex_lt_two_mul hVU hidx hV hUL hLV (by omega)

end RelativeFiniteIndex

/-! ### 3. Non-Triviality of Fixed Fields in Infinite Extensions -/

section InfiniteExtension

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- If `K / F` is not finite-dimensional and `H ≤ (K ≃ₐ[F] K)` is finite, then `fixedField H` is
not finite-dimensional over `F`. -/
theorem not_finiteDimensional_fixedField (H : Subgroup (K ≃ₐ[F] K)) [Finite H]
    (hinf : ¬ FiniteDimensional F K) :
    ¬ FiniteDimensional F (fixedField H) := by
  intro
  exact hinf (FiniteDimensional.trans F (fixedField H) K)

/-- If `K / F` is not finite-dimensional and `H ≤ (K ≃ₐ[F] K)` is finite, then `fixedField H ≠ ⊥`.
-/
theorem fixedField_ne_bot_of_not_finiteDimensional (H : Subgroup (K ≃ₐ[F] K)) [Finite H]
    (hinf : ¬ FiniteDimensional F K) :
    fixedField H ≠ ⊥ := by
  intro hbot
  have hfd : FiniteDimensional F (⊥ : IntermediateField F K) := inferInstance
  rw [← hbot] at hfd
  exact not_finiteDimensional_fixedField H hinf hfd

/-- If `K / F` is not finite-dimensional and `H ≤ (K ≃ₐ[F] K)` is finite, then `⊥ < fixedField H`.
-/
theorem bot_lt_fixedField_of_not_finiteDimensional (H : Subgroup (K ≃ₐ[F] K)) [Finite H]
    (hinf : ¬ FiniteDimensional F K) :
    ⊥ < fixedField H :=
  bot_lt_iff_ne_bot.mpr (fixedField_ne_bot_of_not_finiteDimensional H hinf)

end InfiniteExtension

end IntermediateField

/-! ### 4. Rational Function Fields: Fixed-Field Degrees, Properness, and Dichotomy -/

namespace RatFunc

section FixedField

variable {F : Type*} [Field F]

private lemma not_finiteDimensional_ratFunc : ¬ FiniteDimensional F (RatFunc F) := by
  intro
  exact Algebra.transcendental_iff_not_isAlgebraic.mp (RatFunc.transcendental (K := F))
    (Algebra.IsAlgebraic.of_finite F (RatFunc F))

/-- Over any field `F`, the fixed field of a finite subgroup `H ≤ (RatFunc F ≃ₐ[F] RatFunc F)` is
strictly larger than the base field (`fixedField H ≠ ⊥`). -/
theorem fixedField_ne_bot (H : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)) [Finite H] :
    IntermediateField.fixedField H ≠ ⊥ :=
  IntermediateField.fixedField_ne_bot_of_not_finiteDimensional H not_finiteDimensional_ratFunc

/-- Order form of `RatFunc.fixedField_ne_bot`: `⊥ < IntermediateField.fixedField H` for every
finite subgroup `H ≤ (RatFunc F ≃ₐ[F] RatFunc F)`. -/
theorem bot_lt_fixedField (H : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)) [Finite H] :
    ⊥ < IntermediateField.fixedField H :=
  IntermediateField.bot_lt_fixedField_of_not_finiteDimensional H not_finiteDimensional_ratFunc

/-- For any rational function `f ∈ IntermediateField.fixedField H` of a finite subgroup
`H ≤ (RatFunc F ≃ₐ[F] RatFunc F)`, `Nat.card H` divides `max f.num.natDegree f.denom.natDegree`. -/
theorem natCard_dvd_max_natDegree_of_mem_fixedField
    {H : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)} [Finite H] {f : RatFunc F}
    (hf : f ∈ IntermediateField.fixedField H) :
    Nat.card H ∣ max f.num.natDegree f.denom.natDegree := by
  rw [← RatFunc.finrank_eq_max_natDegree f]
  exact IntermediateField.natCard_dvd_finrank_adjoin_simple hf

private lemma finrank_adjoin_simple_pos_of_not_exists_C {f : RatFunc F}
    (hf : ¬ ∃ c : F, f = RatFunc.C c) :
    0 < Module.finrank F⟮f⟯ (RatFunc F) := by
  rw [RatFunc.finrank_eq_max_natDegree f, lt_max_iff]
  by_contra h0
  simp only [not_or, not_lt, Nat.le_zero] at h0
  exact hf ((RatFunc.eq_C_iff f).mpr h0)

/-- If a nonconstant rational function `f ∈ IntermediateField.fixedField H` (for finite
`H ≤ (RatFunc F ≃ₐ[F] RatFunc F)`) satisfies `max f.num.natDegree f.denom.natDegree ≤ Nat.card H`,
then `F⟮f⟯ = IntermediateField.fixedField H`. -/
theorem adjoin_simple_eq_fixedField_of_max_natDegree_le
    {H : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)} [Finite H] {f : RatFunc F}
    (hf : f ∈ IntermediateField.fixedField H) (hnc : ¬ ∃ c : F, f = RatFunc.C c)
    (hle : max f.num.natDegree f.denom.natDegree ≤ Nat.card H) :
    F⟮f⟯ = IntermediateField.fixedField H :=
  IntermediateField.adjoin_simple_eq_fixedField_of_finrank_le hf
    (finrank_adjoin_simple_pos_of_not_exists_C hnc)
    ((RatFunc.finrank_eq_max_natDegree f).le.trans hle)

/-- If a nonconstant rational function `f ∈ IntermediateField.fixedField H` (for finite
`H ≤ (RatFunc F ≃ₐ[F] RatFunc F)`) satisfies
`max f.num.natDegree f.denom.natDegree < 2 * Nat.card H`, then
`F⟮f⟯ = IntermediateField.fixedField H`. -/
theorem adjoin_simple_eq_fixedField_of_max_natDegree_lt_two_mul
    {H : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)} [Finite H] {f : RatFunc F}
    (hf : f ∈ IntermediateField.fixedField H) (hnc : ¬ ∃ c : F, f = RatFunc.C c)
    (hlt : max f.num.natDegree f.denom.natDegree < 2 * Nat.card H) :
    F⟮f⟯ = IntermediateField.fixedField H :=
  IntermediateField.adjoin_simple_eq_fixedField_of_finrank_lt_two_mul hf
    (finrank_adjoin_simple_pos_of_not_exists_C hnc)
    ((RatFunc.finrank_eq_max_natDegree f).trans_lt hlt)

/-- If `f ∈ IntermediateField.fixedField H` (for finite `H ≤ (RatFunc F ≃ₐ[F] RatFunc F)`)
satisfies `max f.num.natDegree f.denom.natDegree = Nat.card H`, then
`F⟮f⟯ = IntermediateField.fixedField H`. -/
theorem adjoin_simple_eq_fixedField_of_max_natDegree_eq
    {H : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)} [Finite H] {f : RatFunc F}
    (hf : f ∈ IntermediateField.fixedField H)
    (heq : max f.num.natDegree f.denom.natDegree = Nat.card H) :
    F⟮f⟯ = IntermediateField.fixedField H :=
  IntermediateField.adjoin_simple_eq_fixedField_of_finrank_eq hf
    ((RatFunc.finrank_eq_max_natDegree f).trans heq)

private lemma translationAut_algebraMap (c : F) (r : Polynomial F) :
    RatFunc.translationAut c (algebraMap (Polynomial F) (RatFunc F) r) =
      algebraMap (Polynomial F) (RatFunc F) (r.comp (Polynomial.X + Polynomial.C c)) := by
  have halg : (RatFunc.translationAut c).toAlgHom.comp
      (IsScalarTower.toAlgHom F (Polynomial F) (RatFunc F)) =
      (IsScalarTower.toAlgHom F (Polynomial F) (RatFunc F)).comp
        (Polynomial.aeval (Polynomial.X + Polynomial.C c)) := by
    apply Polynomial.algHom_ext
    simp [RatFunc.translationAut_X]
  have hr := DFunLike.congr_fun halg r
  simpa [Polynomial.aeval_def, Polynomial.comp] using hr

private lemma mem_range_C_of_forall_translationAut [Infinite F] {f : RatFunc F}
    (hf : ∀ c : F, RatFunc.translationAut c f = f) :
    ∃ c : F, RatFunc.C c = f := by
  classical
  set p : Polynomial F := f.num
  set q : Polynomial F := f.denom
  have hq_ne : q ≠ 0 := f.denom_ne_zero
  have hq_eval : ∃ x₀ : F, q.eval x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Set.univ : Set F) ⊆ (q.roots.toFinset : Set F) := fun x _ ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hall x))
    exact Set.infinite_univ (q.roots.toFinset.finite_toSet.subset hsub)
  obtain ⟨x₀, hx₀⟩ := hq_eval
  have hfq : f * algebraMap (Polynomial F) (RatFunc F) q =
      algebraMap (Polynomial F) (RatFunc F) p := by
    rw [← RatFunc.num_div_denom f, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hq_ne)]
  have heval_eq (t : F) : p.eval x₀ * q.eval t = p.eval t * q.eval x₀ := by
    set c : F := t - x₀
    have hfix : RatFunc.translationAut c f = f := hf c
    have hmap := congrArg (RatFunc.translationAut c) hfq
    rw [map_mul, hfix, translationAut_algebraMap, translationAut_algebraMap] at hmap
    have hmul : algebraMap (Polynomial F) (RatFunc F)
        (p * q.comp (Polynomial.X + Polynomial.C c)) =
        algebraMap (Polynomial F) (RatFunc F)
        (p.comp (Polynomial.X + Polynomial.C c) * q) := by
      calc
        algebraMap (Polynomial F) (RatFunc F) (p * q.comp (Polynomial.X + Polynomial.C c))
          = (f * algebraMap (Polynomial F) (RatFunc F) q) *
              algebraMap (Polynomial F) (RatFunc F) (q.comp (Polynomial.X + Polynomial.C c)) := by
            rw [map_mul, hfq]
        _ = (f * algebraMap (Polynomial F) (RatFunc F) (q.comp (Polynomial.X + Polynomial.C c))) *
              algebraMap (Polynomial F) (RatFunc F) q := by ring
        _ = algebraMap (Polynomial F) (RatFunc F) (p.comp (Polynomial.X + Polynomial.C c)) *
              algebraMap (Polynomial F) (RatFunc F) q := by rw [hmap]
        _ = algebraMap (Polynomial F) (RatFunc F)
              (p.comp (Polynomial.X + Polynomial.C c) * q) := by rw [map_mul]
    have hpoly := RatFunc.algebraMap_injective F hmul
    have h0 := congrArg (Polynomial.eval x₀) hpoly
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, c, add_sub_cancel] at h0
    exact h0
  set P : Polynomial F := Polynomial.C (q.eval x₀) * p - Polynomial.C (p.eval x₀) * q
  have hP_zero : P = 0 := by
    by_contra hP_ne
    have hsub : (Set.univ : Set F) ⊆ (P.roots.toFinset : Set F) := fun t _ ↦ by
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ?_)
      simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C]
      rw [mul_comm (q.eval x₀), ← heval_eq t, sub_self]
    exact Set.infinite_univ (P.roots.toFinset.finite_toSet.subset hsub)
  have hC_eq : Polynomial.C (q.eval x₀) * p = Polynomial.C (p.eval x₀) * q :=
    sub_eq_zero.mp hP_zero
  have hrat := congrArg (algebraMap (Polynomial F) (RatFunc F)) hC_eq
  simp only [map_mul, RatFunc.algebraMap_C] at hrat
  rw [← hfq, ← mul_assoc] at hrat
  have hf_eq : RatFunc.C (q.eval x₀) * f = RatFunc.C (p.eval x₀) :=
    mul_right_cancel₀ (RatFunc.algebraMap_ne_zero hq_ne) hrat
  refine ⟨p.eval x₀ / q.eval x₀, ?_⟩
  rw [map_div₀, div_eq_iff ((map_ne_zero RatFunc.C).mpr hx₀), mul_comm]
  exact hf_eq.symm

private noncomputable def translationRingEquiv (c : F) : RatFunc F ≃+* RatFunc F :=
  (RatFunc.translationAut c).toRingEquiv

private lemma translationRingEquiv_X (c : F) :
    translationRingEquiv c X = X + C c :=
  RatFunc.translationAut_X c

private lemma mem_range_C_of_forall_translationRingEquiv [Infinite F] {f : RatFunc F}
    (hf : ∀ c : F, translationRingEquiv c f = f) :
    ∃ c : F, RatFunc.C c = f :=
  mem_range_C_of_forall_translationAut hf

/-- Over any infinite field `F`, the fixed field of the full automorphism group
`⊤ : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)` is `⊥` (the constants `F`), witnessed by the
translation automorphisms `RatFunc.translationAut c`. -/
theorem fixedField_top_eq_bot_of_infinite [Infinite F] :
    IntermediateField.fixedField (⊤ : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [IntermediateField.mem_fixedField_iff] at hf
  obtain ⟨c, hc⟩ := mem_range_C_of_forall_translationAut
    fun c ↦ hf (RatFunc.translationAut c) (Subgroup.mem_top _)
  exact IntermediateField.mem_bot.mpr ⟨c, by rw [RatFunc.algebraMap_eq_C, hc]⟩

/-- Dichotomy for the full fixed field of `RatFunc F`: `IntermediateField.fixedField ⊤ = ⊥` if and
only if the coefficient field `F` is infinite. -/
theorem fixedField_top_eq_bot_iff :
    IntermediateField.fixedField (⊤ : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)) = ⊥ ↔ Infinite F := by
  constructor
  · intro hbot
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    exact fixedField_ne_bot (⊤ : Subgroup (RatFunc F ≃ₐ[F] RatFunc F)) hbot
  · intro _
    exact fixedField_top_eq_bot_of_infinite

end FixedField

end RatFunc

/-! ### 5. Non-Triviality and Sharpness Witnesses -/

section Witnesses

namespace IntermediateField

/-- **Positive finite-Galois witness**: over `ZMod 2`, `GaloisField 2 2` has nontrivial
automorphism group of cardinality `2 = Module.finrank ⊥ (GaloisField 2 2)`, and
`IntermediateField.eq_fixedField_of_le_of_finrank_eq` identifies `⊥ = fixedField ⊤`. -/
theorem bot_eq_fixedField_top_galoisField_two_two :
    Nontrivial (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) ∧
      Nat.card (⊤ : Subgroup (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2)) = 2 ∧
      (⊥ : IntermediateField (ZMod 2) (GaloisField 2 2)) =
        fixedField (⊤ : Subgroup (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2)) := by
  have hcard_gal : Nat.card (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, GaloisField.finrank 2 (by decide)]
  have hcard_top :
      Nat.card (⊤ : Subgroup (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2)) = 2 := by
    rw [Subgroup.card_top, hcard_gal]
  have hnt : Nontrivial (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard_gal]
    decide
  have hfin : Module.finrank (⊥ : IntermediateField (ZMod 2) (GaloisField 2 2))
      (GaloisField 2 2) =
      Nat.card (⊤ : Subgroup (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2)) := by
    rw [finrank_bot', GaloisField.finrank 2 (by decide), hcard_top]
  exact ⟨hnt, hcard_top, eq_fixedField_of_le_of_finrank_eq bot_le hfin⟩

end IntermediateField

namespace RatFunc

/-- **Positive infinite-extension witness**: over any field `K`, inside `RatFunc K` (which is
infinite-dimensional over `K`), the involution `X ↦ 1 - X` generates a finite subgroup `H` of order
`2` fixing `X * (1 - X)`, and `RatFunc.adjoin_simple_eq_fixedField_of_max_natDegree_eq` identifies
`K⟮(X : RatFunc K) * (1 - X)⟯ = IntermediateField.fixedField H` with `⊥ < fixedField H < ⊤`. -/
theorem exists_adjoin_simple_eq_fixedField_ratFunc (K : Type*) [Field K] :
    ∃ H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K),
      Finite H ∧ Nat.card H = 2 ∧
        ⊥ < IntermediateField.fixedField H ∧ IntermediateField.fixedField H < ⊤ ∧
        K⟮(X : RatFunc K) * (1 - X)⟯ = IntermediateField.fixedField H := by
  let σ : RatFunc K ≃ₐ[K] RatFunc K := branchPointAut K (Equiv.swap 0 1)
  have hσ_X : σ X = 1 - X := branchPointAut_swap_zero_one_X
  have hσ_ne : σ ≠ 1 := by
    intro h1
    have hX := congrArg (fun τ : RatFunc K ≃ₐ[K] RatFunc K ↦ τ X) h1
    rw [hσ_X, AlgEquiv.one_apply] at hX
    have hpoly : (1 - Polynomial.X : Polynomial K) = Polynomial.X := by
      refine algebraMap_injective K ?_
      simpa [map_sub, map_one, algebraMap_X] using hX
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff 0) hpoly
    simp at hc
  have hσ_sq : σ ^ 2 = 1 := by
    rw [pow_two]
    change branchPointAut K (Equiv.swap 0 1) * branchPointAut K (Equiv.swap 0 1) = 1
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have hord : orderOf σ = 2 := orderOf_eq_prime hσ_sq hσ_ne
  let H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K) := Subgroup.zpowers σ
  have hH_fin : Finite H :=
    finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hσ_sq⟩)
  have hH_card : Nat.card H = 2 := by rw [Nat.card_zpowers, hord]
  let f : RatFunc K := X * (1 - X)
  have hf_mem : f ∈ IntermediateField.fixedField H := by
    rw [IntermediateField.mem_fixedField_zpowers_iff]
    change σ (X * (1 - X)) = X * (1 - X)
    rw [map_mul, map_sub, map_one, hσ_X]
    ring
  have hf_poly :
      f = algebraMap (Polynomial K) (RatFunc K) (Polynomial.X * (1 - Polynomial.X)) := by
    simp [f, map_mul, map_sub, map_one, algebraMap_X]
  have hf_deg : max f.num.natDegree f.denom.natDegree = Nat.card H := by
    rw [hf_poly, num_algebraMap, denom_algebraMap, Polynomial.natDegree_one, Nat.max_zero,
      hH_card]
    have hp_deg : (Polynomial.X * (1 - Polynomial.X) : Polynomial K) =
        -(Polynomial.X ^ 2) + Polynomial.X := by ring
    rw [hp_deg]
    compute_degree!
  have hadj_eq : K⟮f⟯ = IntermediateField.fixedField H :=
    adjoin_simple_eq_fixedField_of_max_natDegree_eq hf_mem hf_deg
  have hlt_top : IntermediateField.fixedField H < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h2 : Module.finrank (IntermediateField.fixedField H) (RatFunc K) = 2 := by
      have := Fintype.ofFinite H
      rw [← hH_card, Nat.card_eq_fintype_card]
      exact FixedPoints.finrank_eq_card H (RatFunc K)
    rw [htop, IntermediateField.finrank_top] at h2
    omega
  exact ⟨H, hH_fin, hH_card, bot_lt_fixedField H, hlt_top, hadj_eq⟩

/-- **Negative witness 1 (sharpness of `0 < Module.finrank L K`)**: in `RatFunc (ZMod 2)`,
`L = ⊥` and `H = ⊤` satisfy `Finite H`, `Nat.card H = 6`, `⊥ ≤ fixedField ⊤`, and
`Module.finrank ⊥ (RatFunc (ZMod 2)) = 0 ≤ Nat.card H` (and `< 2 * Nat.card H`), yet
`⊥ ≠ fixedField ⊤`. -/
theorem bot_ne_fixedField_top_zmod_two :
    Finite (⊤ : Subgroup (RatFunc (ZMod 2) ≃ₐ[ZMod 2] RatFunc (ZMod 2))) ∧
      Nat.card (⊤ : Subgroup (RatFunc (ZMod 2) ≃ₐ[ZMod 2] RatFunc (ZMod 2))) = 6 ∧
      (⊥ : IntermediateField (ZMod 2) (RatFunc (ZMod 2))) ≤
        IntermediateField.fixedField
          (⊤ : Subgroup (RatFunc (ZMod 2) ≃ₐ[ZMod 2] RatFunc (ZMod 2))) ∧
      Module.finrank (⊥ : IntermediateField (ZMod 2) (RatFunc (ZMod 2))) (RatFunc (ZMod 2)) = 0 ∧
      (⊥ : IntermediateField (ZMod 2) (RatFunc (ZMod 2))) ≠
        IntermediateField.fixedField
          (⊤ : Subgroup (RatFunc (ZMod 2) ≃ₐ[ZMod 2] RatFunc (ZMod 2))) := by
  let H : Subgroup (RatFunc (ZMod 2) ≃ₐ[ZMod 2] RatFunc (ZMod 2)) := ⊤
  have hfin_G : Finite (RatFunc (ZMod 2) ≃ₐ[ZMod 2] RatFunc (ZMod 2)) := inferInstance
  have hfin_H : Finite H := inferInstance
  have hcard_H : Nat.card H = 6 := by
    rw [Subgroup.card_top, card_algEquiv, ZMod.card]
    decide
  have hfinrank_bot :
      Module.finrank (⊥ : IntermediateField (ZMod 2) (RatFunc (ZMod 2))) (RatFunc (ZMod 2)) =
        0 := by
    rw [IntermediateField.finrank_bot',
      Module.finrank_of_infinite_dimensional not_finiteDimensional_ratFunc]
  exact ⟨hfin_H, hcard_H, bot_le, hfinrank_bot, (fixedField_ne_bot H).symm⟩

/-- **Negative witness 2 (sharpness of `[Finite H]` in `RatFunc.bot_lt_fixedField`)**: over `ℚ`,
the full automorphism group `⊤ : Subgroup (RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ)` is infinite and satisfies
`IntermediateField.fixedField ⊤ = ⊥`. -/
theorem fixedField_top_rat_eq_bot :
    Infinite (⊤ : Subgroup (RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ)) ∧
      IntermediateField.fixedField (⊤ : Subgroup (RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ)) = ⊥ := by
  let trans (c : ℚ) : RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ :=
    AlgEquiv.ofRingEquiv (f := translationRingEquiv c)
      fun q ↦ map_ratCast (translationRingEquiv c) q
  have htrans_X (c : ℚ) : trans c X = X + C c := translationRingEquiv_X c
  have hinfG : Infinite (RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ) := by
    refine Infinite.of_injective trans ?_
    intro c₁ c₂ h
    have hX := congrArg (fun τ : RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ ↦ τ X) h
    rw [htrans_X, htrans_X, add_right_inj] at hX
    exact RatFunc.C_injective hX
  refine ⟨(Equiv.infinite_iff Subgroup.topEquiv.toEquiv).mpr hinfG, ?_⟩
  rw [eq_bot_iff]
  intro f hf
  rw [IntermediateField.mem_fixedField_iff] at hf
  have hf_trans (c : ℚ) : translationRingEquiv c f = f := hf (trans c) (Subgroup.mem_top _)
  obtain ⟨c, hc⟩ := mem_range_C_of_forall_translationRingEquiv hf_trans
  refine IntermediateField.mem_bot.mpr ⟨c, ?_⟩
  rw [← hc]
  exact (map_ratCast (RatFunc.C : ℚ →+* RatFunc ℚ) c).symm

end RatFunc

end Witnesses
