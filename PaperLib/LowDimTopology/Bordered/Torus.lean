module

public import PaperLib.LowDimTopology.Bordered.RefinedGrading
public import TauCeti.LowDimTopology.Bordered.PointedMatchedCircle
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Matched

import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Torus

/-!
# The Unital Torus Algebra, Quiver Multiplication, and Chord Radical Nilpotency

This module develops the explicit quiver presentation and radical nilpotency of Lipshitz,
Ozsváth and Thurston's unital torus algebra `TauCeti.StrandsAlgebra.TorusAlgebra R` (the
one-strand occupancy summand of the genus-one pointed matched circle), together with general
single-chord generator and idempotent-absorption lemmas in `matchedSummand R M 1`.

## Main declarations

* `TauCeti.StrandsAlgebra.of_single_mem_matchedSummand`,
  `TauCeti.StrandsAlgebra.matchedIdem_mul_of_single`,
  `TauCeti.StrandsAlgebra.of_single_mul_matchedIdem`: single-chord generators and matched
  idempotent absorption in `matchedSummand R M 1`.
* `TauCeti.StrandsAlgebra.TorusAlgebra`, `TauCeti.StrandsAlgebra.finrank_torusAlgebra`: the
  eight-dimensional unital torus algebra `matchedSummand R genusOne.pair 1`.
* `TauCeti.StrandsAlgebra.torusIdem₀`, `TauCeti.StrandsAlgebra.torusIdem₁`,
  `TauCeti.StrandsAlgebra.torusRho₁`, `TauCeti.StrandsAlgebra.torusRho₂`,
  `TauCeti.StrandsAlgebra.torusRho₃`, `TauCeti.StrandsAlgebra.torusRho₁₂`,
  `TauCeti.StrandsAlgebra.torusRho₂₃`, `TauCeti.StrandsAlgebra.torusRho₁₂₃`: primitive
  idempotents and Reeb chord basis elements, with complete `@[simp]` quiver multiplication rules
  and noncommutativity witness `torusRho₁_mul_torusRho₂_ne_comm`.
* `TauCeti.StrandsAlgebra.torusChordSubmodule`,
  `TauCeti.StrandsAlgebra.mul_mem_torusChordSubmodule_left`,
  `TauCeti.StrandsAlgebra.mul_mem_torusChordSubmodule_right`,
  `TauCeti.StrandsAlgebra.mul_four_mem_torusChordSubmodule_eq_zero`,
  `TauCeti.StrandsAlgebra.torusIdem₀_notMem_torusChordSubmodule`,
  `TauCeti.StrandsAlgebra.exists_mul_three_mem_torusChordSubmodule_ne_zero`,
  `TauCeti.StrandsAlgebra.torusChordIdeal`, `TauCeti.StrandsAlgebra.mem_torusChordIdeal_iff`,
  `TauCeti.StrandsAlgebra.torusChordIdeal_ne_top`,
  `TauCeti.StrandsAlgebra.mul_four_mem_torusChordIdeal_eq_zero`,
  `TauCeti.StrandsAlgebra.exists_mul_three_mem_torusChordIdeal_ne_zero`: proper two-sided
  chord ideal (both as a `[CommSemiring R]` submodule and as a canonical Mathlib
  `TwoSidedIdeal` over `[CommRing R]`) of sharp nilpotency index `4`.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace StrandsAlgebra

open StrandDiagram PointedMatchedCircle

section SingleChord

variable {R α β : Type*} [CommSemiring R] [LinearOrder α] [Fintype α]

/-- Every upward single-strand chord `i < j` belongs to the one-strand matched summand
`matchedSummand R M 1`. -/
theorem of_single_mem_matchedSummand (M : α → β) {i j : α} (h : i < j) :
    (of (single i j h.le) : StrandsAlgebra R α) ∈ matchedSummand R M 1 := by
  classical
  refine mem_matchedSummand.2 ⟨?_, of_mem_strandSummand (by simp)⟩
  rw [← horizontalCompletion_empty (M := M)]
  exact horizontalCompletion_mem_matchedSubalgebra (isMatchedGenerator_single_empty M h)

variable [DecidableEq β]

/-- Left multiplication of a chord `i < j` by a matched idempotent `I(s)` fixes the chord when
`s = {M i}` and kills it otherwise. -/
theorem matchedIdem_mul_of_single (M : α → β) (s : Finset β) {i j : α} (h : i < j) :
    (matchedIdem R M s * of (single i j h.le) : StrandsAlgebra R α) =
      if s = {M i} then of (single i j h.le) else 0 := by
  conv_lhs => rw [← horizontalCompletion_empty (M := M) (single i j h.le)]
  rw [matchedIdem_mul_horizontalCompletion s (isMatchedGenerator_single_empty M h)]
  simp

/-- Right multiplication of a chord `i < j` by a matched idempotent `I(t)` fixes the chord when
`{M j} = t` and kills it otherwise. -/
theorem of_single_mul_matchedIdem (M : α → β) {i j : α} (h : i < j) (t : Finset β) :
    (of (single i j h.le) * matchedIdem R M t : StrandsAlgebra R α) =
      if {M j} = t then of (single i j h.le) else 0 := by
  conv_lhs => rw [← horizontalCompletion_empty (M := M) (single i j h.le)]
  rw [horizontalCompletion_mul_matchedIdem (isMatchedGenerator_single_empty M h) t]
  simp

end SingleChord

section TorusAlgebra

/-- The unital **torus algebra** $\mathcal{A}(T^2)_R = \mathcal{A}_R(\mathcal{Z}_1, 1)$ over `R`:
the one-strand matched summand of the genus-one pointed matched circle on `Fin 4` with matched
pairs `{0, 2}` and `{1, 3}`. -/
abbrev TorusAlgebra (R : Type*) [CommSemiring R] : Type _ :=
  matchedSummand R genusOne.pair 1

variable (R : Type*) [CommSemiring R]

/-- The unital torus algebra has rank `8` over any commutative semiring satisfying the strong rank
condition. -/
theorem finrank_torusAlgebra [StrongRankCondition R] :
    Module.finrank R (TorusAlgebra R) = 8 := by
  change Module.finrank R (matchedSummand R genusOne.pair 1).toSubmodule = 8
  rw [(LinearEquiv.ofEq _ _ (matchedSummand_toSubmodule_eq R genusOne.pair 1)).finrank_eq]
  exact finrank_genusOne R

/-- First primitive idempotent `ι₀ = I({s(0, 2)})` of the torus algebra, corresponding to the
matched pair `{0, 2}`. -/
def torusIdem₀ : TorusAlgebra R :=
  ⟨matchedIdem R genusOne.pair {s(0, 2)},
    by simpa using matchedIdem_mem_matchedSummand (R := R) genusOne.pair {s(0, 2)}⟩

/-- Second primitive idempotent `ι₁ = I({s(1, 3)})` of the torus algebra, corresponding to the
matched pair `{1, 3}`. -/
def torusIdem₁ : TorusAlgebra R :=
  ⟨matchedIdem R genusOne.pair {s(1, 3)},
    by simpa using matchedIdem_mem_matchedSummand (R := R) genusOne.pair {s(1, 3)}⟩

/-- Elementary Reeb chord generator `ρ₁` (`0 ↦ 1`) of the torus algebra. -/
def torusRho₁ : TorusAlgebra R :=
  ⟨of (single 0 1 (by decide)), of_single_mem_matchedSummand genusOne.pair (by decide)⟩

/-- Elementary Reeb chord generator `ρ₂` (`1 ↦ 2`) of the torus algebra. -/
def torusRho₂ : TorusAlgebra R :=
  ⟨of (single 1 2 (by decide)), of_single_mem_matchedSummand genusOne.pair (by decide)⟩

/-- Elementary Reeb chord generator `ρ₃` (`2 ↦ 3`) of the torus algebra. -/
def torusRho₃ : TorusAlgebra R :=
  ⟨of (single 2 3 (by decide)), of_single_mem_matchedSummand genusOne.pair (by decide)⟩

/-- Composite Reeb chord element `ρ₁₂` (`0 ↦ 2`) of the torus algebra. -/
def torusRho₁₂ : TorusAlgebra R :=
  ⟨of (single 0 2 (by decide)), of_single_mem_matchedSummand genusOne.pair (by decide)⟩

/-- Composite Reeb chord element `ρ₂₃` (`1 ↦ 3`) of the torus algebra. -/
def torusRho₂₃ : TorusAlgebra R :=
  ⟨of (single 1 3 (by decide)), of_single_mem_matchedSummand genusOne.pair (by decide)⟩

/-- Top composite Reeb chord element `ρ₁₂₃` (`0 ↦ 3`) of the torus algebra. -/
def torusRho₁₂₃ : TorusAlgebra R :=
  ⟨of (single 0 3 (by decide)), of_single_mem_matchedSummand genusOne.pair (by decide)⟩

/-- Definitional equation for the primitive idempotent `torusIdem₀ R`. -/
theorem torusIdem₀_def :
    torusIdem₀ R =
      ⟨matchedIdem R genusOne.pair {s(0, 2)},
        by simpa using matchedIdem_mem_matchedSummand (R := R) genusOne.pair {s(0, 2)}⟩ := by rfl

/-- Definitional equation for the primitive idempotent `torusIdem₁ R`. -/
theorem torusIdem₁_def :
    torusIdem₁ R =
      ⟨matchedIdem R genusOne.pair {s(1, 3)},
        by simpa using matchedIdem_mem_matchedSummand (R := R) genusOne.pair {s(1, 3)}⟩ := by rfl

/-- Definitional equation for the Reeb chord generator `torusRho₁ R`. -/
theorem torusRho₁_def :
    torusRho₁ R =
      ⟨of (single 0 1 (by decide)),
        of_single_mem_matchedSummand genusOne.pair (by decide)⟩ := by rfl

/-- Definitional equation for the Reeb chord generator `torusRho₂ R`. -/
theorem torusRho₂_def :
    torusRho₂ R =
      ⟨of (single 1 2 (by decide)),
        of_single_mem_matchedSummand genusOne.pair (by decide)⟩ := by rfl

/-- Definitional equation for the Reeb chord generator `torusRho₃ R`. -/
theorem torusRho₃_def :
    torusRho₃ R =
      ⟨of (single 2 3 (by decide)),
        of_single_mem_matchedSummand genusOne.pair (by decide)⟩ := by rfl

/-- Definitional equation for the composite Reeb chord `torusRho₁₂ R`. -/
theorem torusRho₁₂_def :
    torusRho₁₂ R =
      ⟨of (single 0 2 (by decide)),
        of_single_mem_matchedSummand genusOne.pair (by decide)⟩ := by rfl

/-- Definitional equation for the composite Reeb chord `torusRho₂₃ R`. -/
theorem torusRho₂₃_def :
    torusRho₂₃ R =
      ⟨of (single 1 3 (by decide)),
        of_single_mem_matchedSummand genusOne.pair (by decide)⟩ := by rfl

/-- Definitional equation for the top Reeb chord `torusRho₁₂₃ R`. -/
theorem torusRho₁₂₃_def :
    torusRho₁₂₃ R =
      ⟨of (single 0 3 (by decide)),
        of_single_mem_matchedSummand genusOne.pair (by decide)⟩ := by rfl

/-- Ambient strands-algebra coercion of `torusIdem₀ R`. -/
@[simp, grind =]
theorem coe_torusIdem₀ :
    ((torusIdem₀ R : TorusAlgebra R) : StrandsAlgebra R (Fin 4)) =
      matchedIdem R genusOne.pair {s(0, 2)} := by rfl

/-- Ambient strands-algebra coercion of `torusIdem₁ R`. -/
@[simp, grind =]
theorem coe_torusIdem₁ :
    ((torusIdem₁ R : TorusAlgebra R) : StrandsAlgebra R (Fin 4)) =
      matchedIdem R genusOne.pair {s(1, 3)} := by rfl

/-- Ambient strands-algebra coercion of `torusRho₁ R`. -/
@[simp, grind =]
theorem coe_torusRho₁ :
    ((torusRho₁ R : TorusAlgebra R) : StrandsAlgebra R (Fin 4)) =
      of (single 0 1 (by decide)) := by rfl

/-- Ambient strands-algebra coercion of `torusRho₂ R`. -/
@[simp, grind =]
theorem coe_torusRho₂ :
    ((torusRho₂ R : TorusAlgebra R) : StrandsAlgebra R (Fin 4)) =
      of (single 1 2 (by decide)) := by rfl

/-- Ambient strands-algebra coercion of `torusRho₃ R`. -/
@[simp, grind =]
theorem coe_torusRho₃ :
    ((torusRho₃ R : TorusAlgebra R) : StrandsAlgebra R (Fin 4)) =
      of (single 2 3 (by decide)) := by rfl

/-- Ambient strands-algebra coercion of `torusRho₁₂ R`. -/
@[simp, grind =]
theorem coe_torusRho₁₂ :
    ((torusRho₁₂ R : TorusAlgebra R) : StrandsAlgebra R (Fin 4)) =
      of (single 0 2 (by decide)) := by rfl

/-- Ambient strands-algebra coercion of `torusRho₂₃ R`. -/
@[simp, grind =]
theorem coe_torusRho₂₃ :
    ((torusRho₂₃ R : TorusAlgebra R) : StrandsAlgebra R (Fin 4)) =
      of (single 1 3 (by decide)) := by rfl

/-- Ambient strands-algebra coercion of `torusRho₁₂₃ R`. -/
@[simp, grind =]
theorem coe_torusRho₁₂₃ :
    ((torusRho₁₂₃ R : TorusAlgebra R) : StrandsAlgebra R (Fin 4)) =
      of (single 0 3 (by decide)) := by rfl

private lemma genusOne_pair_eq :
    genusOne.pair = ![s(0, 2), s(1, 3), s(0, 2), s(1, 3)] := by
  funext i
  fin_cases i <;> rw [pair_def, genusOne_matching] <;> decide

/-- The two primitive idempotents `ι₀` and `ι₁` sum to the algebra unit of `TorusAlgebra R`. -/
theorem torusIdem₀_add_torusIdem₁ : torusIdem₀ R + torusIdem₁ R = 1 := by
  apply Subtype.ext
  have hfilter :
      ({s ∈ ((univ : Finset (Fin 4)).image genusOne.pair).powerset | #s = 1} :
        Finset (Finset (Sym2 (Fin 4)))) = {{s(0, 2)}, {s(1, 3)}} := by
    rw [genusOne_pair_eq]
    decide
  change matchedIdem R genusOne.pair {s(0, 2)} + matchedIdem R genusOne.pair {s(1, 3)} =
    matchedSummandOne R genusOne.pair 1
  rw [matchedSummandOne_def, hfilter, sum_pair (by decide)]

/-- Idempotence `ι₀ * ι₀ = ι₀` of the first primitive idempotent in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₀_mul_torusIdem₀ : torusIdem₀ R * torusIdem₀ R = torusIdem₀ R :=
  Subtype.ext (by simp)

/-- Idempotence `ι₁ * ι₁ = ι₁` of the second primitive idempotent in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₁_mul_torusIdem₁ : torusIdem₁ R * torusIdem₁ R = torusIdem₁ R :=
  Subtype.ext (by simp)

/-- Orthogonality `ι₀ * ι₁ = 0` of the primitive idempotents in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₀_mul_torusIdem₁ : torusIdem₀ R * torusIdem₁ R = 0 :=
  Subtype.ext (by
    rw [NonUnitalSubalgebra.coe_mul, coe_torusIdem₀, coe_torusIdem₁, matchedIdem_mul_matchedIdem,
      ZeroMemClass.coe_zero, ite_eq_right (by decide)])

/-- Orthogonality `ι₁ * ι₀ = 0` of the primitive idempotents in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₁_mul_torusIdem₀ : torusIdem₁ R * torusIdem₀ R = 0 :=
  Subtype.ext (by
    rw [NonUnitalSubalgebra.coe_mul, coe_torusIdem₁, coe_torusIdem₀, matchedIdem_mul_matchedIdem,
      ZeroMemClass.coe_zero, ite_eq_right (by decide)])

/-! #### Left and right idempotent absorption on chords -/

private lemma genusOne_pair_zero : genusOne.pair 0 = s(0, 2) := by
  rw [pair_def, genusOne_matching]; decide

private lemma genusOne_pair_one : genusOne.pair 1 = s(1, 3) := by
  rw [pair_def, genusOne_matching]; decide

private lemma genusOne_pair_two : genusOne.pair 2 = s(0, 2) := by
  rw [pair_def, genusOne_matching]; decide

private lemma genusOne_pair_three : genusOne.pair 3 = s(1, 3) := by
  rw [pair_def, genusOne_matching]; decide

private lemma torusIdem_mul_chord_eq {s : Finset (Sym2 (Fin 4))} {i j : Fin 4} (h : i < j)
    {x y : TorusAlgebra R} (hx : (x : StrandsAlgebra R (Fin 4)) = matchedIdem R genusOne.pair s)
    (hy : (y : StrandsAlgebra R (Fin 4)) = of (single i j h.le)) :
    x * y = if s = {genusOne.pair i} then y else 0 := by
  apply Subtype.ext
  rw [NonUnitalSubalgebra.coe_mul, hx, hy, matchedIdem_mul_of_single genusOne.pair s h]
  split_ifs <;> simp [hy]

private lemma chord_mul_torusIdem_eq {i j : Fin 4} (h : i < j) {t : Finset (Sym2 (Fin 4))}
    {x y : TorusAlgebra R} (hx : (x : StrandsAlgebra R (Fin 4)) = of (single i j h.le))
    (hy : (y : StrandsAlgebra R (Fin 4)) = matchedIdem R genusOne.pair t) :
    x * y = if {genusOne.pair j} = t then x else 0 := by
  apply Subtype.ext
  rw [NonUnitalSubalgebra.coe_mul, hx, hy, of_single_mul_matchedIdem genusOne.pair h t]
  split_ifs <;> simp [hx]

/-- Left idempotent absorption `ι₀ * ρ₁ = ρ₁` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₀_mul_torusRho₁ : torusIdem₀ R * torusRho₁ R = torusRho₁ R :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₀ R) (coe_torusRho₁ R)).trans
    (ite_eq_left (by rw [genusOne_pair_zero]))

/-- Left idempotent annihilation `ι₁ * ρ₁ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₁_mul_torusRho₁ : torusIdem₁ R * torusRho₁ R = 0 :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₁ R) (coe_torusRho₁ R)).trans
    (ite_eq_right (by rw [genusOne_pair_zero]; decide))

/-- Right idempotent absorption `ρ₁ * ι₁ = ρ₁` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁_mul_torusIdem₁ : torusRho₁ R * torusIdem₁ R = torusRho₁ R :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₁ R) (coe_torusIdem₁ R)).trans
    (ite_eq_left (by rw [genusOne_pair_one]))

/-- Right idempotent annihilation `ρ₁ * ι₀ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁_mul_torusIdem₀ : torusRho₁ R * torusIdem₀ R = 0 :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₁ R) (coe_torusIdem₀ R)).trans
    (ite_eq_right (by rw [genusOne_pair_one]; decide))

/-- Left idempotent absorption `ι₁ * ρ₂ = ρ₂` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₁_mul_torusRho₂ : torusIdem₁ R * torusRho₂ R = torusRho₂ R :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₁ R) (coe_torusRho₂ R)).trans
    (ite_eq_left (by rw [genusOne_pair_one]))

/-- Left idempotent annihilation `ι₀ * ρ₂ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₀_mul_torusRho₂ : torusIdem₀ R * torusRho₂ R = 0 :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₀ R) (coe_torusRho₂ R)).trans
    (ite_eq_right (by rw [genusOne_pair_one]; decide))

/-- Right idempotent absorption `ρ₂ * ι₀ = ρ₂` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₂_mul_torusIdem₀ : torusRho₂ R * torusIdem₀ R = torusRho₂ R :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₂ R) (coe_torusIdem₀ R)).trans
    (ite_eq_left (by rw [genusOne_pair_two]))

/-- Right idempotent annihilation `ρ₂ * ι₁ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₂_mul_torusIdem₁ : torusRho₂ R * torusIdem₁ R = 0 :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₂ R) (coe_torusIdem₁ R)).trans
    (ite_eq_right (by rw [genusOne_pair_two]; decide))

/-- Left idempotent absorption `ι₀ * ρ₃ = ρ₃` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₀_mul_torusRho₃ : torusIdem₀ R * torusRho₃ R = torusRho₃ R :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₀ R) (coe_torusRho₃ R)).trans
    (ite_eq_left (by rw [genusOne_pair_two]))

/-- Left idempotent annihilation `ι₁ * ρ₃ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₁_mul_torusRho₃ : torusIdem₁ R * torusRho₃ R = 0 :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₁ R) (coe_torusRho₃ R)).trans
    (ite_eq_right (by rw [genusOne_pair_two]; decide))

/-- Right idempotent absorption `ρ₃ * ι₁ = ρ₃` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₃_mul_torusIdem₁ : torusRho₃ R * torusIdem₁ R = torusRho₃ R :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₃ R) (coe_torusIdem₁ R)).trans
    (ite_eq_left (by rw [genusOne_pair_three]))

/-- Right idempotent annihilation `ρ₃ * ι₀ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₃_mul_torusIdem₀ : torusRho₃ R * torusIdem₀ R = 0 :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₃ R) (coe_torusIdem₀ R)).trans
    (ite_eq_right (by rw [genusOne_pair_three]; decide))

/-- Left idempotent absorption `ι₀ * ρ₁₂ = ρ₁₂` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₀_mul_torusRho₁₂ : torusIdem₀ R * torusRho₁₂ R = torusRho₁₂ R :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₀ R) (coe_torusRho₁₂ R)).trans
    (ite_eq_left (by rw [genusOne_pair_zero]))

/-- Left idempotent annihilation `ι₁ * ρ₁₂ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₁_mul_torusRho₁₂ : torusIdem₁ R * torusRho₁₂ R = 0 :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₁ R) (coe_torusRho₁₂ R)).trans
    (ite_eq_right (by rw [genusOne_pair_zero]; decide))

/-- Right idempotent absorption `ρ₁₂ * ι₀ = ρ₁₂` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁₂_mul_torusIdem₀ : torusRho₁₂ R * torusIdem₀ R = torusRho₁₂ R :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₁₂ R) (coe_torusIdem₀ R)).trans
    (ite_eq_left (by rw [genusOne_pair_two]))

/-- Right idempotent annihilation `ρ₁₂ * ι₁ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁₂_mul_torusIdem₁ : torusRho₁₂ R * torusIdem₁ R = 0 :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₁₂ R) (coe_torusIdem₁ R)).trans
    (ite_eq_right (by rw [genusOne_pair_two]; decide))

/-- Left idempotent absorption `ι₁ * ρ₂₃ = ρ₂₃` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₁_mul_torusRho₂₃ : torusIdem₁ R * torusRho₂₃ R = torusRho₂₃ R :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₁ R) (coe_torusRho₂₃ R)).trans
    (ite_eq_left (by rw [genusOne_pair_one]))

/-- Left idempotent annihilation `ι₀ * ρ₂₃ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₀_mul_torusRho₂₃ : torusIdem₀ R * torusRho₂₃ R = 0 :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₀ R) (coe_torusRho₂₃ R)).trans
    (ite_eq_right (by rw [genusOne_pair_one]; decide))

/-- Right idempotent absorption `ρ₂₃ * ι₁ = ρ₂₃` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₂₃_mul_torusIdem₁ : torusRho₂₃ R * torusIdem₁ R = torusRho₂₃ R :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₂₃ R) (coe_torusIdem₁ R)).trans
    (ite_eq_left (by rw [genusOne_pair_three]))

/-- Right idempotent annihilation `ρ₂₃ * ι₀ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₂₃_mul_torusIdem₀ : torusRho₂₃ R * torusIdem₀ R = 0 :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₂₃ R) (coe_torusIdem₀ R)).trans
    (ite_eq_right (by rw [genusOne_pair_three]; decide))

/-- Left idempotent absorption `ι₀ * ρ₁₂₃ = ρ₁₂₃` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₀_mul_torusRho₁₂₃ : torusIdem₀ R * torusRho₁₂₃ R = torusRho₁₂₃ R :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₀ R) (coe_torusRho₁₂₃ R)).trans
    (ite_eq_left (by rw [genusOne_pair_zero]))

/-- Left idempotent annihilation `ι₁ * ρ₁₂₃ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusIdem₁_mul_torusRho₁₂₃ : torusIdem₁ R * torusRho₁₂₃ R = 0 :=
  (torusIdem_mul_chord_eq R (by decide) (coe_torusIdem₁ R) (coe_torusRho₁₂₃ R)).trans
    (ite_eq_right (by rw [genusOne_pair_zero]; decide))

/-- Right idempotent absorption `ρ₁₂₃ * ι₁ = ρ₁₂₃` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁₂₃_mul_torusIdem₁ : torusRho₁₂₃ R * torusIdem₁ R = torusRho₁₂₃ R :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₁₂₃ R) (coe_torusIdem₁ R)).trans
    (ite_eq_left (by rw [genusOne_pair_three]))

/-- Right idempotent annihilation `ρ₁₂₃ * ι₀ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁₂₃_mul_torusIdem₀ : torusRho₁₂₃ R * torusIdem₀ R = 0 :=
  (chord_mul_torusIdem_eq R (by decide) (coe_torusRho₁₂₃ R) (coe_torusIdem₀ R)).trans
    (ite_eq_right (by rw [genusOne_pair_three]; decide))

/-! #### Quiver chord multiplication table -/

/-- Quiver chord concatenation `ρ₁ * ρ₂ = ρ₁₂` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁_mul_torusRho₂ : torusRho₁ R * torusRho₂ R = torusRho₁₂ R :=
  Subtype.ext (of_single_mul_of_single _ _)

/-- Quiver chord concatenation `ρ₂ * ρ₃ = ρ₂₃` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₂_mul_torusRho₃ : torusRho₂ R * torusRho₃ R = torusRho₂₃ R :=
  Subtype.ext (of_single_mul_of_single _ _)

/-- Quiver chord concatenation `ρ₁ * ρ₂₃ = ρ₁₂₃` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁_mul_torusRho₂₃ : torusRho₁ R * torusRho₂₃ R = torusRho₁₂₃ R :=
  Subtype.ext (of_single_mul_of_single _ _)

/-- Quiver chord concatenation `ρ₁₂ * ρ₃ = ρ₁₂₃` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁₂_mul_torusRho₃ : torusRho₁₂ R * torusRho₃ R = torusRho₁₂₃ R :=
  Subtype.ext (of_single_mul_of_single _ _)

/-- The three-fold product of the elementary Reeb chords `ρ₁`, `ρ₂`, `ρ₃` equals `ρ₁₂₃`. -/
theorem torusRho₁_mul_torusRho₂_mul_torusRho₃ :
    (torusRho₁ R : TorusAlgebra R) * torusRho₂ R * torusRho₃ R = torusRho₁₂₃ R := by
  simp

/-- Vanishing quiver product `ρ₂ * ρ₁ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₂_mul_torusRho₁ : torusRho₂ R * torusRho₁ R = 0 :=
  Subtype.ext (of_single_mul_of_single_of_ne _ _ (by decide))

/-- Vanishing quiver product `ρ₃ * ρ₂ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₃_mul_torusRho₂ : torusRho₃ R * torusRho₂ R = 0 :=
  Subtype.ext (of_single_mul_of_single_of_ne _ _ (by decide))

/-- Vanishing quiver product `ρ₁ * ρ₃ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₁_mul_torusRho₃ : torusRho₁ R * torusRho₃ R = 0 :=
  Subtype.ext (of_single_mul_of_single_of_ne _ _ (by decide))

/-- Vanishing quiver product `ρ₃ * ρ₁ = 0` in `TorusAlgebra R`. -/
@[simp, grind =]
theorem torusRho₃_mul_torusRho₁ : torusRho₃ R * torusRho₁ R = 0 :=
  Subtype.ext (of_single_mul_of_single_of_ne _ _ (by decide))

/-! #### Non-vacuity and noncommutativity witnesses -/

/-- Over a nontrivial coefficient semiring, the first primitive idempotent `ι₀` is nonzero. -/
theorem torusIdem₀_ne_zero [Nontrivial R] : torusIdem₀ R ≠ 0 := by
  intro h
  have hrepr := congrArg (fun x : TorusAlgebra R ↦
    (basis R (Fin 4)).repr (x : StrandsAlgebra R (Fin 4)) (idOn {0})) h
  simp [coe_torusIdem₀, repr_matchedIdem_apply] at hrepr

/-- Over a nontrivial coefficient semiring, the top chord `ρ₁₂₃` is nonzero. -/
theorem torusRho₁₂₃_ne_zero [Nontrivial R] : torusRho₁₂₃ R ≠ 0 := by
  intro h
  have hrepr := congrArg (fun x : TorusAlgebra R ↦
    (basis R (Fin 4)).repr (x : StrandsAlgebra R (Fin 4)) (single 0 3 (by decide))) h
  simp [coe_torusRho₁₂₃] at hrepr

/-- Over a nontrivial coefficient semiring, the unital torus algebra is noncommutative:
`ρ₁ * ρ₂ = ρ₁₂ ≠ 0 = ρ₂ * ρ₁`. -/
theorem torusRho₁_mul_torusRho₂_ne_comm [Nontrivial R] :
    torusRho₁ R * torusRho₂ R ≠ torusRho₂ R * torusRho₁ R := by
  rw [torusRho₁_mul_torusRho₂, torusRho₂_mul_torusRho₁]
  intro h
  have h' : torusRho₁₂ R * torusRho₃ R = 0 := by rw [h, zero_mul]
  rw [torusRho₁₂_mul_torusRho₃] at h'
  exact torusRho₁₂₃_ne_zero R h'

/-! #### Two-sided chord submodule and sharp nilpotency -/

/-- The `R`-submodule of `TorusAlgebra R` spanned by the six Reeb chords
`ρ₁, ρ₂, ρ₃, ρ₁₂, ρ₂₃, ρ₁₂₃`. -/
def torusChordSubmodule : Submodule R (TorusAlgebra R) :=
  Submodule.span R
    {torusRho₁ R, torusRho₂ R, torusRho₃ R, torusRho₁₂ R, torusRho₂₃ R, torusRho₁₂₃ R}

/-- Definitional equation for `torusChordSubmodule R` as the `R`-span of the six Reeb chords. -/
theorem torusChordSubmodule_def :
    torusChordSubmodule R =
      Submodule.span R
        {torusRho₁ R, torusRho₂ R, torusRho₃ R, torusRho₁₂ R, torusRho₂₃ R, torusRho₁₂₃ R} := by rfl

private def torusChordLevel (m : ℕ) : Submodule R (TorusAlgebra R) :=
  Submodule.span R {x : TorusAlgebra R | ∃ (i j : Fin 4) (h : i < j),
    (i : ℕ) + m ≤ (j : ℕ) ∧
      x = ⟨of (single i j h.le), of_single_mem_matchedSummand genusOne.pair h⟩}

private lemma torusChordSet_eq :
    ({torusRho₁ R, torusRho₂ R, torusRho₃ R, torusRho₁₂ R, torusRho₂₃ R, torusRho₁₂₃ R} :
      Set (TorusAlgebra R)) =
    {x : TorusAlgebra R | ∃ (i j : Fin 4) (h : i < j),
      x = ⟨of (single i j h.le), of_single_mem_matchedSummand genusOne.pair h⟩} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩
    · exact ⟨2, 3, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨1, 3, by decide, rfl⟩
    · exact ⟨0, 3, by decide, rfl⟩
  · rintro ⟨i, j, h, rfl⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd h (by decide)
      | simp [Subtype.ext_iff, coe_torusRho₁, coe_torusRho₂, coe_torusRho₃, coe_torusRho₁₂,
          coe_torusRho₂₃, coe_torusRho₁₂₃]

private lemma torusChordSubmodule_eq_level_one :
    torusChordSubmodule R = torusChordLevel R 1 := by
  rw [torusChordSubmodule_def, torusChordLevel, torusChordSet_eq]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun i ↦ exists_congr fun j ↦ exists_congr fun h ↦ ?_
  have hij : (i : ℕ) + 1 ≤ (j : ℕ) := h
  simp [hij]

private lemma torusChordLevel_antitone {m n : ℕ} (hmn : m ≤ n) :
    torusChordLevel R n ≤ torusChordLevel R m :=
  Submodule.span_mono fun _ h ↦ by
    obtain ⟨p, q, hpq, hstep, rfl⟩ := h
    exact ⟨p, q, hpq, by omega, rfl⟩

private lemma mul_mem_torusChordLevel {m n : ℕ} {x y : TorusAlgebra R}
    (hx : x ∈ torusChordLevel R m) (hy : y ∈ torusChordLevel R n) :
    x * y ∈ torusChordLevel R (m + n) := by
  have hxy := Submodule.mul_mem_mul hx hy
  rw [torusChordLevel, torusChordLevel, Submodule.span_mul_span] at hxy
  refine Submodule.span_le.2 ?_ hxy
  rintro _ ⟨_, ⟨i, j, hij, hm, rfl⟩, _, ⟨j', k, hjk, hn, rfl⟩, rfl⟩
  dsimp only
  by_cases hjj : j = j'
  · subst hjj
    have hik : i < k := hij.trans hjk
    have heq : (⟨of (single i j hij.le), of_single_mem_matchedSummand genusOne.pair hij⟩ *
        ⟨of (single j k hjk.le), of_single_mem_matchedSummand genusOne.pair hjk⟩ :
        TorusAlgebra R) =
        ⟨of (single i k hik.le), of_single_mem_matchedSummand genusOne.pair hik⟩ :=
      Subtype.ext (of_single_mul_of_single hij.le hjk.le)
    rw [SetLike.mem_coe, heq]
    exact Submodule.subset_span ⟨i, k, hik, by omega, rfl⟩
  · have heq : (⟨of (single i j hij.le), of_single_mem_matchedSummand genusOne.pair hij⟩ *
        ⟨of (single j' k hjk.le), of_single_mem_matchedSummand genusOne.pair hjk⟩ :
        TorusAlgebra R) = 0 :=
      Subtype.ext (of_single_mul_of_single_of_ne hij.le hjk.le hjj)
    rw [SetLike.mem_coe, heq]
    exact zero_mem _

/-- `torusChordSubmodule R` is a left ideal in `TorusAlgebra R`. -/
theorem mul_mem_torusChordSubmodule_left (a : TorusAlgebra R) {x : TorusAlgebra R}
    (hx : x ∈ torusChordSubmodule R) : a * x ∈ torusChordSubmodule R := by
  rw [torusChordSubmodule_eq_level_one] at hx ⊢
  have hax := Submodule.mul_mem_mul ((matchedSummandOneStrandBasis R genusOne.pair).mem_span a) hx
  rw [torusChordLevel, Submodule.span_mul_span] at hax
  refine Submodule.span_le.2 ?_ hax
  rintro _ ⟨_, ⟨idx, rfl⟩, _, ⟨i, j, hij, hm, rfl⟩, rfl⟩
  dsimp only
  rw [SetLike.mem_coe]
  rcases idx with ⟨b, hb⟩ | ⟨⟨i', j'⟩, hij'⟩
  · rw [torusIdem_mul_chord_eq R (s := {b}) hij (by simp) rfl]
    split_ifs
    · exact Submodule.subset_span ⟨i, j, hij, hm, rfl⟩
    · exact zero_mem _
  · have hij'' : i' < j' := hij'
    have hbasis : matchedSummandOneStrandBasis R genusOne.pair (.inr ⟨(i', j'), hij'⟩) =
        ⟨of (single i' j' hij''.le), of_single_mem_matchedSummand genusOne.pair hij''⟩ :=
      Subtype.ext (by simp)
    rw [hbasis]
    exact torusChordLevel_antitone R (by omega)
      (mul_mem_torusChordLevel R (m := 1) (n := 1)
        (Submodule.subset_span ⟨i', j', hij'', by omega, rfl⟩)
        (Submodule.subset_span ⟨i, j, hij, hm, rfl⟩))

/-- `torusChordSubmodule R` is a right ideal in `TorusAlgebra R`. -/
theorem mul_mem_torusChordSubmodule_right {x : TorusAlgebra R}
    (hx : x ∈ torusChordSubmodule R) (a : TorusAlgebra R) : x * a ∈ torusChordSubmodule R := by
  rw [torusChordSubmodule_eq_level_one] at hx ⊢
  have hxa := Submodule.mul_mem_mul hx ((matchedSummandOneStrandBasis R genusOne.pair).mem_span a)
  rw [torusChordLevel, Submodule.span_mul_span] at hxa
  refine Submodule.span_le.2 ?_ hxa
  rintro _ ⟨_, ⟨i, j, hij, hm, rfl⟩, _, ⟨idx, rfl⟩, rfl⟩
  dsimp only
  rw [SetLike.mem_coe]
  rcases idx with ⟨b, hb⟩ | ⟨⟨i', j'⟩, hij'⟩
  · rw [chord_mul_torusIdem_eq R (t := {b}) hij rfl (by simp)]
    split_ifs
    · exact Submodule.subset_span ⟨i, j, hij, hm, rfl⟩
    · exact zero_mem _
  · have hij'' : i' < j' := hij'
    have hbasis : matchedSummandOneStrandBasis R genusOne.pair (.inr ⟨(i', j'), hij'⟩) =
        ⟨of (single i' j' hij''.le), of_single_mem_matchedSummand genusOne.pair hij''⟩ :=
      Subtype.ext (by simp)
    rw [hbasis]
    exact torusChordLevel_antitone R (by omega)
      (mul_mem_torusChordLevel R (m := 1) (n := 1)
        (Submodule.subset_span ⟨i, j, hij, hm, rfl⟩)
        (Submodule.subset_span ⟨i', j', hij'', by omega, rfl⟩))

/-- Every product of four elements in the chord ideal `torusChordSubmodule R` vanishes, since
each chord strictly advances the endpoint in `Fin 4`. -/
theorem mul_four_mem_torusChordSubmodule_eq_zero {a b c d : TorusAlgebra R}
    (ha : a ∈ torusChordSubmodule R) (hb : b ∈ torusChordSubmodule R)
    (hc : c ∈ torusChordSubmodule R) (hd : d ∈ torusChordSubmodule R) :
    a * b * c * d = 0 := by
  rw [torusChordSubmodule_eq_level_one] at ha hb hc hd
  have habcd : a * b * c * d ∈ torusChordLevel R (1 + 1 + 1 + 1) :=
    mul_mem_torusChordLevel R
      (mul_mem_torusChordLevel R (mul_mem_torusChordLevel R ha hb) hc) hd
  have hbot : torusChordLevel R 4 = ⊥ := by
    rw [torusChordLevel, Submodule.span_eq_bot]
    rintro _ ⟨i, j, -, hstep, rfl⟩
    exact absurd j.isLt (by omega)
  exact (Submodule.mem_bot R).1 (hbot ▸ habcd)

/-- Over a nontrivial coefficient semiring, the primitive idempotent `ι₀` does not belong to the
chord ideal `torusChordSubmodule R`, so `torusChordSubmodule R` is a proper submodule. -/
theorem torusIdem₀_notMem_torusChordSubmodule [Nontrivial R] :
    torusIdem₀ R ∉ torusChordSubmodule R := by
  intro h
  have h0 := mul_four_mem_torusChordSubmodule_eq_zero R h h h h
  simp only [torusIdem₀_mul_torusIdem₀] at h0
  exact torusIdem₀_ne_zero R h0

/-- Non-vacuity witness for sharpness of nilpotency index `4`: over a nontrivial coefficient
semiring, there exist three elements of `torusChordSubmodule R` with nonzero product. -/
theorem exists_mul_three_mem_torusChordSubmodule_ne_zero [Nontrivial R] :
    ∃ a ∈ torusChordSubmodule R, ∃ b ∈ torusChordSubmodule R, ∃ c ∈ torusChordSubmodule R,
      a * b * c ≠ 0 := by
  refine ⟨torusRho₁ R, Submodule.subset_span (by simp),
    torusRho₂ R, Submodule.subset_span (by simp),
    torusRho₃ R, Submodule.subset_span (by simp), ?_⟩
  rw [torusRho₁_mul_torusRho₂_mul_torusRho₃]
  exact torusRho₁₂₃_ne_zero R

end TorusAlgebra

section TorusChordIdeal

variable (R : Type*) [CommRing R]

/-- The chord radical of `TorusAlgebra R` as a canonical Mathlib two-sided ideal over a commutative
ring `R`, coinciding as a set with `torusChordSubmodule R`. -/
def torusChordIdeal : TwoSidedIdeal (TorusAlgebra R) :=
  TwoSidedIdeal.mk' (torusChordSubmodule R : Set (TorusAlgebra R))
    (zero_mem _)
    (fun hx hy ↦ add_mem hx hy)
    (fun hx ↦ neg_mem hx)
    (fun {a _} hx ↦ mul_mem_torusChordSubmodule_left R a hx)
    (fun {_ a} hx ↦ mul_mem_torusChordSubmodule_right R hx a)

/-- Underlying set equality `(torusChordIdeal R : Set (TorusAlgebra R)) = torusChordSubmodule R`. -/
theorem coe_torusChordIdeal :
    (torusChordIdeal R : Set (TorusAlgebra R)) = torusChordSubmodule R :=
  TwoSidedIdeal.coe_mk' ..

/-- An element of `TorusAlgebra R` belongs to the two-sided ideal `torusChordIdeal R` if and only
if it belongs to the chord submodule `torusChordSubmodule R`. -/
@[simp, grind =]
theorem mem_torusChordIdeal_iff {x : TorusAlgebra R} :
    x ∈ torusChordIdeal R ↔ x ∈ torusChordSubmodule R :=
  TwoSidedIdeal.mem_mk' ..

/-- Over a nontrivial commutative ring, `torusChordIdeal R` is a proper two-sided ideal. -/
theorem torusChordIdeal_ne_top [Nontrivial R] : torusChordIdeal R ≠ ⊤ := by
  intro htop
  have hmem : torusIdem₀ R ∈ torusChordIdeal R := htop.symm ▸ TwoSidedIdeal.mem_top _
  exact torusIdem₀_notMem_torusChordSubmodule R ((mem_torusChordIdeal_iff R).mp hmem)

/-- Every product of four elements in `torusChordIdeal R` vanishes. -/
theorem mul_four_mem_torusChordIdeal_eq_zero {a b c d : TorusAlgebra R}
    (ha : a ∈ torusChordIdeal R) (hb : b ∈ torusChordIdeal R)
    (hc : c ∈ torusChordIdeal R) (hd : d ∈ torusChordIdeal R) :
    a * b * c * d = 0 :=
  mul_four_mem_torusChordSubmodule_eq_zero R ((mem_torusChordIdeal_iff R).mp ha)
    ((mem_torusChordIdeal_iff R).mp hb) ((mem_torusChordIdeal_iff R).mp hc)
    ((mem_torusChordIdeal_iff R).mp hd)

/-- Non-vacuity witness for sharpness of nilpotency index `4` on `torusChordIdeal R`. -/
theorem exists_mul_three_mem_torusChordIdeal_ne_zero [Nontrivial R] :
    ∃ a ∈ torusChordIdeal R, ∃ b ∈ torusChordIdeal R, ∃ c ∈ torusChordIdeal R,
      a * b * c ≠ 0 := by
  obtain ⟨a, ha, b, hb, c, hc, hne⟩ := exists_mul_three_mem_torusChordSubmodule_ne_zero R
  exact ⟨a, (mem_torusChordIdeal_iff R).mpr ha, b, (mem_torusChordIdeal_iff R).mpr hb,
    c, (mem_torusChordIdeal_iff R).mpr hc, hne⟩

end TorusChordIdeal

end StrandsAlgebra

end TauCeti
