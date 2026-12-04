module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Virtual Isobaric Grothendieck Group, Rankin–Selberg Pole Form, and Eulerian Ratio Cancellation

Algebraic Grothendieck-group and quadratic pole-form foundations for Langlands' isobaric
automorphic category and the Jacquet–Piatetski-Shapiro–Shalika theory of Rankin–Selberg Eulerian
$L$-function ratios:
* **Virtual Grothendieck group and Jordan–Hahn decomposition**: additive cone embedding
  `effectiveEmbed : (ι →₀ ℕ) →+ (ι →₀ ℤ)`, effectivity predicate `IsEffectiveVirtual`, positive
  and negative Jordan–Hahn parts `posPart` and `negPart`, total variation `virtualAbs`, virtual
  constituent degree `virtualDegree`, exact decomposition
  `X = effectiveEmbed (posPart X) - effectiveEmbed (negPart X)` with disjoint supports, and the
  unique minimal disjoint decomposition theorem `eq_posPart_and_eq_negPart_of_disjoint`.
* **Rankin–Selberg symmetric bilinear pole form and Cauchy–Schwarz inequality**: symmetric
  $\mathbb{Z}$-bilinear form `virtualRankinPairing` (bundled as `virtualRankinPairingHom`),
  cuspidal singleton extraction, strict positive-definiteness
  `virtualRankinPairing_self_eq_zero_iff`, effective orthogonality
  `virtualRankinPairing_effectiveEmbed_eq_zero_iff`, Lagrange's identity
  `lagrange_identity_virtualRankinPairing`, the Cauchy–Schwarz inequality
  `virtualRankinPairing_sq_le`, and colinearity characterization of equality.
* **Eulerian ratio pole cancellation and Jacquet–Shalika divisibility**: net pole order
  `ratioPoleOrder`, greatest common isobaric constituent `commonPart`, reduced numerator and
  denominator `reducedNum` and `reducedDen`, exact common-constituent reduction
  `P₁ = commonPart P₁ P₂ + reducedNum P₁ P₂` and `P₂ = commonPart P₁ P₂ + reducedDen P₁ P₂` with
  orthogonal reduced constituents, complete pole cancellation `forall_ratioPoleOrder_eq_zero_iff`,
  and the isobaric divisibility criterion `forall_ratioPoleOrder_nonneg_iff`.
* **Character-twist group actions and unconditional realizations**: domain-permutation lift of any
  `MulAction G ι` to `ι →₀ ℕ` and `ι →₀ ℤ`, isometric invariance of `virtualRankinPairing`,
  characterization of twist-fixed virtual classes, vanishing on infinite orbits, $\mathbb{Z}$-graded
  and $\mathbb{Z}/4\mathbb{Z}$ character-twist models, explicit reduction of
  $(2\pi_1 \boxplus \pi_2) / (\pi_1 \boxplus 3\pi_2)$, and the sharpness counterexample showing
  effectivity is indispensable for support disjointness of orthogonal virtual classes.

## Main declarations

- `Automorphic.IsobaricGrothendieck.effectiveEmbed`,
  `Automorphic.IsobaricGrothendieck.IsEffectiveVirtual`,
  `Automorphic.IsobaricGrothendieck.posPart`, `Automorphic.IsobaricGrothendieck.negPart`,
  `Automorphic.IsobaricGrothendieck.eq_effectiveEmbed_posPart_sub_negPart`,
  `Automorphic.IsobaricGrothendieck.eq_posPart_and_eq_negPart_of_disjoint`
- `Automorphic.IsobaricGrothendieck.virtualRankinPairing`,
  `Automorphic.IsobaricGrothendieck.virtualRankinPairingHom`,
  `Automorphic.IsobaricGrothendieck.virtualRankinPairing_self_eq_zero_iff`,
  `Automorphic.IsobaricGrothendieck.lagrange_identity_virtualRankinPairing`,
  `Automorphic.IsobaricGrothendieck.virtualRankinPairing_sq_le`,
  `Automorphic.IsobaricGrothendieck.virtualRankinPairing_sq_eq_iff`
- `Automorphic.IsobaricGrothendieck.ratioPoleOrder`,
  `Automorphic.IsobaricGrothendieck.commonPart`, `Automorphic.IsobaricGrothendieck.reducedNum`,
  `Automorphic.IsobaricGrothendieck.reducedDen`,
  `Automorphic.IsobaricGrothendieck.forall_ratioPoleOrder_eq_zero_iff`,
  `Automorphic.IsobaricGrothendieck.forall_ratioPoleOrder_nonneg_iff`
- `Automorphic.IsobaricGrothendieck.twistEffective`,
  `Automorphic.IsobaricGrothendieck.twistVirtual`,
  `Automorphic.IsobaricGrothendieck.virtualRankinPairing_smul`,
  `Automorphic.IsobaricGrothendieck.GradedCuspidal`,
  `Automorphic.IsobaricGrothendieck.ModFourCuspidal`,
  `Automorphic.IsobaricGrothendieck.exists_virtual_orthogonal_same_nonempty_support`
-/

@[expose] public section

open Finset

namespace Automorphic.IsobaricGrothendieck

noncomputable section

/-! ### Effective cone embedding and Jordan–Hahn decomposition -/

section ConeAndJordanHahn
variable {ι : Type*}

/-- Canonical additive monoid embedding `(ι →₀ ℕ) →+ (ι →₀ ℤ)` sending an effective isobaric
sum `P` to its virtual Grothendieck class `Finsupp.mapRange Nat.cast rfl P`. -/
def effectiveEmbed : (ι →₀ ℕ) →+ (ι →₀ ℤ) where
  toFun := Finsupp.mapRange Nat.cast rfl
  map_zero' := Finsupp.mapRange_zero
  map_add' := Finsupp.mapRange_add Nat.cast_add

@[scoped simp] theorem effectiveEmbed_apply (P : ι →₀ ℕ) (π : ι) :
    effectiveEmbed P π = (P π : ℤ) := rfl
@[scoped simp] theorem effectiveEmbed_single (π : ι) (m : ℕ) :
    effectiveEmbed (Finsupp.single π m) = Finsupp.single π (m : ℤ) := by
  ext σ
  by_cases h : σ = π
  · subst h
    simp
  · rw [effectiveEmbed_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h, Nat.cast_zero]
@[scoped simp] theorem support_effectiveEmbed (P : ι →₀ ℕ) :
    (effectiveEmbed P).support = P.support := by
  ext π
  simp
@[scoped simp] theorem mem_support_effectiveEmbed {P : ι →₀ ℕ} {π : ι} :
    π ∈ (effectiveEmbed P).support ↔ π ∈ P.support := by
  rw [support_effectiveEmbed]

/-- The effective cone embedding `(ι →₀ ℕ) →+ (ι →₀ ℤ)` is injective. -/
theorem effectiveEmbed_injective : Function.Injective (effectiveEmbed (ι := ι)) := by
  intro P₁ P₂ h
  ext π
  exact Nat.cast_injective congr($h π)
@[scoped simp] theorem effectiveEmbed_eq_iff {P₁ P₂ : ι →₀ ℕ} :
    effectiveEmbed P₁ = effectiveEmbed P₂ ↔ P₁ = P₂ := effectiveEmbed_injective.eq_iff
@[scoped simp] theorem effectiveEmbed_eq_zero_iff {P : ι →₀ ℕ} :
    effectiveEmbed P = 0 ↔ P = 0 := by
  rw [← map_zero effectiveEmbed, effectiveEmbed_eq_iff]
/-- Order reflection of `effectiveEmbed` with respect to the pointwise isobaric order. -/
@[scoped simp] theorem effectiveEmbed_le_effectiveEmbed_iff {P₁ P₂ : ι →₀ ℕ} :
    effectiveEmbed P₁ ≤ effectiveEmbed P₂ ↔ P₁ ≤ P₂ := by
  simp [Finsupp.le_def]
/-- `effectiveEmbed` preserves pointwise suprema (`⊔`). -/
theorem effectiveEmbed_sup (P₁ P₂ : ι →₀ ℕ) :
    effectiveEmbed (P₁ ⊔ P₂) = effectiveEmbed P₁ ⊔ effectiveEmbed P₂ := by
  ext π
  simp
/-- `effectiveEmbed` preserves pointwise infima (`⊓`). -/
theorem effectiveEmbed_inf (P₁ P₂ : ι →₀ ℕ) :
    effectiveEmbed (P₁ ⊓ P₂) = effectiveEmbed P₁ ⊓ effectiveEmbed P₂ := by
  ext π
  simp

/-- Predicate characterizing virtual isobaric classes with nonnegative cuspidal multiplicities
everywhere (`∀ π : ι, 0 ≤ X π`). -/
def IsEffectiveVirtual (X : ι →₀ ℤ) : Prop := ∀ π : ι, 0 ≤ X π
@[scoped simp] theorem isEffectiveVirtual_iff {X : ι →₀ ℤ} :
    IsEffectiveVirtual X ↔ ∀ π : ι, 0 ≤ X π := Iff.rfl
/-- `IsEffectiveVirtual X` coincides with `0 ≤ X` in the pointwise order on `ι →₀ ℤ`. -/
theorem isEffectiveVirtual_iff_nonneg {X : ι →₀ ℤ} : IsEffectiveVirtual X ↔ 0 ≤ X := by
  simp [IsEffectiveVirtual, Finsupp.le_def]
/-- The zero virtual class is effective. -/
theorem isEffectiveVirtual_zero : IsEffectiveVirtual (0 : ι →₀ ℤ) := fun _ ↦ le_rfl
/-- Pointwise sums of effective virtual classes are effective. -/
theorem IsEffectiveVirtual.add {X Y : ι →₀ ℤ}
    (hX : IsEffectiveVirtual X) (hY : IsEffectiveVirtual Y) : IsEffectiveVirtual (X + Y) :=
  fun π ↦ add_nonneg (hX π) (hY π)
/-- Every embedded effective isobaric sum satisfies `IsEffectiveVirtual`. -/
theorem isEffectiveVirtual_effectiveEmbed (P : ι →₀ ℕ) : IsEffectiveVirtual (effectiveEmbed P) :=
  fun π ↦ Nat.cast_nonneg (P π)

/-- Positive Jordan–Hahn part `X⁺ : ι →₀ ℕ` of a virtual isobaric class `X : ι →₀ ℤ`, clamping
each multiplicity `X π` via `Int.toNat`. -/
def posPart (X : ι →₀ ℤ) : ι →₀ ℕ := Finsupp.mapRange Int.toNat rfl X
/-- Negative Jordan–Hahn part `X⁻ : ι →₀ ℕ` of a virtual isobaric class `X : ι →₀ ℤ`, clamping
each negated multiplicity `-X π` via `Int.toNat`. -/
def negPart (X : ι →₀ ℤ) : ι →₀ ℕ := Finsupp.mapRange (fun z : ℤ ↦ Int.toNat (-z)) rfl X
/-- Total-variation isobaric sum `|X| = posPart X + negPart X : ι →₀ ℕ` recording absolute
cuspidal multiplicities. -/
def virtualAbs (X : ι →₀ ℤ) : ι →₀ ℕ := posPart X + negPart X
/-- Additive homomorphism `virtualDegree : (ι →₀ ℤ) →+ ℤ` summing signed cuspidal multiplicities
`∑ π ∈ X.support, X π`. -/
def virtualDegree : (ι →₀ ℤ) →+ ℤ where
  toFun X := X.sum (fun _ n ↦ n)
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Definitional unfolding of `virtualAbs`. -/
theorem virtualAbs_def (X : ι →₀ ℤ) : virtualAbs X = posPart X + negPart X := rfl
/-- Explicit sum formula for `virtualDegree X`. -/
theorem virtualDegree_apply (X : ι →₀ ℤ) : virtualDegree X = ∑ π ∈ X.support, X π := rfl
@[scoped simp] theorem posPart_zero : posPart (0 : ι →₀ ℤ) = 0 := Finsupp.mapRange_zero
@[scoped simp] theorem negPart_zero : negPart (0 : ι →₀ ℤ) = 0 := Finsupp.mapRange_zero
@[scoped simp] theorem posPart_neg (X : ι →₀ ℤ) :
    posPart (-X) = negPart X := Finsupp.ext fun _ ↦ rfl
@[scoped simp] theorem negPart_neg (X : ι →₀ ℤ) : negPart (-X) = posPart X := by
  ext π
  change Int.toNat (- -X π) = Int.toNat (X π)
  rw [neg_neg]
/-- Coordinate formula `(effectiveEmbed (posPart X)) π = max (X π) 0`. -/
theorem effectiveEmbed_posPart_apply (X : ι →₀ ℤ) (π : ι) :
    effectiveEmbed (posPart X) π = max (X π) 0 := Int.toNat_eq_max (X π)
/-- Coordinate formula `(effectiveEmbed (negPart X)) π = max (-X π) 0`. -/
theorem effectiveEmbed_negPart_apply (X : ι →₀ ℤ) (π : ι) :
    effectiveEmbed (negPart X) π = max (-X π) 0 := Int.toNat_eq_max (-X π)
@[scoped simp] theorem posPart_effectiveEmbed (P : ι →₀ ℕ) : posPart (effectiveEmbed P) = P := by
  apply effectiveEmbed_injective
  ext π
  rw [effectiveEmbed_posPart_apply, effectiveEmbed_apply]
  exact max_eq_left (Nat.cast_nonneg (P π))
@[scoped simp] theorem negPart_effectiveEmbed (P : ι →₀ ℕ) : negPart (effectiveEmbed P) = 0 := by
  apply effectiveEmbed_injective
  ext π
  rw [effectiveEmbed_negPart_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    effectiveEmbed_apply]
  exact max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg (P π)))

/-- Exact Jordan–Hahn decomposition of every virtual isobaric class `X : ι →₀ ℤ` as the
difference `effectiveEmbed (posPart X) - effectiveEmbed (negPart X)`. -/
theorem eq_effectiveEmbed_posPart_sub_negPart (X : ι →₀ ℤ) :
    X = effectiveEmbed (posPart X) - effectiveEmbed (negPart X) := by
  ext π
  rw [Finsupp.coe_sub, Pi.sub_apply, effectiveEmbed_posPart_apply, effectiveEmbed_negPart_apply]
  omega

/-- Characterization of the effective cone: `IsEffectiveVirtual X` holds if and only if `X` lies
in `Set.range effectiveEmbed`. -/
theorem isEffectiveVirtual_iff_mem_range_effectiveEmbed {X : ι →₀ ℤ} :
    IsEffectiveVirtual X ↔ X ∈ Set.range (effectiveEmbed (ι := ι)) := by
  refine ⟨fun hX ↦ ⟨posPart X, ?_⟩, ?_⟩
  · ext π
    rw [effectiveEmbed_posPart_apply]
    exact max_eq_left (hX π)
  · rintro ⟨P, rfl⟩
    exact isEffectiveVirtual_effectiveEmbed P

/-- `X` is effective if and only if its negative Jordan–Hahn part `negPart X` vanishes. -/
theorem isEffectiveVirtual_iff_negPart_eq_zero {X : ι →₀ ℤ} :
    IsEffectiveVirtual X ↔ negPart X = 0 := by
  refine ⟨fun hX ↦ effectiveEmbed_injective ?_, fun hneg π ↦ ?_⟩
  · ext π
    rw [effectiveEmbed_negPart_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact max_eq_right (neg_nonpos.mpr (hX π))
  · have hdec : X π = (effectiveEmbed (posPart X) - effectiveEmbed (negPart X)) π :=
      congr_arg (fun Z : ι →₀ ℤ ↦ Z π) (eq_effectiveEmbed_posPart_sub_negPart X)
    rw [hdec, hneg, map_zero, sub_zero, effectiveEmbed_apply]
    exact Nat.cast_nonneg _

/-- `X` is effective if and only if `X = effectiveEmbed (posPart X)`. -/
theorem isEffectiveVirtual_iff_eq_effectiveEmbed_posPart {X : ι →₀ ℤ} :
    IsEffectiveVirtual X ↔ X = effectiveEmbed (posPart X) := by
  refine ⟨fun hX ↦ ?_, fun hEq ↦ hEq ▸ isEffectiveVirtual_effectiveEmbed (posPart X)⟩
  have hdec := eq_effectiveEmbed_posPart_sub_negPart X
  rwa [isEffectiveVirtual_iff_negPart_eq_zero.mp hX, map_zero, sub_zero] at hdec

@[scoped simp] theorem mem_support_posPart_iff {X : ι →₀ ℤ} {π : ι} :
    π ∈ (posPart X).support ↔ 0 < X π := by
  rw [Finsupp.mem_support_iff]
  change Int.toNat (X π) ≠ 0 ↔ 0 < X π
  omega
@[scoped simp] theorem mem_support_negPart_iff {X : ι →₀ ℤ} {π : ι} :
    π ∈ (negPart X).support ↔ X π < 0 := by
  rw [Finsupp.mem_support_iff]
  change Int.toNat (-X π) ≠ 0 ↔ X π < 0
  omega

/-- The cuspidal supports of `posPart X` and `negPart X` are disjoint (`Disjoint` form). -/
theorem disjoint_support_posPart_negPart (X : ι →₀ ℤ) :
    Disjoint (posPart X).support (negPart X).support := by
  rw [Finset.disjoint_left]
  intro π hpos hneg
  exact lt_asymm (mem_support_posPart_iff.mp hpos) (mem_support_negPart_iff.mp hneg)
/-- The intersection `(posPart X).support ∩ (negPart X).support` is empty. -/
theorem support_posPart_inter_support_negPart [DecidableEq ι] (X : ι →₀ ℤ) :
    (posPart X).support ∩ (negPart X).support = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (disjoint_support_posPart_negPart X)
/-- The union `(posPart X).support ∪ (negPart X).support` equals `X.support`. -/
theorem support_posPart_union_support_negPart [DecidableEq ι] (X : ι →₀ ℤ) :
    (posPart X).support ∪ (negPart X).support = X.support := by
  ext π
  rw [Finset.mem_union, mem_support_posPart_iff, mem_support_negPart_iff,
    Finsupp.mem_support_iff]
  omega

/-- Coordinate formula `(effectiveEmbed (virtualAbs X)) π = |X π|`. -/
theorem effectiveEmbed_virtualAbs_apply (X : ι →₀ ℤ) (π : ι) :
    effectiveEmbed (virtualAbs X) π = |X π| := by
  rw [virtualAbs_def, map_add, Finsupp.coe_add, Pi.add_apply, effectiveEmbed_posPart_apply,
    effectiveEmbed_negPart_apply]
  rcases le_total 0 (X π) with h | h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega
/-- The support of `virtualAbs X` coincides with `X.support`. -/
theorem support_virtualAbs (X : ι →₀ ℤ) : (virtualAbs X).support = X.support := by
  ext π
  rw [← mem_support_effectiveEmbed, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
    effectiveEmbed_virtualAbs_apply, abs_ne_zero]
/-- Decomposition of `virtualDegree X` into positive minus negative constituent counts. -/
theorem virtualDegree_eq_posPart_sub_negPart (X : ι →₀ ℤ) :
    virtualDegree X =
      virtualDegree (effectiveEmbed (posPart X)) -
        virtualDegree (effectiveEmbed (negPart X)) := by
  conv_lhs => rw [eq_effectiveEmbed_posPart_sub_negPart X]
  exact map_sub virtualDegree _ _

/-- **Minimality of Jordan–Hahn Parts**: if `X = effectiveEmbed A - effectiveEmbed B` for
effective sums `A, B`, then `posPart X ≤ A` and `negPart X ≤ B`. -/
theorem posPart_le_and_negPart_le_of_eq_sub {X : ι →₀ ℤ} {A B : ι →₀ ℕ}
    (hX : X = effectiveEmbed A - effectiveEmbed B) : posPart X ≤ A ∧ negPart X ≤ B := by
  rw [← effectiveEmbed_le_effectiveEmbed_iff, ← effectiveEmbed_le_effectiveEmbed_iff]
  refine ⟨fun π ↦ ?_, fun π ↦ ?_⟩
  · have hπ : X π = (A π : ℤ) - (B π : ℤ) := by
      rw [hX, Finsupp.coe_sub, Pi.sub_apply, effectiveEmbed_apply, effectiveEmbed_apply]
    rw [effectiveEmbed_posPart_apply, effectiveEmbed_apply]
    omega
  · have hπ : X π = (A π : ℤ) - (B π : ℤ) := by
      rw [hX, Finsupp.coe_sub, Pi.sub_apply, effectiveEmbed_apply, effectiveEmbed_apply]
    rw [effectiveEmbed_negPart_apply, effectiveEmbed_apply]
    omega

/-- Common-excess formula for the positive term: if `X = effectiveEmbed A - effectiveEmbed B`,
then `A = (A ⊓ B) + posPart X`. -/
theorem eq_inf_add_posPart_of_eq_sub {X : ι →₀ ℤ} {A B : ι →₀ ℕ}
    (hX : X = effectiveEmbed A - effectiveEmbed B) : A = (A ⊓ B) + posPart X := by
  apply effectiveEmbed_injective
  ext π
  have hπ : X π = (A π : ℤ) - (B π : ℤ) := by
    rw [hX, Finsupp.coe_sub, Pi.sub_apply, effectiveEmbed_apply, effectiveEmbed_apply]
  rw [map_add, effectiveEmbed_inf, Finsupp.coe_add, Pi.add_apply, Finsupp.inf_apply,
    effectiveEmbed_apply, effectiveEmbed_apply, effectiveEmbed_posPart_apply]
  change (A π : ℤ) = min (A π : ℤ) (B π : ℤ) + max (X π) 0
  omega

/-- Common-excess formula for the negative term: if `X = effectiveEmbed A - effectiveEmbed B`,
then `B = (A ⊓ B) + negPart X`. -/
theorem eq_inf_add_negPart_of_eq_sub {X : ι →₀ ℤ} {A B : ι →₀ ℕ}
    (hX : X = effectiveEmbed A - effectiveEmbed B) : B = (A ⊓ B) + negPart X := by
  apply effectiveEmbed_injective
  ext π
  have hπ : X π = (A π : ℤ) - (B π : ℤ) := by
    rw [hX, Finsupp.coe_sub, Pi.sub_apply, effectiveEmbed_apply, effectiveEmbed_apply]
  rw [map_add, effectiveEmbed_inf, Finsupp.coe_add, Pi.add_apply, Finsupp.inf_apply,
    effectiveEmbed_apply, effectiveEmbed_apply, effectiveEmbed_negPart_apply]
  change (B π : ℤ) = min (A π : ℤ) (B π : ℤ) + max (-X π) 0
  omega

/-- **Unique Disjoint Jordan–Hahn Decomposition Theorem**: if `X = effectiveEmbed A -
effectiveEmbed B` with `Disjoint A.support B.support`, then `A = posPart X` and `B = negPart X`. -/
theorem eq_posPart_and_eq_negPart_of_disjoint {X : ι →₀ ℤ} {A B : ι →₀ ℕ}
    (hX : X = effectiveEmbed A - effectiveEmbed B) (hdisj : Disjoint A.support B.support) :
    A = posPart X ∧ B = negPart X := by
  have hinf : A ⊓ B = 0 := (Finsupp.disjoint_iff.mpr hdisj).eq_bot
  refine ⟨?_, ?_⟩
  · rw [eq_inf_add_posPart_of_eq_sub hX, hinf, zero_add]
  · rw [eq_inf_add_negPart_of_eq_sub hX, hinf, zero_add]

/-- Necessary and sufficient characterization of `(posPart X, negPart X)` as the unique disjoint
effective decomposition of `X`. -/
theorem eq_posPart_and_eq_negPart_iff {X : ι →₀ ℤ} {A B : ι →₀ ℕ} :
    (X = effectiveEmbed A - effectiveEmbed B ∧ Disjoint A.support B.support) ↔
      A = posPart X ∧ B = negPart X :=
  ⟨fun ⟨hX, hdisj⟩ ↦ eq_posPart_and_eq_negPart_of_disjoint hX hdisj,
    fun ⟨hA, hB⟩ ↦ ⟨hA ▸ hB ▸ eq_effectiveEmbed_posPart_sub_negPart X,
      hA ▸ hB ▸ disjoint_support_posPart_negPart X⟩⟩

end ConeAndJordanHahn

/-! ### Rankin–Selberg symmetric bilinear pole form and Cauchy–Schwarz inequality -/

section RankinPairing
variable {ι : Type*} [DecidableEq ι]

/-- Symmetric $\mathbb{Z}$-bilinear Rankin–Selberg pole pairing on virtual isobaric classes
`X, Y : ι →₀ ℤ`, defined by `∑ π ∈ X.support ∪ Y.support, X π * Y π`. -/
def virtualRankinPairing (X Y : ι →₀ ℤ) : ℤ := ∑ π ∈ X.support ∪ Y.support, X π * Y π
/-- Definitional unfolding of `virtualRankinPairing`. -/
theorem virtualRankinPairing_def (X Y : ι →₀ ℤ) :
    virtualRankinPairing X Y = ∑ π ∈ X.support ∪ Y.support, X π * Y π := rfl
/-- Reduction of `virtualRankinPairing X Y` to summation over `X.support` alone. -/
theorem virtualRankinPairing_eq_sum_support_left (X Y : ι →₀ ℤ) :
    virtualRankinPairing X Y = ∑ π ∈ X.support, X π * Y π := by
  rw [virtualRankinPairing_def]
  symm
  refine Finset.sum_subset Finset.subset_union_left fun π _ hnot ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
/-- Reduction of `virtualRankinPairing X Y` to summation over `Y.support` alone. -/
theorem virtualRankinPairing_eq_sum_support_right (X Y : ι →₀ ℤ) :
    virtualRankinPairing X Y = ∑ π ∈ Y.support, X π * Y π := by
  rw [virtualRankinPairing_def]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun π _ hnot ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
/-- Re-indexing `virtualRankinPairing X Y` over any ambient finset `S` containing `X.support`. -/
theorem virtualRankinPairing_eq_sum_of_support_subset_left {X Y : ι →₀ ℤ} {S : Finset ι}
    (hS : X.support ⊆ S) : virtualRankinPairing X Y = ∑ π ∈ S, X π * Y π := by
  rw [virtualRankinPairing_eq_sum_support_left]
  refine Finset.sum_subset hS fun π _ hnot ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
/-- Re-indexing `virtualRankinPairing X Y` over any ambient finset `S` containing `Y.support`. -/
theorem virtualRankinPairing_eq_sum_of_support_subset_right {X Y : ι →₀ ℤ} {S : Finset ι}
    (hS : Y.support ⊆ S) : virtualRankinPairing X Y = ∑ π ∈ S, X π * Y π := by
  rw [virtualRankinPairing_eq_sum_support_right]
  refine Finset.sum_subset hS fun π _ hnot ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]

/-- Symmetry of the Rankin–Selberg pole pairing. -/
theorem virtualRankinPairing_comm (X Y : ι →₀ ℤ) :
    virtualRankinPairing X Y = virtualRankinPairing Y X := by
  rw [virtualRankinPairing_def, virtualRankinPairing_def, Finset.union_comm]
  exact Finset.sum_congr rfl fun π _ ↦ mul_comm (X π) (Y π)
@[scoped simp] theorem virtualRankinPairing_zero_left (Y : ι →₀ ℤ) :
    virtualRankinPairing 0 Y = 0 := by
  rw [virtualRankinPairing_eq_sum_support_left, Finsupp.support_zero, Finset.sum_empty]
@[scoped simp] theorem virtualRankinPairing_zero_right (X : ι →₀ ℤ) :
    virtualRankinPairing X 0 = 0 := by
  rw [virtualRankinPairing_eq_sum_support_right, Finsupp.support_zero, Finset.sum_empty]
/-- Left additivity of `virtualRankinPairing`. -/
theorem virtualRankinPairing_add_left (X₁ X₂ Y : ι →₀ ℤ) :
    virtualRankinPairing (X₁ + X₂) Y =
      virtualRankinPairing X₁ Y + virtualRankinPairing X₂ Y := by
  rw [virtualRankinPairing_eq_sum_support_right, virtualRankinPairing_eq_sum_support_right,
    virtualRankinPairing_eq_sum_support_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finsupp.coe_add, Pi.add_apply, add_mul]
/-- Right additivity of `virtualRankinPairing`. -/
theorem virtualRankinPairing_add_right (X Y₁ Y₂ : ι →₀ ℤ) :
    virtualRankinPairing X (Y₁ + Y₂) =
      virtualRankinPairing X Y₁ + virtualRankinPairing X Y₂ := by
  rw [virtualRankinPairing_eq_sum_support_left, virtualRankinPairing_eq_sum_support_left,
    virtualRankinPairing_eq_sum_support_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finsupp.coe_add, Pi.add_apply, mul_add]

/-- Bundled additive bilinear homomorphism `(ι →₀ ℤ) →+ (ι →₀ ℤ) →+ ℤ` representing the
Rankin–Selberg pole pairing. -/
def virtualRankinPairingHom : (ι →₀ ℤ) →+ (ι →₀ ℤ) →+ ℤ where
  toFun X :=
    { toFun := fun Y ↦ virtualRankinPairing X Y
      map_zero' := virtualRankinPairing_zero_right X
      map_add' := virtualRankinPairing_add_right X }
  map_zero' := AddMonoidHom.ext virtualRankinPairing_zero_left
  map_add' X₁ X₂ := AddMonoidHom.ext (virtualRankinPairing_add_left X₁ X₂)

@[scoped simp] theorem virtualRankinPairingHom_apply (X Y : ι →₀ ℤ) :
    virtualRankinPairingHom X Y = virtualRankinPairing X Y := rfl
/-- Left subtraction linearity of `virtualRankinPairing`. -/
theorem virtualRankinPairing_sub_left (X₁ X₂ Y : ι →₀ ℤ) :
    virtualRankinPairing (X₁ - X₂) Y =
      virtualRankinPairing X₁ Y - virtualRankinPairing X₂ Y :=
  map_sub (virtualRankinPairingHom.flip Y) X₁ X₂
/-- Right subtraction linearity of `virtualRankinPairing`. -/
theorem virtualRankinPairing_sub_right (X Y₁ Y₂ : ι →₀ ℤ) :
    virtualRankinPairing X (Y₁ - Y₂) =
      virtualRankinPairing X Y₁ - virtualRankinPairing X Y₂ :=
  map_sub (virtualRankinPairingHom X) Y₁ Y₂

/-- Pairing on the right with a weighted singleton `Finsupp.single τ b`. -/
theorem virtualRankinPairing_single_right_mul (X : ι →₀ ℤ) (τ : ι) (b : ℤ) :
    virtualRankinPairing X (Finsupp.single τ b) = X τ * b := by
  rw [virtualRankinPairing_eq_sum_of_support_subset_right Finsupp.support_single_subset]
  simp
/-- Pairing against a unit cuspidal singleton `Finsupp.single τ 1` extracts `X τ`. -/
@[scoped simp] theorem virtualRankinPairing_single_right (X : ι →₀ ℤ) (τ : ι) :
    virtualRankinPairing X (Finsupp.single τ 1) = X τ := by
  rw [virtualRankinPairing_single_right_mul, mul_one]
/-- Orthonormality of cuspidal basis singletons under `virtualRankinPairing`. -/
theorem virtualRankinPairing_single_single (π τ : ι) (a b : ℤ) :
    virtualRankinPairing (Finsupp.single π a) (Finsupp.single τ b) =
      if π = τ then a * b else 0 := by
  rw [virtualRankinPairing_single_right_mul]
  by_cases h : π = τ
  · subst h
    simp
  · simp [h]
/-- Cuspidal twist completeness: two virtual classes coincide if and only if they have equal
Rankin–Selberg pairings against all cuspidal singletons `Finsupp.single τ 1`. -/
theorem forall_virtualRankinPairing_single_eq_iff {X Y : ι →₀ ℤ} :
    (∀ τ : ι, virtualRankinPairing X (Finsupp.single τ 1) =
      virtualRankinPairing Y (Finsupp.single τ 1)) ↔ X = Y := by
  simp [DFunLike.ext_iff]
/-- Nondegeneracy of `virtualRankinPairing`: equality against all `Z : ι →₀ ℤ` characterizes
equality in `ι →₀ ℤ`. -/
theorem virtualRankinPairing_ext_iff {X Y : ι →₀ ℤ} :
    (∀ Z : ι →₀ ℤ, virtualRankinPairing X Z = virtualRankinPairing Y Z) ↔ X = Y :=
  ⟨fun h ↦ forall_virtualRankinPairing_single_eq_iff.mp fun τ ↦ h (Finsupp.single τ 1),
    fun h _ ↦ h ▸ rfl⟩

/-- Expression of the self-pairing `virtualRankinPairing X X` as `∑ π ∈ X.support, X π ^ 2`. -/
theorem virtualRankinPairing_self_eq_sum_sq (X : ι →₀ ℤ) :
    virtualRankinPairing X X = ∑ π ∈ X.support, X π ^ 2 := by
  rw [virtualRankinPairing_eq_sum_support_left]
  exact Finset.sum_congr rfl fun π _ ↦ (sq (X π)).symm
/-- Nonnegativity of the quadratic Rankin–Selberg self-pairing `0 ≤ virtualRankinPairing X X`. -/
theorem virtualRankinPairing_self_nonneg (X : ι →₀ ℤ) : 0 ≤ virtualRankinPairing X X := by
  rw [virtualRankinPairing_self_eq_sum_sq]
  exact Finset.sum_nonneg fun π _ ↦ sq_nonneg (X π)

/-- **Positive-Definiteness of the Rankin–Selberg Pole Form**:
`virtualRankinPairing X X = 0` holds if and only if `X = 0`. -/
@[scoped simp] theorem virtualRankinPairing_self_eq_zero_iff {X : ι →₀ ℤ} :
    virtualRankinPairing X X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ virtualRankinPairing_zero_left 0⟩
  rw [virtualRankinPairing_self_eq_sum_sq] at h
  have hall : ∀ π ∈ X.support, X π ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun π _ ↦ sq_nonneg (X π))).mp h
  ext π
  by_cases hπ : π ∈ X.support
  · exact sq_eq_zero_iff.mp (hall π hπ)
  · exact Finsupp.notMem_support_iff.mp hπ

/-- Polarization expansion of `virtualRankinPairing (X - Y) (X - Y)`. -/
theorem virtualRankinPairing_sub_self (X Y : ι →₀ ℤ) :
    virtualRankinPairing (X - Y) (X - Y) =
      virtualRankinPairing X X - 2 * virtualRankinPairing X Y + virtualRankinPairing Y Y := by
  rw [virtualRankinPairing_sub_left, virtualRankinPairing_sub_right,
    virtualRankinPairing_sub_right, virtualRankinPairing_comm Y X]
  ring

/-- Virtual classes with disjoint cuspidal supports have vanishing Rankin–Selberg pairing. -/
theorem virtualRankinPairing_eq_zero_of_disjoint_support {X Y : ι →₀ ℤ}
    (h : Disjoint X.support Y.support) : virtualRankinPairing X Y = 0 := by
  rw [virtualRankinPairing_eq_sum_support_left]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hπ), mul_zero]
/-- Orthogonality of the positive and negative Jordan–Hahn parts of any virtual class `X`. -/
theorem virtualRankinPairing_posPart_negPart (X : ι →₀ ℤ) :
    virtualRankinPairing (effectiveEmbed (posPart X)) (effectiveEmbed (negPart X)) = 0 := by
  apply virtualRankinPairing_eq_zero_of_disjoint_support
  rw [support_effectiveEmbed, support_effectiveEmbed]
  exact disjoint_support_posPart_negPart X
/-- Pythagorean norm decomposition across Jordan–Hahn parts:
`⟨X, X⟩ = ⟨posPart X, posPart X⟩ + ⟨negPart X, negPart X⟩`. -/
theorem virtualRankinPairing_self_eq_posPart_add_negPart (X : ι →₀ ℤ) :
    virtualRankinPairing X X =
      virtualRankinPairing (effectiveEmbed (posPart X)) (effectiveEmbed (posPart X)) +
        virtualRankinPairing (effectiveEmbed (negPart X)) (effectiveEmbed (negPart X)) := by
  conv_lhs => rw [eq_effectiveEmbed_posPart_sub_negPart X]
  rw [virtualRankinPairing_sub_self, virtualRankinPairing_posPart_negPart]
  ring

/-- On effective isobaric sums, `virtualRankinPairing` is nonnegative. -/
theorem virtualRankinPairing_effectiveEmbed_nonneg (P₁ P₂ : ι →₀ ℕ) :
    0 ≤ virtualRankinPairing (effectiveEmbed P₁) (effectiveEmbed P₂) := by
  rw [virtualRankinPairing_eq_sum_support_left]
  exact Finset.sum_nonneg fun π _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Effective Orthogonality Criterion**: for effective isobaric sums `P₁, P₂ : ι →₀ ℕ`,
`virtualRankinPairing (effectiveEmbed P₁) (effectiveEmbed P₂) = 0` holds if and only if
`P₁.support` and `P₂.support` are disjoint. -/
theorem virtualRankinPairing_effectiveEmbed_eq_zero_iff {P₁ P₂ : ι →₀ ℕ} :
    virtualRankinPairing (effectiveEmbed P₁) (effectiveEmbed P₂) = 0 ↔
      Disjoint P₁.support P₂.support := by
  constructor
  · intro h
    rw [virtualRankinPairing_eq_sum_support_left, support_effectiveEmbed] at h
    have hnonneg : ∀ π ∈ P₁.support, 0 ≤ (P₁ π : ℤ) * (P₂ π : ℤ) :=
      fun π _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
    rw [Finset.disjoint_left]
    intro π hP₁ hP₂
    rcases mul_eq_zero.mp (hall π hP₁) with h₁ | h₂
    · exact Finsupp.mem_support_iff.mp hP₁ (Nat.cast_eq_zero.mp h₁)
    · exact Finsupp.mem_support_iff.mp hP₂ (Nat.cast_eq_zero.mp h₂)
  · intro hdisj
    apply virtualRankinPairing_eq_zero_of_disjoint_support
    rwa [support_effectiveEmbed, support_effectiveEmbed]

/-- **Lagrange's Identity for `virtualRankinPairing`**:
`2 * (⟨X, X⟩ * ⟨Y, Y⟩ - ⟨X, Y⟩^2) = ∑ π ∈ S, ∑ σ ∈ S, (X π * Y σ - X σ * Y π)^2`
for `S = X.support ∪ Y.support`. -/
theorem lagrange_identity_virtualRankinPairing (X Y : ι →₀ ℤ) :
    2 * (virtualRankinPairing X X * virtualRankinPairing Y Y -
        virtualRankinPairing X Y ^ 2) =
      ∑ π ∈ X.support ∪ Y.support,
        ∑ σ ∈ X.support ∪ Y.support, (X π * Y σ - X σ * Y π) ^ 2 := by
  set S := X.support ∪ Y.support
  have hXX : virtualRankinPairing X X = ∑ π ∈ S, X π ^ 2 := by
    rw [virtualRankinPairing_eq_sum_of_support_subset_left Finset.subset_union_left]
    exact Finset.sum_congr rfl fun π _ ↦ (sq (X π)).symm
  have hYY : virtualRankinPairing Y Y = ∑ σ ∈ S, Y σ ^ 2 := by
    rw [virtualRankinPairing_eq_sum_of_support_subset_left Finset.subset_union_right]
    exact Finset.sum_congr rfl fun σ _ ↦ (sq (Y σ)).symm
  have hXY : virtualRankinPairing X Y = ∑ π ∈ S, X π * Y π := virtualRankinPairing_def X Y
  have hexpand :
      ∑ π ∈ S, ∑ σ ∈ S, (X π * Y σ - X σ * Y π) ^ 2 =
        ∑ π ∈ S, ∑ σ ∈ S, (X π ^ 2 * Y σ ^ 2) + ∑ π ∈ S, ∑ σ ∈ S, (X σ ^ 2 * Y π ^ 2) -
          2 * ∑ π ∈ S, ∑ σ ∈ S, ((X π * Y π) * (X σ * Y σ)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  have h₁ : (∑ π ∈ S, ∑ σ ∈ S, X π ^ 2 * Y σ ^ 2) = (∑ π ∈ S, X π ^ 2) * ∑ σ ∈ S, Y σ ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h₂ : (∑ π ∈ S, ∑ σ ∈ S, X σ ^ 2 * Y π ^ 2) = (∑ σ ∈ S, X σ ^ 2) * ∑ π ∈ S, Y π ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h₃ :
      (∑ π ∈ S, ∑ σ ∈ S, (X π * Y π) * (X σ * Y σ)) =
        (∑ π ∈ S, X π * Y π) * ∑ σ ∈ S, X σ * Y σ := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexpand, h₁, h₂, h₃, ← hXX, ← hYY, ← hXY]
  ring

/-- **Cauchy–Schwarz Inequality on the Virtual Isobaric Grothendieck Group**:
`(virtualRankinPairing X Y) ^ 2 ≤ virtualRankinPairing X X * virtualRankinPairing Y Y`. -/
theorem virtualRankinPairing_sq_le (X Y : ι →₀ ℤ) :
    virtualRankinPairing X Y ^ 2 ≤ virtualRankinPairing X X * virtualRankinPairing Y Y := by
  have hnonneg :
      0 ≤ ∑ π ∈ X.support ∪ Y.support,
        ∑ σ ∈ X.support ∪ Y.support, (X π * Y σ - X σ * Y π) ^ 2 :=
    Finset.sum_nonneg fun π _ ↦ Finset.sum_nonneg fun σ _ ↦ sq_nonneg _
  rw [← lagrange_identity_virtualRankinPairing] at hnonneg
  linarith

/-- **Cauchy–Schwarz Equality Characterization**:
`virtualRankinPairing X Y ^ 2 = virtualRankinPairing X X * virtualRankinPairing Y Y` holds if and
only if `∀ π σ : ι, X π * Y σ = X σ * Y π`. -/
theorem virtualRankinPairing_sq_eq_iff (X Y : ι →₀ ℤ) :
    virtualRankinPairing X Y ^ 2 = virtualRankinPairing X X * virtualRankinPairing Y Y ↔
      ∀ π σ : ι, X π * Y σ = X σ * Y π := by
  set S := X.support ∪ Y.support
  have hlag := lagrange_identity_virtualRankinPairing X Y
  constructor
  · intro hEq π σ
    have hzero : ∑ α ∈ S, ∑ β ∈ S, (X α * Y β - X β * Y α) ^ 2 = 0 := by linarith
    by_cases hπ : π ∈ S
    · by_cases hσ : σ ∈ S
      · have houter :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun α _ ↦ Finset.sum_nonneg fun β _ ↦ sq_nonneg _)).mp hzero π hπ
        have hinner :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun β _ ↦ sq_nonneg _)).mp houter σ hσ
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)
      · have hXσ : X σ = 0 :=
          Finsupp.notMem_support_iff.mp (fun hm ↦ hσ (Finset.mem_union_left _ hm))
        have hYσ : Y σ = 0 :=
          Finsupp.notMem_support_iff.mp (fun hm ↦ hσ (Finset.mem_union_right _ hm))
        rw [hXσ, hYσ, mul_zero, zero_mul]
    · have hXπ : X π = 0 :=
        Finsupp.notMem_support_iff.mp (fun hm ↦ hπ (Finset.mem_union_left _ hm))
      have hYπ : Y π = 0 :=
        Finsupp.notMem_support_iff.mp (fun hm ↦ hπ (Finset.mem_union_right _ hm))
      rw [hXπ, hYπ, zero_mul, mul_zero]
  · intro hall
    have hzero : ∑ α ∈ S, ∑ β ∈ S, (X α * Y β - X β * Y α) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
      rw [hall α β, sub_self, sq, zero_mul]
    linarith

/-- Colinearity form of Cauchy–Schwarz equality when `Y ≠ 0`: equality holds if and only if there
exist integers `a, b : ℤ` with `b ≠ 0` and `b • X = a • Y`. -/
theorem virtualRankinPairing_sq_eq_iff_exists_zsmul {X Y : ι →₀ ℤ} (hY : Y ≠ 0) :
    virtualRankinPairing X Y ^ 2 = virtualRankinPairing X X * virtualRankinPairing Y Y ↔
      ∃ a b : ℤ, b ≠ 0 ∧ b • X = a • Y := by
  rw [virtualRankinPairing_sq_eq_iff]
  constructor
  · intro hall
    obtain ⟨σ₀, hσ₀⟩ := Finsupp.support_nonempty_iff.mpr hY
    refine ⟨X σ₀, Y σ₀, Finsupp.mem_support_iff.mp hσ₀, ?_⟩
    ext π
    simp only [Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    rw [mul_comm (Y σ₀) (X π), hall π σ₀]
  · rintro ⟨a, b, hb, hrel⟩ π σ
    have hπ : b * X π = a * Y π := by
      have h1 : (b • X) π = (a • Y) π := congr($hrel π)
      simpa only [Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id] using h1
    have hσ : b * X σ = a * Y σ := by
      have h2 : (b • X) σ = (a • Y) σ := congr($hrel σ)
      simpa only [Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id] using h2
    have hmul : b * (X π * Y σ - X σ * Y π) = 0 := by
      calc
        b * (X π * Y σ - X σ * Y π) = (b * X π) * Y σ - (b * X σ) * Y π := by ring
        _ = (a * Y π) * Y σ - (a * Y σ) * Y π := by rw [hπ, hσ]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb)

end RankinPairing

/-! ### Eulerian ratio pole cancellation, common part, and isobaric divisibility -/

section EulerianRatioCancellation
variable {ι : Type*}

/-- Greatest common effective isobaric sub-sum `P₁ ⊓ P₂ : ι →₀ ℕ`, taking the pointwise minimum
cuspidal multiplicity at every `π : ι`. -/
def commonPart (P₁ P₂ : ι →₀ ℕ) : ι →₀ ℕ := P₁ ⊓ P₂
/-- Reduced numerator `posPart (effectiveEmbed P₁ - effectiveEmbed P₂) : ι →₀ ℕ` of the formal
Eulerian Rankin–Selberg $L$-ratio associated to `(P₁, P₂)`. -/
def reducedNum (P₁ P₂ : ι →₀ ℕ) : ι →₀ ℕ := posPart (effectiveEmbed P₁ - effectiveEmbed P₂)
/-- Reduced denominator `negPart (effectiveEmbed P₁ - effectiveEmbed P₂) : ι →₀ ℕ` of the formal
Eulerian Rankin–Selberg $L$-ratio associated to `(P₁, P₂)`. -/
def reducedDen (P₁ P₂ : ι →₀ ℕ) : ι →₀ ℕ := negPart (effectiveEmbed P₁ - effectiveEmbed P₂)
/-- Net pole order at `s = 1` of the Rankin–Selberg ratio `L^S(s, P₁ × τ^∨) / L^S(s, P₂ × τ^∨)`
against a cuspidal twist `τ : ι`, defined via `virtualRankinPairing` with `Finsupp.single τ 1`. -/
def ratioPoleOrder [DecidableEq ι] (P₁ P₂ : ι →₀ ℕ) (τ : ι) : ℤ :=
  virtualRankinPairing (effectiveEmbed P₁ - effectiveEmbed P₂) (Finsupp.single τ 1)

/-- Definitional unfolding of `commonPart`. -/
theorem commonPart_def (P₁ P₂ : ι →₀ ℕ) : commonPart P₁ P₂ = P₁ ⊓ P₂ := rfl
/-- Definitional unfolding of `reducedNum`. -/
theorem reducedNum_def (P₁ P₂ : ι →₀ ℕ) :
    reducedNum P₁ P₂ = posPart (effectiveEmbed P₁ - effectiveEmbed P₂) := rfl
/-- Definitional unfolding of `reducedDen`. -/
theorem reducedDen_def (P₁ P₂ : ι →₀ ℕ) :
    reducedDen P₁ P₂ = negPart (effectiveEmbed P₁ - effectiveEmbed P₂) := rfl
/-- Definitional unfolding of `ratioPoleOrder`. -/
theorem ratioPoleOrder_def [DecidableEq ι] (P₁ P₂ : ι →₀ ℕ) (τ : ι) :
    ratioPoleOrder P₁ P₂ τ =
      virtualRankinPairing (effectiveEmbed P₁ - effectiveEmbed P₂) (Finsupp.single τ 1) := rfl

@[scoped simp] theorem commonPart_apply (P₁ P₂ : ι →₀ ℕ) (π : ι) :
    commonPart P₁ P₂ π = min (P₁ π) (P₂ π) := rfl
/-- `commonPart P₁ P₂ = P₂` holds if and only if `P₂ ≤ P₁`. -/
theorem commonPart_eq_right_iff {P₁ P₂ : ι →₀ ℕ} : commonPart P₁ P₂ = P₂ ↔ P₂ ≤ P₁ := inf_eq_right
/-- `commonPart P₁ P₂ = 0` holds if and only if `P₁` and `P₂` have disjoint supports. -/
theorem commonPart_eq_zero_iff_disjoint_support {P₁ P₂ : ι →₀ ℕ} :
    commonPart P₁ P₂ = 0 ↔ Disjoint P₁.support P₂.support := by
  rw [← Finsupp.disjoint_iff, disjoint_iff, commonPart_def, bot_eq_zero]

@[scoped simp] theorem reducedNum_apply (P₁ P₂ : ι →₀ ℕ) (π : ι) :
    reducedNum P₁ P₂ π = P₁ π - P₂ π := by
  have h := effectiveEmbed_posPart_apply (effectiveEmbed P₁ - effectiveEmbed P₂) π
  rw [← reducedNum_def, effectiveEmbed_apply, Finsupp.coe_sub, Pi.sub_apply,
    effectiveEmbed_apply, effectiveEmbed_apply] at h
  omega
@[scoped simp] theorem reducedDen_apply (P₁ P₂ : ι →₀ ℕ) (π : ι) :
    reducedDen P₁ P₂ π = P₂ π - P₁ π := by
  have h := effectiveEmbed_negPart_apply (effectiveEmbed P₁ - effectiveEmbed P₂) π
  rw [← reducedDen_def, effectiveEmbed_apply, Finsupp.coe_sub, Pi.sub_apply,
    effectiveEmbed_apply, effectiveEmbed_apply] at h
  omega

/-- Explicit multiplicity difference formula for `ratioPoleOrder`:
`ratioPoleOrder P₁ P₂ τ = (P₁ τ : ℤ) - (P₂ τ : ℤ)`. -/
@[scoped simp] theorem ratioPoleOrder_eq_sub [DecidableEq ι] (P₁ P₂ : ι →₀ ℕ) (τ : ι) :
    ratioPoleOrder P₁ P₂ τ = (P₁ τ : ℤ) - (P₂ τ : ℤ) := by
  rw [ratioPoleOrder_def, virtualRankinPairing_single_right, Finsupp.coe_sub, Pi.sub_apply,
    effectiveEmbed_apply, effectiveEmbed_apply]
@[scoped simp] theorem ratioPoleOrder_self [DecidableEq ι] (P : ι →₀ ℕ) (τ : ι) :
    ratioPoleOrder P P τ = 0 := by
  rw [ratioPoleOrder_eq_sub, sub_self]
/-- Multiplicative telescoping of Eulerian $L$-ratios adds pole orders at `s = 1`. -/
theorem ratioPoleOrder_trans [DecidableEq ι] (P₁ P₂ P₃ : ι →₀ ℕ) (τ : ι) :
    ratioPoleOrder P₁ P₃ τ = ratioPoleOrder P₁ P₂ τ + ratioPoleOrder P₂ P₃ τ := by
  rw [ratioPoleOrder_eq_sub, ratioPoleOrder_eq_sub, ratioPoleOrder_eq_sub]
  ring

/-- **Exact Common-Constituent Numerator Decomposition**:
`P₁ = commonPart P₁ P₂ + reducedNum P₁ P₂`. -/
theorem eq_commonPart_add_reducedNum (P₁ P₂ : ι →₀ ℕ) :
    P₁ = commonPart P₁ P₂ + reducedNum P₁ P₂ := eq_inf_add_posPart_of_eq_sub rfl
/-- **Exact Common-Constituent Denominator Decomposition**:
`P₂ = commonPart P₁ P₂ + reducedDen P₁ P₂`. -/
theorem eq_commonPart_add_reducedDen (P₁ P₂ : ι →₀ ℕ) :
    P₂ = commonPart P₁ P₂ + reducedDen P₁ P₂ := eq_inf_add_negPart_of_eq_sub rfl
/-- **Support Disjointness of Reduced Constituents**: `reducedNum P₁ P₂` and `reducedDen P₁ P₂`
share zero cuspidal constituents. -/
theorem disjoint_support_reducedNum_reducedDen (P₁ P₂ : ι →₀ ℕ) :
    Disjoint (reducedNum P₁ P₂).support (reducedDen P₁ P₂).support :=
  disjoint_support_posPart_negPart (effectiveEmbed P₁ - effectiveEmbed P₂)
/-- **Zero Residual Pole-Zero Cancellation**: `reducedNum P₁ P₂` and `reducedDen P₁ P₂` are
orthogonal under `virtualRankinPairing`. -/
theorem virtualRankinPairing_reducedNum_reducedDen [DecidableEq ι] (P₁ P₂ : ι →₀ ℕ) :
    virtualRankinPairing
      (effectiveEmbed (reducedNum P₁ P₂)) (effectiveEmbed (reducedDen P₁ P₂)) = 0 :=
  virtualRankinPairing_posPart_negPart (effectiveEmbed P₁ - effectiveEmbed P₂)
/-- Virtual Grothendieck equality between `(P₁, P₂)` and `(reducedNum, reducedDen)`. -/
theorem effectiveEmbed_sub_eq_reduced (P₁ P₂ : ι →₀ ℕ) :
    effectiveEmbed P₁ - effectiveEmbed P₂ =
      effectiveEmbed (reducedNum P₁ P₂) - effectiveEmbed (reducedDen P₁ P₂) :=
  eq_effectiveEmbed_posPart_sub_negPart (effectiveEmbed P₁ - effectiveEmbed P₂)
/-- Reducing `(P₁, P₂)` to `(reducedNum P₁ P₂, reducedDen P₁ P₂)` preserves `ratioPoleOrder` at
every cuspidal twist `τ : ι`. -/
theorem ratioPoleOrder_reduced [DecidableEq ι] (P₁ P₂ : ι →₀ ℕ) (τ : ι) :
    ratioPoleOrder (reducedNum P₁ P₂) (reducedDen P₁ P₂) τ = ratioPoleOrder P₁ P₂ τ := by
  rw [ratioPoleOrder_def, ratioPoleOrder_def, ← effectiveEmbed_sub_eq_reduced]

/-- **Uniqueness of Common-Constituent Reduction**: if `P₁ = C + N` and `P₂ = C + D` with
`Disjoint N.support D.support`, then `C = commonPart P₁ P₂`, `N = reducedNum P₁ P₂`, and
`D = reducedDen P₁ P₂`. -/
theorem unique_commonPart_reducedNum_reducedDen {P₁ P₂ C N D : ι →₀ ℕ}
    (h₁ : P₁ = C + N) (h₂ : P₂ = C + D) (hdisj : Disjoint N.support D.support) :
    C = commonPart P₁ P₂ ∧ N = reducedNum P₁ P₂ ∧ D = reducedDen P₁ P₂ := by
  have hsub : effectiveEmbed P₁ - effectiveEmbed P₂ = effectiveEmbed N - effectiveEmbed D := by
    rw [h₁, h₂, map_add, map_add, add_sub_add_left_eq_sub]
  obtain ⟨hN, hD⟩ := eq_posPart_and_eq_negPart_of_disjoint hsub hdisj
  rw [← reducedNum_def] at hN
  rw [← reducedDen_def] at hD
  refine ⟨?_, hN, hD⟩
  have hcancel : C + N = commonPart P₁ P₂ + N := by
    rw [← h₁, hN, ← eq_commonPart_add_reducedNum]
  exact add_right_cancel hcancel

/-- Net pole at `s = 1` (`0 < ratioPoleOrder P₁ P₂ τ`) occurs if and only if `τ` belongs to the
support of `reducedNum P₁ P₂`. -/
theorem ratioPoleOrder_pos_iff_mem_support_reducedNum [DecidableEq ι]
    {P₁ P₂ : ι →₀ ℕ} {τ : ι} :
    0 < ratioPoleOrder P₁ P₂ τ ↔ τ ∈ (reducedNum P₁ P₂).support := by
  rw [reducedNum_def, mem_support_posPart_iff, ratioPoleOrder_eq_sub, Finsupp.coe_sub,
    Pi.sub_apply, effectiveEmbed_apply, effectiveEmbed_apply]
/-- Net zero at `s = 1` (`ratioPoleOrder P₁ P₂ τ < 0`) occurs if and only if `τ` belongs to the
support of `reducedDen P₁ P₂`. -/
theorem ratioPoleOrder_neg_iff_mem_support_reducedDen [DecidableEq ι]
    {P₁ P₂ : ι →₀ ℕ} {τ : ι} :
    ratioPoleOrder P₁ P₂ τ < 0 ↔ τ ∈ (reducedDen P₁ P₂).support := by
  rw [reducedDen_def, mem_support_negPart_iff, ratioPoleOrder_eq_sub, Finsupp.coe_sub,
    Pi.sub_apply, effectiveEmbed_apply, effectiveEmbed_apply]

/-- At a pole twist `0 < ratioPoleOrder P₁ P₂ τ`, `reducedDen` vanishes and `ratioPoleOrder`
equals `reducedNum P₁ P₂ τ`. -/
theorem ratioPoleOrder_eq_reducedNum_of_pos [DecidableEq ι]
    {P₁ P₂ : ι →₀ ℕ} {τ : ι} (hpos : 0 < ratioPoleOrder P₁ P₂ τ) :
    reducedDen P₁ P₂ τ = 0 ∧ ratioPoleOrder P₁ P₂ τ = (reducedNum P₁ P₂ τ : ℤ) := by
  have hmem := ratioPoleOrder_pos_iff_mem_support_reducedNum.mp hpos
  have hden : reducedDen P₁ P₂ τ = 0 :=
    Finsupp.notMem_support_iff.mp
      (Finset.disjoint_left.mp (disjoint_support_reducedNum_reducedDen P₁ P₂) hmem)
  refine ⟨hden, ?_⟩
  rw [← ratioPoleOrder_reduced, ratioPoleOrder_eq_sub, hden, Nat.cast_zero, sub_zero]

/-- At a zero twist `ratioPoleOrder P₁ P₂ τ < 0`, `reducedNum` vanishes and `ratioPoleOrder`
equals `- (reducedDen P₁ P₂ τ : ℤ)`. -/
theorem ratioPoleOrder_eq_neg_reducedDen_of_neg [DecidableEq ι]
    {P₁ P₂ : ι →₀ ℕ} {τ : ι} (hneg : ratioPoleOrder P₁ P₂ τ < 0) :
    reducedNum P₁ P₂ τ = 0 ∧ ratioPoleOrder P₁ P₂ τ = -(reducedDen P₁ P₂ τ : ℤ) := by
  have hmem := ratioPoleOrder_neg_iff_mem_support_reducedDen.mp hneg
  have hnum : reducedNum P₁ P₂ τ = 0 :=
    Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp (disjoint_support_reducedNum_reducedDen P₁ P₂) hmem)
  refine ⟨hnum, ?_⟩
  rw [← ratioPoleOrder_reduced, ratioPoleOrder_eq_sub, hnum, Nat.cast_zero, zero_sub]

/-- **Complete Pole Cancellation Criterion**: the Rankin–Selberg ratio has zero net pole order at
`s = 1` against every cuspidal twist `τ : ι` if and only if `P₁ = P₂`. -/
theorem forall_ratioPoleOrder_eq_zero_iff [DecidableEq ι] {P₁ P₂ : ι →₀ ℕ} :
    (∀ τ : ι, ratioPoleOrder P₁ P₂ τ = 0) ↔ P₁ = P₂ := by
  refine ⟨fun hall ↦ ?_, fun h τ ↦ h ▸ ratioPoleOrder_self P₁ τ⟩
  ext τ
  have hτ := hall τ
  rw [ratioPoleOrder_eq_sub, sub_eq_zero] at hτ
  exact Nat.cast_injective hτ

/-- `reducedDen P₁ P₂ = 0` holds if and only if `P₂ ≤ P₁` in the isobaric order on `ι →₀ ℕ`. -/
theorem reducedDen_eq_zero_iff_le {P₁ P₂ : ι →₀ ℕ} :
    reducedDen P₁ P₂ = 0 ↔ P₂ ≤ P₁ := by
  rw [reducedDen_def, ← isEffectiveVirtual_iff_negPart_eq_zero, isEffectiveVirtual_iff_nonneg,
    sub_nonneg, effectiveEmbed_le_effectiveEmbed_iff]

/-- **Jacquet–Shalika Isobaric Divisibility Criterion**: `ratioPoleOrder P₁ P₂ τ ≥ 0` holds across
all cuspidal twists `τ : ι` if and only if `P₂ ≤ P₁`. -/
theorem forall_ratioPoleOrder_nonneg_iff [DecidableEq ι] {P₁ P₂ : ι →₀ ℕ} :
    (∀ τ : ι, 0 ≤ ratioPoleOrder P₁ P₂ τ) ↔ P₂ ≤ P₁ := by
  refine ⟨fun hall τ ↦ ?_, fun hle τ ↦ ?_⟩
  · have hτ := hall τ
    rwa [ratioPoleOrder_eq_sub, sub_nonneg, Nat.cast_le] at hτ
  · rw [ratioPoleOrder_eq_sub, sub_nonneg, Nat.cast_le]
    exact hle τ

/-- Additive factorability form of Jacquet–Shalika divisibility: `ratioPoleOrder P₁ P₂ τ ≥ 0` for
all `τ : ι` holds if and only if `P₁ = P₂ + Δ` for some effective isobaric sum `Δ : ι →₀ ℕ`. -/
theorem forall_ratioPoleOrder_nonneg_iff_exists_add [DecidableEq ι] {P₁ P₂ : ι →₀ ℕ} :
    (∀ τ : ι, 0 ≤ ratioPoleOrder P₁ P₂ τ) ↔ ∃ Δ : ι →₀ ℕ, P₁ = P₂ + Δ := by
  rw [forall_ratioPoleOrder_nonneg_iff]
  refine ⟨fun hle ↦ ⟨reducedNum P₁ P₂, ?_⟩, ?_⟩
  · have hc : commonPart P₁ P₂ = P₂ := commonPart_eq_right_iff.mpr hle
    have heq := eq_commonPart_add_reducedNum P₁ P₂
    rwa [hc] at heq
  · rintro ⟨Δ, rfl⟩ τ
    exact Nat.le_add_right (P₂ τ) (Δ τ)

end EulerianRatioCancellation

/-! ### Character-twist group action, isometric invariance, and twist-fixed classes -/

section CharacterTwistAction
variable {G ι : Type*} [Group G] [MulAction G ι]

/-- Lift of the character-twist action `g : G` on cuspidal classes `ι` to effective isobaric sums
`ι →₀ ℕ` via `Finsupp.embDomain (MulAction.toPerm g).toEmbedding`. -/
def twistEffective (g : G) (P : ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.embDomain (MulAction.toPerm g).toEmbedding P
/-- Lift of the character-twist action `g : G` on cuspidal classes `ι` to virtual isobaric classes
`ι →₀ ℤ` via `Finsupp.embDomain (MulAction.toPerm g).toEmbedding`. -/
def twistVirtual (g : G) (X : ι →₀ ℤ) : ι →₀ ℤ :=
  Finsupp.embDomain (MulAction.toPerm g).toEmbedding X

private theorem twistEffective_apply_inv (g : G) (P : ι →₀ ℕ) (π : ι) :
    twistEffective g P π = P (g⁻¹ • π) := by
  simpa [twistEffective] using
    Finsupp.embDomain_apply_self (MulAction.toPerm g).toEmbedding P (g⁻¹ • π)
private theorem twistVirtual_apply_inv (g : G) (X : ι →₀ ℤ) (π : ι) :
    twistVirtual g X π = X (g⁻¹ • π) := by
  simpa [twistVirtual] using
    Finsupp.embDomain_apply_self (MulAction.toPerm g).toEmbedding X (g⁻¹ • π)

/-- Distributive left `G`-action on effective isobaric sums `ι →₀ ℕ` induced by `twistEffective`. -/
scoped instance instDistribMulActionEffective : DistribMulAction G (ι →₀ ℕ) where
  smul := twistEffective
  one_smul P := by
    ext π
    change twistEffective 1 P π = P π
    rw [twistEffective_apply_inv, inv_one, one_smul]
  mul_smul g h P := by
    ext π
    change twistEffective (g * h) P π = twistEffective g (twistEffective h P) π
    rw [twistEffective_apply_inv, twistEffective_apply_inv, twistEffective_apply_inv,
      mul_inv_rev, mul_smul]
  smul_zero _ := Finsupp.embDomain_zero _
  smul_add _ P₁ P₂ := Finsupp.embDomain_add _ P₁ P₂

/-- Distributive left `G`-action on virtual isobaric classes `ι →₀ ℤ` induced by `twistVirtual`. -/
scoped instance instDistribMulActionVirtual : DistribMulAction G (ι →₀ ℤ) where
  smul := twistVirtual
  one_smul X := by
    ext π
    change twistVirtual 1 X π = X π
    rw [twistVirtual_apply_inv, inv_one, one_smul]
  mul_smul g h X := by
    ext π
    change twistVirtual (g * h) X π = twistVirtual g (twistVirtual h X) π
    rw [twistVirtual_apply_inv, twistVirtual_apply_inv, twistVirtual_apply_inv,
      mul_inv_rev, mul_smul]
  smul_zero _ := Finsupp.embDomain_zero _
  smul_add _ X₁ X₂ := Finsupp.embDomain_add _ X₁ X₂

/-- Bundled additive automorphism `(ι →₀ ℤ) ≃+ (ι →₀ ℤ)` attached to a character twist `g : G`. -/
def twistVirtualAddEquiv (g : G) : (ι →₀ ℤ) ≃+ (ι →₀ ℤ) :=
  DistribMulAction.toAddEquiv (ι →₀ ℤ) g
@[scoped simp] theorem twistVirtualAddEquiv_apply (g : G) (X : ι →₀ ℤ) :
    twistVirtualAddEquiv g X = g • X := rfl

/-- Coordinate evaluation `(g • P) π = P (g⁻¹ • π)` on effective isobaric sums. -/
theorem smul_effective_apply (g : G) (P : ι →₀ ℕ) (π : ι) :
    (g • P) π = P (g⁻¹ • π) := twistEffective_apply_inv g P π
/-- Twisted coordinate identity `(g • P) (g • π) = P π` on effective isobaric sums. -/
@[scoped simp] theorem smul_effective_apply_smul (g : G) (P : ι →₀ ℕ) (π : ι) :
    (g • P) (g • π) = P π := by
  rw [smul_effective_apply, inv_smul_smul]
/-- Coordinate evaluation `(g • X) π = X (g⁻¹ • π)` on virtual isobaric classes. -/
theorem smul_virtual_apply (g : G) (X : ι →₀ ℤ) (π : ι) :
    (g • X) π = X (g⁻¹ • π) := twistVirtual_apply_inv g X π
/-- Twisted coordinate identity `(g • X) (g • π) = X π` on virtual isobaric classes. -/
@[scoped simp] theorem smul_virtual_apply_smul (g : G) (X : ι →₀ ℤ) (π : ι) :
    (g • X) (g • π) = X π := by
  rw [smul_virtual_apply, inv_smul_smul]
@[scoped simp] theorem smul_effective_single (g : G) (π : ι) (m : ℕ) :
    g • Finsupp.single π m = Finsupp.single (g • π) m :=
  Finsupp.embDomain_single (MulAction.toPerm g).toEmbedding π m
@[scoped simp] theorem smul_virtual_single (g : G) (π : ι) (a : ℤ) :
    g • Finsupp.single π a = Finsupp.single (g • π) a :=
  Finsupp.embDomain_single (MulAction.toPerm g).toEmbedding π a
/-- Support transport `(g • X).support = X.support.map (MulAction.toPerm g).toEmbedding`. -/
theorem support_smul_virtual (g : G) (X : ι →₀ ℤ) :
    (g • X).support = X.support.map (MulAction.toPerm g).toEmbedding :=
  Finsupp.support_embDomain _ _
/-- Twisting commutes with subtraction on `ι →₀ ℤ`. -/
theorem smul_virtual_sub (g : G) (X Y : ι →₀ ℤ) : g • (X - Y) = g • X - g • Y := smul_sub g X Y

/-- **Twist Equivariance of `effectiveEmbed`**: `effectiveEmbed (g • P) = g • effectiveEmbed P`. -/
theorem effectiveEmbed_smul (g : G) (P : ι →₀ ℕ) :
    effectiveEmbed (g • P) = g • effectiveEmbed P := by
  ext π
  rw [effectiveEmbed_apply, smul_effective_apply, smul_virtual_apply, effectiveEmbed_apply]
/-- **Twist Equivariance of `posPart`**: `posPart (g • X) = g • posPart X`. -/
theorem posPart_smul (g : G) (X : ι →₀ ℤ) : posPart (g • X) = g • posPart X := by
  apply effectiveEmbed_injective
  ext π
  rw [effectiveEmbed_posPart_apply, effectiveEmbed_smul, smul_virtual_apply, smul_virtual_apply,
    effectiveEmbed_posPart_apply]
/-- **Twist Equivariance of `negPart`**: `negPart (g • X) = g • negPart X`. -/
theorem negPart_smul (g : G) (X : ι →₀ ℤ) : negPart (g • X) = g • negPart X := by
  apply effectiveEmbed_injective
  ext π
  rw [effectiveEmbed_negPart_apply, effectiveEmbed_smul, smul_virtual_apply, smul_virtual_apply,
    effectiveEmbed_negPart_apply]
/-- Twist equivariance of `commonPart`. -/
theorem commonPart_smul (g : G) (P₁ P₂ : ι →₀ ℕ) :
    commonPart (g • P₁) (g • P₂) = g • commonPart P₁ P₂ := by
  ext π
  rw [commonPart_apply, smul_effective_apply, smul_effective_apply, smul_effective_apply,
    commonPart_apply]
/-- Twist equivariance of `reducedNum`. -/
theorem reducedNum_smul (g : G) (P₁ P₂ : ι →₀ ℕ) :
    reducedNum (g • P₁) (g • P₂) = g • reducedNum P₁ P₂ := by
  rw [reducedNum_def, effectiveEmbed_smul, effectiveEmbed_smul, ← smul_virtual_sub, posPart_smul,
    ← reducedNum_def]
/-- Twist equivariance of `reducedDen`. -/
theorem reducedDen_smul (g : G) (P₁ P₂ : ι →₀ ℕ) :
    reducedDen (g • P₁) (g • P₂) = g • reducedDen P₁ P₂ := by
  rw [reducedDen_def, effectiveEmbed_smul, effectiveEmbed_smul, ← smul_virtual_sub, negPart_smul,
    ← reducedDen_def]

/-- **Isometric Twist Invariance of `virtualRankinPairing`**:
`virtualRankinPairing (g • X) (g • Y) = virtualRankinPairing X Y`. -/
theorem virtualRankinPairing_smul [DecidableEq ι] (g : G) (X Y : ι →₀ ℤ) :
    virtualRankinPairing (g • X) (g • Y) = virtualRankinPairing X Y := by
  rw [virtualRankinPairing_eq_sum_support_left, virtualRankinPairing_eq_sum_support_left,
    support_smul_virtual, Finset.sum_map]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change (g • X) (g • σ) * (g • Y) (g • σ) = X σ * Y σ
  rw [smul_virtual_apply_smul, smul_virtual_apply_smul]
/-- Contragredient adjointness on the left:
`virtualRankinPairing (g • X) Y = virtualRankinPairing X (g⁻¹ • Y)`. -/
theorem virtualRankinPairing_smul_left [DecidableEq ι] (g : G) (X Y : ι →₀ ℤ) :
    virtualRankinPairing (g • X) Y = virtualRankinPairing X (g⁻¹ • Y) := by
  conv_lhs => rw [← smul_inv_smul g Y]
  exact virtualRankinPairing_smul g X (g⁻¹ • Y)
/-- Simultaneous twisting of `(P₁, P₂, τ)` preserves `ratioPoleOrder`. -/
theorem ratioPoleOrder_smul [DecidableEq ι] (g : G) (P₁ P₂ : ι →₀ ℕ) (τ : ι) :
    ratioPoleOrder (g • P₁) (g • P₂) (g • τ) = ratioPoleOrder P₁ P₂ τ := by
  rw [ratioPoleOrder_def, ratioPoleOrder_def, effectiveEmbed_smul, effectiveEmbed_smul,
    ← smul_virtual_sub, ← smul_virtual_single, virtualRankinPairing_smul]

/-- Pointwise orbit characterization of `g`-twist-fixed effective sums `g • P = P`. -/
theorem smul_effective_eq_self_iff {g : G} {P : ι →₀ ℕ} :
    g • P = P ↔ ∀ π : ι, P (g • π) = P π := by
  refine ⟨fun h π ↦ ?_, fun h ↦ ?_⟩
  · have hπ : (g • P) (g • π) = P (g • π) := congr($h (g • π))
    rw [smul_effective_apply_smul] at hπ
    exact hπ.symm
  · ext π
    rw [smul_effective_apply]
    have h1 := h (g⁻¹ • π)
    rw [smul_inv_smul] at h1
    exact h1.symm

/-- **Characterization of Twist-Fixed Virtual Classes**: `g • X = X` holds if and only if
`X` has constant multiplicity along `π ↦ g • π` for all `π : ι`. -/
theorem smul_virtual_eq_self_iff {g : G} {X : ι →₀ ℤ} :
    g • X = X ↔ ∀ π : ι, X (g • π) = X π := by
  refine ⟨fun h π ↦ ?_, fun h ↦ ?_⟩
  · have hπ : (g • X) (g • π) = X (g • π) := congr($h (g • π))
    rw [smul_virtual_apply_smul] at hπ
    exact hπ.symm
  · ext π
    rw [smul_virtual_apply]
    have h1 := h (g⁻¹ • π)
    rw [smul_inv_smul] at h1
    exact h1.symm

/-- Jordan–Hahn invariance characterization: `g • X = X` holds if and only if both
`g • posPart X = posPart X` and `g • negPart X = negPart X`. -/
theorem smul_virtual_eq_self_iff_posPart_and_negPart {g : G} {X : ι →₀ ℤ} :
    g • X = X ↔ g • posPart X = posPart X ∧ g • negPart X = negPart X := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [← posPart_smul, h]
  · rw [← negPart_smul, h]
  · rintro ⟨hpos, hneg⟩
    conv_lhs => rw [eq_effectiveEmbed_posPart_sub_negPart X]
    rw [smul_virtual_sub, ← effectiveEmbed_smul, ← effectiveEmbed_smul, hpos, hneg,
      ← eq_effectiveEmbed_posPart_sub_negPart]

/-- Group-wide twist invariance `∀ g : G, g • X = X` holds if and only if `X` is constant along
every `G`-orbit. -/
theorem forall_smul_virtual_eq_self_iff_orbit_const {X : ι →₀ ℤ} :
    (∀ g : G, g • X = X) ↔ ∀ (g : G) (π : ι), X (g • π) = X π :=
  forall_congr' fun _ ↦ smul_virtual_eq_self_iff

/-- **Infinite-Orbit Vanishing Theorem**: if `X : ι →₀ ℤ` is fixed by all `g : G` and the orbit
`MulAction.orbit G π₀` is infinite, then `X π₀ = 0`. -/
theorem apply_eq_zero_of_forall_smul_eq_self_of_infinite_orbit {X : ι →₀ ℤ} {π₀ : ι}
    (hfix : ∀ g : G, g • X = X) (horb : (MulAction.orbit G π₀).Infinite) :
    X π₀ = 0 := by
  by_contra hne
  have hsub : MulAction.orbit G π₀ ⊆ (X.support : Set ι) := by
    rintro _ ⟨g, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff,
      forall_smul_virtual_eq_self_iff_orbit_const.mp hfix g π₀]
    exact hne
  exact horb (X.support.finite_toSet.subset hsub)

/-- If every `G`-orbit on `ι` is infinite, then `0` is the unique `G`-fixed virtual isobaric class
in `ι →₀ ℤ`. -/
theorem eq_zero_of_forall_smul_eq_self_of_forall_infinite_orbit {X : ι →₀ ℤ}
    (hfix : ∀ g : G, g • X = X) (horb : ∀ π : ι, (MulAction.orbit G π).Infinite) : X = 0 := by
  ext π
  exact apply_eq_zero_of_forall_smul_eq_self_of_infinite_orbit hfix (horb π)

end CharacterTwistAction

/-! ### Unconditional ground realizations and sharpness witnesses -/

section ConcreteModelsAndSharpness

/-- Discrete $\mathbb{Z}$-graded cuspidal index modeling central-character Tate shifts
$\pi \mapsto \pi \otimes |\det|^k$ ($k \in \mathbb{Z}$). -/
structure GradedCuspidal where
  /-- Integer Tate-shift grade of the cuspidal class. -/
  grade : ℤ
  deriving DecidableEq

/-- Left translation action of `Multiplicative ℤ` on `GradedCuspidal`. -/
scoped instance instMulActionGradedCuspidal :
    MulAction (Multiplicative ℤ) GradedCuspidal where
  smul g π := ⟨Multiplicative.toAdd g + π.grade⟩
  one_smul π := by
    cases π
    change GradedCuspidal.mk (0 + _) = _
    rw [zero_add]
  mul_smul g h π := by
    cases π
    change GradedCuspidal.mk ((Multiplicative.toAdd g + Multiplicative.toAdd h) + _) =
      GradedCuspidal.mk (Multiplicative.toAdd g + (Multiplicative.toAdd h + _))
    rw [add_assoc]

/-- Every `Multiplicative ℤ`-orbit on `GradedCuspidal` is infinite. -/
theorem infinite_orbit_gradedCuspidal (π : GradedCuspidal) :
    (MulAction.orbit (Multiplicative ℤ) π).Infinite := by
  let f : ℤ → GradedCuspidal := fun k ↦ Multiplicative.ofAdd k • π
  have hinj : Function.Injective f := by
    intro k₁ k₂ hEq
    have hg : k₁ + π.grade = k₂ + π.grade := congr_arg GradedCuspidal.grade hEq
    omega
  have hrange : Set.range f ⊆ MulAction.orbit (Multiplicative ℤ) π := by
    rintro _ ⟨k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, rfl⟩
  exact (Set.infinite_range_of_injective hinj).mono hrange

/-- Concrete virtual dipole `[⟨0⟩] - [⟨1⟩]` on `GradedCuspidal`. -/
def gradedDipole : GradedCuspidal →₀ ℤ := Finsupp.single ⟨0⟩ 1 - Finsupp.single ⟨1⟩ 1
/-- Definitional unfolding of `gradedDipole`. -/
theorem gradedDipole_def : gradedDipole = Finsupp.single ⟨0⟩ 1 - Finsupp.single ⟨1⟩ 1 := rfl

/-- Exact Jordan–Hahn parts and Rankin–Selberg self-pairing `2` of `gradedDipole`. -/
theorem gradedDipole_parts_and_self_pairing :
    posPart gradedDipole = Finsupp.single ⟨0⟩ 1 ∧
      negPart gradedDipole = Finsupp.single ⟨1⟩ 1 ∧
      virtualRankinPairing gradedDipole gradedDipole = 2 := by
  have hne : (⟨0⟩ : GradedCuspidal) ≠ ⟨1⟩ := by decide
  have hdisj :
      Disjoint (Finsupp.single (⟨0⟩ : GradedCuspidal) (1 : ℕ)).support
        (Finsupp.single (⟨1⟩ : GradedCuspidal) (1 : ℕ)).support := by
    rw [Finset.disjoint_left]
    intro π h₀ h₁
    have hπ₀ : π = ⟨0⟩ := Finset.mem_singleton.mp (Finsupp.support_single_subset h₀)
    have hπ₁ : π = ⟨1⟩ := Finset.mem_singleton.mp (Finsupp.support_single_subset h₁)
    exact hne (hπ₀.symm.trans hπ₁)
  have hsub :
      gradedDipole =
        effectiveEmbed (Finsupp.single ⟨0⟩ 1) - effectiveEmbed (Finsupp.single ⟨1⟩ 1) := by
    simp [gradedDipole_def]
  obtain ⟨hpos, hneg⟩ := eq_posPart_and_eq_negPart_of_disjoint hsub hdisj
  refine ⟨hpos.symm, hneg.symm, ?_⟩
  rw [gradedDipole_def, virtualRankinPairing_sub_self, virtualRankinPairing_single_single,
    virtualRankinPairing_single_single, virtualRankinPairing_single_single]
  simp [hne]

/-- Zero is the unique `Multiplicative ℤ`-twist-invariant virtual class on `GradedCuspidal`. -/
theorem eq_zero_of_twist_fixed_gradedCuspidal {X : GradedCuspidal →₀ ℤ}
    (hfix : ∀ g : Multiplicative ℤ, g • X = X) : X = 0 :=
  eq_zero_of_forall_smul_eq_self_of_forall_infinite_orbit hfix infinite_orbit_gradedCuspidal

/-- Finite cuspidal orbit index over `ZMod 4` modeling cyclic character twists of order `4`. -/
structure ModFourCuspidal where
  /-- Residue class modulo `4` indexing the character-twist coset. -/
  cls : ZMod 4
  deriving DecidableEq

/-- Left character-twist action of `Multiplicative (ZMod 4)` on `ModFourCuspidal`. -/
scoped instance instMulActionModFourCuspidal :
    MulAction (Multiplicative (ZMod 4)) ModFourCuspidal where
  smul χ π := ⟨Multiplicative.toAdd χ + π.cls⟩
  one_smul π := by
    cases π
    change ModFourCuspidal.mk (0 + _) = _
    rw [zero_add]
  mul_smul χ₁ χ₂ π := by
    cases π
    change ModFourCuspidal.mk ((Multiplicative.toAdd χ₁ + Multiplicative.toAdd χ₂) + _) =
      ModFourCuspidal.mk (Multiplicative.toAdd χ₁ + (Multiplicative.toAdd χ₂ + _))
    rw [add_assoc]

/-- Even-coset effective rank-`2` isobaric sum `[⟨0⟩] + [⟨2⟩]` on `ModFourCuspidal`. -/
def modFourQuadPair : ModFourCuspidal →₀ ℕ := Finsupp.single ⟨0⟩ 1 + Finsupp.single ⟨2⟩ 1
/-- Odd-coset effective rank-`2` isobaric sum `[⟨1⟩] + [⟨3⟩]` on `ModFourCuspidal`. -/
def modFourOddPair : ModFourCuspidal →₀ ℕ := Finsupp.single ⟨1⟩ 1 + Finsupp.single ⟨3⟩ 1
/-- Full character-orbit effective isobaric sum `∑ a : ZMod 4, [⟨a⟩]` on `ModFourCuspidal`. -/
def modFourFullOrbit : ModFourCuspidal →₀ ℕ :=
  Finsupp.single ⟨0⟩ 1 + Finsupp.single ⟨1⟩ 1 + Finsupp.single ⟨2⟩ 1 + Finsupp.single ⟨3⟩ 1

/-- Twisting `modFourQuadPair` by the order-`2` character `2 : ZMod 4` fixes `modFourQuadPair`. -/
theorem smul_quad_modFourQuadPair :
    Multiplicative.ofAdd (2 : ZMod 4) • modFourQuadPair = modFourQuadPair := by
  rw [modFourQuadPair, smul_add, smul_effective_single, smul_effective_single]
  have h₀ : Multiplicative.ofAdd (2 : ZMod 4) • (⟨0⟩ : ModFourCuspidal) = ⟨2⟩ := by decide
  have h₂ : Multiplicative.ofAdd (2 : ZMod 4) • (⟨2⟩ : ModFourCuspidal) = ⟨0⟩ := by decide
  rw [h₀, h₂, add_comm]

/-- Twisting `modFourQuadPair` by generator `1 : ZMod 4` yields the orthogonal coset sum
`modFourOddPair`. -/
theorem smul_gen_modFourQuadPair_and_orthogonality :
    Multiplicative.ofAdd (1 : ZMod 4) • modFourQuadPair = modFourOddPair ∧
      virtualRankinPairing
        (effectiveEmbed modFourQuadPair) (effectiveEmbed modFourOddPair) = 0 := by
  have hsmul : Multiplicative.ofAdd (1 : ZMod 4) • modFourQuadPair = modFourOddPair := by
    rw [modFourQuadPair, modFourOddPair, smul_add, smul_effective_single, smul_effective_single]
    have h₀ : Multiplicative.ofAdd (1 : ZMod 4) • (⟨0⟩ : ModFourCuspidal) = ⟨1⟩ := by decide
    have h₂ : Multiplicative.ofAdd (1 : ZMod 4) • (⟨2⟩ : ModFourCuspidal) = ⟨3⟩ := by decide
    rw [h₀, h₂]
  refine ⟨hsmul, ?_⟩
  rw [modFourQuadPair, modFourOddPair, map_add, map_add, effectiveEmbed_single,
    effectiveEmbed_single, effectiveEmbed_single, effectiveEmbed_single,
    virtualRankinPairing_add_left, virtualRankinPairing_add_right, virtualRankinPairing_add_right]
  simp only [Nat.cast_one, virtualRankinPairing_single_single]
  decide

/-- The full orbit sum `modFourFullOrbit` is invariant under every `ZMod 4` character twist and
has Rankin–Selberg self-pairing equal to `4`. -/
theorem smul_modFourFullOrbit (χ : Multiplicative (ZMod 4)) :
    χ • modFourFullOrbit = modFourFullOrbit ∧
      virtualRankinPairing
        (effectiveEmbed modFourFullOrbit) (effectiveEmbed modFourFullOrbit) = 4 := by
  have hall_one : ∀ π : ModFourCuspidal, modFourFullOrbit π = 1 := by
    rintro ⟨a⟩
    fin_cases a
    · simp only [modFourFullOrbit, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      decide
    · simp only [modFourFullOrbit, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      decide
    · simp only [modFourFullOrbit, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      decide
    · simp only [modFourFullOrbit, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      decide
  refine ⟨?_, ?_⟩
  · rw [smul_effective_eq_self_iff]
    intro π
    rw [hall_one, hall_one]
  · rw [modFourFullOrbit, map_add, map_add, map_add]
    simp only [effectiveEmbed_single, Nat.cast_one, virtualRankinPairing_add_left,
      virtualRankinPairing_add_right, virtualRankinPairing_single_single]
    decide

/-- **Explicit Eulerian Ratio Cancellation**: for any distinct cuspidal classes `π₁ ≠ π₂` in `ι`,
the ratio of `P₁ = 2[π₁] + [π₂]` over `P₂ = [π₁] + 3[π₂]` has pre-cancellation pairing `5`,
cancels `commonPart P₁ P₂ = [π₁] + [π₂]` to `reducedNum = [π₁]` and `reducedDen = 2[π₂]`, and
achieves post-cancellation pairing `0`. -/
theorem explicit_ratio_cancellation_two_one_one_three {ι : Type*} [DecidableEq ι]
    {π₁ π₂ : ι} (hne : π₁ ≠ π₂) :
    let P₁ : ι →₀ ℕ := Finsupp.single π₁ 2 + Finsupp.single π₂ 1
    let P₂ : ι →₀ ℕ := Finsupp.single π₁ 1 + Finsupp.single π₂ 3
    virtualRankinPairing (effectiveEmbed P₁) (effectiveEmbed P₂) = 5 ∧
      commonPart P₁ P₂ = Finsupp.single π₁ 1 + Finsupp.single π₂ 1 ∧
      reducedNum P₁ P₂ = Finsupp.single π₁ 1 ∧
      reducedDen P₁ P₂ = Finsupp.single π₂ 2 ∧
      virtualRankinPairing
        (effectiveEmbed (reducedNum P₁ P₂)) (effectiveEmbed (reducedDen P₁ P₂)) = 0 := by
  intro P₁ P₂
  have hpair : virtualRankinPairing (effectiveEmbed P₁) (effectiveEmbed P₂) = 5 := by
    simp only [P₁, P₂, map_add, effectiveEmbed_single, virtualRankinPairing_add_left,
      virtualRankinPairing_add_right, virtualRankinPairing_single_single, hne, hne.symm,
      ↓reduceIte]
    norm_num
  have hC : P₁ = (Finsupp.single π₁ 1 + Finsupp.single π₂ 1) + Finsupp.single π₁ 1 := by
    dsimp only [P₁]
    rw [add_right_comm, ← Finsupp.single_add]
  have hD : P₂ = (Finsupp.single π₁ 1 + Finsupp.single π₂ 1) + Finsupp.single π₂ 2 := by
    dsimp only [P₂]
    rw [add_assoc, ← Finsupp.single_add]
  have hdisj :
      Disjoint (Finsupp.single π₁ (1 : ℕ)).support (Finsupp.single π₂ (2 : ℕ)).support := by
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    have hτ₁ : τ = π₁ := Finset.mem_singleton.mp (Finsupp.support_single_subset h₁)
    have hτ₂ : τ = π₂ := Finset.mem_singleton.mp (Finsupp.support_single_subset h₂)
    exact hne (hτ₁.symm.trans hτ₂)
  obtain ⟨hcom, hnum, hden⟩ := unique_commonPart_reducedNum_reducedDen hC hD hdisj
  exact ⟨hpair, hcom.symm, hnum.symm, hden.symm, virtualRankinPairing_reducedNum_reducedDen P₁ P₂⟩

/-- Unconditional ground instantiation on `ℕ` (`π₁ = 0`, `π₂ = 1`) of the `(2π₁ ⊞ π₂) / (π₁ ⊞ 3π₂)`
cancellation identity. -/
theorem explicit_ratio_cancellation_nat_zero_one :
    let P₁ : ℕ →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
    let P₂ : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 3
    commonPart P₁ P₂ = Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      reducedNum P₁ P₂ = Finsupp.single 0 1 ∧
      reducedDen P₁ P₂ = Finsupp.single 1 2 ∧
      ratioPoleOrder P₁ P₂ 0 = 1 ∧
      ratioPoleOrder P₁ P₂ 1 = -2 := by
  have h := explicit_ratio_cancellation_two_one_one_three (π₁ := (0 : ℕ)) (π₂ := 1) (by decide)
  dsimp only at h ⊢
  refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
  · simp
  · simp

/-- **Sharpness of Effectivity in Virtual Orthogonality**: for any distinct `π₁ ≠ π₂`, the virtual
classes `X = [π₁] + [π₂]` and `Y = [π₁] - [π₂]` satisfy `virtualRankinPairing X Y = 0` yet share
the identical nonempty two-element support `{π₁, π₂}`. -/
theorem virtual_orthogonal_same_support_of_ne {ι : Type*} [DecidableEq ι]
    {π₁ π₂ : ι} (hne : π₁ ≠ π₂) :
    let X : ι →₀ ℤ := Finsupp.single π₁ 1 + Finsupp.single π₂ 1
    let Y : ι →₀ ℤ := Finsupp.single π₁ 1 - Finsupp.single π₂ 1
    virtualRankinPairing X Y = 0 ∧
      X.support = {π₁, π₂} ∧
      Y.support = {π₁, π₂} ∧
      ¬ Disjoint X.support Y.support := by
  intro X Y
  have horth : virtualRankinPairing X Y = 0 := by
    simp only [X, Y, virtualRankinPairing_add_left, virtualRankinPairing_sub_right,
      virtualRankinPairing_single_single, hne, hne.symm, ↓reduceIte]
    norm_num
  have hsuppX : X.support = {π₁, π₂} :=
    Finsupp.support_single_add_single hne one_ne_zero one_ne_zero
  have hsuppY : Y.support = {π₁, π₂} := by
    have hYeq : Y = Finsupp.single π₁ 1 + Finsupp.single π₂ (-1) := by
      change Finsupp.single π₁ 1 - Finsupp.single π₂ 1 =
        Finsupp.single π₁ 1 + Finsupp.single π₂ (-1)
      rw [sub_eq_add_neg, ← Finsupp.single_neg]
    rw [hYeq]
    exact Finsupp.support_single_add_single hne one_ne_zero (by decide)
  have hndisj : ¬ Disjoint X.support Y.support := by
    rw [hsuppX, hsuppY, Finset.disjoint_self_iff_empty]
    exact Finset.insert_ne_empty π₁ {π₂}
  exact ⟨horth, hsuppX, hsuppY, hndisj⟩

/-- Closed unconditional sharpness counterexample proving that `virtualRankinPairing X Y = 0` does
not imply disjoint supports on virtual Grothendieck classes `ℕ →₀ ℤ` without effectivity. -/
theorem exists_virtual_orthogonal_same_nonempty_support :
    ∃ X Y : ℕ →₀ ℤ,
      X ≠ 0 ∧
        Y ≠ 0 ∧
        virtualRankinPairing X Y = 0 ∧
        X.support = Y.support ∧
        ¬ Disjoint X.support Y.support := by
  have h := virtual_orthogonal_same_support_of_ne (π₁ := (0 : ℕ)) (π₂ := 1) (by decide)
  dsimp only at h
  refine ⟨Finsupp.single 0 1 + Finsupp.single 1 1,
    Finsupp.single 0 1 - Finsupp.single 1 1, ?_, ?_, h.1, ?_, h.2.2.2⟩
  · rw [← Finsupp.support_nonempty_iff, h.2.1]
    exact ⟨0, by simp⟩
  · rw [← Finsupp.support_nonempty_iff, h.2.2.1]
    exact ⟨0, by simp⟩
  · rw [h.2.1, h.2.2.1]

end ConcreteModelsAndSharpness

end

end Automorphic.IsobaricGrothendieck
