module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.LogDiscrepancy
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.NegativityLemma
public import PaperLib.AlgebraicGeometry.Positivity.Volume

import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Birational Minimal Models, Common-Roof Uniqueness, and Iitaka Dimension

In higher-dimensional birational geometry (following Kollár–Mori and
Birkar–Cascini–Hacon–McKernan), two minimal models $Y_1$ and $Y_2$ of a log pair $(X, \Delta)$ may
differ by flops, yet pulling back their log canonical divisors to any common resolution
$p \colon W \to X$, $q_1 \colon W \to Y_1$, $q_2 \colon W \to Y_2$ yields the exact same
$\mathbb{R}$-divisor $q_1^*(K_{Y_1} + \Delta_{Y_1}) = q_2^*(K_{Y_2} + \Delta_{Y_2})$ on $W$,
forcing invariance of valuation log discrepancies, codimension-one isomorphism of $D$-negative
minimal models, and equality of contracted curve kernels. Complementing roof comparisons, the
asymptotic section volumes of powers of $a \in \mathrm{Pic}(X)$ define its Iitaka–Kodaira dimension
$\kappa_k(X, a) \in \{-\infty\} \cup \mathbb{N} \cup \{+\infty\}$.

## Main declarations

- `TauCeti.AlgebraicGeometry.IsRoofNonpos`, `TauCeti.AlgebraicGeometry.IsRoofNeg`,
  `TauCeti.AlgebraicGeometry.IsMinimalModelRoof`,
  `TauCeti.AlgebraicGeometry.IsNegMinimalModelRoof`.
- `TauCeti.AlgebraicGeometry.IsMinimalModelRoof.pullback_eq`,
  `TauCeti.AlgebraicGeometry.IsNegMinimalModelRoof.exceptional_eq`,
  `TauCeti.AlgebraicGeometry.IsMinimalModelRoof.logDiscrepancy_eq_and_le_and_lt_iff`,
  `TauCeti.AlgebraicGeometry.IsMinimalModelRoof.isLogCanonicalOn_pullbacks`,
  `TauCeti.AlgebraicGeometry.IsMinimalModelRoof.isKltOn_pullbacks`,
  `TauCeti.AlgebraicGeometry.IsMinimalModelRoof.ker_pair_eq`.
- `TauCeti.AlgebraicGeometry.LineBundleClass.iitakaPosDegrees`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.iitakaDimension`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.ennrealVolume_eq_zero_of_lt_of_ne_top`,
  `LineBundleClass.HasBoundedSectionGrowth.iitakaDimension_eq_iff_isBig`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.nonneg_iitakaDimension_iff`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.iitakaDimension_pow`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.iitakaDimension_le_of_mul_exists_ne_zero`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.iitakaDimension_projTwistingClass`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Filter MonoidalCategory Opposite TopologicalSpace
open PaperLib.AlgebraicGeometry.LineBundleClass
open scoped ENNReal NNReal Topology

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Part 1: Common-Roof Birational Contractions and Minimal Model Roofs -/

section RoofDefinitions

variable {ι R : Type*}

/-- Relative to subsets `Ep, Eq : Set ι` of exceptional prime divisors on a common birational roof
and pulled-back divisors `Dp, Dq : ι →₀ R`, `(Ep, Eq, Dp, Dq)` is *$D$-nonpositive on the roof* if
`Ep ⊆ Eq` (the birational map extracts no new prime divisors), `((Dp - Dq).support : Set ι) ⊆ Eq`
(strict transforms of non-contracted prime divisors agree), and `0 ≤ Dp - Dq`. -/
def IsRoofNonpos [AddGroup R] [LE R] (Ep Eq : Set ι) (Dp Dq : ι →₀ R) : Prop :=
  Ep ⊆ Eq ∧ ((Dp - Dq).support : Set ι) ⊆ Eq ∧ 0 ≤ Dp - Dq
/-- Definitional unfolding of `TauCeti.AlgebraicGeometry.IsRoofNonpos`. -/
theorem isRoofNonpos_def [AddGroup R] [LE R] (Ep Eq : Set ι) (Dp Dq : ι →₀ R) :
    IsRoofNonpos Ep Eq Dp Dq = (Ep ⊆ Eq ∧ ((Dp - Dq).support : Set ι) ⊆ Eq ∧ 0 ≤ Dp - Dq) := rfl

/-- Conjunctive characterization of `TauCeti.AlgebraicGeometry.IsRoofNonpos`. -/
@[grind =]
theorem isRoofNonpos_iff [AddGroup R] [LE R] {Ep Eq : Set ι} {Dp Dq : ι →₀ R} :
    IsRoofNonpos Ep Eq Dp Dq ↔ Ep ⊆ Eq ∧ ((Dp - Dq).support : Set ι) ⊆ Eq ∧ 0 ≤ Dp - Dq :=
  Iff.rfl

/-- Exceptional-locus inclusion `Ep ⊆ Eq` extracted from `IsRoofNonpos`. -/
theorem IsRoofNonpos.subset [AddGroup R] [LE R] {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsRoofNonpos Ep Eq Dp Dq) : Ep ⊆ Eq := h.1

/-- Support containment `((Dp - Dq).support : Set ι) ⊆ Eq` extracted from `IsRoofNonpos`. -/
theorem IsRoofNonpos.support_sub_subset [AddGroup R] [LE R] {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsRoofNonpos Ep Eq Dp Dq) : ((Dp - Dq).support : Set ι) ⊆ Eq := h.2.1

/-- Effectivity `0 ≤ Dp - Dq` extracted from `IsRoofNonpos`. -/
theorem IsRoofNonpos.sub_nonneg [AddGroup R] [LE R] {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsRoofNonpos Ep Eq Dp Dq) : 0 ≤ Dp - Dq := h.2.2

/-- Outside `Eq`, the pulled-back divisors `Dp` and `Dq` have identical coefficients. -/
theorem IsRoofNonpos.apply_eq_of_notMem [AddGroup R] [LE R] {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsRoofNonpos Ep Eq Dp Dq) {i : ι} (hi : i ∉ Eq) : Dp i = Dq i :=
  sub_eq_zero.mp (Finsupp.notMem_support_iff.mp fun hmem ↦ hi (h.support_sub_subset hmem))

/-- Pointwise dominance `Dq ≤ Dp` on `ι →₀ R` over an ordered additive commutative group. -/
theorem IsRoofNonpos.le [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {Ep Eq : Set ι} {Dp Dq : ι →₀ R} (h : IsRoofNonpos Ep Eq Dp Dq) : Dq ≤ Dp :=
  fun i ↦ _root_.sub_nonneg.mp (h.sub_nonneg i)

/-- Reflexivity of `IsRoofNonpos` for identical exceptional locus and pulled-back divisor. -/
theorem IsRoofNonpos.refl [AddGroup R] [Preorder R] (E : Set ι) (D : ι →₀ R) :
    IsRoofNonpos E E D D :=
  ⟨Set.Subset.rfl,
    by rw [sub_self, Finsupp.support_zero, Finset.coe_empty]; exact Set.empty_subset E,
    by rw [sub_self]⟩

/-- Transitivity of `IsRoofNonpos` along successive birational contractions on a common roof. -/
theorem IsRoofNonpos.trans [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {E₁ E₂ E₃ : Set ι} {D₁ D₂ D₃ : ι →₀ R}
    (h₁₂ : IsRoofNonpos E₁ E₂ D₁ D₂) (h₂₃ : IsRoofNonpos E₂ E₃ D₂ D₃) :
    IsRoofNonpos E₁ E₃ D₁ D₃ := by
  classical
  have hsplit : D₁ - D₃ = (D₁ - D₂) + (D₂ - D₃) := (sub_add_sub_cancel D₁ D₂ D₃).symm
  refine ⟨h₁₂.subset.trans h₂₃.subset, ?_, hsplit ▸ add_nonneg h₁₂.sub_nonneg h₂₃.sub_nonneg⟩
  rw [hsplit]
  refine Set.Subset.trans (mod_cast Finsupp.support_add) ?_
  rw [Finset.coe_union]
  exact Set.union_subset (h₁₂.support_sub_subset.trans h₂₃.subset) h₂₃.support_sub_subset

/-- `(Ep, Eq, Dp, Dq)` is *$D$-negative on the roof* if it is $D$-nonpositive on the roof and every
contracted prime divisor in `Eq \ Ep` lies in the support of `Dp - Dq`. -/
def IsRoofNeg [AddGroup R] [LE R] (Ep Eq : Set ι) (Dp Dq : ι →₀ R) : Prop :=
  IsRoofNonpos Ep Eq Dp Dq ∧ Eq \ Ep ⊆ ((Dp - Dq).support : Set ι)

/-- Definitional unfolding of `TauCeti.AlgebraicGeometry.IsRoofNeg`. -/
theorem isRoofNeg_def [AddGroup R] [LE R] (Ep Eq : Set ι) (Dp Dq : ι →₀ R) :
    IsRoofNeg Ep Eq Dp Dq =
      (IsRoofNonpos Ep Eq Dp Dq ∧ Eq \ Ep ⊆ ((Dp - Dq).support : Set ι)) := rfl

/-- Conjunctive characterization of `TauCeti.AlgebraicGeometry.IsRoofNeg`. -/
@[grind =]
theorem isRoofNeg_iff [AddGroup R] [LE R] {Ep Eq : Set ι} {Dp Dq : ι →₀ R} :
    IsRoofNeg Ep Eq Dp Dq ↔
      IsRoofNonpos Ep Eq Dp Dq ∧ Eq \ Ep ⊆ ((Dp - Dq).support : Set ι) := Iff.rfl

/-- Underlying `IsRoofNonpos` witness extracted from `IsRoofNeg`. -/
theorem IsRoofNeg.isRoofNonpos [AddGroup R] [LE R] {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsRoofNeg Ep Eq Dp Dq) : IsRoofNonpos Ep Eq Dp Dq := h.1

/-- Support inclusion `Eq \ Ep ⊆ ((Dp - Dq).support : Set ι)` extracted from `IsRoofNeg`. -/
theorem IsRoofNeg.diff_subset_support [AddGroup R] [LE R] {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsRoofNeg Ep Eq Dp Dq) : Eq \ Ep ⊆ ((Dp - Dq).support : Set ι) := h.2

/-- Over a partially ordered additive group, `IsRoofNeg Ep Eq Dp Dq` is equivalent to
`IsRoofNonpos Ep Eq Dp Dq` together with strict positivity `0 < (Dp - Dq) i` on `Eq \ Ep`. -/
theorem isRoofNeg_iff_forall_diff_pos [AddGroup R] [PartialOrder R]
    {Ep Eq : Set ι} {Dp Dq : ι →₀ R} :
    IsRoofNeg Ep Eq Dp Dq ↔
      IsRoofNonpos Ep Eq Dp Dq ∧ ∀ i ∈ Eq \ Ep, 0 < (Dp - Dq) i := by
  rw [isRoofNeg_iff]
  refine and_congr_right fun hnp ↦ ⟨fun hsub i hi ↦ ?_, fun hpos i hi ↦ ?_⟩
  · exact lt_of_le_of_ne (hnp.sub_nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp (hsub hi)))
  · exact Finsupp.mem_support_iff.mpr (hpos i hi).ne'

/-- Strict positivity `0 < (Dp - Dq) i` at every contracted prime divisor `i ∈ Eq \ Ep`. -/
theorem IsRoofNeg.sub_apply_pos [AddGroup R] [PartialOrder R] {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsRoofNeg Ep Eq Dp Dq) {i : ι} (hi : i ∈ Eq \ Ep) : 0 < (Dp - Dq) i :=
  (isRoofNeg_iff_forall_diff_pos.mp h).2 i hi

/-- Reflexivity of `IsRoofNeg` when no new prime divisors are contracted (`Eq = Ep`, `Dq = Dp`). -/
theorem IsRoofNeg.refl [AddGroup R] [Preorder R] (E : Set ι) (D : ι →₀ R) :
    IsRoofNeg E E D D :=
  ⟨IsRoofNonpos.refl E D, by rw [sdiff_self]; exact Set.empty_subset _⟩

/-- Transitivity of `IsRoofNeg` along successive $D$-negative birational contractions. -/
theorem IsRoofNeg.trans [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {E₁ E₂ E₃ : Set ι} {D₁ D₂ D₃ : ι →₀ R}
    (h₁₂ : IsRoofNeg E₁ E₂ D₁ D₂) (h₂₃ : IsRoofNeg E₂ E₃ D₂ D₃) :
    IsRoofNeg E₁ E₃ D₁ D₃ := by
  rw [isRoofNeg_iff_forall_diff_pos]
  refine ⟨h₁₂.isRoofNonpos.trans h₂₃.isRoofNonpos, fun i hi ↦ ?_⟩
  have hsplit : (D₁ - D₃) i = (D₁ - D₂) i + (D₂ - D₃) i := by
    change D₁ i - D₃ i = (D₁ i - D₂ i) + (D₂ i - D₃ i)
    exact (sub_add_sub_cancel (D₁ i) (D₂ i) (D₃ i)).symm
  rw [hsplit]
  by_cases hi₂ : i ∈ E₂
  · exact add_pos_of_pos_of_nonneg (h₁₂.sub_apply_pos ⟨hi₂, hi.2⟩) (h₂₃.isRoofNonpos.sub_nonneg i)
  · exact add_pos_of_nonneg_of_pos (h₁₂.isRoofNonpos.sub_nonneg i) (h₂₃.sub_apply_pos ⟨hi.1, hi₂⟩)

/-- Relative to an intersection matrix `A : Matrix ι ι R`, `(Ep, Eq, Dp, Dq)` is a *minimal model
roof* if `A` is off-diagonally nonnegative and negative definite on `Eq`, `(Ep, Eq, Dp, Dq)` is
$D$-nonpositive on the roof, `Dq` is `A`-nef (`0 ≤ ⟨Dq, e_i⟩_A` for all `i`), and `Dq` vanishes on
every `q`-exceptional standard basis element (`⟨Dq, e_i⟩_A = 0` for all `i ∈ Eq`, as enforced by
the projection formula). -/
def IsMinimalModelRoof [CommRing R] [PartialOrder R] (A : Matrix ι ι R) (Ep Eq : Set ι)
    (Dp Dq : ι →₀ R) : Prop :=
  A.IsOffDiagNonneg ∧ A.IsNegDefOn Eq ∧ IsRoofNonpos Ep Eq Dp Dq ∧
    (∀ i : ι, 0 ≤ A.finsuppBilin Dq (Finsupp.single i 1)) ∧
    ∀ i ∈ Eq, A.finsuppBilin Dq (Finsupp.single i 1) = 0

/-- Definitional unfolding of `TauCeti.AlgebraicGeometry.IsMinimalModelRoof`. -/
theorem isMinimalModelRoof_def [CommRing R] [PartialOrder R] (A : Matrix ι ι R) (Ep Eq : Set ι)
    (Dp Dq : ι →₀ R) :
    IsMinimalModelRoof A Ep Eq Dp Dq =
      (A.IsOffDiagNonneg ∧ A.IsNegDefOn Eq ∧ IsRoofNonpos Ep Eq Dp Dq ∧
        (∀ i : ι, 0 ≤ A.finsuppBilin Dq (Finsupp.single i 1)) ∧
        ∀ i ∈ Eq, A.finsuppBilin Dq (Finsupp.single i 1) = 0) := rfl

/-- Conjunctive characterization of `TauCeti.AlgebraicGeometry.IsMinimalModelRoof`. -/
@[grind =]
theorem isMinimalModelRoof_iff [CommRing R] [PartialOrder R] {A : Matrix ι ι R} {Ep Eq : Set ι}
    {Dp Dq : ι →₀ R} :
    IsMinimalModelRoof A Ep Eq Dp Dq ↔
      A.IsOffDiagNonneg ∧ A.IsNegDefOn Eq ∧ IsRoofNonpos Ep Eq Dp Dq ∧
        (∀ i : ι, 0 ≤ A.finsuppBilin Dq (Finsupp.single i 1)) ∧
        ∀ i ∈ Eq, A.finsuppBilin Dq (Finsupp.single i 1) = 0 := Iff.rfl

/-- Off-diagonal nonnegativity of `A` extracted from `IsMinimalModelRoof`. -/
theorem IsMinimalModelRoof.isOffDiagNonneg [CommRing R] [PartialOrder R] {A : Matrix ι ι R}
    {Ep Eq : Set ι} {Dp Dq : ι →₀ R} (h : IsMinimalModelRoof A Ep Eq Dp Dq) :
    A.IsOffDiagNonneg := h.1

/-- Relative negative definiteness of `A` on `Eq` extracted from `IsMinimalModelRoof`. -/
theorem IsMinimalModelRoof.isNegDefOn [CommRing R] [PartialOrder R] {A : Matrix ι ι R}
    {Ep Eq : Set ι} {Dp Dq : ι →₀ R} (h : IsMinimalModelRoof A Ep Eq Dp Dq) :
    A.IsNegDefOn Eq := h.2.1

/-- Underlying `IsRoofNonpos` witness extracted from `IsMinimalModelRoof`. -/
theorem IsMinimalModelRoof.isRoofNonpos [CommRing R] [PartialOrder R] {A : Matrix ι ι R}
    {Ep Eq : Set ι} {Dp Dq : ι →₀ R} (h : IsMinimalModelRoof A Ep Eq Dp Dq) :
    IsRoofNonpos Ep Eq Dp Dq := h.2.2.1

/-- Global `A`-nefness `0 ≤ ⟨Dq, e_i⟩_A` extracted from `IsMinimalModelRoof`. -/
theorem IsMinimalModelRoof.finsuppBilin_single_nonneg [CommRing R] [PartialOrder R]
    {A : Matrix ι ι R} {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsMinimalModelRoof A Ep Eq Dp Dq) (i : ι) :
    0 ≤ A.finsuppBilin Dq (Finsupp.single i 1) := h.2.2.2.1 i

/-- Projection-formula vanishing `⟨Dq, e_i⟩_A = 0` on `Eq` extracted from `IsMinimalModelRoof`. -/
theorem IsMinimalModelRoof.finsuppBilin_single_eq_zero [CommRing R] [PartialOrder R]
    {A : Matrix ι ι R} {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsMinimalModelRoof A Ep Eq Dp Dq) {i : ι} (hi : i ∈ Eq) :
    A.finsuppBilin Dq (Finsupp.single i 1) = 0 := h.2.2.2.2 i hi

/-- Relative to an intersection matrix `A : Matrix ι ι R`, `(Ep, Eq, Dp, Dq)` is a *$D$-negative
minimal model roof* if it is a minimal model roof and `Eq \ Ep ⊆ ((Dp - Dq).support : Set ι)`. -/
def IsNegMinimalModelRoof [CommRing R] [PartialOrder R] (A : Matrix ι ι R) (Ep Eq : Set ι)
    (Dp Dq : ι →₀ R) : Prop :=
  IsMinimalModelRoof A Ep Eq Dp Dq ∧ Eq \ Ep ⊆ ((Dp - Dq).support : Set ι)

/-- Definitional unfolding of `TauCeti.AlgebraicGeometry.IsNegMinimalModelRoof`. -/
theorem isNegMinimalModelRoof_def [CommRing R] [PartialOrder R] (A : Matrix ι ι R) (Ep Eq : Set ι)
    (Dp Dq : ι →₀ R) :
    IsNegMinimalModelRoof A Ep Eq Dp Dq =
      (IsMinimalModelRoof A Ep Eq Dp Dq ∧ Eq \ Ep ⊆ ((Dp - Dq).support : Set ι)) := rfl

/-- Conjunctive characterization of `TauCeti.AlgebraicGeometry.IsNegMinimalModelRoof`. -/
@[grind =]
theorem isNegMinimalModelRoof_iff [CommRing R] [PartialOrder R] {A : Matrix ι ι R} {Ep Eq : Set ι}
    {Dp Dq : ι →₀ R} :
    IsNegMinimalModelRoof A Ep Eq Dp Dq ↔
      IsMinimalModelRoof A Ep Eq Dp Dq ∧ Eq \ Ep ⊆ ((Dp - Dq).support : Set ι) := Iff.rfl

/-- Underlying `IsMinimalModelRoof` witness extracted from `IsNegMinimalModelRoof`. -/
theorem IsNegMinimalModelRoof.isMinimalModelRoof [CommRing R] [PartialOrder R]
    {A : Matrix ι ι R} {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsNegMinimalModelRoof A Ep Eq Dp Dq) : IsMinimalModelRoof A Ep Eq Dp Dq := h.1

/-- Underlying `IsRoofNeg` witness extracted from `IsNegMinimalModelRoof`. -/
theorem IsNegMinimalModelRoof.isRoofNeg [CommRing R] [PartialOrder R]
    {A : Matrix ι ι R} {Ep Eq : Set ι} {Dp Dq : ι →₀ R}
    (h : IsNegMinimalModelRoof A Ep Eq Dp Dq) : IsRoofNeg Ep Eq Dp Dq :=
  ⟨h.1.isRoofNonpos, h.2⟩

end RoofDefinitions

/-! ### Part 2: Kawamata–BCHM Common-Roof Pullback Equality and Uniqueness -/

section RoofUniqueness

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Directional common-roof dominance: if `(Ep, Eq₁, Dp, Dq₁)` is a minimal model roof relative to
`A₁`, `(Ep, Eq₂, Dp, Dq₂)` is $D$-nonpositive on the roof, and `Dq₂` is `A₁`-nef along `Eq₁`, then
`Dq₂ ≤ Dq₁` (equivalently `Dp - Dq₁ ≤ Dp - Dq₂`). -/
theorem IsMinimalModelRoof.le_of_isRoofNonpos {A₁ : Matrix ι ι R} {Ep Eq₁ Eq₂ : Set ι}
    {Dp Dq₁ Dq₂ : ι →₀ R} (h₁ : IsMinimalModelRoof A₁ Ep Eq₁ Dp Dq₁)
    (h₂ : IsRoofNonpos Ep Eq₂ Dp Dq₂)
    (hNef₁₂ : ∀ i ∈ Eq₁, 0 ≤ A₁.finsuppBilin Dq₂ (Finsupp.single i 1)) :
    Dq₂ ≤ Dq₁ := by
  have hnonneg : 0 ≤ Dq₁ - Dq₂ := by
    refine h₁.isNegDefOn.nonneg_of_forall_mem_nonpos h₁.isOffDiagNonneg
      (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · change 0 ≤ Dq₁ j - Dq₂ j
      rw [← h₁.isRoofNonpos.apply_eq_of_notMem hj]
      exact h₂.sub_nonneg j
    · rw [map_sub, LinearMap.sub_apply, h₁.finsuppBilin_single_eq_zero hi, zero_sub, neg_nonpos]
      exact hNef₁₂ i hi
  exact fun i ↦ _root_.sub_nonneg.mp (hnonneg i)

/-- **Kawamata–BCHM common-roof pullback equality**: if `(Ep, Eq₁, Dp, Dq₁)` and
`(Ep, Eq₂, Dp, Dq₂)` are minimal model roofs relative to `A₁` and `A₂`, `Dq₂` is `A₁`-nef on
`Eq₁`, and `Dq₁` is `A₂`-nef on `Eq₂`, then `Dq₁ = Dq₂`. -/
theorem IsMinimalModelRoof.pullback_eq {A₁ A₂ : Matrix ι ι R} {Ep Eq₁ Eq₂ : Set ι}
    {Dp Dq₁ Dq₂ : ι →₀ R} (h₁ : IsMinimalModelRoof A₁ Ep Eq₁ Dp Dq₁)
    (h₂ : IsMinimalModelRoof A₂ Ep Eq₂ Dp Dq₂)
    (hNef₁₂ : ∀ i ∈ Eq₁, 0 ≤ A₁.finsuppBilin Dq₂ (Finsupp.single i 1))
    (hNef₂₁ : ∀ i ∈ Eq₂, 0 ≤ A₂.finsuppBilin Dq₁ (Finsupp.single i 1)) :
    Dq₁ = Dq₂ :=
  le_antisymm (h₂.le_of_isRoofNonpos h₁.isRoofNonpos hNef₂₁)
    (h₁.le_of_isRoofNonpos h₂.isRoofNonpos hNef₁₂)

/-- Combined common-roof pullback and discrepancy-difference equality `Dq₁ = Dq₂` and
`Dp - Dq₁ = Dp - Dq₂`. -/
theorem IsMinimalModelRoof.pullback_eq_and_sub_eq {A₁ A₂ : Matrix ι ι R} {Ep Eq₁ Eq₂ : Set ι}
    {Dp Dq₁ Dq₂ : ι →₀ R} (h₁ : IsMinimalModelRoof A₁ Ep Eq₁ Dp Dq₁)
    (h₂ : IsMinimalModelRoof A₂ Ep Eq₂ Dp Dq₂)
    (hNef₁₂ : ∀ i ∈ Eq₁, 0 ≤ A₁.finsuppBilin Dq₂ (Finsupp.single i 1))
    (hNef₂₁ : ∀ i ∈ Eq₂, 0 ≤ A₂.finsuppBilin Dq₁ (Finsupp.single i 1)) :
    Dq₁ = Dq₂ ∧ Dp - Dq₁ = Dp - Dq₂ := by
  have heq := h₁.pullback_eq h₂ hNef₁₂ hNef₂₁
  exact ⟨heq, heq ▸ rfl⟩

/-- Single-matrix specialization of `IsMinimalModelRoof.pullback_eq`: when both minimal model roofs
are taken relative to the same intersection matrix `A`, cross-nefness holds automatically and
`Dq₁ = Dq₂` with `Dp - Dq₁ = Dp - Dq₂`. -/
theorem IsMinimalModelRoof.pullback_eq_of_same_matrix {A : Matrix ι ι R} {Ep Eq₁ Eq₂ : Set ι}
    {Dp Dq₁ Dq₂ : ι →₀ R} (h₁ : IsMinimalModelRoof A Ep Eq₁ Dp Dq₁)
    (h₂ : IsMinimalModelRoof A Ep Eq₂ Dp Dq₂) :
    Dq₁ = Dq₂ ∧ Dp - Dq₁ = Dp - Dq₂ :=
  h₁.pullback_eq_and_sub_eq h₂ (fun i _ ↦ h₂.finsuppBilin_single_nonneg i)
    (fun i _ ↦ h₁.finsuppBilin_single_nonneg i)

/-- **Codimension-one isomorphism of $D$-negative minimal models**: if two $D$-negative minimal
model roofs satisfy cross-nefness on their exceptional loci, then they contract the exact same
prime divisors (`Eq₁ = Eq₂` and `Eq₁ \ Ep = Eq₂ \ Ep`). -/
theorem IsNegMinimalModelRoof.exceptional_eq {A₁ A₂ : Matrix ι ι R} {Ep Eq₁ Eq₂ : Set ι}
    {Dp Dq₁ Dq₂ : ι →₀ R} (h₁ : IsNegMinimalModelRoof A₁ Ep Eq₁ Dp Dq₁)
    (h₂ : IsNegMinimalModelRoof A₂ Ep Eq₂ Dp Dq₂)
    (hNef₁₂ : ∀ i ∈ Eq₁, 0 ≤ A₁.finsuppBilin Dq₂ (Finsupp.single i 1))
    (hNef₂₁ : ∀ i ∈ Eq₂, 0 ≤ A₂.finsuppBilin Dq₁ (Finsupp.single i 1)) :
    Eq₁ = Eq₂ ∧ Eq₁ \ Ep = Eq₂ \ Ep := by
  have hpull : Dq₁ = Dq₂ := h₁.isMinimalModelRoof.pullback_eq h₂.isMinimalModelRoof hNef₁₂ hNef₂₁
  have hsub₁₂ : Eq₁ ⊆ Eq₂ := fun i hi ↦ by
    by_cases hip : i ∈ Ep
    · exact h₂.isRoofNeg.isRoofNonpos.subset hip
    · exact h₂.isRoofNeg.isRoofNonpos.support_sub_subset (hpull ▸ h₁.2 ⟨hi, hip⟩)
  have hsub₂₁ : Eq₂ ⊆ Eq₁ := fun i hi ↦ by
    by_cases hip : i ∈ Ep
    · exact h₁.isRoofNeg.isRoofNonpos.subset hip
    · exact h₁.isRoofNeg.isRoofNonpos.support_sub_subset (hpull.symm ▸ h₂.2 ⟨hi, hip⟩)
  have hEq : Eq₁ = Eq₂ := Set.Subset.antisymm hsub₁₂ hsub₂₁
  exact ⟨hEq, hEq ▸ rfl⟩

/-- Single-matrix specialization of `IsNegMinimalModelRoof.exceptional_eq`. -/
theorem IsNegMinimalModelRoof.exceptional_eq_of_same_matrix {A : Matrix ι ι R} {Ep Eq₁ Eq₂ : Set ι}
    {Dp Dq₁ Dq₂ : ι →₀ R} (h₁ : IsNegMinimalModelRoof A Ep Eq₁ Dp Dq₁)
    (h₂ : IsNegMinimalModelRoof A Ep Eq₂ Dp Dq₂) :
    Eq₁ = Eq₂ ∧ Eq₁ \ Ep = Eq₂ \ Ep :=
  h₁.exceptional_eq h₂ (fun i _ ↦ h₂.isMinimalModelRoof.finsuppBilin_single_nonneg i)
    (fun i _ ↦ h₁.isMinimalModelRoof.finsuppBilin_single_nonneg i)

/-- **Contraction kernel equality for good and ample models**: for any module `N₁` paired
`R`-bilinearly with `ι →₀ R`, two cross-nef minimal model roofs annihilate the exact same curve
subspace (`LinearMap.ker (pair Dq₁) = LinearMap.ker (pair Dq₂)` and identical zero-loci). -/
theorem IsMinimalModelRoof.ker_pair_eq {N₁ : Type*} [AddCommGroup N₁] [Module R N₁]
    {A₁ A₂ : Matrix ι ι R} {Ep Eq₁ Eq₂ : Set ι} {Dp Dq₁ Dq₂ : ι →₀ R}
    (h₁ : IsMinimalModelRoof A₁ Ep Eq₁ Dp Dq₁)
    (h₂ : IsMinimalModelRoof A₂ Ep Eq₂ Dp Dq₂)
    (hNef₁₂ : ∀ i ∈ Eq₁, 0 ≤ A₁.finsuppBilin Dq₂ (Finsupp.single i 1))
    (hNef₂₁ : ∀ i ∈ Eq₂, 0 ≤ A₂.finsuppBilin Dq₁ (Finsupp.single i 1))
    (pair : (ι →₀ R) →ₗ[R] N₁ →ₗ[R] R) :
    LinearMap.ker (pair Dq₁) = LinearMap.ker (pair Dq₂) ∧
      { γ : N₁ | pair Dq₁ γ = 0 } = { γ : N₁ | pair Dq₂ γ = 0 } := by
  rw [h₁.pullback_eq h₂ hNef₁₂ hNef₂₁]
  exact ⟨rfl, rfl⟩

end RoofUniqueness

/-! ### Part 3: Valuation Log Discrepancy Invariance and Singularity Preservation -/

section RoofDiscrepancy

variable {ι E X : Type*}

private lemma mult_eq_sum_single (mult_e : RealWeilDivisor ι →ₗ[ℝ] ℝ) (G : RealWeilDivisor ι) :
    mult_e G = ∑ i ∈ G.support, G i * mult_e (Finsupp.single i 1) := by
  conv_lhs => rw [← Finsupp.sum_single G]
  rw [map_finsuppSum, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : Finsupp.single i (G i) = (G i) • Finsupp.single i (1 : ℝ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, smul_eq_mul]

/-- Along any $D$-nonpositive roof `(Ep, Eq, Dp, Dq)` of $\mathbb{R}$-Weil divisors and any
valuation `e` with nonnegative standard-basis multiplicities `0 ≤ mult e (Finsupp.single i 1)`,
the log discrepancy does not decrease (`logDiscrepancy a₀ mult Dp e ≤ logDiscrepancy a₀ mult Dq e`),
with strict inequality if and only if some prime divisor `i ∈ (Dp - Dq).support` has positive
valuation multiplicity `0 < mult e (Finsupp.single i 1)`. -/
theorem IsRoofNonpos.logDiscrepancy_le_and_lt_iff {Ep Eq : Set ι} {Dp Dq : RealWeilDivisor ι}
    (hRoof : IsRoofNonpos Ep Eq Dp Dq) (a₀ : E → ℝ) (mult : E → (RealWeilDivisor ι →ₗ[ℝ] ℝ))
    {e : E} (hmult : ∀ i : ι, 0 ≤ mult e (Finsupp.single i 1)) :
    logDiscrepancy a₀ mult Dp e ≤ logDiscrepancy a₀ mult Dq e ∧
      (logDiscrepancy a₀ mult Dp e < logDiscrepancy a₀ mult Dq e ↔
        ∃ i ∈ (Dp - Dq).support, 0 < mult e (Finsupp.single i 1)) := by
  have hdiff : logDiscrepancy a₀ mult Dq e - logDiscrepancy a₀ mult Dp e =
      ∑ i ∈ (Dp - Dq).support, (Dp - Dq) i * mult e (Finsupp.single i 1) := by
    rw [logDiscrepancy_sub_logDiscrepancy, mult_eq_sum_single]
  have hterm_nonneg : ∀ i ∈ (Dp - Dq).support,
      0 ≤ (Dp - Dq) i * mult e (Finsupp.single i 1) :=
    fun i _ ↦ mul_nonneg (hRoof.sub_nonneg i) (hmult i)
  have hsum_nonneg : 0 ≤ ∑ i ∈ (Dp - Dq).support, (Dp - Dq) i * mult e (Finsupp.single i 1) :=
    Finset.sum_nonneg hterm_nonneg
  refine ⟨by linarith, ?_⟩
  rw [← sub_pos, hdiff, Finset.sum_pos_iff_of_nonneg hterm_nonneg]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have hGi_pos : 0 < (Dp - Dq) i :=
    lt_of_le_of_ne (hRoof.sub_nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp hi))
  exact mul_pos_iff_of_pos_left hGi_pos

/-- **Valuation log discrepancy invariance and monotonicity across minimal model roofs**: for two
cross-nef minimal model roofs `(Ep, Eq₁, Dp, Dq₁)` and `(Ep, Eq₂, Dp, Dq₂)` of $\mathbb{R}$-Weil
divisors, every valuation `e ∈ E` satisfies
`logDiscrepancy a₀ mult Dq₁ e = logDiscrepancy a₀ mult Dq₂ e`, and whenever
`0 ≤ mult e (Finsupp.single i 1)` for all `i`, one has
`logDiscrepancy a₀ mult Dp e ≤ logDiscrepancy a₀ mult Dq₁ e` with strict inequality characterized
by `∃ i ∈ (Dp - Dq₁).support, 0 < mult e (Finsupp.single i 1)`. -/
theorem IsMinimalModelRoof.logDiscrepancy_eq_and_le_and_lt_iff
    {A₁ A₂ : Matrix ι ι ℝ} {Ep Eq₁ Eq₂ : Set ι} {Dp Dq₁ Dq₂ : RealWeilDivisor ι}
    (h₁ : IsMinimalModelRoof A₁ Ep Eq₁ Dp Dq₁)
    (h₂ : IsMinimalModelRoof A₂ Ep Eq₂ Dp Dq₂)
    (hNef₁₂ : ∀ i ∈ Eq₁, 0 ≤ A₁.finsuppBilin Dq₂ (Finsupp.single i 1))
    (hNef₂₁ : ∀ i ∈ Eq₂, 0 ≤ A₂.finsuppBilin Dq₁ (Finsupp.single i 1))
    (a₀ : E → ℝ) (mult : E → (RealWeilDivisor ι →ₗ[ℝ] ℝ)) (e : E) :
    logDiscrepancy a₀ mult Dq₁ e = logDiscrepancy a₀ mult Dq₂ e ∧
      ((∀ i : ι, 0 ≤ mult e (Finsupp.single i 1)) →
        logDiscrepancy a₀ mult Dp e ≤ logDiscrepancy a₀ mult Dq₁ e ∧
          (logDiscrepancy a₀ mult Dp e < logDiscrepancy a₀ mult Dq₁ e ↔
            ∃ i ∈ (Dp - Dq₁).support, 0 < mult e (Finsupp.single i 1))) := by
  have heq : Dq₁ = Dq₂ := h₁.pullback_eq h₂ hNef₁₂ hNef₂₁
  exact ⟨heq ▸ rfl, fun hmult ↦ h₁.isRoofNonpos.logDiscrepancy_le_and_lt_iff a₀ mult hmult⟩

/-- Preservation of `IsLogCanonicalOn` from `Dp` to both minimal model pullbacks `Dq₁` and `Dq₂`. -/
theorem IsMinimalModelRoof.isLogCanonicalOn_pullbacks
    {A₁ A₂ : Matrix ι ι ℝ} {Ep Eq₁ Eq₂ : Set ι} {Dp Dq₁ Dq₂ : RealWeilDivisor ι}
    (h₁ : IsMinimalModelRoof A₁ Ep Eq₁ Dp Dq₁)
    (h₂ : IsMinimalModelRoof A₂ Ep Eq₂ Dp Dq₂)
    (hNef₁₂ : ∀ i ∈ Eq₁, 0 ≤ A₁.finsuppBilin Dq₂ (Finsupp.single i 1))
    (hNef₂₁ : ∀ i ∈ Eq₂, 0 ≤ A₂.finsuppBilin Dq₁ (Finsupp.single i 1))
    {S : Set E} {center : E → Set X} {a₀ : E → ℝ} {mult : E → (RealWeilDivisor ι →ₗ[ℝ] ℝ)}
    {V : Set X} (hmult : ∀ e ∈ S, ∀ i : ι, 0 ≤ mult e (Finsupp.single i 1))
    (hlc : IsLogCanonicalOn S center a₀ mult Dp V) :
    IsLogCanonicalOn S center a₀ mult Dq₁ V ∧ IsLogCanonicalOn S center a₀ mult Dq₂ V := by
  have heq : Dq₁ = Dq₂ := h₁.pullback_eq h₂ hNef₁₂ hNef₂₁
  have hlc₁ : IsLogCanonicalOn S center a₀ mult Dq₁ V := fun e he hne ↦
    (hlc e he hne).trans
      (h₁.isRoofNonpos.logDiscrepancy_le_and_lt_iff a₀ mult (hmult e he)).1
  exact ⟨hlc₁, heq ▸ hlc₁⟩

/-- Preservation of `IsKltOn` from `Dp` to both minimal model pullbacks `Dq₁` and `Dq₂`. -/
theorem IsMinimalModelRoof.isKltOn_pullbacks
    {A₁ A₂ : Matrix ι ι ℝ} {Ep Eq₁ Eq₂ : Set ι} {Dp Dq₁ Dq₂ : RealWeilDivisor ι}
    (h₁ : IsMinimalModelRoof A₁ Ep Eq₁ Dp Dq₁)
    (h₂ : IsMinimalModelRoof A₂ Ep Eq₂ Dp Dq₂)
    (hNef₁₂ : ∀ i ∈ Eq₁, 0 ≤ A₁.finsuppBilin Dq₂ (Finsupp.single i 1))
    (hNef₂₁ : ∀ i ∈ Eq₂, 0 ≤ A₂.finsuppBilin Dq₁ (Finsupp.single i 1))
    {S : Set E} {center : E → Set X} {a₀ : E → ℝ} {mult : E → (RealWeilDivisor ι →ₗ[ℝ] ℝ)}
    {V : Set X} (hmult : ∀ e ∈ S, ∀ i : ι, 0 ≤ mult e (Finsupp.single i 1))
    (hklt : IsKltOn S center a₀ mult Dp V) :
    IsKltOn S center a₀ mult Dq₁ V ∧ IsKltOn S center a₀ mult Dq₂ V := by
  have heq : Dq₁ = Dq₂ := h₁.pullback_eq h₂ hNef₁₂ hNef₂₁
  have hklt₁ : IsKltOn S center a₀ mult Dq₁ V := fun e he hne ↦
    lt_of_lt_of_le (hklt e he hne)
      (h₁.isRoofNonpos.logDiscrepancy_le_and_lt_iff a₀ mult (hmult e he)).1
  exact ⟨hklt₁, heq ▸ hklt₁⟩

end RoofDiscrepancy

/-! ### Part 4: Concrete `[Nontrivial]` Blowup Roof Witnesses on `Fin 2 →₀ ℝ` -/

section RoofWitnesses

/-- Pulled-back divisor $2 e_0 + e_1$ on the blown-up plane roof `Fin 2 →₀ ℝ`. -/
noncomputable def blowupRoofSourceDivisor : RealWeilDivisor (Fin 2) :=
  Finsupp.single 0 (2 : ℝ) + Finsupp.single 1 (1 : ℝ)

/-- Definitional formula for `TauCeti.AlgebraicGeometry.blowupRoofSourceDivisor`. -/
theorem blowupRoofSourceDivisor_def :
    blowupRoofSourceDivisor = Finsupp.single 0 (2 : ℝ) + Finsupp.single 1 (1 : ℝ) := rfl

/-- Minimal-model pullback divisor $2 e_0$ on the blown-up plane roof `Fin 2 →₀ ℝ`. -/
noncomputable def blowupRoofMinimalDivisor : RealWeilDivisor (Fin 2) :=
  Finsupp.single 0 (2 : ℝ)

/-- Definitional formula for `TauCeti.AlgebraicGeometry.blowupRoofMinimalDivisor`. -/
theorem blowupRoofMinimalDivisor_def :
    blowupRoofMinimalDivisor = Finsupp.single 0 (2 : ℝ) := rfl

/-- Discrepancy difference `blowupRoofSourceDivisor - blowupRoofMinimalDivisor = e₁`. -/
@[simp, grind =]
theorem blowupRoofSourceDivisor_sub_minimalDivisor :
    blowupRoofSourceDivisor - blowupRoofMinimalDivisor = Finsupp.single 1 (1 : ℝ) := by
  rw [blowupRoofSourceDivisor_def, blowupRoofMinimalDivisor_def, add_sub_cancel_left]

private lemma isRoofNonpos_empty_self {ι R : Type*} [AddGroup R] [Preorder R] (S : Set ι)
    (D : ι →₀ R) : IsRoofNonpos ∅ S D D :=
  ⟨Set.empty_subset S,
    by rw [sub_self, Finsupp.support_zero, Finset.coe_empty]; exact Set.empty_subset S,
    by rw [sub_self]⟩

private lemma blowupHyperbolic_bilin_minimalDivisor_nonneg (i : Fin 2) :
    0 ≤ (Matrix.blowupHyperbolicMatrix ℝ).finsuppBilin
      blowupRoofMinimalDivisor (Finsupp.single i 1) := by
  rw [blowupRoofMinimalDivisor_def, Matrix.finsuppBilin_single_single]
  fin_cases i <;> norm_num

private lemma blowupHyperbolic_bilin_minimalDivisor_eq_zero {i : Fin 2}
    (hi : i ∈ ({(1 : Fin 2)} : Set (Fin 2))) :
    (Matrix.blowupHyperbolicMatrix ℝ).finsuppBilin
      blowupRoofMinimalDivisor (Finsupp.single i 1) = 0 := by
  rw [Set.mem_singleton_iff.mp hi, blowupRoofMinimalDivisor_def,
    Matrix.finsuppBilin_single_single, Matrix.blowupHyperbolicMatrix_zero_one, mul_zero, zero_mul]

/-- Positive witness: `(∅, {1}, 2 e₀ + e₁, 2 e₀)` is a $D$-negative minimal model roof relative to
`Matrix.blowupHyperbolicMatrix ℝ`. -/
theorem isNegMinimalModelRoof_blowupRoof :
    IsNegMinimalModelRoof (Matrix.blowupHyperbolicMatrix ℝ) ∅ {(1 : Fin 2)}
      blowupRoofSourceDivisor blowupRoofMinimalDivisor := by
  refine ⟨⟨Matrix.isOffDiagNonneg_blowupHyperbolicMatrix ℝ,
    Matrix.isNegDefOn_singleton_one_blowupHyperbolicMatrix ℝ,
    ⟨Set.empty_subset _, ?_, ?_⟩, blowupHyperbolic_bilin_minimalDivisor_nonneg,
    fun _ hi ↦ blowupHyperbolic_bilin_minimalDivisor_eq_zero hi⟩, ?_⟩
  · rw [blowupRoofSourceDivisor_sub_minimalDivisor]
    exact Set.Subset.trans (mod_cast Finsupp.support_single_subset) Set.Subset.rfl
  · intro i
    rw [blowupRoofSourceDivisor_sub_minimalDivisor]
    fin_cases i <;> simp
  · intro i hi
    rw [blowupRoofSourceDivisor_sub_minimalDivisor, Set.mem_singleton_iff.mp hi.1]
    exact Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact one_ne_zero)

/-- Crepant (flop-type) separation witness: `(∅, {1}, 2 e₀, 2 e₀)` is a minimal model roof relative
to `Matrix.blowupHyperbolicMatrix ℝ`, yet is *not* a $D$-negative minimal model roof. -/
theorem isMinimalModelRoof_and_not_isNegMinimalModelRoof_blowupCrepant :
    IsMinimalModelRoof (Matrix.blowupHyperbolicMatrix ℝ) ∅ {(1 : Fin 2)}
      blowupRoofMinimalDivisor blowupRoofMinimalDivisor ∧
      ¬ IsNegMinimalModelRoof (Matrix.blowupHyperbolicMatrix ℝ) ∅ {(1 : Fin 2)}
        blowupRoofMinimalDivisor blowupRoofMinimalDivisor := by
  refine ⟨⟨Matrix.isOffDiagNonneg_blowupHyperbolicMatrix ℝ,
    Matrix.isNegDefOn_singleton_one_blowupHyperbolicMatrix ℝ,
    isRoofNonpos_empty_self _ _, blowupHyperbolic_bilin_minimalDivisor_nonneg,
    fun _ hi ↦ blowupHyperbolic_bilin_minimalDivisor_eq_zero hi⟩, fun hneg ↦ ?_⟩
  have hmem : (1 : Fin 2) ∈
      ((blowupRoofMinimalDivisor - blowupRoofMinimalDivisor).support : Set (Fin 2)) :=
    hneg.2 ⟨Set.mem_singleton 1, Set.notMem_empty 1⟩
  rw [sub_self, Finsupp.support_zero, Finset.coe_empty] at hmem
  exact hmem

/-- Non-minimal-model witness: `(∅, {1}, 2 e₀ + e₁, 2 e₀ + e₁)` is $D$-nonpositive on the roof,
yet fails `IsMinimalModelRoof` because `⟨2 e₀ + e₁, e₁⟩ = -1 < 0`. -/
theorem isRoofNonpos_and_not_isMinimalModelRoof_blowupSource :
    IsRoofNonpos (∅ : Set (Fin 2)) {(1 : Fin 2)}
      blowupRoofSourceDivisor blowupRoofSourceDivisor ∧
      ¬ IsMinimalModelRoof (Matrix.blowupHyperbolicMatrix ℝ) ∅ {(1 : Fin 2)}
        blowupRoofSourceDivisor blowupRoofSourceDivisor := by
  refine ⟨isRoofNonpos_empty_self _ _, fun hmin ↦ ?_⟩
  have h0 : 0 ≤ (Matrix.blowupHyperbolicMatrix ℝ).finsuppBilin
      blowupRoofSourceDivisor (Finsupp.single 1 1) := hmin.finsuppBilin_single_nonneg 1
  rw [blowupRoofSourceDivisor_def, map_add, LinearMap.add_apply,
    Matrix.finsuppBilin_single_single, Matrix.finsuppBilin_single_single,
    Matrix.blowupHyperbolicMatrix_zero_one, Matrix.blowupHyperbolicMatrix_one_one] at h0
  norm_num at h0

/-- Nontrivial existential witnesses on `Fin 2 →₀ ℝ` separating `IsNegMinimalModelRoof`,
`IsMinimalModelRoof`, and `IsRoofNonpos`. -/
theorem exists_minimalModelRoof_witnesses_real :
    (∃ Dp Dq : RealWeilDivisor (Fin 2),
      IsNegMinimalModelRoof (Matrix.blowupHyperbolicMatrix ℝ) ∅ {1} Dp Dq) ∧
    (∃ Dp Dq : RealWeilDivisor (Fin 2),
      IsMinimalModelRoof (Matrix.blowupHyperbolicMatrix ℝ) ∅ {1} Dp Dq ∧
        ¬ IsNegMinimalModelRoof (Matrix.blowupHyperbolicMatrix ℝ) ∅ {1} Dp Dq) ∧
    (∃ Dp Dq : RealWeilDivisor (Fin 2),
      IsRoofNonpos (∅ : Set (Fin 2)) {1} Dp Dq ∧
        ¬ IsMinimalModelRoof (Matrix.blowupHyperbolicMatrix ℝ) ∅ {1} Dp Dq) :=
  ⟨⟨blowupRoofSourceDivisor, blowupRoofMinimalDivisor, isNegMinimalModelRoof_blowupRoof⟩,
    ⟨blowupRoofMinimalDivisor, blowupRoofMinimalDivisor,
      isMinimalModelRoof_and_not_isNegMinimalModelRoof_blowupCrepant⟩,
    ⟨blowupRoofSourceDivisor, blowupRoofSourceDivisor,
      isRoofNonpos_and_not_isMinimalModelRoof_blowupSource⟩⟩

end RoofWitnesses

/-! ### Part 5: Iitaka–Kodaira Dimension, Step-Down Vanishing, and Bigness Bridge -/

namespace LineBundleClass

noncomputable section IitakaDefinitions

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The set `{ r : ℕ | 0 < a.ennrealVolume k r }` of nonnegative integer degrees at which a Picard
line-bundle class `a : LineBundleClass X` has strictly positive extended asymptotic volume over
`k`. -/
def iitakaPosDegrees (a : LineBundleClass X) : Set ℕ :=
  { r : ℕ | 0 < ennrealVolume k r a }

/-- Definitional unfolding of `LineBundleClass.iitakaPosDegrees`. -/
theorem iitakaPosDegrees_def (a : LineBundleClass X) :
    a.iitakaPosDegrees k = { r : ℕ | 0 < ennrealVolume k r a } := rfl

/-- Membership characterization for `LineBundleClass.iitakaPosDegrees`. -/
@[simp, grind =]
theorem mem_iitakaPosDegrees_iff {a : LineBundleClass X} {r : ℕ} :
    r ∈ a.iitakaPosDegrees k ↔ 0 < ennrealVolume k r a := Iff.rfl

/-- The *Iitaka dimension* $\kappa_k(X, a) \in \{-\infty\} \cup \mathbb{N} \cup \{+\infty\}$
(`WithBot (WithTop ℕ)`) of a Picard line-bundle class `a ∈ Pic(X)` over a field `k`, defined as the
supremum of `{ r : ℕ | 0 < ennrealVolume k r a }` with $\sup \emptyset = \bot = -\infty$.
Evaluating `ω.iitakaDimension k` at a canonical class `ω : LineBundleClass X` gives the *Kodaira
dimension* $\kappa_k(X, \omega)$ of `(X, ω)` over `k`. -/
def iitakaDimension (a : LineBundleClass X) : WithBot (WithTop ℕ) :=
  sSup ((fun r : ℕ ↦ ((r : WithTop ℕ) : WithBot (WithTop ℕ))) '' a.iitakaPosDegrees k)

/-- Definitional supremum formula for `LineBundleClass.iitakaDimension`. -/
theorem iitakaDimension_def (a : LineBundleClass X) :
    a.iitakaDimension k =
      sSup ((fun r : ℕ ↦ ((r : WithTop ℕ) : WithBot (WithTop ℕ))) '' a.iitakaPosDegrees k) := rfl

variable {k} in
/-- Positive extended volume at degree `r` bounds the Iitaka dimension below by `r`. -/
theorem le_iitakaDimension_of_ennrealVolume_pos {a : LineBundleClass X} {r : ℕ}
    (hr : 0 < ennrealVolume k r a) :
    ((r : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ a.iitakaDimension k :=
  le_sSup ⟨r, hr, rfl⟩

/-- Universal upper-bound characterization of `LineBundleClass.iitakaDimension`. -/
theorem iitakaDimension_le_iff {a : LineBundleClass X} {z : WithBot (WithTop ℕ)} :
    a.iitakaDimension k ≤ z ↔
      ∀ r : ℕ, 0 < ennrealVolume k r a → ((r : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ z := by
  rw [iitakaDimension_def, sSup_le_iff]
  exact ⟨fun h r hr ↦ h _ ⟨r, hr, rfl⟩, by rintro h _ ⟨r, hr, rfl⟩; exact h r hr⟩

/-- `a.iitakaDimension k = ⊥` ($\kappa_k(X, a) = -\infty$) if and only if all extended asymptotic
volumes `ennrealVolume k r a` vanish. -/
theorem iitakaDimension_eq_bot_iff (a : LineBundleClass X) :
    a.iitakaDimension k = ⊥ ↔ ∀ r : ℕ, ennrealVolume k r a = 0 := by
  rw [← le_bot_iff, iitakaDimension_le_iff]
  refine forall_congr' fun r ↦ ?_
  rw [le_bot_iff]
  exact ⟨fun h ↦ by_contra fun hne ↦ WithBot.coe_ne_bot (h (pos_iff_ne_zero.mpr hne)),
    fun h0 hr ↦ (hr.ne' h0).elim⟩

/-- In `WithBot (WithTop ℕ)`, `(0 : WithBot (WithTop ℕ)) ≤ a.iitakaDimension k` is equivalent to
`a.iitakaDimension k ≠ ⊥`. -/
theorem nonneg_iitakaDimension_iff_ne_bot (a : LineBundleClass X) :
    (0 : WithBot (WithTop ℕ)) ≤ a.iitakaDimension k ↔ a.iitakaDimension k ≠ ⊥ := by
  refine ⟨fun h hbot ↦ WithBot.not_coe_le_bot (0 : WithTop ℕ) (hbot ▸ h), fun hne ↦ ?_⟩
  by_contra hlt
  refine hne ((iitakaDimension_eq_bot_iff k a).mpr fun r ↦ by_contra fun hr0 ↦ hlt ?_)
  exact (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le r))).trans
    (le_iitakaDimension_of_ennrealVolume_pos (pos_iff_ne_zero.mpr hr0))

variable {k} in
/-- **Step-down vanishing of extended volume**: if `ennrealVolume k r a ≠ ⊤`, then
`ennrealVolume k s a = 0` for every integer `s > r`. -/
theorem ennrealVolume_eq_zero_of_lt_of_ne_top {a : LineBundleClass X} {r s : ℕ}
    (hr : ennrealVolume k r a ≠ ⊤) (hrs : r < s) :
    ennrealVolume k s a = 0 := by
  obtain ⟨C, hC⟩ := (ennrealVolume_ne_top_iff k r a).mp hr
  let g : ℕ → ℝ≥0 := fun m ↦ (C * (s.factorial : ℝ≥0)) / ((m : ℝ≥0) ^ (s - r))
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (s.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ s) ≤
        (g m : ℝ≥0∞) := by
    refine (hC.and (eventually_ge_atTop 1)).mono fun m ⟨hm, hm1⟩ ↦ ?_
    have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hms_ne : (m : ℝ≥0) ^ s ≠ 0 := pow_ne_zero s hm_ne
    have hmsr_ne : (m : ℝ≥0) ^ (s - r) ≠ 0 := pow_ne_zero (s - r) hm_ne
    have hmr_ne : (m : ℝ≥0) ^ r ≠ 0 := pow_ne_zero r hm_ne
    have hrk_nn : (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) ≤ C * (m : ℝ≥0) ^ r := by
      exact_mod_cast hm
    have hpow_split : (m : ℝ≥0) ^ s = (m : ℝ≥0) ^ r * (m : ℝ≥0) ^ (s - r) := by
      rw [← pow_add, Nat.add_sub_of_le hrs.le]
    have hnn : (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) * (s.factorial : ℝ≥0) / ((m : ℝ≥0) ^ s) ≤
        g m := by
      dsimp only [g]
      calc
        (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) * (s.factorial : ℝ≥0) / ((m : ℝ≥0) ^ s)
          ≤ (C * (m : ℝ≥0) ^ r) * (s.factorial : ℝ≥0) / ((m : ℝ≥0) ^ s) := by gcongr
        _ = (C * (s.factorial : ℝ≥0)) / ((m : ℝ≥0) ^ (s - r)) := by
            rw [hpow_split]; field_simp
    simpa [ENNReal.coe_div hms_ne] using ENNReal.coe_le_coe.mpr hnn
  have htend_nn : Filter.Tendsto g Filter.atTop (𝓝 (0 : ℝ≥0)) :=
    NNReal.tendsto_coe.mp (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by omega : s - r ≠ 0)).comp tendsto_natCast_atTop_atTop))
  have hlim0 : Filter.limsup (fun m ↦ (g m : ℝ≥0∞)) Filter.atTop = 0 := by
    simpa using (ENNReal.tendsto_coe.mpr htend_nn).limsup_eq
  rw [ennrealVolume_def]
  exact nonpos_iff_eq_zero.mp ((Filter.limsup_le_limsup hev).trans_eq hlim0)

variable {k} in
/-- Finiteness of the degree-`r` extended volume implies `a.iitakaDimension k ≤ r`. -/
theorem iitakaDimension_le_of_ennrealVolume_ne_top {a : LineBundleClass X} {r : ℕ}
    (hr : ennrealVolume k r a ≠ ⊤) :
    a.iitakaDimension k ≤ ((r : WithTop ℕ) : WithBot (WithTop ℕ)) := by
  rw [iitakaDimension_le_iff]
  intro s hs
  refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)
  by_contra! hgt
  exact hs.ne' (ennrealVolume_eq_zero_of_lt_of_ne_top hr hgt)

variable {k} in
/-- Under bounded degree-`d` section growth over `k`, the Iitaka dimension satisfies
`a.iitakaDimension k ≤ d`. -/
theorem HasBoundedSectionGrowth.iitakaDimension_le {d : ℕ} {a : LineBundleClass X}
    (ha : HasBoundedSectionGrowth k d a) :
    a.iitakaDimension k ≤ ((d : WithTop ℕ) : WithBot (WithTop ℕ)) :=
  iitakaDimension_le_of_ennrealVolume_ne_top ha.ennrealVolume_ne_top

variable {k} in
/-- **Bigness bridge for Iitaka dimension**: when `a` has bounded degree-`d` section growth over
`k`, `a.iitakaDimension k = d` if and only if `a` is big of dimension `d` over `k`. -/
theorem HasBoundedSectionGrowth.iitakaDimension_eq_iff_isBig {d : ℕ} {a : LineBundleClass X}
    (ha : HasBoundedSectionGrowth k d a) :
    a.iitakaDimension k = ((d : WithTop ℕ) : WithBot (WithTop ℕ)) ↔ IsBig k d a := by
  rw [isBig_iff]
  refine ⟨fun heq ↦ ⟨ha, ?_⟩, fun ⟨_, hpos⟩ ↦ le_antisymm
    (_root_.TauCeti.AlgebraicGeometry.LineBundleClass.HasBoundedSectionGrowth.iitakaDimension_le
      ha)
    (le_iitakaDimension_of_ennrealVolume_pos hpos)⟩
  by_contra hnot
  have hvol_d : ennrealVolume k d a = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  rcases d with _ | d
  · have hbot : a.iitakaDimension k = ⊥ :=
      (iitakaDimension_eq_bot_iff k a).mpr fun s ↦ match s with
        | 0 => hvol_d
        | s + 1 =>
          ennrealVolume_eq_zero_of_lt_of_ne_top ha.ennrealVolume_ne_top (Nat.zero_lt_succ s)
    exact WithBot.bot_ne_coe (hbot ▸ heq)
  · have hle_pred : a.iitakaDimension k ≤ ((d : WithTop ℕ) : WithBot (WithTop ℕ)) := by
      rw [iitakaDimension_le_iff]
      intro s hs
      refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)
      by_contra! hgt
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
      · exact hs.ne' hvol_d
      · exact hs.ne' (ennrealVolume_eq_zero_of_lt_of_ne_top ha.ennrealVolume_ne_top hgt2)
    have hnat : d + 1 ≤ d := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp (heq ▸ hle_pred))
    omega

variable {k} in
private lemma exists_section_ne_zero_of_cohomologyFinrank_pos {b : LineBundleClass X}
    (hfin : FiniteCohomology k 0 b) (hpos : 0 < cohomologyFinrank k 0 b) :
    ∃ L : InvertibleSheaf X, mk L = b ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  obtain ⟨L, rfl⟩ := mk_surjective b
  rw [finiteCohomology_zero_mk_iff] at hfin
  rw [cohomologyFinrank_zero_mk_eq_finrank_globalSections,
    Module.finrank_pos_iff_exists_ne_zero (R := k)] at hpos
  exact ⟨L, rfl, hpos⟩

end IitakaDefinitions

/-! ### Part 6: Power Invariance and Effective Monotonicity on Integral Schemes -/

noncomputable section IitakaIntegral

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

private lemma one_le_cohomologyFinrank_pow_mul {a : LineBundleClass X}
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m))
    {m₀ : ℕ} (hm₀ : 0 < m₀) (hpos₀ : 0 < cohomologyFinrank k 0 (a ^ m₀)) :
    ∀ j : ℕ, 1 ≤ j → 1 ≤ cohomologyFinrank k 0 (a ^ (j * m₀)) := by
  have he := exists_section_ne_zero_of_cohomologyFinrank_pos (hfin m₀ hm₀) hpos₀
  intro j hj
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = t + 1 := ⟨j - 1, by omega⟩
  clear hj
  induction t with
  | zero => rw [zero_add, one_mul]; exact hpos₀
  | succ t ih =>
    have hmul : a ^ ((t + 1 + 1) * m₀) = a ^ ((t + 1) * m₀) * a ^ m₀ := by
      rw [← pow_add, show (t + 1 + 1) * m₀ = (t + 1) * m₀ + m₀ by ring]
    rw [hmul]
    exact ih.trans (cohomologyFinrank_zero_le_of_mul_exists_ne_zero k he
      (hmul ▸ hfin ((t + 1 + 1) * m₀) (Nat.mul_pos (by omega) hm₀)))

private lemma cohomologyFinrank_le_pow_mul {a : LineBundleClass X}
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m))
    {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    cohomologyFinrank k 0 (a ^ m) ≤ cohomologyFinrank k 0 ((a ^ p) ^ m) := by
  rw [← pow_mul, mul_comm p m, pow_mul]
  rcases Nat.eq_zero_or_pos (cohomologyFinrank k 0 (a ^ m)) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have he := exists_section_ne_zero_of_cohomologyFinrank_pos (hfin m hm) hpos
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, p = t + 1 := ⟨p - 1, by omega⟩
    clear hp
    induction t with
    | zero => rw [zero_add, pow_one]
    | succ t ih =>
      have hfin_step : FiniteCohomology k 0 ((a ^ m) ^ (t + 1) * a ^ m) := by
        have heq : (a ^ m) ^ (t + 1) * a ^ m = a ^ ((t + 1 + 1) * m) := by
          rw [← pow_succ, ← pow_mul, mul_comm]
        exact heq ▸ hfin ((t + 1 + 1) * m) (Nat.mul_pos (by omega) hm)
      rw [pow_succ]
      exact ih.trans (cohomologyFinrank_zero_le_of_mul_exists_ne_zero k he hfin_step)

/-- **Nonnegativity criterion for Iitaka dimension on integral schemes**: when every positive power
`a ^ m` ($m \ge 1$) has finite-dimensional $0$-th cohomology over `k`, one has
`(0 : WithBot (WithTop ℕ)) ≤ a.iitakaDimension k` if and only if some positive power `a ^ m` has
`0 < cohomologyFinrank k 0 (a ^ m)`. -/
theorem nonneg_iitakaDimension_iff {a : LineBundleClass X}
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m)) :
    (0 : WithBot (WithTop ℕ)) ≤ a.iitakaDimension k ↔
      ∃ m : ℕ, 0 < m ∧ 0 < cohomologyFinrank k 0 (a ^ m) := by
  constructor
  · intro hnonneg
    by_contra! hzero
    have hbot : a.iitakaDimension k = ⊥ := by
      rw [iitakaDimension_eq_bot_iff]
      intro r
      rw [ennrealVolume_def]
      have hev : ∀ᶠ m : ℕ in Filter.atTop,
          (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (r.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ r) =
            0 := by
        refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
        rw [Nat.eq_zero_of_le_zero (hzero m hm1), Nat.cast_zero, zero_mul, ENNReal.zero_div]
      rw [Filter.limsup_congr hev, Filter.limsup_const]
    exact (nonneg_iitakaDimension_iff_ne_bot k a).mp hnonneg hbot
  · rintro ⟨m₀, hm₀, hpos₀⟩
    have hfreq : ∃ᶠ m : ℕ in Filter.atTop,
        (1 : ℝ≥0∞) ≤
          (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * ((0 : ℕ).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ 0) := by
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨(N + 1) * m₀, (Nat.le_succ N).trans (Nat.le_mul_of_pos_right (N + 1) hm₀), ?_⟩
      have h1 := one_le_cohomologyFinrank_pow_mul hfin hm₀ hpos₀ (N + 1) (by omega)
      rw [Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, div_one]
      exact_mod_cast h1
    have hvol : 1 ≤ ennrealVolume k 0 a := by
      rw [ennrealVolume_def]
      exact Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)
    simpa using le_iitakaDimension_of_ennrealVolume_pos (lt_of_lt_of_le zero_lt_one hvol)

/-- Non-`⊥` form of `nonneg_iitakaDimension_iff` on integral schemes. -/
theorem iitakaDimension_ne_bot_iff {a : LineBundleClass X}
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m)) :
    a.iitakaDimension k ≠ ⊥ ↔ ∃ m : ℕ, 0 < m ∧ 0 < cohomologyFinrank k 0 (a ^ m) := by
  rw [← nonneg_iitakaDimension_iff_ne_bot, nonneg_iitakaDimension_iff hfin]

/-- Lower power-volume inequality on integral schemes: for every integer `p ≥ 1` and degree
`r ∈ ℕ`, `ennrealVolume k r a ≤ ennrealVolume k r (a ^ p)`. -/
theorem ennrealVolume_le_ennrealVolume_pow {a : LineBundleClass X}
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m))
    (r : ℕ) {p : ℕ} (hp : 0 < p) :
    ennrealVolume k r a ≤ ennrealVolume k r (a ^ p) := by
  rw [ennrealVolume_def, ennrealVolume_def]
  refine Filter.limsup_le_limsup ((eventually_ge_atTop 1).mono fun m hm1 ↦ ?_)
  have hle := cohomologyFinrank_le_pow_mul hfin hp hm1
  gcongr

/-- **Extended volume sandwich on integral schemes**: for `p ≥ 1` and `r ∈ ℕ`,
`ennrealVolume k r a ≤ ennrealVolume k r (a ^ p) ≤ p ^ r * ennrealVolume k r a`. -/
theorem ennrealVolume_le_and_pow_le {a : LineBundleClass X}
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m))
    (r : ℕ) {p : ℕ} (hp : 0 < p) :
    ennrealVolume k r a ≤ ennrealVolume k r (a ^ p) ∧
      ennrealVolume k r (a ^ p) ≤ (p : ℝ≥0∞) ^ r * ennrealVolume k r a :=
  ⟨ennrealVolume_le_ennrealVolume_pow hfin r hp, ennrealVolume_pow_le k r a hp⟩

/-- **Unconditional power invariance of Iitaka dimension on integral schemes**: for every integer
`p ≥ 1`, `(a ^ p).iitakaDimension k = a.iitakaDimension k` without requiring eventual nonzero
global sections. -/
theorem iitakaDimension_pow {a : LineBundleClass X}
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m)) {p : ℕ} (hp : 0 < p) :
    (a ^ p).iitakaDimension k = a.iitakaDimension k := by
  have heq_set : (a ^ p).iitakaPosDegrees k = a.iitakaPosDegrees k := by
    ext r
    rw [mem_iitakaPosDegrees_iff, mem_iitakaPosDegrees_iff]
    refine ⟨fun hpos ↦ ?_, fun hpos ↦
      lt_of_lt_of_le hpos (ennrealVolume_le_ennrealVolume_pow hfin r hp)⟩
    have hbound := lt_of_lt_of_le hpos (ennrealVolume_pow_le k r a hp)
    by_contra hnot
    rw [nonpos_iff_eq_zero.mp (not_lt.mp hnot), mul_zero] at hbound
    exact lt_irrefl 0 hbound
  rw [iitakaDimension_def, iitakaDimension_def, heq_set]

/-- **Effective monotonicity of Iitaka dimension on integral schemes**: if `e ∈ Pic(X)` admits a
nonzero global section and `(a * e) ^ m` has finite $0$-th cohomology over `k` for every `m ≥ 1`,
then `a.iitakaDimension k ≤ (a * e).iitakaDimension k`. -/
theorem iitakaDimension_le_of_mul_exists_ne_zero {a e : LineBundleClass X}
    (he : ∃ E : InvertibleSheaf X, mk E = e ∧ ∃ t : Γ(E.obj, ⊤), t ≠ 0)
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 ((a * e) ^ m)) :
    a.iitakaDimension k ≤ (a * e).iitakaDimension k := by
  rw [iitakaDimension_le_iff]
  intro r hr
  exact le_iitakaDimension_of_ennrealVolume_pos
    (lt_of_lt_of_le hr (ennrealVolume_le_of_mul_exists_ne_zero k r he hfin))

end IitakaIntegral

/-! ### Part 7: Complete Projective-Space Table and $\mathbb{P}^1_{\mathbb{Q}}$ Witnesses -/

noncomputable section ProjectiveSpaceIitaka

variable (k : Type u) [Field k] {M : Type u} [AddCommMonoid M] [Module k M] {κ : Type*} [Fintype κ]

/-- On $\mathbb{P}^d_k = \mathrm{Proj}(\mathrm{Sym}_k(M))$ ($d \ge 1$), every negative twisting
class $[\mathcal{O}(n)]$ ($n < 0$) has Iitaka dimension $\bot = -\infty$. -/
theorem iitakaDimension_projTwistingClass_of_neg (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) {n : ℤ} (hn : n < 0) :
    (projTwistingClass k M n).iitakaDimension k = ⊥ := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [iitakaDimension_eq_bot_iff]
  intro r
  rw [ennrealVolume_def]
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k 0 ((projTwistingClass k M n) ^ m) : ℝ≥0∞) *
        (r.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ r) = 0 := by
    refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
    have hmn : (m : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by omega) hn
    have : Subsingleton (Scheme.Modules.Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)
          ((m : ℤ) * n)) 0) :=
      TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hmn b
    rw [projTwistingClass_pow, projTwistingClass_def, cohomologyFinrank_mk,
      Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul, ENNReal.zero_div]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- On $\mathbb{P}^d_k = \mathrm{Proj}(\mathrm{Sym}_k(M))$ ($d \ge 1$), the trivial class
$[\mathcal{O}(0)]$ has Iitaka dimension $0$. -/
theorem iitakaDimension_projTwistingClass_zero (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) :
    (projTwistingClass k M 0).iitakaDimension k = 0 := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hrk0 : cohomologyFinrank k 0 (projTwistingClass k M 0) = 1 := by
    rw [projTwistingClass_def, cohomologyFinrank_mk]
    change Module.finrank k (Scheme.Modules.Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) (0 : ℕ)) 0) = 1
    rw [TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf 0 b, hκ,
      Nat.multichoose_eq, add_zero, Nat.add_sub_cancel, Nat.choose_zero_right]
  have hvol0 : ennrealVolume k 0 (projTwistingClass k M 0) = 1 := by
    rw [ennrealVolume_def]
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        (cohomologyFinrank k 0 ((projTwistingClass k M 0) ^ m) : ℝ≥0∞) *
          ((0 : ℕ).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ 0) = 1 := by
      refine (eventually_ge_atTop 1).mono fun m _ ↦ ?_
      rw [projTwistingClass_pow, mul_zero, hrk0, Nat.factorial_zero, Nat.cast_one, mul_one,
        pow_zero, div_one]
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  have hpos : 0 < ennrealVolume k 0 (projTwistingClass k M 0) := by
    rw [hvol0]; exact zero_lt_one
  have hne_top : ennrealVolume k 0 (projTwistingClass k M 0) ≠ ⊤ := by
    rw [hvol0]; exact ENNReal.one_ne_top
  exact le_antisymm (by simpa using iitakaDimension_le_of_ennrealVolume_ne_top hne_top)
    (by simpa using le_iitakaDimension_of_ennrealVolume_pos hpos)

/-- On $\mathbb{P}^d_k = \mathrm{Proj}(\mathrm{Sym}_k(M))$ ($d \ge 1$), every positive twisting
class $[\mathcal{O}(n)]$ ($n > 0$) has Iitaka dimension $d$. -/
theorem iitakaDimension_projTwistingClass_of_pos (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) {n : ℤ} (hn : 0 < n) :
    (projTwistingClass k M n).iitakaDimension k = ((d : WithTop ℕ) : WithBot (WithTop ℕ)) :=
  (TauCeti.AlgebraicGeometry.LineBundleClass.HasBoundedSectionGrowth.iitakaDimension_eq_iff_isBig
    (hasBoundedSectionGrowth_projTwistingClass k b hd hκ n)).mpr
    ((isBig_projTwistingClass_iff k b hd hκ n).mpr hn)

/-- **Exact evaluation of Iitaka dimension on $\mathbb{P}^d_k$**: for $d \ge 1$, a basis of `M` of
cardinality `d + 1`, and any `n : ℤ`, the twisting class $[\mathcal{O}(n)]$ has Iitaka dimension
`⊥` when `n < 0`, `0` when `n = 0`, and `d` when `n > 0`. -/
theorem iitakaDimension_projTwistingClass (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) :
    (projTwistingClass k M n).iitakaDimension k =
      if n < 0 then ⊥
      else if n = 0 then 0
      else ((d : WithTop ℕ) : WithBot (WithTop ℕ)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [ite_eq_left hn]
    exact iitakaDimension_projTwistingClass_of_neg k b hd hκ hn
  · rw [ite_eq_right (lt_irrefl 0), ite_eq_left rfl]
    exact iitakaDimension_projTwistingClass_zero k b hd hκ
  · rw [ite_eq_right (not_lt.mpr hn.le), ite_eq_right hn.ne']
    exact iitakaDimension_projTwistingClass_of_pos k b hd hκ hn

/-- Concrete `[Nontrivial]` witnesses on `projectiveLine ℚ`: $[\mathcal{O}(-1)]$,
$[\mathcal{O}(0)]$, and $[\mathcal{O}(1)]$ attain the three distinct Iitaka dimensions `⊥`, `0`,
and `1` over `ℚ`. -/
theorem iitakaDimension_projectiveLine_rat_triple :
    (projTwistingClass ℚ (Fin 2 → ℚ) (-1)).iitakaDimension ℚ = ⊥ ∧
      (projTwistingClass ℚ (Fin 2 → ℚ) 0).iitakaDimension ℚ = 0 ∧
      (projTwistingClass ℚ (Fin 2 → ℚ) 1).iitakaDimension ℚ = 1 :=
  ⟨iitakaDimension_projTwistingClass_of_neg ℚ (Pi.basisFun ℚ (Fin 2)) le_rfl (by simp) (by omega),
    iitakaDimension_projTwistingClass_zero ℚ (Pi.basisFun ℚ (Fin 2)) le_rfl (by simp),
    iitakaDimension_projTwistingClass_of_pos ℚ (Pi.basisFun ℚ (Fin 2)) le_rfl (by simp)
      zero_lt_one⟩

/-- Existential separation witness on the nontrivial integral scheme `projectiveLine ℚ`: there
exist Picard classes attaining three pairwise distinct Iitaka dimensions `⊥`, `0`, and `1`. -/
theorem exists_three_iitakaDimensions_projectiveLine_rat :
    ∃ aneg azero apos : LineBundleClass (projectiveLine ℚ),
      aneg.iitakaDimension ℚ = ⊥ ∧
      azero.iitakaDimension ℚ = 0 ∧
      apos.iitakaDimension ℚ = 1 ∧
      aneg.iitakaDimension ℚ ≠ azero.iitakaDimension ℚ ∧
      azero.iitakaDimension ℚ ≠ apos.iitakaDimension ℚ ∧
      aneg.iitakaDimension ℚ ≠ apos.iitakaDimension ℚ := by
  obtain ⟨hneg, hzero, hpos⟩ := iitakaDimension_projectiveLine_rat_triple
  refine ⟨projTwistingClass ℚ (Fin 2 → ℚ) (-1), projTwistingClass ℚ (Fin 2 → ℚ) 0,
    projTwistingClass ℚ (Fin 2 → ℚ) 1, hneg, hzero, hpos, ?_, ?_, ?_⟩
  · rw [hneg, hzero]; exact WithBot.bot_ne_coe
  · rw [hzero, hpos]; decide
  · rw [hneg, hpos]; exact WithBot.bot_ne_coe

end ProjectiveSpaceIitaka

end LineBundleClass

end TauCeti.AlgebraicGeometry
