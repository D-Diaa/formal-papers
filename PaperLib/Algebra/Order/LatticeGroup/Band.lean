module

public import PaperLib.Algebra.Order.ConvexLatticeSubgroup
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Module.Archimedean
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Riesz Ideals, Bands, Polars, and Order-Dense Subspaces in Archimedean Riesz Spaces

This module develops the ideal, band, disjoint-complement (polar), and order-density theory of
real lattice-ordered vector spaces (Riesz spaces):
- **Riesz ideals** (`Submodule.IsRieszIdeal`), i.e., linear subspaces whose underlying additive
  subgroup is a convex $\ell$-subgroup (`AddSubgroup.IsConvexLatticeSubgroup`), solidness
  (`|x| ≤ |y|`), lattice closure (`⊔`, `⊓`, `·⁺`, `·⁻`, `|·|`), and completeness under arbitrary
  intersections (`⊥`, `⊤`, `⊓`, `sInf`, `⨅`);
- **Bands** (`Submodule.IsBand`), i.e., order-closed Riesz ideals closed under arbitrary existing
  suprema (`IsLUB`) of nonempty nonnegative subsets, completeness under arbitrary intersections,
  full classification of bands on `ℝ` (`⊥` and `⊤`), non-band failure of `[0, ∞)` on `ℝ` and of
  the diagonal on `ℝ × ℝ`, and the Riesz ideal of finitely supported sequences in `ℕ → ℝ`
  separating `IsRieszIdeal` from `IsBand`;
- **Disjoint complements (polars)** (`Submodule.setPolar`, `Submodule.polar`), band structure of
  polars (`Submodule.instIsBandPolar`), Galois antitone laws (`Submodule.polar_anti`,
  `Submodule.subset_polar_polar`, `Submodule.polar_polar_polar`), orthogonality
  (`Submodule.disjoint_polar`), and conversion of indexed suprema to infima
  (`Submodule.polar_iSup_eq_iInf_polar`);
- **Archimedean Double Polar Theorem** (`Submodule.polar_polar_eq_self`): in an Archimedean
  Riesz space, every band `B` coincides with its double polar `B.polar.polar`;
- **Band Intersection–Sum Polarity** (`Submodule.polar_iInf_eq_polar_polar_iSup`): for any
  family of bands `(B i)` in an Archimedean Riesz space,
  `(⨅ i, B i).polar = (⨆ i, (B i).polar).polar.polar`;
- **Order-dense subsets** (`Order.IsOrderDense`), characterization of trivial polars via
  order-density (`Submodule.isOrderDense_iff_polar_eq_bot`), and non-triviality of the polar of
  every proper band in an Archimedean Riesz space (`Submodule.polar_ne_bot_of_ne_top`).

## Main declarations

- `Submodule.IsRieszIdeal`, `Submodule.isRieszIdeal_def`, `Submodule.isRieszIdeal_iff`,
  `Submodule.isRieszIdeal_iff_abs_le`.
- `Submodule.IsBand`, `Submodule.isBand_def`, `Submodule.isBand_iff`,
  `Submodule.isBand_iff_eq_bot_or_eq_top_real`, `Submodule.isRieszIdeal_finsupp_nat_real`,
  `Submodule.not_isBand_finsupp_nat_real`.
- `Submodule.setPolar`, `Submodule.polar`, `Submodule.instIsBandPolar`, `Submodule.polar_anti`,
  `Submodule.subset_polar_polar`, `Submodule.polar_polar_polar`, `Submodule.disjoint_polar`,
  `Submodule.polar_iSup_eq_iInf_polar`.
- `Submodule.polar_polar_eq_self`, `Submodule.polar_iInf_eq_polar_polar_iSup`.
- `Order.IsOrderDense`, `Order.isOrderDense_def`, `Order.isOrderDense_iff`,
  `Submodule.polar_ne_bot_of_ne_top`.
-/

public section

namespace Submodule

section RieszIdealAndBandDefs

/-- A real submodule `I` of a lattice-ordered real vector space `E` is a *Riesz ideal* if its
underlying additive subgroup is a convex $\ell$-subgroup (`AddSubgroup.IsConvexLatticeSubgroup`). -/
class IsRieszIdeal (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    (I : Submodule ℝ E) : Prop extends AddSubgroup.IsConvexLatticeSubgroup E I.toAddSubgroup

/-- Definitional unfolding of `Submodule.IsRieszIdeal`. -/
lemma isRieszIdeal_def {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {I : Submodule ℝ E} :
    IsRieszIdeal E I ↔ AddSubgroup.IsConvexLatticeSubgroup E I.toAddSubgroup :=
  ⟨fun h ↦ h.toIsConvexLatticeSubgroup, fun h ↦ { toIsConvexLatticeSubgroup := h }⟩

/-- Unfolding characterization of `Submodule.IsRieszIdeal`. -/
@[simp, grind =]
theorem isRieszIdeal_iff {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {I : Submodule ℝ E} :
    IsRieszIdeal E I ↔ AddSubgroup.IsConvexLatticeSubgroup E I.toAddSubgroup :=
  isRieszIdeal_def

/-- Solidness characterization of a Riesz ideal in an ordered Riesz space. -/
theorem isRieszIdeal_iff_abs_le {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] {I : Submodule ℝ E} :
    IsRieszIdeal E I ↔ ∀ ⦃x y : E⦄, |x| ≤ |y| → y ∈ I → x ∈ I :=
  isRieszIdeal_iff.trans AddSubgroup.isConvexLatticeSubgroup_iff_abs_le

namespace IsRieszIdeal

section BasicOps
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
  {I : Submodule ℝ E} [hI : IsRieszIdeal E I]

/-- A Riesz ideal is closed under binary suprema. -/
theorem sup_mem {a b : E} (ha : a ∈ I) (hb : b ∈ I) : a ⊔ b ∈ I :=
  hI.sup_mem' ha hb

/-- A Riesz ideal is order-convex on the nonnegative cone. -/
theorem mem_of_nonneg_of_le {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  hI.mem_of_nonneg_of_le' hx hxy hy

/-- A Riesz ideal is closed under positive parts. -/
theorem posPart_mem {a : E} (ha : a ∈ I) : a⁺ ∈ I :=
  sup_mem ha I.zero_mem

/-- A Riesz ideal is closed under negative parts. -/
theorem negPart_mem {a : E} (ha : a ∈ I) : a⁻ ∈ I :=
  sup_mem (I.neg_mem ha) I.zero_mem

/-- A Riesz ideal is closed under absolute values. -/
theorem abs_mem {a : E} (ha : a ∈ I) : |a| ∈ I :=
  sup_mem ha (I.neg_mem ha)

end BasicOps

section OrderedOps
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  {I : Submodule ℝ E} [hI : IsRieszIdeal E I]

/-- A Riesz ideal in an ordered Riesz space is closed under binary infima. -/
theorem inf_mem {a b : E} (ha : a ∈ I) (hb : b ∈ I) : a ⊓ b ∈ I := by
  have hconv : AddSubgroup.IsConvexLatticeSubgroup E I.toAddSubgroup := hI.toIsConvexLatticeSubgroup
  exact hconv.inf_mem ha hb

/-- Solidness of a Riesz ideal: `|x| ≤ |y|` and `y ∈ I` imply `x ∈ I`. -/
theorem mem_of_abs_le {x y : E} (hxy : |x| ≤ |y|) (hy : y ∈ I) : x ∈ I := by
  have hconv : AddSubgroup.IsConvexLatticeSubgroup E I.toAddSubgroup := hI.toIsConvexLatticeSubgroup
  exact hconv.mem_of_abs_le hxy hy

/-- An element belongs to a Riesz ideal iff its absolute value does. -/
@[simp]
theorem abs_mem_iff {a : E} : |a| ∈ I ↔ a ∈ I :=
  ⟨fun ha ↦ mem_of_abs_le (by rw [abs_abs]) ha, abs_mem⟩

end OrderedOps

end IsRieszIdeal

section RieszIdealInstances
variable (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- `⊥` is a Riesz ideal. -/
instance instIsRieszIdealBot : IsRieszIdeal E (⊥ : Submodule ℝ E) :=
  { toIsConvexLatticeSubgroup := AddSubgroup.instIsConvexLatticeSubgroupBot E }

/-- `⊤` is a Riesz ideal. -/
instance instIsRieszIdealTop : IsRieszIdeal E (⊤ : Submodule ℝ E) :=
  { toIsConvexLatticeSubgroup := AddSubgroup.instIsConvexLatticeSubgroupTop E }

variable {E}

/-- Binary intersection `I ⊓ J` of two Riesz ideals is a Riesz ideal. -/
instance instIsRieszIdealInf (I J : Submodule ℝ E) [hI : IsRieszIdeal E I] [hJ : IsRieszIdeal E J] :
    IsRieszIdeal E (I ⊓ J) where
  sup_mem' _ _ ha hb := ⟨hI.sup_mem ha.1 hb.1, hJ.sup_mem ha.2 hb.2⟩
  mem_of_nonneg_of_le' _ _ hx hxy hy :=
    ⟨hI.mem_of_nonneg_of_le hx hxy hy.1, hJ.mem_of_nonneg_of_le hx hxy hy.2⟩

/-- Arbitrary intersection `sInf S` of Riesz ideals is a Riesz ideal. -/
theorem instIsRieszIdealSInf (S : Set (Submodule ℝ E)) (hS : ∀ I ∈ S, IsRieszIdeal E I) :
    IsRieszIdeal E (sInf S) where
  sup_mem' _ _ ha hb := mem_sInf.mpr fun I hI ↦
    (hS I hI).sup_mem (mem_sInf.mp ha I hI) (mem_sInf.mp hb I hI)
  mem_of_nonneg_of_le' _ _ hx hxy hy := mem_sInf.mpr fun I hI ↦
    (hS I hI).mem_of_nonneg_of_le hx hxy (mem_sInf.mp hy I hI)

/-- Indexed intersection `⨅ i, I i` of Riesz ideals is a Riesz ideal. -/
instance instIsRieszIdealISinf {ι : Type*} (I : ι → Submodule ℝ E)
    [hI : ∀ i, IsRieszIdeal E (I i)] :
    IsRieszIdeal E (⨅ i, I i) where
  sup_mem' _ _ ha hb := (Submodule.mem_iInf I).mpr fun i ↦
    (hI i).sup_mem ((Submodule.mem_iInf I).mp ha i) ((Submodule.mem_iInf I).mp hb i)
  mem_of_nonneg_of_le' _ _ hx hxy hy := (Submodule.mem_iInf I).mpr fun i ↦
    (hI i).mem_of_nonneg_of_le hx hxy ((Submodule.mem_iInf I).mp hy i)

end RieszIdealInstances

/-- A Riesz ideal `B` of a lattice-ordered real vector space `E` is a *band* if it is closed
under existing least upper bounds (`IsLUB`) of nonempty subsets of nonnegative elements of `B`. -/
class IsBand (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    (B : Submodule ℝ E) : Prop extends IsRieszIdeal E B where
  /-- Closure under existing suprema of nonempty subsets in the positive cone of `B`. -/
  lub_mem' : ∀ ⦃S : Set E⦄ ⦃x : E⦄,
    S.Nonempty → (∀ s ∈ S, 0 ≤ s) → (∀ s ∈ S, s ∈ B) → IsLUB S x → x ∈ B

/-- Definitional unfolding of `Submodule.IsBand`. -/
lemma isBand_def {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {B : Submodule ℝ E} :
    IsBand E B ↔ IsRieszIdeal E B ∧
      ∀ ⦃S : Set E⦄ ⦃x : E⦄,
        S.Nonempty → (∀ s ∈ S, 0 ≤ s) → (∀ s ∈ S, s ∈ B) → IsLUB S x → x ∈ B :=
  ⟨fun h ↦ ⟨h.toIsRieszIdeal, h.lub_mem'⟩,
   fun ⟨hI, hlub⟩ ↦ { toIsRieszIdeal := hI, lub_mem' := hlub }⟩

/-- Unfolding characterization of `Submodule.IsBand`. -/
theorem isBand_iff {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {B : Submodule ℝ E} :
    IsBand E B ↔ IsRieszIdeal E B ∧
      ∀ ⦃S : Set E⦄ ⦃x : E⦄,
        S.Nonempty → (∀ s ∈ S, 0 ≤ s) → (∀ s ∈ S, s ∈ B) → IsLUB S x → x ∈ B :=
  isBand_def

/-- A band contains the least upper bound of any nonempty subset of its positive cone. -/
theorem IsBand.lub_mem {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {B : Submodule ℝ E} [hB : IsBand E B] {S : Set E} {x : E}
    (hne : S.Nonempty) (hnonneg : ∀ s ∈ S, 0 ≤ s) (hmem : ∀ s ∈ S, s ∈ B) (hlub : IsLUB S x) :
    x ∈ B :=
  hB.lub_mem' hne hnonneg hmem hlub

section BandInstances
variable (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- `⊥` is a band. -/
instance instIsBandBot : IsBand E (⊥ : Submodule ℝ E) where
  lub_mem' {_ x} hne hnonneg hmem hlub := by
    obtain ⟨s₀, hs₀⟩ := hne
    have hx0 : 0 ≤ x := (hnonneg s₀ hs₀).trans (hlub.1 hs₀)
    have h0ub : (0 : E) ∈ upperBounds _ := fun s hs ↦ by
      have hs0 : s = 0 := (Submodule.mem_bot ℝ).mp (hmem s hs)
      exact hs0.le
    rw [Submodule.mem_bot]
    exact le_antisymm (hlub.2 h0ub) hx0

/-- `⊤` is a band. -/
instance instIsBandTop : IsBand E (⊤ : Submodule ℝ E) where
  lub_mem' {_ _} _ _ _ _ := trivial

variable {E}

/-- Binary intersection `B₁ ⊓ B₂` of two bands is a band. -/
instance instIsBandInf (B₁ B₂ : Submodule ℝ E) [hB₁ : IsBand E B₁] [hB₂ : IsBand E B₂] :
    IsBand E (B₁ ⊓ B₂) where
  lub_mem' {_ _} hne hnonneg hmem hlub :=
    ⟨hB₁.lub_mem hne hnonneg (fun s hs ↦ (hmem s hs).1) hlub,
     hB₂.lub_mem hne hnonneg (fun s hs ↦ (hmem s hs).2) hlub⟩

/-- Arbitrary intersection `sInf S` of bands is a band. -/
theorem instIsBandSInf (S : Set (Submodule ℝ E)) (hS : ∀ B ∈ S, IsBand E B) :
    IsBand E (sInf S) where
  __ := instIsRieszIdealSInf S fun B hB ↦ (hS B hB).toIsRieszIdeal
  lub_mem' {_ _} hne hnonneg hmem hlub := mem_sInf.mpr fun B hB ↦
    (hS B hB).lub_mem hne hnonneg (fun s hs ↦ mem_sInf.mp (hmem s hs) B hB) hlub

/-- Indexed intersection `⨅ i, B i` of bands is a band. -/
instance instIsBandIInf {ι : Type*} (B : ι → Submodule ℝ E) [hB : ∀ i, IsBand E (B i)] :
    IsBand E (⨅ i, B i) where
  lub_mem' {_ _} hne hnonneg hmem hlub := (Submodule.mem_iInf B).mpr fun i ↦
    (hB i).lub_mem hne hnonneg (fun s hs ↦ (Submodule.mem_iInf B).mp (hmem s hs) i) hlub

end BandInstances

section ConcreteBandWitnesses

/-- The trivial submodule `⊥` is a band in `ℝ`. -/
theorem isBand_bot_real : IsBand ℝ (⊥ : Submodule ℝ ℝ) := inferInstance

/-- The improper submodule `⊤` is a band in `ℝ`. -/
theorem isBand_top_real : IsBand ℝ (⊤ : Submodule ℝ ℝ) := inferInstance

/-- On `ℝ`, the bands are precisely `⊥` and `⊤`. -/
theorem isBand_iff_eq_bot_or_eq_top_real (B : Submodule ℝ ℝ) :
    IsBand ℝ B ↔ B = ⊥ ∨ B = ⊤ := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hB : B = ⊥
    · exact Or.inl hB
    · refine Or.inr (eq_top_iff.mpr fun y _ ↦ ?_)
      have hex : ∃ x ∈ B, x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hB (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℝ).mpr (hall x hx))
      obtain ⟨x, hxB, hx0⟩ := hex
      have hsmul : (y * x⁻¹) • x ∈ B := B.smul_mem (y * x⁻¹) hxB
      have heq : (y * x⁻¹) • x = y := by
        rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      rwa [heq] at hsmul
  · rcases h with rfl | rfl
    · exact isBand_bot_real
    · exact isBand_top_real

/-- The nonnegative half-line `{x : ℝ | 0 ≤ x}` is not the carrier of any band in `ℝ`. -/
theorem not_isBand_nonneg_real :
    ¬ ∃ (B : Submodule ℝ ℝ), IsBand ℝ B ∧ (B : Set ℝ) = {x : ℝ | 0 ≤ x} := by
  rintro ⟨B, _, hB⟩
  have h1 : (1 : ℝ) ∈ (B : Set ℝ) := by rw [hB]; exact zero_le_one
  have hneg1 : (-1 : ℝ) ∈ (B : Set ℝ) := B.neg_mem h1
  rw [hB] at hneg1
  exact not_le_of_gt (by norm_num : (-1 : ℝ) < 0) hneg1

/-- The diagonal line `span {(1, 1)}` is not a Riesz ideal in `ℝ × ℝ`. -/
theorem not_isRieszIdeal_diag_real_prod :
    ¬ IsRieszIdeal (ℝ × ℝ) (Submodule.span ℝ {((1 : ℝ), (1 : ℝ))}) := by
  intro hI
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ Submodule.span ℝ {((1 : ℝ), (1 : ℝ))} :=
    Submodule.subset_span (Set.mem_singleton _)
  have h0le : ((0 : ℝ), (0 : ℝ)) ≤ ((1 : ℝ), (0 : ℝ)) := ⟨zero_le_one, le_rfl⟩
  have hle1 : ((1 : ℝ), (0 : ℝ)) ≤ ((1 : ℝ), (1 : ℝ)) := ⟨le_rfl, zero_le_one⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ Submodule.span ℝ {((1 : ℝ), (1 : ℝ))} :=
    hI.mem_of_nonneg_of_le h0le hle1 h11
  rw [Submodule.mem_span_singleton] at h10
  obtain ⟨r, hr⟩ := h10
  have hr1 : r = 1 := by simpa using congrArg Prod.fst hr
  have hr2 : r = 0 := by simpa using congrArg Prod.snd hr
  subst hr1; norm_num at hr2

/-- The diagonal line `span {(1, 1)}` is not a band in `ℝ × ℝ`. -/
theorem not_isBand_diag_real_prod :
    ¬ IsBand (ℝ × ℝ) (Submodule.span ℝ {((1 : ℝ), (1 : ℝ))}) :=
  fun hB ↦ not_isRieszIdeal_diag_real_prod hB.toIsRieszIdeal

/-- The Riesz ideal of finitely supported real sequences in `ℕ → ℝ`. -/
@[expose]
def finsuppRealSubmodule : Submodule ℝ (ℕ → ℝ) where
  carrier := {f : ℕ → ℝ | Set.Finite (Function.support f)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (hf.union hg).subset (Function.support_add f g)
  smul_mem' r {f} hf := hf.subset fun n hn ↦ by
    rw [Function.mem_support] at hn ⊢
    intro hfn
    apply hn
    simp [hfn]

/-- `finsuppRealSubmodule` is a Riesz ideal in `ℕ → ℝ`. -/
theorem isRieszIdeal_finsupp_nat_real :
    IsRieszIdeal (ℕ → ℝ) finsuppRealSubmodule where
  sup_mem' f g hf hg := (hf.union hg).subset fun n hn ↦ by
    rw [Function.mem_support, Pi.sup_apply] at hn
    by_contra hnot
    rw [Set.mem_union, Function.mem_support, Function.mem_support, not_or,
      not_not, not_not] at hnot
    simp [hnot.1, hnot.2] at hn
  mem_of_nonneg_of_le' f g hf hfg hg := hg.subset fun n hn ↦ by
    rw [Function.mem_support] at hn ⊢
    intro hgn
    have h0 : f n = 0 := le_antisymm ((hfg n).trans_eq hgn) (hf n)
    exact hn h0

/-- `finsuppRealSubmodule` is not a band in `ℕ → ℝ`: the truncations `s n = 𝟏_{[0, n]}` have
least upper bound `fun _ ↦ 1`, which has infinite support. -/
theorem not_isBand_finsupp_nat_real :
    ¬ IsBand (ℕ → ℝ) finsuppRealSubmodule := by
  intro hB
  let s : ℕ → ℕ → ℝ := fun n k ↦ if k ≤ n then 1 else 0
  have hne : (Set.range s).Nonempty := ⟨s 0, 0, rfl⟩
  have hnonneg : ∀ f ∈ Set.range s, 0 ≤ f := by
    rintro _ ⟨n, rfl⟩ k; dsimp [s]; split_ifs <;> norm_num
  have hmem : ∀ f ∈ Set.range s, f ∈ finsuppRealSubmodule := by
    rintro _ ⟨n, rfl⟩
    refine (Finset.finite_toSet (Finset.range (n + 1))).subset fun k hk ↦ ?_
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp [s] at hk
    by_contra hlt
    push Not at hlt
    have hnotle : ¬ k ≤ n := by omega
    simp [hnotle] at hk
  have hlub : IsLUB (Set.range s) (fun _ ↦ (1 : ℝ)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ k; dsimp [s]; split_ifs <;> norm_num
    · intro u hu k
      have hk : s k k ≤ u k := hu ⟨k, rfl⟩ k
      simpa [s] using hk
  have hconst : (fun _ : ℕ ↦ (1 : ℝ)) ∈ finsuppRealSubmodule :=
    hB.lub_mem hne hnonneg hmem hlub
  have hsupp : Function.support (fun _ : ℕ ↦ (1 : ℝ)) = Set.univ := by
    ext k; simp
  change Set.Finite (Function.support (fun _ : ℕ ↦ (1 : ℝ))) at hconst
  rw [hsupp] at hconst
  exact Set.infinite_univ hconst

end ConcreteBandWitnesses

end RieszIdealAndBandDefs

section Polars

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

omit [Module ℝ E] [PosSMulMono ℝ E] in
private lemma eq_zero_of_abs_eq_zero {x : E} (hx : |x| = 0) : x = 0 := by
  have hpos : x⁺ = 0 :=
    le_antisymm ((sup_le (le_abs_self x) (abs_nonneg x)).trans_eq hx) (posPart_nonneg x)
  have hneg : x⁻ = 0 :=
    le_antisymm ((sup_le (neg_le_abs x) (abs_nonneg x)).trans_eq hx) (negPart_nonneg x)
  rw [← posPart_sub_negPart x, hpos, hneg, sub_zero]

private lemma abs_smul_le_nsmul_abs (r : ℝ) (x : E) :
    ∃ n : ℕ, |r • x| ≤ n • |x| := by
  have habs_smul : |r • x| ≤ |r| • |x| := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
      exact sup_le (smul_le_smul_of_nonneg_left (le_abs_self x) hr)
        (by rw [← smul_neg]; exact smul_le_smul_of_nonneg_left (neg_le_abs x) hr)
    · rw [abs_of_nonpos hr]
      refine sup_le ?_ ?_
      · have h1 : r • x ≤ (-r) • (-x) := by
          rw [neg_smul, smul_neg, neg_neg]
        exact h1.trans (smul_le_smul_of_nonneg_left (neg_le_abs x) (neg_nonneg.mpr hr))
      · rw [← neg_smul]
        exact smul_le_smul_of_nonneg_left (le_abs_self x) (neg_nonneg.mpr hr)
  obtain ⟨n, hn⟩ := exists_nat_ge |r|
  refine ⟨n, habs_smul.trans ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ n |x|]
  exact smul_le_smul_of_nonneg_right hn (abs_nonneg x)

/-- Disjoint complement (polar) `{x : E | ∀ y ∈ S, |x| ⊓ |y| = 0}` of a subset `S : Set E`
as a real submodule of `E`. -/
@[expose]
def setPolar (S : Set E) : Submodule ℝ E where
  carrier := {x : E | ∀ y ∈ S, |x| ⊓ |y| = 0}
  zero_mem' := (AddSubgroup.polar S).zero_mem'
  add_mem' := (AddSubgroup.polar S).add_mem'
  smul_mem' r {x} hx := by
    obtain ⟨n, hn⟩ := abs_smul_le_nsmul_abs r x
    have hconv : AddSubgroup.IsConvexLatticeSubgroup E (AddSubgroup.polar S) :=
      AddSubgroup.instIsConvexLatticeSubgroupPolar S
    have hnx : n • x ∈ AddSubgroup.polar S := (AddSubgroup.polar S).nsmul_mem hx n
    rw [← abs_nsmul_of_addGroup n x] at hn
    exact hconv.mem_of_abs_le hn hnx

/-- Definitional unfolding of `Submodule.setPolar`. -/
lemma setPolar_def (S : Set E) :
    setPolar S =
      { carrier := {x : E | ∀ y ∈ S, |x| ⊓ |y| = 0}
        zero_mem' := (AddSubgroup.polar S).zero_mem'
        add_mem' := (AddSubgroup.polar S).add_mem'
        smul_mem' := (setPolar S).smul_mem' } := rfl

/-- Membership characterization of `Submodule.setPolar S`. -/
theorem mem_setPolar_iff {S : Set E} {x : E} :
    x ∈ setPolar S ↔ ∀ y ∈ S, |x| ⊓ |y| = 0 := Iff.rfl

/-- The underlying additive subgroup of `Submodule.setPolar S` equals `AddSubgroup.polar S`. -/
lemma toAddSubgroup_setPolar (S : Set E) :
    (setPolar S).toAddSubgroup = AddSubgroup.polar S := rfl

/-- Every subset polar `Submodule.setPolar S` is a Riesz ideal. -/
instance instIsRieszIdealSetPolar (S : Set E) : IsRieszIdeal E (setPolar S) :=
  { toIsConvexLatticeSubgroup := AddSubgroup.instIsConvexLatticeSubgroupPolar S }

/-- Every subset polar `Submodule.setPolar S` is a band. -/
instance instIsBandSetPolar (S : Set E) : IsBand E (setPolar S) where
  lub_mem' {S₀ x} hne hnonneg hmem hlub := by
    obtain ⟨s₀, hs₀⟩ := hne
    have hx0 : 0 ≤ x := (hnonneg s₀ hs₀).trans (hlub.1 hs₀)
    rw [mem_setPolar_iff]
    intro y hy
    rw [abs_of_nonneg hx0]
    set d : E := x ⊓ |y|
    have hd0 : 0 ≤ d := le_inf hx0 (abs_nonneg y)
    have hdx : d ≤ x := inf_le_left
    have hdy : d ≤ |y| := inf_le_right
    have hub : x - d ∈ upperBounds S₀ := by
      intro s hs
      have hs0 : 0 ≤ s := hnonneg s hs
      have hsx : s ≤ x := hlub.1 hs
      have hsy : s ⊓ |y| = 0 := by
        have hsm := mem_setPolar_iff.mp (hmem s hs) y hy
        rwa [abs_of_nonneg hs0] at hsm
      have hsd : s ⊓ d = 0 :=
        le_antisymm ((inf_le_inf_left s hdy).trans_eq hsy) (le_inf hs0 hd0)
      have hadd : s + d ≤ x := by
        rw [add_eq_sup_of_inf_eq_zero hsd]
        exact sup_le hsx hdx
      exact le_sub_iff_add_le.mpr hadd
    have hle : x ≤ x - d := hlub.2 hub
    have hdle0 : d ≤ 0 := by
      have h1 : x + d ≤ x := by simpa [sub_add_cancel] using add_le_add_left hle d
      exact (add_le_iff_nonpos_right x).mp h1
    exact le_antisymm hdle0 hd0

/-- `Submodule.setPolar` is antitone (`S ⊆ T → setPolar T ≤ setPolar S`). -/
theorem setPolar_anti : Antitone (setPolar (E := E)) :=
  fun _ _ hST _ hx y hy ↦ hx y (hST hy)

/-- Every subset `S` is contained in its double polar `setPolar (setPolar S)`. -/
theorem subset_setPolar_setPolar (S : Set E) :
    S ⊆ (setPolar (setPolar S : Set E) : Set E) :=
  AddSubgroup.subset_polar_polar S

/-- Triple-polar law for subsets: `setPolar (setPolar (setPolar S)) = setPolar S`. -/
@[simp]
theorem setPolar_setPolar_setPolar (S : Set E) :
    setPolar (setPolar (setPolar S : Set E) : Set E) = setPolar S :=
  Submodule.toAddSubgroup_injective (AddSubgroup.polar_polar_polar S)

/-- Disjoint complement (polar) `I⊥ = {x : E | ∀ y ∈ I, |x| ⊓ |y| = 0}` of a submodule
`I : Submodule ℝ E`. -/
@[expose]
def polar (I : Submodule ℝ E) : Submodule ℝ E :=
  setPolar (I : Set E)

/-- Definitional unfolding of `Submodule.polar`. -/
lemma polar_def (I : Submodule ℝ E) : I.polar = setPolar (I : Set E) := rfl

/-- Membership characterization of `Submodule.polar I`. -/
theorem mem_polar_iff {I : Submodule ℝ E} {x : E} :
    x ∈ I.polar ↔ ∀ y ∈ I, |x| ⊓ |y| = 0 := Iff.rfl

/-- The underlying additive subgroup of `I.polar` equals `AddSubgroup.polar (I : Set E)`. -/
lemma toAddSubgroup_polar (I : Submodule ℝ E) :
    I.polar.toAddSubgroup = AddSubgroup.polar (I : Set E) := rfl

/-- Every submodule polar `I.polar` is a Riesz ideal. -/
instance instIsRieszIdealPolar (I : Submodule ℝ E) : IsRieszIdeal E I.polar :=
  instIsRieszIdealSetPolar (I : Set E)

/-- Every submodule polar `I.polar` is a band. -/
instance instIsBandPolar (I : Submodule ℝ E) : IsBand E I.polar :=
  instIsBandSetPolar (I : Set E)

/-- `Submodule.polar` is antitone (`I ≤ J → J.polar ≤ I.polar`). -/
theorem polar_anti : Antitone (polar (E := E)) :=
  fun _ _ hIJ ↦ setPolar_anti hIJ

/-- Every submodule `I` is contained in its double polar `I.polar.polar`. -/
theorem le_polar_polar (I : Submodule ℝ E) : I ≤ I.polar.polar :=
  subset_setPolar_setPolar (I : Set E)

/-- Carrier inclusion `I ⊆ I.polar.polar`. -/
theorem subset_polar_polar (I : Submodule ℝ E) :
    (I : Set E) ⊆ (I.polar.polar : Set E) :=
  subset_setPolar_setPolar (I : Set E)

/-- Triple-polar law: `I.polar.polar.polar = I.polar` for every `I : Submodule ℝ E`. -/
@[simp]
theorem polar_polar_polar (I : Submodule ℝ E) : I.polar.polar.polar = I.polar :=
  setPolar_setPolar_setPolar (I : Set E)

/-- Every submodule `I` and its polar `I.polar` are disjoint (`I ⊓ I.polar = ⊥`). -/
theorem disjoint_polar (I : Submodule ℝ E) : Disjoint I I.polar := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hxI, hxP⟩ := Submodule.mem_inf.mp hx
  have h0 := hxP x hxI
  rw [inf_idem] at h0
  exact eq_zero_of_abs_eq_zero h0

/-- Intersection of `I` and `I.polar` is `⊥`. -/
theorem inf_polar_eq_bot (I : Submodule ℝ E) : I ⊓ I.polar = ⊥ :=
  (disjoint_polar I).eq_bot

/-- The polar of `⊥` is `⊤`. -/
@[simp]
theorem polar_bot : (⊥ : Submodule ℝ E).polar = ⊤ := by
  rw [eq_top_iff]
  intro x _ y hy
  rw [SetLike.mem_coe, mem_bot] at hy
  simp [hy, abs_nonneg x]

/-- The polar of `⊤` is `⊥`. -/
@[simp]
theorem polar_top : (⊤ : Submodule ℝ E).polar = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h0 := hx x trivial
  rw [inf_idem] at h0
  exact eq_zero_of_abs_eq_zero h0

/-- The polar of an indexed supremum equals the indexed infimum of the polars:
`(⨆ i, I i).polar = ⨅ i, (I i).polar`. -/
theorem polar_iSup_eq_iInf_polar {ι : Type*} (I : ι → Submodule ℝ E) :
    (⨆ i, I i).polar = ⨅ i, (I i).polar := by
  apply le_antisymm
  · exact le_iInf fun i ↦ polar_anti (le_iSup I i)
  · set J := ⨅ i, (I i).polar
    have hsup : (⨆ i, I i) ≤ J.polar :=
      iSup_le fun i ↦ (le_polar_polar (I i)).trans (polar_anti (iInf_le _ i))
    exact (le_polar_polar J).trans (polar_anti hsup)

/-- The polar of a binary supremum equals the binary infimum of the polars:
`(I ⊔ J).polar = I.polar ⊓ J.polar`. -/
theorem polar_sup_eq_inf_polar (I J : Submodule ℝ E) :
    (I ⊔ J).polar = I.polar ⊓ J.polar := by
  apply le_antisymm
  · exact le_inf (polar_anti le_sup_left) (polar_anti le_sup_right)
  · set K := I.polar ⊓ J.polar
    have hsup : I ⊔ J ≤ K.polar :=
      sup_le ((le_polar_polar I).trans (polar_anti inf_le_left))
        ((le_polar_polar J).trans (polar_anti inf_le_right))
    exact (le_polar_polar K).trans (polar_anti hsup)

end Polars

section ArchimedeanDoublePolar

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [Archimedean E]

private lemma mem_band_of_nonneg_of_mem_polar_polar
    (B : Submodule ℝ E) [hB : IsBand E B] {x : E} (hx0 : 0 ≤ x) (hxPP : x ∈ B.polar.polar) :
    x ∈ B := by
  let S : Set E := {y : E | y ∈ B ∧ 0 ≤ y ∧ y ≤ x}
  have hne : S.Nonempty := ⟨0, B.zero_mem, le_rfl, hx0⟩
  have hnonneg : ∀ s ∈ S, 0 ≤ s := fun _ hs ↦ hs.2.1
  have hmem : ∀ s ∈ S, s ∈ B := fun _ hs ↦ hs.1
  have hlub : IsLUB S x := by
    refine ⟨fun _ hs ↦ hs.2.2, fun z hz ↦ ?_⟩
    set z' : E := x ⊓ z
    set u : E := x - z'
    have hz'x : z' ≤ x := inf_le_left
    have hu0 : 0 ≤ u := sub_nonneg.mpr hz'x
    have hz0 : 0 ≤ z := hz ⟨B.zero_mem, le_rfl, hx0⟩
    have hz'0 : 0 ≤ z' := le_inf hx0 hz0
    have hux : u ≤ x := sub_le_self x hz'0
    have huP : u ∈ B.polar := by
      rw [mem_polar_iff]
      intro b hb
      have hb_abs : |b| ∈ B := hB.toIsRieszIdeal.abs_mem hb
      rw [abs_of_nonneg hu0]
      set v : E := u ⊓ |b|
      have hv0 : 0 ≤ v := le_inf hu0 (abs_nonneg b)
      have hvB : v ∈ B := hB.toIsRieszIdeal.mem_of_nonneg_of_le hv0 inf_le_right hb_abs
      have hnsmul : ∀ n : ℕ, n • v ≤ x := by
        intro n
        induction n with
        | zero => simpa using hx0
        | succ n ih =>
          have hnS : n • v ∈ S := ⟨B.nsmul_mem hvB n, nsmul_nonneg hv0 n, ih⟩
          have hnz' : n • v ≤ z' := le_inf ih (hz hnS)
          have hvu : v ≤ u := inf_le_left
          rw [succ_nsmul]
          calc n • v + v ≤ z' + u := add_le_add hnz' hvu
            _ = x := add_sub_cancel z' x
      by_contra hv_ne
      have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_ne)
      obtain ⟨n, hn⟩ := Archimedean.arch x hv_pos
      have hsucc := hnsmul (n + 1)
      rw [succ_nsmul] at hsucc
      exact not_le_of_gt (lt_add_of_pos_right (n • v) hv_pos) (hsucc.trans hn)
    have hxu0 : |x| ⊓ |u| = 0 := hxPP u huP
    rw [abs_of_nonneg hx0, abs_of_nonneg hu0, inf_eq_right.mpr hux] at hxu0
    have hxz' : x = z' := sub_eq_zero.mp hxu0
    exact hxz'.le.trans inf_le_right
  exact hB.lub_mem hne hnonneg hmem hlub

/-- **Archimedean Double Polar Theorem**: in an Archimedean Riesz space `E`, every band `B`
coincides with its double polar `B.polar.polar`. -/
theorem polar_polar_eq_self (B : Submodule ℝ E) [hB : IsBand E B] :
    B.polar.polar = B := by
  apply le_antisymm _ (le_polar_polar B)
  intro x hx
  have hpos : x⁺ ∈ B :=
    mem_band_of_nonneg_of_mem_polar_polar B (posPart_nonneg x)
      ((instIsRieszIdealPolar B.polar).posPart_mem hx)
  have hneg : x⁻ ∈ B :=
    mem_band_of_nonneg_of_mem_polar_polar B (negPart_nonneg x)
      ((instIsRieszIdealPolar B.polar).negPart_mem hx)
  rw [← posPart_sub_negPart x]
  exact B.sub_mem hpos hneg

/-- Every indexed infimum of bands `(⨅ i, B i)` in an Archimedean Riesz space equals the polar
of the supremum of their polars `(⨆ i, (B i).polar).polar`. -/
theorem iInf_eq_polar_iSup_polar {ι : Type*} (B : ι → Submodule ℝ E) [∀ i, IsBand E (B i)] :
    (⨅ i, B i) = (⨆ i, (B i).polar).polar := by
  calc (⨅ i, B i) = ⨅ i, (B i).polar.polar := by
        refine iInf_congr fun i ↦ (polar_polar_eq_self (B i)).symm
    _ = (⨆ i, (B i).polar).polar := (polar_iSup_eq_iInf_polar fun i ↦ (B i).polar).symm

/-- **Band Intersection–Sum Polarity**: for any family `(B i)` of bands in an Archimedean
Riesz space `E`, `(⨅ i, B i).polar = (⨆ i, (B i).polar).polar.polar`. -/
theorem polar_iInf_eq_polar_polar_iSup {ι : Type*} (B : ι → Submodule ℝ E)
    [∀ i, IsBand E (B i)] :
    (⨅ i, B i).polar = (⨆ i, (B i).polar).polar.polar := by
  rw [iInf_eq_polar_iSup_polar]

end ArchimedeanDoublePolar

end Submodule

namespace Order

/-- A subset `S` of a preordered additive monoid `E` is *order-dense* (in the positive cone) if
every strictly positive element `0 < x` dominates some strictly positive element `0 < y ≤ x`
lying in `S`. -/
@[expose]
def IsOrderDense {E : Type*} [AddZeroClass E] [Preorder E] (S : Set E) : Prop :=
  ∀ ⦃x : E⦄, 0 < x → ∃ y ∈ S, 0 < y ∧ y ≤ x

/-- Definitional unfolding of `Order.IsOrderDense`. -/
lemma isOrderDense_def {E : Type*} [AddZeroClass E] [Preorder E] {S : Set E} :
    IsOrderDense S ↔ ∀ ⦃x : E⦄, 0 < x → ∃ y ∈ S, 0 < y ∧ y ≤ x := Iff.rfl

/-- Unfolding characterization of `Order.IsOrderDense`. -/
theorem isOrderDense_iff {E : Type*} [AddZeroClass E] [Preorder E] {S : Set E} :
    IsOrderDense S ↔ ∀ ⦃x : E⦄, 0 < x → ∃ y ∈ S, 0 < y ∧ y ≤ x := Iff.rfl

/-- The whole space `Set.univ` is order-dense. -/
theorem isOrderDense_univ (E : Type*) [AddZeroClass E] [Preorder E] :
    IsOrderDense (Set.univ : Set E) :=
  fun x hx ↦ ⟨x, trivial, hx, le_rfl⟩

/-- Order-density is monotone under set inclusion. -/
theorem IsOrderDense.mono {E : Type*} [AddZeroClass E] [Preorder E] {S T : Set E}
    (hST : S ⊆ T) (hS : IsOrderDense S) : IsOrderDense T := by
  intro x hx
  obtain ⟨y, hyS, hy0, hyx⟩ := hS hx
  exact ⟨y, hST hyS, hy0, hyx⟩

end Order

namespace Submodule

section OrderDensePolar

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- A Riesz ideal `I` in a Riesz space `E` is order-dense iff its polar `I.polar` is `⊥`. -/
theorem isOrderDense_iff_polar_eq_bot (I : Submodule ℝ E) [hI : IsRieszIdeal E I] :
    Order.IsOrderDense (I : Set E) ↔ I.polar = ⊥ := by
  refine ⟨fun hdense ↦ ?_, fun hbot ↦ ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    have habs_pos : 0 < |x| :=
      lt_of_le_of_ne (abs_nonneg x) fun heq ↦ hx0 (eq_zero_of_abs_eq_zero heq.symm)
    obtain ⟨y, hyI, hy_pos, hy_le⟩ := hdense habs_pos
    have horth : |x| ⊓ |y| = 0 := hx y hyI
    rw [abs_of_nonneg hy_pos.le, inf_eq_right.mpr hy_le] at horth
    exact hy_pos.ne' horth
  · intro x hx
    by_contra hnone
    push Not at hnone
    have hxP : x ∈ I.polar := by
      rw [mem_polar_iff]
      intro y hy
      rw [abs_of_nonneg hx.le]
      set d : E := x ⊓ |y|
      have hd0 : 0 ≤ d := le_inf hx.le (abs_nonneg y)
      have hdI : d ∈ I := hI.mem_of_nonneg_of_le hd0 inf_le_right (hI.abs_mem hy)
      have hd_not_pos : ¬ 0 < d := fun hpos ↦ hnone d hdI hpos inf_le_left
      by_contra hd_ne
      exact hd_not_pos (lt_of_le_of_ne hd0 (Ne.symm hd_ne))
    rw [hbot, mem_bot] at hxP
    exact hx.ne' hxP

/-- In an Archimedean Riesz space `E`, a band `B` is order-dense iff `B = ⊤`. -/
theorem isOrderDense_iff_eq_top [Archimedean E] (B : Submodule ℝ E) [hB : IsBand E B] :
    Order.IsOrderDense (B : Set E) ↔ B = ⊤ := by
  rw [isOrderDense_iff_polar_eq_bot B]
  refine ⟨fun hbot ↦ ?_, fun htop ↦ by rw [htop, polar_top]⟩
  calc B = B.polar.polar := (polar_polar_eq_self B).symm
    _ = (⊥ : Submodule ℝ E).polar := by rw [hbot]
    _ = ⊤ := polar_bot

/-- In an Archimedean Riesz space `E`, every proper band `B ≠ ⊤` has nontrivial polar
`B.polar ≠ ⊥`. -/
theorem polar_ne_bot_of_ne_top [Archimedean E] {B : Submodule ℝ E} [hB : IsBand E B]
    (hB_top : B ≠ ⊤) : B.polar ≠ ⊥ := by
  intro hbot
  apply hB_top
  calc B = B.polar.polar := (polar_polar_eq_self B).symm
    _ = (⊥ : Submodule ℝ E).polar := by rw [hbot]
    _ = ⊤ := polar_bot

end OrderDensePolar

end Submodule
