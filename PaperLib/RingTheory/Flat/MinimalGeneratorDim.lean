module

public import PaperLib.RingTheory.Coherent.Semihereditary
public import PaperLib.RingTheory.FinitisticDimension.WeakGlobalDimension
public import PaperLib.RingTheory.Flat.WeakGlobalDimension
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

import PaperLib.RingTheory.Flat.DualNumber
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Minimal Generating Sets of Modules and Weak Global Dimension At Most One

This module develops the theory of minimal generating sets of submodules and modules together with
homological characterizations of commutative rings of weak global dimension at most one, following
Jensen (1966), Rotman (1979), Rant (1980), and Glaz (1989).

First, for any semiring `R` and `R`-module `M`, we define minimal generating sets of submodules
(`Submodule.IsMinimalGenSet`, `Submodule.HasMinimalGeneratingSet`) and of modules
(`Module.IsMinimalGeneratingSet`, `Module.HasMinimalGeneratingSet`), establish elementwise
irredundancy (`x ∉ span (S \ {x})`), prove existence of minimal generating sets for finitely
generated submodules and arbitrary free modules, and prove Rotman's Lemma 4.43: over a local ring,
every linear syzygy of a minimal generating set has all coordinates in the maximal ideal.

Second, we establish retract monotonicity and converse dimension shifting for `Tor`-based flat
dimension in `ModuleCat.{u} R`, prove Rotman's Theorem 3.55 equational characterization of flat
quotients (`range f ⊓ (I • ⊤) = I • range f`), prove the ideal-flatness criterion for
`Ring.weakGlobalDimension R ≤ 1`, prove Jensen's theorem characterizing commutative rings of weak
global dimension at most one as reduced rings whose localizations at maximal ideals are valuation
rings (`PreValuationRing`), deduce `Ring.weakGlobalDimension R ≤ 1` for commutative semihereditary
rings, and prove localization monotonicity of weak global dimension.

Finally, we provide concrete benchmark witnesses: both `{1}` and `{2, 3}` are minimal generating
sets of `ℤ` over `ℤ` whereas `{1, 2}` is not, and `DualNumber ℚ` is a local `PreValuationRing` that
is not reduced and has `Ring.weakGlobalDimension (DualNumber ℚ) = ⊤`, witnessing the sharpness of
reducedness in Jensen's theorem.

## Main declarations

- `Submodule.IsMinimalGenSet`, `Submodule.HasMinimalGeneratingSet`,
  `Module.IsMinimalGeneratingSet`, `Module.HasMinimalGeneratingSet`: minimal generating sets of
  submodules and modules, irredundancy characterization, non-membership of `0`, and `LinearEquiv`
  invariance (`LinearEquiv.hasMinimalGeneratingSet_iff`).
- `Submodule.isMinimalGenSet_empty_bot`, `Submodule.hasMinimalGeneratingSet_bot`,
  `Submodule.FG.hasMinimalGeneratingSet`, `Module.Basis.isMinimalGenSet_range`,
  `Module.Free.hasMinimalGeneratingSet_top`: minimal generating sets for the zero submodule,
  finitely generated submodules, module bases, and arbitrary free modules.
- `Submodule.IsMinimalGenSet.apply_mem_maximalIdeal_of_mem_ker`,
  `Submodule.IsMinimalGenSet.ker_linearCombination_le_maximalIdeal_smul`: Rotman's
  Lemma 4.43 on syzygies of minimal generating sets over local rings.
- `ModuleCat.HasFlatDimensionLT.of_retract`, `ModuleCat.HasFlatDimensionLE.of_retract`,
  `ModuleCat.flatDimension_le_of_retract`,
  `CategoryTheory.ShortComplex.ShortExact.flat_X₁_of_flat_mid_of_flat_X₃`,
  `CategoryTheory.ShortComplex.ShortExact.hasFlatDimensionLE_X₁_of_flat_mid`: retract monotonicity
  and converse dimension shifting for `ModuleCat.flatDimension`.
- `Module.Flat.range_inf_ideal_smul_top_eq`, `Module.Flat.flat_iff_range_inf_ideal_smul_top_eq`,
  `Submodule.inf_ideal_smul_top_eq_of_flat_quotient`: Rotman's Theorem 3.55 equational criterion.
- `ModuleCat.one_lt_flatDimension_quotient_of_not_flat_ideal`,
  `Ring.one_lt_weakGlobalDimension_of_not_flat_ideal`,
  `Ring.weakGlobalDimension_le_one_iff_forall_ideal_flat`,
  `Ring.weakGlobalDimension_le_one_iff_forall_fg_ideal_flat`,
  `Ring.weakGlobalDimension_le_one_iff_preValuationRing_and_isReduced`,
  `Ring.IsSemihereditary.weakGlobalDimension_le_one`: ideal flatness criteria, Jensen's theorem,
  and weak global dimension bound for commutative semihereditary rings.
- `Ring.weakGlobalDimension_le_of_isLocalization`, `Ring.weakGlobalDimension_localization_le`:
  monotonicity of weak global dimension under localization.
- `Submodule.isMinimalGenSet_int_singleton_one`,
  `Submodule.isMinimalGenSet_int_pair_two_three`,
  `Submodule.not_isMinimalGenSet_int_pair_one_two`,
  `Ring.preValuationRing_dualNumber_field`, `Ring.not_isReduced_dualNumber`,
  `Ring.weakGlobalDimension_dualNumber`, `Ring.weakGlobalDimension_dualNumber_rat`: concrete
  benchmark and sharpness witnesses.

## References

- C. U. Jensen, *A remark on flat and projective modules*, Acta Math. Acad. Sci. Hungar. 17 (1966),
  115–123.
- J. J. Rotman, *An Introduction to Homological Algebra*, Academic Press, New York, 1979
  (Theorems 2.4 and 3.55, Lemma 4.43).
- W. H. Rant, *Minimally generated modules*, Canad. Math. Bull. 23 (1980), 103–105.
- S. Glaz, *Commutative Coherent Rings*, Lecture Notes in Math. 1371, Springer, Berlin, 1989.
-/

public section

universe u v

open CategoryTheory
open scoped TensorProduct

/-! ### Minimal Generating Sets of Submodules -/

namespace Submodule

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A subset `S ⊆ M` is a *minimal generating set* of an `R`-submodule `p : Submodule R M` if
`S ⊆ p`, `Submodule.span R S = p`, and no proper subset `T ⊂ S` spans `p`. -/
def IsMinimalGenSet (p : Submodule R M) (S : Set M) : Prop :=
  S ⊆ p ∧ Submodule.span R S = p ∧ ∀ T ⊂ S, Submodule.span R T ≠ p

/-- Definitional unfolding of `Submodule.IsMinimalGenSet`. -/
theorem isMinimalGenSet_def (p : Submodule R M) (S : Set M) :
    p.IsMinimalGenSet S =
      (S ⊆ p ∧ Submodule.span R S = p ∧ ∀ T ⊂ S, Submodule.span R T ≠ p) := by
  rfl

@[simp, grind =]
theorem isMinimalGenSet_iff {p : Submodule R M} {S : Set M} :
    p.IsMinimalGenSet S ↔
      S ⊆ p ∧ Submodule.span R S = p ∧ ∀ T ⊂ S, Submodule.span R T ≠ p := by
  rfl

/-- Every minimal generating set of `p` is contained in `p`. -/
theorem IsMinimalGenSet.subset {p : Submodule R M} {S : Set M}
    (h : p.IsMinimalGenSet S) : S ⊆ p :=
  h.1

/-- Every minimal generating set of `p` spans `p`. -/
theorem IsMinimalGenSet.span_eq {p : Submodule R M} {S : Set M}
    (h : p.IsMinimalGenSet S) : Submodule.span R S = p :=
  h.2.1

/-- No proper subset of a minimal generating set of `p` spans `p`. -/
theorem IsMinimalGenSet.span_ne_of_ssubset {p : Submodule R M} {S T : Set M}
    (h : p.IsMinimalGenSet S) (hT : T ⊂ S) : Submodule.span R T ≠ p :=
  h.2.2 T hT

/-- Elementwise irredundancy characterization of `Submodule.IsMinimalGenSet`: `S` is a
minimal generating set of `p` if and only if `S ⊆ p`, `Submodule.span R S = p`, and no `x ∈ S`
belongs to `Submodule.span R (S \ {x})`. -/
theorem isMinimalGenSet_iff_notMem_span_diff {p : Submodule R M} {S : Set M} :
    p.IsMinimalGenSet S ↔
      S ⊆ p ∧ Submodule.span R S = p ∧ ∀ x ∈ S, x ∉ Submodule.span R (S \ {x}) := by
  rw [isMinimalGenSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hspan ↦ ?_
  constructor
  · intro hmin x hxS hxmem
    have hss : S \ {x} ⊂ S := ⟨Set.sdiff_subset, fun h ↦ (h hxS).2 rfl⟩
    refine hmin (S \ {x}) hss (le_antisymm (hspan ▸ Submodule.span_mono Set.sdiff_subset) ?_)
    rw [← hspan, Submodule.span_le]
    intro y hyS
    by_cases hyx : y = x
    · exact hyx ▸ hxmem
    · exact Submodule.subset_span ⟨hyS, hyx⟩
  · intro hdiff T hTS hTspan
    obtain ⟨x, hxS, hxT⟩ := Set.exists_of_ssubset hTS
    have hle : T ⊆ S \ {x} := fun y hyT ↦ ⟨hTS.1 hyT, fun hyx ↦ hxT (hyx ▸ hyT)⟩
    have hxp : x ∈ p := hspan ▸ Submodule.subset_span hxS
    exact hdiff x hxS (Submodule.span_mono hle (hTspan.symm ▸ hxp))

/-- Since `Submodule.span R S = p` implies `S ⊆ p`, `p.IsMinimalGenSet S` is equivalent to
`Submodule.span R S = p` together with `∀ x ∈ S, x ∉ Submodule.span R (S \ {x})`. -/
theorem isMinimalGenSet_iff_span_eq_and_notMem_span_diff {p : Submodule R M} {S : Set M} :
    p.IsMinimalGenSet S ↔
      Submodule.span R S = p ∧ ∀ x ∈ S, x ∉ Submodule.span R (S \ {x}) := by
  rw [isMinimalGenSet_iff_notMem_span_diff]
  exact ⟨fun h ↦ h.2, fun ⟨hspan, hdiff⟩ ↦ ⟨hspan ▸ Submodule.subset_span, hspan, hdiff⟩⟩

/-- Zero never belongs to a minimal generating set of a submodule. -/
theorem zero_notMem_of_isMinimalGenSet {p : Submodule R M} {S : Set M}
    (h : p.IsMinimalGenSet S) : (0 : M) ∉ S := fun h0 ↦
  (isMinimalGenSet_iff_notMem_span_diff.mp h).2.2 0 h0 (zero_mem _)

/-- For a minimal generating set `S` of `p`, the canonical linear combination map
`(S →₀ R) →ₗ[R] M` has range equal to `p`. -/
theorem IsMinimalGenSet.range_linearCombination_subtype {p : Submodule R M} {S : Set M}
    (h : p.IsMinimalGenSet S) :
    LinearMap.range (Finsupp.linearCombination R (Subtype.val : S → M)) = p := by
  rw [Finsupp.range_linearCombination, Subtype.range_coe_subtype, Set.ofPred_mem_eq, h.span_eq]

/-- An `R`-submodule `p : Submodule R M` *has a minimal generating set* if there exists a subset
`S : Set M` satisfying `p.IsMinimalGenSet S`. -/
def HasMinimalGeneratingSet (p : Submodule R M) : Prop :=
  ∃ S : Set M, p.IsMinimalGenSet S

/-- Definitional unfolding of `Submodule.HasMinimalGeneratingSet`. -/
theorem hasMinimalGeneratingSet_def (p : Submodule R M) :
    p.HasMinimalGeneratingSet = ∃ S : Set M, p.IsMinimalGenSet S := by
  rfl

@[simp, grind =]
theorem hasMinimalGeneratingSet_iff {p : Submodule R M} :
    p.HasMinimalGeneratingSet ↔ ∃ S : Set M, p.IsMinimalGenSet S := by
  rfl

/-- Witness introduction for `Submodule.HasMinimalGeneratingSet`. -/
theorem IsMinimalGenSet.hasMinimalGeneratingSet {p : Submodule R M} {S : Set M}
    (h : p.IsMinimalGenSet S) : p.HasMinimalGeneratingSet :=
  ⟨S, h⟩

/-- The empty set is a minimal generating set of the zero submodule `⊥`. -/
theorem isMinimalGenSet_empty_bot : (⊥ : Submodule R M).IsMinimalGenSet ∅ :=
  ⟨Set.empty_subset _, Submodule.span_empty, fun _ ⟨_, hne⟩ ↦ absurd (Set.empty_subset _) hne⟩

/-- The zero submodule `⊥` always has a minimal generating set. -/
theorem hasMinimalGeneratingSet_bot : (⊥ : Submodule R M).HasMinimalGeneratingSet :=
  ⟨∅, isMinimalGenSet_empty_bot⟩

/-- The empty set is the unique minimal generating set of the zero submodule `⊥`. -/
theorem eq_empty_of_isMinimalGenSet_bot {S : Set M}
    (h : (⊥ : Submodule R M).IsMinimalGenSet S) : S = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hx0 : x = 0 := (Submodule.mem_bot R).mp (h.subset hx)
  exact zero_notMem_of_isMinimalGenSet h (hx0 ▸ hx)

/-- Every finite generating set `S` of an `R`-submodule `p` contains a subset `T ⊆ S` that is a
minimal generating set of `p`. -/
theorem exists_subset_isMinimalGenSet_of_finite {p : Submodule R M} {S : Set M}
    (hfin : S.Finite) (hspan : Submodule.span R S = p) :
    ∃ T : Set M, T ⊆ S ∧ p.IsMinimalGenSet T := by
  classical
  obtain ⟨s, rfl⟩ := hfin.exists_finset_coe
  clear hfin
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hmin : ∀ T ⊂ (s : Set M), Submodule.span R T ≠ p
    · exact ⟨s, Set.Subset.rfl, hspan ▸ Submodule.subset_span, hspan, hmin⟩
    · push Not at hmin
      obtain ⟨T, hTs, hTp⟩ := hmin
      have hTfin : T.Finite := s.finite_toSet.subset hTs.1
      have hss : hTfin.toFinset ⊂ s := by
        rwa [← Finset.coe_ssubset, hTfin.coe_toFinset]
      obtain ⟨T₀, hT₀, hmin₀⟩ := ih hTfin.toFinset hss (by rwa [hTfin.coe_toFinset])
      exact ⟨T₀, hT₀.trans (hTfin.coe_toFinset.trans_subset hTs.1), hmin₀⟩

/-- Every finitely generated submodule has a minimal generating set. -/
theorem FG.hasMinimalGeneratingSet {p : Submodule R M} (hp : p.FG) :
    p.HasMinimalGeneratingSet := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨T, _, hT⟩ := exists_subset_isMinimalGenSet_of_finite s.finite_toSet hs
  exact ⟨T, hT⟩

/-- Minimal generating sets of submodules are preserved under `R`-linear equivalences. -/
theorem IsMinimalGenSet.map_linearEquiv (e : M ≃ₗ[R] N) {p : Submodule R M} {S : Set M}
    (h : p.IsMinimalGenSet S) :
    (p.map e.toLinearMap).IsMinimalGenSet (e '' S) := by
  refine isMinimalGenSet_iff_span_eq_and_notMem_span_diff.mpr ⟨?_, ?_⟩
  · change Submodule.span R (e.toLinearMap '' S) = p.map e.toLinearMap
    rw [← Submodule.map_span, h.span_eq]
  · rintro _ ⟨x, hxS, rfl⟩ hmem
    have himg : e.toLinearMap '' (S \ {x}) = e '' S \ {e x} := by
      change e '' (S \ {x}) = e '' S \ {e x}
      rw [Set.image_sdiff e.injective, Set.image_singleton]
    rw [← himg, ← Submodule.map_span] at hmem
    obtain ⟨y, hy, hye⟩ := Submodule.mem_map.mp hmem
    exact (isMinimalGenSet_iff_notMem_span_diff.mp h).2.2 x hxS (e.injective hye ▸ hy)

/-- An `R`-linear equivalence preserves and reflects minimal generating sets of submodules. -/
theorem isMinimalGenSet_image_linearEquiv_iff (e : M ≃ₗ[R] N) {p : Submodule R M}
    {S : Set M} :
    (p.map e.toLinearMap).IsMinimalGenSet (e '' S) ↔ p.IsMinimalGenSet S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have hmap : (p.map e.toLinearMap).map e.symm.toLinearMap = p := by
    ext x
    simp
  have himg : e.symm '' (e '' S) = S := by
    ext x
    simp
  simpa only [hmap, himg] using h.map_linearEquiv e.symm

/-- An `R`-linear equivalence preserves and reflects existence of minimal generating sets of
submodules. -/
theorem hasMinimalGeneratingSet_map_linearEquiv_iff (e : M ≃ₗ[R] N) (p : Submodule R M) :
    (p.map e.toLinearMap).HasMinimalGeneratingSet ↔ p.HasMinimalGeneratingSet := by
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, ?_⟩, fun ⟨S, hS⟩ ↦ ⟨e '' S, hS.map_linearEquiv e⟩⟩
  refine (isMinimalGenSet_image_linearEquiv_iff e).mp ?_
  have himg : e '' (e.symm '' T) = T := by
    ext y
    simp
  rwa [himg]

end Semiring

/-! ### Rotman's Lemma 4.43 on Minimal Generating Sets over Local Rings -/

section LocalRing

/-- **Rotman's Lemma 4.43 (coordinate form)**: over a commutative local ring `R`, if `S` is a
minimal generating set of an `R`-submodule `p : Submodule R M`, then for every relation
`c ∈ LinearMap.ker (Finsupp.linearCombination R (Subtype.val : S → M))` and every `s : S`, the
coordinate `c s` belongs to `IsLocalRing.maximalIdeal R`. -/
theorem IsMinimalGenSet.apply_mem_maximalIdeal_of_mem_ker {R M : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] {p : Submodule R M} {S : Set M}
    (hS : p.IsMinimalGenSet S) {c : S →₀ R}
    (hc : c ∈ LinearMap.ker (Finsupp.linearCombination R (Subtype.val : S → M))) (s : S) :
    c s ∈ IsLocalRing.maximalIdeal R := by
  classical
  by_contra hcs
  have hu : IsUnit (c s) := IsLocalRing.notMem_maximalIdeal.mp hcs
  obtain ⟨u, hu_eq⟩ := hu
  have hcs_ne : c s ≠ 0 := hu_eq ▸ u.ne_zero
  have hs_mem : s ∈ c.support := Finsupp.mem_support_iff.mpr hcs_ne
  have hsum : ∑ t ∈ c.support, c t • (t : M) = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using LinearMap.mem_ker.mp hc
  rw [← Finset.add_sum_erase _ _ hs_mem] at hsum
  have hval : (s : M) = (-(↑u⁻¹ : R)) • ∑ t ∈ c.support.erase s, c t • (t : M) := by
    have h1 : (u : R) • (s : M) = -∑ t ∈ c.support.erase s, c t • (t : M) := by
      rw [hu_eq]
      exact eq_neg_of_add_eq_zero_left hsum
    calc
      (s : M) = (↑u⁻¹ * (u : R)) • (s : M) := by rw [Units.inv_mul, one_smul]
      _ = (↑u⁻¹ : R) • ((u : R) • (s : M)) := mul_smul _ _ _
      _ = (-(↑u⁻¹ : R)) • ∑ t ∈ c.support.erase s, c t • (t : M) := by
        rw [h1, smul_neg, neg_smul]
  have hrhs : (-(↑u⁻¹ : R)) • ∑ t ∈ c.support.erase s, c t • (t : M) ∈
      Submodule.span R (S \ {(s : M)}) := by
    refine Submodule.smul_mem _ _ (sum_mem fun t ht ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span
      ⟨t.2, fun hts ↦ Finset.ne_of_mem_erase ht (Subtype.ext hts)⟩
  rw [← hval] at hrhs
  exact (isMinimalGenSet_iff_notMem_span_diff.mp hS).2.2 s.1 s.2 hrhs

/-- **Rotman's Lemma 4.43 (submodule form)**: over a commutative local ring `R`, if `S` is a
minimal generating set of `p : Submodule R M`, then the kernel of
`Finsupp.linearCombination R (Subtype.val : S → M)` is contained in
`IsLocalRing.maximalIdeal R • (⊤ : Submodule R (S →₀ R))`. -/
theorem IsMinimalGenSet.ker_linearCombination_le_maximalIdeal_smul {R M : Type*}
    [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] {p : Submodule R M} {S : Set M}
    (hS : p.IsMinimalGenSet S) :
    LinearMap.ker (Finsupp.linearCombination R (Subtype.val : S → M)) ≤
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R (S →₀ R)) := by
  classical
  intro c hc
  rw [← Finsupp.sum_single c, Finsupp.sum]
  refine sum_mem fun s _ ↦ ?_
  have hsingle : Finsupp.single s (c s) = c s • Finsupp.single s (1 : R) := by
    ext t
    simp [Finsupp.single_apply]
  rw [hsingle]
  exact Submodule.smul_mem_smul (hS.apply_mem_maximalIdeal_of_mem_ker hc s) trivial

end LocalRing

end Submodule

/-! ### Minimal Generating Sets of Modules, Bases, and Free Modules -/

namespace Module

section Semiring

/-- Over a nontrivial semiring `R`, the range of any `R`-basis `b : Basis ι R M` is a minimal
generating set of `(⊤ : Submodule R M)`. -/
theorem Basis.isMinimalGenSet_range {R M ι : Type*} [Semiring R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] (b : Basis ι R M) :
    (⊤ : Submodule R M).IsMinimalGenSet (Set.range b) := by
  refine Submodule.isMinimalGenSet_iff_span_eq_and_notMem_span_diff.mpr ⟨b.span_eq, ?_⟩
  rintro _ ⟨i, rfl⟩ hmem
  have hle : Submodule.span R (Set.range b \ {b i}) ≤ LinearMap.ker (b.coord i) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨j, rfl⟩, hne⟩
    have hji : j ≠ i := fun h ↦ hne (congrArg b h)
    simp [Basis.coord_apply, Basis.repr_self, hji]
  have hzero : (b.coord i) (b i) = 0 := LinearMap.mem_ker.mp (hle hmem)
  simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

/-- Every free module `M` over any semiring `R` (without requiring nontriviality of `R`) satisfies
`(⊤ : Submodule R M).HasMinimalGeneratingSet`. -/
theorem Free.hasMinimalGeneratingSet_top {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.Free R M] : (⊤ : Submodule R M).HasMinimalGeneratingSet := by
  by_cases hR : Nontrivial R
  · exact ⟨Set.range (Module.Free.chooseBasis R M),
      (Module.Free.chooseBasis R M).isMinimalGenSet_range⟩
  · rw [not_nontrivial_iff_subsingleton] at hR
    have : Subsingleton M := Module.subsingleton R M
    rw [Subsingleton.elim (⊤ : Submodule R M) ⊥]
    exact Submodule.hasMinimalGeneratingSet_bot

/-- A subset `S : Set M` is a *minimal generating set* of the `R`-module `M` if it is a minimal
generating set of `(⊤ : Submodule R M)`. -/
def IsMinimalGeneratingSet (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Set M) : Prop :=
  (⊤ : Submodule R M).IsMinimalGenSet S

/-- Definitional unfolding of `Module.IsMinimalGeneratingSet`. -/
theorem isMinimalGeneratingSet_def (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (S : Set M) :
    Module.IsMinimalGeneratingSet R S = (⊤ : Submodule R M).IsMinimalGenSet S := by
  rfl

@[simp, grind =]
theorem isMinimalGeneratingSet_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Set M} :
    Module.IsMinimalGeneratingSet R S ↔
      Submodule.span R S = ⊤ ∧ ∀ T ⊂ S, Submodule.span R T ≠ ⊤ := by
  simp [IsMinimalGeneratingSet]

/-- An `R`-module `M` *has a minimal generating set* if `(⊤ : Submodule R M)` has a minimal
generating set. -/
def HasMinimalGeneratingSet (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : Prop :=
  (⊤ : Submodule R M).HasMinimalGeneratingSet

/-- Definitional unfolding of `Module.HasMinimalGeneratingSet`. -/
theorem hasMinimalGeneratingSet_def (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Module.HasMinimalGeneratingSet R M = (⊤ : Submodule R M).HasMinimalGeneratingSet := by
  rfl

@[simp, grind =]
theorem hasMinimalGeneratingSet_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    Module.HasMinimalGeneratingSet R M ↔ ∃ S : Set M, Module.IsMinimalGeneratingSet R S := by
  rfl

/-- Every finitely generated `R`-module has a minimal generating set. -/
theorem HasMinimalGeneratingSet.of_finite {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.Finite R M] : Module.HasMinimalGeneratingSet R M :=
  (Module.Finite.fg_top (R := R) (M := M)).hasMinimalGeneratingSet

/-- Every free `R`-module has a minimal generating set. -/
theorem HasMinimalGeneratingSet.of_free {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.Free R M] : Module.HasMinimalGeneratingSet R M :=
  Module.Free.hasMinimalGeneratingSet_top

/-- Module-level coordinate form of Rotman's Lemma 4.43. -/
theorem IsMinimalGeneratingSet.apply_mem_maximalIdeal_of_mem_ker {R M : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] {S : Set M}
    (hS : Module.IsMinimalGeneratingSet R S) {c : S →₀ R}
    (hc : c ∈ LinearMap.ker (Finsupp.linearCombination R (Subtype.val : S → M))) (s : S) :
    c s ∈ IsLocalRing.maximalIdeal R :=
  Submodule.IsMinimalGenSet.apply_mem_maximalIdeal_of_mem_ker hS hc s

/-- Module-level submodule form of Rotman's Lemma 4.43. -/
theorem IsMinimalGeneratingSet.ker_linearCombination_le_maximalIdeal_smul {R M : Type*}
    [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] {S : Set M}
    (hS : Module.IsMinimalGeneratingSet R S) :
    LinearMap.ker (Finsupp.linearCombination R (Subtype.val : S → M)) ≤
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R (S →₀ R)) :=
  Submodule.IsMinimalGenSet.ker_linearCombination_le_maximalIdeal_smul hS

end Semiring

end Module

namespace LinearEquiv

/-- An `R`-linear equivalence preserves and reflects minimal generating sets of modules. -/
theorem isMinimalGeneratingSet_image_iff {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) {S : Set M} :
    Module.IsMinimalGeneratingSet R (e '' S) ↔ Module.IsMinimalGeneratingSet R S := by
  have htop : (⊤ : Submodule R M).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  simpa only [Module.isMinimalGeneratingSet_def, htop] using
    Submodule.isMinimalGenSet_image_linearEquiv_iff e (p := ⊤) (S := S)

/-- An `R`-linear equivalence preserves and reflects existence of minimal generating sets of
modules. -/
theorem hasMinimalGeneratingSet_iff {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.HasMinimalGeneratingSet R M ↔ Module.HasMinimalGeneratingSet R N := by
  have htop : (⊤ : Submodule R M).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  simpa only [Module.hasMinimalGeneratingSet_def, htop] using
    (Submodule.hasMinimalGeneratingSet_map_linearEquiv_iff e ⊤).symm

end LinearEquiv

/-! ### Retracts and Converse Dimension Shifting for `ModuleCat.flatDimension` -/

namespace ModuleCat

section Retract

variable {R : Type u} [CommRing R]

/-- `ModuleCat.HasFlatDimensionLT` is inherited by retracts in `ModuleCat.{u} R`. -/
theorem HasFlatDimensionLT.of_retract {X Y : ModuleCat.{u} R} (i : X ⟶ Y) (r : Y ⟶ X)
    (hir : i ≫ r = 𝟙 X) {n : ℕ} (hY : HasFlatDimensionLT Y n) :
    HasFlatDimensionLT X n := by
  rw [hasFlatDimensionLT_iff] at hY ⊢
  intro k hk M
  let T := CategoryTheory.Tor (ModuleCat.{u} R) k
  have hid : (T.map i).app M ≫ (T.map r).app M = 𝟙 ((T.obj X).obj M) := by
    rw [← NatTrans.comp_app, ← T.map_comp, hir, T.map_id, NatTrans.id_app]
  refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
  rw [← hid, (hY k hk M).eq_of_tgt ((T.map i).app M) 0, Limits.zero_comp]

/-- `ModuleCat.HasFlatDimensionLE` is inherited by retracts in `ModuleCat.{u} R`. -/
theorem HasFlatDimensionLE.of_retract {X Y : ModuleCat.{u} R} (i : X ⟶ Y) (r : Y ⟶ X)
    (hir : i ≫ r = 𝟙 X) {n : ℕ} (hY : HasFlatDimensionLE Y n) :
    HasFlatDimensionLE X n := by
  rw [hasFlatDimensionLE_iff] at hY ⊢
  exact HasFlatDimensionLT.of_retract i r hir hY

/-- If `X` is a retract of `Y` in `ModuleCat.{u} R`, then `flatDimension X ≤ flatDimension Y`. -/
theorem flatDimension_le_of_retract {X Y : ModuleCat.{u} R} (i : X ⟶ Y) (r : Y ⟶ X)
    (hir : i ≫ r = 𝟙 X) :
    flatDimension X ≤ flatDimension Y := by
  refine le_of_forall_ge fun d ↦ ?_
  induction d with
  | bot =>
    simp only [le_bot_iff, flatDimension_eq_bot_iff, ← hasFlatDimensionLT_zero_iff_isZero]
    exact HasFlatDimensionLT.of_retract i r hir
  | coe d =>
    induction d with
    | top => exact fun _ ↦ le_top
    | coe n =>
      change flatDimension Y ≤ (n : WithBot ℕ∞) → flatDimension X ≤ (n : WithBot ℕ∞)
      simp only [flatDimension_le_iff]
      exact HasFlatDimensionLE.of_retract i r hir

end Retract

end ModuleCat

namespace CategoryTheory.ShortComplex.ShortExact

section ConverseShift

variable {R : Type u} [CommRing R] {S : ShortComplex (ModuleCat.{u} R)}

/-- **Converse dimension shift for `ModuleCat.HasFlatDimensionLE`**: in a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `R`-modules with `X₂` flat, if `HasFlatDimensionLE X₃ (n + 1)` then
`HasFlatDimensionLE X₁ n`. -/
theorem hasFlatDimensionLE_X₁_of_flat_mid (hS : S.ShortExact) [Module.Flat R S.X₂] {n : ℕ}
    (h₃ : ModuleCat.HasFlatDimensionLE S.X₃ (n + 1)) :
    ModuleCat.HasFlatDimensionLE S.X₁ n := by
  rw [ModuleCat.hasFlatDimensionLE_iff, ModuleCat.hasFlatDimensionLT_iff] at h₃ ⊢
  intro i hi M
  exact (hS.isZero_Tor_succ_X₃_iff_of_flat_mid M (by omega : 1 ≤ i)).mp (h₃ (i + 1) (by omega) M)

/-- **Exact dimension-shifting equivalence**: in a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of
`R`-modules with `X₂` flat, `HasFlatDimensionLE X₃ (n + 1)` holds if and only if
`HasFlatDimensionLE X₁ n` holds. -/
theorem hasFlatDimensionLE_succ_X₃_iff_of_flat_mid (hS : S.ShortExact) [Module.Flat R S.X₂]
    (n : ℕ) :
    ModuleCat.HasFlatDimensionLE S.X₃ (n + 1) ↔ ModuleCat.HasFlatDimensionLE S.X₁ n :=
  ⟨hS.hasFlatDimensionLE_X₁_of_flat_mid, hS.hasFlatDimensionLE_succ_of_flat_mid⟩

/-- In a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `R`-modules with `X₂` and `X₃` flat, the
kernel `X₁` is also flat. -/
theorem flat_X₁_of_flat_mid_of_flat_X₃ (hS : S.ShortExact) [Module.Flat R S.X₂]
    [Module.Flat R S.X₃] :
    Module.Flat R S.X₁ := by
  rw [← ModuleCat.hasFlatDimensionLE_zero_iff_flat]
  exact hS.hasFlatDimensionLE_X₁_of_flat_mid
    (((ModuleCat.hasFlatDimensionLE_zero_iff_flat S.X₃).mpr inferInstance).of_ge (Nat.zero_le 1))

end ConverseShift

end CategoryTheory.ShortComplex.ShortExact

/-! ### Rotman's Theorem 3.55 Equational Criterion for Flat Quotients -/

section RotmanEquational

private lemma lid_rTensor_subtype_mem_smul_top {R F : Type*} [CommRing R] [AddCommGroup F]
    [Module R F] (I : Ideal R) (w : I ⊗[R] F) :
    TensorProduct.lid R F ((I.subtype.rTensor F) w) ∈ I • (⊤ : Submodule R F) :=
  TensorProduct.inductionOn w
    (fun a y ↦ by
      simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, TensorProduct.lid_tmul]
      exact Submodule.smul_mem_smul a.2 trivial)
    (fun w₁ w₂ h₁ h₂ ↦ by
      simp only [map_add]
      exact add_mem h₁ h₂)

private lemma map_lid_rTensor_subtype {R F Q : Type*} [CommRing R] [AddCommGroup F] [Module R F]
    [AddCommGroup Q] [Module R Q] (I : Ideal R) (g : F →ₗ[R] Q) (w : I ⊗[R] F) :
    g (TensorProduct.lid R F ((I.subtype.rTensor F) w)) =
      TensorProduct.lid R Q ((I.subtype.rTensor Q) ((g.lTensor I) w)) :=
  TensorProduct.inductionOn w
    (fun a y ↦ by
      simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, TensorProduct.lid_tmul,
        LinearMap.lTensor_tmul, map_smul])
    (fun w₁ w₂ h₁ h₂ ↦ by
      simp only [map_add, h₁, h₂])

/-- **Rotman's Theorem 3.55 (forward equational consequence)**: for an exact sequence
`0 → K → F → Q → 0` of `R`-modules (`f` injective, `g` surjective, `ker g = range f`) with `Q`
flat over `R`, every ideal `I : Ideal R` satisfies
`LinearMap.range f ⊓ (I • (⊤ : Submodule R F)) = I • LinearMap.range f`. -/
theorem Module.Flat.range_inf_ideal_smul_top_eq {R K F Q : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [AddCommGroup Q] [Module R Q]
    [Module.Flat R Q] {f : K →ₗ[R] F} {g : F →ₗ[R] Q} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.ker g = LinearMap.range f) (I : Ideal R) :
    LinearMap.range f ⊓ (I • (⊤ : Submodule R F)) = I • LinearMap.range f := by
  refine le_antisymm ?_ (le_inf
    (Submodule.smul_le.mpr fun r _ x hx ↦ Submodule.smul_mem _ r hx)
    (Submodule.smul_mono le_rfl le_top))
  rintro _ ⟨⟨k, rfl⟩, hfk⟩
  have hex : Function.Exact f g := LinearMap.exact_iff.mpr hfg
  have hinj : Function.Injective (f.lTensor (R ⧸ I)) :=
    LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hex (R ⧸ I)
  have hmkF : Submodule.Quotient.mk (p := I • (⊤ : Submodule R F)) (f k) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hfk
  have htF : (1 : R ⧸ I) ⊗ₜ[R] f k = 0 := by
    have := congrArg (TensorProduct.quotTensorEquivQuotSMul F I).symm hmkF
    simpa only [map_zero, TensorProduct.quotTensorEquivQuotSMul_symm_mk] using this
  have htK : (1 : R ⧸ I) ⊗ₜ[R] k = 0 :=
    hinj (by simpa only [LinearMap.lTensor_tmul, map_zero] using htF)
  have hmkK : Submodule.Quotient.mk (p := I • (⊤ : Submodule R K)) k = 0 := by
    have := congrArg (TensorProduct.quotTensorEquivQuotSMul K I) htK
    simpa only [map_zero, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul] using this
  have hk : k ∈ I • (⊤ : Submodule R K) := (Submodule.Quotient.mk_eq_zero _).mp hmkK
  have hmap : (I • (⊤ : Submodule R K)).map f ≤ I • LinearMap.range f := by
    rw [Submodule.map_le_iff_le_comap, Submodule.smul_le]
    intro r hr x _
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_smul hr ⟨x, rfl⟩
  exact hmap ⟨k, hk, rfl⟩

/-- **Rotman's Theorem 3.55 (submodule form)**: for a submodule `K : Submodule R F` whose quotient
`F ⧸ K` is flat over `R`, every ideal `I : Ideal R` satisfies
`K ⊓ (I • (⊤ : Submodule R F)) = I • K`. -/
theorem Submodule.inf_ideal_smul_top_eq_of_flat_quotient {R F : Type*} [CommRing R]
    [AddCommGroup F] [Module R F] (K : Submodule R F) [Module.Flat R (F ⧸ K)] (I : Ideal R) :
    K ⊓ (I • (⊤ : Submodule R F)) = I • K := by
  simpa only [Submodule.range_subtype] using
    Module.Flat.range_inf_ideal_smul_top_eq K.injective_subtype K.mkQ_surjective
      (by rw [Submodule.ker_mkQ, Submodule.range_subtype]) I

/-- **Rotman's Theorem 3.55 (full equivalence)**: in a short exact sequence `0 → K → F → Q → 0` of
`R`-modules with `F` flat over `R`, the quotient `Q` is flat over `R` if and only if
`LinearMap.range f ⊓ (I • (⊤ : Submodule R F)) = I • LinearMap.range f` for every ideal `I` of
`R`. -/
theorem Module.Flat.flat_iff_range_inf_ideal_smul_top_eq {R K F Q : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [AddCommGroup Q] [Module R Q]
    [Module.Flat R F] {f : K →ₗ[R] F} {g : F →ₗ[R] Q} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.ker g = LinearMap.range f) :
    Module.Flat R Q ↔
      ∀ I : Ideal R, LinearMap.range f ⊓ (I • (⊤ : Submodule R F)) = I • LinearMap.range f := by
  refine ⟨fun _ I ↦ Module.Flat.range_inf_ideal_smul_top_eq hf hg hfg I, fun heq ↦ ?_⟩
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective I hg u
  let x : F := TensorProduct.lid R F ((I.subtype.rTensor F) w)
  have hx_smul : x ∈ I • (⊤ : Submodule R F) := lid_rTensor_subtype_mem_smul_top I w
  have hx_ker : x ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker]
    change g (TensorProduct.lid R F ((I.subtype.rTensor F) w)) = 0
    rw [map_lid_rTensor_subtype I g w, hu, map_zero]
  have hx_mem : x ∈ I • LinearMap.range f := by
    rw [← heq I]
    exact ⟨hfg ▸ hx_ker, hx_smul⟩
  have hex_v : ∃ v : I ⊗[R] K,
      TensorProduct.lid R F ((I.subtype.rTensor F) ((f.lTensor I) v)) = x := by
    refine Submodule.smul_induction_on hx_mem ?_ ?_
    · rintro r hr _ ⟨k, rfl⟩
      refine ⟨(⟨r, hr⟩ : I) ⊗ₜ[R] k, ?_⟩
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, Submodule.coe_subtype,
        TensorProduct.lid_tmul]
    · rintro y₁ y₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
      refine ⟨v₁ + v₂, ?_⟩
      simp only [map_add, hv₁, hv₂]
  obtain ⟨v, hv⟩ := hex_v
  have hinjF : Function.Injective (I.subtype.rTensor F) :=
    Module.Flat.rTensor_preserves_injective_linearMap I.subtype I.subtype_injective
  have hw_eq : w = (f.lTensor I) v :=
    hinjF ((TensorProduct.lid R F).injective hv.symm)
  have hgf : g.comp f = 0 := by
    ext k
    have hfk : f k ∈ LinearMap.ker g := hfg.symm ▸ ⟨k, rfl⟩
    exact LinearMap.mem_ker.mp hfk
  rw [hw_eq, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hgf, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

end RotmanEquational

/-! ### Ideal Flatness Criteria, Jensen's Theorem, and Localization Monotonicity -/

section IdealFlatnessAndJensen

variable {R : Type u} [CommRing R]

/-- If an ideal `I : Ideal R` is not flat as an `R`-module, then the cyclic quotient `R ⧸ I` has
strictly greater than `1` flat dimension (`1 < ModuleCat.flatDimension (ModuleCat.of R (R ⧸ I))`).
-/
theorem ModuleCat.one_lt_flatDimension_quotient_of_not_flat_ideal {I : Ideal R}
    (hI : ¬ Module.Flat R I) :
    1 < ModuleCat.flatDimension (ModuleCat.of R (R ⧸ I)) := by
  by_contra hle
  rw [not_lt] at hle
  have hle1 : ModuleCat.HasFlatDimensionLE (ModuleCat.of R (R ⧸ I)) 1 :=
    (ModuleCat.flatDimension_le_iff (ModuleCat.of R (R ⧸ I)) 1).mp hle
  let S : ShortComplex (ModuleCat.{u} R) :=
    ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ (by
      ext x
      exact (Submodule.Quotient.mk_eq_zero I).mpr x.2)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (fun r ↦ by
      change I.mkQ r = 0 ↔ r ∈ LinearMap.range I.subtype
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.range_subtype])
    I.injective_subtype I.mkQ_surjective
  have : Module.Flat R S.X₂ := inferInstanceAs (Module.Flat R R)
  have hflatI : Module.Flat R I :=
    (ModuleCat.hasFlatDimensionLE_zero_iff_flat S.X₁).mp (hS.hasFlatDimensionLE_X₁_of_flat_mid hle1)
  exact hI hflatI

namespace Ring

/-- If `R` possesses a non-flat ideal `I : Ideal R`, then `1 < Ring.weakGlobalDimension R`. -/
theorem one_lt_weakGlobalDimension_of_not_flat_ideal {I : Ideal R} (hI : ¬ Module.Flat R I) :
    1 < Ring.weakGlobalDimension R :=
  (ModuleCat.one_lt_flatDimension_quotient_of_not_flat_ideal hI).trans_le
    (Ring.flatDimension_le_weakGlobalDimension (ModuleCat.of R (R ⧸ I)))

/-- Over a local commutative ring `A` in which every two-generated ideal is flat, `A` is both a
`PreValuationRing` and reduced. -/
private theorem preValuationRing_and_isReduced_of_local_span_pair_flat {A : Type*} [CommRing A]
    [IsLocalRing A] (h2 : ∀ x y : A, Module.Flat A (Ideal.span ({x, y} : Set A))) :
    PreValuationRing A ∧ IsReduced A := by
  have rel_lemma : ∀ x y : A,
      let J : Ideal A := Ideal.span ({x, y} : Set A)
      let g : (A × A) →ₗ[A] J :=
        { toFun := fun p ↦ ⟨p.1 * x + p.2 * y, by
            rw [Ideal.mem_span_pair]
            exact ⟨p.1, p.2, rfl⟩⟩
          map_add' := fun p q ↦ Subtype.ext (by dsimp; ring)
          map_smul' := fun r p ↦ Subtype.ext (by dsimp; ring) }
      ∀ w : A × A, g w = 0 → w ∈ J • (⊤ : Submodule A (A × A)) →
        ∃ k₁ ∈ LinearMap.ker g, ∃ k₂ ∈ LinearMap.ker g, w = x • k₁ + y • k₂ := by
    intro x y
    dsimp only
    intro w hw_ker hw_smul
    let J : Ideal A := Ideal.span ({x, y} : Set A)
    let g : (A × A) →ₗ[A] J :=
      { toFun := fun p ↦ ⟨p.1 * x + p.2 * y, by
          rw [Ideal.mem_span_pair]
          exact ⟨p.1, p.2, rfl⟩⟩
        map_add' := fun p q ↦ Subtype.ext (by dsimp; ring)
        map_smul' := fun r p ↦ Subtype.ext (by dsimp; ring) }
    have hg_surj : Function.Surjective g := fun ⟨z, hz⟩ ↦ by
      obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hz
      exact ⟨(u, v), Subtype.ext huv⟩
    have : Module.Flat A J := h2 x y
    let K : Submodule A (A × A) := LinearMap.ker g
    have heq : K ⊓ (J • (⊤ : Submodule A (A × A))) = J • K := by
      simpa only [Submodule.range_subtype] using
        Module.Flat.range_inf_ideal_smul_top_eq K.injective_subtype hg_surj
          (by rw [Submodule.range_subtype]) J
    have hw_JK : w ∈ J • K := heq ▸ ⟨hw_ker, hw_smul⟩
    let L : Submodule A (A × A) :=
      K.map (LinearMap.lsmul A (A × A) x) ⊔ K.map (LinearMap.lsmul A (A × A) y)
    have hJK_le : J • K ≤ L := by
      rw [Submodule.smul_le]
      intro r hr k hk
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hr
      have hrk : (a * x + b * y) • k = x • (a • k) + y • (b • k) := by
        ext <;> dsimp <;> ring
      rw [hrk]
      exact Submodule.add_mem_sup ⟨a • k, K.smul_mem a hk, rfl⟩ ⟨b • k, K.smul_mem b hk, rfl⟩
    obtain ⟨p₁, ⟨k₁, hk₁, rfl⟩, p₂, ⟨k₂, hk₂, rfl⟩, hsum⟩ := Submodule.mem_sup.mp (hJK_le hw_JK)
    exact ⟨k₁, hk₁, k₂, hk₂, hsum.symm⟩
  refine ⟨⟨fun x y ↦ ?_⟩, ?_⟩
  · have hmem : ((-y, x) : A × A) ∈
        Ideal.span ({x, y} : Set A) • (⊤ : Submodule A (A × A)) := by
      have hdecomp : ((-y, x) : A × A) = x • ((0 : A), (1 : A)) + y • ((-1 : A), (0 : A)) := by
        ext <;> simp
      rw [hdecomp]
      exact add_mem
        (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) trivial)
        (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) trivial)
    obtain ⟨⟨u₁, v₁⟩, _, ⟨u₂, v₂⟩, hk₂, hw_eq⟩ :=
      rel_lemma x y (-y, x) (Subtype.ext (by dsimp; ring)) hmem
    have hfst : -y = x * u₁ + y * u₂ := congrArg Prod.fst hw_eq
    have hker₂ : u₂ * x + v₂ * y = 0 := congrArg Subtype.val hk₂
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (by ring : (1 + u₂) + (-u₂) = 1) with hu | hu
    · obtain ⟨u, hu_eq⟩ := hu
      refine ⟨-u₁ * ↑u⁻¹, Or.inl ?_⟩
      have h1 : (1 + u₂) * y = x * (-u₁) := by linear_combination -hfst
      calc
        x * (-u₁ * ↑u⁻¹) = (x * (-u₁)) * ↑u⁻¹ := (mul_assoc _ _ _).symm
        _ = ((1 + u₂) * y) * ↑u⁻¹ := by rw [h1]
        _ = y * ((u : A) * ↑u⁻¹) := by rw [← hu_eq]; ring
        _ = y := by rw [Units.mul_inv, mul_one]
    · obtain ⟨u, hu_eq⟩ := hu
      refine ⟨v₂ * ↑u⁻¹, Or.inr ?_⟩
      have h2' : -u₂ * x = y * v₂ := by linear_combination -hker₂
      calc
        y * (v₂ * ↑u⁻¹) = (y * v₂) * ↑u⁻¹ := (mul_assoc _ _ _).symm
        _ = (-u₂ * x) * ↑u⁻¹ := by rw [h2']
        _ = x * ((u : A) * ↑u⁻¹) := by rw [← hu_eq]; ring
        _ = x := by rw [Units.mul_inv, mul_one]
  · have hsq_zero : ∀ x : A, x ^ 2 = 0 → x = 0 := by
      intro x hx2
      have hmem : ((x, (0 : A)) : A × A) ∈
          Ideal.span ({x, (0 : A)} : Set A) • (⊤ : Submodule A (A × A)) := by
        have hdecomp : ((x, (0 : A)) : A × A) = x • ((1 : A), (0 : A)) := by ext <;> simp
        rw [hdecomp]
        exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) trivial
      obtain ⟨⟨u₁, v₁⟩, hk₁, ⟨u₂, v₂⟩, _, hw_eq⟩ :=
        rel_lemma x 0 (x, 0) (Subtype.ext (by dsimp; linear_combination hx2)) hmem
      have hfst : x = x * u₁ := by simpa using congrArg Prod.fst hw_eq
      have hker₁ : u₁ * x = 0 := by simpa using congrArg Subtype.val hk₁
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one (by ring : (1 - u₁) + u₁ = 1) with hu | hu
      · obtain ⟨u, hu_eq⟩ := hu
        have h1 : (1 - u₁) * x = 0 := by linear_combination hfst
        calc
          x = (↑u⁻¹ * (u : A)) * x := by rw [Units.inv_mul, one_mul]
          _ = ↑u⁻¹ * ((1 - u₁) * x) := by rw [hu_eq, mul_assoc]
          _ = 0 := by rw [h1, mul_zero]
      · obtain ⟨u, hu_eq⟩ := hu
        calc
          x = (↑u⁻¹ * (u : A)) * x := by rw [Units.inv_mul, one_mul]
          _ = ↑u⁻¹ * (u₁ * x) := by rw [hu_eq, mul_assoc]
          _ = 0 := by rw [hker₁, mul_zero]
    refine ⟨fun x ⟨n, hxn⟩ ↦ ?_⟩
    induction n with
    | zero =>
      rw [pow_zero] at hxn
      rw [← one_mul x, hxn, zero_mul]
    | succ m ih =>
      cases m with
      | zero => simpa using hxn
      | succ k =>
        apply ih
        refine hsq_zero _ ?_
        calc
          (x ^ (k + 1)) ^ 2 = x ^ (k + 2) * x ^ k := by ring
          _ = 0 := by rw [hxn, zero_mul]

/-- Every nontrivial reduced commutative `PreValuationRing` is an integral domain. -/
private theorem isDomain_of_preValuationRing_of_isReduced {A : Type*} [CommRing A] [Nontrivial A]
    [PreValuationRing A] [IsReduced A] : IsDomain A := by
  have : NoZeroDivisors A := ⟨fun {a b} hab ↦ by
    obtain ⟨c, rfl | rfl⟩ := PreValuationRing.cond a b
    · right
      refine IsNilpotent.eq_zero ⟨2, ?_⟩
      calc
        (a * c) ^ 2 = (a * (a * c)) * c := by ring
        _ = 0 := by rw [hab, zero_mul]
    · left
      refine IsNilpotent.eq_zero ⟨2, ?_⟩
      calc
        (b * c) ^ 2 = ((b * c) * b) * c := by ring
        _ = 0 := by rw [hab, zero_mul]⟩
  exact NoZeroDivisors.to_isDomain A

/-- If every two-generated ideal of `R` is flat, then every maximal localization `R_M` is a
`PreValuationRing` and `R` is reduced. -/
private theorem preValuationRing_and_isReduced_of_forall_span_pair_flat
    (h2 : ∀ a b : R, Module.Flat R (Ideal.span ({a, b} : Set R))) :
    (∀ (M : Ideal R) [M.IsMaximal], PreValuationRing (Localization.AtPrime M)) ∧ IsReduced R := by
  have hloc : ∀ (M : Ideal R) [M.IsMaximal],
      PreValuationRing (Localization.AtPrime M) ∧ IsReduced (Localization.AtPrime M) := by
    intro M _
    let A := Localization.AtPrime M
    refine preValuationRing_and_isReduced_of_local_span_pair_flat fun x y ↦ ?_
    obtain ⟨⟨r₁, s₁⟩, hr₁⟩ := IsLocalization.surj M.primeCompl x
    obtain ⟨⟨r₂, s₂⟩, hr₂⟩ := IsLocalization.surj M.primeCompl y
    have hs₁ : IsUnit (algebraMap R A s₁) := IsLocalization.map_units A s₁
    have hs₂ : IsUnit (algebraMap R A s₂) := IsLocalization.map_units A s₂
    have hx_span : Ideal.span ({x} : Set A) = Ideal.span ({algebraMap R A r₁} : Set A) := by
      rw [← hr₁]
      exact (Ideal.span_singleton_mul_right_unit hs₁ x).symm
    have hy_span : Ideal.span ({y} : Set A) = Ideal.span ({algebraMap R A r₂} : Set A) := by
      rw [← hr₂]
      exact (Ideal.span_singleton_mul_right_unit hs₂ y).symm
    have hxy_eq : Ideal.span ({x, y} : Set A) =
        (Ideal.span ({r₁, r₂} : Set R)).localized' A M.primeCompl (Algebra.linearMap R A) := by
      rw [Submodule.localized'_span, Set.image_insert_eq, Set.image_singleton]
      change Ideal.span ({x, y} : Set A) =
        Ideal.span ({algebraMap R A r₁, algebraMap R A r₂} : Set A)
      rw [Ideal.span_insert, hx_span, hy_span, ← Ideal.span_insert]
    have : Module.Flat R (Ideal.span ({r₁, r₂} : Set R)) := h2 r₁ r₂
    have hflat_loc : Module.Flat A
        ((Ideal.span ({r₁, r₂} : Set R)).localized' A M.primeCompl (Algebra.linearMap R A)) :=
      Module.Flat.of_isLocalizedModule A M.primeCompl
        ((Ideal.span ({r₁, r₂} : Set R)).toLocalized' A M.primeCompl (Algebra.linearMap R A))
    exact Module.Flat.of_linearEquiv (LinearEquiv.ofEq _ _ hxy_eq)
  refine ⟨fun M _ ↦ (hloc M).1, ?_⟩
  exact isReduced_ofLocalizationMaximal R fun M hM ↦ (@hloc M hM).2

/-- If every maximal localization `R_M` is a `PreValuationRing` and `R` is reduced, then
`Ring.weakGlobalDimension R ≤ 1`. -/
private theorem weakGlobalDimension_le_one_of_preValuationRing_and_isReduced
    (h : (∀ (M : Ideal R) [M.IsMaximal], PreValuationRing (Localization.AtPrime M)) ∧
      IsReduced R) :
    Ring.weakGlobalDimension R ≤ 1 := by
  obtain ⟨hval, hred⟩ := h
  have h1 : (1 : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) := rfl
  rw [h1, Ring.weakGlobalDimension_le_natCast_iff]
  intro X
  rw [Module.hasFlatDimensionLE_iff_forall_isMaximal]
  intro M _
  let A := Localization.AtPrime M
  have : PreValuationRing A := hval M
  have : IsDomain A := isDomain_of_preValuationRing_of_isReduced
  have : ValuationRing A := ⟨⟩
  exact (ModuleCat.hasFlatDimensionLE_iff_module
    (ModuleCat.of A (LocalizedModule M.primeCompl X)) 1).mp
    (IsBezout.hasFlatDimensionLE_one (ModuleCat.of A (LocalizedModule M.primeCompl X)))

/-- **Ideal flatness criterion for `weakGlobalDimension R ≤ 1` (Rotman Theorem 2.4 / Glaz)**: a
commutative ring `R` has weak global dimension at most `1` if and only if every ideal `I : Ideal R`
is flat as an `R`-module. -/
theorem weakGlobalDimension_le_one_iff_forall_ideal_flat :
    Ring.weakGlobalDimension R ≤ 1 ↔ ∀ I : Ideal R, Module.Flat R I := by
  refine ⟨fun h I ↦ ?_, fun h ↦
    weakGlobalDimension_le_one_of_preValuationRing_and_isReduced
      (preValuationRing_and_isReduced_of_forall_span_pair_flat fun a b ↦
        h (Ideal.span ({a, b} : Set R)))⟩
  by_contra hI
  exact not_lt_of_ge h (one_lt_weakGlobalDimension_of_not_flat_ideal hI)

/-- A commutative ring `R` has weak global dimension at most `1` if and only if every finitely
generated ideal of `R` is flat. -/
theorem weakGlobalDimension_le_one_iff_forall_fg_ideal_flat :
    Ring.weakGlobalDimension R ≤ 1 ↔ ∀ ⦃I : Ideal R⦄, I.FG → Module.Flat R I :=
  ⟨fun h I _ ↦ weakGlobalDimension_le_one_iff_forall_ideal_flat.mp h I,
    fun h ↦ weakGlobalDimension_le_one_of_preValuationRing_and_isReduced
      (preValuationRing_and_isReduced_of_forall_span_pair_flat fun a b ↦
        h (Submodule.fg_span (Set.toFinite {a, b})))⟩

/-- A commutative ring `R` has weak global dimension at most `1` if and only if every two-generated
ideal `Ideal.span {a, b}` of `R` is flat. -/
theorem weakGlobalDimension_le_one_iff_forall_span_pair_flat :
    Ring.weakGlobalDimension R ≤ 1 ↔ ∀ a b : R, Module.Flat R (Ideal.span ({a, b} : Set R)) :=
  ⟨fun h a b ↦ weakGlobalDimension_le_one_iff_forall_ideal_flat.mp h (Ideal.span ({a, b} : Set R)),
    fun h ↦ weakGlobalDimension_le_one_of_preValuationRing_and_isReduced
      (preValuationRing_and_isReduced_of_forall_span_pair_flat h)⟩

/-- **Jensen's Theorem (1966)**: a commutative ring `R` has weak global dimension at most `1` if
and only if `Localization.AtPrime M` is a `PreValuationRing` for every maximal ideal `M` of `R` and
`R` is reduced. -/
theorem weakGlobalDimension_le_one_iff_preValuationRing_and_isReduced :
    Ring.weakGlobalDimension R ≤ 1 ↔
      (∀ (M : Ideal R) [M.IsMaximal], PreValuationRing (Localization.AtPrime M)) ∧ IsReduced R :=
  ⟨fun h ↦ preValuationRing_and_isReduced_of_forall_span_pair_flat
      (weakGlobalDimension_le_one_iff_forall_span_pair_flat.mp h),
    weakGlobalDimension_le_one_of_preValuationRing_and_isReduced⟩

/-- Every commutative semihereditary ring has weak global dimension at most `1`. -/
theorem IsSemihereditary.weakGlobalDimension_le_one [Ring.IsSemihereditary R] :
    Ring.weakGlobalDimension R ≤ 1 :=
  weakGlobalDimension_le_one_iff_forall_fg_ideal_flat.mpr fun I hI ↦
    have : Module.Projective R I := Ring.IsSemihereditary.projective_of_fg_submodule hI
    Module.Flat.of_projective

/-! ### Localization Monotonicity of Weak Global Dimension -/

/-- **Localization monotonicity of weak global dimension**: if `S` is a localization of a
commutative ring `R` at a multiplicative submonoid `W : Submonoid R`, then
`Ring.weakGlobalDimension S ≤ Ring.weakGlobalDimension R`. -/
theorem weakGlobalDimension_le_of_isLocalization {S : Type u} [CommRing S] [Algebra R S]
    (W : Submonoid R) [IsLocalization W S] :
    Ring.weakGlobalDimension S ≤ Ring.weakGlobalDimension R := by
  refine le_of_forall_ge fun d ↦ ?_
  induction d with
  | bot =>
    simp only [le_bot_iff, weakGlobalDimension_eq_bot_iff]
    intro hR
    exact (algebraMap R S).codomain_trivial
  | coe d =>
    induction d with
    | top => exact fun _ ↦ le_top
    | coe n =>
      change Ring.weakGlobalDimension R ≤ (n : WithBot ℕ∞) →
        Ring.weakGlobalDimension S ≤ (n : WithBot ℕ∞)
      simp only [weakGlobalDimension_le_natCast_iff]
      intro hR Y
      let _ : Module R Y := Module.compHom Y (algebraMap R S)
      have : IsScalarTower R S Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      have : Module.Flat R S := IsLocalization.flat S W
      have hYR : Module.HasFlatDimensionLE R Y n := hR (ModuleCat.of R Y)
      let e : S ⊗[R] Y ≃ₗ[S] Y :=
        ((isLocalizedModule_iff_isBaseChange W S (LinearMap.id : Y →ₗ[R] Y)).mp
          (isLocalizedModule_id W Y S)).equiv
      exact (Module.hasFlatDimensionLE_congr e n).mp hYR.baseChange

/-- For any multiplicative submonoid `W : Submonoid R`, `Localization W` has weak global dimension
at most `Ring.weakGlobalDimension R`. -/
theorem weakGlobalDimension_localization_le (W : Submonoid R) :
    Ring.weakGlobalDimension (Localization W) ≤ Ring.weakGlobalDimension R :=
  weakGlobalDimension_le_of_isLocalization W

end Ring

end IdealFlatnessAndJensen

/-! ### Concrete Benchmark and Sharpness Witnesses -/

section BenchmarkWitnesses

/-- The singleton `{1}` is a minimal generating set of `(⊤ : Submodule ℤ ℤ)`. -/
theorem Submodule.isMinimalGenSet_int_singleton_one :
    (⊤ : Submodule ℤ ℤ).IsMinimalGenSet {(1 : ℤ)} := by
  have hrange : Set.range (Module.Basis.singleton Unit ℤ) = {(1 : ℤ)} := by
    ext x
    simp
  rw [← hrange]
  exact (Module.Basis.singleton Unit ℤ).isMinimalGenSet_range

/-- The two-element set `{2, 3}` is a minimal generating set of `(⊤ : Submodule ℤ ℤ)`, showing
that minimal generating sets of a module over a commutative domain need not have equal
cardinality. -/
theorem Submodule.isMinimalGenSet_int_pair_two_three :
    (⊤ : Submodule ℤ ℤ).IsMinimalGenSet {(2 : ℤ), 3} := by
  refine Submodule.isMinimalGenSet_iff_span_eq_and_notMem_span_diff.mpr ⟨?_, ?_⟩
  · rw [eq_top_iff]
    intro n _
    have h1 : (1 : ℤ) ∈ Submodule.span ℤ {(2 : ℤ), 3} := by
      have hlin : (1 : ℤ) = (-1 : ℤ) • (2 : ℤ) + (1 : ℤ) • (3 : ℤ) := by norm_num
      rw [hlin]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    simpa using Submodule.smul_mem _ n h1
  · intro x hx hmem
    rcases Set.mem_insert_iff.mp hx with rfl | hx3
    · have hdiff : ({(2 : ℤ), 3} : Set ℤ) \ {2} = {3} := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      rw [hdiff] at hmem
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      omega
    · rw [Set.mem_singleton_iff] at hx3
      subst hx3
      have hdiff : ({(2 : ℤ), 3} : Set ℤ) \ {3} = {2} := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      rw [hdiff] at hmem
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      omega

/-- The set `{1, 2}` generates `(⊤ : Submodule ℤ ℤ)` but is not a minimal generating set. -/
theorem Submodule.not_isMinimalGenSet_int_pair_one_two :
    ¬ (⊤ : Submodule ℤ ℤ).IsMinimalGenSet {(1 : ℤ), 2} := by
  intro h
  have hss : ({(1 : ℤ)} : Set ℤ) ⊂ {(1 : ℤ), 2} := by
    refine ⟨?_, fun hsub ↦ ?_⟩
    · rintro x rfl
      exact Set.mem_insert (1 : ℤ) {2}
    · have h2 : (2 : ℤ) ∈ ({(1 : ℤ)} : Set ℤ) := hsub (by simp)
      norm_num at h2
  exact h.span_ne_of_ssubset hss Submodule.isMinimalGenSet_int_singleton_one.span_eq

/-- Module-level witness: `{1}` is a minimal generating set of `ℤ` over `ℤ`. -/
theorem Module.isMinimalGeneratingSet_int_singleton_one :
    Module.IsMinimalGeneratingSet ℤ {(1 : ℤ)} :=
  Submodule.isMinimalGenSet_int_singleton_one

/-- Module-level witness: `{2, 3}` is a minimal generating set of `ℤ` over `ℤ`. -/
theorem Module.isMinimalGeneratingSet_int_pair_two_three :
    Module.IsMinimalGeneratingSet ℤ {(2 : ℤ), 3} :=
  Submodule.isMinimalGenSet_int_pair_two_three

/-- Module-level witness: `{1, 2}` is not a minimal generating set of `ℤ` over `ℤ`. -/
theorem Module.not_isMinimalGeneratingSet_int_pair_one_two :
    ¬ Module.IsMinimalGeneratingSet ℤ {(1 : ℤ), 2} :=
  Submodule.not_isMinimalGenSet_int_pair_one_two

namespace Ring

/-- Over any field `K`, the ring of dual numbers `DualNumber K` is a `PreValuationRing`: its ideals
`(0) ≤ (ε) ≤ K[ε]` are totally ordered by inclusion. -/
theorem preValuationRing_dualNumber_field (K : Type*) [Field K] :
    PreValuationRing (DualNumber K) := by
  refine ⟨fun x y ↦ ?_⟩
  by_cases hx : x.fst ≠ 0
  · let invx : DualNumber K := TrivSqZeroExt.inl x.fst⁻¹ +
      TrivSqZeroExt.inr (-(x.fst⁻¹ * x.snd * x.fst⁻¹))
    refine ⟨invx * y, Or.inl ?_⟩
    rw [← mul_assoc]
    have hinv : x * invx = 1 := by
      ext
      · change x.fst * invx.fst = 1
        dsimp [invx]
        rw [add_zero]
        exact mul_inv_cancel₀ hx
      · change x.fst * invx.snd + x.snd * invx.fst = 0
        dsimp [invx]
        rw [zero_add, add_zero]
        have h1 : x.fst * (x.fst⁻¹ * x.snd * x.fst⁻¹) = x.snd * x.fst⁻¹ := by
          calc
            x.fst * (x.fst⁻¹ * x.snd * x.fst⁻¹) = (x.fst * x.fst⁻¹) * x.snd * x.fst⁻¹ := by ring
            _ = x.snd * x.fst⁻¹ := by rw [mul_inv_cancel₀ hx, one_mul]
        rw [mul_neg, h1, neg_add_cancel]
    rw [hinv, one_mul]
  · push Not at hx
    by_cases hy : y.fst ≠ 0
    · let invy : DualNumber K := TrivSqZeroExt.inl y.fst⁻¹ +
        TrivSqZeroExt.inr (-(y.fst⁻¹ * y.snd * y.fst⁻¹))
      refine ⟨invy * x, Or.inr ?_⟩
      rw [← mul_assoc]
      have hinv : y * invy = 1 := by
        ext
        · change y.fst * invy.fst = 1
          dsimp [invy]
          rw [add_zero]
          exact mul_inv_cancel₀ hy
        · change y.fst * invy.snd + y.snd * invy.fst = 0
          dsimp [invy]
          rw [zero_add, add_zero]
          have h1 : y.fst * (y.fst⁻¹ * y.snd * y.fst⁻¹) = y.snd * y.fst⁻¹ := by
            calc
              y.fst * (y.fst⁻¹ * y.snd * y.fst⁻¹) = (y.fst * y.fst⁻¹) * y.snd * y.fst⁻¹ := by ring
              _ = y.snd * y.fst⁻¹ := by rw [mul_inv_cancel₀ hy, one_mul]
          rw [mul_neg, h1, neg_add_cancel]
      rw [hinv, one_mul]
    · push Not at hy
      by_cases hxs : x.snd = 0
      · refine ⟨0, Or.inr ?_⟩
        rw [mul_zero]
        ext <;> simp [hx, hxs]
      · refine ⟨algebraMap K (DualNumber K) (x.snd⁻¹ * y.snd), Or.inl ?_⟩
        ext
        · change x.fst * (x.snd⁻¹ * y.snd) = y.fst
          rw [hx, hy, zero_mul]
        · change x.fst * 0 + x.snd * (x.snd⁻¹ * y.snd) = y.snd
          rw [mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ hxs, one_mul]

/-- Over any nontrivial commutative ring `R`, `DualNumber R` is not reduced since `ε ≠ 0` and
`ε ^ 2 = 0`. -/
theorem not_isReduced_dualNumber (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsReduced (DualNumber R) := by
  intro hred
  have he0 : (DualNumber.eps : DualNumber R) = 0 :=
    IsNilpotent.eq_zero ⟨2, DualNumber.eps_pow_two⟩
  exact one_ne_zero (α := R) (by simpa using congrArg TrivSqZeroExt.snd he0)

/-- Over any nontrivial commutative ring `R`, `DualNumber R` has infinite weak global dimension
(`Ring.weakGlobalDimension (DualNumber R) = ⊤`). -/
theorem weakGlobalDimension_dualNumber (R : Type u) [CommRing R] [Nontrivial R] :
    Ring.weakGlobalDimension (DualNumber R) = ⊤ := by
  have hmap_eq : LinearMap.lsmul (DualNumber R) (DualNumber R) DualNumber.eps =
      LinearMap.mulLeft (DualNumber R) (DualNumber.eps : DualNumber R) :=
    LinearMap.ext fun _ ↦ rfl
  have hker : LinearMap.ker (LinearMap.lsmul (DualNumber R) (DualNumber R) DualNumber.eps) =
      Ideal.span ({(DualNumber.eps : DualNumber R)} : Set (DualNumber R)) := by
    rw [hmap_eq]
    exact DualNumber.ker_mulLeft_eps_eq_span_eps (R := R)
  have hnt : Nontrivial
      (DualNumber R ⧸ Ideal.span ({(DualNumber.eps : DualNumber R)} : Set (DualNumber R))) :=
    Ideal.Quotient.nontrivial_iff.mpr (by
      rw [ne_eq, Ideal.eq_top_iff_one, DualNumber.mem_span_eps_iff]
      exact one_ne_zero)
  exact Ring.weakGlobalDimension_eq_top_of_periodicAnnihilator hker hker
    (Ideal.mem_span_singleton_self (DualNumber.eps : DualNumber R))

/-- Sharpness witness for `IsReduced` in Jensen's theorem: `DualNumber ℚ` is a local
`PreValuationRing` whose weak global dimension is `⊤`. -/
theorem weakGlobalDimension_dualNumber_rat :
    Ring.weakGlobalDimension (DualNumber ℚ) = ⊤ :=
  weakGlobalDimension_dualNumber ℚ

end Ring

end BenchmarkWitnesses
