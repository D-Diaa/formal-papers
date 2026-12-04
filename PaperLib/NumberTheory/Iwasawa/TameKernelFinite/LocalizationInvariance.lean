module

public import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.DedekindBoundary
public import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.MinkowskiReduction

import Mathlib.GroupTheory.Coset.Card

/-!
# Dedekind Finite-$S$ Localization Invariance and Ring-Isomorphism Functoriality

Over an arbitrary Dedekind domain $R$ with fraction field $F$, this module establishes the general
finite-$S$ localization transfer calculus for the tame kernel $K_2^{\mathrm{tame}}(R_S) \le
K_2^{\mathrm{M}}(F)$ (`Milnor 1971, §11`, `Bass & Tate 1973, Ch. II`, `Quillen 1973`):

1. **Height-One Residue Isomorphism and Finite Residue-Unit Cardinality**: at every height-one
   prime $v \in \mathrm{Spec}^{(1)}(R)$, the canonical algebra map induces a ring isomorphism
   $R / \mathfrak{p}_v \simeq_{+\times} \kappa(v)$ onto the localization residue field, and whenever
   $R / \mathfrak{p}_v$ is finite, `#(R / 𝔭_v) ≥ 2` and the additive residue unit group
   $\mathrm{Add}(\kappa(v)^\times)$ is finite of cardinality $\#(R / \mathfrak{p}_v) - 1$.
2. **Single-Prime and Finite-Set Localization Invariance**: combining exactness of the single-prime
   tame localization sequence (`DedekindBoundary.ker_singlePrimeLocalizationBoundary`) with finite
   cokernel transfer (`MinkowskiReduction`), finite generation (`AddGroup.FG`), finiteness
   (`Finite`), and explicit residue-order divisibility propagate across single-prime insertions
   $S \hookrightarrow S \cup \{v_0\}$ and arbitrary finite-prime inclusions $S \subseteq T$,
   upgrading to an exact product formula whenever `globalTameBoundary R F` is surjective.
3. **DVR and Dedekind Ring-Isomorphism Functoriality**: any ring isomorphism
   $e : A_1 \simeq_{+\times} A_2$ of discrete valuation rings compatible with `algebraMap` into
   $F$ preserves normalized valuations and intertwines `milnorKTameHom` via
   `IsLocalRing.ResidueField.mapEquiv`, whence any compatible ring isomorphism
   $e : R_1 \simeq_{+\times} R_2$ of Dedekind domains over $F$ identifies their integral and
   $S$-tame kernels.

All declarations rely only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main declarations

- `KTheory.LocalizationInvariance.quotientEquivResidueField`,
  `KTheory.LocalizationInvariance.two_le_card_quotient_of_finite`,
  `KTheory.LocalizationInvariance.finite_residueUnits_of_finite_quotient`,
  `KTheory.LocalizationInvariance.card_residueUnits_of_finite_quotient`.
- `KTheory.LocalizationInvariance.fg_tameKernel_insert_iff`,
  `KTheory.LocalizationInvariance.finite_tameKernel_insert_iff`,
  `KTheory.LocalizationInvariance.card_tameKernel_insert_dvd`,
  `KTheory.LocalizationInvariance.card_tameKernel_insert_eq_of_surjective`,
  `KTheory.LocalizationInvariance.singlePrimeLocalizationBoundary_surjective_of_global`.
- `KTheory.LocalizationInvariance.fg_tameKernel_finset_iff_of_finite_quotient`,
  `KTheory.LocalizationInvariance.finite_tameKernel_finset_iff_of_finite_quotient`,
  `KTheory.LocalizationInvariance.card_tameKernel_finset_dvd_of_finite_quotient`,
  `KTheory.LocalizationInvariance.card_tameKernel_finset_eq_of_global_surjective`.
- `KTheory.LocalizationInvariance.dvrAddVal_eq_of_ringEquiv`,
  `KTheory.LocalizationInvariance.milnorKTameHom_mapEquiv`,
  `KTheory.LocalizationInvariance.comapHeightOneSpectrum`,
  `KTheory.LocalizationInvariance.tameKernel_eq_comap_of_ringEquiv`,
  `KTheory.LocalizationInvariance.integralTameKernel_eq_of_ringEquiv`.
-/

public section

open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open scoped DirectSum

namespace PaperLib.NumberTheory.Iwasawa.TameKernelFinite.LocalizationInvariance

/-! ### Part 1: Residue-Field Identification and Finite-Set Localization Invariance -/

section DedekindLocalizationInvariance

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Canonical ring isomorphism `(R ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField
(Localization.AtPrime v.asIdeal)` at any height-one prime `v` of a Dedekind domain `R`. -/
@[expose]
noncomputable def quotientEquivResidueField
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    (R ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal) :=
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  RingEquiv.ofBijective
    (algebraMap (R ⧸ v.asIdeal) (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)))
    (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)

/-- Evaluation of `quotientEquivResidueField` via `algebraMap`. -/
@[simp]
theorem quotientEquivResidueField_apply
    (v : IsDedekindDomain.HeightOneSpectrum R) (x : R ⧸ v.asIdeal) :
    quotientEquivResidueField R v x =
      algebraMap (R ⧸ v.asIdeal)
        (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) x :=
  rfl

/-- Every finite height-one prime quotient `R ⧸ v.asIdeal` of a Dedekind domain `R` has
cardinality at least `2`. -/
theorem two_le_card_quotient_of_finite
    (v : IsDedekindDomain.HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    2 ≤ Nat.card (R ⧸ v.asIdeal) := by
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card

/-- Whenever `R ⧸ v.asIdeal` is finite, the additive residue unit group
`Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ` is finite. -/
theorem finite_residueUnits_of_finite_quotient
    (v : IsDedekindDomain.HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    Finite (Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) := by
  have _ : Finite (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) :=
    Finite.of_equiv (R ⧸ v.asIdeal) (quotientEquivResidueField R v).toEquiv
  exact Finite.of_equiv (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ Additive.ofMul

/-- Exact cardinality of the additive residue unit group at a height-one prime `v` with finite
quotient `R ⧸ v.asIdeal`. -/
theorem card_residueUnits_of_finite_quotient
    (v : IsDedekindDomain.HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    Nat.card (Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) =
      Nat.card (R ⧸ v.asIdeal) - 1 := by
  classical
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let _ : Fintype (R ⧸ v.asIdeal) := Fintype.ofFinite (R ⧸ v.asIdeal)
  set e := quotientEquivResidueField R v
  rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).symm.toAdditive.toEquiv,
    Nat.card_congr Additive.toMul, Nat.card_eq_fintype_card, Fintype.card_units,
    Nat.card_eq_fintype_card]

/-- **Single-Prime Finite-Generation Transfer**: for `v₀ ∉ S` with `Finite (R ⧸ v₀.asIdeal)`,
`tameKernel R F (insert v₀ S)` is finitely generated iff `tameKernel R F S` is. -/
theorem fg_tameKernel_insert_iff
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)}
    {v₀ : IsDedekindDomain.HeightOneSpectrum R} (hv₀ : v₀ ∉ S) [Finite (R ⧸ v₀.asIdeal)] :
    AddGroup.FG (DedekindBoundary.tameKernel R F (insert v₀ S)) ↔
      AddGroup.FG (DedekindBoundary.tameKernel R F S) := by
  have _ : Finite (Additive (IsLocalRing.ResidueField (Localization.AtPrime v₀.asIdeal))ˣ) :=
    finite_residueUnits_of_finite_quotient R v₀
  exact MinkowskiReduction.addGroup_fg_iff_of_ker_eq_subgroupOf
    (DedekindBoundary.tameKernel_mono R F (Set.subset_insert v₀ S))
    (DedekindBoundary.singlePrimeLocalizationBoundary R F S v₀)
    (DedekindBoundary.ker_singlePrimeLocalizationBoundary R F hv₀)

/-- **Single-Prime Finiteness Transfer**: for `v₀ ∉ S` with `Finite (R ⧸ v₀.asIdeal)`,
`tameKernel R F (insert v₀ S)` is finite iff `tameKernel R F S` is finite. -/
theorem finite_tameKernel_insert_iff
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)}
    {v₀ : IsDedekindDomain.HeightOneSpectrum R} (hv₀ : v₀ ∉ S) [Finite (R ⧸ v₀.asIdeal)] :
    Finite (DedekindBoundary.tameKernel R F (insert v₀ S)) ↔
      Finite (DedekindBoundary.tameKernel R F S) := by
  have _ : Finite (Additive (IsLocalRing.ResidueField (Localization.AtPrime v₀.asIdeal))ˣ) :=
    finite_residueUnits_of_finite_quotient R v₀
  exact MinkowskiReduction.finite_iff_of_ker_eq_subgroupOf
    (DedekindBoundary.tameKernel_mono R F (Set.subset_insert v₀ S))
    (DedekindBoundary.singlePrimeLocalizationBoundary R F S v₀)
    (DedekindBoundary.ker_singlePrimeLocalizationBoundary R F hv₀)

/-- **Single-Prime Index Divisibility**: for `v₀ ∉ S` with `Finite (R ⧸ v₀.asIdeal)`,
`Nat.card (tameKernel R F (insert v₀ S))` divides
`Nat.card (tameKernel R F S) * (Nat.card (R ⧸ v₀.asIdeal) - 1)`. -/
theorem card_tameKernel_insert_dvd
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)}
    {v₀ : IsDedekindDomain.HeightOneSpectrum R} (hv₀ : v₀ ∉ S) [Finite (R ⧸ v₀.asIdeal)] :
    Nat.card (DedekindBoundary.tameKernel R F (insert v₀ S)) ∣
      Nat.card (DedekindBoundary.tameKernel R F S) * (Nat.card (R ⧸ v₀.asIdeal) - 1) := by
  rw [← card_residueUnits_of_finite_quotient R v₀]
  exact MinkowskiReduction.card_dvd_mul_of_ker_eq_subgroupOf
    (DedekindBoundary.tameKernel_mono R F (Set.subset_insert v₀ S))
    (DedekindBoundary.singlePrimeLocalizationBoundary R F S v₀)
    (DedekindBoundary.ker_singlePrimeLocalizationBoundary R F hv₀)

/-- **Single-Prime Exact Order Formula**: if `singlePrimeLocalizationBoundary R F S v₀` is
surjective at `v₀ ∉ S` with `Finite (R ⧸ v₀.asIdeal)`, then
`Nat.card (tameKernel R F (insert v₀ S)) =
Nat.card (tameKernel R F S) * (Nat.card (R ⧸ v₀.asIdeal) - 1)`. -/
theorem card_tameKernel_insert_eq_of_surjective
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)}
    {v₀ : IsDedekindDomain.HeightOneSpectrum R} (hv₀ : v₀ ∉ S) [Finite (R ⧸ v₀.asIdeal)]
    (hsurj : Function.Surjective (DedekindBoundary.singlePrimeLocalizationBoundary R F S v₀)) :
    Nat.card (DedekindBoundary.tameKernel R F (insert v₀ S)) =
      Nat.card (DedekindBoundary.tameKernel R F S) * (Nat.card (R ⧸ v₀.asIdeal) - 1) := by
  have hcard := MinkowskiReduction.card_eq_mul_card_range_of_ker_eq_subgroupOf
    (DedekindBoundary.tameKernel_mono R F (Set.subset_insert v₀ S))
    (DedekindBoundary.singlePrimeLocalizationBoundary R F S v₀)
    (DedekindBoundary.ker_singlePrimeLocalizationBoundary R F hv₀)
  have hrange : (DedekindBoundary.singlePrimeLocalizationBoundary R F S v₀).range = ⊤ :=
    AddMonoidHom.range_eq_top.mpr hsurj
  rw [hcard, hrange, Nat.card_congr AddSubgroup.topEquiv.toEquiv,
    card_residueUnits_of_finite_quotient R v₀]

/-- Surjectivity of `globalTameBoundary R F` implies surjectivity of
`singlePrimeLocalizationBoundary R F S v₀` for every set `S` and prime `v₀ ∉ S`. -/
theorem singlePrimeLocalizationBoundary_surjective_of_global
    (hsurj : Function.Surjective (DedekindBoundary.globalTameBoundary R F))
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)}
    {v₀ : IsDedekindDomain.HeightOneSpectrum R} (_hv₀ : v₀ ∉ S) :
    Function.Surjective (DedekindBoundary.singlePrimeLocalizationBoundary R F S v₀) := by
  classical
  intro y
  let β := fun v : IsDedekindDomain.HeightOneSpectrum R ↦
    Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ
  obtain ⟨x, hx⟩ := hsurj (DirectSum.of β v₀ y)
  have hx_mem : x ∈ DedekindBoundary.tameKernel R F (insert v₀ S) := by
    rw [DedekindBoundary.mem_tameKernel_iff]
    intro v hv_not
    have hv_ne : v ≠ v₀ := fun heq ↦ hv_not (heq ▸ Set.mem_insert v₀ S)
    rw [← DedekindBoundary.globalTameBoundary_apply, hx]
    exact DirectSum.of_eq_of_ne (β := β) v₀ v y hv_ne
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  rw [DedekindBoundary.singlePrimeLocalizationBoundary_apply,
    ← DedekindBoundary.globalTameBoundary_apply, hx]
  exact DirectSum.of_eq_same (β := β) v₀ y

private lemma notMem_coe_union_of_disjoint_insert {α : Type*} [DecidableEq α]
    {S D' : Finset α} {v₀ : α} (hdisj : Disjoint S (insert v₀ D')) (hv₀D : v₀ ∉ D') :
    v₀ ∉ ((S ∪ D' : Finset α) : Set α) := by
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or]
  exact ⟨(Finset.disjoint_insert_right.mp hdisj).1, hv₀D⟩

private lemma fg_tameKernel_union_disjoint
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum R, Finite (R ⧸ v.asIdeal))
    (S D : Finset (IsDedekindDomain.HeightOneSpectrum R))
    [DecidableEq (IsDedekindDomain.HeightOneSpectrum R)] (hdisj : Disjoint S D) :
    AddGroup.FG (DedekindBoundary.tameKernel R F ((S ∪ D : Finset _) : Set _)) ↔
      AddGroup.FG (DedekindBoundary.tameKernel R F (S : Set _)) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert v₀ D' hv₀D ih =>
    have _ : Finite (R ⧸ v₀.asIdeal) := hfin v₀
    rw [Finset.union_insert, Finset.coe_insert,
      fg_tameKernel_insert_iff R F (notMem_coe_union_of_disjoint_insert hdisj hv₀D),
      ih (Finset.disjoint_insert_right.mp hdisj).2]

private lemma finite_tameKernel_union_disjoint
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum R, Finite (R ⧸ v.asIdeal))
    (S D : Finset (IsDedekindDomain.HeightOneSpectrum R))
    [DecidableEq (IsDedekindDomain.HeightOneSpectrum R)] (hdisj : Disjoint S D) :
    Finite (DedekindBoundary.tameKernel R F ((S ∪ D : Finset _) : Set _)) ↔
      Finite (DedekindBoundary.tameKernel R F (S : Set _)) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert v₀ D' hv₀D ih =>
    have _ : Finite (R ⧸ v₀.asIdeal) := hfin v₀
    rw [Finset.union_insert, Finset.coe_insert,
      finite_tameKernel_insert_iff R F (notMem_coe_union_of_disjoint_insert hdisj hv₀D),
      ih (Finset.disjoint_insert_right.mp hdisj).2]

private lemma card_tameKernel_union_disjoint_dvd
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum R, Finite (R ⧸ v.asIdeal))
    (S D : Finset (IsDedekindDomain.HeightOneSpectrum R))
    [DecidableEq (IsDedekindDomain.HeightOneSpectrum R)] (hdisj : Disjoint S D) :
    Nat.card (DedekindBoundary.tameKernel R F ((S ∪ D : Finset _) : Set _)) ∣
      Nat.card (DedekindBoundary.tameKernel R F (S : Set _)) *
        ∏ v ∈ D, (Nat.card (R ⧸ v.asIdeal) - 1) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.union_empty, Finset.prod_empty, mul_one]
  | insert v₀ D' hv₀D ih =>
    have _ : Finite (R ⧸ v₀.asIdeal) := hfin v₀
    rw [Finset.union_insert, Finset.coe_insert, Finset.prod_insert hv₀D]
    have hdvd1 := card_tameKernel_insert_dvd R F (notMem_coe_union_of_disjoint_insert hdisj hv₀D)
    have hdvd2 := Nat.mul_dvd_mul_right (ih (Finset.disjoint_insert_right.mp hdisj).2)
      (Nat.card (R ⧸ v₀.asIdeal) - 1)
    refine dvd_trans hdvd1 ?_
    have hmul :
        Nat.card (DedekindBoundary.tameKernel R F (S : Set _)) *
            (∏ v ∈ D', (Nat.card (R ⧸ v.asIdeal) - 1)) * (Nat.card (R ⧸ v₀.asIdeal) - 1) =
          Nat.card (DedekindBoundary.tameKernel R F (S : Set _)) *
            ((Nat.card (R ⧸ v₀.asIdeal) - 1) * ∏ v ∈ D', (Nat.card (R ⧸ v.asIdeal) - 1)) := by
      ring
    rwa [hmul] at hdvd2

/-- **Dedekind Finite-Set Localization Invariance of Finite Generation**: if every height-one
prime quotient `R ⧸ v.asIdeal` is finite, then for `S ⊆ T`, `tameKernel R F T` is finitely
generated iff `tameKernel R F S` is finitely generated. -/
theorem fg_tameKernel_finset_iff_of_finite_quotient
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum R, Finite (R ⧸ v.asIdeal))
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum R)} (hST : S ⊆ T) :
    AddGroup.FG (DedekindBoundary.tameKernel R F (T : Set _)) ↔
      AddGroup.FG (DedekindBoundary.tameKernel R F (S : Set _)) := by
  classical
  rw [← Finset.union_sdiff_of_subset hST]
  exact fg_tameKernel_union_disjoint R F hfin S (T \ S) Finset.disjoint_sdiff

/-- **Dedekind Finite-Set Localization Invariance of Finiteness**: if every height-one prime
quotient `R ⧸ v.asIdeal` is finite, then for `S ⊆ T`, `tameKernel R F T` is finite iff
`tameKernel R F S` is finite. -/
theorem finite_tameKernel_finset_iff_of_finite_quotient
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum R, Finite (R ⧸ v.asIdeal))
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum R)} (hST : S ⊆ T) :
    Finite (DedekindBoundary.tameKernel R F (T : Set _)) ↔
      Finite (DedekindBoundary.tameKernel R F (S : Set _)) := by
  classical
  rw [← Finset.union_sdiff_of_subset hST]
  exact finite_tameKernel_union_disjoint R F hfin S (T \ S) Finset.disjoint_sdiff

/-- **Dedekind Finite-Set Index Divisibility**: under `∀ v, Finite (R ⧸ v.asIdeal)` and `S ⊆ T`,
`Nat.card (tameKernel R F T)` divides
`Nat.card (tameKernel R F S) * ∏ v ∈ T \ S, (Nat.card (R ⧸ v.asIdeal) - 1)`. -/
theorem card_tameKernel_finset_dvd_of_finite_quotient
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum R, Finite (R ⧸ v.asIdeal))
    [DecidableEq (IsDedekindDomain.HeightOneSpectrum R)]
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum R)} (hST : S ⊆ T) :
    Nat.card (DedekindBoundary.tameKernel R F (T : Set _)) ∣
      Nat.card (DedekindBoundary.tameKernel R F (S : Set _)) *
        ∏ v ∈ T \ S, (Nat.card (R ⧸ v.asIdeal) - 1) := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset hST]
  exact card_tameKernel_union_disjoint_dvd R F hfin S (T \ S) Finset.disjoint_sdiff

/-- **Dedekind Exact Finite-$S$ Order Formula Under Global Boundary Surjectivity**: when every
height-one prime quotient is finite and `globalTameBoundary R F` is surjective, every finite set
`S` satisfies
`Nat.card (tameKernel R F S) =
Nat.card (integralTameKernel R F) * ∏ v ∈ S, (Nat.card (R ⧸ v.asIdeal) - 1)`. -/
theorem card_tameKernel_finset_eq_of_global_surjective
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum R, Finite (R ⧸ v.asIdeal))
    (hsurj : Function.Surjective (DedekindBoundary.globalTameBoundary R F))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R)) :
    Nat.card (DedekindBoundary.tameKernel R F (S : Set _)) =
      Nat.card (DedekindBoundary.integralTameKernel R F) *
        ∏ v ∈ S, (Nat.card (R ⧸ v.asIdeal) - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, DedekindBoundary.tameKernel_empty_eq_integralTameKernel,
      Finset.prod_empty, mul_one]
  | insert v₀ S' hv₀ ih =>
    have hv₀_not : v₀ ∉ (S' : Set _) := Finset.mem_coe.not.mpr hv₀
    have _ : Finite (R ⧸ v₀.asIdeal) := hfin v₀
    rw [Finset.coe_insert, Finset.prod_insert hv₀,
      card_tameKernel_insert_eq_of_surjective R F hv₀_not
        (singlePrimeLocalizationBoundary_surjective_of_global R F hsurj hv₀_not), ih]
    ring

end DedekindLocalizationInvariance

/-! ### Part 2: DVR and Dedekind Ring-Isomorphism Functoriality -/

section RingEquivFunctoriality

/-- **DVR Valuation Invariance**: if `e : A₁ ≃+* A₂` is a ring isomorphism between discrete
valuation rings sharing a fraction field `F` compatibly with `algebraMap`, then
`TauCeti.dvrAddVal A₂ a = TauCeti.dvrAddVal A₁ a` for all `a : Fˣ`. -/
theorem dvrAddVal_eq_of_ringEquiv
    {A₁ A₂ F : Type*} [CommRing A₁] [IsDomain A₁] [IsDiscreteValuationRing A₁]
    [CommRing A₂] [IsDomain A₂] [IsDiscreteValuationRing A₂]
    [Field F] [Algebra A₁ F] [IsFractionRing A₁ F] [Algebra A₂ F] [IsFractionRing A₂ F]
    (e : A₁ ≃+* A₂) (he : ∀ r : A₁, algebraMap A₂ F (e r) = algebraMap A₁ F r)
    (a : Fˣ) :
    TauCeti.dvrAddVal A₂ a = TauCeti.dvrAddVal A₁ a := by
  obtain ⟨ϖ₁, hϖ₁⟩ := IsDiscreteValuationRing.exists_irreducible A₁
  have hπ₁ : algebraMap A₁ F ϖ₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap A₁ F) (IsFractionRing.injective A₁ F)).mpr hϖ₁.ne_zero
  have hϖ₂ : Irreducible (e ϖ₁) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hϖ₁
  have hπ₂ : algebraMap A₂ F (e ϖ₁) ≠ 0 := he ϖ₁ ▸ hπ₁
  obtain ⟨α, u₁, ha_smul⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ₁ a.ne_zero
  have ha₁ :
      a = Units.map (algebraMap A₁ F : A₁ →* F) u₁ * Units.mk0 (algebraMap A₁ F ϖ₁) hπ₁ ^ α :=
    Units.ext (by simpa [Units.smul_def, Algebra.smul_def] using ha_smul)
  let u₂ : A₂ˣ := Units.map (e : A₁ →* A₂) u₁
  have hu_eq : Units.map (algebraMap A₂ F : A₂ →* F) u₂ =
      Units.map (algebraMap A₁ F : A₁ →* F) u₁ := Units.ext (he (u₁ : A₁))
  have hπ_eq : Units.mk0 (algebraMap A₂ F (e ϖ₁)) hπ₂ = Units.mk0 (algebraMap A₁ F ϖ₁) hπ₁ :=
    Units.ext (he ϖ₁)
  have ha₂ :
      a = Units.map (algebraMap A₂ F : A₂ →* F) u₂ *
        Units.mk0 (algebraMap A₂ F (e ϖ₁)) hπ₂ ^ α := by
    rw [hu_eq, hπ_eq]
    exact ha₁
  rw [TauCeti.dvrAddVal_eq_of_irreducible A₁ hϖ₁ hπ₁ u₁ α ha₁,
    TauCeti.dvrAddVal_eq_of_irreducible A₂ hϖ₂ hπ₂ u₂ α ha₂]

/-- **DVR Tame-Homomorphism Compatibility**: along a ring isomorphism `e : A₁ ≃+* A₂` of discrete
valuation rings compatible with `algebraMap` into `F`, `TauCeti.milnorKTameHom A₂ F` equals
`TauCeti.milnorKTameHom A₁ F` composed with the residue-unit equivalence induced by `e`. -/
theorem milnorKTameHom_mapEquiv
    {A₁ A₂ F : Type*} [CommRing A₁] [IsDomain A₁] [IsDiscreteValuationRing A₁]
    [CommRing A₂] [IsDomain A₂] [IsDiscreteValuationRing A₂]
    [Field F] [Algebra A₁ F] [IsFractionRing A₁ F] [Algebra A₂ F] [IsFractionRing A₂ F]
    (e : A₁ ≃+* A₂) (he : ∀ r : A₁, algebraMap A₂ F (e r) = algebraMap A₁ F r)
    (z : TauCeti.MilnorKGroup F 2) :
    TauCeti.milnorKTameHom A₂ F z =
      (Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv e).toMulEquiv).toAdditive
        (TauCeti.milnorKTameHom A₁ F z) := by
  let φ : TauCeti.MilnorKGroup F 2 →+ Additive (IsLocalRing.ResidueField A₂)ˣ :=
    (Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv e).toMulEquiv).toAdditive.toAddMonoidHom.comp
      (TauCeti.milnorKTameHom A₁ F)
  suffices hhom : TauCeti.milnorKTameHom A₂ F = φ by
    exact DFunLike.congr_fun hhom z
  refine DedekindBoundary.milnorKGroupTwo_hom_ext fun a b ↦ ?_
  simp only [φ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    TauCeti.milnorKTameHom_milnorSymbolTwo]
  let u₁ : A₁ˣ := TauCeti.tameUnit A₁ F a b
  let u₂ : A₂ˣ := Units.map (e : A₁ →* A₂) u₁
  have hu₂_map :
      Units.map (algebraMap A₂ F : A₂ →* F) u₂ =
        (-1 : Fˣ) ^ (TauCeti.dvrAddVal A₂ a * TauCeti.dvrAddVal A₂ b) *
          a ^ TauCeti.dvrAddVal A₂ b * b ^ (-TauCeti.dvrAddVal A₂ a) := by
    have hu_eq : Units.map (algebraMap A₂ F : A₂ →* F) u₂ =
        Units.map (algebraMap A₁ F : A₁ →* F) u₁ := Units.ext (he (u₁ : A₁))
    rw [hu_eq, TauCeti.tameUnit_spec, dvrAddVal_eq_of_ringEquiv e he a,
      dvrAddVal_eq_of_ringEquiv e he b]
  rw [TauCeti.tameSymbol_eq_of_units_map A₂ F hu₂_map, TauCeti.tameSymbol_def]
  congr 1

/-- Pullback of a height-one prime `w` of `B` along a ring isomorphism `f : A ≃+* B` of
commutative rings. -/
@[expose]
def comapHeightOneSpectrum
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (w : IsDedekindDomain.HeightOneSpectrum B) :
    IsDedekindDomain.HeightOneSpectrum A where
  asIdeal := Ideal.comap f.toRingHom w.asIdeal
  isPrime := Ideal.IsPrime.comap f.toRingHom
  ne_bot := by
    intro hbot
    obtain ⟨y, hyw, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have hmem : f.symm y ∈ Ideal.comap f.toRingHom w.asIdeal := by
      change f (f.symm y) ∈ w.asIdeal
      rwa [f.apply_symm_apply]
    rw [hbot, Submodule.mem_bot] at hmem
    exact hy0 (by rw [← f.apply_symm_apply y, hmem, map_zero])

/-- Underlying prime ideal of `comapHeightOneSpectrum`. -/
@[simp]
theorem comapHeightOneSpectrum_asIdeal
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (w : IsDedekindDomain.HeightOneSpectrum B) :
    (comapHeightOneSpectrum f w).asIdeal = Ideal.comap f.toRingHom w.asIdeal :=
  rfl

private lemma comapHeightOneSpectrum_symm_apply
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (v : IsDedekindDomain.HeightOneSpectrum A) :
    comapHeightOneSpectrum f (comapHeightOneSpectrum f.symm v) = v := by
  ext x
  change f.symm (f x) ∈ v.asIdeal ↔ x ∈ v.asIdeal
  rw [f.symm_apply_apply]

private lemma comapHeightOneSpectrum_primeCompl_map
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (w : IsDedekindDomain.HeightOneSpectrum B) :
    Submonoid.map f.toMonoidHom (comapHeightOneSpectrum f w).asIdeal.primeCompl =
      w.asIdeal.primeCompl := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    change f (f.symm y) ∉ w.asIdeal
    rwa [f.apply_symm_apply]

private noncomputable def comapLocalizationEquiv
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (w : IsDedekindDomain.HeightOneSpectrum B) :
    Localization.AtPrime (comapHeightOneSpectrum f w).asIdeal ≃+*
      Localization.AtPrime w.asIdeal :=
  IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (comapHeightOneSpectrum f w).asIdeal)
    (Localization.AtPrime w.asIdeal) f (comapHeightOneSpectrum_primeCompl_map f w)

private lemma comapLocalizationEquiv_algebraMap
    {A B F : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Field F] [Algebra A F] [IsFractionRing A F] [Algebra B F] [IsFractionRing B F]
    (f : A ≃+* B) (hf : ∀ r : A, algebraMap B F (f r) = algebraMap A F r)
    (w : IsDedekindDomain.HeightOneSpectrum B)
    (t : Localization.AtPrime (comapHeightOneSpectrum f w).asIdeal) :
    algebraMap (Localization.AtPrime w.asIdeal) F (comapLocalizationEquiv f w t) =
      algebraMap (Localization.AtPrime (comapHeightOneSpectrum f w).asIdeal) F t := by
  have hhom :
      (algebraMap (Localization.AtPrime w.asIdeal) F).comp
        (comapLocalizationEquiv f w).toRingHom =
      algebraMap (Localization.AtPrime (comapHeightOneSpectrum f w).asIdeal) F := by
    refine IsLocalization.ringHom_ext (comapHeightOneSpectrum f w).asIdeal.primeCompl ?_
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    change algebraMap (Localization.AtPrime w.asIdeal) F
      (comapLocalizationEquiv f w (algebraMap A _ r)) = _
    rw [comapLocalizationEquiv,
      IsLocalization.ringEquivOfRingEquiv_eq (comapHeightOneSpectrum_primeCompl_map f w) r,
      ← IsScalarTower.algebraMap_apply B (Localization.AtPrime w.asIdeal) F,
      ← IsScalarTower.algebraMap_apply A
        (Localization.AtPrime (comapHeightOneSpectrum f w).asIdeal) F,
      hf r]
  exact DFunLike.congr_fun hhom t

/-- **Functoriality of `tameKernel` Along Dedekind Ring Isomorphisms**: for `e : R₁ ≃+* R₂`
compatible with `algebraMap` into `F` and any set `S` of height-one primes of `R₁`,
`tameKernel R₂ F (comapHeightOneSpectrum e ⁻¹' S) = tameKernel R₁ F S`. -/
theorem tameKernel_eq_comap_of_ringEquiv
    {R₁ R₂ F : Type*} [CommRing R₁] [IsDedekindDomain R₁] [CommRing R₂] [IsDedekindDomain R₂]
    [Field F] [Algebra R₁ F] [IsFractionRing R₁ F] [Algebra R₂ F] [IsFractionRing R₂ F]
    (e : R₁ ≃+* R₂) (he : ∀ r : R₁, algebraMap R₂ F (e r) = algebraMap R₁ F r)
    (S : Set (IsDedekindDomain.HeightOneSpectrum R₁)) :
    DedekindBoundary.tameKernel R₂ F (comapHeightOneSpectrum e ⁻¹' S) =
      DedekindBoundary.tameKernel R₁ F S := by
  ext z
  rw [DedekindBoundary.mem_tameKernel_iff, DedekindBoundary.mem_tameKernel_iff]
  constructor
  · intro hz v hv
    let w := comapHeightOneSpectrum e.symm v
    have hvw : comapHeightOneSpectrum e w = v := comapHeightOneSpectrum_symm_apply e v
    have hw : w ∉ comapHeightOneSpectrum e ⁻¹' S := by
      change comapHeightOneSpectrum e w ∉ S
      rwa [hvw]
    have hzw : DedekindBoundary.heightOneTameHom R₂ F w z = 0 := hz w hw
    rw [← hvw]
    rw [DedekindBoundary.heightOneTameHom_def] at hzw ⊢
    have hmap := milnorKTameHom_mapEquiv (comapLocalizationEquiv e w)
      (comapLocalizationEquiv_algebraMap e he w) z
    rw [hzw] at hmap
    let φ := (Units.mapEquiv
      (IsLocalRing.ResidueField.mapEquiv (comapLocalizationEquiv e w)).toMulEquiv).toAdditive
    exact φ.injective (hmap.symm.trans (map_zero φ).symm)
  · intro hz w hw
    have hzv : DedekindBoundary.heightOneTameHom R₁ F (comapHeightOneSpectrum e w) z = 0 :=
      hz (comapHeightOneSpectrum e w) hw
    rw [DedekindBoundary.heightOneTameHom_def] at hzv ⊢
    rw [milnorKTameHom_mapEquiv (comapLocalizationEquiv e w)
      (comapLocalizationEquiv_algebraMap e he w) z, hzv, map_zero]

/-- **Functoriality of `integralTameKernel` Along Dedekind Ring Isomorphisms**: if `e : R₁ ≃+* R₂`
is a ring isomorphism between Dedekind domains sharing a common fraction field `F` compatibly with
`algebraMap`, then `DedekindBoundary.integralTameKernel R₁ F =
DedekindBoundary.integralTameKernel R₂ F`. -/
theorem integralTameKernel_eq_of_ringEquiv
    {R₁ R₂ F : Type*} [CommRing R₁] [IsDedekindDomain R₁] [CommRing R₂] [IsDedekindDomain R₂]
    [Field F] [Algebra R₁ F] [IsFractionRing R₁ F] [Algebra R₂ F] [IsFractionRing R₂ F]
    (e : R₁ ≃+* R₂) (he : ∀ r : R₁, algebraMap R₂ F (e r) = algebraMap R₁ F r) :
    DedekindBoundary.integralTameKernel R₁ F =
      DedekindBoundary.integralTameKernel R₂ F := by
  have h := (tameKernel_eq_comap_of_ringEquiv e he ∅).symm
  simpa only [Set.preimage_empty, DedekindBoundary.tameKernel_empty_eq_integralTameKernel] using h

end RingEquivFunctoriality

end PaperLib.NumberTheory.Iwasawa.TameKernelFinite.LocalizationInvariance

end
