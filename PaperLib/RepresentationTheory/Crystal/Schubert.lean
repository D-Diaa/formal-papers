module

public import PaperLib.GroupTheory.Coxeter.CosetInterval
public import PaperLib.RepresentationTheory.Crystal.PathDemazure

import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Extremal Lakshmibai--Seshadri Paths, Crystal Demazure Atoms, and Polo's Conjecture

For a finite reduced root datum `P : RootDatum ι X Y` with base `b : P.Base` and dominant weight
`lam : X` (`hlam : lam ∈ P.dominantChamber b`), this module develops intrinsic subset formal
characters `crystalSetCharacter` without external `Fintype` or `DecidableEq` binders, constructs
extremal LS paths `extremalPath lam w` and proves multiplicity-one uniqueness of extremal weights
in `crystal hlam`, introduces the right key map `rightKey` and crystal Demazure atoms
`crystalDemazureAtom lam w`, and formulates Schubert crystal subsets `schubertCrystalSet`, Schubert
characters `schubertCharacter`, and Polo's Conjecture `PoloCharacterConjecture` together with its
unconditional `(1, 1)` base case and conditional Demazure-atom positivity consequence.

## Main declarations

* `TauCeti.LSPath.crystalSetCharacter`, `TauCeti.LSPath.eq_of_subset_of_crystalSetCharacter_eq`,
  `TauCeti.LSPath.crystalSetCharacter_stringSaturate`,
  `TauCeti.LSPath.crystalSetCharacter_demazureSet_of_isReduced`: intrinsic subset formal characters.
* `TauCeti.LSPath.extremalPath`, `TauCeti.LSPath.crystal_wt_eq_smul_iff`,
  `TauCeti.LSPath.stringReflection_extremalPath`: extremal LS paths and multiplicity-one uniqueness.
* `TauCeti.LSPath.rightKey`, `TauCeti.LSPath.crystalDemazureSet_subset_iff_bruhatLE`,
  `TauCeti.LSPath.crystalDemazureAtom`,
  `TauCeti.LSPath.crystalDemazureSet_eq_biUnion_crystalDemazureAtom`: right keys and Demazure atoms.
* `TauCeti.LSPath.IsLowerBruhatIdeal`, `TauCeti.LSPath.lowerBruhatClosure`,
  `TauCeti.LSPath.schubertCrystalSet`, `TauCeti.LSPath.schubertCharacter`,
  `TauCeti.LSPath.PoloCharacterConjecture`, `TauCeti.LSPath.demazureCharacter_mul_one_one`,
  `TauCeti.LSPath.poloCharacterConjecture_imp_atom_positive`: Schubert crystals and Polo's
  Conjecture.
-/

public section
open RootPairing

namespace TauCeti.LSPath

open PaperLib.LSPath

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-! ### Intrinsic subset formal character of Lakshmibai--Seshadri path crystals -/

section CrystalSetCharacter
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}
@[instance_reducible] private noncomputable def fintypeLSPath
    (hlam : lam ∈ P.dominantChamber b) : Fintype (LSPath P b lam) :=
  @Fintype.ofFinite _ (by have := P.flip_isReduced; exact LSPath.finite hlam)

/-- Intrinsic formal character $\sum_{\pi \in S} e^{\mathrm{wt}(\pi)}$ of `S : Set (LSPath P b lam)`
in `AddMonoidAlgebra ℤ X`, constructed directly from finiteness of `LSPath P b lam`. -/
noncomputable def crystalSetCharacter (hlam : lam ∈ P.dominantChamber b)
    (S : Set (LSPath P b lam)) : AddMonoidAlgebra ℤ X :=
  let _ : Fintype (LSPath P b lam) :=
    @Fintype.ofFinite _ (by have := P.flip_isReduced; exact LSPath.finite hlam)
  (crystal hlam).setCharacter S

theorem crystalSetCharacter_def (hlam : lam ∈ P.dominantChamber b) (S : Set (LSPath P b lam)) :
    crystalSetCharacter hlam S =
      (let _ : Fintype (LSPath P b lam) :=
        @Fintype.ofFinite _ (by have := P.flip_isReduced; exact LSPath.finite hlam)
      (crystal hlam).setCharacter S) := (rfl)

@[simp, grind =] theorem crystalSetCharacter_eq_setCharacter (hlam : lam ∈ P.dominantChamber b)
    [Fintype (LSPath P b lam)] (S : Set (LSPath P b lam)) :
    crystalSetCharacter hlam S = (crystal hlam).setCharacter S := by
  rw [crystalSetCharacter_def]
  exact congrArg (fun inst ↦ @NormalCrystal.setCharacter _ _ _ _ _ _ _ _ (crystal hlam) inst S)
    (Subsingleton.elim _ _)

@[simp, grind =] theorem crystalSetCharacter_empty (hlam : lam ∈ P.dominantChamber b) :
    crystalSetCharacter hlam ∅ = 0 := by
  let _ := fintypeLSPath hlam
  rw [crystalSetCharacter_eq_setCharacter, NormalCrystal.setCharacter_empty]

@[simp, grind =] theorem crystalSetCharacter_singleton (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) :
    crystalSetCharacter hlam {π} = AddMonoidAlgebra.single ((crystal hlam).wt π) 1 := by
  let _ := fintypeLSPath hlam
  rw [crystalSetCharacter_eq_setCharacter, NormalCrystal.setCharacter_singleton]

/-- Additivity of `crystalSetCharacter` across disjoint subsets of `LSPath P b lam`. -/
theorem crystalSetCharacter_union_disjoint (hlam : lam ∈ P.dominantChamber b)
    {S T : Set (LSPath P b lam)} (hST : Disjoint S T) :
    crystalSetCharacter hlam (S ∪ T) = crystalSetCharacter hlam S + crystalSetCharacter hlam T := by
  let _ := fintypeLSPath hlam
  rw [crystalSetCharacter_eq_setCharacter, crystalSetCharacter_eq_setCharacter,
    crystalSetCharacter_eq_setCharacter, (crystal hlam).setCharacter_union_disjoint hST]

/-- Finite pairwise-disjoint indexed-union additivity of `crystalSetCharacter`. -/
theorem crystalSetCharacter_biUnion_disjoint {α : Type*} (hlam : lam ∈ P.dominantChamber b)
    (s : Finset α) (f : α → Set (LSPath P b lam)) (hs : (s : Set α).PairwiseDisjoint f) :
    crystalSetCharacter hlam (⋃ a ∈ s, f a) = ∑ a ∈ s, crystalSetCharacter hlam (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      crystalSetCharacter_empty, Finset.sum_empty]
  | insert a s ha ih =>
    have hdisj : Disjoint (f a) (⋃ b ∈ s, f b) := Set.disjoint_iUnion₂_right.mpr fun b hb ↦
      hs (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    rw [Finset.set_biUnion_insert, crystalSetCharacter_union_disjoint hlam hdisj,
      ih (hs.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))), Finset.sum_insert ha]

@[simp, grind =] theorem coeff_crystalSetCharacter (hlam : lam ∈ P.dominantChamber b)
    (S : Set (LSPath P b lam)) (μ : X) :
    (crystalSetCharacter hlam S).coeff μ =
      (Nat.card {π : LSPath P b lam // π ∈ S ∧ (crystal hlam).wt π = μ} : ℤ) := by
  let _ := fintypeLSPath hlam
  rw [crystalSetCharacter_eq_setCharacter, NormalCrystal.coeff_setCharacter]

/-- Subset rigidity: if `S ⊆ T` have equal `crystalSetCharacter`, then `S = T`. -/
theorem eq_of_subset_of_crystalSetCharacter_eq (hlam : lam ∈ P.dominantChamber b)
    {S T : Set (LSPath P b lam)} (hST : S ⊆ T)
    (hch : crystalSetCharacter hlam S = crystalSetCharacter hlam T) : S = T := by
  have := P.flip_isReduced; have := LSPath.finite hlam
  have hdiff : crystalSetCharacter hlam (T \ S) = 0 := by
    have hu := crystalSetCharacter_union_disjoint hlam (disjoint_sdiff_self_right (x := S) (y := T))
    rw [Set.union_sdiff_cancel hST, hch] at hu; exact left_eq_add.mp hu
  refine Set.Subset.antisymm hST fun π hπT ↦ by
    by_contra hπS
    have hpos : 0 < Nat.card {η : LSPath P b lam // η ∈ T \ S ∧
        (crystal hlam).wt η = (crystal hlam).wt π} :=
      @Nat.card_pos _ ⟨⟨π, ⟨hπT, hπS⟩, rfl⟩⟩ _
    have hc := coeff_crystalSetCharacter hlam (T \ S) ((crystal hlam).wt π)
    have hc0 : (crystalSetCharacter hlam (T \ S)).coeff ((crystal hlam).wt π) = 0 := by
      rw [hdiff]; simp
    omega

/-- Downward `i`-string saturation acts on `crystalSetCharacter hlam S` by `P.demazureOperator i`
whenever `(crystal hlam).HasDemazureStringProp i S` holds. -/
theorem crystalSetCharacter_stringSaturate (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    {S : Set (LSPath P b lam)} (hS : (crystal hlam).HasDemazureStringProp i S) :
    crystalSetCharacter hlam ((crystal hlam).stringSaturate i S) =
      P.demazureOperator i (crystalSetCharacter hlam S) := by
  let _ := fintypeLSPath hlam
  rw [crystalSetCharacter_eq_setCharacter, crystalSetCharacter_eq_setCharacter,
    (crystal hlam).setCharacter_stringSaturate i hS]

/-- Intrinsic reduced-word **Demazure character formula** for `crystalDemazureSet lam w`. -/
theorem crystalSetCharacter_demazureSet_of_isReduced (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {ω : List b.support} (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hw : (weylCoxeterSystem P b).wordProd ω = w) :
    crystalSetCharacter hlam (crystalDemazureSet (P := P) (b := b) lam w) =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod (AddMonoidAlgebra.single lam 1) := by
  let _ := fintypeLSPath hlam
  rw [crystalSetCharacter_eq_setCharacter, setCharacter_demazureSet_of_isReduced hlam hω hw]

end CrystalSetCharacter

/-! ### Extremal weight paths and multiplicity-one uniqueness -/

section ExtremalPath
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- The **extremal Lakshmibai--Seshadri path** of shape `lam` in direction `w : P.weylGroup`,
running in one straight segment along the minimal coset representative of `w`. -/
noncomputable def extremalPath (lam : X) (w : P.weylGroup) : LSPath P b lam where
  length := 0
  dir _ := ⟨(weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w,
    (weylCoxeterSystem P b).isMinimalCosetRep_minimalCosetRep _ _⟩
  time := ![0, 1]
  time_zero := rfl
  time_last := rfl
  strictMono_time := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; simp
  dir_succ_ne j := j.elim0
  exists_isAChain j := j.elim0

theorem extremalPath_def (lam : X) (w : P.weylGroup) :
    extremalPath (P := P) (b := b) lam w =
      { length := 0
        dir := fun _ ↦ ⟨(weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w,
          (weylCoxeterSystem P b).isMinimalCosetRep_minimalCosetRep _ _⟩
        time := ![0, 1]
        time_zero := rfl
        time_last := rfl
        strictMono_time := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; simp
        dir_succ_ne := fun j ↦ j.elim0
        exists_isAChain := fun j ↦ j.elim0 } := (rfl)

@[simp, grind =] theorem length_extremalPath (lam : X) (w : P.weylGroup) :
    (extremalPath (P := P) (b := b) lam w).length = 0 := (rfl)

@[simp, grind =] theorem dir_zero_extremalPath (lam : X) (w : P.weylGroup) :
    ((extremalPath (P := P) (b := b) lam w).dir 0).1 =
      (weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w := (rfl)

@[simp, grind =] theorem extremalPath_one (lam : X) :
    extremalPath (P := P) (b := b) lam 1 = straight lam :=
  ((extremalPath lam 1).eq_straight_iff_dir_zero_eq_one).mpr
    (((weylCoxeterSystem P b).isMinimalCosetRep_one _).minimalCosetRep_eq _)

private theorem minimalCosetRep_wallIndices_smul (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) :
    (weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w • lam = w • lam := by
  have := P.flip_isReduced
  exact (inv_mul_mem_parabolic_wallIndices_iff hlam).mp
    ((weylCoxeterSystem P b).inv_mul_minimalCosetRep_mem (P.wallIndices b lam) w)

/-- Two Weyl-group elements acting identically on dominant `lam` define the same `extremalPath`. -/
theorem extremalPath_eq_of_smul_eq (hlam : lam ∈ P.dominantChamber b) {w w' : P.weylGroup}
    (h : w • lam = w' • lam) :
    extremalPath (P := P) (b := b) lam w = extremalPath (P := P) (b := b) lam w' := by
  have := P.flip_isReduced
  have hm : (weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w =
      (weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w' :=
    (weylCoxeterSystem P b).minimalCosetRep_eq_minimalCosetRep_iff.mpr
      ((inv_mul_mem_parabolic_wallIndices_iff hlam).mpr h.symm)
  exact LSPath.ext (by simp [extremalPath, List.ofFn_succ, hm]) rfl

@[simp, grind =] theorem toPLPath_extremalPath (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup)
    (𝕜 : Type*) {V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (f : X →+ V) :
    (extremalPath (P := P) (b := b) lam w).toPLPath 𝕜 f = PLPath.straight 𝕜 (f (w • lam)) := by
  simp [toPLPath_def, timed_def, duration_def, extremalPath, PLPath.straight_def, List.ofFn_succ,
    minimalCosetRep_wallIndices_smul hlam w]

/-- The crystal weight of `extremalPath lam w` in `crystal hlam` equals `w • lam`. -/
@[simp, grind =] theorem crystal_wt_extremalPath (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) : (crystal hlam).wt (extremalPath lam w) = w • lam :=
  ratWeightMap_injective P
    (by rw [ratWeightMap_crystal_wt, toPLPath_extremalPath hlam, PLPath.endpoint_straight])

private theorem toLinearMap_sum_map_root_twoWeylVector :
    ∀ ω : List b.support,
      P.toLinearMap ((ω.map fun i : b.support ↦ P.root i).sum) (twoWeylVector P.flip b.flip) =
        2 * (ω.length : ℤ)
  | [] => by simp
  | i :: ω => by
    have := P.flip_isReduced
    have hi : P.toLinearMap (P.root i) (twoWeylVector P.flip b.flip) = 2 := by
      simpa only [RootPairing.coroot', RootPairing.flip_toLinearMap, RootPairing.flip_coroot,
        LinearMap.flip_apply] using coroot'_twoWeylVector P.flip b.flip i.prop
    rw [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, hi,
      toLinearMap_sum_map_root_twoWeylVector ω, List.length_cons]
    push_cast; ring

/-- **Highest-weight multiplicity-one**: `(crystal hlam).wt π = lam ↔ π = straight lam`. -/
theorem crystal_wt_eq_self_iff (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    (crystal hlam).wt π = lam ↔ π = straight lam := by
  refine ⟨fun hwt ↦ ?_, fun h ↦ h ▸ crystal_wt_straight hlam⟩
  obtain ⟨ω, hω⟩ := exists_crystal_fWord_straight_eq_some hlam π
  have hsub := (crystal hlam).wt_of_fWord_eq_some hω
  rw [hwt, crystal_wt_straight hlam] at hsub
  have hsum : (ω.map fun i : b.support ↦ P.root i).sum = 0 := sub_eq_self.mp hsub.symm
  have hlen0 : ω = [] := by
    apply List.eq_nil_of_length_eq_zero
    have h2 := toLinearMap_sum_map_root_twoWeylVector (P := P) (b := b) ω
    rw [hsum, map_zero, LinearMap.zero_apply] at h2; omega
  rw [hlen0, NormalCrystal.fWord_nil, Option.some.injEq] at hω; exact hω.symm

/-- Every extremal weight `w • lam` occurs with multiplicity `1` in `crystal hlam`. -/
theorem card_crystal_wt_eq_smul (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup) :
    Nat.card {π : LSPath P b lam // (crystal hlam).wt π = w • lam} = 1 := by
  let _ := fintypeLSPath hlam
  have hinv := (isWeylInvariant_iff P _).mp (isWeylInvariant_formalCharacter_crystal hlam) w lam
  rw [(crystal hlam).coeff_formalCharacter, (crystal hlam).coeff_formalCharacter] at hinv
  have h1 : Nat.card {π : LSPath P b lam // (crystal hlam).wt π = lam} = 1 := by
    have : Unique {π : LSPath P b lam // (crystal hlam).wt π = lam} :=
      { default := ⟨straight lam, crystal_wt_straight hlam⟩
        uniq := fun x ↦ Subtype.ext ((crystal_wt_eq_self_iff hlam x.1).mp x.2) }
    exact Nat.card_unique
  rw [h1] at hinv; exact_mod_cast hinv

/-- **Multiplicity-one uniqueness of extremal LS paths**: `(crystal hlam).wt π = w • lam` holds if
and only if `π = extremalPath lam w`. -/
@[simp, grind =] theorem crystal_wt_eq_smul_iff (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) (π : LSPath P b lam) :
    (crystal hlam).wt π = w • lam ↔ π = extremalPath lam w := by
  refine ⟨fun hπ ↦ ?_, fun h ↦ h ▸ crystal_wt_extremalPath hlam w⟩
  obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp (card_crystal_wt_eq_smul hlam w)
  have h1 : (⟨π, hπ⟩ : {η : LSPath P b lam // (crystal hlam).wt η = w • lam}) = x := hx _
  have h2 : (⟨extremalPath lam w, crystal_wt_extremalPath hlam w⟩ :
      {η : LSPath P b lam // (crystal hlam).wt η = w • lam}) = x := hx _
  exact congrArg Subtype.val (h1.trans h2.symm)

/-- Kashiwara's `i`-string reflection permutes extremal LS paths via left multiplication by `sᵢ`. -/
@[simp, grind =] theorem stringReflection_extremalPath (hlam : lam ∈ P.dominantChamber b)
    (i : b.support) (w : P.weylGroup) :
    (crystal hlam).stringReflection i (extremalPath lam w) =
      extremalPath lam ((weylCoxeterSystem P b).simple i * w) := by
  have := P.flip_isReduced
  rw [← crystal_wt_eq_smul_iff hlam, (crystal hlam).wt_stringReflection,
    crystal_wt_extremalPath, simple_mul_smul_eq_reflection]

private theorem crystal_ε_cast_extremalPath (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (w : P.weylGroup) :
    ((crystal hlam).ε i (extremalPath lam w) : ℚ) = -min 0 (P.coroot' i (w • lam) : ℚ) := by
  rw [crystal_ε_cast, toPLPath_extremalPath hlam, PLPath.minHeight_straight,
    ratCorootForm_apply_ratWeightMap]

private theorem crystal_φ_cast_extremalPath (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (w : P.weylGroup) :
    ((crystal hlam).φ i (extremalPath lam w) : ℚ) =
      (P.coroot' i (w • lam) : ℚ) - min 0 (P.coroot' i (w • lam) : ℚ) := by
  rw [crystal_φ_cast, toPLPath_extremalPath hlam, PLPath.endpoint_straight,
    PLPath.minHeight_straight, ratCorootForm_apply_ratWeightMap]

/-- Raising `e i` vanishes at `extremalPath lam w` if and only if `0 ≤ P.coroot' i (w • lam)`. -/
theorem crystal_e_extremalPath_eq_none_iff (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (w : P.weylGroup) :
    (crystal hlam).e i (extremalPath lam w) = none ↔ 0 ≤ P.coroot' i (w • lam) := by
  rw [← (crystal hlam).ε_eq_zero_iff]; have hε := crystal_ε_cast_extremalPath hlam i w
  refine ⟨fun h0 ↦ ?_, fun hge ↦ ?_⟩
  · rw [h0, Nat.cast_zero] at hε; exact_mod_cast min_eq_left_iff.mp (neg_eq_zero.mp hε.symm)
  · have hge' : (0 : ℚ) ≤ (P.coroot' i (w • lam) : ℚ) := by exact_mod_cast hge
    rw [min_eq_left hge', neg_zero] at hε; exact_mod_cast hε

/-- `1 ≤ (crystal hlam).φ i (extremalPath lam w)` holds iff `0 < P.coroot' i (w • lam)`. -/
theorem one_le_crystal_φ_extremalPath_iff (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (w : P.weylGroup) :
    1 ≤ (crystal hlam).φ i (extremalPath lam w) ↔ 0 < P.coroot' i (w • lam) := by
  have hφ := crystal_φ_cast_extremalPath hlam i w
  refine ⟨fun h1 ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hle' : (P.coroot' i (w • lam) : ℚ) ≤ 0 := by exact_mod_cast hle
    rw [min_eq_right hle', sub_self] at hφ
    have h0 : (crystal hlam).φ i (extremalPath lam w) = 0 := by exact_mod_cast hφ
    omega
  · have hge' : (0 : ℚ) ≤ (P.coroot' i (w • lam) : ℚ) := by exact_mod_cast hpos.le
    rw [min_eq_left hge', sub_zero] at hφ
    have h1' : (1 : ℚ) ≤ ((crystal hlam).φ i (extremalPath lam w) : ℚ) := by
      rw [hφ]; exact_mod_cast hpos
    exact_mod_cast h1'

/-- Whenever `0 ≤ P.coroot' i (w • lam)`, `extremalPath lam w` satisfies `e i = none`. -/
theorem crystal_e_extremalPath_of_coroot'_nonneg (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {w : P.weylGroup} (hw : 0 ≤ P.coroot' i (w • lam)) :
    (crystal hlam).e i (extremalPath lam w) = none :=
  (crystal_e_extremalPath_eq_none_iff hlam i w).mpr hw

/-- Whenever `0 ≤ P.coroot' i (w • lam)`, lowering `extremalPath lam w` to the end of its
`i`-string yields `extremalPath lam (sᵢ * w)`. -/
theorem crystal_fIter_φ_extremalPath_of_coroot'_nonneg (hlam : lam ∈ P.dominantChamber b)
    {i : b.support} {w : P.weylGroup} (hw : 0 ≤ P.coroot' i (w • lam)) :
    (crystal hlam).fIter i ((crystal hlam).φ i (extremalPath lam w)) (extremalPath lam w) =
      some (extremalPath lam ((weylCoxeterSystem P b).simple i * w)) := by
  have hε : (crystal hlam).ε i (extremalPath lam w) = 0 :=
    (crystal hlam).ε_eq_zero_iff.mpr (crystal_e_extremalPath_of_coroot'_nonneg hlam hw)
  have hf := (crystal hlam).fIter_eq_some_stringReflection i (x := extremalPath lam w) (by omega)
  rwa [hε, Nat.sub_zero, stringReflection_extremalPath] at hf

/-- Whenever `1 ≤ (crystal hlam).φ i (extremalPath lam w)`, `extremalPath lam w` has `e i = none`
and lowers in `φ i` steps to `extremalPath lam (sᵢ * w)`. -/
theorem crystal_e_and_fIter_φ_extremalPath_of_one_le_φ (hlam : lam ∈ P.dominantChamber b)
    {i : b.support} {w : P.weylGroup} (hφ : 1 ≤ (crystal hlam).φ i (extremalPath lam w)) :
    (crystal hlam).e i (extremalPath lam w) = none ∧
      (crystal hlam).fIter i ((crystal hlam).φ i (extremalPath lam w)) (extremalPath lam w) =
        some (extremalPath lam ((weylCoxeterSystem P b).simple i * w)) := by
  have hw := ((one_le_crystal_φ_extremalPath_iff hlam i w).mp hφ).le
  exact ⟨crystal_e_extremalPath_of_coroot'_nonneg hlam hw,
    crystal_fIter_φ_extremalPath_of_coroot'_nonneg hlam hw⟩

end ExtremalPath

/-! ### Right key map, Bruhat containment, and crystal Demazure atoms -/

section RightKeyAndAtoms
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- The **right key** `τ₀(π) = (π.dir 0).1 ∈ P.weylGroup` of `π : LSPath P b lam`. -/
def rightKey (π : LSPath P b lam) : P.weylGroup := (π.dir 0).1

theorem rightKey_def (π : LSPath P b lam) : rightKey π = (π.dir 0).1 := (rfl)

/-- For every LS path `π`, `rightKey π` is a minimal coset representative modulo `wallIndices`. -/
theorem isMinimalCosetRep_rightKey (π : LSPath P b lam) :
    (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) (rightKey π) := (π.dir 0).2

@[simp, grind =] theorem rightKey_straight (lam : X) :
    rightKey (straight lam : LSPath P b lam) = 1 := dir_straight 0

@[simp, grind =] theorem rightKey_extremalPath (lam : X) (w : P.weylGroup) :
    rightKey (extremalPath (P := P) (b := b) lam w) =
      (weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w := (rfl)

/-- Membership in `crystalDemazureSet lam w` characterized via `rightKey π ≤ w` in Bruhat order. -/
theorem mem_crystalDemazureSet_iff_rightKey {w : P.weylGroup} {π : LSPath P b lam} :
    π ∈ crystalDemazureSet (P := P) (b := b) lam w ↔
      (weylCoxeterSystem P b).BruhatLE (rightKey π) w := mem_crystalDemazureSet_iff

/-- **Bruhat containment equivalence for Demazure LS subsets**: for any minimal coset representative
`v` modulo `P.wallIndices b lam`, `crystalDemazureSet lam v ⊆ crystalDemazureSet lam w ↔ v ≤ w`. -/
theorem crystalDemazureSet_subset_iff_bruhatLE {v w : P.weylGroup}
    (hv : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) v) :
    crystalDemazureSet (P := P) (b := b) lam v ⊆ crystalDemazureSet (P := P) (b := b) lam w ↔
      (weylCoxeterSystem P b).BruhatLE v w := by
  refine ⟨fun hsub ↦ ?_, crystalDemazureSet_mono⟩
  have hmem :
      extremalPath (P := P) (b := b) lam v ∈ crystalDemazureSet (P := P) (b := b) lam v := by
    rw [mem_crystalDemazureSet_iff, dir_zero_extremalPath, hv.minimalCosetRep_eq _]
  have hw := mem_crystalDemazureSet_iff.mp (hsub hmem)
  rwa [dir_zero_extremalPath, hv.minimalCosetRep_eq _] at hw

/-- The **crystal Demazure atom** $\mathcal{A}_\lambda(w)$ at `w : P.weylGroup`, removing all
strictly smaller Bruhat Demazure subsets `crystalDemazureSet lam v` (`v < w`). -/
def crystalDemazureAtom (lam : X) (w : P.weylGroup) : Set (LSPath P b lam) :=
  crystalDemazureSet (P := P) (b := b) lam w \
    ⋃ (v : P.weylGroup) (_ : (weylCoxeterSystem P b).BruhatLT v w),
      crystalDemazureSet (P := P) (b := b) lam v

theorem crystalDemazureAtom_def (lam : X) (w : P.weylGroup) :
    crystalDemazureAtom (P := P) (b := b) lam w =
      crystalDemazureSet (P := P) (b := b) lam w \
        ⋃ (v : P.weylGroup) (_ : (weylCoxeterSystem P b).BruhatLT v w),
          crystalDemazureSet (P := P) (b := b) lam v := (rfl)

/-- **Right-key characterization**: `π ∈ crystalDemazureAtom lam w ↔ rightKey π = w`. -/
@[simp, grind =] theorem mem_crystalDemazureAtom_iff_rightKey {w : P.weylGroup}
    {π : LSPath P b lam} :
    π ∈ crystalDemazureAtom (P := P) (b := b) lam w ↔ rightKey π = w := by
  rw [crystalDemazureAtom_def, Set.mem_sdiff, mem_crystalDemazureSet_iff_rightKey, Set.mem_iUnion₂]
  push Not
  refine ⟨fun ⟨hle, hnot⟩ ↦ ?_, fun hkey ↦ ⟨hkey ▸ (weylCoxeterSystem P b).bruhatLE_refl w, ?_⟩⟩
  · by_contra hne
    exact hnot (rightKey π) ((weylCoxeterSystem P b).bruhatLT_iff.mpr ⟨hle, hne⟩)
      (mem_crystalDemazureSet_iff_rightKey.mpr ((weylCoxeterSystem P b).bruhatLE_refl _))
  · intro v hlt hv
    exact hlt.ne (hlt.bruhatLE.antisymm (hkey ▸ mem_crystalDemazureSet_iff_rightKey.mp hv))

/-- For minimal coset `w`, `extremalPath lam w` belongs to `crystalDemazureAtom lam w`. -/
theorem extremalPath_mem_crystalDemazureAtom {w : P.weylGroup}
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) :
    extremalPath (P := P) (b := b) lam w ∈ crystalDemazureAtom (P := P) (b := b) lam w := by
  rw [mem_crystalDemazureAtom_iff_rightKey, rightKey_extremalPath, hw.minimalCosetRep_eq _]

/-- Every crystal Demazure atom at a minimal coset representative `w` is nonempty. -/
theorem nonempty_crystalDemazureAtom {w : P.weylGroup}
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) :
    (crystalDemazureAtom (P := P) (b := b) lam w).Nonempty :=
  ⟨extremalPath lam w, extremalPath_mem_crystalDemazureAtom hw⟩

/-- When `w` is not a minimal coset representative, `crystalDemazureAtom lam w` is empty. -/
theorem crystalDemazureAtom_eq_empty_of_not_isMinimalCosetRep {w : P.weylGroup}
    (hw : ¬(weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) :
    crystalDemazureAtom (P := P) (b := b) lam w = ∅ := by
  ext π; simp only [mem_crystalDemazureAtom_iff_rightKey, Set.mem_empty_iff_false, iff_false]
  rintro rfl; exact hw (isMinimalCosetRep_rightKey π)

/-- Distinct Weyl-group elements have disjoint crystal Demazure atoms. -/
theorem disjoint_crystalDemazureAtom {v w : P.weylGroup} (hne : v ≠ w) :
    Disjoint (crystalDemazureAtom (P := P) (b := b) lam v)
      (crystalDemazureAtom (P := P) (b := b) lam w) := by
  rw [Set.disjoint_iff_inter_eq_empty]; ext π
  simp only [Set.mem_inter_iff, mem_crystalDemazureAtom_iff_rightKey, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro rfl; exact hne

/-- **Atom partition**: `crystalDemazureSet lam w` is the disjoint union of `crystalDemazureAtom`
over minimal coset representatives `v ≤ w` in Bruhat order. -/
theorem crystalDemazureSet_eq_biUnion_crystalDemazureAtom (lam : X) (w : P.weylGroup) :
    crystalDemazureSet (P := P) (b := b) lam w =
      ⋃ v ∈ {u : P.weylGroup |
        (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) u ∧
          (weylCoxeterSystem P b).BruhatLE u w},
        crystalDemazureAtom (P := P) (b := b) lam v := by
  ext π
  simp only [mem_crystalDemazureSet_iff_rightKey, Set.mem_iUnion, Set.mem_ofPred_eq,
    mem_crystalDemazureAtom_iff_rightKey]
  exact ⟨fun h ↦ ⟨rightKey π, ⟨isMinimalCosetRep_rightKey π, h⟩, rfl⟩,
    fun ⟨_, ⟨_, hle⟩, hkey⟩ ↦ hkey ▸ hle⟩

@[simp, grind =] theorem crystalDemazureAtom_one (lam : X) :
    crystalDemazureAtom (P := P) (b := b) lam 1 = {straight lam} := by
  ext π; rw [mem_crystalDemazureAtom_iff_rightKey, Set.mem_singleton_iff, rightKey_def,
    eq_straight_iff_dir_zero_eq_one]

end RightKeyAndAtoms

/-! ### Schubert crystals, Schubert characters, and Polo's Conjecture -/

section BruhatIdeals
variable (P : RootDatum ι X Y) [Finite ι] [P.IsReduced] (b : P.Base)

/-- A subset `I : Set P.weylGroup` is a **lower Bruhat ideal** when `w ∈ I` and `v ≤ w → v ∈ I`. -/
def IsLowerBruhatIdeal (I : Set P.weylGroup) : Prop :=
  ∀ ⦃v w : P.weylGroup⦄, w ∈ I → (weylCoxeterSystem P b).BruhatLE v w → v ∈ I

theorem isLowerBruhatIdeal_def (I : Set P.weylGroup) :
    IsLowerBruhatIdeal P b I =
      (∀ ⦃v w : P.weylGroup⦄, w ∈ I → (weylCoxeterSystem P b).BruhatLE v w → v ∈ I) := (rfl)

@[simp, grind =] theorem isLowerBruhatIdeal_iff {I : Set P.weylGroup} :
    IsLowerBruhatIdeal P b I ↔
      ∀ ⦃v w : P.weylGroup⦄, w ∈ I → (weylCoxeterSystem P b).BruhatLE v w → v ∈ I := Iff.rfl

/-- `{1}` is a lower Bruhat ideal in `P.weylGroup`. -/
theorem isLowerBruhatIdeal_singleton_one : IsLowerBruhatIdeal P b ({1} : Set P.weylGroup) := by
  intro v w hw hvw; rw [Set.mem_singleton_iff] at hw ⊢
  exact (weylCoxeterSystem P b).bruhatLE_one_iff.mp (hw ▸ hvw)

/-- The **lower Bruhat closure** `{u | ∃ w ∈ gens, u ≤ w}` of `gens : Set P.weylGroup`. -/
def lowerBruhatClosure (gens : Set P.weylGroup) : Set P.weylGroup :=
  {u | ∃ w ∈ gens, (weylCoxeterSystem P b).BruhatLE u w}

theorem lowerBruhatClosure_def (gens : Set P.weylGroup) :
    lowerBruhatClosure P b gens = {u | ∃ w ∈ gens, (weylCoxeterSystem P b).BruhatLE u w} := (rfl)

@[simp, grind =] theorem mem_lowerBruhatClosure_iff {gens : Set P.weylGroup} {u : P.weylGroup} :
    u ∈ lowerBruhatClosure P b gens ↔ ∃ w ∈ gens, (weylCoxeterSystem P b).BruhatLE u w := Iff.rfl

/-- Every generating set `gens` is contained in `lowerBruhatClosure P b gens`. -/
theorem subset_lowerBruhatClosure (gens : Set P.weylGroup) :
    gens ⊆ lowerBruhatClosure P b gens :=
  fun w hw ↦ ⟨w, hw, (weylCoxeterSystem P b).bruhatLE_refl w⟩

/-- `lowerBruhatClosure P b gens` is a lower Bruhat ideal for every `gens : Set P.weylGroup`. -/
theorem isLowerBruhatIdeal_lowerBruhatClosure (gens : Set P.weylGroup) :
    IsLowerBruhatIdeal P b (lowerBruhatClosure P b gens) :=
  fun _ _ ⟨z, hz, h⟩ hvu ↦ ⟨z, hz, hvu.trans h⟩

end BruhatIdeals

section DominantAdd
variable {P : RootDatum ι X Y} {b : P.Base} {lam mu : X}

/-- The dominant chamber of a root datum is closed under addition. -/
theorem add_mem_dominantChamber (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) : lam + mu ∈ P.dominantChamber b := by
  rw [mem_dominantChamber] at hlam hmu ⊢
  exact fun i hi ↦ by rw [map_add]; exact add_nonneg (hlam i hi) (hmu i hi)

end DominantAdd

section SchubertAndPolo
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam mu : X}

/-- The **Schubert crystal subset** $\bigcup_{w \in gens} \mathcal{D}_\lambda(w)$ of
`LSPath P b lam` generated by `gens : Set P.weylGroup`. -/
def schubertCrystalSet (lam : X) (gens : Set P.weylGroup) : Set (LSPath P b lam) :=
  ⋃ w ∈ gens, crystalDemazureSet (P := P) (b := b) lam w

theorem schubertCrystalSet_def (lam : X) (gens : Set P.weylGroup) :
    schubertCrystalSet (P := P) (b := b) lam gens =
      ⋃ w ∈ gens, crystalDemazureSet (P := P) (b := b) lam w := (rfl)

@[simp, grind =] theorem mem_schubertCrystalSet_iff {gens : Set P.weylGroup}
    {π : LSPath P b lam} :
    π ∈ schubertCrystalSet (P := P) (b := b) lam gens ↔
      ∃ w ∈ gens, π ∈ crystalDemazureSet (P := P) (b := b) lam w := by
  simp only [schubertCrystalSet, Set.mem_iUnion, exists_prop]

@[simp, grind =] theorem schubertCrystalSet_empty (lam : X) :
    schubertCrystalSet (P := P) (b := b) lam ∅ = ∅ := by
  simp only [schubertCrystalSet, Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty]

@[simp, grind =] theorem schubertCrystalSet_singleton (lam : X) (w : P.weylGroup) :
    schubertCrystalSet (P := P) (b := b) lam {w} = crystalDemazureSet (P := P) (b := b) lam w := by
  simp only [schubertCrystalSet, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left]

/-- Replacing `gens` by its `lowerBruhatClosure` leaves `schubertCrystalSet` unchanged. -/
theorem schubertCrystalSet_eq_lowerBruhatClosure (lam : X) (gens : Set P.weylGroup) :
    schubertCrystalSet (P := P) (b := b) lam gens =
      schubertCrystalSet (P := P) (b := b) lam (lowerBruhatClosure P b gens) := by
  refine Set.Subset.antisymm
    (Set.biUnion_mono (subset_lowerBruhatClosure P b gens) fun _ _ ↦ le_rfl) fun π hπ ↦ ?_
  obtain ⟨u, ⟨w, hw, huw⟩, hπu⟩ := mem_schubertCrystalSet_iff.mp hπ
  exact mem_schubertCrystalSet_iff.mpr ⟨w, hw, crystalDemazureSet_mono huw hπu⟩

/-- Every `schubertCrystalSet lam gens` satisfies Kashiwara's Demazure `i`-string property. -/
theorem hasDemazureStringProp_schubertCrystalSet (hlam : lam ∈ P.dominantChamber b)
    (i : b.support) (gens : Set P.weylGroup) :
    (crystal hlam).HasDemazureStringProp i (schubertCrystalSet (P := P) (b := b) lam gens) := by
  rw [(crystal hlam).hasDemazureStringProp_iff]
  refine ⟨fun x y hx he ↦ ?_, fun x z hx hne hf ↦ ?_⟩
  · obtain ⟨w, hw, hxw⟩ := mem_schubertCrystalSet_iff.mp hx
    exact mem_schubertCrystalSet_iff.mpr ⟨w, hw, ((crystal hlam).hasDemazureStringProp_iff.mp
      (hasDemazureStringProp_demazureSet hlam i w)).1 hxw he⟩
  · obtain ⟨w, hw, hxw⟩ := mem_schubertCrystalSet_iff.mp hx
    exact mem_schubertCrystalSet_iff.mpr ⟨w, hw, ((crystal hlam).hasDemazureStringProp_iff.mp
      (hasDemazureStringProp_demazureSet hlam i w)).2 hxw hne hf⟩

/-- **Demazure atom decomposition of Schubert crystal subsets** over minimal coset reps `u ≤ w`. -/
theorem schubertCrystalSet_eq_biUnion_crystalDemazureAtom (lam : X) (gens : Set P.weylGroup) :
    schubertCrystalSet (P := P) (b := b) lam gens =
      ⋃ u ∈ {u : P.weylGroup |
        (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) u ∧
          ∃ w ∈ gens, (weylCoxeterSystem P b).BruhatLE u w},
        crystalDemazureAtom (P := P) (b := b) lam u := by
  ext π
  simp only [mem_schubertCrystalSet_iff, mem_crystalDemazureSet_iff_rightKey, Set.mem_iUnion,
    Set.mem_ofPred_eq, mem_crystalDemazureAtom_iff_rightKey]
  exact ⟨fun ⟨w, hw, hle⟩ ↦ ⟨rightKey π, ⟨isMinimalCosetRep_rightKey π, w, hw, hle⟩, rfl⟩,
    fun ⟨_, ⟨_, w, hw, hle⟩, hkey⟩ ↦ ⟨w, hw, hkey ▸ hle⟩⟩

/-- The **Schubert character** $\mathrm{ch}(\mathcal{S}_\lambda(gens)) \in \mathbb{Z}[X]$ of `gens`
at dominant weight `lam`. -/
noncomputable def schubertCharacter (hlam : lam ∈ P.dominantChamber b)
    (gens : Set P.weylGroup) : AddMonoidAlgebra ℤ X :=
  crystalSetCharacter hlam (schubertCrystalSet (P := P) (b := b) lam gens)

theorem schubertCharacter_def (hlam : lam ∈ P.dominantChamber b) (gens : Set P.weylGroup) :
    schubertCharacter hlam gens =
      crystalSetCharacter hlam (schubertCrystalSet (P := P) (b := b) lam gens) := (rfl)

@[simp, grind =] theorem schubertCharacter_empty (hlam : lam ∈ P.dominantChamber b) :
    schubertCharacter hlam ∅ = 0 := by
  rw [schubertCharacter_def, schubertCrystalSet_empty, crystalSetCharacter_empty]

@[simp, grind =] theorem schubertCharacter_singleton (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) :
    schubertCharacter hlam {w} =
      crystalSetCharacter hlam (crystalDemazureSet (P := P) (b := b) lam w) := by
  rw [schubertCharacter_def, schubertCrystalSet_singleton]

/-- Every `schubertCharacter hlam gens` decomposes into minimal-coset Demazure atom characters. -/
theorem schubertCharacter_eq_sum_crystalDemazureAtom (hlam : lam ∈ P.dominantChamber b)
    (gens : Set P.weylGroup) :
    ∃ (m : ℕ) (u : Fin m → P.weylGroup),
      (∀ r, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) (u r)) ∧
        schubertCharacter hlam gens = ∑ r : Fin m,
          crystalSetCharacter hlam (crystalDemazureAtom (P := P) (b := b) lam (u r)) := by
  have := P.finite_weylGroup_of_base b
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  classical
  set S : Finset P.weylGroup := Finset.univ.filter fun u ↦
    (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) u ∧
      ∃ w ∈ gens, (weylCoxeterSystem P b).BruhatLE u w
  have hbi : schubertCrystalSet (P := P) (b := b) lam gens =
      ⋃ u ∈ S, crystalDemazureAtom (P := P) (b := b) lam u := by
    rw [schubertCrystalSet_eq_biUnion_crystalDemazureAtom]; ext π; simp [S]
  have hdisj : (S : Set P.weylGroup).PairwiseDisjoint (crystalDemazureAtom (P := P) (b := b) lam) :=
    fun _ _ _ _ hne ↦ disjoint_crystalDemazureAtom hne
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  refine ⟨S.card, fun r ↦ (e r).1, fun r ↦ (Finset.mem_filter.mp (e r).2).2.1, ?_⟩
  rw [schubertCharacter_def, hbi, crystalSetCharacter_biUnion_disjoint hlam S _ hdisj,
    ← Finset.sum_coe_sort S]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

variable (P b) in
/-- **Polo's Conjecture** on Schubert-filtration characters of Demazure tensor products (P. Polo,
*Variétés de Schubert et excellentes filtrations*, Astérisque 173--174 (1989), 281--311, Conjecture
4.2.1): every product of two Demazure formal characters expands as a positive `ℕ`-linear combination
of Schubert characters indexed by dominant weights `ν j` and nonempty lower Bruhat ideals `I j`. -/
def PoloCharacterConjecture : Prop :=
  ∀ (lam mu : X) (hlam : lam ∈ P.dominantChamber b) (hmu : mu ∈ P.dominantChamber b)
    (v w : P.weylGroup),
    ∃ (k : ℕ) (ν : Fin k → X) (hν : ∀ j, ν j ∈ P.dominantChamber b)
      (I : Fin k → Set P.weylGroup) (c : Fin k → ℕ),
      (∀ j, IsLowerBruhatIdeal P b (I j) ∧ (I j).Nonempty) ∧ (∀ j, 0 < c j) ∧
        crystalSetCharacter hlam (crystalDemazureSet (P := P) (b := b) lam v) *
          crystalSetCharacter hmu (crystalDemazureSet (P := P) (b := b) mu w) =
        ∑ j : Fin k, (c j : ℤ) • schubertCharacter (hν j) (I j)

variable (P b) in
theorem poloCharacterConjecture_def :
    PoloCharacterConjecture P b =
      ∀ (lam mu : X) (hlam : lam ∈ P.dominantChamber b) (hmu : mu ∈ P.dominantChamber b)
        (v w : P.weylGroup),
        ∃ (k : ℕ) (ν : Fin k → X) (hν : ∀ j, ν j ∈ P.dominantChamber b)
          (I : Fin k → Set P.weylGroup) (c : Fin k → ℕ),
          (∀ j, IsLowerBruhatIdeal P b (I j) ∧ (I j).Nonempty) ∧ (∀ j, 0 < c j) ∧
            crystalSetCharacter hlam (crystalDemazureSet (P := P) (b := b) lam v) *
              crystalSetCharacter hmu (crystalDemazureSet (P := P) (b := b) mu w) =
            ∑ j : Fin k, (c j : ℤ) • schubertCharacter (hν j) (I j) := (rfl)

theorem poloCharacterConjecture_iff :
    PoloCharacterConjecture P b ↔
      ∀ (lam mu : X) (hlam : lam ∈ P.dominantChamber b) (hmu : mu ∈ P.dominantChamber b)
        (v w : P.weylGroup),
        ∃ (k : ℕ) (ν : Fin k → X) (hν : ∀ j, ν j ∈ P.dominantChamber b)
          (I : Fin k → Set P.weylGroup) (c : Fin k → ℕ),
          (∀ j, IsLowerBruhatIdeal P b (I j) ∧ (I j).Nonempty) ∧ (∀ j, 0 < c j) ∧
            crystalSetCharacter hlam (crystalDemazureSet (P := P) (b := b) lam v) *
              crystalSetCharacter hmu (crystalDemazureSet (P := P) (b := b) mu w) =
            ∑ j : Fin k, (c j : ℤ) • schubertCharacter (hν j) (I j) := Iff.rfl

/-- Unconditional `(v = 1, w = 1)` base case of `PoloCharacterConjecture`: the product of the
identity Demazure characters of `lam` and `mu` equals the Schubert character of `{1}` at
`lam + mu`. -/
theorem demazureCharacter_mul_one_one (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) :
    IsLowerBruhatIdeal P b ({1} : Set P.weylGroup) ∧ ({1} : Set P.weylGroup).Nonempty ∧
      crystalSetCharacter hlam (crystalDemazureSet (P := P) (b := b) lam 1) *
        crystalSetCharacter hmu (crystalDemazureSet (P := P) (b := b) mu 1) =
      schubertCharacter (add_mem_dominantChamber hlam hmu) ({1} : Set P.weylGroup) := by
  refine ⟨isLowerBruhatIdeal_singleton_one P b, Set.singleton_nonempty 1, ?_⟩
  rw [schubertCharacter_singleton, crystalDemazureSet_one, crystalDemazureSet_one,
    crystalDemazureSet_one, crystalSetCharacter_singleton, crystalSetCharacter_singleton,
    crystalSetCharacter_singleton, crystal_wt_straight, crystal_wt_straight, crystal_wt_straight,
    AddMonoidAlgebra.single_mul_single, mul_one]

/-- **Demazure-atom positivity consequence of Polo's Conjecture**: assuming
`PoloCharacterConjecture P b`, every product of two Demazure formal characters expands as a finite
sum of minimal-coset crystal Demazure atom characters. -/
theorem poloCharacterConjecture_imp_atom_positive (hPolo : PoloCharacterConjecture P b)
    (hlam : lam ∈ P.dominantChamber b) (hmu : mu ∈ P.dominantChamber b) (v w : P.weylGroup) :
    ∃ (m : ℕ) (ν' : Fin m → X) (hν' : ∀ r, ν' r ∈ P.dominantChamber b) (u : Fin m → P.weylGroup),
      (∀ r, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (ν' r)) (u r)) ∧
        crystalSetCharacter hlam (crystalDemazureSet (P := P) (b := b) lam v) *
          crystalSetCharacter hmu (crystalDemazureSet (P := P) (b := b) mu w) =
        ∑ r : Fin m,
          crystalSetCharacter (hν' r) (crystalDemazureAtom (P := P) (b := b) (ν' r) (u r)) := by
  obtain ⟨k, ν, hν, I, c, -, -, hprod⟩ := hPolo lam mu hlam hmu v w
  have hatom (j : Fin k) := schubertCharacter_eq_sum_crystalDemazureAtom (hν j) (I j)
  choose mj uj huj hsumj using hatom
  let Idx := Σ j : Fin k, Fin (c j) × Fin (mj j)
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨Fintype.card Idx, fun r ↦ ν (e r).1, fun r ↦ hν (e r).1,
    fun r ↦ uj (e r).1 (e r).2.2, fun r ↦ huj (e r).1 (e r).2.2, ?_⟩
  rw [hprod]
  have htriple :
      (∑ j : Fin k, (c j : ℤ) • schubertCharacter (hν j) (I j)) =
        ∑ x : Idx, crystalSetCharacter (hν x.1)
          (crystalDemazureAtom (P := P) (b := b) (ν x.1) (uj x.1 x.2.2)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    change (c j : ℤ) • schubertCharacter (hν j) (I j) =
      ∑ _ : Fin (c j), ∑ y : Fin (mj j),
        crystalSetCharacter (hν j) (crystalDemazureAtom (P := P) (b := b) (ν j) (uj j y))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← natCast_zsmul, hsumj j]
  rw [htriple]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

end SchubertAndPolo

/-! ### Domain-authentic simply connected type `A₁` non-vacuity and sharpness witnesses -/

section Witnesses
/-- Non-vacuity and sharpness witness in simply connected type `A₁`: at `2 ω₁`, the top atom
`crystalDemazureAtom (Pi.single 0 2) s₀` contains distinct length-`0` and length-`1` LS paths,
while at singular weight `0` the non-minimal-coset element `s₀` gives `crystalDemazureAtom 0 s₀ =
∅`. -/
theorem crystalDemazureAtom_witness_typeA1 :
    let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
    let b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
    let s₀ := (weylCoxeterSystem P₁ b₁).simple NormalCrystal.typeA1SimpleRoot
    extremalPath (P := P₁) (b := b₁) (Pi.single 0 2) s₀ ∈
        crystalDemazureAtom (P := P₁) (b := b₁) (Pi.single 0 2) s₀ ∧
      typeA1HalfPath ∈ crystalDemazureAtom (P := P₁) (b := b₁) (Pi.single 0 2) s₀ ∧
      extremalPath (P := P₁) (b := b₁) (Pi.single 0 2) s₀ ≠ typeA1HalfPath ∧
      crystalDemazureAtom (P := P₁) (b := b₁) (0 : Fin 1 → ℤ) s₀ = ∅ := by
  dsimp only
  set P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
  set b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
  set s₀ := (weylCoxeterSystem P₁ b₁).simple NormalCrystal.typeA1SimpleRoot
  have hc2 : P₁.coroot' NormalCrystal.typeA1SimpleRoot (Pi.single 0 2) ≠ 0 := by
    change P₁.toLinearMap (Pi.single 0 2) (P₁.coroot NormalCrystal.typeA1SimpleRoot) ≠ 0
    rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
      NormalCrystal.typeA1SimpleRoot_def, TauCeti.DynkinType.coroot_typeASimpleIndex]; simp
  refine ⟨extremalPath_mem_crystalDemazureAtom
      (minimalCosetRepCovBy_one_simple_of_coroot'_ne_zero (b := b₁) hc2).isMinimalCosetRep_right,
    ?_, fun h ↦ by have hlen := congrArg LSPath.length h; simp at hlen, ?_⟩
  · rw [mem_crystalDemazureAtom_iff_rightKey]
    have hsub : ∀ j : b₁.support, j = NormalCrystal.typeA1SimpleRoot := fun j ↦ Subtype.ext <|
      Fin.ext <| by have hj := TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mp j.2
                    rw [NormalCrystal.typeA1SimpleRoot_def, TauCeti.DynkinType.typeASimpleIndex_val]
                    omega
    have hne1 : rightKey typeA1HalfPath ≠ 1 := fun h1 ↦ by
      have hlen := congrArg LSPath.length ((typeA1HalfPath.eq_straight_iff_dir_zero_eq_one).mpr h1)
      simp at hlen
    obtain ⟨ω, hωred, hωprod⟩ :=
      (weylCoxeterSystem P₁ b₁).exists_isReduced (rightKey typeA1HalfPath)
    rcases ω with _ | ⟨j, _ | ⟨k, l⟩⟩
    · simp only [CoxeterSystem.wordProd_nil] at hωprod; exact False.elim (hne1 hωprod)
    · rw [hωprod, hsub j, CoxeterSystem.wordProd_singleton]
    · have hlen := hωred.eq
      rw [hsub j, hsub k, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
        CoxeterSystem.simple_mul_simple_cancel_left] at hlen
      have hle := (weylCoxeterSystem P₁ b₁).length_wordProd_le l
      simp only [List.length_cons] at hlen; omega
  · apply crystalDemazureAtom_eq_empty_of_not_isMinimalCosetRep; intro hmin0
    have h0dom : (0 : Fin 1 → ℤ) ∈ P₁.dominantChamber b₁ := by rw [mem_dominantChamber]; simp
    have := P₁.flip_isReduced
    exact (weylCoxeterSystem P₁ b₁).simple_ne_one NormalCrystal.typeA1SimpleRoot <|
      eq_of_isMinimalCosetRep_of_smul_eq h0dom hmin0
        ((weylCoxeterSystem P₁ b₁).isMinimalCosetRep_one _) (by simp)

/-- Positive and negative lower-Bruhat-ideal witnesses in simply connected type `A₁`: `{1}` and
`lowerBruhatClosure P₁ b₁ {s₀}` are lower Bruhat ideals, whereas `{s₀}` is not. -/
theorem isLowerBruhatIdeal_witness_typeA1 :
    let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
    let b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
    let s₀ := (weylCoxeterSystem P₁ b₁).simple NormalCrystal.typeA1SimpleRoot
    IsLowerBruhatIdeal P₁ b₁ ({1} : Set P₁.weylGroup) ∧
      IsLowerBruhatIdeal P₁ b₁ (lowerBruhatClosure P₁ b₁ {s₀}) ∧
      ¬ IsLowerBruhatIdeal P₁ b₁ ({s₀} : Set P₁.weylGroup) := by
  dsimp only
  set P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
  set b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
  set s₀ := (weylCoxeterSystem P₁ b₁).simple NormalCrystal.typeA1SimpleRoot
  refine ⟨isLowerBruhatIdeal_singleton_one P₁ b₁,
    isLowerBruhatIdeal_lowerBruhatClosure P₁ b₁ {s₀}, fun h ↦
      (weylCoxeterSystem P₁ b₁).simple_ne_one NormalCrystal.typeA1SimpleRoot
        (Set.mem_singleton_iff.mp
          (h (Set.mem_singleton s₀) ((weylCoxeterSystem P₁ b₁).one_bruhatLE s₀))).symm⟩
end Witnesses
end TauCeti.LSPath
