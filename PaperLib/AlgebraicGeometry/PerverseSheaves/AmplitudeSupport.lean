module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Data.Finset.Max

/-!
# Support Amplitude, Excision Truncation Isomorphisms, and Sequential Colimit Splittings

This module develops (under standard Lean axioms) categorical and integer-combinatorial
infrastructure for
`$t$`-structures on pretriangulated and triangulated categories, focusing on four closely linked
tools used in perverse-sheaf support theory and excision arguments:

* **Occurrence sets, self-duality symmetry, amplitude, and support codimension inequalities**:
  For a `$t$`-structure `t` on a triangulated category `D`, we define the cohomological occurrence
  set `t.supportOccSet K := {i : ℤ | ¬ IsZero ((t.heartCohomology i).obj K)}`, together with
  integer-set symmetry `IsSymmetricAround S c` (`∀ i, i ∈ S ↔ 2 * c - i ∈ S`) and amplitude lower
  bounds `HasAmplitudeAtLeast S a` (`∃ i j, i ∈ S ∧ j ∈ S ∧ a ≤ j - i`, equivalent on nonempty
  `Finset ℤ` to `a ≤ s.max' hs - s.min' hs`). From symmetry and amplitude we deduce the abstract
  Goresky--MacPherson codimension bound (`goreskyMacPherson_codim_le`) and Ngô support-inequality
  bounds (`ngo_codim_le_delta`, `ngo_codim_lt_delta_of_strict_topBound`), and show that
  contravariant self-duality `dual(K) ≅ K⟦2 * c⟧` implies `IsSymmetricAround (t.supportOccSet K) c`.
* **Excision truncation isomorphisms**:
  For any distinguished triangle `E ⟶ X ⟶ Y ⟶ E⟦1⟧` in a triangulated category `D`, if
  `t.IsGE E (n + 2)` holds, then `(t.truncLE n).map (X ⟶ Y)` is an isomorphism
  (`TStructure.isIso_truncLE_map_of_distTriang`, yielding the canonical isomorphism
  `TStructure.truncLEIsoOfDistTriang`). We also establish retract (`IsSplitMono`) closure of
  `t.IsLE` and `t.IsGE`.
* **Stabilization, sequential colimit direct-summand splittings, and dual `$t$`-bound transfer**:
  In a pretriangulated category, a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with
  `Subsingleton (Z ⟶ I)` and `Subsingleton (Z ⟶ I⟦1⟧)` induces a bijection on precomposition
  `(Y ⟶ I) → (X ⟶ I)` (`bijective_precomp_of_distTriang_subsingleton`). For an `ℕ`-indexed
  sequence `Functor.ofSequence v` whose precomposition with `v N` stabilizes for `N ≥ N₀`, any
  retraction `u₀ : trunc N₀ ⟶ I` extends uniquely to a compatible cocone family
  (`exists_compatible_retractions_of_stabilization`, `compatible_retractions_unique`), descends to
  any colimit cocone `c` to make `s₀ ≫ c.ι.app N₀` a split monomorphism
  (`isSplitMono_of_colimit_stabilization`), and splits `c.pt ≅ I ⊞ E` in any pretriangulated
  category (`exists_biproduct_iso_of_colimit_stabilization`). Combined with contravariant duality
  and a shift-commuting functor `F : D ⥤ D_B`, this transfers `t_B.IsLE` bounds from `K_shriek`
  to direct summands `I` (`TStructure.isLE_of_dual_split_summand`).
* **Non-vacuous derived-category witnesses over `ℚ`**:
  On `DerivedCategory (ModuleCat.{0} ℚ)`, we construct nontrivial positive and sharpness witnesses
  for `supportOccSet`, `IsSymmetricAround`, `HasAmplitudeAtLeast`, `ngo_codim_le_delta`,
  `isIso_truncLE_map_of_distTriang` (including sharpness failure at `n + 1`), and
  `exists_biproduct_iso_of_colimit_stabilization` on a non-constant stabilizing sequence.

## Main declarations

* `CategoryTheory.Triangulated.IsSymmetricAround`, `isSymmetricAround_def`,
  `isSymmetricAround_iff`, `IsSymmetricAround.symm`, `isSymmetricAround_empty`,
  `isSymmetricAround_singleton_iff`, `isSymmetricAround_Icc`.
* `CategoryTheory.Triangulated.HasAmplitudeAtLeast`, `hasAmplitudeAtLeast_def`,
  `hasAmplitudeAtLeast_iff`, `HasAmplitudeAtLeast.mono`, `HasAmplitudeAtLeast.mono_set`,
  `HasAmplitudeAtLeast.nonempty`, `hasAmplitudeAtLeast_zero_iff`,
  `hasAmplitudeAtLeast_coe_finset_iff`.
* `CategoryTheory.Triangulated.exists_mem_ge_of_isSymmetricAround`,
  `exists_mem_ge_add_of_isSymmetricAround_of_amplitude`,
  `codim_le_of_amplitude_and_dimBound`, `codim_lt_of_amplitude_and_strict_dimBound`,
  `goreskyMacPherson_codim_le`, `ngo_codim_le_delta`,
  `ngo_codim_lt_delta_of_strict_topBound`.
* `CategoryTheory.Triangulated.TStructure.supportOccSet`, `supportOccSet_def`,
  `mem_supportOccSet_iff`, `supportOccSet_zero`, `supportOccSet_of_iso`, `supportOccSet_biprod`,
  `supportOccSet_subset_Icc_of_isGE_of_isLE`, `mem_supportOccSet_shift_iff`,
  `isSymmetricAround_supportOccSet_of_selfDual`.
* `CategoryTheory.Triangulated.TStructure.isLE_of_isSplitMono`,
  `isGE_of_isSplitMono`, `isIso_truncLE_map_of_distTriang`,
  `isIso_truncLE_map_of_distTriang_of_ge`, `truncLEIsoOfDistTriang`,
  `truncLEIsoOfDistTriang_hom`, `truncLEIsoOfDistTriang_hom_comp_truncLEι`.
* `CategoryTheory.Triangulated.bijective_precomp_of_distTriang_subsingleton`,
  `compatible_retractions_unique`, `exists_compatible_retractions_of_stabilization`,
  `existsUnique_compatible_retractions_of_stabilization`,
  `exists_retraction_of_colimit_stabilization`, `isSplitMono_of_colimit_stabilization`,
  `exists_iso_biprod_of_isSplitMono`, `exists_biproduct_iso_of_colimit_stabilization`.
* `CategoryTheory.Triangulated.TStructure.isLE_of_dual_split_summand_shift`,
  `isLE_of_dual_split_summand`.
* `CategoryTheory.Triangulated.TStructure.derivedCategory_rat_supportOccSet_ngo_witness`,
  `derivedCategory_rat_truncLE_excision_witness`,
  `derivedCategory_rat_truncLE_excision_sharpness`,
  `derivedCategory_rat_colimit_splitting_witness`.
-/

@[expose] public section

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive

/-! ### 1. Symmetry, amplitude, and support codimension inequalities -/

namespace CategoryTheory.Triangulated

section AmplitudeInequalities

/-- A subset `S : Set ℤ` is symmetric around an integer center `c : ℤ` if reflection `i ↦ 2 * c - i`
preserves membership in `S`. -/
def IsSymmetricAround (S : Set ℤ) (c : ℤ) : Prop :=
  ∀ i : ℤ, i ∈ S ↔ 2 * c - i ∈ S

/-- Definitional expansion of `IsSymmetricAround`. -/
lemma isSymmetricAround_def (S : Set ℤ) (c : ℤ) :
    IsSymmetricAround S c = (∀ i : ℤ, i ∈ S ↔ 2 * c - i ∈ S) := rfl

/-- Characterization of `IsSymmetricAround` by reflection invariance `i ∈ S ↔ 2 * c - i ∈ S`. -/
@[grind =]
lemma isSymmetricAround_iff (S : Set ℤ) (c : ℤ) :
    IsSymmetricAround S c ↔ ∀ i : ℤ, i ∈ S ↔ 2 * c - i ∈ S := Iff.rfl

/-- If `S` is symmetric around `c` and `i ∈ S`, then its reflection `2 * c - i` also lies in `S`. -/
lemma IsSymmetricAround.symm {S : Set ℤ} {c i : ℤ} (hS : IsSymmetricAround S c) (hi : i ∈ S) :
    2 * c - i ∈ S :=
  (hS i).1 hi

/-- The empty subset of `ℤ` is symmetric around every center `c : ℤ`. -/
@[simp]
lemma isSymmetricAround_empty (c : ℤ) : IsSymmetricAround (∅ : Set ℤ) c :=
  fun _ ↦ Iff.rfl

/-- A singleton `{a} : Set ℤ` is symmetric around `c` if and only if `a = c`. -/
@[simp, grind =]
lemma isSymmetricAround_singleton_iff (a c : ℤ) :
    IsSymmetricAround ({a} : Set ℤ) c ↔ a = c := by
  constructor
  · intro h
    have ha : 2 * c - a ∈ ({a} : Set ℤ) := (h a).1 rfl
    simp only [Set.mem_singleton_iff] at ha
    lia
  · rintro rfl i
    simp only [Set.mem_singleton_iff]
    constructor <;> intro hi <;> lia

/-- Any closed integer interval `Set.Icc a b` with `a + b = 2 * c` is symmetric around `c`. -/
lemma isSymmetricAround_Icc {a b c : ℤ} (h : a + b = 2 * c) :
    IsSymmetricAround (Set.Icc a b) c := by
  intro i
  simp only [Set.mem_Icc]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by lia, by lia⟩

/-- A subset `S : Set ℤ` has amplitude at least `a : ℤ` if there exist elements `i, j ∈ S` with
`a ≤ j - i`. -/
def HasAmplitudeAtLeast (S : Set ℤ) (a : ℤ) : Prop :=
  ∃ i j : ℤ, i ∈ S ∧ j ∈ S ∧ a ≤ j - i

/-- Definitional expansion of `HasAmplitudeAtLeast`. -/
lemma hasAmplitudeAtLeast_def (S : Set ℤ) (a : ℤ) :
    HasAmplitudeAtLeast S a = (∃ i j : ℤ, i ∈ S ∧ j ∈ S ∧ a ≤ j - i) := rfl

/-- Characterization of `HasAmplitudeAtLeast` via a witness pair `i, j ∈ S` with `a ≤ j - i`. -/
@[grind =]
lemma hasAmplitudeAtLeast_iff (S : Set ℤ) (a : ℤ) :
    HasAmplitudeAtLeast S a ↔ ∃ i j : ℤ, i ∈ S ∧ j ∈ S ∧ a ≤ j - i := Iff.rfl

/-- Amplitude lower bounds are antitone in the bound `a`. -/
lemma HasAmplitudeAtLeast.mono {S : Set ℤ} {a a' : ℤ} (h : HasAmplitudeAtLeast S a)
    (hle : a' ≤ a) : HasAmplitudeAtLeast S a' := by
  obtain ⟨i, j, hi, hj, hij⟩ := h
  exact ⟨i, j, hi, hj, hle.trans hij⟩

/-- Amplitude lower bounds are monotone under set inclusion `S ⊆ T`. -/
lemma HasAmplitudeAtLeast.mono_set {S T : Set ℤ} {a : ℤ} (h : HasAmplitudeAtLeast S a)
    (hST : S ⊆ T) : HasAmplitudeAtLeast T a := by
  obtain ⟨i, j, hi, hj, hij⟩ := h
  exact ⟨i, j, hST hi, hST hj, hij⟩

/-- Any set satisfying `HasAmplitudeAtLeast S a` is nonempty. -/
lemma HasAmplitudeAtLeast.nonempty {S : Set ℤ} {a : ℤ} (h : HasAmplitudeAtLeast S a) :
    S.Nonempty := by
  obtain ⟨i, _, hi, _, _⟩ := h
  exact ⟨i, hi⟩

/-- Having amplitude at least `0` is equivalent to being nonempty. -/
@[simp, grind =]
lemma hasAmplitudeAtLeast_zero_iff (S : Set ℤ) :
    HasAmplitudeAtLeast S 0 ↔ S.Nonempty := by
  constructor
  · exact HasAmplitudeAtLeast.nonempty
  · rintro ⟨i, hi⟩
    exact ⟨i, i, hi, hi, by lia⟩

/-- On a nonempty finite set `s : Finset ℤ`, `HasAmplitudeAtLeast (s : Set ℤ) a` is equivalent to
`a ≤ s.max' hs - s.min' hs`. -/
theorem hasAmplitudeAtLeast_coe_finset_iff (s : Finset ℤ) (hs : s.Nonempty) (a : ℤ) :
    HasAmplitudeAtLeast (s : Set ℤ) a ↔ a ≤ s.max' hs - s.min' hs := by
  constructor
  · rintro ⟨i, j, hi, hj, hij⟩
    have hmin : s.min' hs ≤ i := Finset.min'_le s i hi
    have hmax : j ≤ s.max' hs := Finset.le_max' s j hj
    lia
  · intro h
    exact ⟨s.min' hs, s.max' hs, Finset.min'_mem s hs, Finset.max'_mem s hs, h⟩

/-- Every nonempty subset `S : Set ℤ` symmetric around `c` contains an element `m ≥ c`. -/
theorem exists_mem_ge_of_isSymmetricAround {S : Set ℤ} {c : ℤ}
    (hsym : IsSymmetricAround S c) (hne : S.Nonempty) :
    ∃ m ∈ S, c ≤ m := by
  obtain ⟨i, hi⟩ := hne
  by_cases hci : c ≤ i
  · exact ⟨i, hi, hci⟩
  · exact ⟨2 * c - i, hsym.symm hi, by lia⟩

/-- Every subset `S : Set ℤ` symmetric around `c` with amplitude at least `2 * a` contains an
element `m ≥ c + a`. -/
theorem exists_mem_ge_add_of_isSymmetricAround_of_amplitude {S : Set ℤ} {c a : ℤ}
    (hsym : IsSymmetricAround S c) (hamp : HasAmplitudeAtLeast S (2 * a)) :
    ∃ m ∈ S, c + a ≤ m := by
  obtain ⟨i, j, hi, hj, hij⟩ := hamp
  by_cases hca : c + a ≤ j
  · exact ⟨j, hj, hca⟩
  · exact ⟨2 * c - i, hsym.symm hi, by lia⟩

/-- **Abstract Support Codimension Inequality**: if `dimM = dimB + d`, `S` is symmetric around
`dimM` with amplitude at least `2 * a`, and every `m ∈ S` satisfies the upper bound
`m - dimZ ≤ 2 * d`, then `dimB - dimZ ≤ d - a`. -/
theorem codim_le_of_amplitude_and_dimBound {S : Set ℤ} {dimM dimB dimZ d a : ℤ}
    (hdim : dimM = dimB + d) (hsym : IsSymmetricAround S dimM)
    (hamp : HasAmplitudeAtLeast S (2 * a)) (htop : ∀ m ∈ S, m - dimZ ≤ 2 * d) :
    dimB - dimZ ≤ d - a := by
  obtain ⟨m, hmS, hm⟩ := exists_mem_ge_add_of_isSymmetricAround_of_amplitude hsym hamp
  have hle := htop m hmS
  lia

/-- **Strict Abstract Support Codimension Inequality**: under the strict upper bound
`∀ m ∈ S, m - dimZ < 2 * d`, the codimension satisfies the strict inequality
`dimB - dimZ < d - a`. -/
theorem codim_lt_of_amplitude_and_strict_dimBound {S : Set ℤ} {dimM dimB dimZ d a : ℤ}
    (hdim : dimM = dimB + d) (hsym : IsSymmetricAround S dimM)
    (hamp : HasAmplitudeAtLeast S (2 * a)) (htop : ∀ m ∈ S, m - dimZ < 2 * d) :
    dimB - dimZ < d - a := by
  obtain ⟨m, hmS, hm⟩ := exists_mem_ge_add_of_isSymmetricAround_of_amplitude hsym hamp
  have hlt := htop m hmS
  lia

/-- **Goresky--MacPherson Support Codimension Bound** (`a = 0`): if `dimM = dimB + d`, `S` is
nonempty and symmetric around `dimM`, and every `m ∈ S` satisfies `m - dimZ ≤ 2 * d`, then
`dimB - dimZ ≤ d`. -/
theorem goreskyMacPherson_codim_le {S : Set ℤ} {dimM dimB dimZ d : ℤ}
    (hdim : dimM = dimB + d) (hsym : IsSymmetricAround S dimM)
    (hne : S.Nonempty) (htop : ∀ m ∈ S, m - dimZ ≤ 2 * d) :
    dimB - dimZ ≤ d := by
  have h := codim_le_of_amplitude_and_dimBound (a := 0) hdim hsym
    (by rw [mul_zero, hasAmplitudeAtLeast_zero_iff]; exact hne) htop
  lia

/-- **Ngô Support Codimension Inequality** (`a = d - δ`): if `dimM = dimB + d`, `S` is symmetric
around `dimM` with amplitude at least `2 * (d - δ)`, and every `m ∈ S` satisfies
`m - dimZ ≤ 2 * d`, then `dimB - dimZ ≤ δ`. -/
theorem ngo_codim_le_delta {S : Set ℤ} {dimM dimB dimZ d δ : ℤ}
    (hdim : dimM = dimB + d) (hsym : IsSymmetricAround S dimM)
    (hamp : HasAmplitudeAtLeast S (2 * (d - δ))) (htop : ∀ m ∈ S, m - dimZ ≤ 2 * d) :
    dimB - dimZ ≤ δ := by
  have h := codim_le_of_amplitude_and_dimBound (a := d - δ) hdim hsym hamp htop
  lia

/-- **Strict Ngô Support Codimension Inequality**: if `dimM = dimB + d`, `S` is symmetric around
`dimM` with amplitude at least `2 * (d - δ)`, and every `m ∈ S` satisfies the strict upper bound
`m - dimZ < 2 * d`, then `dimB - dimZ < δ`. -/
theorem ngo_codim_lt_delta_of_strict_topBound {S : Set ℤ} {dimM dimB dimZ d δ : ℤ}
    (hdim : dimM = dimB + d) (hsym : IsSymmetricAround S dimM)
    (hamp : HasAmplitudeAtLeast S (2 * (d - δ))) (htop : ∀ m ∈ S, m - dimZ < 2 * d) :
    dimB - dimZ < δ := by
  have h := codim_lt_of_amplitude_and_strict_dimBound (a := d - δ) hdim hsym hamp htop
  lia

end AmplitudeInequalities

/-! ### 2. `t`-cohomology occurrence sets and self-duality symmetry -/

namespace TStructure

section SupportOccSet

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (t : TStructure D)

/-- The cohomological occurrence set of an object `K : D` relative to a `$t$`-structure `t`: the
set of integer degrees `i : ℤ` where the `$t$`-cohomology `H^i_t(K)` is nonzero. -/
def supportOccSet (K : D) : Set ℤ :=
  {i : ℤ | ¬ IsZero ((t.heartCohomology i).obj K)}

/-- Definitional expansion of `t.supportOccSet K`. -/
lemma supportOccSet_def (K : D) :
    t.supportOccSet K = {i : ℤ | ¬ IsZero ((t.heartCohomology i).obj K)} := rfl

/-- Membership characterization for `t.supportOccSet K`. -/
@[simp, grind =]
lemma mem_supportOccSet_iff (K : D) (i : ℤ) :
    i ∈ t.supportOccSet K ↔ ¬ IsZero ((t.heartCohomology i).obj K) := Iff.rfl

/-- The zero object has empty `$t$`-cohomology occurrence set. -/
@[simp]
lemma supportOccSet_zero : t.supportOccSet (0 : D) = ∅ := by
  ext i
  simp only [mem_supportOccSet_iff, Set.mem_empty_iff_false, iff_false, not_not]
  exact (t.heartCohomology i).map_isZero (isZero_zero D)

/-- Isomorphic objects have the same `$t$`-cohomology occurrence set. -/
lemma supportOccSet_of_iso {K L : D} (e : K ≅ L) :
    t.supportOccSet K = t.supportOccSet L := by
  ext i
  simp only [mem_supportOccSet_iff]
  exact not_congr ⟨fun h ↦ h.of_iso ((t.heartCohomology i).mapIso e).symm,
    fun h ↦ h.of_iso ((t.heartCohomology i).mapIso e)⟩

/-- The `$t$`-cohomology occurrence set of a binary biproduct `X ⊞ Y` is the union of the
occurrence sets of `X` and `Y`. -/
@[simp]
theorem supportOccSet_biprod (X Y : D) :
    t.supportOccSet (X ⊞ Y) = t.supportOccSet X ∪ t.supportOccSet Y := by
  ext i
  simp only [Set.mem_union, mem_supportOccSet_iff]
  have hadd : (t.heartCohomology i).Additive := by
    change (shiftFunctor D i ⋙ t.heartCohomology₀).Additive
    infer_instance
  let H := t.heartCohomology i
  constructor
  · intro hXY
    by_contra hboth
    push Not at hboth
    obtain ⟨hX, hY⟩ := hboth
    apply hXY
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (H.obj (X ⊞ Y))
        = H.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
            rw [biprod.total, H.map_id]
      _ = H.map biprod.fst ≫ H.map biprod.inl + H.map biprod.snd ≫ H.map biprod.inr := by
            rw [H.map_add, H.map_comp, H.map_comp]
      _ = H.map biprod.fst ≫ (0 : H.obj X ⟶ H.obj (X ⊞ Y)) +
            H.map biprod.snd ≫ (0 : H.obj Y ⟶ H.obj (X ⊞ Y)) := by
            rw [hX.eq_of_src (H.map biprod.inl) 0, hY.eq_of_src (H.map biprod.inr) 0]
      _ = 0 := by simp
  · rintro (hX | hY) hXY
    · apply hX
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 (H.obj X)
          = H.map (biprod.inl (X := X) (Y := Y)) ≫ H.map (biprod.fst (X := X) (Y := Y)) := by
              rw [← H.map_comp, biprod.inl_fst, H.map_id]
        _ = (0 : H.obj X ⟶ H.obj (X ⊞ Y)) ≫ H.map (biprod.fst (X := X) (Y := Y)) := by
              rw [hXY.eq_of_tgt (H.map (biprod.inl (X := X) (Y := Y))) 0]
        _ = 0 := zero_comp
    · apply hY
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 (H.obj Y)
          = H.map (biprod.inr (X := X) (Y := Y)) ≫ H.map (biprod.snd (X := X) (Y := Y)) := by
              rw [← H.map_comp, biprod.inr_snd, H.map_id]
        _ = (0 : H.obj Y ⟶ H.obj (X ⊞ Y)) ≫ H.map (biprod.snd (X := X) (Y := Y)) := by
              rw [hXY.eq_of_tgt (H.map (biprod.inr (X := X) (Y := Y))) 0]
        _ = 0 := zero_comp

/-- For any object `K ∈ D^{≥ a} ∩ D^{≤ b}`, the `$t$`-cohomology occurrence set `t.supportOccSet K`
is contained in `Set.Icc a b`. -/
theorem supportOccSet_subset_Icc_of_isGE_of_isLE (K : D) (a b : ℤ) [t.IsGE K a] [t.IsLE K b] :
    t.supportOccSet K ⊆ Set.Icc a b := by
  intro i hi
  rw [mem_supportOccSet_iff] at hi
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have : t.IsGE (K⟦i⟧) (a - i) := t.isGE_shift K a i (a - i) (by lia)
    have : t.IsGE (K⟦i⟧) 1 := t.isGE_of_ge (K⟦i⟧) 1 (a - i) (by lia)
    exact hi (t.isZero_heartCohomology₀_obj_of_isGE (K⟦i⟧))
  · by_contra hgt
    have : t.IsLE (K⟦i⟧) (b - i) := t.isLE_shift K b i (b - i) (by lia)
    have : t.IsLE (K⟦i⟧) (-1) := t.isLE_of_le (K⟦i⟧) (b - i) (-1) (by lia)
    exact hi (t.isZero_heartCohomology₀_obj_of_isLE (K⟦i⟧))

/-- Shifting an object by `m : ℤ` translates its `$t$`-cohomology occurrence set by `-m`:
`i ∈ t.supportOccSet (K⟦m⟧) ↔ m + i ∈ t.supportOccSet K`. -/
@[grind =]
lemma mem_supportOccSet_shift_iff (K : D) (m i : ℤ) :
    i ∈ t.supportOccSet (K⟦m⟧) ↔ m + i ∈ t.supportOccSet K := by
  have hiso : (t.heartCohomology (m + i)).obj K ≅ (t.heartCohomology i).obj (K⟦m⟧) :=
    t.heartCohomology₀.mapIso ((shiftFunctorAdd' D m i (m + i) rfl).app K)
  simp only [mem_supportOccSet_iff]
  exact not_congr ⟨fun h ↦ h.of_iso hiso, fun h ↦ h.of_iso hiso.symm⟩

/-- **Self-duality symmetry of `$t$`-cohomology occurrence sets**: if a contravariant functor
`dual : Dᵒᵖ ⥤ D` satisfies `IsZero (H^i_t(dual K)) ↔ IsZero (H^{-i}_t(K))` for all `i : ℤ` and
`dual.obj (Opposite.op K) ≅ K⟦2 * c⟧`, then `t.supportOccSet K` is symmetric around `c`. -/
theorem isSymmetricAround_supportOccSet_of_selfDual (dual : Dᵒᵖ ⥤ D) (K : D) (c : ℤ)
    (hdual : ∀ i : ℤ,
      IsZero ((t.heartCohomology i).obj (dual.obj (Opposite.op K))) ↔
        IsZero ((t.heartCohomology (-i)).obj K))
    (hiso : dual.obj (Opposite.op K) ≅ K⟦2 * c⟧) :
    IsSymmetricAround (t.supportOccSet K) c := by
  intro i
  have h1 : IsZero ((t.heartCohomology (-i)).obj (dual.obj (Opposite.op K))) ↔
      IsZero ((t.heartCohomology i).obj K) := by
    simpa only [neg_neg] using hdual (-i)
  have h2 : (-i) ∈ t.supportOccSet (dual.obj (Opposite.op K)) ↔
      (-i) ∈ t.supportOccSet (K⟦2 * c⟧) := by
    rw [t.supportOccSet_of_iso hiso]
  have h3 : (-i) ∈ t.supportOccSet (K⟦2 * c⟧) ↔ 2 * c - i ∈ t.supportOccSet K := by
    rw [t.mem_supportOccSet_shift_iff K (2 * c) (-i), ← sub_eq_add_neg]
  rw [mem_supportOccSet_iff, ← h1, ← mem_supportOccSet_iff, h2, h3]

end SupportOccSet

/-! ### 3. Retract closure and excision truncation isomorphisms -/

section RetractClosure

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D)

/-- Every aisle `t.le n` is closed under split subobjects (retracts): if `f : A ⟶ B` is a split
monomorphism and `t.IsLE B n`, then `t.IsLE A n`. -/
theorem isLE_of_isSplitMono {A B : D} (f : A ⟶ B) [IsSplitMono f] (n : ℤ) [t.IsLE B n] :
    t.IsLE A n := by
  rw [t.isLE_iff_isZero_truncGT_obj n A, IsZero.iff_id_eq_zero]
  have hB : IsZero ((t.truncGT n).obj B) := (t.isLE_iff_isZero_truncGT_obj n B).1 inferInstance
  calc 𝟙 ((t.truncGT n).obj A)
      = (t.truncGT n).map (f ≫ retraction f) := by rw [IsSplitMono.id, Functor.map_id]
    _ = (t.truncGT n).map f ≫ (t.truncGT n).map (retraction f) := (t.truncGT n).map_comp _ _
    _ = 0 ≫ (t.truncGT n).map (retraction f) := by rw [hB.eq_of_tgt ((t.truncGT n).map f) 0]
    _ = 0 := zero_comp

/-- Every coaisle `t.ge n` is closed under split subobjects (retracts): if `f : A ⟶ B` is a split
monomorphism and `t.IsGE B n`, then `t.IsGE A n`. -/
theorem isGE_of_isSplitMono {A B : D} (f : A ⟶ B) [IsSplitMono f] (n : ℤ) [t.IsGE B n] :
    t.IsGE A n := by
  rw [t.isGE_iff_isZero_truncLE_obj (n - 1) n (by lia) A, IsZero.iff_id_eq_zero]
  have hB : IsZero ((t.truncLE (n - 1)).obj B) :=
    (t.isGE_iff_isZero_truncLE_obj (n - 1) n (by lia) B).1 inferInstance
  calc 𝟙 ((t.truncLE (n - 1)).obj A)
      = (t.truncLE (n - 1)).map (f ≫ retraction f) := by rw [IsSplitMono.id, Functor.map_id]
    _ = (t.truncLE (n - 1)).map f ≫ (t.truncLE (n - 1)).map (retraction f) :=
        (t.truncLE (n - 1)).map_comp _ _
    _ = 0 ≫ (t.truncLE (n - 1)).map (retraction f) := by
        rw [hB.eq_of_tgt ((t.truncLE (n - 1)).map f) 0]
    _ = 0 := zero_comp

end RetractClosure

section ExcisionTruncation

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (t : TStructure D)

/-- **Excision Truncation Isomorphism**: for any distinguished triangle
`T.obj₁ ⟶ T.obj₂ ⟶ T.obj₃ ⟶ T.obj₁⟦1⟧` in a triangulated category `D`, if `t.IsGE T.obj₁ (n + 2)`
holds, then `(t.truncLE n).map T.mor₂` is an isomorphism. -/
theorem isIso_truncLE_map_of_distTriang (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₁ : t.IsGE T.obj₁ (n + 2)) :
    IsIso ((t.truncLE n).map T.mor₂) := by
  have hshift : t.IsGE (T.obj₁⟦(1 : ℤ)⟧) (n + 1) :=
    t.isGE_shift T.obj₁ (n + 2) 1 (n + 1) (by lia)
  exact t.isIso₁_truncLE_map_of_isGE T.rotate (rot_of_distTriang T hT) n (n + 1) rfl hshift

/-- **Excision Truncation Isomorphism with general threshold**: if `T ∈ distTriang D` and
`t.IsGE T.obj₁ m` for some integer `m ≥ n + 2`, then `(t.truncLE n).map T.mor₂` is an
isomorphism. -/
theorem isIso_truncLE_map_of_distTriang_of_ge (T : Triangle D) (hT : T ∈ distTriang D) (n m : ℤ)
    (hm : n + 2 ≤ m) (h₁ : t.IsGE T.obj₁ m) :
    IsIso ((t.truncLE n).map T.mor₂) :=
  t.isIso_truncLE_map_of_distTriang T hT n (t.isGE_of_ge T.obj₁ (n + 2) m hm)

/-- Canonical excision truncation isomorphism `(t.truncLE n).obj T.obj₂ ≅ (t.truncLE n).obj T.obj₃`
induced by `T.mor₂` whenever `T ∈ distTriang D` and `t.IsGE T.obj₁ (n + 2)`. -/
noncomputable def truncLEIsoOfDistTriang (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₁ : t.IsGE T.obj₁ (n + 2)) :
    (t.truncLE n).obj T.obj₂ ≅ (t.truncLE n).obj T.obj₃ :=
  @asIso _ _ _ _ ((t.truncLE n).map T.mor₂) (t.isIso_truncLE_map_of_distTriang T hT n h₁)

/-- The forward morphism of `t.truncLEIsoOfDistTriang T hT n h₁` is `(t.truncLE n).map T.mor₂`. -/
@[simp, grind =]
lemma truncLEIsoOfDistTriang_hom (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₁ : t.IsGE T.obj₁ (n + 2)) :
    (t.truncLEIsoOfDistTriang T hT n h₁).hom = (t.truncLE n).map T.mor₂ := rfl

/-- Naturality of `t.truncLEIsoOfDistTriang` with respect to the truncation inclusion
`t.truncLEι n`. -/
lemma truncLEIsoOfDistTriang_hom_comp_truncLEι (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₁ : t.IsGE T.obj₁ (n + 2)) :
    (t.truncLEIsoOfDistTriang T hT n h₁).hom ≫ (t.truncLEι n).app T.obj₃ =
      (t.truncLEι n).app T.obj₂ ≫ T.mor₂ :=
  (t.truncLEι n).naturality T.mor₂

end ExcisionTruncation

end TStructure

/-! ### 4. Stabilization and sequential colimit direct-summand splittings -/

section PrecompBijection

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Precomposition Bijectivity Criterion**: for any distinguished triangle
`T.obj₁ ⟶ T.obj₂ ⟶ T.obj₃ ⟶ T.obj₁⟦1⟧` and object `I : D`, if both `T.obj₃ ⟶ I` and
`T.obj₃ ⟶ I⟦1⟧` are subsingletons, then precomposition `fun f ↦ T.mor₁ ≫ f` from `T.obj₂ ⟶ I`
to `T.obj₁ ⟶ I` is bijective. -/
theorem bijective_precomp_of_distTriang_subsingleton (T : Triangle D) (hT : T ∈ distTriang D)
    (I : D) [Subsingleton (T.obj₃ ⟶ I)] [Subsingleton (T.obj₃ ⟶ I⟦(1 : ℤ)⟧)] :
    Function.Bijective (fun f : T.obj₂ ⟶ I ↦ T.mor₁ ≫ f) := by
  constructor
  · intro f₁ f₂ hEq
    dsimp only at hEq
    have hdiff : T.mor₁ ≫ (f₁ - f₂) = 0 := by
      rw [comp_sub, hEq, sub_self]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT (f₁ - f₂) hdiff
    have hg0 : g = 0 := Subsingleton.elim g 0
    rw [hg0, comp_zero] at hg
    exact sub_eq_zero.mp hg
  · intro h
    have hsubShift : Subsingleton (T.obj₃⟦(-1 : ℤ)⟧ ⟶ I) := by
      refine ⟨fun α β ↦ ?_⟩
      let e : T.obj₃ ≅ T.obj₃⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧ := (shiftNegShift T.obj₃ (1 : ℤ)).symm
      have h1 : e.hom ≫ α⟦(1 : ℤ)⟧' = e.hom ≫ β⟦(1 : ℤ)⟧' := Subsingleton.elim _ _
      have h2 : α⟦(1 : ℤ)⟧' = β⟦(1 : ℤ)⟧' := (cancel_epi e.hom).1 h1
      exact (shiftFunctor D (1 : ℤ)).map_injective h2
    let _ : Subsingleton (T.invRotate.obj₁ ⟶ I) := hsubShift
    have hzero : T.invRotate.mor₁ ≫ h = 0 := Subsingleton.elim _ _
    obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ T.invRotate (inv_rot_of_distTriang T hT) h hzero
    exact ⟨f, hf.symm⟩

/-- In any pretriangulated category `D`, every split monomorphism `f : I ⟶ K` exhibits `I` as a
binary biproduct summand `K ≅ I ⊞ E` with `f ≫ e.hom = biprod.inl`. -/
theorem exists_iso_biprod_of_isSplitMono {I K : D} (f : I ⟶ K) [IsSplitMono f] :
    ∃ (E : D) (e : K ≅ I ⊞ E), f ≫ e.hom = biprod.inl := by
  obtain ⟨E, g, h, hT⟩ := distinguished_cocone_triangle f
  have : Mono (Triangle.mk f g h).mor₁ := inferInstanceAs (Mono f)
  have h0 : h = 0 := Triangle.mor₃_eq_zero_of_mono₁ _ hT inferInstance
  obtain ⟨e, he₁, _⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang _ hT h0
  exact ⟨E, e, he₁⟩

end PrecompBijection

section SequentialStabilization

variable {D : Type u} [Category.{v} D]

private lemma comp_ofSequence_map_eq {trunc : ℕ → D} (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1))
    {I : D} (u : ∀ N : ℕ, trunc N ⟶ I) (hu : ∀ N : ℕ, v N ≫ u (N + 1) = u N)
    {M N : ℕ} (h : M ≤ N) :
    (Functor.ofSequence v).map (homOfLE h) ≫ u N = u M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [show homOfLE (le_refl M) = 𝟙 M from rfl, Functor.map_id]
    erw [id_comp]
  | succ k ih =>
    have h1 : M ≤ M + k := Nat.le_add_right M k
    have h2 : M + k ≤ M + k + 1 := Nat.le_add_right (M + k) 1
    have hcomp : homOfLE (Nat.le_add_right M (k + 1)) = homOfLE h1 ≫ homOfLE h2 :=
      Subsingleton.elim _ _
    rw [hcomp, Functor.map_comp]
    erw [assoc, Functor.ofSequence_map_homOfLE_succ, hu (M + k)]
    exact ih h1

/-- **Uniqueness of compatible retraction families**: if precomposition with `v N` is injective on
`trunc (N + 1) ⟶ I` for all `N ≥ N₀`, then any two compatible families `u₁, u₂ : ∀ N, trunc N ⟶ I`
agreeing at `N₀` coincide at every `N : ℕ`. -/
theorem compatible_retractions_unique {trunc : ℕ → D} (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1))
    {I : D} (N₀ : ℕ)
    (hinj : ∀ N : ℕ, N₀ ≤ N → Function.Injective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f))
    {u₁ u₂ : ∀ N : ℕ, trunc N ⟶ I} (h₀ : u₁ N₀ = u₂ N₀)
    (hu₁ : ∀ N : ℕ, v N ≫ u₁ (N + 1) = u₁ N)
    (hu₂ : ∀ N : ℕ, v N ≫ u₂ (N + 1) = u₂ N) :
    ∀ N : ℕ, u₁ N = u₂ N := by
  intro N
  by_cases hle : N ≤ N₀
  · rw [← comp_ofSequence_map_eq v u₁ hu₁ hle, ← comp_ofSequence_map_eq v u₂ hu₂ hle, h₀]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
    clear hle
    induction k with
    | zero => simpa using h₀
    | succ k ih =>
      apply hinj (N₀ + k) (Nat.le_add_right N₀ k)
      change v (N₀ + k) ≫ u₁ (N₀ + k + 1) = v (N₀ + k) ≫ u₂ (N₀ + k + 1)
      rw [hu₁ (N₀ + k), hu₂ (N₀ + k)]
      exact ih

private noncomputable def retractAbove {trunc : ℕ → D} (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1))
    {I : D} (N₀ : ℕ)
    (hstab : ∀ N : ℕ, N₀ ≤ N → Function.Bijective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f))
    (u₀ : trunc N₀ ⟶ I) :
    ∀ k : ℕ, trunc (N₀ + k) ⟶ I
  | 0 => u₀
  | k + 1 => (Equiv.ofBijective _ (hstab (N₀ + k) (Nat.le_add_right N₀ k))).symm
      (retractAbove v N₀ hstab u₀ k)

private lemma retractAbove_step {trunc : ℕ → D} (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1))
    {I : D} (N₀ : ℕ)
    (hstab : ∀ N : ℕ, N₀ ≤ N → Function.Bijective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f))
    (u₀ : trunc N₀ ⟶ I) (k : ℕ) :
    v (N₀ + k) ≫ retractAbove v N₀ hstab u₀ (k + 1) = retractAbove v N₀ hstab u₀ k :=
  (Equiv.ofBijective _ (hstab (N₀ + k) (Nat.le_add_right N₀ k))).apply_symm_apply _

private lemma eqToHom_retractAbove_step {trunc : ℕ → D} (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1))
    {I : D} (N₀ : ℕ)
    (hstab : ∀ N : ℕ, N₀ ≤ N → Function.Bijective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f))
    (u₀ : trunc N₀ ⟶ I) {M k : ℕ} (hM : M = N₀ + k) :
    v M ≫ eqToHom (congrArg trunc (by omega : M + 1 = N₀ + (k + 1))) ≫
      retractAbove v N₀ hstab u₀ (k + 1) =
    eqToHom (congrArg trunc hM) ≫ retractAbove v N₀ hstab u₀ k := by
  subst M
  simp [retractAbove_step]

private lemma eqToHom_retractAbove_congr {trunc : ℕ → D}
    {v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1)} {I : D} {N₀ : ℕ}
    {hstab : ∀ N : ℕ, N₀ ≤ N → Function.Bijective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f)}
    {u₀ : trunc N₀ ⟶ I} {M a b : ℕ} (hab : a = b)
    (ha : trunc M = trunc (N₀ + a)) (hb : trunc M = trunc (N₀ + b)) :
    eqToHom ha ≫ retractAbove v N₀ hstab u₀ a =
      eqToHom hb ≫ retractAbove v N₀ hstab u₀ b := by
  subst hab
  rfl

/-- **Stabilization Extension Theorem**: if precomposition `fun f ↦ v N ≫ f` on `trunc (N + 1) ⟶ I`
is bijective for all `N ≥ N₀`, then every morphism `u₀ : trunc N₀ ⟶ I` extends to a compatible
family `u : ∀ N, trunc N ⟶ I` satisfying `u N₀ = u₀` and `∀ N, v N ≫ u (N + 1) = u N`. -/
theorem exists_compatible_retractions_of_stabilization {trunc : ℕ → D}
    (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1)) {I : D} (N₀ : ℕ)
    (hstab : ∀ N : ℕ, N₀ ≤ N → Function.Bijective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f))
    (u₀ : trunc N₀ ⟶ I) :
    ∃ u : ∀ N : ℕ, trunc N ⟶ I, u N₀ = u₀ ∧ ∀ N : ℕ, v N ≫ u (N + 1) = u N := by
  let u : ∀ N : ℕ, trunc N ⟶ I := fun N ↦
    if h : N ≤ N₀ then
      (Functor.ofSequence v).map (homOfLE h) ≫ u₀
    else
      eqToHom (congrArg trunc (by omega : N = N₀ + (N - N₀))) ≫
        retractAbove v N₀ hstab u₀ (N - N₀)
  refine ⟨u, ?_, ?_⟩
  · simp only [u, le_refl, ↓reduceDIte]
    rw [show homOfLE (le_refl N₀) = 𝟙 N₀ from rfl, Functor.map_id]
    erw [id_comp]
  · intro N
    by_cases h1 : N + 1 ≤ N₀
    · have h0 : N ≤ N₀ := Nat.le_of_succ_le h1
      simp only [u, h0, h1, ↓reduceDIte]
      have hcomp : homOfLE h0 = homOfLE (Nat.le_add_right N 1) ≫ homOfLE h1 :=
        Subsingleton.elim _ _
      erw [← Functor.ofSequence_map_homOfLE_succ v N, ← assoc, ← Functor.map_comp, ← hcomp]
    · by_cases h0 : N ≤ N₀
      · have hEq : N = N₀ := by omega
        subst N
        simp only [u, le_refl, ↓reduceDIte, h1]
        have heq1 :
            eqToHom (congrArg trunc (by omega : N₀ + 1 = N₀ + (N₀ + 1 - N₀))) ≫
              retractAbove v N₀ hstab u₀ (N₀ + 1 - N₀) =
            eqToHom (congrArg trunc (by omega : N₀ + 1 = N₀ + 1)) ≫
              retractAbove v N₀ hstab u₀ 1 :=
          eqToHom_retractAbove_congr (by omega) _ _
        rw [heq1, eqToHom_refl, id_comp]
        erw [retractAbove_step v N₀ hstab u₀ 0,
          show homOfLE (le_refl N₀) = 𝟙 N₀ from rfl, Functor.map_id, id_comp]
        rfl
      · simp only [u, h0, h1, ↓reduceDIte]
        have hN : N = N₀ + (N - N₀) := by omega
        have heq1 :
            eqToHom (congrArg trunc (by omega : N + 1 = N₀ + (N + 1 - N₀))) ≫
              retractAbove v N₀ hstab u₀ (N + 1 - N₀) =
            eqToHom (congrArg trunc (by omega : N + 1 = N₀ + (N - N₀ + 1))) ≫
              retractAbove v N₀ hstab u₀ (N - N₀ + 1) :=
          eqToHom_retractAbove_congr (by omega) _ _
        rw [heq1]
        exact eqToHom_retractAbove_step v N₀ hstab u₀ hN

/-- **Existence and uniqueness of compatible retraction families** under stabilization for
`N ≥ N₀`. -/
theorem existsUnique_compatible_retractions_of_stabilization {trunc : ℕ → D}
    (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1)) {I : D} (N₀ : ℕ)
    (hstab : ∀ N : ℕ, N₀ ≤ N → Function.Bijective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f))
    (u₀ : trunc N₀ ⟶ I) :
    ∃! u : ∀ N : ℕ, trunc N ⟶ I, u N₀ = u₀ ∧ ∀ N : ℕ, v N ≫ u (N + 1) = u N := by
  obtain ⟨u, hu₀, hu⟩ := exists_compatible_retractions_of_stabilization v N₀ hstab u₀
  refine ⟨u, ⟨hu₀, hu⟩, fun u' ⟨hu'₀, hu'⟩ ↦ funext ?_⟩
  exact compatible_retractions_unique v N₀ (fun N hN ↦ (hstab N hN).1) (hu'₀.trans hu₀.symm) hu' hu

/-- **Sequential Colimit Retraction Descent**: given a colimit cocone `c` of `Functor.ofSequence v`,
if precomposition with `v N` on `trunc (N + 1) ⟶ I` is bijective for all `N ≥ N₀` and
`s₀ ≫ u₀ = 𝟙 I` at level `N₀`, then `u₀` extends to a colimit retraction `uInf : c.pt ⟶ I`
satisfying `c.ι.app N₀ ≫ uInf = u₀` and `s₀ ≫ c.ι.app N₀ ≫ uInf = 𝟙 I`. -/
theorem exists_retraction_of_colimit_stabilization {trunc : ℕ → D}
    (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1)) {I : D}
    (c : Cocone (Functor.ofSequence v)) (hc : IsColimit c) (N₀ : ℕ)
    (hstab : ∀ N : ℕ, N₀ ≤ N → Function.Bijective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f))
    (s₀ : I ⟶ trunc N₀) (u₀ : trunc N₀ ⟶ I) (hsu : s₀ ≫ u₀ = 𝟙 I) :
    ∃ uInf : c.pt ⟶ I, c.ι.app N₀ ≫ uInf = u₀ ∧ s₀ ≫ c.ι.app N₀ ≫ uInf = 𝟙 I := by
  obtain ⟨u, hu₀, hu⟩ := exists_compatible_retractions_of_stabilization v N₀ hstab u₀
  let coconeU : Cocone (Functor.ofSequence v) :=
    { pt := I
      ι := NatTrans.ofSequence (F := Functor.ofSequence v) (G := (Functor.const ℕ).obj I) u
        (fun N ↦ by
          erw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map, hu N, comp_id]) }
  let uInf : c.pt ⟶ I := hc.desc coconeU
  have hfac : c.ι.app N₀ ≫ uInf = u₀ := (hc.fac coconeU N₀).trans hu₀
  refine ⟨uInf, hfac, ?_⟩
  erw [hfac, hsu]

/-- **Split-Monomorphism Descent to a Sequential Colimit**: under stabilization of
`Hom(trunc N, I)` for `N ≥ N₀` and a splitting `s₀ ≫ u₀ = 𝟙 I`, the composite
`s₀ ≫ c.ι.app N₀ : I ⟶ c.pt` into any colimit cocone `c` is a split monomorphism. -/
theorem isSplitMono_of_colimit_stabilization {trunc : ℕ → D}
    (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1)) {I : D}
    (c : Cocone (Functor.ofSequence v)) (hc : IsColimit c) (N₀ : ℕ)
    (hstab : ∀ N : ℕ, N₀ ≤ N → Function.Bijective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f))
    (s₀ : I ⟶ trunc N₀) (u₀ : trunc N₀ ⟶ I) (hsu : s₀ ≫ u₀ = 𝟙 I) :
    IsSplitMono (s₀ ≫ c.ι.app N₀) := by
  obtain ⟨uInf, hfac, _⟩ :=
    exists_retraction_of_colimit_stabilization v c hc N₀ hstab s₀ u₀ hsu
  exact ⟨⟨{ retraction := uInf, id := by erw [assoc, hfac, hsu] }⟩⟩

end SequentialStabilization

section ColimitBiproductSplitting

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Sequential Colimit Direct-Summand Splitting**: in a pretriangulated category `D`, if
`c` is a colimit cocone of `Functor.ofSequence v`, precomposition with `v N` on `trunc (N + 1) ⟶ I`
is bijective for all `N ≥ N₀`, and `s₀ ≫ u₀ = 𝟙 I` at level `N₀`, then `I` splits off as a direct
summand of `c.pt`, i.e., `∃ E : D, Nonempty (c.pt ≅ I ⊞ E)`. -/
theorem exists_biproduct_iso_of_colimit_stabilization {trunc : ℕ → D}
    (v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1)) {I : D}
    (c : Cocone (Functor.ofSequence v)) (hc : IsColimit c) (N₀ : ℕ)
    (hstab : ∀ N : ℕ, N₀ ≤ N → Function.Bijective (fun f : trunc (N + 1) ⟶ I ↦ v N ≫ f))
    (s₀ : I ⟶ trunc N₀) (u₀ : trunc N₀ ⟶ I) (hsu : s₀ ≫ u₀ = 𝟙 I) :
    ∃ E : D, Nonempty (c.pt ≅ I ⊞ E) := by
  have : IsSplitMono (s₀ ≫ c.ι.app N₀) :=
    isSplitMono_of_colimit_stabilization v c hc N₀ hstab s₀ u₀ hsu
  obtain ⟨E, e, _⟩ := exists_iso_biprod_of_isSplitMono (s₀ ≫ c.ι.app N₀)
  exact ⟨E, ⟨e⟩⟩

end ColimitBiproductSplitting

/-! ### 5. Dual split-summand `$t$`-structure degree bound transfer -/

namespace TStructure

section DualSplitSummand

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D_B : Type u₂} [Category.{v₂} D_B] [Preadditive D_B] [HasZeroObject D_B] [HasShift D_B ℤ]
  [∀ n : ℤ, (shiftFunctor D_B n).Additive] [Pretriangulated D_B]

/-- **General Dual Split-Summand `IsLE` Transfer**: let `K ≅ I ⊞ E` in `D`, let `dual : Dᵒᵖ ⥤ D`
be a contravariant functor with isomorphisms `dual(K) ≅ K_shriek⟦aK⟧` and `dual(I) ≅ I⟦aI⟧`, and
let `F : D ⥤ D_B` commute with shifts (`[F.CommShift ℤ]`). If `t_B.IsLE (F.obj K_shriek) bK` and
`bK - aK + aI ≤ bI`, then `t_B.IsLE (F.obj I) bI`. -/
theorem isLE_of_dual_split_summand_shift (t_B : TStructure D_B)
    {K I E K_shriek : D} (eK : K ≅ I ⊞ E)
    (dual : Dᵒᵖ ⥤ D) (aK aI bK bI : ℤ) (hb : bK - aK + aI ≤ bI)
    (eDualK : dual.obj (Opposite.op K) ≅ K_shriek⟦aK⟧)
    (eDualI : dual.obj (Opposite.op I) ≅ I⟦aI⟧)
    (F : D ⥤ D_B) [F.CommShift ℤ]
    [t_B.IsLE (F.obj K_shriek) bK] :
    t_B.IsLE (F.obj I) bI := by
  let ι : I ⟶ K := biprod.inl ≫ eK.inv
  let π : K ⟶ I := eK.hom ≫ biprod.fst
  have hιπ : ι ≫ π = 𝟙 I := by
    simp only [ι, π, assoc, Iso.inv_hom_id_assoc, biprod.inl_fst]
  let iShift : I⟦aI⟧ ⟶ K_shriek⟦aK⟧ := eDualI.inv ≫ dual.map π.op ≫ eDualK.hom
  let rShift : K_shriek⟦aK⟧ ⟶ I⟦aI⟧ := eDualK.inv ≫ dual.map ι.op ≫ eDualI.hom
  have hirShift : iShift ≫ rShift = 𝟙 (I⟦aI⟧) := by
    calc iShift ≫ rShift
        = eDualI.inv ≫ (dual.map π.op ≫ dual.map ι.op) ≫ eDualI.hom := by
            simp only [iShift, rShift, assoc, Iso.hom_inv_id_assoc]
      _ = eDualI.inv ≫ dual.map (ι ≫ π).op ≫ eDualI.hom := by
            rw [← dual.map_comp, ← op_comp]
      _ = 𝟙 (I⟦aI⟧) := by
            rw [hιπ, op_id, dual.map_id, id_comp, eDualI.inv_hom_id]
  let f : (F.obj I)⟦aI⟧ ⟶ (F.obj K_shriek)⟦aK⟧ :=
    (F.commShiftIso aI).inv.app I ≫ F.map iShift ≫ (F.commShiftIso aK).hom.app K_shriek
  let r : (F.obj K_shriek)⟦aK⟧ ⟶ (F.obj I)⟦aI⟧ :=
    (F.commShiftIso aK).inv.app K_shriek ≫ F.map rShift ≫ (F.commShiftIso aI).hom.app I
  have hfr : f ≫ r = 𝟙 ((F.obj I)⟦aI⟧) := by
    calc f ≫ r
        = (F.commShiftIso aI).inv.app I ≫ (F.map iShift ≫ F.map rShift) ≫
            (F.commShiftIso aI).hom.app I := by
            simp only [f, r, assoc, Iso.hom_inv_id_app_assoc]
      _ = (F.commShiftIso aI).inv.app I ≫ F.map (iShift ≫ rShift) ≫
            (F.commShiftIso aI).hom.app I := by
            rw [← F.map_comp]
      _ = 𝟙 ((F.obj I)⟦aI⟧) := by
            rw [hirShift, F.map_id]
            erw [id_comp, Iso.inv_hom_id_app]
            rfl
  have : IsSplitMono f := ⟨⟨{ retraction := r, id := hfr }⟩⟩
  have : t_B.IsLE ((F.obj K_shriek)⟦aK⟧) (bK - aK) :=
    t_B.isLE_shift (F.obj K_shriek) bK aK (bK - aK) (by lia)
  have : t_B.IsLE ((F.obj I)⟦aI⟧) (bK - aK) :=
    t_B.isLE_of_isSplitMono f (bK - aK)
  have : t_B.IsLE (F.obj I) (bK - aK + aI) :=
    t_B.isLE_of_shift (F.obj I) (bK - aK + aI) aI (bK - aK) (by lia)
  exact t_B.isLE_of_le (F.obj I) (bK - aK + aI) bI hb

/-- **Dual Split-Summand `IsLE` Transfer (`2 * R - 2` to `2 * R`)**: given a direct summand
`K ≅ I ⊞ E` in `D`, a contravariant functor `dual : Dᵒᵖ ⥤ D` with
`dual.obj (Opposite.op K) ≅ K_shriek⟦2 * dimM - 2⟧` and `dual.obj (Opposite.op I) ≅ I⟦2 * dimM⟧`,
and a shift-commuting functor `F : D ⥤ D_B` (`[F.CommShift ℤ]`), if
`t_B.IsLE (F.obj K_shriek) (2 * R - 2)`, then `t_B.IsLE (F.obj I) (2 * R)`. -/
theorem isLE_of_dual_split_summand (t_B : TStructure D_B)
    {K I E K_shriek : D} (eK : K ≅ I ⊞ E)
    (dual : Dᵒᵖ ⥤ D) (dimM R : ℤ)
    (eDualK : dual.obj (Opposite.op K) ≅ K_shriek⟦2 * dimM - 2⟧)
    (eDualI : dual.obj (Opposite.op I) ≅ I⟦2 * dimM⟧)
    (F : D ⥤ D_B) [F.CommShift ℤ]
    [t_B.IsLE (F.obj K_shriek) (2 * R - 2)] :
    t_B.IsLE (F.obj I) (2 * R) :=
  t_B.isLE_of_dual_split_summand_shift eK dual (2 * dimM - 2) (2 * dimM) (2 * R - 2) (2 * R)
    (by lia) eDualK eDualI F

end DualSplitSummand

/-! ### 6. Non-vacuous derived-category witnesses over `ℚ` -/

section DerivedCategoryWitnesses

private lemma derivedCategory_rat_not_isZero_heartCohomology_zero :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
    let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    ¬ IsZero ((t.heartCohomology 0).obj Q₀) := by
  intro _ t Q₀ hZ
  have hmem : t.heart Q₀ := derivedCategory_singleFunctor_zero_self_mem_heart ℚ
  have e0 : (t.heartCohomology 0).obj Q₀ ≅ ⟨Q₀, hmem⟩ :=
    t.heartCohomology₀.mapIso ((shiftFunctorZero _ ℤ).app Q₀) ≪≫
      t.ιCompHeartCohomology₀Iso.app ⟨Q₀, hmem⟩
  have hQ0 : IsZero Q₀ := t.heart.ι.map_isZero (hZ.of_iso e0.symm)
  exact derivedCategory_singleFunctor_zero_self_not_isZero ℚ hQ0

private lemma derivedCategory_rat_supportOccSet_single_zero :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
    let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    t.supportOccSet Q₀ = {0} := by
  intro _ t Q₀
  ext i
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hi
    have hmem : t.heart Q₀ := derivedCategory_singleFunctor_zero_self_mem_heart ℚ
    have : t.IsLE Q₀ 0 := ((t.mem_heart_iff Q₀).1 hmem).1
    have : t.IsGE Q₀ 0 := ((t.mem_heart_iff Q₀).1 hmem).2
    have hsub := t.supportOccSet_subset_Icc_of_isGE_of_isLE Q₀ 0 0 hi
    simp only [Set.mem_Icc] at hsub
    lia
  · rintro rfl
    exact derivedCategory_rat_not_isZero_heartCohomology_zero

/-- **Derived-category occurrence-set, symmetry, amplitude, and Ngô codimension witness**:
on `DerivedCategory (ModuleCat.{0} ℚ)`, the complex `K := ℚ[0] ⊞ ℚ[-2]` has
`t.supportOccSet K = {0, 2}`, which is symmetric around `1` with amplitude `2` (and not `3`),
satisfies the hypotheses and conclusion of `ngo_codim_le_delta` for
`(dimM, dimB, dimZ, d, δ) = (1, 0, 0, 1, 0)`, whereas `t.supportOccSet ℚ[0] = {0}` is not
symmetric around `1`. -/
theorem derivedCategory_rat_supportOccSet_ngo_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
    let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let K : DerivedCategory (ModuleCat.{0} ℚ) := Q₀ ⊞ Q₀⟦(-2 : ℤ)⟧
    t.supportOccSet K = ({0, 2} : Set ℤ) ∧
      IsSymmetricAround (t.supportOccSet K) 1 ∧
      ¬ IsSymmetricAround (t.supportOccSet Q₀) 1 ∧
      HasAmplitudeAtLeast (t.supportOccSet K) 2 ∧
      ¬ HasAmplitudeAtLeast (t.supportOccSet K) 3 ∧
      ((0 : ℤ) - 0 ≤ 0) := by
  intro _ t Q₀ K
  have hQ₀ : t.supportOccSet Q₀ = {0} := derivedCategory_rat_supportOccSet_single_zero
  have hQ₂ : t.supportOccSet (Q₀⟦(-2 : ℤ)⟧) = {2} := by
    ext i
    rw [t.mem_supportOccSet_shift_iff, hQ₀]
    simp only [Set.mem_singleton_iff]
    constructor <;> intro h <;> lia
  have hK : t.supportOccSet K = ({0, 2} : Set ℤ) := by
    rw [t.supportOccSet_biprod, hQ₀, hQ₂]
    ext i
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  have hsymK : IsSymmetricAround (t.supportOccSet K) 1 := by
    rw [hK]
    intro i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> (rintro (hi | hi) <;> lia)
  have hnotSymQ₀ : ¬ IsSymmetricAround (t.supportOccSet Q₀) 1 := by
    rw [hQ₀, isSymmetricAround_singleton_iff]
    decide
  have hamp2 : HasAmplitudeAtLeast (t.supportOccSet K) 2 := by
    rw [hK]
    exact ⟨0, 2, by simp, by simp, by lia⟩
  have hnotAmp3 : ¬ HasAmplitudeAtLeast (t.supportOccSet K) 3 := by
    rw [hK]
    rintro ⟨i, j, hi, hj, hij⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> lia
  have hngo : (0 : ℤ) - 0 ≤ 0 :=
    ngo_codim_le_delta (S := t.supportOccSet K) (dimM := 1) (dimB := 0) (dimZ := 0) (d := 1)
      (δ := 0) (by lia) hsymK (by simpa using hamp2) (by
        intro m hm
        rw [hK] at hm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl <;> lia)
  exact ⟨hK, hsymK, hnotSymQ₀, hamp2, hnotAmp3, hngo⟩

/-- **Positive excision truncation witness on `DerivedCategory (ModuleCat.{0} ℚ)`**: for the
distinguished biproduct triangle `ℚ[-2] ⟶ ℚ[-2] ⊞ ℚ[0] ⟶ ℚ[0] ⟶ ℚ[-2]⟦1⟧`, the first vertex
`ℚ[-2]` is nonzero and satisfies `t.IsGE (ℚ[-2]) (0 + 2)`, so `(t.truncLE 0).map biprod.snd` is
an isomorphism by `t.isIso_truncLE_map_of_distTriang`. -/
theorem derivedCategory_rat_truncLE_excision_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
    let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let E : DerivedCategory (ModuleCat.{0} ℚ) := Q₀⟦(-2 : ℤ)⟧
    ¬ IsZero E ∧
      t.IsGE E (0 + 2) ∧
      IsIso ((t.truncLE 0).map (binaryBiproductTriangle E Q₀).mor₂) := by
  intro _ t Q₀ E
  have hmem : t.heart Q₀ := derivedCategory_singleFunctor_zero_self_mem_heart ℚ
  have : t.IsGE Q₀ 0 := ((t.mem_heart_iff Q₀).1 hmem).2
  have hEge : t.IsGE E (0 + 2) := t.isGE_shift Q₀ 0 (-2) (0 + 2) (by lia)
  have hEne : ¬ IsZero E := fun hZ ↦
    derivedCategory_singleFunctor_zero_self_not_isZero ℚ
      (((shiftFunctor _ (2 : ℤ)).map_isZero hZ).of_iso (shiftNegShift Q₀ (2 : ℤ)).symm)
  have hT : binaryBiproductTriangle E Q₀ ∈ distTriang (DerivedCategory (ModuleCat.{0} ℚ)) :=
    binaryBiproductTriangle_distinguished E Q₀
  exact ⟨hEne, hEge, t.isIso_truncLE_map_of_distTriang _ hT 0 hEge⟩

/-- **Sharpness witness for excision truncation at threshold `n + 1`**: in the rotated
contractible triangle `ℚ[-1] ⟶ 0 ⟶ ℚ[-1]⟦1⟧ ⟶ ℚ[-1]⟦1⟧` on `DerivedCategory (ModuleCat.{0} ℚ)`,
the first vertex `ℚ[-1]` satisfies `t.IsGE (ℚ[-1]) (0 + 1)` (one below `0 + 2`), yet
`(t.truncLE 0).map T.mor₂` is not an isomorphism. -/
theorem derivedCategory_rat_truncLE_excision_sharpness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
    let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let E' : DerivedCategory (ModuleCat.{0} ℚ) := Q₀⟦(-1 : ℤ)⟧
    let T : Triangle (DerivedCategory (ModuleCat.{0} ℚ)) :=
      (contractibleTriangle E').rotate
    T ∈ distTriang (DerivedCategory (ModuleCat.{0} ℚ)) ∧
      t.IsGE T.obj₁ (0 + 1) ∧
      ¬ IsIso ((t.truncLE 0).map T.mor₂) := by
  intro _ t Q₀ E' T
  have hT : T ∈ distTriang (DerivedCategory (ModuleCat.{0} ℚ)) :=
    rot_of_distTriang _ (contractible_distinguished E')
  have hmem : t.heart Q₀ := derivedCategory_singleFunctor_zero_self_mem_heart ℚ
  have : t.IsLE Q₀ 0 := ((t.mem_heart_iff Q₀).1 hmem).1
  have : t.IsGE Q₀ 0 := ((t.mem_heart_iff Q₀).1 hmem).2
  have hE'ge : t.IsGE T.obj₁ (0 + 1) := t.isGE_shift Q₀ 0 (-1) (0 + 1) (by lia)
  refine ⟨hT, hE'ge, fun hIso ↦ ?_⟩
  have hZ2 : IsZero ((t.truncLE 0).obj T.obj₂) := (t.truncLE 0).map_isZero (isZero_zero _)
  have hZ3 : IsZero ((t.truncLE 0).obj T.obj₃) := hZ2.of_iso (@asIso _ _ _ _ _ hIso).symm
  have h3le : t.IsLE T.obj₃ 0 := by
    have : t.IsLE E' 1 := t.isLE_shift Q₀ 0 (-1) 1 (by lia)
    exact t.isLE_shift E' 1 1 0 (by lia)
  have hZ3' : IsZero T.obj₃ := hZ3.of_iso (asIso ((t.truncLEι 0).app T.obj₃)).symm
  have hZQ₀ : IsZero Q₀ := hZ3'.of_iso (shiftNegShift Q₀ (1 : ℤ)).symm
  exact derivedCategory_singleFunctor_zero_self_not_isZero ℚ hZQ₀

/-- **Sequential colimit splitting witness on `DerivedCategory (ModuleCat.{0} ℚ)`**: on the
non-constant stabilizing sequence `ℚ[0] ⟶ ℚ[0] ⊞ ℚ[0] ⟶ ℚ[0] ⊞ ℚ[0] ⟶ ⋯`, precomposition at
`N = 0` fails to be injective, stabilization holds for all `N ≥ 1` via
`bijective_precomp_of_distTriang_subsingleton`, and `exists_biproduct_iso_of_colimit_stabilization`
splits `ℚ[0]` off the colimit `c.pt ≅ ℚ[0] ⊞ E`. -/
theorem derivedCategory_rat_colimit_splitting_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let trunc : ℕ → DerivedCategory (ModuleCat.{0} ℚ) :=
      fun N ↦ Nat.casesOn N Q₀ (fun _ ↦ Q₀ ⊞ Q₀)
    let v : ∀ N : ℕ, trunc N ⟶ trunc (N + 1) :=
      fun N ↦ Nat.casesOn N biprod.inl (fun _ ↦ 𝟙 (Q₀ ⊞ Q₀))
    ¬ IsZero Q₀ ∧
      ¬ Function.Injective (fun f : trunc 1 ⟶ Q₀ ↦ v 0 ≫ f) ∧
      ∃ (c : Cocone (Functor.ofSequence v)), Nonempty (IsColimit c) ∧
        ∃ E : DerivedCategory (ModuleCat.{0} ℚ), Nonempty (c.pt ≅ Q₀ ⊞ E) := by
  intro _ Q₀ trunc v
  have hQ₀ne : ¬ IsZero Q₀ := derivedCategory_singleFunctor_zero_self_not_isZero ℚ
  have hnotInj : ¬ Function.Injective (fun f : trunc 1 ⟶ Q₀ ↦ v 0 ≫ f) := by
    intro hinj
    have hEq : (biprod.snd : Q₀ ⊞ Q₀ ⟶ Q₀) = 0 := hinj (by
      change biprod.inl ≫ (biprod.snd : Q₀ ⊞ Q₀ ⟶ Q₀) = biprod.inl ≫ 0
      rw [biprod.inl_snd, comp_zero])
    have hid : 𝟙 Q₀ = 0 := by
      calc 𝟙 Q₀ = biprod.inr ≫ (biprod.snd : Q₀ ⊞ Q₀ ⟶ Q₀) := biprod.inr_snd.symm
        _ = biprod.inr ≫ 0 := by rw [hEq]
        _ = 0 := comp_zero
    exact hQ₀ne ((IsZero.iff_id_eq_zero Q₀).2 hid)
  let appC : ∀ N : ℕ, trunc N ⟶ Q₀ ⊞ Q₀ :=
    fun N ↦ Nat.casesOn N biprod.inl (fun _ ↦ 𝟙 (Q₀ ⊞ Q₀))
  let c : Cocone (Functor.ofSequence v) :=
    { pt := Q₀ ⊞ Q₀
      ι := NatTrans.ofSequence
        (F := Functor.ofSequence v)
        (G := (Functor.const ℕ).obj (Q₀ ⊞ Q₀)) appC (fun N ↦ by
          cases N with
          | zero =>
            erw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
            rfl
          | succ n =>
            erw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
            rfl) }
  have hc : IsColimit c :=
    { desc := fun s ↦ s.ι.app 1
      fac := fun s j ↦ by
        cases j with
        | zero =>
          have hw := s.ι.naturality (homOfLE (Nat.le_add_right 0 1))
          change (Functor.ofSequence v).map (homOfLE (Nat.le_add_right 0 1)) ≫ s.ι.app 1 =
            s.ι.app 0 ≫ 𝟙 s.pt at hw
          erw [comp_id, Functor.ofSequence_map_homOfLE_succ] at hw
          exact hw
        | succ k =>
          erw [id_comp]
          induction k with
          | zero => rfl
          | succ k ih =>
            have hw := s.ι.naturality (homOfLE (Nat.le_add_right (k + 1) 1))
            change (Functor.ofSequence v).map (homOfLE (Nat.le_add_right (k + 1) 1)) ≫
              s.ι.app (k + 1 + 1) = s.ι.app (k + 1) ≫ 𝟙 s.pt at hw
            erw [comp_id, Functor.ofSequence_map_homOfLE_succ] at hw
            have hstep : v (k + 1) ≫ s.ι.app (k + 1 + 1) = s.ι.app (k + 1 + 1) := by
              change 𝟙 (Q₀ ⊞ Q₀) ≫ s.ι.app (k + 1 + 1) = s.ι.app (k + 1 + 1)
              erw [id_comp]
            exact ih.trans (hw.symm.trans hstep)
      uniq := fun s m hm ↦ by
        have hm1 := hm 1
        erw [id_comp] at hm1
        exact hm1 }
  have hstab : ∀ N : ℕ, 1 ≤ N →
      Function.Bijective (fun f : trunc (N + 1) ⟶ Q₀ ↦ v N ≫ f) := by
    intro N hN
    cases N with
    | zero => omega
    | succ k =>
      have hsub1 : Subsingleton ((contractibleTriangle (Q₀ ⊞ Q₀)).obj₃ ⟶ Q₀) :=
        ⟨fun a b ↦ (isZero_zero _).eq_of_src a b⟩
      have hsub2 : Subsingleton ((contractibleTriangle (Q₀ ⊞ Q₀)).obj₃ ⟶ Q₀⟦(1 : ℤ)⟧) :=
        ⟨fun a b ↦ (isZero_zero _).eq_of_src a b⟩
      exact bijective_precomp_of_distTriang_subsingleton (contractibleTriangle (Q₀ ⊞ Q₀))
        (contractible_distinguished (Q₀ ⊞ Q₀)) Q₀
  obtain ⟨E, hE⟩ := exists_biproduct_iso_of_colimit_stabilization v c hc 1
    hstab (biprod.inl : Q₀ ⟶ trunc 1) (biprod.fst : trunc 1 ⟶ Q₀)
    biprod.inl_fst
  exact ⟨hQ₀ne, hnotInj, c, ⟨hc⟩, E, hE⟩

end DerivedCategoryWitnesses

end TStructure

end CategoryTheory.Triangulated
