module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.Steinberg.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Limits

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct

/-!
# Highest-Weight Tilting Summand Multiplicity and Single-Summand Extraction

This module develops the additive-categorical tilting multiplicity and single-summand extraction
theorems on top of unitriangular formal characters:

1. **Additive biproduct character formula**:
   `CategoryTheory.map_biproduct_of_additive` evaluates any isomorphism-invariant additive
   invariant `ch : A → B` vanishing on zero objects on a finite biproduct `⨁ j : J, f j` as
   `∑ j : J, ch (f j)`.
2. **Highest-weight tilting summand multiplicity and single-summand extraction**:
   in any preadditive category `A` with finite biproducts and an isomorphism-invariant additive
   character `ch : A → AddMonoidAlgebra ℤ Λ`, if `M ≅ ⨁ (s : Σ i : I, Fin (m i)), T (μ s.1)` has
   unitriangular character below `lam` relative to a highest-weight object family `T`, then `lam`
   occurs with total multiplicity `1` and all active summand weights satisfy `μ i ≤ lam`
   (`CategoryTheory.tilting_multiplicity_of_isUnitriangularBelow`); if no strictly smaller weight
   occurs with positive multiplicity, all other multiplicities vanish, `ch M = ch (T lam)`, and
   `Nonempty (M ≅ T lam)` (`CategoryTheory.tilting_single_summand_iso_of_isUnitriangularBelow`).
3. **`[Nontrivial]` categorical witness in `FGModuleCat ℚ`**:
   `CategoryTheory.fgModuleCat_rat_tilting_single_summand_witness` instantiates single-summand
   extraction on finite-dimensional `ℚ`-vector spaces using the dimension character.

## Main declarations

* `CategoryTheory.map_biproduct_of_additive`: additive invariant of a finite biproduct.
* `CategoryTheory.tilting_multiplicity_of_isUnitriangularBelow`: highest-weight summand
  multiplicity `1` and weight upper bound for biproduct decompositions.
* `CategoryTheory.tilting_single_summand_iso_of_isUnitriangularBelow`: single-summand categorical
  isomorphism extraction `Nonempty (M ≅ T lam)`.
* `CategoryTheory.fgModuleCat_rat_tilting_single_summand_witness`: `[Nontrivial]` witness in
  `FGModuleCat ℚ`.
-/

@[expose] public section

/-! ### Highest-weight tilting summand multiplicity in additive categories -/

namespace CategoryTheory

open Limits

section AdditiveBiproductCharacter

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]

/-- Any isomorphism-invariant additive invariant `ch : A → B` vanishing on zero objects sends a
finite biproduct `⨁ j : J, f j` to `∑ j : J, ch (f j)`. -/
theorem map_biproduct_of_additive {B J : Type*} [AddCommMonoid B] [Fintype J]
    (ch : A → B)
    (h0 : ∀ X : A, IsZero X → ch X = 0)
    (hiso : ∀ {X Y : A}, (X ≅ Y) → ch X = ch Y)
    (hadd : ∀ (X Y : A) [HasBinaryBiproduct X Y], ch (X ⊞ Y) = ch X + ch Y) (f : J → A) :
    ch (⨁ f) = ∑ j : J, ch (f j) := by
  classical
  have _ : HasBinaryBiproducts A := hasBinaryBiproducts_of_finite_biproducts A
  refine Fintype.induction_empty_option
    (P := fun K _ ↦ ∀ g : K → A, ch (⨁ g) = ∑ k : K, ch (g k))
    ?_ ?_ ?_ J f
  · intro α β _ e hα g
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [hiso (biproduct.whiskerEquiv e fun _ ↦ Iso.refl _).symm, hα fun a ↦ g (e a)]
    exact e.sum_comp fun b ↦ ch (g b)
  · intro g
    rw [h0 _ (TauCeti.isZero_biproduct_of_isEmpty g), Finset.univ_eq_empty, Finset.sum_empty]
  · intro α _ ih g
    rw [hiso (TauCeti.biproductOptionIso g), hadd, ih, Fintype.sum_option]

/-- **Highest-weight tilting summand multiplicity**: let `ch : A → AddMonoidAlgebra ℤ Λ` be an
isomorphism-invariant additive character on a preadditive category `A` with finite biproducts over
a partial order `Λ`, and let `T : Λ → A` have highest-weight characters over `Ω : Set Λ`. If `M`
has character unitriangularly supported below `lam` and decomposes as
`M ≅ ⨁ fun s : (Σ i : I, Fin (m i)) ↦ T (μ s.1)` with `[Fintype I]` and `∀ i, μ i ∈ Ω`, then
`lam ∈ Ω`, `lam` occurs with total multiplicity
`(∑ i : I, Finsupp.single (μ i) (m i)) lam = 1`, and every `i : I` with `0 < m i`
satisfies `μ i ≤ lam`. -/
theorem tilting_multiplicity_of_isUnitriangularBelow {Λ I : Type*} [PartialOrder Λ]
    [Fintype I] {ch : A → AddMonoidAlgebra ℤ Λ}
    (h0 : ∀ X : A, IsZero X → ch X = 0)
    (hiso : ∀ {X Y : A}, (X ≅ Y) → ch X = ch Y)
    (hadd : ∀ (X Y : A) [HasBinaryBiproduct X Y], ch (X ⊞ Y) = ch X + ch Y)
    {Ω : Set Λ} {T : Λ → A}
    (hT : AddMonoidAlgebra.IsHighestWeightCharOn Ω (fun ν ↦ ch (T ν)))
    {M : A} {lam : Λ} (hM : AddMonoidAlgebra.IsUnitriangularBelow lam (ch M))
    {μ : I → Λ} (hμ : ∀ i, μ i ∈ Ω) {m : I → ℕ}
    (hdecomp : Nonempty (M ≅ ⨁ fun s : (Σ i : I, Fin (m i)) ↦ T (μ s.1))) :
    lam ∈ Ω ∧
      (∑ i : I, Finsupp.single (μ i) (m i)) lam = 1 ∧
      (∀ i : I, 0 < m i → μ i ≤ lam) := by
  classical
  have hchM : ch M = ∑ i : I, (m i : ℤ) • ch (T (μ i)) := by
    rw [hiso hdecomp.some, map_biproduct_of_additive ch h0 hiso hadd, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, natCast_zsmul]
  set S : Finset Λ := Finset.univ.image μ
  set mult : Λ → ℕ := fun ν ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ μ i = ν), m i
  have hSsub : (S : Set Λ) ⊆ Ω := by
    intro ν hν
    rw [Finset.mem_coe, Finset.mem_image] at hν
    obtain ⟨i, -, rfl⟩ := hν
    exact hμ i
  have hgroup : ch M = ∑ ν ∈ S, (mult ν : ℤ) • ch (T ν) := by
    rw [hchM, ← Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem μ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hfib : (∑ i ∈ Finset.univ.filter (fun i ↦ μ i = ν), (m i : ℤ) • ch (T (μ i))) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ μ i = ν), (m i : ℤ) • ch (T ν) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hfib, ← Finset.sum_smul, ← Nat.cast_sum]
  have hle_all : ∀ ν ∈ S, 0 < mult ν → ν ≤ lam := by
    intro ν hνS hpos
    by_contra hnot_le
    set W := S.filter fun x ↦ 0 < mult x ∧ ¬ x ≤ lam
    have hW_ne : W.Nonempty := ⟨ν, Finset.mem_filter.mpr ⟨hνS, hpos, hnot_le⟩⟩
    obtain ⟨x_max, hmax⟩ := W.exists_maximal hW_ne
    obtain ⟨hxS, hx_pos, hx_not_le⟩ := Finset.mem_filter.mp hmax.1
    have heval : (ch M).coeff x_max = (mult x_max : ℤ) := by
      rw [hgroup, AddMonoidAlgebra.coeff_sum]
      simpa only [AddMonoidAlgebra.coeff_smul] using
        Finsupp.apply_sum_eq_of_isUnitriangularBelow (w := fun y ↦ y)
          (fun y hy ↦ hT y (hSsub hy)) (fun y ↦ (mult y : ℤ)) hxS fun y hyS hmy hxy ↦ by
            have hyW : y ∈ W := Finset.mem_filter.mpr
              ⟨hyS, by omega, fun hylam ↦ hx_not_le (hxy.trans hylam)⟩
            exact (le_antisymm hxy (hmax.2 hyW hxy)).symm
    have hzero : (ch M).coeff x_max = 0 := hM.coeff_eq_zero_of_not_le hx_not_le
    omega
  have hi_le : ∀ i : I, 0 < m i → μ i ≤ lam := by
    intro i hmi
    have hmem : i ∈ Finset.univ.filter (fun j ↦ μ j = μ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hpos : 0 < mult (μ i) :=
      lt_of_lt_of_le hmi (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
    exact hle_all (μ i) (Finset.mem_image_of_mem μ (Finset.mem_univ i)) hpos
  have hlamS : lam ∈ S := by
    by_contra hlamS
    have hzero_coeff : (ch M).coeff lam = 0 := by
      rw [hgroup, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun y hyS ↦ ?_
      have hne_y : y ≠ lam := fun heq ↦ hlamS (heq ▸ hyS)
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
      by_cases hmy : mult y = 0
      · rw [hmy, Nat.cast_zero, zero_smul]
      · have hy_le : y ≤ lam := hle_all y hyS (Nat.pos_of_ne_zero hmy)
        rw [(hT y (hSsub hyS)).coeff_eq_zero_of_not_le
          (fun hly ↦ hne_y (le_antisymm hy_le hly)), smul_zero]
    exact one_ne_zero (hM.coeff_self.symm.trans hzero_coeff)
  have heval_lam : (ch M).coeff lam = (mult lam : ℤ) := by
    rw [hgroup, AddMonoidAlgebra.coeff_sum]
    simpa only [AddMonoidAlgebra.coeff_smul] using
      Finsupp.apply_sum_eq_of_isUnitriangularBelow (w := fun y ↦ y)
        (fun y hy ↦ hT y (hSsub hy)) (fun y ↦ (mult y : ℤ)) hlamS fun y hyS hmy hly ↦
          le_antisymm (hle_all y hyS (by omega)) hly
  have hmult_one : mult lam = 1 := by
    have h1 := hM.coeff_self
    rw [heval_lam] at h1
    omega
  have hlam_mem : lam ∈ Ω := by
    have hpos : 0 < mult lam := by omega
    obtain ⟨i, hi_filt, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    rw [← (Finset.mem_filter.mp hi_filt).2]
    exact hμ i
  have hfinsupp_eq : (∑ i : I, Finsupp.single (μ i) (m i)) lam = mult lam := by
    dsimp only [mult]
    rw [Finsupp.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : μ i = lam <;> simp [h]
  exact ⟨hlam_mem, hfinsupp_eq.trans hmult_one, hi_le⟩

/-- **Single-summand tilting extraction**: under the hypotheses of
`tilting_multiplicity_of_isUnitriangularBelow`, if no index `i : I` with `μ i < lam` has positive
multiplicity (`∀ i, μ i < lam → m i = 0`), then every weight `ν ≠ lam` has total multiplicity `0`,
`ch M = ch (T lam)`, and `M` is categorically isomorphic to the single summand `T lam`. -/
theorem tilting_single_summand_iso_of_isUnitriangularBelow {Λ I : Type*} [PartialOrder Λ]
    [Fintype I] {ch : A → AddMonoidAlgebra ℤ Λ}
    (h0 : ∀ X : A, IsZero X → ch X = 0)
    (hiso : ∀ {X Y : A}, (X ≅ Y) → ch X = ch Y)
    (hadd : ∀ (X Y : A) [HasBinaryBiproduct X Y], ch (X ⊞ Y) = ch X + ch Y)
    {Ω : Set Λ} {T : Λ → A}
    (hT : AddMonoidAlgebra.IsHighestWeightCharOn Ω (fun ν ↦ ch (T ν)))
    {M : A} {lam : Λ} (hM : AddMonoidAlgebra.IsUnitriangularBelow lam (ch M))
    {μ : I → Λ} (hμ : ∀ i, μ i ∈ Ω) {m : I → ℕ}
    (hdecomp : Nonempty (M ≅ ⨁ fun s : (Σ i : I, Fin (m i)) ↦ T (μ s.1)))
    (hmin : ∀ i : I, μ i < lam → m i = 0) :
    (∀ ν ≠ lam, (∑ i : I, Finsupp.single (μ i) (m i)) ν = 0) ∧
      ch M = ch (T lam) ∧
      Nonempty (M ≅ T lam) := by
  classical
  obtain ⟨_, hmult_lam_fs, hi_le⟩ :=
    tilting_multiplicity_of_isUnitriangularBelow h0 hiso hadd hT hM hμ hdecomp
  have hfinsupp_filt : ∀ ν : Λ,
      (∑ i : I, Finsupp.single (μ i) (m i)) ν =
        ∑ i ∈ Finset.univ.filter (fun i ↦ μ i = ν), m i := by
    intro ν
    rw [Finsupp.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : μ i = ν <;> simp [h]
  have hmult_lam : (∑ i ∈ Finset.univ.filter (fun i ↦ μ i = lam), m i) = 1 :=
    (hfinsupp_filt lam).symm.trans hmult_lam_fs
  have hi_eq : ∀ i : I, 0 < m i → μ i = lam := by
    intro i hpos
    have hle := hi_le i hpos
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hmin i hlt) hpos.ne'
    · exact heq
  have hmult_ne : ∀ ν ≠ lam, (∑ i ∈ Finset.univ.filter (fun i ↦ μ i = ν), m i) = 0 := by
    intro ν hne
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    by_contra hmi
    exact hne ((Finset.mem_filter.mp hi).2.symm.trans (hi_eq i (Nat.pos_of_ne_zero hmi)))
  have hpos_lam : (∑ i ∈ Finset.univ.filter (fun i ↦ μ i = lam), m i) ≠ 0 := by omega
  obtain ⟨i₀, hi₀_filt, hmi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_lam
  have hμi₀ : μ i₀ = lam := (Finset.mem_filter.mp hi₀_filt).2
  have hother_zero : ∀ j : I, j ≠ i₀ → m j = 0 := by
    intro j hj
    by_contra hmj
    have hμj : μ j = lam := hi_eq j (Nat.pos_of_ne_zero hmj)
    have hj_filt : j ∈ Finset.univ.filter (fun i ↦ μ i = lam) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hμj⟩
    have hpair : m i₀ + m j ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ μ i = lam), m i := by
      rw [← Finset.sum_pair hj.symm]
      refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi₀_filt
      · rw [Finset.mem_singleton.mp hx']
        exact hj_filt
    omega
  have hmi₀_one : m i₀ = 1 := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ hother_zero j hj)
      (fun hn ↦ absurd hi₀_filt hn)] at hmult_lam
    exact hmult_lam
  let s₀ : Σ i : I, Fin (m i) := ⟨i₀, ⟨0, by omega⟩⟩
  let huniq : Unique (Σ i : I, Fin (m i)) :=
    { default := s₀
      uniq := fun ⟨j, k⟩ ↦ by
        by_cases hj : j = i₀
        · subst hj
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          change k.val = 0
          omega
        · exfalso
          have h0j := hother_zero j hj
          exact absurd k.isLt (by omega) }
  have hdef_eq : μ (@default (Σ i : I, Fin (m i)) huniq.toInhabited).1 = lam := hμi₀
  let isoSingle : (⨁ fun s : (Σ i : I, Fin (m i)) ↦ T (μ s.1)) ≅ T lam :=
    @biproductUniqueIso _ _ _ _ huniq (fun s ↦ T (μ s.1)) ≪≫ eqToIso (congrArg T hdef_eq)
  have hisoM : Nonempty (M ≅ T lam) := ⟨hdecomp.some ≪≫ isoSingle⟩
  exact ⟨fun ν hne ↦ (hfinsupp_filt ν).trans (hmult_ne ν hne), hiso hisoM.some, hisoM⟩

end AdditiveBiproductCharacter

section FGModuleCatWitness

/-- `[Nontrivial]` categorical witness in `FGModuleCat ℚ`: equipping `FGModuleCat ℚ` with the
dimension character `X ↦ single 0 (Module.finrank ℚ X : ℤ)` on `Λ = ℤ`, the biproduct
`⨁ (s : Σ b : Bool, Fin (if b then 1 else 0)), FGModuleCat.of ℚ ℚ` with multiplicities `(1, 0)` has
unitriangular character below `0` and extracts an isomorphism to the nontrivial `1`-dimensional
vector space `FGModuleCat.of ℚ ℚ`. -/
theorem fgModuleCat_rat_tilting_single_summand_witness :
    let _ : HasFiniteBiproducts (FGModuleCat.{0} ℚ) := HasFiniteBiproducts.of_hasFiniteProducts
    let T : ℤ → FGModuleCat.{0} ℚ := fun _ ↦ FGModuleCat.of ℚ ℚ
    let m : Bool → ℕ := fun b ↦ if b then 1 else 0
    let μ : Bool → ℤ := fun _ ↦ 0
    Nonempty ((⨁ fun s : (Σ b : Bool, Fin (m b)) ↦ T (μ s.1)) ≅ T 0) ∧
      Nontrivial (T 0) := by
  let _ : HasFiniteBiproducts (FGModuleCat.{0} ℚ) := HasFiniteBiproducts.of_hasFiniteProducts
  dsimp only
  let T : ℤ → FGModuleCat.{0} ℚ := fun _ ↦ FGModuleCat.of ℚ ℚ
  let m : Bool → ℕ := fun b ↦ if b then 1 else 0
  let μ : Bool → ℤ := fun _ ↦ 0
  let ch : FGModuleCat.{0} ℚ → AddMonoidAlgebra ℤ ℤ :=
    fun X ↦ AddMonoidAlgebra.single (0 : ℤ) (Module.finrank ℚ X : ℤ)
  have h0 : ∀ X : FGModuleCat.{0} ℚ, IsZero X → ch X = 0 := by
    intro X hX
    have hsub : Subsingleton X := by
      refine ⟨fun x y ↦ ?_⟩
      have hid : (𝟙 X : X ⟶ X) = 0 := hX.eq_of_src _ _
      have hx := LinearMap.congr_fun (congrArg (fun f : X ⟶ X ↦ f.hom.hom) hid) x
      have hy := LinearMap.congr_fun (congrArg (fun f : X ⟶ X ↦ f.hom.hom) hid) y
      simp only [FGModuleCat.hom_hom_id, LinearMap.id_apply] at hx hy
      exact hx.trans hy.symm
    simp [ch, Module.finrank_zero_of_subsingleton]
  have hiso : ∀ {X Y : FGModuleCat.{0} ℚ}, (X ≅ Y) → ch X = ch Y := by
    intro X Y e
    simp only [ch, LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv e)]
  have hadd : ∀ (X Y : FGModuleCat.{0} ℚ) [HasBinaryBiproduct X Y],
      ch (X ⊞ Y) = ch X + ch Y := by
    intro X Y _
    let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
    have _ : PreservesBinaryBiproduct X Y F :=
      preservesBinaryBiproduct_of_preservesBinaryProduct F
    have he : F.obj (X ⊞ Y) ≅ X.obj ⊞ Y.obj := F.mapBiprod X Y
    have hfr : Module.finrank ℚ (X ⊞ Y : FGModuleCat.{0} ℚ) =
        Module.finrank ℚ X + Module.finrank ℚ Y :=
      (LinearEquiv.finrank_eq (he ≪≫ ModuleCat.biprodIsoProd X.obj Y.obj).toLinearEquiv).trans
        (Module.finrank_prod (R := ℚ) (M := X.obj) (M' := Y.obj))
    simp [ch, hfr, Nat.cast_add]
  have hT : AddMonoidAlgebra.IsHighestWeightCharOn ({0} : Set ℤ) (fun ν ↦ ch (T ν)) := by
    intro ν hν
    rw [Set.mem_singleton_iff.mp hν]
    have hfr1 : Module.finrank ℚ (T 0) = 1 := Module.finrank_self ℚ
    change AddMonoidAlgebra.IsUnitriangularBelow (0 : ℤ)
      (AddMonoidAlgebra.single (0 : ℤ) (Module.finrank ℚ (T 0) : ℤ))
    rw [hfr1, Nat.cast_one]
    exact AddMonoidAlgebra.isUnitriangularBelow_single_one (0 : ℤ)
  let M : FGModuleCat.{0} ℚ := ⨁ fun s : (Σ b : Bool, Fin (m b)) ↦ T (μ s.1)
  have hM : AddMonoidAlgebra.IsUnitriangularBelow (0 : ℤ) (ch M) := by
    rw [map_biproduct_of_additive ch h0 hiso hadd, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_bool]
    have hfr1 : Module.finrank ℚ (T 0) = 1 := Module.finrank_self ℚ
    have hsum_eq : m true • ch (T (μ true)) + m false • ch (T (μ false)) =
        AddMonoidAlgebra.single (0 : ℤ) (1 : ℤ) := by
      simp [m, μ, ch, hfr1]
    rw [hsum_eq]
    exact AddMonoidAlgebra.isUnitriangularBelow_single_one (0 : ℤ)
  obtain ⟨-, -, hisoM⟩ := tilting_single_summand_iso_of_isUnitriangularBelow
    h0 hiso hadd hT hM (fun _ ↦ Set.mem_singleton 0) ⟨Iso.refl M⟩
      (fun _ hlt ↦ absurd hlt (lt_irrefl 0))
  exact ⟨hisoM, inferInstanceAs (Nontrivial ℚ)⟩

end FGModuleCatWitness

end CategoryTheory
