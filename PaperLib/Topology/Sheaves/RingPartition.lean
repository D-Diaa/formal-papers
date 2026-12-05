module

public import PaperLib.Topology.Sheaves.FineSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity

/-!
# Ring-Sheaf Partitions of Unity and Zero-Extended Scalar-Weighted Morphisms

Commutative-ring-sheaf partitions of unity (`HasPartitionsOfUnity`, `HasCountablePartitionsOfUnity`,
`HasFinitePartitionsOfUnity`), functoriality along ring-sheaf morphisms, fineness of module sheaves,
continuous commutative-ring sheaves `C⁰_X(-, T)` on paracompact normal and normal spaces (without
Hausdorffness), zero-extended scalar-weighted morphisms (`SheafOfModules.extendByZeroSMul`), the
sharp isomorphism locus theorem on unit loci, and the Whitney monomorphism criterion without
local-ring hypotheses. Reuses `TauCeti`'s canonical `TopCat.locallyConstantSheaf` on `ℝ`.

## Main declarations

- `TopCat.Sheaf.toRingSheaf`, `toRingSheafMap`, `resRing`: forget commutativity and restrict global
  sections for module actions.
- `TopCat.Sheaf.HasSubordinateRingPartition`, `HasPartitionsOfUnity`,
  `HasCountablePartitionsOfUnity`, `HasFinitePartitionsOfUnity` (`_iff`, `of_hom`, `of_iso`,
  `_congr`).
- `SheafOfModules.isFine_toSheaf_of_hasPartitionsOfUnity`: fineness of module sheaves.
- `TopCat.continuousCommRingPresheaf`, `continuousCommRingSheaf`, `continuousCommRingSheafMap`,
  `toContinuousCommRingGlobalSection`, `continuousRealCommRingSheafIso`,
  `continuousRealToContinuousCommRingSheaf`: continuous ring sheaves and partition instances.
- `SheafOfModules.overApp`, `existsUnique_extendByZeroSMul_section`, `extendByZeroSMul`,
  `extendByZeroSMul_unique`: zero-extended scalar-weighted morphisms.
- `SheafOfModules.isIso_over_extendByZeroSMul_of_isUnit`, `isIso_over_extendByZeroSMul_of_isIso`:
  sharp isomorphism locus theorem.
- `SheafOfModules.eq_zero_of_forall_extendByZeroSMul_eq_zero`, `mono_piLift_extendByZeroSMul`,
  `mono_piLift_extendByZeroSMul_of_mono`: Whitney monomorphism criterion.
- `TopCat.hasPartitionsOfUnity_continuousRealCommRingSheaf_real`,
  `TopCat.not_hasFinitePartitionsOfUnity_locallyConstant_real_int`: witnesses on `ℝ`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
universe u v w

/-! ### Ring-sheaf partitions of unity -/
namespace TopCat.Sheaf
section RingPartition
variable {X : TopCat.{u}}

/-- Forget commutativity to view a sheaf of commutative rings `R` as a sheaf of rings. -/
noncomputable abbrev toRingSheaf (R : X.Sheaf CommRingCat.{u}) : X.Sheaf RingCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat.{u} RingCat.{u})).obj R

/-- Induced morphism of sheaves of rings along `φ : R ⟶ S`. -/
noncomputable abbrev toRingSheafMap {R S : X.Sheaf CommRingCat.{u}} (φ : R ⟶ S) :
    R.toRingSheaf ⟶ S.toRingSheaf :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat.{u} RingCat.{u})).map φ

variable (R : X.Sheaf CommRingCat.{u})
/-- Restrict a global section `r ∈ R(⊤)` to `W`, typed in `R.toRingSheaf(W)` for module actions. -/
noncomputable def resRing (W : Opens X) (r : R.obj.obj (op ⊤)) : R.toRingSheaf.obj.obj (op W) :=
  R.obj.map (homOfLE (le_top : W ≤ ⊤)).op r

theorem resRing_def (W : Opens X) (r : R.obj.obj (op ⊤)) :
    (R.resRing W r : R.obj.obj (op W)) = R.obj.map (homOfLE (le_top : W ≤ ⊤)).op r := rfl

private theorem map_res_top {O V : Opens X} (hOV : O ≤ V) (r : R.obj.obj (op ⊤)) :
    R.obj.map (homOfLE hOV).op (R.obj.map (homOfLE (le_top : V ≤ ⊤)).op r) =
      R.obj.map (homOfLE (le_top : O ≤ ⊤)).op r := by
  have heq : (homOfLE (le_top : O ≤ ⊤) : O ⟶ ⊤) = homOfLE hOV ≫ homOfLE le_top :=
    Subsingleton.elim _ _
  rw [heq, op_comp, R.obj.map_comp, ConcreteCategory.comp_apply]

@[simp] theorem map_resRing {O V : Opens X} (hOV : O ≤ V) (r : R.obj.obj (op ⊤)) :
    R.toRingSheaf.obj.map (homOfLE hOV).op (R.resRing V r) = R.resRing O r := R.map_res_top hOV r

private theorem res_eq_zero_of_le {O V : Opens X} (hOV : O ≤ V) {r : R.obj.obj (op ⊤)}
    (hr : R.obj.map (homOfLE (le_top : V ≤ ⊤)).op r = 0) :
    R.obj.map (homOfLE (le_top : O ≤ ⊤)).op r = 0 := by
  rw [← R.map_res_top hOV r, hr]; exact map_zero (ConcreteCategory.hom (R.obj.map (homOfLE hOV).op))

theorem resRing_eq_zero_of_le {O V : Opens X} (hOV : O ≤ V) {r : R.obj.obj (op ⊤)}
    (hr : R.obj.map (homOfLE (le_top : V ≤ ⊤)).op r = 0) : R.resRing O r = 0 :=
  R.res_eq_zero_of_le hOV hr

private theorem sum_res_eq_one_of_le {ι : Type v} {O V : Opens X} (hOV : O ≤ V) {A₀ : Finset ι}
    {ρ : ι → R.obj.obj (op ⊤)}
    (hsum : ∑ i ∈ A₀, R.obj.map (homOfLE (le_top : V ≤ ⊤)).op (ρ i) = 1) :
    ∑ i ∈ A₀, R.obj.map (homOfLE (le_top : O ≤ ⊤)).op (ρ i) = 1 := by
  rw [Finset.sum_congr rfl fun i _ ↦ (R.map_res_top hOV (ρ i)).symm,
    ← map_sum (ConcreteCategory.hom (R.obj.map (homOfLE hOV).op)), hsum, map_one]

/-- A sheaf of commutative rings `R` admits a partition of unity subordinate to `U : ι → Opens X`
if there exist global sections `ρ : ι → R(⊤)` vanishing outside closed subsets `K i ⊆ U i` that
are locally finitely supported and locally sum to `1`. -/
def HasSubordinateRingPartition {ι : Type v} (U : ι → Opens X) : Prop :=
  ∃ ρ : ι → R.obj.obj (op ⊤),
    (∀ i : ι, ∃ K : Closeds X, (K : Set X) ⊆ (U i : Set X) ∧
      R.obj.map (homOfLE (le_top : K.compl ≤ ⊤)).op (ρ i) = 0) ∧
    (∀ x : X, ∃ (V : Opens X), x ∈ V ∧ ∃ A₀ : Finset ι,
      (∀ i, i ∉ A₀ → R.obj.map (homOfLE (le_top : V ≤ ⊤)).op (ρ i) = 0) ∧
      ∑ i ∈ A₀, R.obj.map (homOfLE (le_top : V ≤ ⊤)).op (ρ i) = 1)

theorem hasSubordinateRingPartition_def {ι : Type v} (U : ι → Opens X) :
    R.HasSubordinateRingPartition U = (∃ ρ : ι → R.obj.obj (op ⊤),
      (∀ i : ι, ∃ K : Closeds X, (K : Set X) ⊆ (U i : Set X) ∧
        R.obj.map (homOfLE (le_top : K.compl ≤ ⊤)).op (ρ i) = 0) ∧
      (∀ x : X, ∃ (V : Opens X), x ∈ V ∧ ∃ A₀ : Finset ι,
        (∀ i, i ∉ A₀ → R.obj.map (homOfLE (le_top : V ≤ ⊤)).op (ρ i) = 0) ∧
        ∑ i ∈ A₀, R.obj.map (homOfLE (le_top : V ≤ ⊤)).op (ρ i) = 1)) := rfl

/-- `R` *has partitions of unity* if every `Type u`-indexed open cover has one. -/
class HasPartitionsOfUnity : Prop where
  /-- Existence of a subordinate ring partition for every `Type u`-indexed open cover. -/
  hasSubordinateRingPartition :
    ∀ {ι : Type u} (U : ι → Opens X), iSup U = ⊤ → R.HasSubordinateRingPartition U

@[grind =] theorem hasPartitionsOfUnity_iff :
    R.HasPartitionsOfUnity ↔
      ∀ {ι : Type u} (U : ι → Opens X), iSup U = ⊤ → R.HasSubordinateRingPartition U :=
  ⟨fun h ↦ h.hasSubordinateRingPartition, fun h ↦ ⟨h⟩⟩

/-- `R` *has countable partitions of unity* if every `ℕ`-indexed open cover has one. -/
class HasCountablePartitionsOfUnity : Prop where
  /-- Existence of a subordinate ring partition for every countable open cover. -/
  hasSubordinateRingPartition :
    ∀ (U : ℕ → Opens X), iSup U = ⊤ → R.HasSubordinateRingPartition U

@[grind =] theorem hasCountablePartitionsOfUnity_iff :
    R.HasCountablePartitionsOfUnity ↔
      ∀ (U : ℕ → Opens X), iSup U = ⊤ → R.HasSubordinateRingPartition U :=
  ⟨fun h ↦ h.hasSubordinateRingPartition, fun h ↦ ⟨h⟩⟩

/-- `R` *has finite partitions of unity* if every finite open cover has a subordinate partition. -/
class HasFinitePartitionsOfUnity : Prop where
  /-- Existence of a subordinate ring partition for every finite open cover. -/
  hasSubordinateRingPartition :
    ∀ {n : ℕ} (U : Fin n → Opens X), iSup U = ⊤ → R.HasSubordinateRingPartition U

@[grind =] theorem hasFinitePartitionsOfUnity_iff :
    R.HasFinitePartitionsOfUnity ↔
      ∀ {n : ℕ} (U : Fin n → Opens X), iSup U = ⊤ → R.HasSubordinateRingPartition U :=
  ⟨fun h ↦ h.hasSubordinateRingPartition, fun h ↦ ⟨h⟩⟩

variable {R}

/-- Local finiteness and sum-to-one equations in a subordinate ring partition persist on `O ≤ V`. -/
theorem HasSubordinateRingPartition.exists_forall_le {ι : Type v} {U : ι → Opens X}
    (h : R.HasSubordinateRingPartition U) :
    ∃ ρ : ι → R.obj.obj (op ⊤),
      (∀ i : ι, ∃ K : Closeds X, (K : Set X) ⊆ (U i : Set X) ∧
        R.obj.map (homOfLE (le_top : K.compl ≤ ⊤)).op (ρ i) = 0) ∧
      (∀ x : X, ∃ (V : Opens X), x ∈ V ∧ ∃ A₀ : Finset ι, ∀ ⦃O : Opens X⦄, O ≤ V →
        (∀ i, i ∉ A₀ → R.obj.map (homOfLE (le_top : O ≤ ⊤)).op (ρ i) = 0) ∧
        ∑ i ∈ A₀, R.obj.map (homOfLE (le_top : O ≤ ⊤)).op (ρ i) = 1) :=
  let ⟨ρ, hsupp, hsum⟩ := h
  ⟨ρ, hsupp, fun x ↦ let ⟨V, hxV, A₀, hz, h1⟩ := hsum x
    ⟨V, hxV, A₀, fun _ hOV ↦ ⟨fun i hi ↦ R.res_eq_zero_of_le hOV (hz i hi),
      R.sum_res_eq_one_of_le hOV h1⟩⟩⟩

/-- Enlarging the open family preserves `HasSubordinateRingPartition`. -/
theorem HasSubordinateRingPartition.mono {ι : Type v} {U V : ι → Opens X}
    (hUV : ∀ i, U i ≤ V i) (h : R.HasSubordinateRingPartition U) :
    R.HasSubordinateRingPartition V :=
  let ⟨ρ, hsupp, hsum⟩ := h
  ⟨ρ, fun i ↦ let ⟨K, hKU, hK0⟩ := hsupp i; ⟨K, hKU.trans (hUV i), hK0⟩, hsum⟩

/-- Reindexing a subordinate ring partition along an equivalence of index types. -/
theorem HasSubordinateRingPartition.reindex {ι : Type v} {κ : Type w} {U : ι → Opens X}
    (e : κ ≃ ι) (h : R.HasSubordinateRingPartition U) : R.HasSubordinateRingPartition (U ∘ e) := by
  obtain ⟨ρ, hsupp, hsum⟩ := h
  refine ⟨fun k ↦ ρ (e k), fun k ↦ hsupp (e k), fun x ↦ ?_⟩
  obtain ⟨V, hxV, A₀, hz, h1⟩ := hsum x
  refine ⟨V, hxV, A₀.map e.symm.toEmbedding, fun k hk ↦ hz (e k) fun hm ↦
    hk (Finset.mem_map.mpr ⟨e k, hm, e.symm_apply_apply k⟩), ?_⟩
  rw [Finset.sum_map]; simpa [Equiv.toEmbedding_apply, e.apply_symm_apply] using h1

/-- Subordinate ring partitions push forward along any morphism `φ : R ⟶ S`. -/
theorem HasSubordinateRingPartition.of_hom {S : X.Sheaf CommRingCat.{u}} {ι : Type v}
    {U : ι → Opens X} (φ : R ⟶ S) (h : R.HasSubordinateRingPartition U) :
    S.HasSubordinateRingPartition U := by
  obtain ⟨ρ, hsupp, hsum⟩ := h
  have hnat (W : Opens X) (r : R.obj.obj (op ⊤)) :
      S.obj.map (homOfLE (le_top : W ≤ ⊤)).op (φ.hom.app (op ⊤) r) =
        φ.hom.app (op W) (R.obj.map (homOfLE (le_top : W ≤ ⊤)).op r) :=
    (ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE (le_top : W ≤ ⊤)).op) r).symm
  refine ⟨fun i ↦ φ.hom.app (op ⊤) (ρ i), fun i ↦
    let ⟨K, hKU, hK0⟩ := hsupp i; ⟨K, hKU, by rw [hnat K.compl, hK0]; exact map_zero _⟩,
    fun x ↦ ?_⟩
  obtain ⟨V, hxV, A₀, hz, h1⟩ := hsum x
  refine ⟨V, hxV, A₀, fun i hi ↦ by rw [hnat V, hz i hi]; exact map_zero _, ?_⟩
  rw [Finset.sum_congr rfl (fun i _ ↦ hnat V (ρ i)),
    ← map_sum (ConcreteCategory.hom (φ.hom.app (op V))), h1, map_one]

/-- Arbitrary partitions of unity imply countable partitions of unity. -/
instance (priority := 100) HasPartitionsOfUnity.toHasCountablePartitionsOfUnity
    (R : X.Sheaf CommRingCat.{u}) [hR : R.HasPartitionsOfUnity] :
    R.HasCountablePartitionsOfUnity where
  hasSubordinateRingPartition U hcov :=
    (hR.hasSubordinateRingPartition (U ∘ ULift.down) (top_unique fun x _ ↦ by
      obtain ⟨n, hxn⟩ := Opens.mem_iSup.mp (by rw [hcov]; exact True.intro : x ∈ iSup U)
      exact Opens.mem_iSup.mpr ⟨ULift.up n, hxn⟩)).reindex Equiv.ulift.symm

/-- Countable partitions of unity imply finite partitions of unity (including `n = 0`). -/
instance (priority := 100) HasCountablePartitionsOfUnity.toHasFinitePartitionsOfUnity
    (R : X.Sheaf CommRingCat.{u}) [hR : R.HasCountablePartitionsOfUnity] :
    R.HasFinitePartitionsOfUnity where
  hasSubordinateRingPartition {n} U hcov := by
    classical
    let U' : ℕ → Opens X := fun k ↦ if hk : k < n then U ⟨k, hk⟩ else ⊥
    have hcov' : iSup U' = ⊤ := top_unique fun x _ ↦ by
      obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (by rw [hcov]; exact True.intro : x ∈ iSup U)
      exact Opens.mem_iSup.mpr ⟨i.1, by simpa [U', i.isLt] using hxi⟩
    obtain ⟨ρ', hsupp', hsum'⟩ := hR.hasSubordinateRingPartition U' hcov'
    refine ⟨fun i ↦ ρ' i.1, fun i ↦
      let ⟨K, hKU, hK0⟩ := hsupp' i.1; ⟨K, by simpa [U', i.isLt] using hKU, hK0⟩, fun x ↦ ?_⟩
    obtain ⟨V, hxV, A₀', hz', h1'⟩ := hsum' x
    let A₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 ∈ A₀'
    refine ⟨V, hxV, A₀, fun i hi ↦ hz' i.1 fun hm ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩), ?_⟩
    have hsum_eq : ∑ i ∈ A₀, R.obj.map (homOfLE (le_top : V ≤ ⊤)).op (ρ' i.1) =
        ∑ k ∈ A₀'.filter (· < n), R.obj.map (homOfLE (le_top : V ≤ ⊤)).op (ρ' k) :=
      Finset.sum_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq, ← h1']
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hkA hkn ↦ ?_
    obtain ⟨K, hKU, hK0⟩ := hsupp' k
    have hk : ¬ k < n := fun hlt ↦ hkn (Finset.mem_filter.mpr ⟨hkA, hlt⟩)
    have hKe : K = ⊥ := by simpa [U', hk] using hKU
    exact R.res_eq_zero_of_le (fun _ _ hxK ↦ by subst hKe; exact hxK) hK0

variable {S : X.Sheaf CommRingCat.{u}}

/-- `HasPartitionsOfUnity` pushes forward along any morphism `φ : R ⟶ S`. -/
theorem HasPartitionsOfUnity.of_hom [hR : R.HasPartitionsOfUnity] (φ : R ⟶ S) :
    S.HasPartitionsOfUnity := ⟨fun U hcov ↦ (hR.hasSubordinateRingPartition U hcov).of_hom φ⟩

/-- `HasCountablePartitionsOfUnity` pushes forward along any morphism `φ : R ⟶ S`. -/
theorem HasCountablePartitionsOfUnity.of_hom [hR : R.HasCountablePartitionsOfUnity] (φ : R ⟶ S) :
    S.HasCountablePartitionsOfUnity :=
  ⟨fun U hcov ↦ (hR.hasSubordinateRingPartition U hcov).of_hom φ⟩

/-- `HasFinitePartitionsOfUnity` pushes forward along any morphism `φ : R ⟶ S`. -/
theorem HasFinitePartitionsOfUnity.of_hom [hR : R.HasFinitePartitionsOfUnity] (φ : R ⟶ S) :
    S.HasFinitePartitionsOfUnity := ⟨fun U hcov ↦ (hR.hasSubordinateRingPartition U hcov).of_hom φ⟩

/-- `HasPartitionsOfUnity` transfers across isomorphisms `R ≅ S`. -/
theorem HasPartitionsOfUnity.of_iso [R.HasPartitionsOfUnity] (e : R ≅ S) :
    S.HasPartitionsOfUnity := .of_hom e.hom

/-- `HasCountablePartitionsOfUnity` transfers across isomorphisms `R ≅ S`. -/
theorem HasCountablePartitionsOfUnity.of_iso [R.HasCountablePartitionsOfUnity] (e : R ≅ S) :
    S.HasCountablePartitionsOfUnity := .of_hom e.hom

/-- `HasFinitePartitionsOfUnity` transfers across isomorphisms `R ≅ S`. -/
theorem HasFinitePartitionsOfUnity.of_iso [R.HasFinitePartitionsOfUnity] (e : R ≅ S) :
    S.HasFinitePartitionsOfUnity := .of_hom e.hom

theorem hasPartitionsOfUnity_congr (e : R ≅ S) :
    R.HasPartitionsOfUnity ↔ S.HasPartitionsOfUnity := ⟨fun _ ↦ .of_iso e, fun _ ↦ .of_iso e.symm⟩

theorem hasCountablePartitionsOfUnity_congr (e : R ≅ S) :
    R.HasCountablePartitionsOfUnity ↔ S.HasCountablePartitionsOfUnity :=
  ⟨fun _ ↦ .of_iso e, fun _ ↦ .of_iso e.symm⟩

theorem hasFinitePartitionsOfUnity_congr (e : R ≅ S) :
    R.HasFinitePartitionsOfUnity ↔ S.HasFinitePartitionsOfUnity :=
  ⟨fun _ ↦ .of_iso e, fun _ ↦ .of_iso e.symm⟩

end RingPartition
end TopCat.Sheaf

/-! ### Fineness of module sheaves over ring sheaves with partitions of unity -/
namespace SheafOfModules
section Fineness
variable {X : TopCat.{u}}

private theorem globalSectionSMulEnd_app_eq_zero_of_res {R : X.Sheaf RingCat.{u}}
    (M : SheafOfModules.{u} R) (r : R.obj.obj (op ⊤)) (U : Opens X)
    (hr : R.obj.map (homOfLE (le_top : U ≤ ⊤)).op r = 0) :
    (globalSectionSMulEnd M r).hom.app (op U) = 0 := by
  ext (s : M.val.obj (op U))
  change R.obj.map (homOfLE (le_top : U ≤ ⊤)).op r • s = (0 : M.val.obj (op U)); rw [hr, zero_smul]

private theorem sum_globalSectionSMulEnd_app_eq_id {R : X.Sheaf RingCat.{u}}
    (M : SheafOfModules.{u} R) {α : Type u} (A₀ : Finset α) (r : α → R.obj.obj (op ⊤))
    (U : Opens X) (hsum : ∑ a ∈ A₀, R.obj.map (homOfLE (le_top : U ≤ ⊤)).op (r a) = 1) :
    ∑ a ∈ A₀, (globalSectionSMulEnd M (r a)).hom.app (op U) =
      𝟙 (((SheafOfModules.toSheaf R).obj M).obj.obj (op U)) := by
  classical
  ext (s : M.val.obj (op U))
  let e := fun a ↦ (globalSectionSMulEnd M (r a)).hom.app (op U)
  have heval : ∀ B : Finset α, (∑ a ∈ B, e a) s = ∑ a ∈ B, (e a s : M.val.obj (op U)) := fun B ↦ by
    induction B using Finset.induction_on with
    | empty => rfl
    | insert b B hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb]; exact congrArg ((e b s) + ·) ih
  have hsmul : (∑ a ∈ A₀, (e a s : M.val.obj (op U))) =
      (∑ a ∈ A₀, R.obj.map (homOfLE (le_top : U ≤ ⊤)).op (r a)) • s := by rw [Finset.sum_smul]; rfl
  change (∑ a ∈ A₀, e a) s = s; rw [heval, hsmul, hsum, one_smul]

/-- Over any sheaf of commutative rings `R` with partitions of unity, the underlying abelian sheaf
of every sheaf of `R`-modules is fine. -/
theorem isFine_toSheaf_of_hasPartitionsOfUnity {R : X.Sheaf CommRingCat.{u}}
    [hR : R.HasPartitionsOfUnity] (M : SheafOfModules.{u} R.toRingSheaf) :
    TopCat.Sheaf.IsFine ((SheafOfModules.toSheaf _).obj M) := by
  refine ⟨fun {α} U hcov _hlf ↦ ?_⟩
  obtain ⟨ρ, hsupp, hsum⟩ := (hR.hasSubordinateRingPartition U hcov).exists_forall_le
  let F : X.Sheaf AddCommGrpCat.{u} := (SheafOfModules.toSheaf _).obj M
  refine ⟨fun a ↦ globalSectionSMulEnd M (ρ a), fun a ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨K, hKU, hK0⟩ := hsupp a
    refine ⟨K, hKU, fun W s x ⟨hxW, hg⟩ ↦ ?_⟩
    by_contra hxK; let O : Opens X := W ⊓ K.compl
    have hres : F.presheaf.map (homOfLE (inf_le_left : O ≤ W)).op
        ((globalSectionSMulEnd M (ρ a)).hom.app (op W) s) = 0 := by
      rw [← ConcreteCategory.comp_apply,
        ← (globalSectionSMulEnd M (ρ a)).hom.naturality (homOfLE (inf_le_left : O ≤ W)).op,
        ConcreteCategory.comp_apply, globalSectionSMulEnd_app_eq_zero_of_res M (ρ a) O
          (R.res_eq_zero_of_le (inf_le_right : O ≤ K.compl) hK0), AddCommGrpCat.zero_apply]
    exact hg <| by
      rw [← F.presheaf.germ_res_apply (homOfLE (inf_le_left : O ≤ W)) x ⟨hxW, hxK⟩, hres, map_zero]
  · obtain ⟨V, hxV, A₀, hV⟩ := hsum x
    exact ⟨V, hxV, A₀, fun O hOV ↦
      ⟨fun a ha ↦ globalSectionSMulEnd_app_eq_zero_of_res M (ρ a) O ((hV hOV).1 a ha),
        sum_globalSectionSMulEnd_app_eq_id M A₀ ρ O (hV hOV).2⟩⟩

end Fineness
end SheafOfModules

/-! ### Continuous commutative-ring sheaves and partition-of-unity instances -/
namespace TopCat
section ContinuousCommRingSheaf
variable (X : TopCat.{u}) (T : Type) [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]

/-- The presheaf of commutative rings `U ↦ C(U, T)` of continuous `T`-valued functions on `X`. -/
def continuousCommRingPresheaf : X.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of C(U.unop, T)
  map i := CommRingCat.ofHom
    { toFun f := f.comp ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩
      map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp] theorem continuousCommRingPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (continuousCommRingPresheaf X T).obj U = CommRingCat.of C(U.unop, T) := rfl

theorem continuousCommRingPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (f : C(U.unop, T)) :
    (continuousCommRingPresheaf X T).map i f =
      f.comp ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩ := rfl

/-- Continuous `T`-valued functions satisfy the sheaf condition on every topological space `X`. -/
theorem isSheaf_continuousCommRingPresheaf : (continuousCommRingPresheaf X T).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget CommRingCat.{u})]
  let e : continuousCommRingPresheaf X T ⋙ CategoryTheory.forget CommRingCat.{u} ≅
      (TopCat.subsheafToTypes (TopCat.continuousLocal X T)).presheaf :=
    NatIso.ofComponents (fun U ↦ Equiv.toIso
      { toFun := fun (f : C(U.unop, T)) ↦ (⟨f, f.continuous⟩ :
          (TopCat.subsheafToTypes (TopCat.continuousLocal X T)).presheaf.obj U)
        invFun := fun g ↦ (⟨g.1, g.2⟩ : C(U.unop, T))
        left_inv _ := rfl, right_inv _ := rfl }) (fun _ ↦ rfl)
  exact TopCat.Presheaf.isSheaf_of_iso e.symm (TopCat.subsheafToTypes _).property

/-- The sheaf of commutative rings `C⁰_X(-, T)` of continuous `T`-valued functions on `X`. -/
def continuousCommRingSheaf : X.Sheaf CommRingCat.{u} :=
  ⟨continuousCommRingPresheaf X T, isSheaf_continuousCommRingPresheaf X T⟩

theorem continuousCommRingSheaf_def :
    continuousCommRingSheaf X T =
      ⟨continuousCommRingPresheaf X T, isSheaf_continuousCommRingPresheaf X T⟩ := rfl

@[simp] theorem continuousCommRingSheaf_presheaf :
    (continuousCommRingSheaf X T).presheaf = continuousCommRingPresheaf X T := rfl
end ContinuousCommRingSheaf

section ContinuousCommRingSheafMaps
variable (X : TopCat.{u})

section Map
variable {T₁ T₂ : Type} [CommRing T₁] [TopologicalSpace T₁] [IsTopologicalRing T₁]
  [CommRing T₂] [TopologicalSpace T₂] [IsTopologicalRing T₂]

/-- Pushforward of continuous function sheaves along a continuous ring homomorphism `T₁ →+* T₂`. -/
def continuousCommRingSheafMap (f : T₁ →+* T₂) (hf : Continuous f) :
    continuousCommRingSheaf X T₁ ⟶ continuousCommRingSheaf X T₂ :=
  ObjectProperty.homMk
    { app U := CommRingCat.ofHom
        { toFun g := ContinuousMap.comp ⟨f, hf⟩ g
          map_one' := ContinuousMap.ext fun _ ↦ map_one f
          map_mul' _ _ := ContinuousMap.ext fun _ ↦ map_mul f _ _
          map_zero' := ContinuousMap.ext fun _ ↦ map_zero f
          map_add' _ _ := ContinuousMap.ext fun _ ↦ map_add f _ _ }
      naturality {_ _} _ := by ext; rfl }

/-- Evaluation of `continuousCommRingSheafMap` on sections. -/
theorem continuousCommRingSheafMap_hom_app_apply (f : T₁ →+* T₂) (hf : Continuous f)
    (U : Opens X) (g : C(U, T₁)) :
    (continuousCommRingSheafMap X f hf).hom.app (op U) g =
      ContinuousMap.comp (⟨f, hf⟩ : C(T₁, T₂)) g := rfl
end Map

/-- Canonical isomorphism `continuousCommRingSheaf X ℝ ≅ continuousRealCommRingSheaf X`. -/
def continuousRealCommRingSheafIso :
    continuousCommRingSheaf X ℝ ≅ continuousRealCommRingSheaf X :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

/-- Evaluation of `(continuousRealCommRingSheafIso X).hom` on sections. -/
theorem continuousRealCommRingSheafIso_hom_app_apply (U : Opens X) (g : C(U, ℝ)) :
    ((continuousRealCommRingSheafIso X).hom.hom.app (op U) g : C(U, ℝ)) = g := rfl

/-- Evaluation of `(continuousRealCommRingSheafIso X).inv` on sections. -/
theorem continuousRealCommRingSheafIso_inv_app_apply (U : Opens X) (g : C(U, ℝ)) :
    ((continuousRealCommRingSheafIso X).inv.hom.app (op U) g : C(U, ℝ)) = g := rfl

private theorem hasSubordinateRingPartition_continuousReal_of_partitionOfUnity {ι : Type v}
    (U : ι → Opens X) (ρ : PartitionOfUnity ι X Set.univ)
    (hsub : ρ.IsSubordinate fun i ↦ (U i : Set X)) :
    (continuousRealCommRingSheaf X).HasSubordinateRingPartition U := by
  refine ⟨fun i ↦ ((ρ i).comp ⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens X), ℝ)),
    fun i ↦ ⟨⟨tsupport (ρ i), isClosed_tsupport (ρ i)⟩, hsub i, ContinuousMap.ext fun y ↦
      image_eq_zero_of_notMem_tsupport (f := ρ i) y.2⟩, fun x ↦ ?_⟩
  obtain ⟨A₀, hnhds⟩ := ρ.exists_finset_nhds x
  obtain ⟨V_set, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hnhds
  let V : Opens X := ⟨V_set, hV_open⟩
  refine ⟨V, hxV, A₀, fun i hi ↦ ContinuousMap.ext fun y ↦ by
    by_contra hne; exact hi ((hV_sub y.2).2 (Function.mem_support.mpr hne)),
    ContinuousMap.ext fun y ↦ by
      change (∑ i ∈ A₀, ((ρ i).comp ⟨Subtype.val, continuous_subtype_val⟩ : C(V, ℝ))) y = 1
      rw [ContinuousMap.coe_sum, Finset.sum_apply]; exact (hV_sub y.2).1⟩

/-- On a paracompact normal space `X` (not necessarily Hausdorff), `C⁰_X(-, ℝ)` has partitions. -/
instance hasPartitionsOfUnity_continuousRealCommRingSheaf [ParacompactSpace X] [NormalSpace X] :
    (continuousRealCommRingSheaf X).HasPartitionsOfUnity where
  hasSubordinateRingPartition U hcov :=
    let ⟨ρ, hsub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
      (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen)
      (show (⋃ i, (U i : Set X)) = Set.univ by rw [← Opens.coe_iSup, hcov, Opens.coe_top]).superset
    hasSubordinateRingPartition_continuousReal_of_partitionOfUnity X U ρ hsub

/-- On a normal space `X` (no paracompactness/Hausdorffness), `C⁰_X(-, ℝ)` has finite partitions. -/
instance hasFinitePartitionsOfUnity_continuousRealCommRingSheaf [NormalSpace X] :
    (continuousRealCommRingSheaf X).HasFinitePartitionsOfUnity where
  hasSubordinateRingPartition U hcov :=
    let ⟨ρ, hsub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
      (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) (locallyFinite_of_finite _)
      (show (⋃ i, (U i : Set X)) = Set.univ by rw [← Opens.coe_iSup, hcov, Opens.coe_top]).superset
    hasSubordinateRingPartition_continuousReal_of_partitionOfUnity X U ρ hsub

section ImplicitTarget
variable {T : Type} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]

/-- Convert a global continuous map `f : C(X, T)` into a global section over `⊤ : Opens X`. -/
def toContinuousCommRingGlobalSection (f : C(X, T)) :
    (continuousCommRingSheaf X T).obj.obj (op ⊤) :=
  (f.comp ⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens X), T))

theorem toContinuousCommRingGlobalSection_def (f : C(X, T)) :
    toContinuousCommRingGlobalSection X f =
      (f.comp ⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens X), T)) := rfl

/-- Canonical morphism `C⁰_X(-, ℝ) ⟶ C⁰_X(-, T)` along a continuous ring hom `f : ℝ →+* T`. -/
def continuousRealToContinuousCommRingSheaf (f : ℝ →+* T) (hf : Continuous f) :
    continuousRealCommRingSheaf X ⟶ continuousCommRingSheaf X T :=
  (continuousRealCommRingSheafIso X).inv ≫ continuousCommRingSheafMap X f hf

/-- On paracompact normal `X`, `C⁰_X(-, T)` has partitions of unity via a continuous `ℝ →+* T`. -/
theorem hasPartitionsOfUnity_continuousCommRingSheaf [ParacompactSpace X] [NormalSpace X]
    (f : ℝ →+* T) (hf : Continuous f) : (continuousCommRingSheaf X T).HasPartitionsOfUnity :=
  TopCat.Sheaf.HasPartitionsOfUnity.of_hom (continuousRealToContinuousCommRingSheaf X f hf)

/-- On normal `X`, `C⁰_X(-, T)` has finite partitions of unity via a continuous `ℝ →+* T`. -/
theorem hasFinitePartitionsOfUnity_continuousCommRingSheaf [NormalSpace X]
    (f : ℝ →+* T) (hf : Continuous f) : (continuousCommRingSheaf X T).HasFinitePartitionsOfUnity :=
  TopCat.Sheaf.HasFinitePartitionsOfUnity.of_hom (continuousRealToContinuousCommRingSheaf X f hf)
end ImplicitTarget
end ContinuousCommRingSheafMaps
end TopCat

/-! ### Zero-extended scalar-weighted morphisms and Whitney monomorphism criterion -/
namespace SheafOfModules
section OverApp
variable {X : TopCat.{u}} {R : X.Sheaf CommRingCat.{u}} {M N : SheafOfModules.{u} R.toRingSheaf}

private theorem toRingSheaf_mul_comm (W : Opens X) (a b : R.toRingSheaf.obj.obj (op W)) :
    a * b = b * a := @mul_comm (R.obj.obj (op W)) _ a b

private theorem module_map_comp_eq {U₁ U₂ U₃ V₁ : Opens X}
    (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃) (h₃ : U₁ ≤ V₁) (h₄ : V₁ ≤ U₃) (s : M.val.obj (op U₃)) :
    (M.val.map (homOfLE h₁).op (M.val.map (homOfLE h₂).op s) : M.val.obj (op U₁)) =
      M.val.map (homOfLE h₃).op (M.val.map (homOfLE h₄).op s) := by
  have heq : homOfLE h₁ ≫ homOfLE h₂ = homOfLE h₃ ≫ homOfLE h₄ := Subsingleton.elim _ _
  have hL : (M.val.map (homOfLE h₁).op (M.val.map (homOfLE h₂).op s) : M.val.obj (op U₁)) =
      M.val.map (homOfLE h₁ ≫ homOfLE h₂).op s := by rw [op_comp, PresheafOfModules.map_comp_apply]
  have hR : (M.val.map (homOfLE h₃).op (M.val.map (homOfLE h₄).op s) : M.val.obj (op U₁)) =
      M.val.map (homOfLE h₃ ≫ homOfLE h₄).op s := by rw [op_comp, PresheafOfModules.map_comp_apply]
  rw [hL, hR, heq]

/-- Evaluate a morphism `f : M.over U ⟶ N.over U` on an open `W ≤ U` as an `R(W)`-module morphism
`M.val.obj (op W) ⟶ N.val.obj (op W)`. -/
noncomputable def overApp {U : Opens X} (f : M.over U ⟶ N.over U) {W : Opens X} (hWU : W ≤ U) :
    M.val.obj (op W) ⟶ N.val.obj (op W) :=
  (ModuleCat.restrictScalarsId'App (f := RingCat.Hom.hom (𝟙 (R.toRingSheaf.obj.obj (op W))))
      rfl (M.val.obj (op W))).inv ≫ f.val.app (op (Over.mk (homOfLE hWU))) ≫
    (ModuleCat.restrictScalarsId'App (f := RingCat.Hom.hom (𝟙 (R.toRingSheaf.obj.obj (op W))))
      rfl (N.val.obj (op W))).hom

/-- Evaluation of `overApp` equals the underlying morphism component. -/
theorem overApp_apply {U : Opens X} (f : M.over U ⟶ N.over U) {W : Opens X} (hWU : W ≤ U)
    (s : M.val.obj (op W)) : overApp f hWU s = f.val.app (op (Over.mk (homOfLE hWU))) s := rfl

/-- Evaluating the restricted morphism `g.over U` via `overApp` recovers `g.val.app`. -/
@[simp] theorem overApp_over (g : M ⟶ N) {U W : Opens X} (hWU : W ≤ U) (s : M.val.obj (op W)) :
    overApp (g.over U) hWU s = g.val.app (op W) s := rfl

/-- Naturality of `overApp` along open inclusions `V ≤ W ≤ U`. -/
theorem overApp_naturality {U V W : Opens X} (f : M.over U ⟶ N.over U)
    (hVW : V ≤ W) (hWU : W ≤ U) (s : M.val.obj (op W)) :
    overApp f (hVW.trans hWU) (M.val.map (homOfLE hVW).op s) =
      N.val.map (homOfLE hVW).op (overApp f hWU s) :=
  ConcreteCategory.congr_hom (f.val.naturality (Over.homMk (homOfLE hVW) (Subsingleton.elim _ _) :
      Over.mk (homOfLE (hVW.trans hWU)) ⟶ Over.mk (homOfLE hWU)).op) s

/-- A monomorphism `f : M.over U ⟶ N.over U` is sectionwise injective on every `W ≤ U`. -/
theorem injective_overApp_of_mono {U : Opens X} (f : M.over U ⟶ N.over U) [Mono f]
    {W : Opens X} (hWU : W ≤ U) : Function.Injective (overApp f hWU) :=
  have : Mono f.val := (SheafOfModules.forget _).map_mono f
  PresheafOfModules.injective_of_mono f.val (op (Over.mk (homOfLE hWU)))

/-- An isomorphism `f : M.over U ⟶ N.over U` is sectionwise bijective on every `W ≤ U`. -/
theorem bijective_overApp_of_isIso {U : Opens X} (f : M.over U ⟶ N.over U) [IsIso f]
    {W : Opens X} (hWU : W ≤ U) : Function.Bijective (overApp f hWU) :=
  have : IsIso f.val := (SheafOfModules.forget _).map_isIso f
  (ConcreteCategory.isIso_iff_bijective _).mp
    ((PresheafOfModules.evaluation _ (op (Over.mk (homOfLE hWU)))).map_isIso f.val)

end OverApp

section ExtendByZeroSMul
variable {X : TopCat.{u}} {R : X.Sheaf CommRingCat.{u}} {M N : SheafOfModules.{u} R.toRingSheaf}
  (U : Opens X) (K : Closeds X) (hKU : (K : Set X) ⊆ (U : Set X))
  (r : R.obj.obj (op ⊤)) (hr : R.obj.map (homOfLE (le_top : K.compl ≤ ⊤)).op r = 0)
  (f : M.over U ⟶ N.over U)

include hKU hr in
/-- Existence and uniqueness of the glued section over `W : Opens X` defining `extendByZeroSMul`. -/
theorem existsUnique_extendByZeroSMul_section (W : Opens X) (s : M.val.obj (op W)) :
    ∃! t : N.val.obj (op W),
      (N.val.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op t : N.val.obj (op (W ⊓ U))) =
        R.resRing (W ⊓ U) r •
          overApp f (inf_le_right : W ⊓ U ≤ U) (M.val.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op s)
        ∧ (N.val.map (homOfLE (inf_le_left : W ⊓ K.compl ≤ W)).op t :
            N.val.obj (op (W ⊓ K.compl))) = 0 := by
  classical
  let F : X.Sheaf AddCommGrpCat.{u} := (SheafOfModules.toSheaf _).obj N
  let cov : Bool → Opens X := fun b ↦ cond b (W ⊓ U) (W ⊓ K.compl)
  let t₁ : N.val.obj (op (W ⊓ U)) :=
    R.resRing (W ⊓ U) r • overApp f inf_le_right (M.val.map (homOfLE inf_le_left).op s)
  let sf : ∀ b, F.obj.obj (op (cov b)) := fun b ↦ match b with | true => t₁ | false => 0
  have hzero {O : Opens X} (hOK : O ≤ K.compl) (hOU : O ≤ W ⊓ U) :
      (N.val.map (homOfLE hOU).op t₁ : N.val.obj (op O)) = 0 := by
    rw [show (N.val.map (homOfLE hOU).op t₁ : N.val.obj (op O)) =
        (R.toRingSheaf.obj.map (homOfLE hOU).op (R.resRing (W ⊓ U) r)) •
          (N.val.map (homOfLE hOU).op _ : N.val.obj (op O)) from N.val.map_smul _ _ _,
      R.map_resRing hOU r, R.resRing_eq_zero_of_le hOK hr, zero_smul]
  have hcompat : TopCat.Presheaf.IsCompatible F.obj cov sf := fun b₁ b₂ ↦ by
    cases b₁ <;> cases b₂
    · exact (map_zero _).trans (map_zero _).symm
    · exact (map_zero _).trans (hzero (inf_le_left.trans inf_le_right) inf_le_right).symm
    · exact (hzero (inf_le_right.trans inf_le_right) inf_le_left).trans (map_zero _).symm
    · rfl
  obtain ⟨t, ht, hu⟩ := TopCat.Sheaf.existsUnique_gluing' F cov W
    (fun b ↦ match b with | true => homOfLE inf_le_left | false => homOfLE inf_le_left)
    (fun x hxW ↦ if hxK : x ∈ (K : Set X) then Opens.mem_iSup.mpr ⟨true, hxW, hKU hxK⟩
      else Opens.mem_iSup.mpr ⟨false, hxW, hxK⟩) sf hcompat
  exact ⟨t, ⟨ht true, ht false⟩, fun t' ⟨h1, h2⟩ ↦ hu t' fun b ↦ by cases b <;> assumption⟩

include U K hKU r hr f in
/-- Canonical global `R`-module morphism `M ⟶ N` extending `f : M.over U ⟶ N.over U` weighted by
`r ∈ R(⊤)` vanishing on `K.compl` (`K ⊆ U`). -/
noncomputable def extendByZeroSMul : M ⟶ N :=
  let eu := existsUnique_extendByZeroSMul_section U K hKU r hr f
  ⟨{ app := fun W ↦ ModuleCat.ofHom
      { toFun s := (eu W.unop s).choose
        map_add' s₁ s₂ := by
          refine ((eu W.unop (s₁ + s₂)).choose_spec.2 _ ⟨?_, ?_⟩).symm
          · let x₁ : M.val.obj (op (W.unop ⊓ U)) := M.val.map (homOfLE inf_le_left).op s₁
            let x₂ : M.val.obj (op (W.unop ⊓ U)) := M.val.map (homOfLE inf_le_left).op s₂
            let z : M.val.obj (op (W.unop ⊓ U)) := M.val.map (homOfLE inf_le_left).op (s₁ + s₂)
            have hM : z = x₁ + x₂ := map_add (M.val.map (homOfLE inf_le_left).op).hom s₁ s₂
            let rW := R.resRing (W.unop ⊓ U) r
            exact (map_add _ _ _).trans <| by
              rw [(eu W.unop s₁).choose_spec.1.1, (eu W.unop s₂).choose_spec.1.1]
              change rW • overApp f inf_le_right x₁ + rW • overApp f inf_le_right x₂ =
                rW • overApp f inf_le_right z
              rw [hM, map_add (overApp f inf_le_right).hom, smul_add]
          · rw [map_add, (eu W.unop s₁).choose_spec.1.2, (eu W.unop s₂).choose_spec.1.2, add_zero]
        map_smul' a s := by
          refine ((eu W.unop (a • s)).choose_spec.2 _ ⟨?_, ?_⟩).symm
          · dsimp only [RingHom.id_apply]
            let a' : R.toRingSheaf.obj.obj (op (W.unop ⊓ U)) :=
              R.toRingSheaf.obj.map (homOfLE (inf_le_left : W.unop ⊓ U ≤ W.unop)).op a
            let x : M.val.obj (op (W.unop ⊓ U)) := M.val.map (homOfLE inf_le_left).op s
            let z : M.val.obj (op (W.unop ⊓ U)) := M.val.map (homOfLE inf_le_left).op (a • s)
            have hM : z = a' • x := M.val.map_smul _ a s
            refine (N.val.map_smul _ a _).trans ?_
            rw [(eu W.unop s).choose_spec.1.1]
            change a' • (R.resRing (W.unop ⊓ U) r • overApp f inf_le_right x) =
              R.resRing (W.unop ⊓ U) r • overApp f inf_le_right z
            rw [hM, map_smul (overApp f inf_le_right).hom, smul_smul, smul_smul,
              toRingSheaf_mul_comm]
          · dsimp only [RingHom.id_apply]; rw [N.val.map_smul, (eu W.unop s).choose_spec.1.2,
              smul_zero] }
     naturality := fun {W V} i ↦ by
       refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
       have hVW : V.unop ≤ W.unop := i.unop.le
       have hi : i = (homOfLE hVW).op := Subsingleton.elim _ _; subst hi
       let tW : N.val.obj (op W.unop) := (eu W.unop s).choose
       let sV : M.val.obj (op V.unop) := M.val.map (homOfLE hVW).op s
       change (eu V.unop sV).choose = (N.val.map (homOfLE hVW).op tW : N.val.obj (op V.unop))
       refine ((eu V.unop sV).choose_spec.2
         (N.val.map (homOfLE hVW).op tW : N.val.obj (op V.unop)) ⟨?_, ?_⟩).symm
       · have hVU : V.unop ⊓ U ≤ W.unop ⊓ U := inf_le_inf_right U hVW
         refine (module_map_comp_eq (inf_le_left : V.unop ⊓ U ≤ V.unop) hVW hVU
           inf_le_left tW).trans <| (congrArg (fun y : N.val.obj (op (W.unop ⊓ U)) ↦
           (N.val.map (homOfLE hVU).op y : N.val.obj (op (V.unop ⊓ U))))
           (eu W.unop s).choose_spec.1.1).trans <| (N.val.map_smul _ _ _).trans ?_
         rw [R.map_resRing hVU r]
         exact congrArg (R.resRing (V.unop ⊓ U) r • ·) <|
           (overApp_naturality f hVU inf_le_right _).symm.trans <|
             congrArg (overApp f inf_le_right)
               (module_map_comp_eq hVU inf_le_left (inf_le_left : V.unop ⊓ U ≤ V.unop) hVW s)
       · have hVK : V.unop ⊓ K.compl ≤ W.unop ⊓ K.compl := inf_le_inf_right K.compl hVW
         exact (module_map_comp_eq (inf_le_left : V.unop ⊓ K.compl ≤ V.unop) hVW hVK
           inf_le_left tW).trans <| (congrArg (fun y : N.val.obj (op (W.unop ⊓ K.compl)) ↦
           (N.val.map (homOfLE hVK).op y : N.val.obj (op (V.unop ⊓ K.compl))))
           (eu W.unop s).choose_spec.1.2).trans (map_zero _) }⟩

@[simp] theorem extendByZeroSMul_val_app_of_le {W : Opens X} (hWU : W ≤ U) (s : M.val.obj (op W)) :
    (extendByZeroSMul U K hKU r hr f).val.app (op W) s = R.resRing W r • overApp f hWU s := by
  refine ((existsUnique_extendByZeroSMul_section U K hKU r hr f W s).choose_spec.2 _ ⟨?_, ?_⟩).symm
  · rw [N.val.map_smul, R.map_resRing (inf_le_left : W ⊓ U ≤ W) r,
      ← overApp_naturality f (inf_le_left : W ⊓ U ≤ W) hWU]; rfl
  · rw [N.val.map_smul, R.map_resRing (inf_le_left : W ⊓ K.compl ≤ W) r,
      R.resRing_eq_zero_of_le inf_le_right hr, zero_smul]

@[simp] theorem extendByZeroSMul_val_app_of_le_compl {W : Opens X} (hWK : W ≤ K.compl)
    (s : M.val.obj (op W)) : (extendByZeroSMul U K hKU r hr f).val.app (op W) s = 0 := by
  refine ((existsUnique_extendByZeroSMul_section U K hKU r hr f W s).choose_spec.2 0 ⟨?_, ?_⟩).symm
  · rw [map_zero, R.resRing_eq_zero_of_le (inf_le_left.trans hWK) hr, zero_smul]; rfl
  · exact map_zero _

/-- Uniqueness of `extendByZeroSMul` from its restrictions on `W ≤ U` and `W ≤ K.compl`. -/
theorem extendByZeroSMul_unique {g : M ⟶ N}
    (hgU : ∀ ⦃W : Opens X⦄ (hWU : W ≤ U) (s : M.val.obj (op W)),
      g.val.app (op W) s = R.resRing W r • overApp f hWU s)
    (hgK : ∀ ⦃W : Opens X⦄, W ≤ K.compl → ∀ (s : M.val.obj (op W)), g.val.app (op W) s = 0) :
    g = extendByZeroSMul U K hKU r hr f := by
  ext ⟨W⟩ s
  exact (existsUnique_extendByZeroSMul_section U K hKU r hr f W s).choose_spec.2 _
    ⟨(ConcreteCategory.congr_hom (g.val.naturality (homOfLE (inf_le_left : W ⊓ U ≤ W)).op)
      s).symm.trans (hgU inf_le_right _),
     (ConcreteCategory.congr_hom (g.val.naturality (homOfLE (inf_le_left : W ⊓ K.compl ≤ W)).op)
      s).symm.trans (hgK inf_le_right _)⟩

/-- **Sharp isomorphism locus theorem**: on `W ≤ U` where `f` is sectionwise bijective and `r|_W`
is a unit in `R(W)`, `(extendByZeroSMul U K hKU r hr f).over W` is an isomorphism. -/
theorem isIso_over_extendByZeroSMul_of_isUnit {W : Opens X} (hWU : W ≤ U)
    (hf : ∀ ⦃V : Opens X⦄ (hVW : V ≤ W), Function.Bijective (overApp f (hVW.trans hWU)))
    (hu : IsUnit (R.obj.map (homOfLE (le_top : W ≤ ⊤)).op r)) :
    IsIso ((extendByZeroSMul U K hKU r hr f).over W) := by
  obtain ⟨u, hu_eq⟩ := hu; let g := (extendByZeroSMul U K hKU r hr f).over W
  have hiso_app (V' : (Over W)ᵒᵖ) : IsIso (g.val.app V') := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    let V : Opens X := V'.unop.left; have hVW : V ≤ W := V'.unop.hom.le
    have hVU : V ≤ U := hVW.trans hWU
    let uV : (R.obj.obj (op V))ˣ :=
      Units.map (ConcreteCategory.hom (R.obj.map (homOfLE hVW).op)).toMonoidHom u
    let uVal : R.toRingSheaf.obj.obj (op V) := (uV : R.obj.obj (op V))
    let uInv : R.toRingSheaf.obj.obj (op V) := (↑uV⁻¹ : R.obj.obj (op V))
    have huV_eq : uVal = R.resRing V r := by
      change R.obj.map (homOfLE hVW).op (u : R.obj.obj (op W)) = _
      rw [hu_eq, R.map_res_top hVW r]; rfl
    have happ (s : M.val.obj (op V)) :
        (g.val.app V' s : N.val.obj (op V)) = uVal • overApp f hVU s := by
      change (extendByZeroSMul U K hKU r hr f).val.app (op V) s = _
      rw [extendByZeroSMul_val_app_of_le U K hKU r hr f hVU s, ← huV_eq]
    obtain ⟨hinj, hsurj⟩ := hf hVW
    refine ⟨fun s₁ s₂ hs ↦ hinj ?_, fun t ↦ ?_⟩
    · have h1 : uVal • overApp f hVU s₁ = uVal • overApp f hVU s₂ := by
        rw [← happ s₁, ← happ s₂]; exact hs
      simpa [smul_smul, show uInv * uVal = 1 from uV.inv_mul] using congrArg (uInv • ·) h1
    · let t₀ : N.val.obj (op V) := t; obtain ⟨s, hs⟩ := hsurj (uInv • t₀)
      exact ⟨s, by change (g.val.app V' s : N.val.obj (op V)) = t₀
                   rw [happ s, hs, smul_smul, show uVal * uInv = 1 from uV.mul_inv, one_smul]⟩
  let e : (M.over W).val ≅ (N.over W).val :=
    PresheafOfModules.isoMk (fun V' ↦ asIso (g.val.app V')) (fun {_ _} i ↦ g.val.naturality i)
  have : IsIso ((SheafOfModules.forget _).map g) :=
    (show (SheafOfModules.forget _).map g = e.hom from rfl) ▸ e.isIso_hom
  exact isIso_of_reflects_iso g (SheafOfModules.forget _)

/-- Sharp isomorphism locus corollary when `f : M.over U ⟶ N.over U` is an isomorphism. -/
theorem isIso_over_extendByZeroSMul_of_isIso [IsIso f] {W : Opens X} (hWU : W ≤ U)
    (hu : IsUnit (R.obj.map (homOfLE (le_top : W ≤ ⊤)).op r)) :
    IsIso ((extendByZeroSMul U K hKU r hr f).over W) :=
  isIso_over_extendByZeroSMul_of_isUnit U K hKU r hr f hWU
    (fun _ hVW ↦ bijective_overApp_of_isIso f (hVW.trans hWU)) hu
end ExtendByZeroSMul

section Whitney
variable {X : TopCat.{u}} {R : X.Sheaf CommRingCat.{u}} {ι : Type v}
  {M : SheafOfModules.{u} R.toRingSheaf} {N : ι → SheafOfModules.{u} R.toRingSheaf}
  (U : ι → Opens X) (K : ι → Closeds X) (hKU : ∀ i, (K i : Set X) ⊆ (U i : Set X))
  (ρ : ι → R.obj.obj (op ⊤))
  (hρK : ∀ i, R.obj.map (homOfLE (le_top : (K i).compl ≤ ⊤)).op (ρ i) = 0)
  (hρSum : ∀ x : X, ∃ (V : Opens X), x ∈ V ∧ ∃ A₀ : Finset ι,
    (∀ i, i ∉ A₀ → R.obj.map (homOfLE (le_top : V ≤ ⊤)).op (ρ i) = 0) ∧
    ∑ i ∈ A₀, R.obj.map (homOfLE (le_top : V ≤ ⊤)).op (ρ i) = 1)
  (f : ∀ i, M.over (U i) ⟶ (N i).over (U i))

private theorem mem_finset_inf_opens (A : Finset ι) (V : ι → Opens X) (x : X)
    (hx : ∀ i ∈ A, x ∈ V i) : x ∈ A.inf V := by
  classical
  induction A using Finset.induction_on with
  | empty => exact True.intro
  | insert a B _ ih => rw [Finset.inf_insert]; exact ⟨hx a (Finset.mem_insert_self a B),
      ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)⟩

include hρSum in
/-- **Whitney monomorphism criterion (sectionwise)**: given `ρ : ι → R(⊤)` vanishing outside
`K i ⊆ U i` and locally summing to `1`, and sectionwise injective `f i`, any section of `M` killed
by all `extendByZeroSMul ... (f i)` is zero (no local-ring assumption on `R`). -/
theorem eq_zero_of_forall_extendByZeroSMul_eq_zero
    (hf : ∀ i ⦃V : Opens X⦄ (hVU : V ≤ U i), Function.Injective (overApp (f i) hVU))
    {W : Opens X} {s : M.val.obj (op W)}
    (hs : ∀ i, (extendByZeroSMul (U i) (K i) (hKU i) (ρ i) (hρK i) (f i)).val.app (op W) s = 0) :
    s = 0 := by
  classical
  let F : X.Sheaf AddCommGrpCat.{u} := (SheafOfModules.toSheaf _).obj M
  refine TopCat.Presheaf.section_ext F W s 0 fun x hxW ↦ ?_
  obtain ⟨V, hxV, A₀, _hz, h1⟩ := hρSum x
  let A_in : Finset ι := A₀.filter fun i ↦ x ∈ (K i : Set X)
  let A_out : Finset ι := A₀.filter fun i ↦ x ∉ (K i : Set X)
  let O : Opens X := W ⊓ V ⊓ A_in.inf U ⊓ A_out.inf fun i ↦ (K i).compl
  have hxO : x ∈ O :=
    ⟨⟨⟨hxW, hxV⟩, mem_finset_inf_opens A_in U x fun i hi ↦ hKU i (Finset.mem_filter.mp hi).2⟩,
      mem_finset_inf_opens A_out (fun i ↦ (K i).compl) x fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
  have hOW : O ≤ W := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hOV : O ≤ V := inf_le_left.trans (inf_le_left.trans inf_le_right)
  let sO : M.val.obj (op O) := M.val.map (homOfLE hOW).op s
  have hterm_zero : ∀ i ∈ A₀, R.resRing O (ρ i) • sO = 0 := fun i hi ↦ by
    by_cases hxK : x ∈ (K i : Set X)
    · have hOU : O ≤ U i :=
        inf_le_left.trans (inf_le_right.trans (Finset.inf_le (Finset.mem_filter.mpr ⟨hi, hxK⟩)))
      apply hf i hOU
      let g := extendByZeroSMul (U i) (K i) (hKU i) (ρ i) (hρK i) (f i)
      rw [map_smul, map_zero,
        ← extendByZeroSMul_val_app_of_le (U i) (K i) (hKU i) (ρ i) (hρK i) (f i) hOU]
      have hnat : g.val.app (op O) sO = (N i).val.map (homOfLE hOW).op (g.val.app (op W) s) :=
        ConcreteCategory.congr_hom (g.val.naturality (homOfLE hOW).op) s
      change g.val.app (op O) sO = 0; rw [hnat, hs i, map_zero]; rfl
    · rw [R.resRing_eq_zero_of_le
        (inf_le_right.trans (Finset.inf_le (Finset.mem_filter.mpr ⟨hi, hxK⟩))) (hρK i), zero_smul]
  have hsO : sO = 0 := by
    have hsumO : ∑ i ∈ A₀, R.resRing O (ρ i) = 1 := R.sum_res_eq_one_of_le hOV h1
    rw [← one_smul (R.toRingSheaf.obj.obj (op O)) sO, ← hsumO, Finset.sum_smul]
    exact Finset.sum_eq_zero hterm_zero
  rw [← F.presheaf.germ_res_apply (homOfLE hOW) x hxO s,
    ← F.presheaf.germ_res_apply (homOfLE hOW) x hxO 0]
  exact congrArg (F.presheaf.germ O x hxO) (hsO.trans (map_zero _).symm)

include hρSum in
/-- **Whitney monomorphism criterion (categorical)**: the product lift `M ⟶ ∏ᶜ N` of zero-extended
scalar-weighted morphisms is a monomorphism when each `f i` is sectionwise injective. -/
theorem mono_piLift_extendByZeroSMul [HasProduct N]
    (hf : ∀ i ⦃V : Opens X⦄ (hVU : V ≤ U i), Function.Injective (overApp (f i) hVU)) :
    Mono (Pi.lift fun i ↦ extendByZeroSMul (U i) (K i) (hKU i) (ρ i) (hρK i) (f i)) := by
  let g i := extendByZeroSMul (U i) (K i) (hKU i) (ρ i) (hρK i) (f i)
  refine ⟨fun {P} a b hab ↦ ?_⟩; ext ⟨W⟩ p
  refine sub_eq_zero.mp (eq_zero_of_forall_extendByZeroSMul_eq_zero U K hKU ρ hρK hρSum f hf
    fun i ↦ ?_)
  have hi : a ≫ g i = b ≫ g i := by
    rw [← Pi.lift_comp_π g i, ← Category.assoc, ← Category.assoc, hab]
  rw [map_sub, sub_eq_zero]
  exact ConcreteCategory.congr_hom (congrArg (fun φ : P ⟶ N i ↦ φ.val.app (op W)) hi) p

include hρSum in
/-- Categorical Whitney monomorphism criterion stated with `[∀ i, Mono (f i)]`. -/
theorem mono_piLift_extendByZeroSMul_of_mono [HasProduct N] [∀ i, Mono (f i)] :
    Mono (Pi.lift fun i ↦ extendByZeroSMul (U i) (K i) (hKU i) (ρ i) (hρK i) (f i)) :=
  mono_piLift_extendByZeroSMul U K hKU ρ hρK hρSum f fun i _ hVU ↦
    injective_overApp_of_mono (f i) hVU
end Whitney
end SheafOfModules

/-! ### Positive and negative `[Nontrivial]` witnesses on `ℝ` -/
namespace TopCat
section Witnesses

/-- Positive witness on `ℝ`: `C⁰_ℝ` has partitions of unity (hence countable and finite ones). -/
theorem hasPartitionsOfUnity_continuousRealCommRingSheaf_real :
    (continuousRealCommRingSheaf (TopCat.of ℝ)).HasPartitionsOfUnity :=
  have : ParacompactSpace (TopCat.of ℝ) := inferInstanceAs (ParacompactSpace ℝ)
  have : NormalSpace (TopCat.of ℝ) := inferInstanceAs (NormalSpace ℝ)
  hasPartitionsOfUnity_continuousRealCommRingSheaf (TopCat.of ℝ)

/-- Non-vacuity witness on a nontrivial topological space: `C⁰_ℝ` has partitions of unity. -/
theorem exists_nontrivial_hasPartitionsOfUnity :
    ∃ (X : TopCat.{0}) (R : X.Sheaf CommRingCat.{0}), Nontrivial X ∧ R.HasPartitionsOfUnity :=
  ⟨TopCat.of ℝ, continuousRealCommRingSheaf (TopCat.of ℝ), inferInstanceAs (Nontrivial ℝ),
    hasPartitionsOfUnity_continuousRealCommRingSheaf_real⟩

/-- Negative witness on `ℝ`: the locally constant sheaf `ℤ_ℝ` (`TopCat.locallyConstantSheaf`) does
not admit finite partitions of unity, witnessed by `{(-∞, 1), (0, ∞)}`. -/
theorem not_hasFinitePartitionsOfUnity_locallyConstant_real_int :
    ¬ (locallyConstantSheaf (TopCat.of ℝ) ℤ).HasFinitePartitionsOfUnity := by
  intro h
  let U : Fin 2 → Opens (TopCat.of ℝ) := fun i ↦ match i with
    | 0 => ⟨Set.Iio (1 : ℝ), isOpen_Iio⟩ | 1 => ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ if hx : x < 1 then Opens.mem_iSup.mpr ⟨0, hx⟩
    else Opens.mem_iSup.mpr ⟨1, lt_of_lt_of_le (zero_lt_one' ℝ) (not_lt.mp hx)⟩
  obtain ⟨ρ, hsupp, hsum⟩ := h.hasSubordinateRingPartition U hcov
  have hpre : PreconnectedSpace ↥(⊤ : Opens (TopCat.of ℝ)) :=
    Subtype.preconnectedSpace (isPreconnected_univ : _root_.IsPreconnected (Set.univ : Set ℝ))
  let toLC (i : Fin 2) : LocallyConstant ↥(⊤ : Opens (TopCat.of ℝ)) ℤ := ρ i
  have hρ_zero (i : Fin 2) (x₀ : ℝ) (hx₀ : x₀ ∉ (U i : Set ℝ))
      (y : ↥(⊤ : Opens (TopCat.of ℝ))) : toLC i y = 0 :=
    let ⟨K, hKU, hK0⟩ := hsupp i
    ((toLC i).apply_eq_of_preconnectedSpace y ⟨x₀, True.intro⟩).trans <|
      DFunLike.congr_fun (show (toLC i).comap ⟨Set.inclusion (le_top : K.compl ≤ ⊤),
        continuous_inclusion _⟩ = 0 from hK0) ⟨x₀, fun hxK ↦ hx₀ (hKU hxK)⟩
  obtain ⟨V, hxV, A₀, _hz, hone⟩ := hsum (0 : ℝ)
  let resLC (i : Fin 2) : LocallyConstant V ℤ :=
    (toLC i).comap ⟨Set.inclusion (le_top : V ≤ ⊤), continuous_inclusion _⟩
  have heval_sum (B : Finset (Fin 2)) (y : V) : (∑ i ∈ B, resLC i) y = ∑ i ∈ B, resLC i y := by
    classical
    induction B using Finset.induction_on with
    | empty => rfl
    | insert a B ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (resLC a y + ·) ih
  have heval : (∑ i ∈ A₀, resLC i ⟨0, hxV⟩) = 1 := by
    rw [← heval_sum A₀ ⟨0, hxV⟩, show ∑ i ∈ A₀, resLC i = (1 : LocallyConstant V ℤ) from hone]; rfl
  have hzero : (∑ i ∈ A₀, resLC i ⟨0, hxV⟩) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    fin_cases i
    · exact hρ_zero 0 1 (by simp [U]) ⟨0, True.intro⟩
    · exact hρ_zero 1 0 (by simp [U]) ⟨0, True.intro⟩
  exact zero_ne_one (hzero.symm.trans heval)

/-- Negative witness: `ℤ_ℝ` does not admit countable partitions of unity. -/
theorem not_hasCountablePartitionsOfUnity_locallyConstant_real_int :
    ¬ (locallyConstantSheaf (TopCat.of ℝ) ℤ).HasCountablePartitionsOfUnity :=
  fun _ ↦ not_hasFinitePartitionsOfUnity_locallyConstant_real_int inferInstance

/-- Negative witness: `ℤ_ℝ` does not admit arbitrary partitions of unity. -/
theorem not_hasPartitionsOfUnity_locallyConstant_real_int :
    ¬ (locallyConstantSheaf (TopCat.of ℝ) ℤ).HasPartitionsOfUnity :=
  fun _ ↦ not_hasCountablePartitionsOfUnity_locallyConstant_real_int inferInstance

/-- Non-tautology witness on a nontrivial space: `ℤ_ℝ` fails `HasFinitePartitionsOfUnity`. -/
theorem exists_nontrivial_not_hasFinitePartitionsOfUnity :
    ∃ (X : TopCat.{0}) (R : X.Sheaf CommRingCat.{0}),
      Nontrivial X ∧ ¬ R.HasFinitePartitionsOfUnity :=
  ⟨TopCat.of ℝ, locallyConstantSheaf (TopCat.of ℝ) ℤ, inferInstanceAs (Nontrivial ℝ),
    not_hasFinitePartitionsOfUnity_locallyConstant_real_int⟩
end Witnesses
end TopCat
