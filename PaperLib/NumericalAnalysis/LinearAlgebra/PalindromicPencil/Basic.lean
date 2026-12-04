module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Projective Reciprocal Involution and Additive Palindromic Matrix Pencils

This module develops the projective reciprocal calculus on `OnePoint K` and the algebraic and
spectral theory of additive linear matrix pencils $L(z) = A + z B$ and transpose-palindromic
pencils $(M, M^\top)$:

1. **Projective reciprocal involution and unit-disk regions (`OnePoint`)**:
   `OnePoint.reciprocal`, fixed points $\{1, -1\}$ over fields, functoriality under injective
   monoid-with-zero homomorphisms and field homomorphisms, `OnePoint.conjOnePoint`,
   `OnePoint.IsReciprocalFree`, `OnePoint.IsReciprocalFreeMultiset`, and the Riemann-sphere
   partition `OnePoint.openUnitDisk`, `OnePoint.unitCircle`, `OnePoint.extUnitDisk`.
2. **Additive matrix pencils, degree-$|n|$ reflection, and extended spectrum (`Matrix`)**:
   `Matrix.addPencilDet`, degree bound $|n|$, endpoint coefficients $\det(A)$ and $\det(B)$,
   exact degree-$|n|$ reflection `Matrix.reflect_addPencilDet`, `Matrix.IsRegularAddPencil`,
   `Matrix.IsTPalindromicPencil`, `Matrix.IsAddPencilEigenvalue`, `Matrix.addPencilMult`,
   `Matrix.addPencilSpectrum`, reciprocal multiplicity and multiset symmetries, real conjugation
   invariance, and concrete `Fin 2` positive and negative benchmark witnesses.

## Main declarations

* `OnePoint.reciprocal`, `OnePoint.conjOnePoint`, `OnePoint.IsReciprocalFree`,
  `OnePoint.IsReciprocalFreeMultiset`, `OnePoint.openUnitDisk`, `OnePoint.unitCircle`,
  `OnePoint.extUnitDisk`.
* `Matrix.addPencilDet`, `Matrix.reflect_addPencilDet`, `Matrix.reflect_addPencilDet_tPalindromic`,
  `Matrix.IsRegularAddPencil`, `Matrix.IsTPalindromicPencil`.
* `Matrix.IsAddPencilEigenvalue`, `Matrix.addPencilMult`,
  `Matrix.IsRegularAddPencil.addPencilMult_eq_swap_reciprocal`,
  `Matrix.addPencilMult_tPalindromic_reciprocal`, `Matrix.addPencilSpectrum`,
  `Matrix.IsRegularAddPencil.card_addPencilSpectrum`, `Matrix.count_addPencilSpectrum`,
  `Matrix.map_reciprocal_addPencilSpectrum`, `Matrix.map_conjOnePoint_addPencilSpectrum_ofReal`.
* `Matrix.palindromicZeroInftyWitness`, `Matrix.palindromicSingularWitness`,
  `Matrix.isRegularAddPencil_palindromicZeroInftyWitness`,
  `Matrix.addPencilSpectrum_palindromicZeroInftyWitness`,
  `Matrix.not_isRegularAddPencil_palindromicSingularWitness`.
-/

@[expose] public section

open scoped Polynomial Matrix OnePoint

namespace OnePoint

/-! ### Projective reciprocal involution and complex conjugation -/

section GroupWithZero

variable {K L : Type*} [GroupWithZero K] [GroupWithZero L]

/-- The projective reciprocal involution on `OnePoint K` for a group with zero `K`, sending
`∞ ↦ 0`, `0 ↦ ∞`, and `x ↦ x⁻¹` for `x ≠ 0`. -/
noncomputable def reciprocal : OnePoint K ≃ OnePoint K where
  toFun z := OnePoint.elim z ((0 : K) : OnePoint K) fun x ↦
    @ite _ (x = 0) (Classical.propDecidable _) ∞ ((x⁻¹ : K) : OnePoint K)
  invFun z := OnePoint.elim z ((0 : K) : OnePoint K) fun x ↦
    @ite _ (x = 0) (Classical.propDecidable _) ∞ ((x⁻¹ : K) : OnePoint K)
  left_inv z := by
    classical
    cases z with
    | infty => simp
    | coe x => by_cases hx : x = 0 <;> simp [hx]
  right_inv z := by
    classical
    cases z with
    | infty => simp
    | coe x => by_cases hx : x = 0 <;> simp [hx]

/-- Definitional formula for `OnePoint.reciprocal`. -/
theorem reciprocal_def (z : OnePoint K) :
    reciprocal z = OnePoint.elim z ((0 : K) : OnePoint K) fun x ↦
      @ite _ (x = 0) (Classical.propDecidable _) ∞ ((x⁻¹ : K) : OnePoint K) := rfl

@[simp, grind =]
theorem reciprocal_infty : reciprocal (∞ : OnePoint K) = ((0 : K) : OnePoint K) := rfl

@[simp, grind =]
theorem reciprocal_zero : reciprocal ((0 : K) : OnePoint K) = ∞ := by
  classical simp [reciprocal_def]

/-- On a nonzero finite element `x : K`, `OnePoint.reciprocal` evaluates to `x⁻¹`. -/
theorem reciprocal_coe_of_ne_zero {x : K} (hx : x ≠ 0) :
    reciprocal (x : OnePoint K) = ((x⁻¹ : K) : OnePoint K) := by
  classical simp [reciprocal_def, hx]

@[simp, grind =]
theorem reciprocal_apply_reciprocal (z : OnePoint K) : reciprocal (reciprocal z) = z :=
  reciprocal.left_inv z

@[simp]
theorem reciprocal_symm : (reciprocal (K := K)).symm = reciprocal := rfl

@[simp, grind =]
theorem reciprocal_eq_infty_iff {z : OnePoint K} :
    reciprocal z = ∞ ↔ z = ((0 : K) : OnePoint K) := by
  rw [← reciprocal.injective.eq_iff, reciprocal_apply_reciprocal, reciprocal_infty]

@[simp, grind =]
theorem reciprocal_eq_zero_iff {z : OnePoint K} :
    reciprocal z = ((0 : K) : OnePoint K) ↔ z = ∞ := by
  rw [← reciprocal.injective.eq_iff, reciprocal_apply_reciprocal, reciprocal_zero]

/-- Any injective monoid-with-zero homomorphism `f : K →*₀ L` commutes with `OnePoint.reciprocal`
via `OnePoint.map f`. -/
theorem map_reciprocal_of_injective (f : K →*₀ L) (hf : Function.Injective f) (z : OnePoint K) :
    OnePoint.map f (reciprocal z) = reciprocal (OnePoint.map f z) := by
  cases z with
  | infty => simp
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp
    · have hfx : f x ≠ 0 := by rw [← map_zero f]; exact hf.ne hx
      rw [reciprocal_coe_of_ne_zero hx, OnePoint.map_some, OnePoint.map_some,
        reciprocal_coe_of_ne_zero hfx, map_inv₀]

/-! ### Reciprocal-free sets and multisets -/

/-- A subset `S ⊆ OnePoint K` is reciprocal-free if `reciprocal z ∉ S` for all `z ∈ S`. -/
def IsReciprocalFree (S : Set (OnePoint K)) : Prop :=
  ∀ z ∈ S, reciprocal z ∉ S

/-- Definitional expansion of `OnePoint.IsReciprocalFree`. -/
theorem isReciprocalFree_def (S : Set (OnePoint K)) :
    IsReciprocalFree S = (∀ z ∈ S, reciprocal z ∉ S) := rfl

@[simp, grind =]
theorem isReciprocalFree_iff {S : Set (OnePoint K)} :
    IsReciprocalFree S ↔ ∀ z ∈ S, reciprocal z ∉ S := Iff.rfl

/-- A subset `S ⊆ OnePoint K` is reciprocal-free if and only if `S` is disjoint from its
reciprocal image `reciprocal '' S`. -/
theorem isReciprocalFree_iff_disjoint {S : Set (OnePoint K)} :
    IsReciprocalFree S ↔ Disjoint S (reciprocal '' S) := by
  rw [Set.disjoint_left]
  refine ⟨fun h z hz ⟨w, hw, hwz⟩ ↦ ?_,
    fun h z hz hrz ↦ h hz ⟨reciprocal z, hrz, reciprocal_apply_reciprocal z⟩⟩
  have hzw : reciprocal z = w := by rw [← hwz, reciprocal_apply_reciprocal]
  exact h z hz (hzw ▸ hw)

/-- Subsets of reciprocal-free sets are reciprocal-free. -/
theorem IsReciprocalFree.mono {S T : Set (OnePoint K)} (hT : IsReciprocalFree T) (hST : S ⊆ T) :
    IsReciprocalFree S :=
  fun z hz hrz ↦ hT z (hST hz) (hST hrz)

/-- The image of a reciprocal-free set under `OnePoint.reciprocal` is reciprocal-free. -/
theorem IsReciprocalFree.image_reciprocal {S : Set (OnePoint K)} (hS : IsReciprocalFree S) :
    IsReciprocalFree (reciprocal '' S) := by
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  rw [reciprocal_apply_reciprocal] at hwz
  exact hS w hw (hwz ▸ hz)

/-- Invariance of `OnePoint.IsReciprocalFree` under `OnePoint.reciprocal` image. -/
theorem isReciprocalFree_image_reciprocal_iff {S : Set (OnePoint K)} :
    IsReciprocalFree (reciprocal '' S) ↔ IsReciprocalFree S := by
  refine ⟨fun h ↦ ?_, IsReciprocalFree.image_reciprocal⟩
  have himg := h.image_reciprocal
  rwa [← Set.image_comp, show (reciprocal : OnePoint K → OnePoint K) ∘ reciprocal = id from
    funext reciprocal_apply_reciprocal, Set.image_id] at himg

/-- The empty set in `OnePoint K` is reciprocal-free. -/
theorem isReciprocalFree_empty : IsReciprocalFree (∅ : Set (OnePoint K)) :=
  fun _ hz ↦ False.elim hz

/-- A multiset `Λ` in `OnePoint K` is reciprocal-free if `reciprocal z ∉ Λ` for all `z ∈ Λ`. -/
def IsReciprocalFreeMultiset (Λ : Multiset (OnePoint K)) : Prop :=
  ∀ z ∈ Λ, reciprocal z ∉ Λ

/-- Definitional expansion of `OnePoint.IsReciprocalFreeMultiset`. -/
theorem isReciprocalFreeMultiset_def (Λ : Multiset (OnePoint K)) :
    IsReciprocalFreeMultiset Λ = (∀ z ∈ Λ, reciprocal z ∉ Λ) := rfl

@[simp, grind =]
theorem isReciprocalFreeMultiset_iff {Λ : Multiset (OnePoint K)} :
    IsReciprocalFreeMultiset Λ ↔ ∀ z ∈ Λ, reciprocal z ∉ Λ := Iff.rfl

/-- A multiset is reciprocal-free if and only if its underlying support set is reciprocal-free. -/
theorem isReciprocalFreeMultiset_iff_setOf {Λ : Multiset (OnePoint K)} :
    IsReciprocalFreeMultiset Λ ↔ IsReciprocalFree {z | z ∈ Λ} := Iff.rfl

/-- Submultisets (with respect to `≤`) of reciprocal-free multisets are reciprocal-free. -/
theorem IsReciprocalFreeMultiset.mono {Λ₁ Λ₂ : Multiset (OnePoint K)}
    (h₂ : IsReciprocalFreeMultiset Λ₂) (h₁₂ : Λ₁ ≤ Λ₂) : IsReciprocalFreeMultiset Λ₁ :=
  fun z hz hrz ↦ h₂ z (Multiset.mem_of_le h₁₂ hz) (Multiset.mem_of_le h₁₂ hrz)

/-- Support-submultisets (with respect to `⊆`) of reciprocal-free multisets are reciprocal-free. -/
theorem IsReciprocalFreeMultiset.subset {Λ₁ Λ₂ : Multiset (OnePoint K)}
    (h₂ : IsReciprocalFreeMultiset Λ₂) (h₁₂ : Λ₁ ⊆ Λ₂) : IsReciprocalFreeMultiset Λ₁ :=
  fun z hz hrz ↦ h₂ z (h₁₂ hz) (h₁₂ hrz)

/-- Mapping a reciprocal-free multiset by `OnePoint.reciprocal` preserves reciprocal-freeness. -/
theorem IsReciprocalFreeMultiset.map_reciprocal {Λ : Multiset (OnePoint K)}
    (hΛ : IsReciprocalFreeMultiset Λ) : IsReciprocalFreeMultiset (Λ.map reciprocal) := by
  intro z hz hrz
  rcases Multiset.mem_map.mp hz with ⟨w, hw, rfl⟩
  rw [reciprocal_apply_reciprocal] at hrz
  rcases Multiset.mem_map.mp hrz with ⟨u, hu, huw⟩
  have hwu : reciprocal w = u := by rw [← huw, reciprocal_apply_reciprocal]
  exact hΛ w hw (hwu ▸ hu)

/-- Invariance of `OnePoint.IsReciprocalFreeMultiset` under `Multiset.map reciprocal`. -/
theorem isReciprocalFreeMultiset_map_reciprocal_iff {Λ : Multiset (OnePoint K)} :
    IsReciprocalFreeMultiset (Λ.map reciprocal) ↔ IsReciprocalFreeMultiset Λ := by
  refine ⟨fun h ↦ ?_, IsReciprocalFreeMultiset.map_reciprocal⟩
  have hmap := h.map_reciprocal
  rwa [Multiset.map_map, show (reciprocal : OnePoint K → OnePoint K) ∘ reciprocal = id from
    funext reciprocal_apply_reciprocal, Multiset.map_id] at hmap

/-- The zero multiset in `OnePoint K` is reciprocal-free. -/
theorem isReciprocalFreeMultiset_zero : IsReciprocalFreeMultiset (0 : Multiset (OnePoint K)) :=
  fun _ hz ↦ False.elim (Multiset.notMem_zero _ hz)

end GroupWithZero

section Field

variable {K L : Type*} [Field K] [Field L]

/-- Over a field `K`, the fixed points of `OnePoint.reciprocal` are precisely `1` and `-1`. -/
theorem reciprocal_eq_self_iff {z : OnePoint K} :
    reciprocal z = z ↔ z = ((1 : K) : OnePoint K) ∨ z = ((-1 : K) : OnePoint K) := by
  cases z with
  | infty => simp
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp
    · rw [reciprocal_coe_of_ne_zero hx, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe,
        OnePoint.coe_eq_coe, inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ hx, ← sq, sq_eq_one_iff]

/-- Every field homomorphism `f : K →+* L` commutes with `OnePoint.reciprocal` via
`OnePoint.map f`. -/
@[simp, grind =]
theorem map_reciprocal_ringHom (f : K →+* L) (z : OnePoint K) :
    OnePoint.map f (reciprocal z) = reciprocal (OnePoint.map f z) :=
  map_reciprocal_of_injective f.toMonoidWithZeroHom f.injective z

end Field

/-! ### Complex conjugation and unit-disk partition of the Riemann sphere -/

/-- Extended complex conjugation on the Riemann sphere `OnePoint ℂ`, fixing `∞` and conjugating
finite complex numbers via `starRingEnd ℂ`. -/
def conjOnePoint : OnePoint ℂ ≃ OnePoint ℂ where
  toFun := OnePoint.map (starRingEnd ℂ)
  invFun := OnePoint.map (starRingEnd ℂ)
  left_inv z := by cases z <;> simp
  right_inv z := by cases z <;> simp

/-- Definitional expansion of `OnePoint.conjOnePoint`. -/
theorem conjOnePoint_def (z : OnePoint ℂ) : conjOnePoint z = OnePoint.map (starRingEnd ℂ) z := rfl

@[simp, grind =] theorem conjOnePoint_infty : conjOnePoint ∞ = ∞ := rfl

@[simp, grind =]
theorem conjOnePoint_coe (z : ℂ) :
    conjOnePoint (z : OnePoint ℂ) = ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) := rfl

@[simp, grind =]
theorem conjOnePoint_apply_conjOnePoint (z : OnePoint ℂ) :
    conjOnePoint (conjOnePoint z) = z := conjOnePoint.left_inv z

@[simp] theorem conjOnePoint_symm : conjOnePoint.symm = conjOnePoint := rfl

/-- Extended complex conjugation commutes with `OnePoint.reciprocal` on `OnePoint ℂ`. -/
@[simp, grind =]
theorem conjOnePoint_reciprocal (z : OnePoint ℂ) :
    conjOnePoint (reciprocal z) = reciprocal (conjOnePoint z) :=
  map_reciprocal_ringHom (starRingEnd ℂ) z

/-- The open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$ inside `OnePoint ℂ`. -/
def openUnitDisk : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | ‖z‖ < 1}

/-- Definitional expansion of `OnePoint.openUnitDisk`. -/
theorem openUnitDisk_def : openUnitDisk = ((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | ‖z‖ < 1} := rfl

/-- The unit circle $\{z \in \mathbb{C} : \|z\| = 1\}$ inside `OnePoint ℂ`. -/
def unitCircle : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | ‖z‖ = 1}

/-- Definitional expansion of `OnePoint.unitCircle`. -/
theorem unitCircle_def : unitCircle = ((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | ‖z‖ = 1} := rfl

/-- The exterior unit disk $\{\infty\} \cup \{z \in \mathbb{C} : 1 < \|z\|\}$ in `OnePoint ℂ`. -/
def extUnitDisk : Set (OnePoint ℂ) := {∞} ∪ ((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 1 < ‖z‖}

/-- Definitional expansion of `OnePoint.extUnitDisk`. -/
theorem extUnitDisk_def : extUnitDisk = {∞} ∪ ((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 1 < ‖z‖} := rfl

@[simp] theorem infty_notMem_openUnitDisk : ∞ ∉ openUnitDisk := by simp [openUnitDisk]

@[simp, grind =]
theorem coe_mem_openUnitDisk_iff {z : ℂ} : (z : OnePoint ℂ) ∈ openUnitDisk ↔ ‖z‖ < 1 := by
  simp [openUnitDisk]

@[simp] theorem infty_notMem_unitCircle : ∞ ∉ unitCircle := by simp [unitCircle]

@[simp, grind =]
theorem coe_mem_unitCircle_iff {z : ℂ} : (z : OnePoint ℂ) ∈ unitCircle ↔ ‖z‖ = 1 := by
  simp [unitCircle]

@[simp] theorem infty_mem_extUnitDisk : ∞ ∈ extUnitDisk := by simp [extUnitDisk]

@[simp, grind =]
theorem coe_mem_extUnitDisk_iff {z : ℂ} : (z : OnePoint ℂ) ∈ extUnitDisk ↔ 1 < ‖z‖ := by
  simp [extUnitDisk]

/-- `OnePoint.openUnitDisk` and `OnePoint.unitCircle` are disjoint. -/
theorem disjoint_openUnitDisk_unitCircle : Disjoint openUnitDisk unitCircle := by
  rw [Set.disjoint_left]
  rintro (_ | w) hz₁ hz₂
  · exact infty_notMem_openUnitDisk hz₁
  · exact (coe_mem_openUnitDisk_iff.mp hz₁).ne (coe_mem_unitCircle_iff.mp hz₂)

/-- `OnePoint.openUnitDisk` and `OnePoint.extUnitDisk` are disjoint. -/
theorem disjoint_openUnitDisk_extUnitDisk : Disjoint openUnitDisk extUnitDisk := by
  rw [Set.disjoint_left]
  rintro (_ | w) hz₁ hz₂
  · exact infty_notMem_openUnitDisk hz₁
  · exact ((coe_mem_openUnitDisk_iff.mp hz₁).trans (coe_mem_extUnitDisk_iff.mp hz₂)).false

/-- `OnePoint.unitCircle` and `OnePoint.extUnitDisk` are disjoint. -/
theorem disjoint_unitCircle_extUnitDisk : Disjoint unitCircle extUnitDisk := by
  rw [Set.disjoint_left]
  rintro (_ | w) hz₁ hz₂
  · exact infty_notMem_unitCircle hz₁
  · exact (coe_mem_extUnitDisk_iff.mp hz₂).ne' (coe_mem_unitCircle_iff.mp hz₁)

/-- The open unit disk, unit circle, and exterior unit disk cover `OnePoint ℂ`. -/
theorem openUnitDisk_union_unitCircle_union_extUnitDisk :
    openUnitDisk ∪ unitCircle ∪ extUnitDisk = Set.univ := by
  ext z
  cases z with
  | infty => simp
  | coe w =>
    simp only [Set.mem_union, coe_mem_openUnitDisk_iff, coe_mem_unitCircle_iff,
      coe_mem_extUnitDisk_iff, Set.mem_univ, iff_true]
    rcases lt_trichotomy ‖w‖ 1 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr heq)
    · exact Or.inr hgt

@[simp, grind =]
theorem conjOnePoint_mem_openUnitDisk_iff {z : OnePoint ℂ} :
    conjOnePoint z ∈ openUnitDisk ↔ z ∈ openUnitDisk := by
  cases z <;> simp [Complex.norm_conj]

@[simp, grind =]
theorem conjOnePoint_mem_unitCircle_iff {z : OnePoint ℂ} :
    conjOnePoint z ∈ unitCircle ↔ z ∈ unitCircle := by
  cases z <;> simp [Complex.norm_conj]

@[simp, grind =]
theorem conjOnePoint_mem_extUnitDisk_iff {z : OnePoint ℂ} :
    conjOnePoint z ∈ extUnitDisk ↔ z ∈ extUnitDisk := by
  cases z <;> simp [Complex.norm_conj]

/-- `OnePoint.openUnitDisk` is invariant under extended complex conjugation. -/
@[simp, grind =]
theorem image_conjOnePoint_openUnitDisk : conjOnePoint '' openUnitDisk = openUnitDisk := by
  ext z
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ conjOnePoint_mem_openUnitDisk_iff.mpr hw,
    fun hz ↦ ⟨conjOnePoint z, conjOnePoint_mem_openUnitDisk_iff.mpr hz,
      conjOnePoint_apply_conjOnePoint z⟩⟩

/-- `OnePoint.unitCircle` is invariant under extended complex conjugation. -/
@[simp, grind =]
theorem image_conjOnePoint_unitCircle : conjOnePoint '' unitCircle = unitCircle := by
  ext z
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ conjOnePoint_mem_unitCircle_iff.mpr hw,
    fun hz ↦ ⟨conjOnePoint z, conjOnePoint_mem_unitCircle_iff.mpr hz,
      conjOnePoint_apply_conjOnePoint z⟩⟩

/-- `OnePoint.extUnitDisk` is invariant under extended complex conjugation. -/
@[simp, grind =]
theorem image_conjOnePoint_extUnitDisk : conjOnePoint '' extUnitDisk = extUnitDisk := by
  ext z
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ conjOnePoint_mem_extUnitDisk_iff.mpr hw,
    fun hz ↦ ⟨conjOnePoint z, conjOnePoint_mem_extUnitDisk_iff.mpr hz,
      conjOnePoint_apply_conjOnePoint z⟩⟩

private theorem complex_norm_inv (w : ℂ) : ‖w⁻¹‖ = ‖w‖⁻¹ := by
  rw [inv_eq_one_div, Complex.norm_div, show ‖(1 : ℂ)‖ = 1 by simp [Complex.norm_def], one_div]

@[simp, grind =]
theorem reciprocal_mem_openUnitDisk_iff {z : OnePoint ℂ} :
    reciprocal z ∈ openUnitDisk ↔ z ∈ extUnitDisk := by
  cases z with
  | infty => simp
  | coe w =>
    by_cases hw : w = 0
    · subst hw; simp
    · have hw_pos : 0 < ‖w‖ := Complex.isAbsoluteValueNorm.abv_pos.mpr hw
      rw [reciprocal_coe_of_ne_zero hw, coe_mem_openUnitDisk_iff, coe_mem_extUnitDisk_iff,
        complex_norm_inv, inv_lt_one_iff₀]
      exact ⟨fun h ↦ h.resolve_left (not_le_of_gt hw_pos), Or.inr⟩

@[simp, grind =]
theorem reciprocal_mem_extUnitDisk_iff {z : OnePoint ℂ} :
    reciprocal z ∈ extUnitDisk ↔ z ∈ openUnitDisk := by
  rw [← reciprocal_mem_openUnitDisk_iff, reciprocal_apply_reciprocal]

@[simp, grind =]
theorem reciprocal_mem_unitCircle_iff {z : OnePoint ℂ} :
    reciprocal z ∈ unitCircle ↔ z ∈ unitCircle := by
  cases z with
  | infty => simp
  | coe w =>
    by_cases hw : w = 0
    · subst hw; simp
    · rw [reciprocal_coe_of_ne_zero hw, coe_mem_unitCircle_iff, coe_mem_unitCircle_iff,
        complex_norm_inv, inv_eq_one]

/-- `OnePoint.reciprocal` maps `OnePoint.openUnitDisk` bijectively onto `OnePoint.extUnitDisk`. -/
@[simp, grind =]
theorem image_reciprocal_openUnitDisk : reciprocal '' openUnitDisk = extUnitDisk := by
  ext z
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ reciprocal_mem_extUnitDisk_iff.mpr hw,
    fun hz ↦ ⟨reciprocal z, reciprocal_mem_openUnitDisk_iff.mpr hz, reciprocal_apply_reciprocal z⟩⟩

/-- `OnePoint.reciprocal` maps `OnePoint.extUnitDisk` bijectively onto `OnePoint.openUnitDisk`. -/
@[simp, grind =]
theorem image_reciprocal_extUnitDisk : reciprocal '' extUnitDisk = openUnitDisk := by
  ext z
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ reciprocal_mem_openUnitDisk_iff.mpr hw,
    fun hz ↦ ⟨reciprocal z, reciprocal_mem_extUnitDisk_iff.mpr hz, reciprocal_apply_reciprocal z⟩⟩

/-- `OnePoint.reciprocal` maps `OnePoint.unitCircle` onto itself. -/
@[simp, grind =]
theorem image_reciprocal_unitCircle : reciprocal '' unitCircle = unitCircle := by
  ext z
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ reciprocal_mem_unitCircle_iff.mpr hw,
    fun hz ↦ ⟨reciprocal z, reciprocal_mem_unitCircle_iff.mpr hz, reciprocal_apply_reciprocal z⟩⟩

/-- The open unit disk in `OnePoint ℂ` is reciprocal-free. -/
theorem isReciprocalFree_openUnitDisk : IsReciprocalFree openUnitDisk := by
  rw [isReciprocalFree_iff_disjoint, image_reciprocal_openUnitDisk]
  exact disjoint_openUnitDisk_extUnitDisk

/-- The exterior unit disk in `OnePoint ℂ` is reciprocal-free. -/
theorem isReciprocalFree_extUnitDisk : IsReciprocalFree extUnitDisk := by
  rw [isReciprocalFree_iff_disjoint, image_reciprocal_extUnitDisk]
  exact disjoint_openUnitDisk_extUnitDisk.symm

end OnePoint

namespace Matrix

/-! ### Additive matrix pencils, determinant reflection, and regularity -/

section TPalindromic

variable {n R : Type*}

/-- A matrix pencil `(A, B)` is transpose-palindromic ($T$-palindromic) if $B = A^\top$. -/
def IsTPalindromicPencil (A B : Matrix n n R) : Prop := B = Aᵀ

/-- Definitional expansion of `Matrix.IsTPalindromicPencil`. -/
theorem isTPalindromicPencil_def (A B : Matrix n n R) : IsTPalindromicPencil A B = (B = Aᵀ) := rfl

@[simp, grind =]
theorem isTPalindromicPencil_iff {A B : Matrix n n R} : IsTPalindromicPencil A B ↔ B = Aᵀ :=
  Iff.rfl

/-- Every pair `(M, Mᵀ)` is a transpose-palindromic pencil. -/
theorem isTPalindromicPencil_transpose_self (M : Matrix n n R) : IsTPalindromicPencil M Mᵀ := rfl

/-- Swapping the factors of a transpose-palindromic pencil preserves transpose-palindromic
symmetry. -/
theorem IsTPalindromicPencil.swap {A B : Matrix n n R} (h : IsTPalindromicPencil A B) :
    IsTPalindromicPencil B A := by
  rw [isTPalindromicPencil_iff] at h ⊢
  rw [h, transpose_transpose]

end TPalindromic

section CommRing

variable {m n R S : Type*}

/-- Private polynomial matrix $A + X B \in M_{n \times n}(R[X])$ underlying `addPencilDet`. -/
private noncomputable def addPencilPolyMat [CommRing R] (A B : Matrix n n R) :
    Matrix n n R[X] :=
  A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C

private theorem addPencilPolyMat_apply [CommRing R] (A B : Matrix n n R) (i j : n) :
    addPencilPolyMat A B i j = Polynomial.C (A i j) + Polynomial.C (B i j) * Polynomial.X := by
  simp only [addPencilPolyMat, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  ring

private theorem natDegree_addPencilPolyMat_entry_le [CommRing R] (A B : Matrix n n R) (i j : n) :
    (addPencilPolyMat A B i j).natDegree ≤ 1 := by
  rw [addPencilPolyMat_apply]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_C (A i j) ▸ Nat.zero_le 1
  · exact (Polynomial.natDegree_C_mul_le (B i j) Polynomial.X).trans Polynomial.natDegree_X_le

private theorem reflect_one_addPencilPolyMat_entry [CommRing R] (A B : Matrix n n R) (i j : n) :
    Polynomial.reflect 1 (addPencilPolyMat A B i j) = addPencilPolyMat B A i j := by
  rw [addPencilPolyMat_apply, addPencilPolyMat_apply, Polynomial.reflect_add, Polynomial.reflect_C,
    pow_one, ← pow_one Polynomial.X, Polynomial.reflect_C_mul_X_pow,
    Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, mul_one, add_comm]

private theorem natDegree_prod_addPencilPolyMat_le [CommRing R] (A B : Matrix n n R)
    (σ : Equiv.Perm n) (s : Finset n) :
    (∏ i ∈ s, addPencilPolyMat A B (σ i) i).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_addPencilPolyMat_entry_le A B (σ a) a) ih)

private theorem reflect_prod_addPencilPolyMat [CommRing R] (A B : Matrix n n R)
    (σ : Equiv.Perm n) (s : Finset n) :
    Polynomial.reflect s.card (∏ i ∈ s, addPencilPolyMat A B (σ i) i) =
      ∏ i ∈ s, addPencilPolyMat B A (σ i) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      add_comm s.card 1,
      Polynomial.reflect_mul _ _ (natDegree_addPencilPolyMat_entry_le A B (σ a) a)
        (natDegree_prod_addPencilPolyMat_le A B σ s),
      reflect_one_addPencilPolyMat_entry, ih]

private theorem reflect_sum [CommRing R] (N : ℕ) {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.reflect_add, ih, Finset.sum_insert ha]

/-- The additive pencil determinant polynomial $q_{A,B}(X) = \det(A + X B) \in R[X]$ of a linear
matrix pencil $L(z) = A + z B$. -/
noncomputable def addPencilDet [Fintype n] [DecidableEq n] [CommRing R]
    (A B : Matrix n n R) : R[X] :=
  (A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C).det

/-- Definitional expansion of `Matrix.addPencilDet`. -/
theorem addPencilDet_def [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) :
    addPencilDet A B = (A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C).det := rfl

/-- Equivalence of `Matrix.addPencilDet` with the subtractive pencil determinant
$\det(A - X(-B))$. -/
theorem addPencilDet_eq_sub_neg [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) :
    addPencilDet A B =
      (A.map Polynomial.C - (Polynomial.X : R[X]) • (-B).map Polynomial.C).det := by
  rw [addPencilDet_def]
  congr 1; ext i j; simp

/-- Evaluating `addPencilDet A B` at `z : R` gives `(A + z • B).det`. -/
@[simp, grind =]
theorem eval_addPencilDet [Fintype n] [DecidableEq n] [CommRing R]
    (A B : Matrix n n R) (z : R) :
    (addPencilDet A B).eval z = (A + z • B).det := by
  rw [addPencilDet_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j; simp [mul_comm z]

/-- The constant coefficient of `addPencilDet A B` is `A.det`. -/
@[simp, grind =]
theorem coeff_addPencilDet_zero [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) :
    (addPencilDet A B).coeff 0 = A.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_addPencilDet, zero_smul, add_zero]

/-- The polynomial `addPencilDet A B` has degree at most `Fintype.card n`. -/
theorem natDegree_addPencilDet_le [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) :
    (addPencilDet A B).natDegree ≤ Fintype.card n := by
  change (addPencilPolyMat A B).det.natDegree ≤ Fintype.card n
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  have hsign : (Equiv.Perm.sign σ • ∏ i : n, addPencilPolyMat A B (σ i) i) =
      Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : n, addPencilPolyMat A B (σ i) i := by
    rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast]
  dsimp only [Function.comp_apply]
  rw [hsign]
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by simpa using natDegree_prod_addPencilPolyMat_le A B σ Finset.univ)

/-- Exact degree-`|n|` reflection symmetry: reflecting `addPencilDet A B` in degree
`Fintype.card n` swaps the pencil factors to `addPencilDet B A`. -/
theorem reflect_addPencilDet [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) :
    Polynomial.reflect (Fintype.card n) (addPencilDet A B) = addPencilDet B A := by
  change Polynomial.reflect (Fintype.card n) (addPencilPolyMat A B).det =
    (addPencilPolyMat B A).det
  rw [Matrix.det_apply, Matrix.det_apply, reflect_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsign (M₁ M₂ : Matrix n n R) :
      (Equiv.Perm.sign σ • ∏ i : n, addPencilPolyMat M₁ M₂ (σ i) i) =
        Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : n, addPencilPolyMat M₁ M₂ (σ i) i := by
    rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast]
  rw [hsign A B, hsign B A, Polynomial.reflect_C_mul]
  congr 1
  exact reflect_prod_addPencilPolyMat A B σ Finset.univ

/-- The degree-`Fintype.card n` coefficient of `addPencilDet A B` is `B.det`. -/
@[simp, grind =]
theorem coeff_addPencilDet_card [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) :
    (addPencilDet A B).coeff (Fintype.card n) = B.det := by
  have h := congr_arg (fun p : R[X] ↦ p.coeff 0) (reflect_addPencilDet A B)
  simpa [coeff_addPencilDet_zero] using h

/-- Transposing both matrices preserves `addPencilDet`. -/
@[simp, grind =]
theorem addPencilDet_transpose [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) :
    addPencilDet Aᵀ Bᵀ = addPencilDet A B := by
  rw [addPencilDet_def, addPencilDet_def, ← Matrix.det_transpose]
  congr 1

/-- For any matrix `M`, the transpose-palindromic determinant polynomial `addPencilDet M Mᵀ` is
self-reflective of degree `Fintype.card n`. -/
theorem reflect_addPencilDet_tPalindromic [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) :
    Polynomial.reflect (Fintype.card n) (addPencilDet M Mᵀ) = addPencilDet M Mᵀ := by
  rw [reflect_addPencilDet, ← addPencilDet_transpose, transpose_transpose]

/-- Every transpose-palindromic pencil `(A, B)` has degree-`|n|` self-reflective determinant
polynomial. -/
theorem IsTPalindromicPencil.reflect_addPencilDet [Fintype n] [DecidableEq n] [CommRing R]
    {A B : Matrix n n R} (h : IsTPalindromicPencil A B) :
    Polynomial.reflect (Fintype.card n) (addPencilDet A B) = addPencilDet A B := by
  rw [isTPalindromicPencil_iff] at h
  subst h
  exact reflect_addPencilDet_tPalindromic A

/-- Ring-homomorphism functoriality of `addPencilDet`. -/
@[simp, grind =]
theorem addPencilDet_map [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (f : R →+* S) (A B : Matrix n n R) :
    (addPencilDet A B).map f = addPencilDet (A.map f) (B.map f) := by
  rw [addPencilDet_def, addPencilDet_def, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1; ext i j; simp

/-- Reindexing rows and columns by equivalences `e₁, e₂ : m ≃ n` multiplies `addPencilDet` by the
permutation sign `Equiv.Perm.sign (e₂.trans e₁.symm)`. -/
theorem addPencilDet_reindex [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (e₁ e₂ : m ≃ n) (A B : Matrix m m R) :
    addPencilDet (A.reindex e₁ e₂) (B.reindex e₁ e₂) =
      Equiv.Perm.sign (e₂.trans e₁.symm) * addPencilDet A B := by
  rw [addPencilDet_def, addPencilDet_def, ← Matrix.det_reindex e₁ e₂]
  congr 1

/-- Simultaneous row/column reindexing by `e : m ≃ n` preserves `addPencilDet`. -/
theorem addPencilDet_reindex_self [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommRing R] (e : m ≃ n) (A B : Matrix m m R) :
    addPencilDet (A.reindex e e) (B.reindex e e) = addPencilDet A B := by
  rw [addPencilDet_reindex, Equiv.self_trans_symm, Equiv.Perm.sign_refl, Units.val_one,
    Int.cast_one, one_mul]

/-- Strict equivalence transformation law for `addPencilDet`: multiplying on the left by `P` and on
the right by `Q` scales `addPencilDet A B` by `Polynomial.C (P.det * Q.det)`. -/
theorem addPencilDet_mul_mul [Fintype n] [DecidableEq n] [CommRing R]
    (P Q A B : Matrix n n R) :
    addPencilDet (P * A * Q) (P * B * Q) = Polynomial.C (P.det * Q.det) * addPencilDet A B := by
  have hmat :
      (P * A * Q).map Polynomial.C + (Polynomial.X : R[X]) • (P * B * Q).map Polynomial.C =
        P.map Polynomial.C *
          (A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C) *
            Q.map Polynomial.C := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hdet (M : Matrix n n R) : (M.map Polynomial.C).det = Polynomial.C M.det := by
    simpa using (RingHom.map_det Polynomial.C M).symm
  rw [addPencilDet_def, hmat, Matrix.det_mul, Matrix.det_mul, hdet P, hdet Q,
    Polynomial.C_mul, addPencilDet_def]
  ring

/-- Block upper-triangular multiplicativity of `addPencilDet`. -/
@[simp, grind =]
theorem addPencilDet_fromBlocks_zero₂₁ [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommRing R] (A₁₁ : Matrix m m R) (A₁₂ : Matrix m n R) (A₂₂ : Matrix n n R)
    (B₁₁ : Matrix m m R) (B₁₂ : Matrix m n R) (B₂₂ : Matrix n n R) :
    addPencilDet (fromBlocks A₁₁ A₁₂ 0 A₂₂) (fromBlocks B₁₁ B₁₂ 0 B₂₂) =
      addPencilDet A₁₁ B₁₁ * addPencilDet A₂₂ B₂₂ := by
  have hfb :
      (fromBlocks A₁₁ A₁₂ 0 A₂₂).map Polynomial.C +
          (Polynomial.X : R[X]) • (fromBlocks B₁₁ B₁₂ 0 B₂₂).map Polynomial.C =
        fromBlocks
          (A₁₁.map Polynomial.C + (Polynomial.X : R[X]) • B₁₁.map Polynomial.C)
          (A₁₂.map Polynomial.C + (Polynomial.X : R[X]) • B₁₂.map Polynomial.C)
          0
          (A₂₂.map Polynomial.C + (Polynomial.X : R[X]) • B₂₂.map Polynomial.C) := by
    ext (i | i) (j | j) <;> simp
  rw [addPencilDet_def, hfb, Matrix.det_fromBlocks_zero₂₁, ← addPencilDet_def, ← addPencilDet_def]

/-- Block lower-triangular multiplicativity of `addPencilDet`. -/
@[simp, grind =]
theorem addPencilDet_fromBlocks_zero₁₂ [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommRing R] (A₁₁ : Matrix m m R) (A₂₁ : Matrix n m R) (A₂₂ : Matrix n n R)
    (B₁₁ : Matrix m m R) (B₂₁ : Matrix n m R) (B₂₂ : Matrix n n R) :
    addPencilDet (fromBlocks A₁₁ 0 A₂₁ A₂₂) (fromBlocks B₁₁ 0 B₂₁ B₂₂) =
      addPencilDet A₁₁ B₁₁ * addPencilDet A₂₂ B₂₂ := by
  have hfb :
      (fromBlocks A₁₁ 0 A₂₁ A₂₂).map Polynomial.C +
          (Polynomial.X : R[X]) • (fromBlocks B₁₁ 0 B₂₁ B₂₂).map Polynomial.C =
        fromBlocks
          (A₁₁.map Polynomial.C + (Polynomial.X : R[X]) • B₁₁.map Polynomial.C)
          0
          (A₂₁.map Polynomial.C + (Polynomial.X : R[X]) • B₂₁.map Polynomial.C)
          (A₂₂.map Polynomial.C + (Polynomial.X : R[X]) • B₂₂.map Polynomial.C) := by
    ext (i | i) (j | j) <;> simp
  rw [addPencilDet_def, hfb, Matrix.det_fromBlocks_zero₁₂, ← addPencilDet_def, ← addPencilDet_def]

/-! ### Regularity of additive matrix pencils -/

/-- An additive matrix pencil `(A, B)` is regular if `addPencilDet A B ≠ 0` in `R[X]`. -/
def IsRegularAddPencil [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) : Prop :=
  addPencilDet A B ≠ 0

/-- Definitional expansion of `Matrix.IsRegularAddPencil`. -/
theorem isRegularAddPencil_def [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) :
    IsRegularAddPencil A B = (addPencilDet A B ≠ 0) := rfl

@[simp, grind =]
theorem isRegularAddPencil_iff [Fintype n] [DecidableEq n] [CommRing R] {A B : Matrix n n R} :
    IsRegularAddPencil A B ↔ addPencilDet A B ≠ 0 := Iff.rfl

/-- Regularity is symmetric in the two pencil factors. -/
theorem IsRegularAddPencil.swap [Fintype n] [DecidableEq n] [CommRing R] {A B : Matrix n n R}
    (h : IsRegularAddPencil A B) : IsRegularAddPencil B A := by
  rw [isRegularAddPencil_iff, ← reflect_addPencilDet]
  exact mt Polynomial.reflect_eq_zero_iff.mp h

/-- Equivalence of regularity under swapping `(A, B)` with `(B, A)`. -/
theorem isRegularAddPencil_swap_iff [Fintype n] [DecidableEq n] [CommRing R]
    {A B : Matrix n n R} : IsRegularAddPencil B A ↔ IsRegularAddPencil A B :=
  ⟨IsRegularAddPencil.swap, IsRegularAddPencil.swap⟩

/-- Regularity is preserved under simultaneous transposition `(Aᵀ, Bᵀ)`. -/
theorem IsRegularAddPencil.transpose [Fintype n] [DecidableEq n] [CommRing R] {A B : Matrix n n R}
    (h : IsRegularAddPencil A B) : IsRegularAddPencil Aᵀ Bᵀ := by
  rwa [isRegularAddPencil_iff, addPencilDet_transpose]

/-- Equivalence of regularity under simultaneous transposition. -/
theorem isRegularAddPencil_transpose_iff [Fintype n] [DecidableEq n] [CommRing R]
    {A B : Matrix n n R} : IsRegularAddPencil Aᵀ Bᵀ ↔ IsRegularAddPencil A B := by simp

/-- Regularity is preserved under row and column reindexing by equivalences `e₁, e₂ : m ≃ n`. -/
theorem IsRegularAddPencil.reindex [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommRing R] {A B : Matrix m m R} (h : IsRegularAddPencil A B) (e₁ e₂ : m ≃ n) :
    IsRegularAddPencil (A.reindex e₁ e₂) (B.reindex e₁ e₂) := by
  rw [isRegularAddPencil_iff, addPencilDet_reindex]
  have hu : IsUnit ((Equiv.Perm.sign (e₂.trans e₁.symm) : ℤ) : R[X]) :=
    (Equiv.Perm.sign (e₂.trans e₁.symm)).isUnit.map (Int.castRingHom R[X])
  exact mt hu.mul_right_eq_zero.mp h

/-- Equivalence of regularity under row and column reindexing. -/
theorem isRegularAddPencil_reindex_iff [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommRing R] {A B : Matrix m m R} (e₁ e₂ : m ≃ n) :
    IsRegularAddPencil (A.reindex e₁ e₂) (B.reindex e₁ e₂) ↔ IsRegularAddPencil A B :=
  ⟨fun h ↦ by simpa using h.reindex e₁.symm e₂.symm, fun h ↦ h.reindex e₁ e₂⟩

/-- Strict equivalence by invertible matrices `P` and `Q` preserves pencil regularity. -/
theorem IsRegularAddPencil.mul_mul [Fintype n] [DecidableEq n] [CommRing R]
    {P Q A B : Matrix n n R} (h : IsRegularAddPencil A B) (hP : IsUnit P) (hQ : IsUnit Q) :
    IsRegularAddPencil (P * A * Q) (P * B * Q) := by
  rw [isRegularAddPencil_iff, addPencilDet_mul_mul]
  have hu : IsUnit (Polynomial.C (P.det * Q.det)) :=
    (((Matrix.isUnit_iff_isUnit_det P).mp hP).mul
      ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)).map Polynomial.C
  exact mt hu.mul_right_eq_zero.mp h

/-- Strict equivalence by invertible matrices `P` and `Q` preserves regularity in both
directions. -/
theorem isRegularAddPencil_mul_mul_iff [Fintype n] [DecidableEq n] [CommRing R]
    {P Q A B : Matrix n n R} (hP : IsUnit P) (hQ : IsUnit Q) :
    IsRegularAddPencil (P * A * Q) (P * B * Q) ↔ IsRegularAddPencil A B := by
  rw [isRegularAddPencil_iff, isRegularAddPencil_iff, addPencilDet_mul_mul]
  have hu : IsUnit (Polynomial.C (P.det * Q.det)) :=
    (((Matrix.isUnit_iff_isUnit_det P).mp hP).mul
      ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)).map Polynomial.C
  exact not_congr hu.mul_right_eq_zero

/-- Over an integral domain `R`, a block upper-triangular pencil is regular if and only if both
diagonal block pencils are regular. -/
theorem isRegularAddPencil_fromBlocks_zero₂₁_iff [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R]
    {A₁₁ : Matrix m m R} {A₁₂ : Matrix m n R} {A₂₂ : Matrix n n R}
    {B₁₁ : Matrix m m R} {B₁₂ : Matrix m n R} {B₂₂ : Matrix n n R} :
    IsRegularAddPencil (fromBlocks A₁₁ A₁₂ 0 A₂₂) (fromBlocks B₁₁ B₁₂ 0 B₂₂) ↔
      IsRegularAddPencil A₁₁ B₁₁ ∧ IsRegularAddPencil A₂₂ B₂₂ := by
  rw [isRegularAddPencil_iff, addPencilDet_fromBlocks_zero₂₁, mul_ne_zero_iff,
    ← isRegularAddPencil_iff, ← isRegularAddPencil_iff]

/-- Over an integral domain `R`, a block lower-triangular pencil is regular if and only if both
diagonal block pencils are regular. -/
theorem isRegularAddPencil_fromBlocks_zero₁₂_iff [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R]
    {A₁₁ : Matrix m m R} {A₂₁ : Matrix n m R} {A₂₂ : Matrix n n R}
    {B₁₁ : Matrix m m R} {B₂₁ : Matrix n m R} {B₂₂ : Matrix n n R} :
    IsRegularAddPencil (fromBlocks A₁₁ 0 A₂₁ A₂₂) (fromBlocks B₁₁ 0 B₂₁ B₂₂) ↔
      IsRegularAddPencil A₁₁ B₁₁ ∧ IsRegularAddPencil A₂₂ B₂₂ := by
  rw [isRegularAddPencil_iff, addPencilDet_fromBlocks_zero₁₂, mul_ne_zero_iff,
    ← isRegularAddPencil_iff, ← isRegularAddPencil_iff]

/-- Over a nontrivial commutative ring, if `A` is invertible then `(A, B)` is regular. -/
theorem isRegularAddPencil_of_isUnit_left [Fintype n] [DecidableEq n] [CommRing R] [Nontrivial R]
    {A : Matrix n n R} (hA : IsUnit A) (B : Matrix n n R) : IsRegularAddPencil A B := by
  rw [isRegularAddPencil_iff]
  intro h0
  have hdet : A.det = 0 := by rw [← coeff_addPencilDet_zero A B, h0, Polynomial.coeff_zero]
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero hdet

/-- Over a nontrivial commutative ring, if `B` is invertible then `(A, B)` is regular. -/
theorem isRegularAddPencil_of_isUnit_right [Fintype n] [DecidableEq n] [CommRing R] [Nontrivial R]
    (A : Matrix n n R) {B : Matrix n n R} (hB : IsUnit B) : IsRegularAddPencil A B :=
  (isRegularAddPencil_of_isUnit_left hB A).swap

/-- Over a nontrivial commutative ring, if `A + z • B` is invertible for some `z : R`, then
`(A, B)` is regular. -/
theorem isRegularAddPencil_of_isUnit_eval [Fintype n] [DecidableEq n] [CommRing R] [Nontrivial R]
    {A B : Matrix n n R} {z : R} (hz : IsUnit (A + z • B)) : IsRegularAddPencil A B := by
  rw [isRegularAddPencil_iff]
  intro h0
  have hdet : (A + z • B).det = 0 := by rw [← eval_addPencilDet A B z, h0, Polynomial.eval_zero]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hz).ne_zero hdet

end CommRing

/-! ### Extended eigenvalues, algebraic multiplicities, and extended spectrum over fields -/

section Field

variable {m n K L : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Field K] [Field L]

/-- Over an infinite field `K`, every regular pencil `(A, B)` admits a scalar `z₀ : K` such that
`A + z₀ • B` is invertible. -/
theorem IsRegularAddPencil.exists_isUnit_eval [Infinite K] {A B : Matrix n n K}
    (h : IsRegularAddPencil A B) : ∃ z₀ : K, IsUnit (A + z₀ • B) := by
  classical
  obtain ⟨z₀, hz₀⟩ := Infinite.exists_notMem_finset (addPencilDet A B).roots.toFinset
  refine ⟨z₀, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  rw [← eval_addPencilDet]
  exact fun heval ↦ hz₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr heval))

/-- Over an infinite field `K`, any two regular pencils `(A₁, B₁)` and `(A₂, B₂)` admit a common
scalar `z₀ : K` at which both `A₁ + z₀ • B₁` and `A₂ + z₀ • B₂` are invertible. -/
theorem IsRegularAddPencil.exists_isUnit_eval_pair [Infinite K]
    {A₁ B₁ : Matrix m m K} {A₂ B₂ : Matrix n n K}
    (h₁ : IsRegularAddPencil A₁ B₁) (h₂ : IsRegularAddPencil A₂ B₂) :
    ∃ z₀ : K, IsUnit (A₁ + z₀ • B₁) ∧ IsUnit (A₂ + z₀ • B₂) := by
  classical
  obtain ⟨z₀, hz₀⟩ := Infinite.exists_notMem_finset
    ((addPencilDet A₁ B₁).roots + (addPencilDet A₂ B₂).roots).toFinset
  rw [Multiset.mem_toFinset, Multiset.mem_add, not_or] at hz₀
  refine ⟨z₀,
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  · rw [← eval_addPencilDet]; exact fun heval ↦ hz₀.1 ((Polynomial.mem_roots h₁).mpr heval)
  · rw [← eval_addPencilDet]; exact fun heval ↦ hz₀.2 ((Polynomial.mem_roots h₂).mpr heval)

/-- Field homomorphisms preserve regularity of additive matrix pencils in both directions. -/
@[grind =]
theorem isRegularAddPencil_map_iff (f : K →+* L) {A B : Matrix n n K} :
    IsRegularAddPencil (A.map f) (B.map f) ↔ IsRegularAddPencil A B := by
  rw [isRegularAddPencil_iff, isRegularAddPencil_iff, ← addPencilDet_map,
    Polynomial.map_ne_zero_iff f.injective]

/-- Complexification `Matrix.map Complex.ofReal` preserves regularity of real matrix pencils. -/
@[grind =]
theorem isRegularAddPencil_map_ofReal_iff {A B : Matrix n n ℝ} :
    IsRegularAddPencil (A.map Complex.ofReal) (B.map Complex.ofReal) ↔ IsRegularAddPencil A B :=
  isRegularAddPencil_map_iff Complex.ofRealHom

/-- A point `z : OnePoint K` is an extended eigenvalue of `(A, B)` if `B.det = 0` when `z = ∞`
and `(A + lam • B).det = 0` when `z = (lam : K)`. -/
def IsAddPencilEigenvalue (A B : Matrix n n K) (z : OnePoint K) : Prop :=
  OnePoint.elim z (B.det = 0) fun lam ↦ (A + lam • B).det = 0

/-- Definitional expansion of `Matrix.IsAddPencilEigenvalue`. -/
theorem isAddPencilEigenvalue_def (A B : Matrix n n K) (z : OnePoint K) :
    IsAddPencilEigenvalue A B z =
      OnePoint.elim z (B.det = 0) (fun lam ↦ (A + lam • B).det = 0) := rfl

@[simp, grind =]
theorem isAddPencilEigenvalue_infty (A B : Matrix n n K) :
    IsAddPencilEigenvalue A B ∞ ↔ B.det = 0 := Iff.rfl

@[simp, grind =]
theorem isAddPencilEigenvalue_coe (A B : Matrix n n K) (lam : K) :
    IsAddPencilEigenvalue A B (lam : OnePoint K) ↔ (A + lam • B).det = 0 := Iff.rfl

/-- `0` is an extended eigenvalue of `(A, B)` if and only if `A.det = 0`. -/
theorem isAddPencilEigenvalue_zero (A B : Matrix n n K) :
    IsAddPencilEigenvalue A B ((0 : K) : OnePoint K) ↔ A.det = 0 := by simp

/-- Algebraic multiplicity of `z : OnePoint K` as an extended eigenvalue of `(A, B)`: zero if
`(A, B)` is singular, `(addPencilDet A B).rootMultiplicity lam` at finite `z = lam`, and the
degree deficiency `Fintype.card n - (addPencilDet A B).natDegree` at `z = ∞`. -/
noncomputable def addPencilMult (A B : Matrix n n K) (z : OnePoint K) : ℕ :=
  @ite _ (addPencilDet A B = 0) (Classical.propDecidable _) 0
    (OnePoint.elim z (Fintype.card n - (addPencilDet A B).natDegree)
      fun lam ↦ (addPencilDet A B).rootMultiplicity lam)

/-- Definitional expansion of `Matrix.addPencilMult`. -/
theorem addPencilMult_def (A B : Matrix n n K) (z : OnePoint K) :
    addPencilMult A B z =
      @ite _ (addPencilDet A B = 0) (Classical.propDecidable _) 0
        (OnePoint.elim z (Fintype.card n - (addPencilDet A B).natDegree)
          fun lam ↦ (addPencilDet A B).rootMultiplicity lam) := rfl

/-- For a singular pencil `(A, B)`, `addPencilMult A B z` is `0` by convention. -/
theorem addPencilMult_of_not_isRegularAddPencil {A B : Matrix n n K}
    (h : ¬IsRegularAddPencil A B) (z : OnePoint K) : addPencilMult A B z = 0 := by
  rw [isRegularAddPencil_iff, not_not] at h
  simp [addPencilMult_def, h]

/-- For a regular pencil `(A, B)`, the algebraic multiplicity at `∞` is
`Fintype.card n - (addPencilDet A B).natDegree`. -/
@[grind =]
theorem IsRegularAddPencil.addPencilMult_infty {A B : Matrix n n K} (h : IsRegularAddPencil A B) :
    addPencilMult A B ∞ = Fintype.card n - (addPencilDet A B).natDegree := by
  have hp : addPencilDet A B ≠ 0 := h
  simp [addPencilMult_def, hp]

/-- For a regular pencil `(A, B)`, the algebraic multiplicity at finite `(lam : K)` equals
`(addPencilDet A B).rootMultiplicity lam`. -/
@[grind =]
theorem IsRegularAddPencil.addPencilMult_coe {A B : Matrix n n K}
    (h : IsRegularAddPencil A B) (lam : K) :
    addPencilMult A B (lam : OnePoint K) = (addPencilDet A B).rootMultiplicity lam := by
  have hp : addPencilDet A B ≠ 0 := h
  simp [addPencilMult_def, hp]

/-- Extended eigenvalue multiset $\Lambda(A, B)$ in `OnePoint K`: empty (`0`) if `(A, B)` is
singular, and otherwise the finite roots of `addPencilDet A B` in `K` (with algebraic
multiplicity) together with `Fintype.card n - (addPencilDet A B).natDegree` copies of `∞`. -/
noncomputable def addPencilSpectrum (A B : Matrix n n K) : Multiset (OnePoint K) :=
  @ite _ (addPencilDet A B = 0) (Classical.propDecidable _) 0
    ((addPencilDet A B).roots.map (fun lam : K ↦ (lam : OnePoint K)) +
      Multiset.replicate (Fintype.card n - (addPencilDet A B).natDegree) ∞)

/-- Definitional expansion of `Matrix.addPencilSpectrum`. -/
theorem addPencilSpectrum_def (A B : Matrix n n K) :
    addPencilSpectrum A B =
      @ite _ (addPencilDet A B = 0) (Classical.propDecidable _) 0
        ((addPencilDet A B).roots.map (fun lam : K ↦ (lam : OnePoint K)) +
          Multiset.replicate (Fintype.card n - (addPencilDet A B).natDegree) ∞) := rfl

/-- For a singular pencil `(A, B)`, `addPencilSpectrum A B` is `0`. -/
theorem addPencilSpectrum_of_not_isRegularAddPencil {A B : Matrix n n K}
    (h : ¬IsRegularAddPencil A B) : addPencilSpectrum A B = 0 := by
  rw [isRegularAddPencil_iff, not_not] at h
  simp [addPencilSpectrum_def, h]

/-- Explicit decomposition of `addPencilSpectrum A B` into finite roots and copies of `∞` when
`(A, B)` is regular. -/
theorem IsRegularAddPencil.addPencilSpectrum_eq {A B : Matrix n n K}
    (h : IsRegularAddPencil A B) :
    addPencilSpectrum A B =
      (addPencilDet A B).roots.map (fun lam : K ↦ (lam : OnePoint K)) +
        Multiset.replicate (Fintype.card n - (addPencilDet A B).natDegree) ∞ := by
  have hp : addPencilDet A B ≠ 0 := h
  simp [addPencilSpectrum_def, hp]

/-- For a regular pencil `(A, B)` over a field `K`, a point `z : OnePoint K` is an extended
eigenvalue if and only if `0 < addPencilMult A B z`. -/
theorem IsRegularAddPencil.isAddPencilEigenvalue_iff_addPencilMult_pos
    {A B : Matrix n n K} (h : IsRegularAddPencil A B) (z : OnePoint K) :
    IsAddPencilEigenvalue A B z ↔ 0 < addPencilMult A B z := by
  cases z with
  | infty =>
    rw [isAddPencilEigenvalue_infty, h.addPencilMult_infty, ← coeff_addPencilDet_card A B,
      Nat.sub_pos_iff_lt]
    have hle := natDegree_addPencilDet_le A B
    refine ⟨fun hcoeff ↦ lt_of_le_of_ne hle fun heq ↦ ?_, Polynomial.coeff_eq_zero_of_natDegree_lt⟩
    have hlead : (addPencilDet A B).leadingCoeff = 0 := by
      rw [← Polynomial.coeff_natDegree, heq, hcoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr h hlead
  | coe lam =>
    rw [isAddPencilEigenvalue_coe, h.addPencilMult_coe, ← eval_addPencilDet,
      Polynomial.rootMultiplicity_pos h, Polynomial.IsRoot.def]

/-- For a regular pencil `(A, B)`, `0` has positive multiplicity if and only if `A.det = 0`. -/
theorem IsRegularAddPencil.addPencilMult_zero_pos_iff {A B : Matrix n n K}
    (h : IsRegularAddPencil A B) :
    0 < addPencilMult A B ((0 : K) : OnePoint K) ↔ A.det = 0 := by
  rw [← h.isAddPencilEigenvalue_iff_addPencilMult_pos, isAddPencilEigenvalue_zero]

/-- For a regular pencil `(A, B)`, `∞` has positive multiplicity if and only if `B.det = 0`. -/
theorem IsRegularAddPencil.addPencilMult_infty_pos_iff {A B : Matrix n n K}
    (h : IsRegularAddPencil A B) : 0 < addPencilMult A B ∞ ↔ B.det = 0 := by
  rw [← h.isAddPencilEigenvalue_iff_addPencilMult_pos, isAddPencilEigenvalue_infty]

/-! ### Polynomial reflection helpers and reciprocal multiplicity symmetry -/

private theorem rootMultiplicity_reflect_zero {N : ℕ} {p : K[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ N) :
    (Polynomial.reflect N p).rootMultiplicity 0 = N - p.natDegree := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
  apply le_antisymm
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le N p.natDegree),
      Nat.sub_sub_self hdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  · by_contra! hlt
    have hrefl : Polynomial.reflect N p ≠ 0 := Polynomial.reflect_eq_zero_iff.not.mpr hp
    have htr : (Polynomial.reflect N p).coeff (Polynomial.reflect N p).natTrailingDegree ≠ 0 :=
      Polynomial.trailingCoeff_ne_zero.mpr hrefl
    have hi_le : (Polynomial.reflect N p).natTrailingDegree ≤ N :=
      hlt.le.trans (Nat.sub_le N p.natDegree)
    have hdeg_lt : p.natDegree < N - (Polynomial.reflect N p).natTrailingDegree := by omega
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le hi_le,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt] at htr
    exact htr rfl

private theorem reflect_X_sub_C_pow (lam : K) (hlam : lam ≠ 0) (m : ℕ) :
    Polynomial.reflect m ((Polynomial.X - Polynomial.C lam) ^ m) =
      Polynomial.C ((-lam) ^ m) * (Polynomial.X - Polynomial.C lam⁻¹) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ((Polynomial.X - Polynomial.C lam : K[X]) ^ m).natDegree ≤ m := by
      rw [Polynomial.natDegree_pow' (by simp)]; simp
    have h2 : (Polynomial.X - Polynomial.C lam : K[X]).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_X_sub_C]
    rw [pow_succ, Polynomial.reflect_mul _ _ h1 h2, ih]
    have href1 : Polynomial.reflect 1 (Polynomial.X - Polynomial.C lam) =
        Polynomial.C (-lam) * (Polynomial.X - Polynomial.C lam⁻¹) := by
      rw [Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one,
        mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hlam, Polynomial.C_neg,
        Polynomial.C_neg, Polynomial.C_1]
      ring
    rw [href1, pow_succ, Polynomial.C_mul]
    ring

private theorem le_rootMultiplicity_reflect_inv {N : ℕ} {p : K[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ N) {lam : K} (hlam : lam ≠ 0) :
    p.rootMultiplicity lam ≤ (Polynomial.reflect N p).rootMultiplicity lam⁻¹ := by
  set m := p.rootMultiplicity lam
  obtain ⟨g, hg⟩ := Polynomial.pow_rootMultiplicity_dvd p lam
  have hxm_ne : (Polynomial.X - Polynomial.C lam) ^ m ≠ 0 :=
    pow_ne_zero m (Polynomial.X_sub_C_ne_zero lam)
  have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hp)
  have hxm_deg : ((Polynomial.X - Polynomial.C lam) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow' (by simp), Polynomial.natDegree_X_sub_C, mul_one]
  have hp_deg : p.natDegree = m + g.natDegree := by
    rw [hg, Polynomial.natDegree_mul hxm_ne hg_ne, hxm_deg]
  have hm_le : m ≤ N := by omega
  have hg_deg : g.natDegree ≤ N - m := by omega
  have hrefl_ne : Polynomial.reflect N p ≠ 0 := Polynomial.reflect_eq_zero_iff.not.mpr hp
  rw [Polynomial.le_rootMultiplicity_iff hrefl_ne]
  have hN : N = m + (N - m) := (Nat.add_sub_of_le hm_le).symm
  rw [hN, hg, Polynomial.reflect_mul _ _ hxm_deg.le hg_deg, reflect_X_sub_C_pow lam hlam m]
  exact ⟨Polynomial.C ((-lam) ^ m) * Polynomial.reflect (N - m) g, by ring⟩

private theorem rootMultiplicity_reflect_inv {N : ℕ} {p : K[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ N) {lam : K} (hlam : lam ≠ 0) :
    (Polynomial.reflect N p).rootMultiplicity lam⁻¹ = p.rootMultiplicity lam := by
  apply le_antisymm
  · have hrefl_ne : Polynomial.reflect N p ≠ 0 := Polynomial.reflect_eq_zero_iff.not.mpr hp
    have hrefl_deg : (Polynomial.reflect N p).natDegree ≤ N :=
      Polynomial.natDegree_reflect_le.trans (max_le le_rfl hdeg)
    simpa [inv_inv] using le_rootMultiplicity_reflect_inv hrefl_ne hrefl_deg (inv_ne_zero hlam)
  · exact le_rootMultiplicity_reflect_inv hp hdeg hlam

/-- Reciprocal multiplicity symmetry: for any regular pencil `(A, B)` over a field `K` and any
`z : OnePoint K`, `addPencilMult A B z = addPencilMult B A (OnePoint.reciprocal z)`. -/
theorem IsRegularAddPencil.addPencilMult_eq_swap_reciprocal
    {A B : Matrix n n K} (h : IsRegularAddPencil A B) (z : OnePoint K) :
    addPencilMult A B z = addPencilMult B A (OnePoint.reciprocal z) := by
  have hBA : IsRegularAddPencil B A := h.swap
  cases z with
  | infty =>
    rw [OnePoint.reciprocal_infty, h.addPencilMult_infty, hBA.addPencilMult_coe,
      ← reflect_addPencilDet A B,
      rootMultiplicity_reflect_zero h (natDegree_addPencilDet_le A B)]
  | coe lam =>
    by_cases hlam : lam = 0
    · subst hlam
      rw [OnePoint.reciprocal_zero, h.addPencilMult_coe, hBA.addPencilMult_infty,
        ← reflect_addPencilDet B A,
        rootMultiplicity_reflect_zero hBA (natDegree_addPencilDet_le B A)]
    · rw [OnePoint.reciprocal_coe_of_ne_zero hlam, h.addPencilMult_coe, hBA.addPencilMult_coe,
        ← reflect_addPencilDet A B,
        rootMultiplicity_reflect_inv h (natDegree_addPencilDet_le A B) hlam]

@[simp, grind =]
theorem addPencilMult_transpose (A B : Matrix n n K) (z : OnePoint K) :
    addPencilMult Aᵀ Bᵀ z = addPencilMult A B z := by
  rw [addPencilMult_def, addPencilMult_def, addPencilDet_transpose]

/-- For every transpose-palindromic pencil `(M, Mᵀ)` over a field `K`, algebraic multiplicity is
invariant under `OnePoint.reciprocal`. -/
@[simp, grind =]
theorem addPencilMult_tPalindromic_reciprocal (M : Matrix n n K) (z : OnePoint K) :
    addPencilMult M Mᵀ (OnePoint.reciprocal z) = addPencilMult M Mᵀ z := by
  by_cases h : IsRegularAddPencil M Mᵀ
  · rw [h.addPencilMult_eq_swap_reciprocal, ← addPencilMult_transpose Mᵀ M, transpose_transpose,
      OnePoint.reciprocal_apply_reciprocal]
  · rw [addPencilMult_of_not_isRegularAddPencil h, addPencilMult_of_not_isRegularAddPencil h]

/-- Field-homomorphism invariance of `addPencilMult` along `OnePoint.map f`. -/
@[simp, grind =]
theorem addPencilMult_map (f : K →+* L) (A B : Matrix n n K) (z : OnePoint K) :
    addPencilMult (A.map f) (B.map f) (OnePoint.map f z) = addPencilMult A B z := by
  by_cases h : IsRegularAddPencil A B
  · have hf : IsRegularAddPencil (A.map f) (B.map f) := (isRegularAddPencil_map_iff f).mpr h
    cases z with
    | infty =>
      rw [OnePoint.map_infty, hf.addPencilMult_infty, h.addPencilMult_infty,
        ← addPencilDet_map, Polynomial.natDegree_map_eq_of_injective f.injective]
    | coe lam =>
      rw [OnePoint.map_some, hf.addPencilMult_coe, h.addPencilMult_coe,
        ← addPencilDet_map, ← Polynomial.eq_rootMultiplicity_map f.injective]
  · have hf : ¬IsRegularAddPencil (A.map f) (B.map f) := by rwa [isRegularAddPencil_map_iff]
    rw [addPencilMult_of_not_isRegularAddPencil hf, addPencilMult_of_not_isRegularAddPencil h]

/-! ### Extended eigenvalue multiset calculus and algebraically closed completeness -/

/-- Over any field `K`, the multiplicity of `z : OnePoint K` in `addPencilSpectrum A B` equals
`addPencilMult A B z`. -/
@[simp, grind =]
theorem count_addPencilSpectrum [DecidableEq (OnePoint K)]
    (A B : Matrix n n K) (z : OnePoint K) :
    (addPencilSpectrum A B).count z = addPencilMult A B z := by
  classical
  by_cases h : IsRegularAddPencil A B
  · rw [h.addPencilSpectrum_eq, Multiset.count_add]
    cases z with
    | infty =>
      have hnotMem : (∞ : OnePoint K) ∉
          (addPencilDet A B).roots.map (fun lam : K ↦ (lam : OnePoint K)) := by simp
      rw [Multiset.count_eq_zero.mpr hnotMem, zero_add, Multiset.count_replicate_self,
        h.addPencilMult_infty]
    | coe lam =>
      have hrep : (Multiset.replicate (Fintype.card n - (addPencilDet A B).natDegree)
          (∞ : OnePoint K)).count (lam : OnePoint K) = 0 := by simp [Multiset.count_replicate]
      rw [hrep, add_zero, Multiset.count_map_eq_count' _ _ OnePoint.coe_injective,
        Polynomial.count_roots, h.addPencilMult_coe]
  · rw [addPencilSpectrum_of_not_isRegularAddPencil h, Multiset.count_zero,
      addPencilMult_of_not_isRegularAddPencil h]

/-- For a regular pencil `(A, B)` over a field `K`, membership in `addPencilSpectrum A B` coincides
with `IsAddPencilEigenvalue A B`. -/
theorem IsRegularAddPencil.mem_addPencilSpectrum_iff {A B : Matrix n n K}
    (h : IsRegularAddPencil A B) (z : OnePoint K) :
    z ∈ addPencilSpectrum A B ↔ IsAddPencilEigenvalue A B z := by
  classical
  rw [← Multiset.count_pos, count_addPencilSpectrum,
    h.isAddPencilEigenvalue_iff_addPencilMult_pos]

/-- Over an algebraically closed field `K`, the extended eigenvalue multiset of any regular pencil
`(A, B)` on `n` has total cardinality `Fintype.card n`. -/
theorem IsRegularAddPencil.card_addPencilSpectrum [IsAlgClosed K] {A B : Matrix n n K}
    (h : IsRegularAddPencil A B) :
    (addPencilSpectrum A B).card = Fintype.card n := by
  rw [h.addPencilSpectrum_eq, Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
    IsAlgClosed.card_roots_eq_natDegree]
  exact Nat.add_sub_of_le (natDegree_addPencilDet_le A B)

/-- Over an algebraically closed field `K`, every regular pencil on a nonempty finite index set
`n` possesses at least one extended eigenvalue. -/
theorem IsRegularAddPencil.exists_isAddPencilEigenvalue [IsAlgClosed K] [Nonempty n]
    {A B : Matrix n n K} (h : IsRegularAddPencil A B) :
    ∃ z : OnePoint K, IsAddPencilEigenvalue A B z := by
  have hpos : 0 < (addPencilSpectrum A B).card :=
    h.card_addPencilSpectrum ▸ Fintype.card_pos
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  exact ⟨z, (h.mem_addPencilSpectrum_iff z).mp hz⟩

/-- Simultaneous transposition preserves `addPencilSpectrum`. -/
@[simp, grind =]
theorem addPencilSpectrum_transpose (A B : Matrix n n K) :
    addPencilSpectrum Aᵀ Bᵀ = addPencilSpectrum A B := by
  classical ext z; simp

/-- Strict equivalence by invertible matrices `P` and `Q` preserves `addPencilSpectrum`. -/
theorem addPencilSpectrum_mul_mul {P Q A B : Matrix n n K} (hP : IsUnit P) (hQ : IsUnit Q) :
    addPencilSpectrum (P * A * Q) (P * B * Q) = addPencilSpectrum A B := by
  by_cases h : IsRegularAddPencil A B
  · have hPQ : IsRegularAddPencil (P * A * Q) (P * B * Q) := h.mul_mul hP hQ
    have hc : P.det * Q.det ≠ 0 :=
      mul_ne_zero ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
        ((Matrix.isUnit_iff_isUnit_det Q).mp hQ).ne_zero
    rw [hPQ.addPencilSpectrum_eq, h.addPencilSpectrum_eq, addPencilDet_mul_mul,
      Polynomial.roots_C_mul _ hc, Polynomial.natDegree_C_mul hc]
  · have hPQ : ¬IsRegularAddPencil (P * A * Q) (P * B * Q) := by
      rwa [isRegularAddPencil_mul_mul_iff hP hQ]
    rw [addPencilSpectrum_of_not_isRegularAddPencil hPQ,
      addPencilSpectrum_of_not_isRegularAddPencil h]

/-- Row and column reindexing by equivalences `e₁, e₂ : m ≃ n` preserves `addPencilSpectrum`. -/
theorem addPencilSpectrum_reindex (e₁ e₂ : m ≃ n) (A B : Matrix m m K) :
    addPencilSpectrum (A.reindex e₁ e₂) (B.reindex e₁ e₂) = addPencilSpectrum A B := by
  by_cases h : IsRegularAddPencil A B
  · have he : IsRegularAddPencil (A.reindex e₁ e₂) (B.reindex e₁ e₂) := h.reindex e₁ e₂
    have hs : ((Equiv.Perm.sign (e₂.trans e₁.symm) : ℤ) : K) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (e₂.trans e₁.symm)) with h1 | h1 <;> simp [h1]
    have hdet : addPencilDet (A.reindex e₁ e₂) (B.reindex e₁ e₂) =
        Polynomial.C ((Equiv.Perm.sign (e₂.trans e₁.symm) : ℤ) : K) * addPencilDet A B := by
      rw [addPencilDet_reindex, Polynomial.C_eq_intCast]
    rw [he.addPencilSpectrum_eq, h.addPencilSpectrum_eq, hdet,
      Polynomial.roots_C_mul _ hs, Polynomial.natDegree_C_mul hs, Fintype.card_congr e₁]
  · have he : ¬IsRegularAddPencil (A.reindex e₁ e₂) (B.reindex e₁ e₂) := by
      rwa [isRegularAddPencil_reindex_iff]
    rw [addPencilSpectrum_of_not_isRegularAddPencil he,
      addPencilSpectrum_of_not_isRegularAddPencil h]

/-- Block upper-triangular additivity of `addPencilSpectrum` for regular diagonal blocks. -/
theorem addPencilSpectrum_fromBlocks_zero₂₁
    {A₁₁ : Matrix m m K} (A₁₂ : Matrix m n K) {A₂₂ : Matrix n n K}
    {B₁₁ : Matrix m m K} (B₁₂ : Matrix m n K) {B₂₂ : Matrix n n K}
    (h₁ : IsRegularAddPencil A₁₁ B₁₁) (h₂ : IsRegularAddPencil A₂₂ B₂₂) :
    addPencilSpectrum (fromBlocks A₁₁ A₁₂ 0 A₂₂) (fromBlocks B₁₁ B₁₂ 0 B₂₂) =
      addPencilSpectrum A₁₁ B₁₁ + addPencilSpectrum A₂₂ B₂₂ := by
  have hfb : IsRegularAddPencil (fromBlocks A₁₁ A₁₂ 0 A₂₂) (fromBlocks B₁₁ B₁₂ 0 B₂₂) :=
    isRegularAddPencil_fromBlocks_zero₂₁_iff.mpr ⟨h₁, h₂⟩
  have hmul_ne : addPencilDet A₁₁ B₁₁ * addPencilDet A₂₂ B₂₂ ≠ 0 := mul_ne_zero h₁ h₂
  have hd₁ := natDegree_addPencilDet_le A₁₁ B₁₁
  have hd₂ := natDegree_addPencilDet_le A₂₂ B₂₂
  have hsub :
      Fintype.card (m ⊕ n) - (addPencilDet A₁₁ B₁₁ * addPencilDet A₂₂ B₂₂).natDegree =
        (Fintype.card m - (addPencilDet A₁₁ B₁₁).natDegree) +
          (Fintype.card n - (addPencilDet A₂₂ B₂₂).natDegree) := by
    rw [Fintype.card_sum, Polynomial.natDegree_mul h₁ h₂]; omega
  rw [hfb.addPencilSpectrum_eq, h₁.addPencilSpectrum_eq, h₂.addPencilSpectrum_eq,
    addPencilDet_fromBlocks_zero₂₁, Polynomial.roots_mul hmul_ne, Multiset.map_add,
    hsub, Multiset.replicate_add]
  abel

/-- Dot-notation block upper-triangular additivity of `addPencilSpectrum` from regularity of the
block matrix pencil. -/
theorem IsRegularAddPencil.addPencilSpectrum_fromBlocks_zero₂₁
    {A₁₁ : Matrix m m K} {A₁₂ : Matrix m n K} {A₂₂ : Matrix n n K}
    {B₁₁ : Matrix m m K} {B₁₂ : Matrix m n K} {B₂₂ : Matrix n n K}
    (h : IsRegularAddPencil (fromBlocks A₁₁ A₁₂ 0 A₂₂) (fromBlocks B₁₁ B₁₂ 0 B₂₂)) :
    addPencilSpectrum (fromBlocks A₁₁ A₁₂ 0 A₂₂) (fromBlocks B₁₁ B₁₂ 0 B₂₂) =
      addPencilSpectrum A₁₁ B₁₁ + addPencilSpectrum A₂₂ B₂₂ := by
  rcases isRegularAddPencil_fromBlocks_zero₂₁_iff.mp h with ⟨h₁, h₂⟩
  exact Matrix.addPencilSpectrum_fromBlocks_zero₂₁ A₁₂ B₁₂ h₁ h₂

/-- Block lower-triangular additivity of `addPencilSpectrum` for regular diagonal blocks. -/
theorem addPencilSpectrum_fromBlocks_zero₁₂
    {A₁₁ : Matrix m m K} (A₂₁ : Matrix n m K) {A₂₂ : Matrix n n K}
    {B₁₁ : Matrix m m K} (B₂₁ : Matrix n m K) {B₂₂ : Matrix n n K}
    (h₁ : IsRegularAddPencil A₁₁ B₁₁) (h₂ : IsRegularAddPencil A₂₂ B₂₂) :
    addPencilSpectrum (fromBlocks A₁₁ 0 A₂₁ A₂₂) (fromBlocks B₁₁ 0 B₂₁ B₂₂) =
      addPencilSpectrum A₁₁ B₁₁ + addPencilSpectrum A₂₂ B₂₂ := by
  rw [← addPencilSpectrum_transpose (fromBlocks A₁₁ 0 A₂₁ A₂₂),
    fromBlocks_transpose, fromBlocks_transpose, transpose_zero,
    addPencilSpectrum_fromBlocks_zero₂₁ A₂₁ᵀ B₂₁ᵀ h₁.transpose h₂.transpose,
    addPencilSpectrum_transpose, addPencilSpectrum_transpose]

/-- Dot-notation block lower-triangular additivity of `addPencilSpectrum` from regularity of the
block matrix pencil. -/
theorem IsRegularAddPencil.addPencilSpectrum_fromBlocks_zero₁₂
    {A₁₁ : Matrix m m K} {A₂₁ : Matrix n m K} {A₂₂ : Matrix n n K}
    {B₁₁ : Matrix m m K} {B₂₁ : Matrix n m K} {B₂₂ : Matrix n n K}
    (h : IsRegularAddPencil (fromBlocks A₁₁ 0 A₂₁ A₂₂) (fromBlocks B₁₁ 0 B₂₁ B₂₂)) :
    addPencilSpectrum (fromBlocks A₁₁ 0 A₂₁ A₂₂) (fromBlocks B₁₁ 0 B₂₁ B₂₂) =
      addPencilSpectrum A₁₁ B₁₁ + addPencilSpectrum A₂₂ B₂₂ := by
  rcases isRegularAddPencil_fromBlocks_zero₁₂_iff.mp h with ⟨h₁, h₂⟩
  exact Matrix.addPencilSpectrum_fromBlocks_zero₁₂ A₂₁ B₂₁ h₁ h₂

/-- Pushing forward `addPencilSpectrum A B` by `OnePoint.reciprocal` swaps the pencil factors to
`addPencilSpectrum B A`. -/
@[simp, grind =]
theorem map_reciprocal_addPencilSpectrum (A B : Matrix n n K) :
    (addPencilSpectrum A B).map OnePoint.reciprocal = addPencilSpectrum B A := by
  classical
  ext z
  have hz : z = OnePoint.reciprocal (OnePoint.reciprocal z) :=
    (OnePoint.reciprocal_apply_reciprocal z).symm
  conv_lhs => rw [hz]
  rw [Multiset.count_map_eq_count' _ _ OnePoint.reciprocal.injective, count_addPencilSpectrum,
    count_addPencilSpectrum]
  by_cases h : IsRegularAddPencil A B
  · rw [h.addPencilMult_eq_swap_reciprocal, OnePoint.reciprocal_apply_reciprocal]
  · have hBA : ¬IsRegularAddPencil B A := by rwa [isRegularAddPencil_swap_iff]
    rw [addPencilMult_of_not_isRegularAddPencil h, addPencilMult_of_not_isRegularAddPencil hBA]

/-- For every transpose-palindromic pencil `(M, Mᵀ)`, `addPencilSpectrum M Mᵀ` is invariant under
pushforward by `OnePoint.reciprocal`. -/
@[grind =]
theorem map_reciprocal_addPencilSpectrum_tPalindromic (M : Matrix n n K) :
    (addPencilSpectrum M Mᵀ).map OnePoint.reciprocal = addPencilSpectrum M Mᵀ := by
  rw [map_reciprocal_addPencilSpectrum, ← addPencilSpectrum_transpose Mᵀ M, transpose_transpose]

/-- Pushing forward `addPencilSpectrum A B` by `OnePoint.conjOnePoint` conjugates the complex
matrix entries. -/
@[simp, grind =]
theorem map_conjOnePoint_addPencilSpectrum (A B : Matrix n n ℂ) :
    (addPencilSpectrum A B).map OnePoint.conjOnePoint =
      addPencilSpectrum (A.map (starRingEnd ℂ)) (B.map (starRingEnd ℂ)) := by
  classical
  ext z
  have hz : z = OnePoint.conjOnePoint (OnePoint.conjOnePoint z) :=
    (OnePoint.conjOnePoint_apply_conjOnePoint z).symm
  conv_lhs => rw [hz]
  rw [Multiset.count_map_eq_count' _ _ OnePoint.conjOnePoint.injective,
    count_addPencilSpectrum, count_addPencilSpectrum]
  conv_rhs => rw [hz, OnePoint.conjOnePoint_def]
  rw [addPencilMult_map (starRingEnd ℂ) A B (OnePoint.conjOnePoint z)]

/-- For real matrices `A, B : Matrix n n ℝ`, the complexified extended eigenvalue multiset
`addPencilSpectrum (A.map Complex.ofReal) (B.map Complex.ofReal)` is invariant under extended
complex conjugation `OnePoint.conjOnePoint`. -/
@[grind =]
theorem map_conjOnePoint_addPencilSpectrum_ofReal (A B : Matrix n n ℝ) :
    (addPencilSpectrum (A.map Complex.ofReal) (B.map Complex.ofReal)).map OnePoint.conjOnePoint =
      addPencilSpectrum (A.map Complex.ofReal) (B.map Complex.ofReal) := by
  rw [map_conjOnePoint_addPencilSpectrum]
  have hmap (M : Matrix n n ℝ) :
      (M.map Complex.ofReal).map (starRingEnd ℂ) = M.map Complex.ofReal := by ext i j; simp
  rw [hmap A, hmap B]

/-! ### Concrete `Fin 2` positive and negative benchmark witnesses -/

/-- Canonical $2 \times 2$ transpose-palindromic witness $E_{0,1} = \bigl[\begin{smallmatrix}
0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr]$ over `K`: both $M$ and $M^\top$ are singular, yet
$(M, M^\top)$ is regular with extended spectrum $\{0, \infty\}$. -/
def palindromicZeroInftyWitness (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional expansion of `Matrix.palindromicZeroInftyWitness`. -/
theorem palindromicZeroInftyWitness_def (K : Type*) [Zero K] [One K] :
    palindromicZeroInftyWitness K = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Canonical $2 \times 2$ nonzero singular transpose-palindromic witness
$E_{0,0} = \bigl[\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr]$. -/
def palindromicSingularWitness (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional expansion of `Matrix.palindromicSingularWitness`. -/
theorem palindromicSingularWitness_def (K : Type*) [Zero K] [One K] :
    palindromicSingularWitness K = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- The determinant polynomial of `(palindromicZeroInftyWitness K, ᵀ)` is `-X`. -/
@[simp, grind =]
theorem addPencilDet_palindromicZeroInftyWitness :
    addPencilDet (palindromicZeroInftyWitness K) (palindromicZeroInftyWitness K)ᵀ =
      -Polynomial.X := by
  rw [addPencilDet_def, Matrix.det_fin_two]
  simp [palindromicZeroInftyWitness]

/-- Although both `palindromicZeroInftyWitness K` and its transpose have determinant `0`, their
transpose-palindromic pencil is regular over every field `K`. -/
theorem isRegularAddPencil_palindromicZeroInftyWitness :
    IsRegularAddPencil (palindromicZeroInftyWitness K) (palindromicZeroInftyWitness K)ᵀ ∧
      (palindromicZeroInftyWitness K).det = 0 ∧
      (palindromicZeroInftyWitness K)ᵀ.det = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isRegularAddPencil_iff, addPencilDet_palindromicZeroInftyWitness, neg_ne_zero]
    exact Polynomial.X_ne_zero
  · simp [palindromicZeroInftyWitness, Matrix.det_fin_two]
  · simp [palindromicZeroInftyWitness, Matrix.det_fin_two]

/-- The extended eigenvalue multiset of `palindromicZeroInftyWitness K` is `{0, ∞}`, exhibiting
simultaneous eigenvalues at `0` and `∞` with multiplicity `1` each. -/
theorem addPencilSpectrum_palindromicZeroInftyWitness :
    addPencilSpectrum (palindromicZeroInftyWitness K) (palindromicZeroInftyWitness K)ᵀ =
      ({((0 : K) : OnePoint K), ∞} : Multiset (OnePoint K)) := by
  have hreg := (isRegularAddPencil_palindromicZeroInftyWitness (K := K)).1
  have hroots : (-Polynomial.X : K[X]).roots = {0} := by
    have hneg : (-Polynomial.X : K[X]) = Polynomial.C (-1 : K) * (Polynomial.X - Polynomial.C 0) :=
      by simp
    rw [hneg, Polynomial.roots_C_mul _ (neg_ne_zero.mpr one_ne_zero), Polynomial.roots_X_sub_C]
  rw [hreg.addPencilSpectrum_eq, addPencilDet_palindromicZeroInftyWitness, hroots]
  simp [Fintype.card_fin]

/-- Over `ℂ`, the single-element restriction `{0}` of
`addPencilSpectrum (palindromicZeroInftyWitness ℂ) (palindromicZeroInftyWitness ℂ)ᵀ` to
`OnePoint.openUnitDisk` is reciprocal-free, whereas the full spectrum `{0, ∞}` is not. -/
theorem not_isReciprocalFreeMultiset_palindromicZeroInftyWitness :
    OnePoint.IsReciprocalFreeMultiset ({((0 : ℂ) : OnePoint ℂ)} : Multiset (OnePoint ℂ)) ∧
      ¬OnePoint.IsReciprocalFreeMultiset
        (addPencilSpectrum (palindromicZeroInftyWitness ℂ) (palindromicZeroInftyWitness ℂ)ᵀ) := by
  refine ⟨by simp [OnePoint.isReciprocalFreeMultiset_iff], ?_⟩
  rw [addPencilSpectrum_palindromicZeroInftyWitness, OnePoint.isReciprocalFreeMultiset_iff]
  push Not
  exact ⟨((0 : ℂ) : OnePoint ℂ), by simp, by simp⟩

/-- Negative sharpness witness: `palindromicSingularWitness K` is nonzero, yet its
transpose-palindromic pencil is singular (`addPencilDet = 0`). -/
theorem not_isRegularAddPencil_palindromicSingularWitness :
    palindromicSingularWitness K ≠ 0 ∧
      ¬IsRegularAddPencil (palindromicSingularWitness K) (palindromicSingularWitness K)ᵀ := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h00 := congr_fun (congr_fun h0 0) 0
    simp [palindromicSingularWitness] at h00
  · rw [isRegularAddPencil_iff, not_not, addPencilDet_def, Matrix.det_fin_two]
    simp [palindromicSingularWitness]

end Field

end Matrix
