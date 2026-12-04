module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.AlgebraicGeometry.Chow.Basic

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Polish

/-!
# Nori's Chow Filtration, Griffiths Quotients, and Chow--Hilbert Loci

This module develops Nori's filtration on `TauCeti.AlgebraicGeometry.Chow.ChowGroup X d` for
locally Noetherian schemes, Griffiths and homological Nori quotients, relative-cohomology cycle
obstructions and infinite-order theorems, Chow--Hilbert incidence coverings, and the Baire
very-general fiber theorem:

1. **Nori filtrations and correspondence steps**: `NoriFiltration`, `NoriFiltration.map`,
   `NoriFiltration.comap`, `NoriFiltration.const`, `NoriFiltration.twoStep`,
   `correspondenceNoriStep`, `NoriFiltration.ofCorrespondences`, `correspondenceNoriStep_le_ker`,
   `GriffithsGroup`, and the surjective tower of quotients `NoriFiltration.HomQuotient`.
2. **Cohomological cycle obstructions and infinite order**: `notMem_step_of_subsingleton_rel`,
   `zsmul_notMem_step_of_subsingleton_rel`, `not_isOfFinAddOrder_homQuotientMk`,
   `not_isOfFinAddOrder_griffithsMk`, `HasNoriFiltrationRestriction`, and `HasAlgEquivRestriction`.
3. **Subgroup parameter loci, Chow--Hilbert coverings, and Baire dense general fibers**:
   `chowSubgroupLocus`, `IsClosedProperIncidence`, `HasChowHilbertCovering`,
   `HasCountableClosedCover`, `dense_compl_chowSubgroupLocus_of_interior_eq_empty`,
   `exists_notMem_of_baireSpace`, and concrete `[Nontrivial]` witnesses on `Spec ℚ`,
   `[0, 1] × ℝ`, and `ℝ \ ℚ` (`not_hasCountableClosedCover_irratChowSubgroupLocus`).

## Main declarations

* `NoriFiltration`, `NoriFiltration.map`, `NoriFiltration.comap`, `NoriFiltration.const`,
  `NoriFiltration.twoStep`, `correspondenceNoriStep`, `NoriFiltration.ofCorrespondences`,
  `correspondenceNoriStep_le_ker`
* `GriffithsGroup`, `griffithsMk`, `NoriFiltration.HomQuotient`,
  `NoriFiltration.homQuotientTransition`, `NoriFiltration.griffithsEquivHomQuotientZero`
* `notMem_step_of_subsingleton_rel`, `zsmul_notMem_step_of_subsingleton_rel`,
  `not_isOfFinAddOrder_homQuotientMk`, `not_isOfFinAddOrder_griffithsMk`,
  `HasNoriFiltrationRestriction`, `HasAlgEquivRestriction`
* `chowSubgroupLocus`, `IsClosedProperIncidence`, `HasChowHilbertCovering`,
  `HasCountableClosedCover`, `dense_compl_chowSubgroupLocus_of_interior_eq_empty`,
  `exists_notMem_of_baireSpace`, `not_hasCountableClosedCover_irratChowSubgroupLocus`
-/

public section

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

/-! ### Nori filtrations on Chow groups -/

/-- An increasing `ℕ`-indexed filtration of additive subgroups of `CH_d(X)` on a locally
Noetherian scheme `X`, anchored in degree `0` at `algEquiv`. -/
@[ext]
structure NoriFiltration (X : Scheme.{u}) [IsLocallyNoetherian X] (d : ℤ)
    (algEquiv : AddSubgroup (ChowGroup X d)) where
  /-- The `r`-th subgroup `A_r ≤ CH_d(X)` of the filtration. -/
  step : ℕ → AddSubgroup (ChowGroup X d)
  /-- The `0`-th step agrees with the anchor subgroup `algEquiv`. -/
  step_zero : step 0 = algEquiv
  /-- Consecutive steps satisfy `A_r ≤ A_{r + 1}`. -/
  mono_succ : ∀ r : ℕ, step r ≤ step (r + 1)

attribute [simp, grind =] NoriFiltration.step_zero

namespace NoriFiltration
section Basic
variable {X : Scheme.{u}} [IsLocallyNoetherian X] {d : ℤ}
  {algEquiv : AddSubgroup (ChowGroup X d)} (F : NoriFiltration X d algEquiv)

/-- A Nori filtration is monotone on `ℕ`: `r₁ ≤ r₂` implies `F.step r₁ ≤ F.step r₂`. -/
lemma mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : F.step r₁ ≤ F.step r₂ :=
  monotone_nat_of_le_succ F.mono_succ hr
/-- Every step of a Nori filtration contains the anchor subgroup `algEquiv`. -/
lemma algEquiv_le_step (r : ℕ) : algEquiv ≤ F.step r := by
  simpa only [← F.step_zero] using F.mono (Nat.zero_le r)
/-- Monotonicity of membership across steps of a Nori filtration. -/
lemma mem_step_of_le {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {z : ChowGroup X d} (hz : z ∈ F.step r₁) :
    z ∈ F.step r₂ := F.mono hr hz
/-- Every element of `algEquiv` belongs to `F.step r` for every `r : ℕ`. -/
lemma mem_step_of_mem_algEquiv (r : ℕ) {z : ChowGroup X d} (hz : z ∈ algEquiv) :
    z ∈ F.step r := F.algEquiv_le_step r hz

/-- Covariant pushforward of a Nori filtration along an additive homomorphism of Chow groups. -/
def map {X' : Scheme.{u}} [IsLocallyNoetherian X'] {d' : ℤ}
    (φ : ChowGroup X d →+ ChowGroup X' d') : NoriFiltration X' d' (algEquiv.map φ) where
  step r := (F.step r).map φ
  step_zero := by rw [F.step_zero]
  mono_succ r := AddSubgroup.map_mono (F.mono_succ r)
/-- The `r`-th step of `F.map φ` is `(F.step r).map φ`. -/
@[simp, grind =] lemma map_step {X' : Scheme.{u}} [IsLocallyNoetherian X'] {d' : ℤ}
    (φ : ChowGroup X d →+ ChowGroup X' d') (r : ℕ) : (F.map φ).step r = (F.step r).map φ := by rfl

end Basic

section Pullback
variable {X X' : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian X'] {d d' : ℤ}
  {algEquiv' : AddSubgroup (ChowGroup X' d')} (F' : NoriFiltration X' d' algEquiv')
  (φ : ChowGroup X d →+ ChowGroup X' d')

/-- Contravariant pullback of a Nori filtration along an additive homomorphism of Chow groups. -/
def comap : NoriFiltration X d (algEquiv'.comap φ) where
  step r := (F'.step r).comap φ
  step_zero := by rw [F'.step_zero]
  mono_succ r := AddSubgroup.comap_mono (F'.mono_succ r)
/-- The `r`-th step of `F'.comap φ` is `(F'.step r).comap φ`. -/
@[simp, grind =] lemma comap_step (r : ℕ) : (F'.comap φ).step r = (F'.step r).comap φ := by rfl
/-- Membership in `(F'.comap φ).step r` is equivalent to `φ z ∈ F'.step r`. -/
@[grind =] lemma mem_comap_step_iff (r : ℕ) (z : ChowGroup X d) :
    z ∈ (F'.comap φ).step r ↔ φ z ∈ F'.step r := by rfl

end Pullback

section Constructors
variable (X : Scheme.{u}) [IsLocallyNoetherian X] (d : ℤ) (algEquiv : AddSubgroup (ChowGroup X d))

/-- The constant Nori filtration with `step r = algEquiv` for all `r : ℕ`. -/
def const : NoriFiltration X d algEquiv where
  step _ := algEquiv
  step_zero := rfl
  mono_succ _ := le_rfl
/-- Every step of `NoriFiltration.const` equals the anchor subgroup `algEquiv`. -/
lemma const_step (r : ℕ) : (const X d algEquiv).step r = algEquiv := by rfl
/-- Every successor step of `NoriFiltration.const` equals `algEquiv`. -/
@[simp, grind =] lemma const_step_succ (r : ℕ) :
    (const X d algEquiv).step (r + 1) = algEquiv := by rfl

variable {X d}

/-- The two-step Nori filtration with `step 0 = algEquiv` and `step (r + 1) = topSub`. -/
def twoStep (topSub : AddSubgroup (ChowGroup X d)) (hle : algEquiv ≤ topSub) :
    NoriFiltration X d algEquiv where
  step | 0 => algEquiv | _ + 1 => topSub
  step_zero := rfl
  mono_succ | 0 => hle | _ + 1 => le_rfl
/-- Every successor step of `NoriFiltration.twoStep` equals `topSub`. -/
@[simp, grind =] lemma twoStep_step_succ (topSub : AddSubgroup (ChowGroup X d))
    (hle : algEquiv ≤ topSub) (r : ℕ) : (twoStep algEquiv topSub hle).step (r + 1) = topSub := by
  rfl

end Constructors
end NoriFiltration
/-! ### Correspondence-generated Nori steps and homological containment -/
section Correspondences
variable {X : Scheme.{u}} [IsLocallyNoetherian X] {d : ℤ} {ι : Type*} (lvl : ι → ℕ)
  {C H : ι → Type*} [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (H i)]
  (cl : ∀ i, C i →+ H i) (Γ : ∀ i, C i →+ ChowGroup X d)

/-- The `r`-th correspondence-generated Nori subgroup `∑_{lvl i ≤ r} Γ_i(ker cl_i)` in `CH_d(X)`. -/
def correspondenceNoriStep (r : ℕ) : AddSubgroup (ChowGroup X d) :=
  ⨆ (i : ι) (_ : lvl i ≤ r), (cl i).ker.map (Γ i)
/-- Unfolding of `correspondenceNoriStep` as a supremum over correspondences of level `≤ r`. -/
lemma correspondenceNoriStep_def (r : ℕ) :
    correspondenceNoriStep lvl cl Γ r = ⨆ (i : ι) (_ : lvl i ≤ r), (cl i).ker.map (Γ i) := by rfl
/-- At level `0`, `correspondenceNoriStep` is generated by correspondences of level `lvl i = 0`. -/
lemma correspondenceNoriStep_zero :
    correspondenceNoriStep lvl cl Γ 0 = ⨆ (i : ι) (_ : lvl i = 0), (cl i).ker.map (Γ i) := by
  simp only [correspondenceNoriStep_def, Nat.le_zero]
/-- Containment `correspondenceNoriStep lvl cl Γ r ≤ B` iff each `(cl i).ker.map (Γ i) ≤ B`. -/
@[simp, grind =] lemma correspondenceNoriStep_le_iff (r : ℕ) (B : AddSubgroup (ChowGroup X d)) :
    correspondenceNoriStep lvl cl Γ r ≤ B ↔ ∀ i : ι, lvl i ≤ r → (cl i).ker.map (Γ i) ≤ B := by
  simp [correspondenceNoriStep_def]
/-- Every piece `(cl i).ker.map (Γ i)` with `lvl i ≤ r` lies in `correspondenceNoriStep`. -/
lemma map_ker_le_correspondenceNoriStep {i : ι} {r : ℕ} (hi : lvl i ≤ r) :
    (cl i).ker.map (Γ i) ≤ correspondenceNoriStep lvl cl Γ r :=
  (correspondenceNoriStep_le_iff lvl cl Γ r _).mp le_rfl i hi
/-- If `lvl i ≤ r` and `cl i c = 0`, then `Γ i c` lies in `correspondenceNoriStep lvl cl Γ r`. -/
lemma apply_mem_correspondenceNoriStep {i : ι} {r : ℕ} (hi : lvl i ≤ r) {c : C i}
    (hc : cl i c = 0) : Γ i c ∈ correspondenceNoriStep lvl cl Γ r :=
  map_ker_le_correspondenceNoriStep lvl cl Γ hi (AddSubgroup.mem_map_of_mem (Γ i) hc)
/-- Correspondence-generated Nori steps are monotone in the level `r : ℕ`. -/
lemma correspondenceNoriStep_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    correspondenceNoriStep lvl cl Γ r₁ ≤ correspondenceNoriStep lvl cl Γ r₂ :=
  (correspondenceNoriStep_le_iff lvl cl Γ r₁ _).mpr fun _ hi ↦
    map_ker_le_correspondenceNoriStep lvl cl Γ (hi.trans hr)

/-- The Nori filtration on `CH_d(X)` generated by correspondences on `ker(cl i)`. -/
def NoriFiltration.ofCorrespondences :
    NoriFiltration X d (correspondenceNoriStep lvl cl Γ 0) where
  step := correspondenceNoriStep lvl cl Γ
  step_zero := rfl
  mono_succ r := correspondenceNoriStep_mono lvl cl Γ (Nat.le_succ r)
/-- The `r`-th step of `NoriFiltration.ofCorrespondences` is `correspondenceNoriStep lvl cl Γ r`. -/
lemma NoriFiltration.ofCorrespondences_step (r : ℕ) :
    (NoriFiltration.ofCorrespondences lvl cl Γ).step r = correspondenceNoriStep lvl cl Γ r := by rfl
/-- The `(r + 1)`-th step of `ofCorrespondences` is `correspondenceNoriStep lvl cl Γ (r + 1)`. -/
@[simp, grind =] lemma NoriFiltration.ofCorrespondences_step_succ (r : ℕ) :
    (NoriFiltration.ofCorrespondences lvl cl Γ).step (r + 1) =
      correspondenceNoriStep lvl cl Γ (r + 1) := by rfl

/-- If `clX : CH_d(X) →+ HX` intertwines each `Γ i` via `γ i : H i →+ HX`, then every
correspondence-generated Nori step lies in `ker(clX)`. -/
theorem correspondenceNoriStep_le_ker {HX : Type*} [AddCommGroup HX]
    (clX : ChowGroup X d →+ HX) (γ : ∀ i, H i →+ HX)
    (hγ : ∀ i : ι, clX.comp (Γ i) = (γ i).comp (cl i)) (r : ℕ) :
    correspondenceNoriStep lvl cl Γ r ≤ clX.ker := by
  rw [correspondenceNoriStep_le_iff]
  rintro i _ _ ⟨c, hc, rfl⟩
  have hcomm := DFunLike.congr_fun (hγ i) c
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hcomm
  rw [AddMonoidHom.mem_ker, hcomm, AddMonoidHom.mem_ker.mp hc, map_zero]

/-- Existential cohomological compatibility variant of `correspondenceNoriStep_le_ker`. -/
theorem correspondenceNoriStep_le_ker_of_exists {HX : Type*} [AddCommGroup HX]
    (clX : ChowGroup X d →+ HX) {r : ℕ}
    (hγ : ∀ i : ι, lvl i ≤ r → ∃ γ : H i →+ HX, clX.comp (Γ i) = γ.comp (cl i)) :
    correspondenceNoriStep lvl cl Γ r ≤ clX.ker := by
  rw [correspondenceNoriStep_le_iff]
  rintro i hi _ ⟨c, hc, rfl⟩
  obtain ⟨γ, hcomm⟩ := hγ i hi
  have hc' := DFunLike.congr_fun hcomm c
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hc'
  rw [AddMonoidHom.mem_ker, hc', AddMonoidHom.mem_ker.mp hc, map_zero]

end Correspondences
/-! ### Griffiths groups and homological Nori quotients -/
section Griffiths
variable {X : Scheme.{u}} [IsLocallyNoetherian X] {d : ℤ} {HX : Type*} [AddCommGroup HX]
  (clX : ChowGroup X d →+ HX) (algEquiv : AddSubgroup (ChowGroup X d))

/-- The Griffiths group `ker(clX) ⧸ (ker(clX) ∩ algEquiv)` of homologically trivial `d`-cycles. -/
def GriffithsGroup : Type _ := clX.ker ⧸ algEquiv.comap clX.ker.subtype

/-- Additive commutative group structure on `GriffithsGroup clX algEquiv`. -/
instance instAddCommGroupGriffithsGroup : AddCommGroup (GriffithsGroup clX algEquiv) :=
  inferInstanceAs (AddCommGroup (clX.ker ⧸ algEquiv.comap clX.ker.subtype))

/-- The canonical quotient homomorphism `ker(clX) →+ GriffithsGroup clX algEquiv`. -/
noncomputable def griffithsMk : clX.ker →+ GriffithsGroup clX algEquiv :=
  QuotientAddGroup.mk' (algEquiv.comap clX.ker.subtype)

/-- Every element of `GriffithsGroup clX algEquiv` is represented by a cycle in `ker(clX)`. -/
lemma griffithsMk_surjective : Function.Surjective (griffithsMk clX algEquiv) :=
  QuotientAddGroup.mk'_surjective _
/-- A cycle in `ker(clX)` vanishes in `GriffithsGroup` iff it lies in `algEquiv`. -/
@[simp, grind =] lemma griffithsMk_eq_zero_iff (x : clX.ker) :
    griffithsMk clX algEquiv x = 0 ↔ x.1 ∈ algEquiv := QuotientAddGroup.eq_zero_iff x
/-- Two cycles in `ker(clX)` agree in `GriffithsGroup` iff their difference lies in `algEquiv`. -/
lemma griffithsMk_eq_griffithsMk_iff (x y : clX.ker) :
    griffithsMk clX algEquiv x = griffithsMk clX algEquiv y ↔ x.1 - y.1 ∈ algEquiv := by
  rw [← sub_eq_zero, ← map_sub, griffithsMk_eq_zero_iff, AddSubgroup.coe_sub]
end Griffiths

namespace NoriFiltration
section HomQuotient
variable {X : Scheme.{u}} [IsLocallyNoetherian X] {d : ℤ}
  {algEquiv : AddSubgroup (ChowGroup X d)} (F : NoriFiltration X d algEquiv)
  {HX : Type*} [AddCommGroup HX] (clX : ChowGroup X d →+ HX)

/-- The `r`-th homological Nori quotient `ker(clX) ⧸ (ker(clX) ∩ F.step r)`. -/
def HomQuotient (r : ℕ) : Type _ := clX.ker ⧸ (F.step r).comap clX.ker.subtype

/-- Additive commutative group structure on `F.HomQuotient clX r`. -/
instance instAddCommGroupHomQuotient (r : ℕ) : AddCommGroup (F.HomQuotient clX r) :=
  inferInstanceAs (AddCommGroup (clX.ker ⧸ (F.step r).comap clX.ker.subtype))

/-- The canonical quotient homomorphism `ker(clX) →+ F.HomQuotient clX r`. -/
noncomputable def homQuotientMk (r : ℕ) : clX.ker →+ F.HomQuotient clX r :=
  QuotientAddGroup.mk' ((F.step r).comap clX.ker.subtype)

/-- Every element of `F.HomQuotient clX r` is represented by a cycle in `ker(clX)`. -/
lemma homQuotientMk_surjective (r : ℕ) : Function.Surjective (F.homQuotientMk clX r) :=
  QuotientAddGroup.mk'_surjective _
/-- A cycle in `ker(clX)` vanishes in `F.HomQuotient clX r` iff it lies in `F.step r`. -/
@[simp, grind =] lemma homQuotientMk_eq_zero_iff (r : ℕ) (x : clX.ker) :
    F.homQuotientMk clX r x = 0 ↔ x.1 ∈ F.step r := QuotientAddGroup.eq_zero_iff x
/-- Two cycles in `ker(clX)` agree in `HomQuotient` iff their difference lies in `F.step r`. -/
lemma homQuotientMk_eq_homQuotientMk_iff (r : ℕ) (x y : clX.ker) :
    F.homQuotientMk clX r x = F.homQuotientMk clX r y ↔ x.1 - y.1 ∈ F.step r := by
  rw [← sub_eq_zero, ← map_sub, homQuotientMk_eq_zero_iff, AddSubgroup.coe_sub]

/-- The transition homomorphism `F.HomQuotient clX r₁ →+ F.HomQuotient clX r₂` for `r₁ ≤ r₂`. -/
noncomputable def homQuotientTransition {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    F.HomQuotient clX r₁ →+ F.HomQuotient clX r₂ :=
  QuotientAddGroup.lift ((F.step r₁).comap clX.ker.subtype) (F.homQuotientMk clX r₂) fun x hx ↦
    (F.homQuotientMk_eq_zero_iff clX r₂ x).mpr (F.mono hr hx)

/-- Evaluating `homQuotientTransition` on a quotient class `F.homQuotientMk clX r₁ x`. -/
@[simp, grind =] lemma homQuotientTransition_homQuotientMk {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (x : clX.ker) :
    F.homQuotientTransition clX hr (F.homQuotientMk clX r₁ x) = F.homQuotientMk clX r₂ x := by rfl

/-- Every transition map `F.homQuotientTransition clX hr` is surjective. -/
theorem homQuotientTransition_surjective {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    Function.Surjective (F.homQuotientTransition clX hr) := fun q ↦
  let ⟨x, hx⟩ := F.homQuotientMk_surjective clX r₂ q
  ⟨F.homQuotientMk clX r₁ x, hx ▸ by rfl⟩

/-- The reflexive transition map `F.homQuotientTransition clX (le_refl r)` is the identity. -/
@[simp] lemma homQuotientTransition_refl (r : ℕ) :
    F.homQuotientTransition clX (le_refl r) = AddMonoidHom.id (F.HomQuotient clX r) := by
  ext x; obtain ⟨y, rfl⟩ := F.homQuotientMk_surjective clX r x; rfl

/-- Transition maps in the homological Nori quotient tower compose functorially. -/
lemma homQuotientTransition_comp {r₁ r₂ r₃ : ℕ} (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    (F.homQuotientTransition clX h₂₃).comp (F.homQuotientTransition clX h₁₂) =
      F.homQuotientTransition clX (h₁₂.trans h₂₃) := by
  ext x; obtain ⟨y, rfl⟩ := F.homQuotientMk_surjective clX r₁ x; rfl

/-- Pointwise functoriality of `homQuotientTransition` along `r₁ ≤ r₂ ≤ r₃`. -/
@[simp] lemma homQuotientTransition_trans_apply {r₁ r₂ r₃ : ℕ} (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃)
    (q : F.HomQuotient clX r₁) :
    F.homQuotientTransition clX h₂₃ (F.homQuotientTransition clX h₁₂ q) =
      F.homQuotientTransition clX (h₁₂.trans h₂₃) q :=
  DFunLike.congr_fun (F.homQuotientTransition_comp clX h₁₂ h₂₃) q

/-- The `0`-th homological Nori quotient is canonically isomorphic to `GriffithsGroup`. -/
noncomputable def griffithsEquivHomQuotientZero :
    GriffithsGroup clX algEquiv ≃+ F.HomQuotient clX 0 :=
  QuotientAddGroup.quotientAddEquivOfEq (by rw [F.step_zero])
/-- Evaluation of `griffithsEquivHomQuotientZero` on `griffithsMk`. -/
@[simp, grind =] lemma griffithsEquivHomQuotientZero_apply (x : clX.ker) :
    F.griffithsEquivHomQuotientZero clX (griffithsMk clX algEquiv x) =
      F.homQuotientMk clX 0 x := by rfl
/-- Evaluation of `(griffithsEquivHomQuotientZero).symm` on `homQuotientMk 0`. -/
@[simp, grind =] lemma griffithsEquivHomQuotientZero_symm_apply (x : clX.ker) :
    (F.griffithsEquivHomQuotientZero clX).symm (F.homQuotientMk clX 0 x) =
      griffithsMk clX algEquiv x := by rfl

/-- The canonical surjection `GriffithsGroup clX algEquiv →+ F.HomQuotient clX r`. -/
noncomputable def griffithsToHomQuotient (r : ℕ) :
    GriffithsGroup clX algEquiv →+ F.HomQuotient clX r :=
  (F.homQuotientTransition clX (Nat.zero_le r)).comp
    (F.griffithsEquivHomQuotientZero clX).toAddMonoidHom

/-- Evaluation of `griffithsToHomQuotient` on `griffithsMk`. -/
@[simp, grind =] lemma griffithsToHomQuotient_apply (r : ℕ) (x : clX.ker) :
    F.griffithsToHomQuotient clX r (griffithsMk clX algEquiv x) = F.homQuotientMk clX r x := by rfl

/-- `griffithsToHomQuotient` is surjective for every `r : ℕ`. -/
theorem griffithsToHomQuotient_surjective (r : ℕ) :
    Function.Surjective (F.griffithsToHomQuotient clX r) :=
  (F.homQuotientTransition_surjective clX (Nat.zero_le r)).comp
    (F.griffithsEquivHomQuotientZero clX).surjective

end HomQuotient
end NoriFiltration
/-! ### Cohomological cycle obstructions, infinite order, and multidegree families -/

private lemma injective_of_exact_subsingleton {Hrel HomY Q : Type*} [AddCommGroup Hrel]
    [AddCommGroup HomY] [AddCommGroup Q] [Subsingleton Hrel] {δ : Hrel →+ HomY}
    {ρ : HomY →+ Q} (hex : Function.Exact δ ρ) : Function.Injective ρ := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro u hu
  obtain ⟨w, rfl⟩ := (hex u).mp hu
  rw [Subsingleton.elim w 0, map_zero]
  exact AddSubgroup.zero_mem _

section RelObstruction
variable {Y X : Scheme.{u}} [IsLocallyNoetherian Y] [IsLocallyNoetherian X] {k d : ℤ}
  {algEquiv : AddSubgroup (ChowGroup X d)} (F : NoriFiltration X d algEquiv)
  {Hrel HomY Q : Type*} [AddCommGroup Hrel] [AddCommGroup HomY] [AddCommGroup Q]
  [Subsingleton Hrel] (clY : ChowGroup Y k →+ HomY) (res : ChowGroup Y k →+ ChowGroup X d)
  {δ : Hrel →+ HomY} {ρ : HomY →+ Q}

/-- When `Hrel` in `Hrel →+[δ] HomY →+[ρ] Q` is a subsingleton and `ν ∘ res = ρ ∘ clY`, every `Z`
with `clY Z ≠ 0` satisfies `ν (res Z) ≠ 0`. -/
theorem apply_res_ne_zero_of_subsingleton_rel (hex : Function.Exact δ ρ)
    (ν : ChowGroup X d →+ Q) (hcomp : ν.comp res = ρ.comp clY) {Z : ChowGroup Y k}
    (hcl : clY Z ≠ 0) : ν (res Z) ≠ 0 := by
  have hval := DFunLike.congr_fun hcomp Z
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hval
  exact hval ▸ fun hρ ↦ hcl ((injective_of_exact_subsingleton hex) (hρ.trans (map_zero ρ).symm))

/-- Cohomological non-membership criterion: under `Subsingleton Hrel`, `F.step r ≤ ν.ker`, and
`ν ∘ res = ρ ∘ clY`, `clY Z ≠ 0` implies `res Z ∉ F.step r`. -/
theorem notMem_step_of_subsingleton_rel (hex : Function.Exact δ ρ) (ν : ChowGroup X d →+ Q)
    {r : ℕ} (hker : F.step r ≤ ν.ker) (hcomp : ν.comp res = ρ.comp clY)
    {Z : ChowGroup Y k} (hcl : clY Z ≠ 0) : res Z ∉ F.step r := fun hmem ↦
  apply_res_ne_zero_of_subsingleton_rel clY res hex ν hcomp hcl (hker hmem)
/-- Lower-step consequence of `notMem_step_of_subsingleton_rel` for all `s ≤ r`. -/
theorem notMem_step_of_le_of_subsingleton_rel (hex : Function.Exact δ ρ)
    (ν : ChowGroup X d →+ Q) {r s : ℕ} (hs : s ≤ r) (hker : F.step r ≤ ν.ker)
    (hcomp : ν.comp res = ρ.comp clY) {Z : ChowGroup Y k} (hcl : clY Z ≠ 0) :
    res Z ∉ F.step s := fun hmem ↦
  notMem_step_of_subsingleton_rel F clY res hex ν hker hcomp hcl (F.mono hs hmem)
/-- Anchor consequence of `notMem_step_of_subsingleton_rel`: `res Z ∉ algEquiv`. -/
theorem notMem_algEquiv_of_subsingleton_rel (hex : Function.Exact δ ρ) (ν : ChowGroup X d →+ Q)
    {r : ℕ} (hker : F.step r ≤ ν.ker) (hcomp : ν.comp res = ρ.comp clY)
    {Z : ChowGroup Y k} (hcl : clY Z ≠ 0) : res Z ∉ algEquiv := fun hmem ↦
  notMem_step_of_subsingleton_rel F clY res hex ν hker hcomp hcl (F.algEquiv_le_step r hmem)
/-- Bundled cohomological cycle-obstruction theorem when `Subsingleton Hrel`. -/
theorem cohomological_obstruction_of_subsingleton_rel (hex : Function.Exact δ ρ)
    (ν : ChowGroup X d →+ Q) {r : ℕ} (hker : F.step r ≤ ν.ker)
    (hcomp : ν.comp res = ρ.comp clY) :
    Function.Injective ρ ∧ ∀ Z : ChowGroup Y k, clY Z ≠ 0 →
      ν (res Z) ≠ 0 ∧ res Z ∉ F.step r ∧ (∀ s ≤ r, res Z ∉ F.step s) ∧ res Z ∉ algEquiv :=
  ⟨injective_of_exact_subsingleton hex, fun _ hcl ↦
    ⟨apply_res_ne_zero_of_subsingleton_rel clY res hex ν hcomp hcl,
      notMem_step_of_subsingleton_rel F clY res hex ν hker hcomp hcl,
      fun _ hs ↦ notMem_step_of_le_of_subsingleton_rel F clY res hex ν hs hker hcomp hcl,
      notMem_algEquiv_of_subsingleton_rel F clY res hex ν hker hcomp hcl⟩⟩

end RelObstruction

section TorsionFreeObstruction
variable {Y X : Scheme.{u}} [IsLocallyNoetherian Y] [IsLocallyNoetherian X] {k d : ℤ}
  {algEquiv : AddSubgroup (ChowGroup X d)} (F : NoriFiltration X d algEquiv)
  {Hrel HomY Q HX : Type*} [AddCommGroup Hrel] [AddCommGroup HomY] [IsAddTorsionFree HomY]
  [AddCommGroup Q] [AddCommGroup HX] [Subsingleton Hrel]
  (clY : ChowGroup Y k →+ HomY) (res : ChowGroup Y k →+ ChowGroup X d)
  {δ : Hrel →+ HomY} {ρ : HomY →+ Q}

/-- Under `IsAddTorsionFree HomY` and `Subsingleton Hrel`, every nonzero integer multiple
`m • res Z` (`m ≠ 0`) of `Z` with `clY Z ≠ 0` lies outside `F.step r`. -/
theorem zsmul_notMem_step_of_subsingleton_rel (hex : Function.Exact δ ρ)
    (ν : ChowGroup X d →+ Q) {r : ℕ} (hker : F.step r ≤ ν.ker)
    (hcomp : ν.comp res = ρ.comp clY) {Z : ChowGroup Y k} (hcl : clY Z ≠ 0) {m : ℤ}
    (hm : m ≠ 0) : m • res Z ∉ F.step r := by
  rw [← map_zsmul res m Z]
  refine notMem_step_of_subsingleton_rel F clY res hex ν hker hcomp ?_
  rw [map_zsmul]; simp [hcl, hm]

/-- Natural-multiple consequence of `zsmul_notMem_step_of_subsingleton_rel` for `0 < n`. -/
theorem nsmul_notMem_step_of_subsingleton_rel (hex : Function.Exact δ ρ)
    (ν : ChowGroup X d →+ Q) {r : ℕ} (hker : F.step r ≤ ν.ker)
    (hcomp : ν.comp res = ρ.comp clY) {Z : ChowGroup Y k} (hcl : clY Z ≠ 0) {n : ℕ}
    (hn : 0 < n) : n • res Z ∉ F.step r := by
  simpa only [natCast_zsmul] using zsmul_notMem_step_of_subsingleton_rel F clY res hex ν hker
    hcomp hcl (Int.natCast_ne_zero.mpr hn.ne')

/-- Infinite-order theorem in `F.HomQuotient clX r` under `IsAddTorsionFree HomY`. -/
theorem not_isOfFinAddOrder_homQuotientMk (clX : ChowGroup X d →+ HX)
    (hex : Function.Exact δ ρ) (ν : ChowGroup X d →+ Q) {r : ℕ} (hker : F.step r ≤ ν.ker)
    (hcomp : ν.comp res = ρ.comp clY) {Z : ChowGroup Y k} (hcl : clY Z ≠ 0)
    (hhom : res Z ∈ clX.ker) :
    ¬ IsOfFinAddOrder (F.homQuotientMk clX r ⟨res Z, hhom⟩) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hzero⟩
  rw [← map_nsmul, F.homQuotientMk_eq_zero_iff, AddSubgroup.coe_nsmul] at hzero
  exact nsmul_notMem_step_of_subsingleton_rel F clY res hex ν hker hcomp hcl hn hzero

/-- Infinite-order theorem in `GriffithsGroup clX algEquiv` under `IsAddTorsionFree HomY`. -/
theorem not_isOfFinAddOrder_griffithsMk (clX : ChowGroup X d →+ HX)
    (hex : Function.Exact δ ρ) (ν : ChowGroup X d →+ Q) {r : ℕ} (hker : F.step r ≤ ν.ker)
    (hcomp : ν.comp res = ρ.comp clY) {Z : ChowGroup Y k} (hcl : clY Z ≠ 0)
    (hhom : res Z ∈ clX.ker) :
    ¬ IsOfFinAddOrder (griffithsMk clX algEquiv ⟨res Z, hhom⟩) := by
  have hinf := not_isOfFinAddOrder_homQuotientMk F clY res clX hex ν
    ((F.mono (Nat.zero_le r)).trans hker) hcomp hcl hhom
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hinf ⊢
  rintro ⟨n, hn, hzero⟩
  refine hinf ⟨n, hn, ?_⟩
  rw [← F.griffithsEquivHomQuotientZero_apply clX ⟨res Z, hhom⟩, ← map_nsmul, hzero, map_zero]

end TorsionFreeObstruction

section MultidegreeFamily
variable {Ω ι : Type*} {Y : Scheme.{u}} [IsLocallyNoetherian Y]
  {X : Ω → Scheme.{u}} [∀ t, IsLocallyNoetherian (X t)] {k d : ℤ}
  {HomY : Type*} [AddCommGroup HomY] (clY : ChowGroup Y k →+ HomY)
  (res : ∀ t : Ω, ChowGroup Y k →+ ChowGroup (X t) d) (deg : Ω → ι → ℕ)

/-- Multidegree-threshold Nori filtration restriction at level `r`: above some `c₀`, every `Z`
with `clY Z ≠ 0` restricts outside `(F t).step r`. -/
def HasNoriFiltrationRestriction {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    (F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t)) (r : ℕ) : Prop :=
  ∃ c₀ : ℕ, ∀ (t : Ω), (∀ j : ι, c₀ ≤ deg t j) →
    ∀ Z : ChowGroup Y k, clY Z ≠ 0 → res t Z ∉ (F t).step r
/-- Definitional unfolding of `HasNoriFiltrationRestriction`. -/
lemma hasNoriFiltrationRestriction_def {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    (F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t)) (r : ℕ) :
    HasNoriFiltrationRestriction clY res deg F r = ∃ c₀ : ℕ, ∀ (t : Ω), (∀ j : ι, c₀ ≤ deg t j) →
      ∀ Z : ChowGroup Y k, clY Z ≠ 0 → res t Z ∉ (F t).step r := by rfl
/-- Equivalence characterization of `HasNoriFiltrationRestriction`. -/
@[grind =] lemma hasNoriFiltrationRestriction_iff
    {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    (F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t)) (r : ℕ) :
    HasNoriFiltrationRestriction clY res deg F r ↔ ∃ c₀ : ℕ, ∀ (t : Ω), (∀ j : ι, c₀ ≤ deg t j) →
      ∀ Z : ChowGroup Y k, clY Z ≠ 0 → res t Z ∉ (F t).step r := by rfl

/-- Multidegree-threshold algebraic-equivalence restriction: above some `c₀`, every `Z` with
`clY Z ≠ 0` restricts outside `algEquiv t`. -/
def HasAlgEquivRestriction (algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)) : Prop :=
  ∃ c₀ : ℕ, ∀ (t : Ω), (∀ j : ι, c₀ ≤ deg t j) →
    ∀ Z : ChowGroup Y k, clY Z ≠ 0 → res t Z ∉ algEquiv t
/-- Definitional unfolding of `HasAlgEquivRestriction`. -/
lemma hasAlgEquivRestriction_def (algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)) :
    HasAlgEquivRestriction clY res deg algEquiv = ∃ c₀ : ℕ, ∀ (t : Ω), (∀ j : ι, c₀ ≤ deg t j) →
      ∀ Z : ChowGroup Y k, clY Z ≠ 0 → res t Z ∉ algEquiv t := by rfl
/-- Equivalence characterization of `HasAlgEquivRestriction`. -/
@[grind =] lemma hasAlgEquivRestriction_iff
    (algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)) :
    HasAlgEquivRestriction clY res deg algEquiv ↔ ∃ c₀ : ℕ, ∀ (t : Ω), (∀ j : ι, c₀ ≤ deg t j) →
      ∀ Z : ChowGroup Y k, clY Z ≠ 0 → res t Z ∉ algEquiv t := by rfl
/-- At level `0`, `HasNoriFiltrationRestriction` coincides with `HasAlgEquivRestriction`. -/
lemma hasNoriFiltrationRestriction_zero_iff
    {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    (F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t)) :
    HasNoriFiltrationRestriction clY res deg F 0 ↔
      HasAlgEquivRestriction clY res deg algEquiv := by
  simp [hasNoriFiltrationRestriction_iff, hasAlgEquivRestriction_iff]

variable {clY res deg}

/-- `HasNoriFiltrationRestriction` at level `r₂` descends to every lower level `r₁ ≤ r₂`. -/
lemma HasNoriFiltrationRestriction.of_le {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    {F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t)} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : HasNoriFiltrationRestriction clY res deg F r₂) :
    HasNoriFiltrationRestriction clY res deg F r₁ :=
  let ⟨c₀, hc₀⟩ := h; ⟨c₀, fun t ht Z hZ hmem ↦ hc₀ t ht Z hZ ((F t).mono hr hmem)⟩
/-- `HasNoriFiltrationRestriction` at any level `r` implies `HasAlgEquivRestriction`. -/
lemma HasNoriFiltrationRestriction.hasAlgEquivRestriction
    {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    {F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t)} {r : ℕ}
    (h : HasNoriFiltrationRestriction clY res deg F r) :
    HasAlgEquivRestriction clY res deg algEquiv :=
  (hasNoriFiltrationRestriction_zero_iff clY res deg F).mp (h.of_le (Nat.zero_le r))

variable (clY res deg)

/-- Uniform vanishing of `Hrel t` above threshold `c₀` implies `HasNoriFiltrationRestriction`. -/
theorem hasNoriFiltrationRestriction_of_subsingleton_rel_above
    {Hrel Q : Ω → Type*} [∀ t, AddCommGroup (Hrel t)] [∀ t, AddCommGroup (Q t)]
    {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    (F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t))
    {δ : ∀ t : Ω, Hrel t →+ HomY} {ρ : ∀ t : Ω, HomY →+ Q t}
    (hex : ∀ t : Ω, Function.Exact (δ t) (ρ t)) (ν : ∀ t : Ω, ChowGroup (X t) d →+ Q t)
    {r c₀ : ℕ} (hker : ∀ t : Ω, (F t).step r ≤ (ν t).ker)
    (hcomp : ∀ t : Ω, (ν t).comp (res t) = (ρ t).comp clY)
    (hvan : ∀ t : Ω, (∀ j : ι, c₀ ≤ deg t j) → Subsingleton (Hrel t)) :
    HasNoriFiltrationRestriction clY res deg F r :=
  ⟨c₀, fun t ht _ hZ ↦
    have : Subsingleton (Hrel t) := hvan t ht
    notMem_step_of_subsingleton_rel (F t) clY (res t) (hex t) (ν t) (hker t) (hcomp t) hZ⟩

/-- Uniform vanishing of `Hrel t` above threshold `c₀` implies `HasAlgEquivRestriction`. -/
theorem hasAlgEquivRestriction_of_subsingleton_rel_above
    {Hrel Q : Ω → Type*} [∀ t, AddCommGroup (Hrel t)] [∀ t, AddCommGroup (Q t)]
    {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    (F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t))
    {δ : ∀ t : Ω, Hrel t →+ HomY} {ρ : ∀ t : Ω, HomY →+ Q t}
    (hex : ∀ t : Ω, Function.Exact (δ t) (ρ t)) (ν : ∀ t : Ω, ChowGroup (X t) d →+ Q t)
    {r c₀ : ℕ} (hker : ∀ t : Ω, (F t).step r ≤ (ν t).ker)
    (hcomp : ∀ t : Ω, (ν t).comp (res t) = (ρ t).comp clY)
    (hvan : ∀ t : Ω, (∀ j : ι, c₀ ≤ deg t j) → Subsingleton (Hrel t)) :
    HasAlgEquivRestriction clY res deg algEquiv :=
  (hasNoriFiltrationRestriction_of_subsingleton_rel_above clY res deg F hex ν hker hcomp
    hvan).hasAlgEquivRestriction
end MultidegreeFamily
/-! ### Subgroup parameter loci, Chow--Hilbert coverings, and Baire dense general fibers -/
section Loci
variable {Ω : Type*} {Y : Scheme.{u}} [IsLocallyNoetherian Y]
  {X : Ω → Scheme.{u}} [∀ t, IsLocallyNoetherian (X t)] {k d : ℤ}
  (res : ∀ t : Ω, ChowGroup Y k →+ ChowGroup (X t) d)

/-- The parameter locus `{t : Ω | res t Z ∈ B t}` where `Z ∈ CH_k(Y)` restricts into `B t`. -/
def chowSubgroupLocus (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)) (Z : ChowGroup Y k) :
    Set Ω := {t : Ω | res t Z ∈ B t}
/-- Definitional unfolding of `chowSubgroupLocus`. -/
lemma chowSubgroupLocus_def (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)) (Z : ChowGroup Y k) :
    chowSubgroupLocus res B Z = {t : Ω | res t Z ∈ B t} := by rfl
/-- A parameter `t` lies in `chowSubgroupLocus res B Z` iff `res t Z ∈ B t`. -/
@[simp, grind =] lemma mem_chowSubgroupLocus_iff (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d))
    (Z : ChowGroup Y k) (t : Ω) : t ∈ chowSubgroupLocus res B Z ↔ res t Z ∈ B t := by rfl
/-- The parameter locus of the zero cycle class `0` is `Set.univ`. -/
@[simp] lemma chowSubgroupLocus_zero (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)) :
    chowSubgroupLocus res B 0 = Set.univ := by ext t; simp
/-- The parameter locus is invariant under negating the ambient cycle class `Z`. -/
@[simp] lemma chowSubgroupLocus_neg (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d))
    (Z : ChowGroup Y k) : chowSubgroupLocus res B (-Z) = chowSubgroupLocus res B Z := by ext t; simp

/-- Monotonicity of `chowSubgroupLocus` with respect to fiberwise subgroup inclusions. -/
lemma chowSubgroupLocus_mono {B B' : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    (hBB' : ∀ t : Ω, B t ≤ B' t) (Z : ChowGroup Y k) :
    chowSubgroupLocus res B Z ⊆ chowSubgroupLocus res B' Z := fun t ht ↦ hBB' t ht
/-- Monotonicity of `chowSubgroupLocus` along the steps of a family of Nori filtrations. -/
lemma chowSubgroupLocus_step_mono {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    (F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (Z : ChowGroup Y k) :
    chowSubgroupLocus res (fun t ↦ (F t).step r₁) Z ⊆
      chowSubgroupLocus res (fun t ↦ (F t).step r₂) Z :=
  chowSubgroupLocus_mono res (fun t ↦ (F t).mono hr) Z
/-- At step `0`, `chowSubgroupLocus` along `F` agrees with `chowSubgroupLocus` for `algEquiv`. -/
lemma chowSubgroupLocus_step_zero {algEquiv : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d)}
    (F : ∀ t : Ω, NoriFiltration (X t) d (algEquiv t)) (Z : ChowGroup Y k) :
    chowSubgroupLocus res (fun t ↦ (F t).step 0) Z = chowSubgroupLocus res algEquiv Z := by simp
/-- An incidence family `locus` covers `chowSubgroupLocus res B` if every parameter
`t ∈ chowSubgroupLocus res B Z` lifts to some `(w, t) ∈ locus Z ν`. -/
def HasChowHilbertCovering {P : ℕ → Type*}
    (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d))
    (locus : ChowGroup Y k → ∀ ν : ℕ, Set (P ν × Ω)) : Prop :=
  ∀ (Z : ChowGroup Y k) {t : Ω},
    t ∈ chowSubgroupLocus res B Z → ∃ (ν : ℕ) (w : P ν), (w, t) ∈ locus Z ν
/-- Definitional unfolding of `HasChowHilbertCovering`. -/
lemma hasChowHilbertCovering_def {P : ℕ → Type*} (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d))
    (locus : ChowGroup Y k → ∀ ν : ℕ, Set (P ν × Ω)) :
    HasChowHilbertCovering res B locus = ∀ (Z : ChowGroup Y k) {t : Ω},
      t ∈ chowSubgroupLocus res B Z → ∃ (ν : ℕ) (w : P ν), (w, t) ∈ locus Z ν := by rfl
/-- Equivalence characterization of `HasChowHilbertCovering`. -/
@[grind =] lemma hasChowHilbertCovering_iff {P : ℕ → Type*}
    (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d))
    (locus : ChowGroup Y k → ∀ ν : ℕ, Set (P ν × Ω)) :
    HasChowHilbertCovering res B locus ↔ ∀ (Z : ChowGroup Y k) {t : Ω},
      t ∈ chowSubgroupLocus res B Z → ∃ (ν : ℕ) (w : P ν), (w, t) ∈ locus Z ν := by rfl

end Loci

section ChowHilbert
variable {Ω : Type*} [TopologicalSpace Ω] {Y : Scheme.{u}} [IsLocallyNoetherian Y]
  {X : Ω → Scheme.{u}} [∀ t, IsLocallyNoetherian (X t)] {k d : ℤ}

/-- A subset `S ⊆ Ω` admits a countable closed cover if `S = ⋃ ν : ℕ, F ν` with `F ν` closed. -/
def HasCountableClosedCover (S : Set Ω) : Prop :=
  ∃ F : ℕ → Set Ω, (∀ ν : ℕ, IsClosed (F ν)) ∧ S = ⋃ ν : ℕ, F ν
/-- Definitional unfolding of `HasCountableClosedCover`. -/
lemma hasCountableClosedCover_def (S : Set Ω) :
    HasCountableClosedCover S =
      ∃ F : ℕ → Set Ω, (∀ ν : ℕ, IsClosed (F ν)) ∧ S = ⋃ ν : ℕ, F ν := by rfl
/-- Equivalence characterization of `HasCountableClosedCover`. -/
@[grind =] lemma hasCountableClosedCover_iff (S : Set Ω) :
    HasCountableClosedCover S ↔
      ∃ F : ℕ → Set Ω, (∀ ν : ℕ, IsClosed (F ν)) ∧ S = ⋃ ν : ℕ, F ν := by rfl

/-- A subset admits a countable closed cover if and only if its complement is `G_δ`. -/
theorem hasCountableClosedCover_iff_isGδ_compl {S : Set Ω} :
    HasCountableClosedCover S ↔ IsGδ Sᶜ := by
  rw [hasCountableClosedCover_iff, isGδ_iff_eq_iInter_nat]
  refine ⟨fun ⟨F, hF, hS⟩ ↦ ⟨fun ν ↦ (F ν)ᶜ, fun ν ↦ (hF ν).isOpen_compl, hS ▸ Set.compl_iUnion _⟩,
    fun ⟨U, hU, hSc⟩ ↦ ⟨fun ν ↦ (U ν)ᶜ, fun ν ↦ (hU ν).isClosed_compl, ?_⟩⟩
  rw [← compl_compl S, hSc, Set.compl_iInter]

/-- A countable family `locus Z ν ⊆ P ν × Ω` is a closed proper incidence family for `(res, B)` if
each `locus Z ν` is closed, each `Prod.snd` is closed, and `locus Z ν` maps into the locus. -/
class IsClosedProperIncidence {P : ℕ → Type*} [∀ ν, TopologicalSpace (P ν)]
    (res : ∀ t : Ω, ChowGroup Y k →+ ChowGroup (X t) d)
    (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d))
    (locus : ChowGroup Y k → ∀ ν : ℕ, Set (P ν × Ω)) : Prop where
  /-- Every incidence set `locus Z ν` is closed in `P ν × Ω`. -/
  isClosed_locus : ∀ (Z : ChowGroup Y k) (ν : ℕ), IsClosed (locus Z ν)
  /-- Every second projection `P ν × Ω → Ω` is a closed map. -/
  isClosedMap_snd : ∀ ν : ℕ, IsClosedMap (Prod.snd : P ν × Ω → Ω)
  /-- Soundness: every point in `locus Z ν` projects into `chowSubgroupLocus res B Z`. -/
  snd_mem_chowSubgroupLocus :
    ∀ {Z : ChowGroup Y k} {ν : ℕ} {p : P ν × Ω},
      p ∈ locus Z ν → p.2 ∈ chowSubgroupLocus res B Z

/-- When every auxiliary fiber `P ν` is quasi-compact, closedness of `Prod.snd` holds automatically
by Wallace's tube lemma (`isClosedMap_snd_of_compactSpace`). -/
theorem IsClosedProperIncidence.of_compactSpace {P : ℕ → Type*}
    [∀ ν, TopologicalSpace (P ν)] [∀ ν, CompactSpace (P ν)]
    (res : ∀ t : Ω, ChowGroup Y k →+ ChowGroup (X t) d)
    (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d))
    (locus : ChowGroup Y k → ∀ ν : ℕ, Set (P ν × Ω))
    (hcl : ∀ (Z : ChowGroup Y k) (ν : ℕ), IsClosed (locus Z ν))
    (hsound : ∀ {Z : ChowGroup Y k} {ν : ℕ} {p : P ν × Ω},
      p ∈ locus Z ν → p.2 ∈ chowSubgroupLocus res B Z) :
    IsClosedProperIncidence res B locus where
  isClosed_locus := hcl
  isClosedMap_snd _ := isClosedMap_snd_of_compactSpace
  snd_mem_chowSubgroupLocus := hsound
/-- Each projected slice `Prod.snd '' locus Z ν` of a closed proper incidence family is closed. -/
theorem isClosed_snd_locus {P : ℕ → Type*} [∀ ν, TopologicalSpace (P ν)]
    (res : ∀ t : Ω, ChowGroup Y k →+ ChowGroup (X t) d)
    (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d))
    (locus : ChowGroup Y k → ∀ ν : ℕ, Set (P ν × Ω))
    [IsClosedProperIncidence res B locus] (Z : ChowGroup Y k) (ν : ℕ) :
    IsClosed (Prod.snd '' locus Z ν) :=
  (IsClosedProperIncidence.isClosedMap_snd (res := res) (B := B) (locus := locus) ν) _
    (IsClosedProperIncidence.isClosed_locus (res := res) (B := B) Z ν)

variable {P : ℕ → Type*} [∀ ν, TopologicalSpace (P ν)]
  (res : ∀ t : Ω, ChowGroup Y k →+ ChowGroup (X t) d)
  (B : ∀ t : Ω, AddSubgroup (ChowGroup (X t) d))
  (locus : ChowGroup Y k → ∀ ν : ℕ, Set (P ν × Ω))
  [IsClosedProperIncidence res B locus]

/-- Under `IsClosedProperIncidence` and `HasChowHilbertCovering`, `chowSubgroupLocus res B Z`
equals the countable union `⋃ ν : ℕ, Prod.snd '' locus Z ν`. -/
theorem chowSubgroupLocus_eq_iUnion_snd_locus (hcov : HasChowHilbertCovering res B locus)
    (Z : ChowGroup Y k) : chowSubgroupLocus res B Z = ⋃ ν : ℕ, Prod.snd '' locus Z ν := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_image, Prod.exists, exists_eq_right]
  exact ⟨fun ht ↦ hcov Z ht, fun ⟨_, _, hwt⟩ ↦
    IsClosedProperIncidence.snd_mem_chowSubgroupLocus (res := res) (B := B) hwt⟩

/-- Every `chowSubgroupLocus` covered by a closed proper incidence family admits a countable closed
cover. -/
theorem hasCountableClosedCover_chowSubgroupLocus (hcov : HasChowHilbertCovering res B locus)
    (Z : ChowGroup Y k) : HasCountableClosedCover (chowSubgroupLocus res B Z) :=
  ⟨fun ν ↦ Prod.snd '' locus Z ν, fun ν ↦ isClosed_snd_locus res B locus Z ν,
    chowSubgroupLocus_eq_iUnion_snd_locus res B locus hcov Z⟩
/-- **Baire very-general fiber theorem**: in a Baire space `Ω`, if `locus` is a closed proper
incidence family covering `chowSubgroupLocus res B` and every slice `Prod.snd '' locus Z ν` has
empty interior, then `(chowSubgroupLocus res B Z)ᶜ` is dense in `Ω`. -/
theorem dense_compl_chowSubgroupLocus_of_interior_eq_empty [BaireSpace Ω]
    (hcov : HasChowHilbertCovering res B locus) {Z : ChowGroup Y k}
    (hint : ∀ ν : ℕ, interior (Prod.snd '' locus Z ν) = ∅) :
    Dense (chowSubgroupLocus res B Z)ᶜ := by
  rw [chowSubgroupLocus_eq_iUnion_snd_locus res B locus hcov Z, Set.compl_iUnion]
  exact dense_iInter_of_isOpen_nat
    (fun ν ↦ (isClosed_snd_locus res B locus Z ν).isOpen_compl)
    (fun ν ↦ interior_eq_empty_iff_dense_compl.mp (hint ν))

/-- In a nonempty Baire space `Ω`, if every slice `Prod.snd '' locus Z ν` of a closed proper
covering incidence family has empty interior, there exists `t : Ω` with `res t Z ∉ B t`. -/
theorem exists_notMem_of_baireSpace [BaireSpace Ω] [Nonempty Ω]
    (hcov : HasChowHilbertCovering res B locus) {Z : ChowGroup Y k}
    (hint : ∀ ν : ℕ, interior (Prod.snd '' locus Z ν) = ∅) :
    ∃ t : Ω, res t Z ∉ B t :=
  let ⟨t, ht⟩ :=
    (dense_compl_chowSubgroupLocus_of_interior_eq_empty res B locus hcov hint).nonempty
  ⟨t, ht⟩
end ChowHilbert
/-! ### Concrete `[Nontrivial]` scheme witnesses on `Spec ℚ`, `[0, 1] × ℝ`, and `ℝ \ ℚ` -/
section Witnesses
/-- On a locally Noetherian scheme `X` with a unique point, `CH_0(X) ≃+ ℤ` is nontrivial. -/
scoped instance instNontrivialChowGroupZeroOfUnique (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Unique X] : Nontrivial (ChowGroup X 0) :=
  (ChowGroup.equivIntOfUnique X).symm.injective.nontrivial

/-- On a locally Noetherian scheme `X` with a unique point, `CH_0(X) ≃+ ℤ` is torsion-free. -/
scoped instance instIsAddTorsionFreeChowGroupZeroOfUnique (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Unique X] : IsAddTorsionFree (ChowGroup X 0) where
  eq_of_nsmul_eq_nsmul_of_addCommute _ hn _ _ _ h :=
    (ChowGroup.equivIntOfUnique X).injective <| nsmul_right_injective hn <| by
      simpa only [map_nsmul] using congrArg (ChowGroup.equivIntOfUnique X) h

/-- The canonical degree-`1` zero-cycle class in `CH_0(Spec K)` for a field `K`. -/
noncomputable def unitPointChowClass (K : Type u) [Field K] : ChowGroup (Spec (.of K)) 0 :=
  (ChowGroup.equivIntOfUnique (Spec (.of K))).symm 1
/-- The canonical degree isomorphism sends `unitPointChowClass K` to `1`. -/
@[simp, grind =] lemma equivIntOfUnique_unitPointChowClass (K : Type u) [Field K] :
    ChowGroup.equivIntOfUnique (Spec (.of K)) (unitPointChowClass K) = 1 :=
  (ChowGroup.equivIntOfUnique (Spec (.of K))).apply_symm_apply 1
/-- The canonical degree-`1` zero-cycle class `unitPointChowClass K` is nonzero. -/
lemma unitPointChowClass_ne_zero (K : Type u) [Field K] : unitPointChowClass K ≠ 0 := fun h ↦ by
  have h1 : (1 : ℤ) = 0 := by rw [← equivIntOfUnique_unitPointChowClass K, h, map_zero]
  omega

/-- Concrete infinite-order witness on `CH_0(Spec ℚ)`: relative to `clX = 0` and `algEquiv = ⊥`,
`unitPointChowClass ℚ` has infinite additive order in `GriffithsGroup` and every `HomQuotient`. -/
theorem not_isOfFinAddOrder_specRat_unitPoint (r : ℕ) :
    let clX : ChowGroup (Spec (.of ℚ)) 0 →+ ℤ := 0
    let F := NoriFiltration.const (Spec (.of ℚ)) 0 ⊥
    let hhom : unitPointChowClass ℚ ∈ clX.ker := AddMonoidHom.mem_ker.mpr rfl
    ¬ IsOfFinAddOrder (F.homQuotientMk clX r ⟨unitPointChowClass ℚ, hhom⟩) ∧
      ¬ IsOfFinAddOrder (griffithsMk clX ⊥ ⟨unitPointChowClass ℚ, hhom⟩) := by
  intro clX F hhom
  let deg := (ChowGroup.equivIntOfUnique (Spec (.of ℚ))).toAddMonoidHom
  have hex : Function.Exact (0 : PUnit.{1} →+ ℤ) (AddMonoidHom.id ℤ) := fun y ↦ by simp [eq_comm]
  have hker : F.step r ≤ deg.ker := (NoriFiltration.const_step _ _ _ r).trans_le bot_le
  have hcomp : deg.comp (AddMonoidHom.id _) = (AddMonoidHom.id ℤ).comp deg := rfl
  have hcl : deg (unitPointChowClass ℚ) ≠ 0 := by
    change ChowGroup.equivIntOfUnique (Spec (.of ℚ)) (unitPointChowClass ℚ) ≠ 0; simp
  exact ⟨not_isOfFinAddOrder_homQuotientMk F deg (AddMonoidHom.id _) clX hex deg hker hcomp hcl
      hhom,
    not_isOfFinAddOrder_griffithsMk F deg (AddMonoidHom.id _) clX hex deg hker hcomp hcl hhom⟩

/-- Positive and negative `[Nontrivial]` witnesses for `HasNoriFiltrationRestriction` and
`HasAlgEquivRestriction` on `Spec ℚ`. -/
theorem exists_hasNoriFiltrationRestriction_and_neg_specRat :
    let degMap := (ChowGroup.equivIntOfUnique (Spec (.of ℚ))).toAddMonoidHom
    let FBot : ℕ → NoriFiltration (Spec (.of ℚ)) 0 ⊥ := fun _ ↦ .const (Spec (.of ℚ)) 0 ⊥
    HasNoriFiltrationRestriction degMap (fun _ : ℕ ↦ .id _) (fun t (_ : Unit) ↦ t) FBot 1 ∧
      ¬ HasAlgEquivRestriction degMap (fun _ : ℕ ↦ .id _) (fun t (_ : Unit) ↦ t) (fun _ ↦ ⊤) := by
  intro degMap FBot
  refine ⟨⟨0, fun _ _ Z hZ hmem ↦ ?_⟩, fun ⟨c₀, hc₀⟩ ↦ ?_⟩
  · rw [NoriFiltration.const_step, AddSubgroup.mem_bot] at hmem
    exact hZ (by simpa using congrArg degMap hmem)
  · have hcl : degMap (unitPointChowClass ℚ) ≠ 0 := by
      change ChowGroup.equivIntOfUnique (Spec (.of ℚ)) (unitPointChowClass ℚ) ≠ 0; simp
    exact hc₀ c₀ (fun _ ↦ le_rfl) (unitPointChowClass ℚ) hcl (AddSubgroup.mem_top _)

/-- For `t : ℝ`, the kernel of `Z ↦ (deg Z : ℝ) * t` on `CH_0(Spec ℚ)`. -/
noncomputable def realScalingChowSubgroup (t : ℝ) : AddSubgroup (ChowGroup (Spec (.of ℚ)) 0) :=
  ((AddMonoidHom.mulRight t).comp ((Int.castAddHom ℝ).comp
    (ChowGroup.equivIntOfUnique (Spec (.of ℚ))).toAddMonoidHom)).ker

/-- Membership characterization for `realScalingChowSubgroup t`. -/
@[simp, grind =] lemma mem_realScalingChowSubgroup_iff (t : ℝ) (Z : ChowGroup (Spec (.of ℚ)) 0) :
    Z ∈ realScalingChowSubgroup t ↔
      (ChowGroup.equivIntOfUnique (Spec (.of ℚ)) Z : ℝ) * t = 0 := by rfl

/-- The Euclidean closed-proper incidence family `{p ∈ [0, 1] × ℝ | (deg Z : ℝ) * p.2 = 0}` over
`Ω = ℝ` for `Y = X_t = Spec ℚ`. -/
noncomputable def realUnitIntervalIncidence (Z : ChowGroup (Spec (.of ℚ)) 0) (_ : ℕ) :
    Set (Set.Icc (0 : ℝ) 1 × ℝ) :=
  {p | (ChowGroup.equivIntOfUnique (Spec (.of ℚ)) Z : ℝ) * p.2 = 0}

/-- Membership characterization for `realUnitIntervalIncidence Z ν`. -/
@[simp, grind =] lemma mem_realUnitIntervalIncidence_iff (Z : ChowGroup (Spec (.of ℚ)) 0)
    (ν : ℕ) (p : Set.Icc (0 : ℝ) 1 × ℝ) :
    p ∈ realUnitIntervalIncidence Z ν ↔
      (ChowGroup.equivIntOfUnique (Spec (.of ℚ)) Z : ℝ) * p.2 = 0 := by rfl

/-- `realUnitIntervalIncidence` is a closed proper incidence family by compactness of `[0, 1]`. -/
scoped instance instIsClosedProperIncidenceRealUnitInterval :
    IsClosedProperIncidence (X := fun _ : ℝ ↦ Spec (.of ℚ))
      (fun _ : ℝ ↦ AddMonoidHom.id _) realScalingChowSubgroup realUnitIntervalIncidence :=
  IsClosedProperIncidence.of_compactSpace _ _ _
    (fun _ _ ↦ isClosed_eq (continuous_const.mul continuous_snd) continuous_const) fun hp ↦ hp

/-- `realUnitIntervalIncidence` covers `chowSubgroupLocus` for `realScalingChowSubgroup`. -/
theorem hasChowHilbertCovering_realUnitIntervalIncidence : HasChowHilbertCovering
    (X := fun _ : ℝ ↦ Spec (.of ℚ)) (fun _ ↦ .id _) realScalingChowSubgroup
    realUnitIntervalIncidence := fun _ _ ht ↦ ⟨0, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ht⟩

/-- When `deg Z ≠ 0` in `CH_0(Spec ℚ)`, every projected slice of `realUnitIntervalIncidence Z`
equals `{0}` and has empty interior in `ℝ`. -/
theorem interior_snd_realUnitIntervalIncidence_eq_empty {Z : ChowGroup (Spec (.of ℚ)) 0}
    (hZ : ChowGroup.equivIntOfUnique (Spec (.of ℚ)) Z ≠ 0) (ν : ℕ) :
    interior (Prod.snd '' realUnitIntervalIncidence Z ν) = ∅ := by
  have himg : Prod.snd '' realUnitIntervalIncidence Z ν = {(0 : ℝ)} := by
    ext t
    simp only [Set.mem_image, mem_realUnitIntervalIncidence_iff, Prod.exists, exists_eq_right,
      mul_eq_zero, Int.cast_eq_zero, hZ, false_or, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ht⟩⟩
  rw [himg, interior_singleton]

/-- Concrete Baire dense-complement witness on `[0, 1] × ℝ` for any nonzero `Z ∈ CH_0(Spec ℚ)`. -/
theorem dense_compl_realScalingChowSubgroupLocus {Z : ChowGroup (Spec (.of ℚ)) 0}
    (hZ : ChowGroup.equivIntOfUnique (Spec (.of ℚ)) Z ≠ 0) :
    Dense (chowSubgroupLocus (X := fun _ : ℝ ↦ Spec (.of ℚ)) (fun _ ↦ .id _)
      realScalingChowSubgroup Z)ᶜ :=
  dense_compl_chowSubgroupLocus_of_interior_eq_empty (fun _ ↦ .id _) realScalingChowSubgroup
    realUnitIntervalIncidence hasChowHilbertCovering_realUnitIntervalIncidence
    (interior_snd_realUnitIntervalIncidence_eq_empty hZ)

/-- Negative covering witness and negative soundness witness on `[0, 1] × ℝ` over `Spec ℚ`. -/
theorem exists_separating_incidence_witnesses_specRat :
    (∃ locus : ChowGroup (Spec (.of ℚ)) 0 → ∀ _ : ℕ, Set (Set.Icc (0 : ℝ) 1 × ℝ),
      IsClosedProperIncidence (X := fun _ ↦ Spec (.of ℚ)) (fun _ ↦ .id _)
        realScalingChowSubgroup locus ∧
      ¬ HasChowHilbertCovering (X := fun _ ↦ Spec (.of ℚ)) (fun _ ↦ .id _)
        realScalingChowSubgroup locus) ∧
    (∃ locus : ChowGroup (Spec (.of ℚ)) 0 → ∀ _ : ℕ, Set (Set.Icc (0 : ℝ) 1 × ℝ),
      HasChowHilbertCovering (X := fun _ ↦ Spec (.of ℚ)) (fun _ ↦ .id _)
        realScalingChowSubgroup locus ∧
      ¬ IsClosedProperIncidence (X := fun _ ↦ Spec (.of ℚ)) (fun _ ↦ .id _)
        realScalingChowSubgroup locus) := by
  refine ⟨⟨fun _ _ ↦ ∅,
      IsClosedProperIncidence.of_compactSpace _ _ _ (fun _ _ ↦ isClosed_empty) False.elim,
      fun hcov ↦ let ⟨_, _, hmem⟩ := hcov 0 (t := 0) (by simp); hmem⟩,
    ⟨fun _ _ ↦ Set.univ, fun _ _ _ ↦ ⟨0, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, trivial⟩,
      fun hinc ↦ ?_⟩⟩
  have hmem := hinc.snd_mem_chowSubgroupLocus (Z := unitPointChowClass ℚ) (ν := 0)
    (p := (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, 1)) trivial
  simp at hmem

/-- Subgroup family on `CH_0(Spec ℚ)` over `ℝ` equal to `⊤` at irrationals and `⊥` at rationals. -/
noncomputable def irratChowSubgroup (t : ℝ) : AddSubgroup (ChowGroup (Spec (.of ℚ)) 0) :=
  ⨆ (_ : Irrational t), ⊤

/-- A nonzero cycle `Z` lies in `irratChowSubgroup t` iff `t` is irrational. -/
lemma mem_irratChowSubgroup_iff_of_ne_zero {t : ℝ} {Z : ChowGroup (Spec (.of ℚ)) 0}
    (hZ : Z ≠ 0) : Z ∈ irratChowSubgroup t ↔ Irrational t := by
  by_cases ht : Irrational t <;> simp [irratChowSubgroup, ht, hZ]
/-- The set `{t : ℝ | Irrational t}` of irrational real numbers admits no countable closed cover. -/
theorem not_hasCountableClosedCover_irrational :
    ¬ HasCountableClosedCover {t : ℝ | Irrational t} := by
  rintro ⟨F, hF, hcov⟩
  have hnd (ν : ℕ) : IsNowhereDense (F ν) := by
    rw [(hF ν).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hsub : F ν ⊆ {t : ℝ | Irrational t} := hcov ▸ Set.subset_iUnion F ν
    obtain ⟨_, hyU, q, rfl⟩ :=
      Rat.denseRange_cast.inter_open_nonempty (interior (F ν)) isOpen_interior ⟨x, hx⟩
    exact Rat.not_irrational q (hsub (interior_subset hyU))
  exact not_isMeagre_of_isGδ_of_dense .setOfPred_irrational dense_irrational
    (hcov ▸ isMeagre_iUnion fun ν ↦ (hnd ν).isMeagre)

/-- **Baire non-`F_σ` obstruction for Chow subgroup loci**: over `Ω = ℝ` with `Y = X_t = Spec ℚ`,
the irrational subgroup locus `chowSubgroupLocus (fun _ ↦ id) irratChowSubgroup Z` of any nonzero
`Z ∈ CH_0(Spec ℚ)` admits no countable closed cover. -/
theorem not_hasCountableClosedCover_irratChowSubgroupLocus {Z : ChowGroup (Spec (.of ℚ)) 0}
    (hZ : Z ≠ 0) : ¬ HasCountableClosedCover (chowSubgroupLocus (X := fun _ : ℝ ↦ Spec (.of ℚ))
      (fun _ : ℝ ↦ AddMonoidHom.id _) irratChowSubgroup Z) := by
  have hlocus : chowSubgroupLocus (X := fun _ : ℝ ↦ Spec (.of ℚ))
      (fun _ : ℝ ↦ AddMonoidHom.id _) irratChowSubgroup Z = {t : ℝ | Irrational t} :=
    Set.ext fun _ ↦ mem_irratChowSubgroup_iff_of_ne_zero hZ
  exact hlocus ▸ not_hasCountableClosedCover_irrational
end Witnesses
end TauCeti.AlgebraicGeometry.Chow
