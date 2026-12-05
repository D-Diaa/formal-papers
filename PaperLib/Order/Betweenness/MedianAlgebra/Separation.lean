module

public import PaperLib.Order.Betweenness.MedianAlgebra.Gate
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Zorn

/-!
# Median Algebras: Half-Spaces, Walls, Separation, Transversality, and Median Closures

Foundational half-space and wall theory of median algebras inside `namespace PaperLib`, extending
`PaperLib.Order.Betweenness.MedianAlgebra.Gate`:

1. **Half-spaces and walls**: `PaperLib.MedianAlgebra.IsHalfSpace`,
   `PaperLib.MedianAlgebra.HalfSpace`, `PaperLib.MedianAlgebra.halfSpaceComplSetoid`,
   `PaperLib.MedianAlgebra.Wall`, `PaperLib.MedianAlgebra.wallEvalHom`, and section-independence
   for evaluation morphisms into cubes `W → Bool`.
2. **Separation theorems**: `PaperLib.MedianAlgebra.Separates`,
   `PaperLib.MedianAlgebra.sepHalfSpaces`, half-space separation of disjoint nonempty convex sets
   via Zorn's lemma (`PaperLib.MedianAlgebra.nonempty_sepHalfSpaces_of_disjoint`), and
   point-reduction for separation from a gate-convex set
   (`PaperLib.MedianAlgebra.exists_sepHalfSpaces_eq_singleton`).
3. **Separating and transverse wall families**: `PaperLib.MedianAlgebra.IsSeparatingWalls`,
   `PaperLib.MedianAlgebra.IsTransverseWalls`, `PaperLib.MedianAlgebra.AreTransverseWalls`, the
   four-quadrant characterization, and finite pairwise transversality via Helly's theorem
   (`PaperLib.MedianAlgebra.isTransverseWalls_finite_iff_pairwise`).
4. **Finite Boolean cubes and finite median closures**: Complete classification of half-spaces
   and walls on `Fin n → Bool` (`PaperLib.MedianAlgebra.isHalfSpace_fin_bool_iff`,
   `PaperLib.MedianAlgebra.isSeparatingWalls_univ_fin_bool`,
   `PaperLib.MedianAlgebra.areTransverseWalls_fin_bool`), together with
   `PaperLib.MedianAlgebra.medianClosure` and `PaperLib.MedianAlgebra.finite_medianClosure`.
5. **Nontrivial positive and negative witnesses**: Separating coordinate half-spaces on
   `Fin 2 → Bool`, non-half-space convex sets, transverse versus non-transverse walls on
   `Fin 2 → Bool` and the 3-chain `Fin 3`, and the `Empty` boundary witness for
   `IsTransverseWalls ∅`.

## Main declarations

- `PaperLib.MedianAlgebra.IsHalfSpace`, `PaperLib.MedianAlgebra.HalfSpace`,
  `PaperLib.MedianAlgebra.halfSpaceComplSetoid`, `PaperLib.MedianAlgebra.Wall`,
  `PaperLib.MedianAlgebra.HalfSpace.toWall`, `PaperLib.MedianAlgebra.Wall.mk_eq_mk_iff`,
  `PaperLib.MedianAlgebra.wallEvalHom`
- `PaperLib.MedianAlgebra.Separates`, `PaperLib.MedianAlgebra.sepHalfSpaces`,
  `PaperLib.MedianAlgebra.nonempty_sepHalfSpaces_of_disjoint`,
  `PaperLib.MedianAlgebra.exists_sepHalfSpaces_eq_singleton`
- `PaperLib.MedianAlgebra.IsSeparatingWalls`, `PaperLib.MedianAlgebra.IsTransverseWalls`,
  `PaperLib.MedianAlgebra.AreTransverseWalls`,
  `PaperLib.MedianAlgebra.isTransverseWalls_finite_iff_pairwise`
- `PaperLib.MedianAlgebra.halfSpaceCoord`, `PaperLib.MedianAlgebra.isHalfSpace_fin_bool_iff`,
  `PaperLib.MedianAlgebra.isSeparatingWalls_univ_fin_bool`,
  `PaperLib.MedianAlgebra.areTransverseWalls_fin_bool`,
  `PaperLib.MedianAlgebra.isTransverseWalls_univ_fin_bool`
- `PaperLib.MedianAlgebra.medianClosure`, `PaperLib.MedianAlgebra.finite_medianClosure`
-/

public section

namespace PaperLib

namespace MedianAlgebra

/-! ### Half-spaces and walls -/

section IsHalfSpaceSection

variable {M : Type*} [MedianAlgebra M]

/-- A subset `h : Set M` is a **half-space** if `h` and `hᶜ` are both nonempty and convex. -/
@[expose] def IsHalfSpace (h : Set M) : Prop :=
  h.Nonempty ∧ hᶜ.Nonempty ∧ IsConvex h ∧ IsConvex hᶜ

lemma isHalfSpace_def (h : Set M) :
    IsHalfSpace h = (h.Nonempty ∧ hᶜ.Nonempty ∧ IsConvex h ∧ IsConvex hᶜ) := rfl

@[grind =] lemma isHalfSpace_iff {h : Set M} :
    IsHalfSpace h ↔ h.Nonempty ∧ hᶜ.Nonempty ∧ IsConvex h ∧ IsConvex hᶜ := Iff.rfl

/-- A half-space is nonempty. -/
theorem IsHalfSpace.nonempty {h : Set M} (hh : IsHalfSpace h) : h.Nonempty := hh.1

/-- The complement of a half-space is nonempty. -/
theorem IsHalfSpace.compl_nonempty {h : Set M} (hh : IsHalfSpace h) : hᶜ.Nonempty := hh.2.1

/-- A half-space is convex. -/
theorem IsHalfSpace.isConvex {h : Set M} (hh : IsHalfSpace h) : IsConvex h := hh.2.2.1

/-- The complement of a half-space is convex. -/
theorem IsHalfSpace.compl_isConvex {h : Set M} (hh : IsHalfSpace h) : IsConvex hᶜ := hh.2.2.2

/-- The complement of a half-space is a half-space. -/
theorem IsHalfSpace.compl {h : Set M} (hh : IsHalfSpace h) : IsHalfSpace hᶜ :=
  ⟨hh.2.1, by rw [_root_.compl_compl]; exact hh.1,
    hh.2.2.2, by rw [_root_.compl_compl]; exact hh.2.2.1⟩

theorem isHalfSpace_compl_iff {h : Set M} : IsHalfSpace hᶜ ↔ IsHalfSpace h :=
  ⟨fun hc ↦ compl_compl h ▸ hc.compl, IsHalfSpace.compl⟩

/-- Indicator homomorphism `M → Bool` sending `x ↦ decide (x ∈ h)` for a half-space `h`. -/
@[expose] noncomputable def IsHalfSpace.medianHomBool {h : Set M} (hh : IsHalfSpace h) :
    MedianHom M Bool where
  toFun x := @decide (x ∈ h) (Classical.propDecidable _)
  map_median' x y z := by
    classical
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff, Bool.median_eq_true_iff]
    constructor
    · intro hm
      by_contra hnot
      push Not at hnot
      by_cases hx : x ∈ h
      · have hy : y ∈ hᶜ := fun hy ↦ hnot.1 hx hy
        have hz : z ∈ hᶜ := fun hz ↦ hnot.2.2 hz hx
        rw [median_rotate x y z] at hm
        exact (hh.compl_isConvex hy hz (median_mem_interval y z x)) hm
      · by_cases hy : y ∈ h
        · have hz : z ∈ hᶜ := fun hz ↦ hnot.2.1 hy hz
          rw [median_rotate x y z, median_rotate y z x] at hm
          exact (hh.compl_isConvex hz hx (median_mem_interval z x y)) hm
        · exact (hh.compl_isConvex hx hy (median_mem_interval x y z)) hm
    · rintro (⟨hx, hy⟩ | ⟨hy, hz⟩ | ⟨hz, hx⟩)
      · exact hh.isConvex hx hy (median_mem_interval x y z)
      · rw [median_rotate x y z]
        exact hh.isConvex hy hz (median_mem_interval y z x)
      · rw [median_rotate x y z, median_rotate y z x]
        exact hh.isConvex hz hx (median_mem_interval z x y)

lemma IsHalfSpace.medianHomBool_def {h : Set M} (hh : IsHalfSpace h) :
    ⇑hh.medianHomBool = fun x ↦ @decide (x ∈ h) (Classical.propDecidable _) := rfl

@[simp, grind =] lemma IsHalfSpace.medianHomBool_eq_true_iff {h : Set M}
    (hh : IsHalfSpace h) (x : M) : hh.medianHomBool x = true ↔ x ∈ h := by
  classical
  exact decide_eq_true_iff

@[simp, grind =] lemma IsHalfSpace.medianHomBool_eq_false_iff {h : Set M}
    (hh : IsHalfSpace h) (x : M) : hh.medianHomBool x = false ↔ x ∉ h := by
  classical
  exact decide_eq_false_iff_not

lemma IsHalfSpace.medianHomBool_apply {h : Set M} (hh : IsHalfSpace h) (x : M)
    [Decidable (x ∈ h)] : hh.medianHomBool x = decide (x ∈ h) :=
  Bool.eq_iff_iff.mpr (by simp [hh.medianHomBool_eq_true_iff])

/-- The preimage of a half-space under a `MedianHom` is a half-space provided both the preimage
and its complement are nonempty. -/
theorem IsHalfSpace.preimage {N : Type*} [MedianAlgebra N] {h : Set N} (hh : IsHalfSpace h)
    (f : MedianHom M N) (hne₁ : (f ⁻¹' h).Nonempty) (hne₂ : (f ⁻¹' h)ᶜ.Nonempty) :
    IsHalfSpace (f ⁻¹' h) :=
  ⟨hne₁, hne₂, hh.isConvex.preimage f, hh.compl_isConvex.preimage f⟩

/-- The preimage of a half-space under a surjective `MedianHom` is a half-space. -/
theorem IsHalfSpace.preimage_of_surjective {N : Type*} [MedianAlgebra N] {h : Set N}
    (hh : IsHalfSpace h) {f : MedianHom M N} (hf : Function.Surjective f) :
    IsHalfSpace (f ⁻¹' h) := by
  obtain ⟨y₁, hy₁⟩ := hh.nonempty
  obtain ⟨y₂, hy₂⟩ := hh.compl_nonempty
  obtain ⟨x₁, rfl⟩ := hf y₁
  obtain ⟨x₂, rfl⟩ := hf y₂
  exact hh.preimage f ⟨x₁, hy₁⟩ ⟨x₂, hy₂⟩

end IsHalfSpaceSection

/-- Bundled half-space of a median algebra `M`. -/
structure HalfSpace (M : Type*) [MedianAlgebra M] where
  /-- The underlying subset of a half-space. -/
  carrier : Set M
  /-- Proof that `carrier` is a half-space. -/
  isHalfSpace' : IsHalfSpace carrier

section HalfSpacesAndWalls

variable {M : Type*} [MedianAlgebra M]

namespace HalfSpace

/-- `SetLike` instance for `HalfSpace M`. -/
instance instSetLike : SetLike (HalfSpace M) M where
  coe h := h.carrier
  coe_injective h₁ h₂ eq := by cases h₁; cases h₂; congr

/-- Two half-spaces are equal iff they have the same elements. -/
@[ext] theorem ext {h₁ h₂ : HalfSpace M} (h : ∀ x, x ∈ h₁ ↔ x ∈ h₂) : h₁ = h₂ := SetLike.ext h

@[simp] lemma coe_mk (s : Set M) (hs : IsHalfSpace s) :
    ((⟨s, hs⟩ : HalfSpace M) : Set M) = s := rfl

@[simp, grind =] lemma mem_mk {s : Set M} (hs : IsHalfSpace s) {x : M} :
    x ∈ (⟨s, hs⟩ : HalfSpace M) ↔ x ∈ s := Iff.rfl

/-- Canonical equivalence between `HalfSpace M` and `{h : Set M // IsHalfSpace h}`. -/
@[expose] def equivSubtype : HalfSpace M ≃ {h : Set M // IsHalfSpace h} where
  toFun h := ⟨h.carrier, h.isHalfSpace'⟩
  invFun h := ⟨h.1, h.2⟩
  left_inv h := by cases h; rfl
  right_inv h := by cases h; rfl

/-- The underlying `IsHalfSpace` property of a bundled `HalfSpace`. -/
protected theorem isHalfSpace (h : HalfSpace M) : IsHalfSpace (h : Set M) := h.isHalfSpace'

/-- Every half-space is nonempty. -/
protected theorem nonempty (h : HalfSpace M) : (h : Set M).Nonempty := h.isHalfSpace.nonempty

/-- The complement of every half-space is nonempty. -/
protected theorem compl_nonempty (h : HalfSpace M) : (h : Set M)ᶜ.Nonempty :=
  h.isHalfSpace.compl_nonempty

/-- Every half-space is convex. -/
protected theorem isConvex (h : HalfSpace M) : IsConvex (h : Set M) := h.isHalfSpace.isConvex

/-- The complement of every half-space is convex. -/
protected theorem compl_isConvex (h : HalfSpace M) : IsConvex (h : Set M)ᶜ :=
  h.isHalfSpace.compl_isConvex

/-- Complementary half-space of `h : HalfSpace M`. -/
@[expose] def compl (h : HalfSpace M) : HalfSpace M := ⟨(h : Set M)ᶜ, h.isHalfSpace.compl⟩

@[simp] lemma coe_compl (h : HalfSpace M) : (h.compl : Set M) = (h : Set M)ᶜ := rfl

@[simp, grind =] lemma mem_compl_iff (h : HalfSpace M) (x : M) : x ∈ h.compl ↔ x ∉ h := Iff.rfl

@[simp, grind =] lemma compl_compl (h : HalfSpace M) : h.compl.compl = h :=
  SetLike.coe_injective (_root_.compl_compl (h : Set M))

/-- Indicator homomorphism `MedianHom M Bool` associated to `h : HalfSpace M`. -/
@[expose] noncomputable def toMedianHom (h : HalfSpace M) : MedianHom M Bool :=
  h.isHalfSpace.medianHomBool

lemma toMedianHom_def (h : HalfSpace M) : h.toMedianHom = h.isHalfSpace.medianHomBool := rfl

@[simp, grind =] lemma toMedianHom_eq_true_iff (h : HalfSpace M) (x : M) :
    h.toMedianHom x = true ↔ x ∈ h := h.isHalfSpace.medianHomBool_eq_true_iff x

@[simp, grind =] lemma toMedianHom_eq_false_iff (h : HalfSpace M) (x : M) :
    h.toMedianHom x = false ↔ x ∉ h := h.isHalfSpace.medianHomBool_eq_false_iff x

lemma toMedianHom_apply (h : HalfSpace M) (x : M) [Decidable (x ∈ h)] :
    h.toMedianHom x = decide (x ∈ h) := h.isHalfSpace.medianHomBool_apply x

@[simp] lemma toMedianHom_compl (h : HalfSpace M) (x : M) :
    h.compl.toMedianHom x = !(h.toMedianHom x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [toMedianHom_eq_true_iff, mem_compl_iff, Bool.not_eq_true', toMedianHom_eq_false_iff]

end HalfSpace

variable (M) in
/-- Equivalence relation on `HalfSpace M` identifying each half-space with its complement. -/
@[expose] def halfSpaceComplSetoid : Setoid (HalfSpace M) where
  r h₁ h₂ := (h₁ : Set M) = h₂ ∨ (h₁ : Set M) = (h₂ : Set M)ᶜ
  iseqv := ⟨
    fun _ ↦ Or.inl rfl,
    fun {_ _} h ↦ h.elim (fun e ↦ Or.inl e.symm)
      (fun e ↦ Or.inr (by rw [e, compl_compl])),
    fun {_ _ _} h₁₂ h₂₃ ↦ by
      rcases h₁₂ with e₁₂ | e₁₂ <;> rcases h₂₃ with e₂₃ | e₂₃
      · exact Or.inl (e₁₂.trans e₂₃)
      · exact Or.inr (e₁₂.trans e₂₃)
      · exact Or.inr (e₁₂.trans (congrArg compl e₂₃))
      · exact Or.inl (e₁₂.trans (e₂₃ ▸ compl_compl _))⟩

lemma halfSpaceComplSetoid_iff {h₁ h₂ : HalfSpace M} :
    halfSpaceComplSetoid M h₁ h₂ ↔ (h₁ : Set M) = h₂ ∨ (h₁ : Set M) = (h₂ : Set M)ᶜ := Iff.rfl

variable (M) in
/-- A **wall** in a median algebra `M` is an unordered pair `{h, hᶜ}` of complementary
half-spaces, modeled as the quotient of `HalfSpace M` by `halfSpaceComplSetoid M`. -/
@[expose] def Wall := Quotient (halfSpaceComplSetoid M)

/-- The wall associated to a half-space `h : HalfSpace M`. -/
@[expose] def HalfSpace.toWall (h : HalfSpace M) : Wall M := Quotient.mk (halfSpaceComplSetoid M) h

lemma HalfSpace.toWall_def (h : HalfSpace M) :
    h.toWall = Quotient.mk (halfSpaceComplSetoid M) h := rfl

@[simp] lemma HalfSpace.toWall_compl (h : HalfSpace M) : h.compl.toWall = h.toWall :=
  Quotient.sound (Or.inr rfl)

namespace Wall

/-- Two half-spaces define the same wall iff they are equal or complementary. -/
@[simp] theorem mk_eq_mk_iff {h₁ h₂ : HalfSpace M} :
    h₁.toWall = h₂.toWall ↔ h₁ = h₂ ∨ h₁ = h₂.compl := by
  change Quotient.mk (halfSpaceComplSetoid M) h₁ = Quotient.mk (halfSpaceComplSetoid M) h₂ ↔ _
  rw [Quotient.eq, halfSpaceComplSetoid_iff]
  simp only [SetLike.coe_set_eq, ← HalfSpace.coe_compl]

/-- Every wall is represented by a half-space. -/
theorem exists_rep (w : Wall M) : ∃ h : HalfSpace M, h.toWall = w := Quotient.exists_rep w

end Wall

/-- Evaluation morphism `M → (W → Bool)` determined by a section `σ` choosing one half-space per
wall in `W`. -/
@[expose] noncomputable def wallEvalHom {W : Set (Wall M)} (σ : W → HalfSpace M)
    (_hσ : ∀ w, (σ w).toWall = w.1) : MedianHom M (W → Bool) :=
  Pi.medianHomPi fun w ↦ (σ w).toMedianHom

lemma wallEvalHom_def {W : Set (Wall M)} (σ : W → HalfSpace M) (hσ : ∀ w, (σ w).toWall = w.1) :
    ⇑(wallEvalHom σ hσ) = fun x w ↦ (σ w).toMedianHom x := rfl

@[simp, grind =] lemma wallEvalHom_apply {W : Set (Wall M)} (σ : W → HalfSpace M)
    (hσ : ∀ w, (σ w).toWall = w.1) (x : M) (w : W) :
    wallEvalHom σ hσ x w = (σ w).toMedianHom x := rfl

private noncomputable def wallSectionEquiv {W : Set (Wall M)} (σ₁ σ₂ : W → HalfSpace M) :
    MedianEquiv (W → Bool) (W → Bool) :=
  Pi.medianEquiv fun w ↦
    @ite (MedianEquiv Bool Bool) (σ₁ w = σ₂ w) (Classical.propDecidable _)
      (MedianEquiv.refl Bool) Bool.notMedianEquiv

private lemma wallSectionEquiv_comp_wallEvalHom {W : Set (Wall M)} (σ₁ σ₂ : W → HalfSpace M)
    (hσ₁ : ∀ w, (σ₁ w).toWall = w.1) (hσ₂ : ∀ w, (σ₂ w).toWall = w.1) :
    (wallSectionEquiv σ₁ σ₂).toMedianHom.comp (wallEvalHom σ₂ hσ₂) = wallEvalHom σ₁ hσ₁ := by
  ext x w
  dsimp only [wallSectionEquiv]
  simp only [MedianHom.comp_apply, MedianEquiv.coe_toMedianHom, Pi.medianEquiv_apply,
    wallEvalHom_apply]
  split_ifs with heq
  · simp only [MedianEquiv.refl_apply, heq]
  · rcases Wall.mk_eq_mk_iff.mp ((hσ₁ w).trans (hσ₂ w).symm) with h | h
    · exact absurd h heq
    · simp only [Bool.notMedianEquiv_apply, h, HalfSpace.toMedianHom_compl]

end HalfSpacesAndWalls

/-! ### Separation theorems and wall transversality -/

section SeparationAndTransversality

variable {M : Type*} [MedianAlgebra M]

/-- A half-space `h` **separates** `A` from `B` if `A ⊆ h` and `B ⊆ hᶜ`. -/
@[expose] def Separates (h : HalfSpace M) (A B : Set M) : Prop :=
  A ⊆ (h : Set M) ∧ B ⊆ (h : Set M)ᶜ

lemma separates_def (h : HalfSpace M) (A B : Set M) :
    Separates h A B = (A ⊆ (h : Set M) ∧ B ⊆ (h : Set M)ᶜ) := rfl

@[simp, grind =] lemma separates_iff {h : HalfSpace M} {A B : Set M} :
    Separates h A B ↔ A ⊆ (h : Set M) ∧ B ⊆ (h : Set M)ᶜ := Iff.rfl

/-- Sets separated by a half-space are disjoint. -/
theorem Separates.disjoint {h : HalfSpace M} {A B : Set M} (hs : Separates h A B) :
    Disjoint A B := Set.disjoint_left.mpr fun _ hxA hxB ↦ hs.2 hxB (hs.1 hxA)

theorem separates_compl_iff {h : HalfSpace M} {A B : Set M} :
    Separates h.compl A B ↔ Separates h B A := by
  simp only [separates_iff, HalfSpace.coe_compl, compl_compl, and_comm]

/-- The set of half-spaces separating `A` from `B`. -/
@[expose] def sepHalfSpaces (A B : Set M) : Set (HalfSpace M) := {h : HalfSpace M | Separates h A B}

lemma sepHalfSpaces_def (A B : Set M) :
    sepHalfSpaces A B = {h : HalfSpace M | Separates h A B} := rfl

@[simp, grind =] lemma mem_sepHalfSpaces_iff {h : HalfSpace M} {A B : Set M} :
    h ∈ sepHalfSpaces A B ↔ Separates h A B := Iff.rfl

private theorem isConvex_interval_union {H : Set M} (hH : IsConvex H) (x : M) :
    IsConvex {u : M | ∃ h ∈ H, u ∈ interval h x} := by
  rintro u₁ ⟨h₁, hh₁, hu₁⟩ u₂ ⟨h₂, hh₂, hu₂⟩ v hv
  refine ⟨median h₁ h₂ v, hH hh₁ hh₂ (median_mem_interval h₁ h₂ v), ?_⟩
  rw [mem_interval_iff] at hu₁ hu₂ hv ⊢
  let π := fun t ↦ median v x t
  have hproj (u h₀ : M) (hu : median h₀ x u = u) : median v (π u) (π h₀) = π h₀ := by
    have hu' : π u = median (π h₀) x (π u) := by
      calc π u = π (median h₀ x u) := by rw [hu]
        _ = median (π h₀) (π x) (π u) := median_distrib_three v x h₀ x u
        _ = median (π h₀) x (π u) := by rw [show π x = x from median_self_right v x]
    calc median v (π u) (π h₀) = median v (π h₀) (π u) := median_comm_right _ _ _
      _ = median v (π h₀) (median (π h₀) x (π u)) := by rw [← hu']
      _ = median (median v (π h₀) (π h₀)) (median v (π h₀) x) (π u) :=
          median_distrib_right v (π h₀) (π h₀) x (π u)
      _ = π h₀ := by rw [median_self_right, median_comm_right v (π h₀) x, median_absorb_right,
          median_self_left]
  have huv : median (π u₁) (π u₂) v = v := by
    have hπv : π v = v := median_self_mid v x
    calc median (π u₁) (π u₂) v = median (π u₁) (π u₂) (π v) := by rw [hπv]
      _ = π (median u₁ u₂ v) := (median_distrib_three v x u₁ u₂ v).symm
      _ = v := by rw [hv, hπv]
  have hv21 : median v (π u₂) (π h₁) = v := by
    calc median v (π u₂) (π h₁)
        = median v (π u₂) (median v (π u₁) (π h₁)) := by rw [hproj u₁ h₁ hu₁]
      _ = median (median v (π u₂) v) (median v (π u₂) (π u₁)) (π h₁) :=
          median_distrib_right v (π u₂) v (π u₁) (π h₁)
      _ = v := by rw [median_self_mid, median_comm_right v (π u₂) (π u₁),
          median_rotate v (π u₁) (π u₂), huv, median_self_left]
  have h12v : median (π h₁) (π h₂) v = v := by
    calc median (π h₁) (π h₂) v
        = median v (π h₁) (π h₂) := (median_rotate v (π h₁) (π h₂)).symm
      _ = median v (π h₁) (median v (π u₂) (π h₂)) := by rw [hproj u₂ h₂ hu₂]
      _ = median (median v (π h₁) v) (median v (π h₁) (π u₂)) (π h₂) :=
          median_distrib_right v (π h₁) v (π u₂) (π h₂)
      _ = v := by rw [median_self_mid, median_comm_right v (π h₁) (π u₂), hv21, median_self_left]
  calc median (median h₁ h₂ v) x v = median v x (median h₁ h₂ v) := median_comm_outer _ _ _
    _ = median (π h₁) (π h₂) (π v) := median_distrib_three v x h₁ h₂ v
    _ = v := by rw [show π v = v from median_self_mid v x, h12v]

private theorem sep_contradiction_aux {h₁ h₂ z x y b₁ b₂ : M}
    (hb₁ : b₁ ∈ interval h₁ x) (hb₂ : b₂ ∈ interval h₂ y) (hz : z ∈ interval x y) :
    median b₁ b₂ z ∈ interval (median h₁ h₂ (median b₁ b₂ z)) z := by
  let w := median b₁ b₂ z; let π := fun u ↦ median z w u
  have hw₁ : π b₁ = w :=
    ((median_comm_outer z w b₁).trans (median_comm_right b₁ w z)).trans
      (by dsimp only [w]; rw [median_comm_right b₁ b₂ z]; exact median_mem_interval b₁ z b₂)
  have hw₂ : π b₂ = w :=
    ((median_comm_outer z w b₂).trans (median_comm_right b₂ w z)).trans
      (by dsimp only [w]; rw [median_rotate b₁ b₂ z]; exact median_mem_interval b₂ z b₁)
  have ha₁ : median (π h₁) (π x) w = w := by
    calc median (π h₁) (π x) w = median (π h₁) (π x) (π b₁) := by rw [hw₁]
      _ = π (median h₁ x b₁) := (median_distrib_three z w h₁ x b₁).symm
      _ = w := by rw [mem_interval_iff.mp hb₁, hw₁]
  have ha₂ : median (π h₂) (π y) w = w := by
    calc median (π h₂) (π y) w = median (π h₂) (π y) (π b₂) := by rw [hw₂]
      _ = π (median h₂ y b₂) := (median_distrib_three z w h₂ y b₂).symm
      _ = w := by rw [mem_interval_iff.mp hb₂, hw₂]
  have hxy : median (π x) (π y) z = z := by
    have hπz : π z = z := median_self_mid z w
    calc median (π x) (π y) z = median (π x) (π y) (π z) := by rw [hπz]
      _ = π (median x y z) := (median_distrib_three z w x y z).symm
      _ = z := by rw [mem_interval_iff.mp hz, hπz]
  let p := median (π h₁) (π h₂) w
  have hpz : median z w p = p := by
    dsimp only [p]
    rw [median_distrib_three z w (median z w h₁) (median z w h₂) w,
      median_absorb_right z w h₁, median_absorb_right z w h₂, median_self_right z w]
  have hpx : median p (π x) w = w := by
    have hp_rot : p = median w (π h₂) (π h₁) := by
      dsimp only [p]
      rw [median_rotate (π h₁) (π h₂) w, median_comm_left (π h₂) w (π h₁)]
    calc median p (π x) w = median (median w (π h₂) (π h₁)) (π x) w := by rw [hp_rot]
      _ = median w (median (π h₂) (π x) w) (median (π h₁) (π x) w) :=
          median_distrib w (π h₂) (π h₁) (π x) w
      _ = w := by rw [ha₁, median_self_mid]
  have hpy : median p (π y) w = w := by
    have hp_rot : p = median w (π h₁) (π h₂) := by
      dsimp only [p]; exact (median_rotate w (π h₁) (π h₂)).symm
    calc median p (π y) w = median (median w (π h₁) (π h₂)) (π y) w := by rw [hp_rot]
      _ = median w (median (π h₁) (π y) w) (median (π h₂) (π y) w) :=
          median_distrib w (π h₁) (π h₂) (π y) w
      _ = w := by rw [ha₂, median_self_mid]
  have hpw : p = w := by
    calc p = median p w z := hpz.symm.trans (median_comm_outer z w p)
      _ = median p w (median (π x) (π y) z) := by rw [hxy]
      _ = median (median p w (π x)) (median p w (π y)) z := median_distrib_right p w (π x) (π y) z
      _ = w := by rw [median_comm_right p w (π x), hpx, median_comm_right p w (π y), hpy,
          median_self_left]
  rw [mem_interval_iff]
  calc median (median h₁ h₂ w) z w = median z w (median h₁ h₂ w) := median_rotate _ _ _
    _ = median (π h₁) (π h₂) (π w) := median_distrib_three z w h₁ h₂ w
    _ = w := by rw [show π w = w from median_self_right z w]; exact hpw

/-- **Roller's separation theorem**: any two disjoint nonempty convex subsets of a median algebra
are separated by at least one half-space. -/
theorem nonempty_sepHalfSpaces_of_disjoint {A B : Set M} (hA : IsConvex A) (hB : IsConvex B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hd : Disjoint A B) :
    (sepHalfSpaces A B).Nonempty := by
  let 𝔓 : Set (Set M) := {V : Set M | IsConvex V ∧ A ⊆ V ∧ Disjoint V B}
  obtain ⟨H, _, hHmax⟩ := zorn_subset_nonempty 𝔓 (fun c hc hchain ⟨V₀, hV₀⟩ ↦ by
    refine ⟨⋃₀ c, ⟨?_, (hc hV₀).2.1.trans (Set.subset_sUnion_of_mem hV₀),
      Set.disjoint_left.mpr fun _ ⟨V, hV, hxV⟩ hxB ↦ Set.disjoint_left.mp (hc hV).2.2 hxV hxB⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro x ⟨V₁, hV₁, hx⟩ y ⟨V₂, hV₂, hy⟩ u hu
    rcases hchain.total hV₁ hV₂ with h12 | h21
    · exact Set.subset_sUnion_of_mem hV₂ ((hc hV₂).1 (h12 hx) hy hu)
    · exact Set.subset_sUnion_of_mem hV₁ ((hc hV₁).1 hx (h21 hy) hu)) A ⟨hA, Set.Subset.rfl, hd⟩
  obtain ⟨hHconv, hAH, hHB⟩ := hHmax.prop
  have hHne : H.Nonempty := hAne.mono hAH
  have hHcne : Hᶜ.Nonempty := let ⟨b, hb⟩ := hBne; ⟨b, fun hbH ↦ Set.disjoint_left.mp hHB hbH hb⟩
  have hHcconv : IsConvex Hᶜ := by
    intro x hx y hy z hz
    by_contra hzH
    have hexp (u : M) (hu : u ∈ Hᶜ) : ∃ b ∈ B, ∃ h ∈ H, b ∈ interval h u := by
      let V := {t : M | ∃ h ∈ H, t ∈ interval h u}
      have hHV : H ⊆ V := fun h hh ↦ ⟨h, hh, left_mem_interval h u⟩
      have huV : u ∈ V := let ⟨h₀, hh₀⟩ := hHne; ⟨h₀, hh₀, right_mem_interval h₀ u⟩
      have hnot : ¬ Disjoint V B := fun hVB ↦
        hu (hHmax.eq_of_le ⟨isConvex_interval_union hHconv u, hAH.trans hHV, hVB⟩ hHV ▸ huV)
      obtain ⟨b, ⟨h, hh, hb⟩, hbB⟩ := Set.not_disjoint_iff.mp hnot
      exact ⟨b, hbB, h, hh, hb⟩
    obtain ⟨b₁, hb₁B, h₁, hh₁, hb₁⟩ := hexp x hx
    obtain ⟨b₂, hb₂B, h₂, hh₂, hb₂⟩ := hexp y hy
    exact Set.disjoint_left.mp hHB
      (hHconv (hHconv hh₁ hh₂ (median_mem_interval h₁ h₂ _)) (not_not.mp hzH)
        (sep_contradiction_aux hb₁ hb₂ hz))
      (hB hb₁B hb₂B (median_mem_interval b₁ b₂ z))
  exact ⟨⟨H, hHne, hHcne, hHconv, hHcconv⟩, hAH, Set.subset_compl_iff_disjoint_left.mpr hHB⟩

/-- **Point-reduction for separation**: for any nonempty set `B` and gate-convex set `A`, there
exists `a ∈ A` such that the half-spaces separating `A` from `B` coincide with those separating
`{a}` from `B`. -/
theorem exists_sepHalfSpaces_eq_singleton {A B : Set M} (hA : IsGateConvex A)
    (hBne : B.Nonempty) :
    ∃ a ∈ A, sepHalfSpaces A B = sepHalfSpaces {a} B := by
  obtain ⟨b, hb⟩ := hBne
  refine ⟨gateProj A hA b, gateProj_mem A hA b, ?_⟩
  ext h
  simp only [mem_sepHalfSpaces_iff, separates_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hAh, hBc⟩ ↦ ⟨hAh (gateProj_mem A hA b), hBc⟩, fun ⟨hah, hBc⟩ ↦ ⟨?_, hBc⟩⟩
  intro a' ha'
  by_contra ha'h
  exact h.compl_isConvex ha'h (hBc hb) (interval_comm b a' ▸ mem_interval_gateProj A hA b ha') hah

/-- A set of walls `W : Set (Wall M)` is **separating** if `wallEvalHom σ hσ` is injective for
every section `σ` of `W`. -/
@[expose] def IsSeparatingWalls (W : Set (Wall M)) : Prop :=
  ∀ (σ : W → HalfSpace M) (hσ : ∀ w, (σ w).toWall = w.1), Function.Injective (wallEvalHom σ hσ)

lemma isSeparatingWalls_def (W : Set (Wall M)) :
    IsSeparatingWalls W =
      (∀ (σ : W → HalfSpace M) (hσ : ∀ w, (σ w).toWall = w.1),
        Function.Injective (wallEvalHom σ hσ)) := rfl

/-- Section independence of `IsSeparatingWalls`. -/
theorem isSeparatingWalls_iff {W : Set (Wall M)} {σ : W → HalfSpace M}
    (hσ : ∀ w, (σ w).toWall = w.1) :
    IsSeparatingWalls W ↔ Function.Injective (wallEvalHom σ hσ) := by
  refine ⟨fun h ↦ h σ hσ, fun hinj σ' hσ' ↦ ?_⟩
  rw [← wallSectionEquiv_comp_wallEvalHom σ' σ hσ' hσ]
  exact (wallSectionEquiv σ' σ).injective.comp hinj

/-- A set of walls `W` is separating iff every pair of distinct points is separated by a
half-space whose wall belongs to `W`. -/
theorem isSeparatingWalls_iff_exists_halfSpace {W : Set (Wall M)} :
    IsSeparatingWalls W ↔
      ∀ ⦃x y : M⦄, x ≠ y → ∃ h : HalfSpace M, h.toWall ∈ W ∧ x ∈ h ∧ y ∉ h := by
  classical
  let σ : W → HalfSpace M := fun w ↦ w.1.exists_rep.choose
  have hσ : ∀ w : W, (σ w).toWall = w.1 := fun w ↦ w.1.exists_rep.choose_spec
  rw [isSeparatingWalls_iff hσ]
  constructor
  · intro hinj x y hxy
    obtain ⟨w, hw⟩ := Function.ne_iff.mp (fun h ↦ hxy (hinj h) : wallEvalHom σ hσ x ≠ _)
    by_cases hx : x ∈ σ w
    · refine ⟨σ w, (hσ w).symm ▸ w.2, hx, fun hy ↦ hw ?_⟩
      simp only [wallEvalHom_apply, (σ w).toMedianHom_eq_true_iff x |>.mpr hx,
        (σ w).toMedianHom_eq_true_iff y |>.mpr hy]
    · have hy : y ∈ σ w := by
        by_contra hy'
        exact hw (by simp only [wallEvalHom_apply,
          (σ w).toMedianHom_eq_false_iff x |>.mpr hx,
          (σ w).toMedianHom_eq_false_iff y |>.mpr hy'])
      exact ⟨(σ w).compl, by simp only [HalfSpace.toWall_compl, hσ w, w.2], hx, not_not.mpr hy⟩
  · intro hsep x y heq
    by_contra hne
    obtain ⟨h, hw, hx, hy⟩ := hsep hne
    have hval := congrFun heq ⟨h.toWall, hw⟩
    have htrue := (h.toMedianHom_eq_true_iff x).mpr hx
    have hfalse := (h.toMedianHom_eq_false_iff y).mpr hy
    rcases Wall.mk_eq_mk_iff.mp (hσ ⟨h.toWall, hw⟩) with h1 | h1
    · simp only [wallEvalHom_apply, h1, htrue, hfalse] at hval; exact absurd hval (by decide)
    · simp only [wallEvalHom_apply, h1, HalfSpace.toMedianHom_compl, htrue, hfalse] at hval
      exact absurd hval (by decide)

/-- A set of walls `W : Set (Wall M)` is **transverse** if `wallEvalHom σ hσ` is surjective for
every section `σ` of `W`. -/
@[expose] def IsTransverseWalls (W : Set (Wall M)) : Prop :=
  ∀ (σ : W → HalfSpace M) (hσ : ∀ w, (σ w).toWall = w.1), Function.Surjective (wallEvalHom σ hσ)

lemma isTransverseWalls_def (W : Set (Wall M)) :
    IsTransverseWalls W =
      (∀ (σ : W → HalfSpace M) (hσ : ∀ w, (σ w).toWall = w.1),
        Function.Surjective (wallEvalHom σ hσ)) := rfl

/-- Section independence of `IsTransverseWalls`. -/
theorem isTransverseWalls_iff {W : Set (Wall M)} {σ : W → HalfSpace M}
    (hσ : ∀ w, (σ w).toWall = w.1) :
    IsTransverseWalls W ↔ Function.Surjective (wallEvalHom σ hσ) := by
  refine ⟨fun h ↦ h σ hσ, fun hsurj σ' hσ' ↦ ?_⟩
  rw [← wallSectionEquiv_comp_wallEvalHom σ' σ hσ' hσ]
  exact (wallSectionEquiv σ' σ).surjective.comp hsurj

/-- The empty set of walls is transverse whenever `M` is nonempty. -/
theorem isTransverseWalls_empty [Nonempty M] : IsTransverseWalls (∅ : Set (Wall M)) :=
  fun _ _ _ ↦ let ⟨x⟩ := ‹Nonempty M›; ⟨x, funext fun w ↦ w.2.elim⟩

/-- Two walls `w₁, w₂` are **transverse** if they are distinct and `{w₁, w₂}` is transverse. -/
@[expose] def AreTransverseWalls (w₁ w₂ : Wall M) : Prop :=
  w₁ ≠ w₂ ∧ IsTransverseWalls ({w₁, w₂} : Set (Wall M))

lemma areTransverseWalls_def (w₁ w₂ : Wall M) :
    AreTransverseWalls w₁ w₂ = (w₁ ≠ w₂ ∧ IsTransverseWalls ({w₁, w₂} : Set (Wall M))) := rfl

/-- Wall transversality is symmetric. -/
theorem areTransverseWalls_symm {w₁ w₂ : Wall M} (h : AreTransverseWalls w₁ w₂) :
    AreTransverseWalls w₂ w₁ := ⟨h.1.symm, Set.pair_comm w₁ w₂ ▸ h.2⟩

private theorem quadrants_of_surj {W : Set (Wall M)} {σ : W → HalfSpace M}
    (hσ : ∀ w, (σ w).toWall = w.1) (hsurj : Function.Surjective (wallEvalHom σ hσ))
    {w₁ w₂ : W} (hne : w₁ ≠ w₂) :
    ((σ w₁ : Set M) ∩ (σ w₂ : Set M)).Nonempty ∧
    ((σ w₁ : Set M) ∩ (σ w₂ : Set M)ᶜ).Nonempty ∧
    ((σ w₁ : Set M)ᶜ ∩ (σ w₂ : Set M)).Nonempty ∧
    ((σ w₁ : Set M)ᶜ ∩ (σ w₂ : Set M)ᶜ).Nonempty := by
  classical
  have quad (b₁ b₂ : Bool) : ∃ x : M,
      (if b₁ then x ∈ σ w₁ else x ∉ σ w₁) ∧ (if b₂ then x ∈ σ w₂ else x ∉ σ w₂) := by
    obtain ⟨x, hx⟩ := hsurj (fun w ↦ if w = w₁ then b₁ else b₂)
    have hx1 : (σ w₁).toMedianHom x = b₁ := by
      simpa only [wallEvalHom_apply, ↓reduceIte] using congrFun hx w₁
    have hx2 : (σ w₂).toMedianHom x = b₂ := by
      simpa only [wallEvalHom_apply, hne.symm, ↓reduceIte] using congrFun hx w₂
    exact ⟨x, by cases b₁ <;> simp_all, by cases b₂ <;> simp_all⟩
  exact ⟨quad true true, quad true false, quad false true, quad false false⟩

/-- Two walls represented by `h₁` and `h₂` are transverse iff all four quadrant intersections of
`h₁`, `h₁ᶜ` with `h₂`, `h₂ᶜ` are nonempty. -/
theorem areTransverseWalls_iff {h₁ h₂ : HalfSpace M} :
    AreTransverseWalls h₁.toWall h₂.toWall ↔
      ((h₁ : Set M) ∩ h₂).Nonempty ∧ ((h₁ : Set M) ∩ (h₂ : Set M)ᶜ).Nonempty ∧
      ((h₁ : Set M)ᶜ ∩ h₂).Nonempty ∧ ((h₁ : Set M)ᶜ ∩ (h₂ : Set M)ᶜ).Nonempty := by
  classical
  let W : Set (Wall M) := {h₁.toWall, h₂.toWall}
  let σ : W → HalfSpace M := fun w ↦ if w.1 = h₁.toWall then h₁ else h₂
  have hσ : ∀ w : W, (σ w).toWall = w.1 := fun w ↦ by
    dsimp [σ]; split_ifs with h
    · exact h.symm
    · exact w.2.elim (fun h1 ↦ absurd h1 h) (fun h2 ↦ h2.symm)
  constructor
  · rintro ⟨hne, hT⟩
    have hw₁ : h₁.toWall ∈ W := Set.mem_insert _ _
    have hw₂ : h₂.toWall ∈ W := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hq := quadrants_of_surj hσ ((isTransverseWalls_iff hσ).mp hT)
      (fun e ↦ hne (congrArg Subtype.val e) : (⟨h₁.toWall, hw₁⟩ : W) ≠ ⟨h₂.toWall, hw₂⟩)
    rwa [show σ ⟨h₁.toWall, hw₁⟩ = h₁ from ite_eq_left rfl,
      show σ ⟨h₂.toWall, hw₂⟩ = h₂ from ite_eq_right hne.symm] at hq
  · rintro ⟨⟨x₁₁, hx₁₁⟩, ⟨x₁₀, hx₁₀⟩, ⟨x₀₁, hx₀₁⟩, ⟨x₀₀, hx₀₀⟩⟩
    have hne : h₁.toWall ≠ h₂.toWall := fun heq ↦ by
      rcases Wall.mk_eq_mk_iff.mp heq with rfl | hcomp
      · exact hx₁₀.2 hx₁₀.1
      · exact (hcomp ▸ hx₁₁.1 : x₁₁ ∈ h₂.compl) hx₁₁.2
    refine ⟨hne, (isTransverseWalls_iff hσ).mpr fun g ↦ ?_⟩
    have hw₁ : h₁.toWall ∈ W := Set.mem_insert _ _
    have hw₂ : h₂.toWall ∈ W := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have pt (x : M) (hx1 : h₁.toMedianHom x = g ⟨h₁.toWall, hw₁⟩)
        (hx2 : h₂.toMedianHom x = g ⟨h₂.toWall, hw₂⟩) : wallEvalHom σ hσ x = g := by
      ext ⟨w, hw⟩; rcases hw with rfl | rfl
      · simp only [wallEvalHom_apply, σ, ↓reduceIte]; exact hx1
      · simp only [wallEvalHom_apply, σ, hne.symm, ↓reduceIte]; exact hx2
    cases hb1 : g ⟨h₁.toWall, hw₁⟩ <;> cases hb2 : g ⟨h₂.toWall, hw₂⟩
    · exact ⟨x₀₀, pt x₀₀ (hb1 ▸ (h₁.toMedianHom_eq_false_iff x₀₀).mpr hx₀₀.1)
        (hb2 ▸ (h₂.toMedianHom_eq_false_iff x₀₀).mpr hx₀₀.2)⟩
    · exact ⟨x₀₁, pt x₀₁ (hb1 ▸ (h₁.toMedianHom_eq_false_iff x₀₁).mpr hx₀₁.1)
        (hb2 ▸ (h₂.toMedianHom_eq_true_iff x₀₁).mpr hx₀₁.2)⟩
    · exact ⟨x₁₀, pt x₁₀ (hb1 ▸ (h₁.toMedianHom_eq_true_iff x₁₀).mpr hx₁₀.1)
        (hb2 ▸ (h₂.toMedianHom_eq_false_iff x₁₀).mpr hx₁₀.2)⟩
    · exact ⟨x₁₁, pt x₁₁ (hb1 ▸ (h₁.toMedianHom_eq_true_iff x₁₁).mpr hx₁₁.1)
        (hb2 ▸ (h₂.toMedianHom_eq_true_iff x₁₁).mpr hx₁₁.2)⟩

/-- **Finite pairwise transversality**: in a nonempty median algebra, a finite set of walls is
transverse iff its distinct elements are pairwise transverse. -/
theorem isTransverseWalls_finite_iff_pairwise [Nonempty M] {W : Set (Wall M)} (hW : W.Finite) :
    IsTransverseWalls W ↔ W.Pairwise AreTransverseWalls := by
  classical
  let σ : W → HalfSpace M := fun w ↦ w.1.exists_rep.choose
  have hσ : ∀ w : W, (σ w).toWall = w.1 := fun w ↦ w.1.exists_rep.choose_spec
  rw [isTransverseWalls_iff hσ]
  constructor
  · intro hsurj w₁ hw₁ w₂ hw₂ hne
    have h1 : w₁ = (σ ⟨w₁, hw₁⟩).toWall := (hσ ⟨w₁, hw₁⟩).symm
    have h2 : w₂ = (σ ⟨w₂, hw₂⟩).toWall := (hσ ⟨w₂, hw₂⟩).symm
    rw [h1, h2, areTransverseWalls_iff]
    exact quadrants_of_surj hσ hsurj (fun e ↦ hne (congrArg Subtype.val e))
  · intro hpw g
    rcases W.eq_empty_or_nonempty with rfl | hWne
    · obtain ⟨x⟩ := ‹Nonempty M›; exact ⟨x, funext fun w ↦ w.2.elim⟩
    · have : Finite W := hW.to_subtype
      have : Nonempty W := hWne.to_subtype
      let C : W → Set M := fun w ↦ if g w then (σ w : Set M) else (σ w : Set M)ᶜ
      have hconv : ∀ w : W, IsConvex (C w) := fun w ↦ by
        cases hgw : g w <;> simp only [C, hgw, Bool.false_eq_true, ↓reduceIte]
        · exact (σ w).compl_isConvex
        · exact (σ w).isConvex
      have hpwC : ∀ w₁ w₂ : W, (C w₁ ∩ C w₂).Nonempty := fun w₁ w₂ ↦ by
        by_cases heq : w₁ = w₂
        · subst heq; rw [Set.inter_self]
          cases hgw : g w₁ <;> simp only [C, hgw, Bool.false_eq_true, ↓reduceIte]
          · exact (σ w₁).compl_nonempty
          · exact (σ w₁).nonempty
        · have htr : AreTransverseWalls (σ w₁).toWall (σ w₂).toWall :=
            (hσ w₁).symm ▸ (hσ w₂).symm ▸ hpw w₁.2 w₂.2 (Subtype.coe_ne_coe.mpr heq)
          obtain ⟨q₁₁, q₁₀, q₀₁, q₀₀⟩ := areTransverseWalls_iff.mp htr
          cases h1 : g w₁ <;> cases h2 : g w₂ <;>
            simp only [C, h1, h2, Bool.false_eq_true, ↓reduceIte]
          · exact q₀₀
          · exact q₀₁
          · exact q₁₀
          · exact q₁₁
      obtain ⟨x, hx⟩ := iInter_nonempty_of_pairwise_nonempty_inter hconv hpwC
      refine ⟨x, funext fun w ↦ ?_⟩
      have hxw := Set.mem_iInter.mp hx w
      cases hgw : g w <;> simp only [C, hgw, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
        SetLike.mem_coe] at hxw
      · exact (σ w).toMedianHom_eq_false_iff x |>.mpr hxw
      · exact (σ w).toMedianHom_eq_true_iff x |>.mpr hxw

end SeparationAndTransversality

/-! ### Half-spaces and walls of finite Boolean cubes -/

section FinBoolClassification

/-- The coordinate subset `{f : Fin n → Bool | f i = b}` is a half-space of `Fin n → Bool`. -/
theorem isHalfSpace_coord {n : ℕ} (i : Fin n) (b : Bool) :
    IsHalfSpace {f : Fin n → Bool | f i = b} := by
  refine ⟨⟨fun _ ↦ b, rfl⟩, ⟨fun _ ↦ !b, by simp⟩, ?_, ?_⟩
  · intro f hf g hg u hu
    have hk := congrFun (mem_interval_iff.mp hu) i
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    rw [Pi.median_apply, hf, hg, median_self_left] at hk
    exact hk.symm
  · intro f hf g hg u hu
    have hk := congrFun (mem_interval_iff.mp hu) i
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hf hg ⊢
    rw [Pi.median_apply] at hk
    intro hui
    cases hfi : f i <;> cases hgi : g i <;> cases hb : b <;> cases hui' : u i <;> simp_all

/-- The coordinate half-space `{f : Fin n → Bool | f i = b}` in `Fin n → Bool`. -/
@[expose] def halfSpaceCoord {n : ℕ} (i : Fin n) (b : Bool) : HalfSpace (Fin n → Bool) :=
  ⟨{f : Fin n → Bool | f i = b}, isHalfSpace_coord i b⟩

@[simp, grind =] lemma mem_halfSpaceCoord_iff {n : ℕ} (i : Fin n) (b : Bool)
    (f : Fin n → Bool) : f ∈ halfSpaceCoord i b ↔ f i = b := Iff.rfl

private def hammingDist {n : ℕ} (f g : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ f k ≠ g k).card

/-- Every half-space of `Fin n → Bool` is a unique coordinate half-space `{f | f i = b}`. -/
theorem isHalfSpace_fin_bool_iff {n : ℕ} (h : Set (Fin n → Bool)) :
    IsHalfSpace h ↔ ∃! p : Fin n × Bool, h = {f : Fin n → Bool | f p.1 = p.2} := by
  constructor
  · intro hh
    have hPne : ∃ k, ∃ f ∈ h, ∃ g ∈ hᶜ, hammingDist f g = k :=
      let ⟨f, hf⟩ := hh.nonempty; let ⟨g, hg⟩ := hh.compl_nonempty
      ⟨hammingDist f g, f, hf, g, hg, rfl⟩
    classical
    let d₀ := Nat.find hPne
    obtain ⟨f, hf, g, hg, hd₀⟩ := Nat.find_spec hPne
    have hpos : 0 < (Finset.univ.filter fun k : Fin n ↦ f k ≠ g k).card := by
      rw [Nat.pos_iff_ne_zero]; intro h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have hfg : f = g := funext fun k ↦ not_not.mp (h0 (Finset.mem_univ k))
      exact hg (hfg ▸ hf)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hi_ne : f i ≠ g i := (Finset.mem_filter.mp hi).2
    have hunique : ∀ k : Fin n, k ≠ i → f k = g k := by
      intro k hki; by_contra hkne
      let m : Fin n → Bool := Function.update f i (g i)
      have hm_f : hammingDist f m = 1 := by
        have hsub : (Finset.univ.filter fun j : Fin n ↦ f j ≠ m j) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, m]
          by_cases hji : j = i
          · subst hji; simp [hi_ne]
          · simp [Function.update, hji]
        rw [hammingDist, hsub, Finset.card_singleton]
      have hm_g : hammingDist m g < d₀ := by
        have hssub : (Finset.univ.filter fun j : Fin n ↦ m j ≠ g j) ⊂
            (Finset.univ.filter fun j : Fin n ↦ f j ≠ g j) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, m] at hj ⊢
            by_cases hji : j = i
            · rw [hji, Function.update_self] at hj; exact absurd rfl hj
            · rwa [Function.update_of_ne hji] at hj
          · have hi1 : i ∈ Finset.univ.filter fun j : Fin n ↦ f j ≠ g j :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ne⟩
            rw [← heq, Finset.mem_filter] at hi1
            exact hi1.2 (Function.update_self i (g i) f)
        have hlt : hammingDist m g < hammingDist f g := Finset.card_lt_card hssub
        change hammingDist m g < Nat.find hPne
        rw [← hd₀]; exact hlt
      have h1lt : 1 < d₀ := by
        have hmem2 : ({i, k} : Finset (Fin n)) ⊆ Finset.univ.filter fun j ↦ f j ≠ g j := by
          intro j hj; rcases Finset.mem_insert.mp hj with hji | hjk
          · rw [hji]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩
          · rw [Finset.mem_singleton.mp hjk]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkne⟩
        have hcard2 := Finset.card_le_card hmem2
        rw [Finset.card_pair hki.symm] at hcard2
        change 2 ≤ hammingDist f g at hcard2
        change 1 < Nat.find hPne
        rw [← hd₀]; omega
      by_cases hm : m ∈ h
      · exact Nat.find_min hPne hm_g ⟨m, hm, g, hg, rfl⟩
      · exact Nat.find_min hPne (hm_f.symm ▸ h1lt) ⟨f, hf, m, hm, rfl⟩
    have heq_h : h = {u : Fin n → Bool | u i = f i} := by
      ext u; rw [Set.mem_ofPred_eq]; constructor
      · intro hu; by_contra hui
        have hug : u i = g i := by
          cases hfi : f i <;> cases hgi : g i <;> cases hui' : u i <;> simp_all
        have hgin : g ∈ interval u f := by
          rw [mem_interval_iff]; ext k; rw [Pi.median_apply]
          by_cases hki : k = i
          · subst hki; rw [hug, median_self_mid]
          · rw [← hunique k hki, median_self_right]
        exact hg (hh.isConvex hu hf hgin)
      · intro hui; by_contra hu
        have hfin : f ∈ interval u g := by
          rw [mem_interval_iff]; ext k; rw [Pi.median_apply]
          by_cases hki : k = i
          · subst hki; rw [hui, median_self_mid]
          · rw [hunique k hki, median_self_right]
        exact absurd hf (hh.compl_isConvex hu hg hfin)
    refine ⟨(i, f i), heq_h, ?_⟩
    rintro ⟨j, b⟩ hj
    have hjb : {u : Fin n → Bool | u j = b} = {u : Fin n → Bool | u i = f i} := hj.symm.trans heq_h
    have hij : j = i := by
      by_contra hne
      have hu₀ : (fun k : Fin n ↦ if k = j then b else !(f i)) ∈
          {u : Fin n → Bool | u j = b} := by simp
      rw [hjb, Set.mem_ofPred_eq] at hu₀
      simp [Ne.symm hne] at hu₀
    have hconst : (fun _ : Fin n ↦ b) ∈ {u : Fin n → Bool | u i = f i} := by
      rw [← hjb, Set.mem_ofPred_eq]
    exact Prod.ext hij hconst
  · rintro ⟨⟨i, b⟩, rfl, -⟩; exact isHalfSpace_coord i b

/-- Every pair of distinct points in `Fin n → Bool` is separated by a coordinate wall. -/
theorem isSeparatingWalls_univ_fin_bool (n : ℕ) :
    IsSeparatingWalls (Set.univ : Set (Wall (Fin n → Bool))) := by
  rw [isSeparatingWalls_iff_exists_halfSpace]
  intro f g hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨halfSpaceCoord i (f i), Set.mem_univ _, rfl, fun hg ↦ hi hg.symm⟩

/-- Any two distinct walls in `Fin n → Bool` are transverse. -/
theorem areTransverseWalls_fin_bool {n : ℕ} {w₁ w₂ : Wall (Fin n → Bool)} (hne : w₁ ≠ w₂) :
    AreTransverseWalls w₁ w₂ := by
  obtain ⟨h₁, rfl⟩ := w₁.exists_rep
  obtain ⟨h₂, rfl⟩ := w₂.exists_rep
  obtain ⟨⟨i₁, b₁⟩, hh₁, -⟩ :=
    (isHalfSpace_fin_bool_iff (h₁ : Set (Fin n → Bool))).mp h₁.isHalfSpace
  obtain ⟨⟨i₂, b₂⟩, hh₂, -⟩ :=
    (isHalfSpace_fin_bool_iff (h₂ : Set (Fin n → Bool))).mp h₂.isHalfSpace
  have hi_ne : i₁ ≠ i₂ := by
    rintro rfl
    apply hne
    have he1 : h₁ = halfSpaceCoord i₁ b₁ := SetLike.coe_injective hh₁
    have he2 : h₂ = halfSpaceCoord i₁ b₂ := SetLike.coe_injective hh₂
    have hcompl : (halfSpaceCoord i₁ false).compl = halfSpaceCoord i₁ true := by
      ext f; simp [HalfSpace.compl]
    rw [he1, he2]
    cases b₁ <;> cases b₂
    · rfl
    · exact (hcompl ▸ (HalfSpace.toWall_compl (halfSpaceCoord i₁ false))).symm
    · exact hcompl ▸ HalfSpace.toWall_compl (halfSpaceCoord i₁ false)
    · rfl
  rw [areTransverseWalls_iff, hh₁, hh₂]
  have pt (c₁ c₂ : Bool) : ∃ f : Fin n → Bool, f i₁ = c₁ ∧ f i₂ = c₂ :=
    ⟨fun k ↦ if k = i₁ then c₁ else c₂, by simp, by simp [hi_ne.symm]⟩
  obtain ⟨f₁₁, hf₁₁⟩ := pt b₁ b₂; obtain ⟨f₁₀, hf₁₀⟩ := pt b₁ (!b₂)
  obtain ⟨f₀₁, hf₀₁⟩ := pt (!b₁) b₂; obtain ⟨f₀₀, hf₀₀⟩ := pt (!b₁) (!b₂)
  exact ⟨⟨f₁₁, hf₁₁.1, hf₁₁.2⟩, ⟨f₁₀, hf₁₀.1, by simp [hf₁₀.2]⟩,
    ⟨f₀₁, by simp [hf₀₁.1], hf₀₁.2⟩, ⟨f₀₀, by simp [hf₀₀.1], by simp [hf₀₀.2]⟩⟩

/-- Two walls in `Fin n → Bool` are transverse iff they are distinct. -/
theorem areTransverseWalls_fin_bool_iff {n : ℕ} {w₁ w₂ : Wall (Fin n → Bool)} :
    AreTransverseWalls w₁ w₂ ↔ w₁ ≠ w₂ := ⟨fun h ↦ h.1, areTransverseWalls_fin_bool⟩

/-- The full wall set `Set.univ` of `Fin n → Bool` is transverse. -/
theorem isTransverseWalls_univ_fin_bool (n : ℕ) :
    IsTransverseWalls (Set.univ : Set (Wall (Fin n → Bool))) := by
  have hfin : (Set.univ : Set (Wall (Fin n → Bool))).Finite := by
    have hsurj : Function.Surjective (fun p : Fin n × Bool ↦ halfSpaceCoord p.1 p.2) := fun h ↦ by
      obtain ⟨p, hp, -⟩ := (isHalfSpace_fin_bool_iff (h : Set (Fin n → Bool))).mp h.isHalfSpace
      exact ⟨p, SetLike.coe_injective hp.symm⟩
    have : Finite (HalfSpace (Fin n → Bool)) := Finite.of_surjective _ hsurj
    have : Finite (Wall (Fin n → Bool)) := Quotient.finite (halfSpaceComplSetoid _)
    exact Set.finite_univ
  rw [isTransverseWalls_finite_iff_pairwise hfin]
  exact fun _ _ _ _ hne ↦ areTransverseWalls_fin_bool hne

end FinBoolClassification

/-! ### Finite median closures -/

section MedianClosure

variable {M : Type*} [MedianAlgebra M]

/-- The **median closure** `medianClosure S` of a subset `S : Set M`, defined as the smallest
median subalgebra containing `S`. -/
@[expose] def medianClosure (S : Set M) : Set M := ⋂₀ {T : Set M | IsMedianSubalgebra T ∧ S ⊆ T}

lemma medianClosure_def (S : Set M) :
    medianClosure S = ⋂₀ {T : Set M | IsMedianSubalgebra T ∧ S ⊆ T} := rfl

/-- The median closure of `S` is a median subalgebra. -/
theorem isMedianSubalgebra_medianClosure (S : Set M) : IsMedianSubalgebra (medianClosure S) :=
  IsMedianSubalgebra.sInter fun _ hT ↦ hT.1

/-- Any set `S` is contained in its median closure. -/
theorem subset_medianClosure (S : Set M) : S ⊆ medianClosure S := fun _ hx _ hT ↦ hT.2 hx

/-- `medianClosure S` is contained in any median subalgebra `T` containing `S`. -/
theorem medianClosure_minimal {S T : Set M} (hST : S ⊆ T) (hT : IsMedianSubalgebra T) :
    medianClosure S ⊆ T := Set.sInter_subset_of_mem ⟨hT, hST⟩

/-- Induction principle for membership in `medianClosure S`. -/
theorem medianClosure_induction {S : Set M} {p : M → Prop} (hs : ∀ x ∈ S, p x)
    (hm : ∀ ⦃x y z : M⦄, p x → p y → p z → p (median x y z)) {x : M}
    (hx : x ∈ medianClosure S) : p x := medianClosure_minimal hs ⟨hm⟩ hx

/-- Monotonicity of `medianClosure`. -/
theorem medianClosure_mono {S₁ S₂ : Set M} (h : S₁ ⊆ S₂) : medianClosure S₁ ⊆ medianClosure S₂ :=
  medianClosure_minimal (h.trans (subset_medianClosure S₂)) (isMedianSubalgebra_medianClosure S₂)

@[simp] theorem medianClosure_empty : medianClosure (∅ : Set M) = ∅ :=
  Set.eq_empty_of_subset_empty (medianClosure_minimal (Set.empty_subset ∅) IsMedianSubalgebra.empty)

@[simp] theorem medianClosure_singleton (x : M) : medianClosure ({x} : Set M) = {x} :=
  Set.Subset.antisymm (medianClosure_minimal Set.Subset.rfl (IsMedianSubalgebra.singleton x))
    (subset_medianClosure {x})

/-- **Finiteness of finitely generated median subalgebras**: the median closure of a finite
subset `S` of any median algebra `M` is finite. -/
theorem finite_medianClosure {S : Set M} (hS : S.Finite) :
    (MedianAlgebra.medianClosure S).Finite := by
  classical
  let P (α : S → Bool) : Prop := ∃ h : HalfSpace M, ∀ s : S, h.toMedianHom s.1 = α s
  let eval (x : MedianAlgebra.medianClosure S) (α : S → Bool) : Bool :=
    if hP : P α then hP.choose.toMedianHom x.1 else false
  have heval_inj : Function.Injective eval := by
    intro x y heq
    by_contra hxy
    obtain ⟨h, hsep⟩ := nonempty_sepHalfSpaces_of_disjoint (isConvex_singleton x.1)
      (isConvex_singleton y.1) (Set.singleton_nonempty x.1) (Set.singleton_nonempty y.1)
      (Set.disjoint_singleton.mpr fun e ↦ hxy (Subtype.ext e))
    rw [mem_sepHalfSpaces_iff, separates_iff, Set.singleton_subset_iff,
      Set.singleton_subset_iff] at hsep
    let α : S → Bool := fun s ↦ h.toMedianHom s.1
    have hP : P α := ⟨h, fun _ ↦ rfl⟩
    let eqSet : Set M := {z : M | hP.choose.toMedianHom z = h.toMedianHom z}
    have heqSub : IsMedianSubalgebra eqSet := ⟨fun a b c ha hb hc ↦ by
      rw [Set.mem_ofPred_eq] at ha hb hc ⊢; simp only [MedianHom.map_median, ha, hb, hc]⟩
    have hcl := medianClosure_minimal (fun s hs ↦ hP.choose_spec ⟨s, hs⟩) heqSub
    have hx' : hP.choose.toMedianHom x.1 = true :=
      (hcl x.2).trans ((h.toMedianHom_eq_true_iff x.1).mpr hsep.1)
    have hy' : hP.choose.toMedianHom y.1 = false :=
      (hcl y.2).trans ((h.toMedianHom_eq_false_iff y.1).mpr hsep.2)
    have hval := congrFun heq α
    simp only [eval, hP, ↓reduceDIte, hx', hy'] at hval
    exact absurd hval (by decide)
  have : Finite S := hS.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective eval heval_inj)

end MedianClosure

end MedianAlgebra

/-- The median closure of a median subalgebra equals itself. -/
theorem IsMedianSubalgebra.medianClosure_eq {M : Type*} [MedianAlgebra M] {S : Set M}
    (hS : IsMedianSubalgebra S) : MedianAlgebra.medianClosure S = S :=
  Set.Subset.antisymm (MedianAlgebra.medianClosure_minimal Set.Subset.rfl hS)
    (MedianAlgebra.subset_medianClosure S)

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive nontrivial witness: separating coordinate half-space on `Fin 2 → Bool`. -/
theorem separates_halfSpaceCoord_finTwoBool :
    MedianAlgebra.Separates (MedianAlgebra.halfSpaceCoord (n := 2) 0 false)
      {fun _ : Fin 2 ↦ false} {fun _ : Fin 2 ↦ true} :=
  ⟨fun _ hf ↦ by rw [Set.mem_singleton_iff] at hf; subst hf; rfl,
   fun _ hg ↦ by rw [Set.mem_singleton_iff] at hg; subst hg; simp⟩

/-- Negative nontrivial witness: `{f : Fin 2 → Bool | f 0 = false ∧ f 1 = false}` is not a
half-space because its complement fails convexity. -/
theorem not_isHalfSpace_singleton_finTwoBool :
    ¬ MedianAlgebra.IsHalfSpace {f : Fin 2 → Bool | f 0 = false ∧ f 1 = false} := by
  intro hh
  let f₁ : Fin 2 → Bool := fun k ↦ decide (k = 1)
  let f₂ : Fin 2 → Bool := fun k ↦ decide (k = 0)
  have hin : (fun _ : Fin 2 ↦ false) ∈ MedianAlgebra.interval f₁ f₂ := by
    rw [MedianAlgebra.mem_interval_iff]; ext k; rw [Pi.median_apply]
    match k with | 0 => rfl | 1 => rfl
  exact hh.compl_isConvex (by decide : f₁ ∈ _) (by decide : f₂ ∈ _) hin ⟨rfl, rfl⟩

/-- Positive nontrivial witness: distinct coordinate walls in `Fin 2 → Bool` are transverse. -/
theorem areTransverseWalls_coord_finTwoBool :
    MedianAlgebra.AreTransverseWalls
      (MedianAlgebra.halfSpaceCoord (n := 2) 0 false).toWall
      (MedianAlgebra.halfSpaceCoord (n := 2) 1 false).toWall := by
  refine MedianAlgebra.areTransverseWalls_fin_bool fun heq ↦ ?_
  rcases MedianAlgebra.Wall.mk_eq_mk_iff.mp heq with h | h
  · have hp := congrArg (fun hs ↦ (fun k : Fin 2 ↦ decide (k = 1)) ∈ hs) h; simp at hp
  · have hp := congrArg (fun hs ↦ (fun _ : Fin 2 ↦ false) ∈ hs) h
    simp [MedianAlgebra.HalfSpace.compl] at hp

/-- Negative nontrivial witness: two distinct walls on the 3-element chain `Fin 3` (equipped with
`DistribLattice.toMedianAlgebra`) fail transversality. -/
theorem not_areTransverseWalls_chain_finThree :
    let _ := @DistribLattice.toMedianAlgebra (Fin 3) _
    ∃ w₁ w₂ : MedianAlgebra.Wall (Fin 3), w₁ ≠ w₂ ∧ ¬ MedianAlgebra.AreTransverseWalls w₁ w₂ := by
  let inst : MedianAlgebra (Fin 3) := DistribLattice.toMedianAlgebra
  have hconv_Iic (c : Fin 3) (hc : c < 2) : MedianAlgebra.IsHalfSpace {x : Fin 3 | x ≤ c} := by
    refine ⟨⟨0, Fin.zero_le c⟩, ⟨2, ?_⟩, fun a ha b hb u hu ↦ ?_, fun a ha b hb u hu ↦ ?_⟩
    · simp only [Fin.isValue, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]; exact hc
    · rw [DistribLattice.interval_eq_Icc] at hu; exact le_trans hu.2 (sup_le ha hb)
    · rw [DistribLattice.interval_eq_Icc] at hu
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at ha hb ⊢
      exact lt_of_lt_of_le (lt_min ha hb) hu.1
  let h₁ : MedianAlgebra.HalfSpace (Fin 3) := ⟨{x : Fin 3 | x ≤ 0}, hconv_Iic 0 (by decide)⟩
  let h₂ : MedianAlgebra.HalfSpace (Fin 3) := ⟨{x : Fin 3 | x ≤ 1}, hconv_Iic 1 (by decide)⟩
  refine ⟨h₁.toWall, h₂.toWall, fun heq ↦ ?_, ?_⟩
  · rcases MedianAlgebra.Wall.mk_eq_mk_iff.mp heq with h | h
    · have hp := congrArg (fun hs ↦ (1 : Fin 3) ∈ hs) h
      simp only [h₁, h₂, MedianAlgebra.HalfSpace.mem_mk, Set.mem_ofPred_eq] at hp
      exact absurd hp (by decide)
    · have hp := congrArg (fun hs ↦ (0 : Fin 3) ∈ hs) h
      simp only [h₁, h₂, MedianAlgebra.HalfSpace.compl, MedianAlgebra.HalfSpace.mem_mk,
        Set.mem_compl_iff, Set.mem_ofPred_eq] at hp
      exact absurd (hp.mp (Fin.zero_le 0)) (not_not.mpr (Fin.zero_le 1))
  · rw [MedianAlgebra.areTransverseWalls_iff]
    rintro ⟨_, ⟨x, hx₁, hx₂⟩, _⟩
    have hx0 : x ≤ 0 := by simpa [h₁] using hx₁
    have hx1 : ¬ x ≤ 1 := by simpa [h₂] using hx₂
    exact hx1 (le_trans hx0 (by decide))

/-- Boundary witness for `[Nonempty M]`: on `Empty`, the empty wall set is not transverse
because `Empty → (∅ → Bool)` is not surjective. -/
theorem not_isTransverseWalls_empty :
    ∃ _ : MedianAlgebra Empty,
      ¬ MedianAlgebra.IsTransverseWalls (∅ : Set (MedianAlgebra.Wall Empty)) := by
  let I : MedianAlgebra Empty :=
    ⟨fun x _ _ ↦ Empty.elim x, fun x _ _ ↦ Empty.elim x, fun x _ _ ↦ Empty.elim x,
     fun x _ ↦ Empty.elim x, fun x _ _ _ _ ↦ Empty.elim x⟩
  refine ⟨I, fun hT ↦ ?_⟩
  let σ : (∅ : Set (MedianAlgebra.Wall Empty)) → MedianAlgebra.HalfSpace Empty := fun w ↦ w.2.elim
  obtain ⟨x, _⟩ := hT σ (fun w ↦ w.2.elim) (fun w ↦ w.2.elim)
  exact Empty.elim x

end Witnesses

end PaperLib

end
