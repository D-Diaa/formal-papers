module

public import PaperLib.Order.BooleanAlgebra.BooleanPoset.Defs
public import PaperLib.Order.Lattice.HorizontalSum
public import PaperLib.Order.Lattice.Orthoposet.Subalgebra

/-!
# Generalized Orthomodular Posets and Horizontal Sums

This module develops *generalized orthomodular posets* (`PaperLib.IsGeneralizedOrthomodularPoset`):
orthoposets `(P, ≤, ⊥, ⊤, ᶜ)` satisfying the cone-theoretic orthomodular law
`upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ})` whenever `x ≤ y`.

## Main declarations

- `PaperLib.IsGeneralizedOrthomodularPoset`, `PaperLib.isGeneralizedOrthomodularPoset_def`,
  `PaperLib.isGeneralizedOrthomodularPoset_iff`,
  `PaperLib.isGeneralizedOrthomodularPoset_iff_dual`,
  `PaperLib.IsGeneralizedOrthomodularPoset.gom_dual`: generalized orthomodular posets and order
  duality.
- `PaperLib.instIsGeneralizedOrthomodularPosetOfOrthomodularPoset`,
  `PaperLib.IsGeneralizedOrthomodularPoset.toOrthomodularPosetOfOrthogonal`,
  `PaperLib.isGeneralizedOrthomodularPoset_iff_orthomodular_of_orthogonal`: relation to
  orthomodular posets.
- `PaperLib.BooleanPoset.toIsGeneralizedOrthomodularPoset`,
  `PaperLib.BooleanPoset.instIsGeneralizedOrthomodularPoset`: inclusion of Boolean posets.
- `PaperLib.HorizontalSum.compl`, `PaperLib.HorizontalSum.instCompl`,
  `PaperLib.HorizontalSum.orthoposet`, `PaperLib.HorizontalSum.instOrthoposet`,
  `PaperLib.HorizontalSum.isGeneralizedOrthomodularPoset`,
  `PaperLib.HorizontalSum.instIsGeneralizedOrthomodularPoset`,
  `PaperLib.HorizontalSum.not_isDistributivePoset`: horizontal sums of orthoposets and generalized
  orthomodular posets, cone and order transport lemmas, and non-distributivity for nontrivial
  horizontal sums.
-/

public section

namespace PaperLib

section GeneralizedOrthomodularPoset

/-- A *generalized orthomodular poset* is an orthoposet `(P, ≤, ⊥, ⊤, ᶜ)` satisfying the
cone-theoretic orthomodular law `upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ})`
whenever `x ≤ y`. -/
class IsGeneralizedOrthomodularPoset (P : Type*) [Orthoposet P] : Prop where
  /-- Cone-theoretic orthomodular law: for `x ≤ y`, `U(y) = U({x} ∪ L(y, xᶜ))`. -/
  gom : ∀ ⦃x y : P⦄, x ≤ y → upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ})

/-- Definitional unfolding of `PaperLib.IsGeneralizedOrthomodularPoset`. -/
theorem isGeneralizedOrthomodularPoset_def {P : Type*} [Orthoposet P] :
    IsGeneralizedOrthomodularPoset P ↔
      ∀ ⦃x y : P⦄, x ≤ y → upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ}) :=
  ⟨fun h ↦ h.gom, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `PaperLib.IsGeneralizedOrthomodularPoset`. -/
@[grind =]
theorem isGeneralizedOrthomodularPoset_iff {P : Type*} [Orthoposet P] :
    IsGeneralizedOrthomodularPoset P ↔
      ∀ ⦃x y : P⦄, x ≤ y → upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ}) :=
  isGeneralizedOrthomodularPoset_def

private lemma mem_lowerBounds_union_upperBounds_iff_compl_mem {P : Type*} [Orthoposet P]
    (x y u : P) :
    u ∈ lowerBounds ({y} ∪ upperBounds {x, yᶜ}) ↔
      uᶜ ∈ upperBounds ({yᶜ} ∪ lowerBounds {y, xᶜ}) := by
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_insert_iff, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨huy, hup⟩ ↦ ⟨Orthoposet.compl_le_compl_iff.mpr huy, fun w ⟨hwy, hwxc⟩ ↦ ?_⟩,
    fun ⟨hycu, hlow⟩ ↦ ⟨Orthoposet.compl_le_compl_iff.mp hycu, fun v ⟨hxv, hycv⟩ ↦ ?_⟩⟩
  · exact Orthoposet.le_compl_iff_le_compl.mp
      (hup wᶜ ⟨Orthoposet.le_compl_iff_le_compl.mp hwxc, Orthoposet.compl_anti hwy⟩)
  · exact Orthoposet.compl_le_compl_iff.mp
      (hlow vᶜ ⟨Orthoposet.compl_le_iff_compl_le.mp hycv, Orthoposet.compl_anti hxv⟩)

/-- An orthoposet is a generalized orthomodular poset if and only if it satisfies the order-dual
cone identity `lowerBounds {x} = lowerBounds ({y} ∪ upperBounds {x, yᶜ})` whenever `x ≤ y`. -/
theorem isGeneralizedOrthomodularPoset_iff_dual {P : Type*} [Orthoposet P] :
    IsGeneralizedOrthomodularPoset P ↔
      ∀ ⦃x y : P⦄, x ≤ y → lowerBounds {x} = lowerBounds ({y} ∪ upperBounds {x, yᶜ}) := by
  rw [isGeneralizedOrthomodularPoset_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have hgom := h (Orthoposet.compl_anti hxy)
    rw [Orthoposet.compl_compl, Set.pair_comm] at hgom
    ext u
    have hmem : uᶜ ∈ upperBounds {xᶜ} ↔ uᶜ ∈ upperBounds ({yᶜ} ∪ lowerBounds {y, xᶜ}) := by
      rw [hgom]
    rw [← mem_lowerBounds_union_upperBounds_iff_compl_mem] at hmem
    simpa only [mem_lowerBounds, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
      Orthoposet.compl_le_compl_iff] using hmem
  · have hdual := h (Orthoposet.compl_anti hxy)
    ext u
    obtain ⟨v, rfl⟩ := Orthoposet.compl_surjective u
    have hmem : v ∈ lowerBounds {yᶜ} ↔ v ∈ lowerBounds ({xᶜ} ∪ upperBounds {yᶜ, xᶜᶜ}) := by
      rw [hdual]
    rw [mem_lowerBounds_union_upperBounds_iff_compl_mem, Orthoposet.compl_compl,
      Orthoposet.compl_compl, Set.pair_comm] at hmem
    simpa only [mem_lowerBounds, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
      Orthoposet.le_compl_iff_le_compl] using hmem

/-- Order-dual cone-theoretic orthomodular law in a generalized orthomodular poset:
for `x ≤ y`, `L(x) = L({y} ∪ U(x, yᶜ))`. -/
theorem IsGeneralizedOrthomodularPoset.gom_dual {P : Type*} [Orthoposet P]
    [IsGeneralizedOrthomodularPoset P] {x y : P} (h : x ≤ y) :
    lowerBounds {x} = lowerBounds ({y} ∪ upperBounds {x, yᶜ}) :=
  (isGeneralizedOrthomodularPoset_iff_dual.mp inferInstance) h

/-- Every orthomodular poset is a generalized orthomodular poset. -/
instance (priority := 100) instIsGeneralizedOrthomodularPosetOfOrthomodularPoset
    {Q : Type*} [OrthomodularPoset Q] : IsGeneralizedOrthomodularPoset Q where
  gom {x y} hxy := by
    obtain ⟨z, hz_glb, hz_lub⟩ := OrthomodularPoset.orthomodular hxy
    rw [hz_glb.lowerBounds_eq]
    ext u
    simp only [mem_upperBounds, Set.mem_singleton_iff, forall_eq, Set.mem_union, Set.mem_Iic]
    refine ⟨fun hyu t ht ↦ ?_, fun hu ↦ ?_⟩
    · rcases ht with rfl | htz
      · exact hxy.trans hyu
      · exact htz.trans ((hz_lub.1 (Set.mem_insert_of_mem _ rfl)).trans hyu)
    · exact hz_lub.2 (by
        rintro t (rfl | ht)
        · exact hu _ (Or.inl rfl)
        · rw [Set.mem_singleton_iff.mp ht]
          exact hu z (Or.inr le_rfl))

/-- Any generalized orthomodular poset in which orthogonal pairs (`x ≤ yᶜ`) admit least upper
bounds forms an `OrthomodularPoset`. -/
@[instance_reducible]
noncomputable def IsGeneralizedOrthomodularPoset.toOrthomodularPosetOfOrthogonal
    {P : Type*} [Orthoposet P] [IsGeneralizedOrthomodularPoset P]
    (horth : ∀ ⦃x y : P⦄, x ≤ yᶜ → ∃ z : P, IsLUB {x, y} z) :
    OrthomodularPoset P :=
  OrthomodularPoset.ofOrthogonalExists
    (fun {x y} h ↦ horth ((Orthoposet.orthogonal_iff x y).mp h))
    (fun {x y} hxy ↦ by
      have hxyc : x ≤ yᶜᶜ := by simpa only [Orthoposet.compl_compl] using hxy
      obtain ⟨w, hw⟩ := horth hxyc
      have hw' : IsLUB {x, yᶜ} wᶜᶜ := by
        simpa only [Orthoposet.compl_compl] using hw
      have hd_glb : IsGLB {y, xᶜ} wᶜ := by
        have h1 : IsGLB {xᶜ, yᶜᶜ} wᶜ := Orthoposet.isGLB_pair_compl_iff_isLUB.mpr hw'
        rw [Orthoposet.compl_compl, Set.pair_comm] at h1
        exact h1
      have hd_orth : Orthoposet.Orthogonal x wᶜ := by
        rw [Orthoposet.orthogonal_iff, Orthoposet.compl_compl]
        exact hw.1 (Set.mem_insert _ _)
      have hgom := IsGeneralizedOrthomodularPoset.gom hxy
      rw [hd_glb.lowerBounds_eq] at hgom
      refine ⟨wᶜ, hd_orth, ⟨?_, fun u hu ↦ ?_⟩⟩
      · rintro t (rfl | ht)
        · exact hxy
        · rw [Set.mem_singleton_iff.mp ht]
          exact hd_glb.1 (Set.mem_insert y {xᶜ})
      · have hu_mem : u ∈ upperBounds ({x} ∪ Set.Iic wᶜ) := by
          rintro t (rfl | htw)
          · exact hu (Set.mem_insert _ _)
          · exact htw.trans (hu (Set.mem_insert_of_mem _ rfl))
        rw [← hgom] at hu_mem
        exact hu_mem (Set.mem_singleton y))

/-- When orthogonal pairs admit least upper bounds, a generalized orthomodular poset is
equivalent to an orthomodular poset. -/
theorem isGeneralizedOrthomodularPoset_iff_orthomodular_of_orthogonal
    {P : Type*} [Orthoposet P]
    (horth : ∀ ⦃x y : P⦄, x ≤ yᶜ → ∃ z : P, IsLUB {x, y} z) :
    IsGeneralizedOrthomodularPoset P ↔ Orthoposet.IsOrthomodularPoset P := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let _ := h.toOrthomodularPosetOfOrthogonal horth
    infer_instance
  · let _ := Orthoposet.toOrthomodularPoset P
    infer_instance

/-- Every Boolean poset is a generalized orthomodular poset. -/
theorem BooleanPoset.toIsGeneralizedOrthomodularPoset {B : Type*} [PaperLib.BooleanPoset B] :
    IsGeneralizedOrthomodularPoset B where
  gom {x y} hxy := by
    have hdist :=
      PaperLib.Order.IsDistributivePoset.upperBounds_lowerBounds_pair_union_singleton y xᶜ x
    rw [Set.union_comm] at hdist
    have hyx : upperBounds {y, x} = upperBounds {y} := by
      ext u
      simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨fun h ↦ h.1, fun hyu ↦ ⟨hyu, hxy.trans hyu⟩⟩
    have hunion : upperBounds {y} ∪ ({⊤} : Set B) = upperBounds {y} := by
      ext u
      simp only [Set.mem_union, Set.mem_singleton_iff, mem_upperBounds, forall_eq]
      exact ⟨fun h ↦ h.elim id (fun hu ↦ hu ▸ le_top), Or.inl⟩
    rw [hdist, hyx, PaperLib.BooleanPoset.upperBounds_compl_left, hunion,
      Order.upperBounds_lowerBounds_upperBounds]

/-- Canonical typeclass instance viewing every Boolean poset as a generalized orthomodular
poset. -/
instance (priority := 50) BooleanPoset.instIsGeneralizedOrthomodularPoset {B : Type*}
    [PaperLib.BooleanPoset B] : IsGeneralizedOrthomodularPoset B :=
  BooleanPoset.toIsGeneralizedOrthomodularPoset

end GeneralizedOrthomodularPoset

/-! ### Horizontal sums of orthoposets and generalized orthomodular posets -/

namespace HorizontalSum

open _root_.HorizontalSum

section OrderTransport

variable {I : Type*} {P : I → Type*} [∀ i, PartialOrder (P i)] [∀ i, BoundedOrder (P i)]

/-- The canonical map `HorizontalSum.inl i` from each summand into `HorizontalSum P` is
injective. -/
theorem inl_injective (i : I) : Function.Injective (inl (L := P) i) := by
  by_cases hnt : Nontrivial (P i)
  · exact (inlOrderEmbedding (L := P) i).injective
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact fun a b _ ↦ Subsingleton.elim a b

/-- Injectivity equivalence for `HorizontalSum.inl i`. -/
@[simp]
theorem inl_inj (i : I) {a b : P i} : inl (L := P) i a = inl (L := P) i b ↔ a = b :=
  (inl_injective i).eq_iff

/-- `HorizontalSum.inl i` reflects and preserves `≤` on every summand. -/
@[simp]
theorem inl_le_inl_iff (i : I) {a b : P i} : inl (L := P) i a ≤ inl (L := P) i b ↔ a ≤ b := by
  by_cases hnt : Nontrivial (P i)
  · exact (inlOrderEmbedding (L := P) i).le_iff_le
  · rw [not_nontrivial_iff_subsingleton] at hnt
    simp [Subsingleton.elim a b]

/-- `HorizontalSum.inl i` reflects and preserves `<` on every summand. -/
@[simp]
theorem inl_lt_inl_iff (i : I) {a b : P i} : inl (L := P) i a < inl (L := P) i b ↔ a < b := by
  simp only [lt_iff_le_not_ge, inl_le_inl_iff]

/-- `HorizontalSum.inl i a = ⊥` if and only if `a = ⊥`. -/
theorem inl_eq_bot_iff (i : I) {a : P i} : inl (L := P) i a = ⊥ ↔ a = ⊥ := by
  rw [← inl_bot (L := P) i, inl_inj]

/-- On a nontrivial summand, `HorizontalSum.inl i a = ⊤` if and only if `a = ⊤`. -/
theorem inl_eq_top_iff (i : I) [Nontrivial (P i)] {a : P i} :
    inl (L := P) i a = ⊤ ↔ a = ⊤ := by
  rw [← inl_top (L := P) i, inl_inj]

/-- Trichotomy for elements of `HorizontalSum P`: every element is `⊥`, `⊤`, or an interior
element `mid i a`. -/
theorem eq_bot_or_top_or_mid (x : HorizontalSum P) :
    x = ⊥ ∨ x = ⊤ ∨ ∃ (i : I) (a : P i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤),
      x = mid i a ha₁ ha₂ := by
  rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨i, a, ha₁, ha₂, rfl⟩)
  · exact Or.inr (Or.inl rfl)

/-- Equality characterization for interior elements `HorizontalSum.mid`. -/
theorem mid_eq_mid_iff {i j : I} {a : P i} {b : P j} {ha₁ : a ≠ ⊥} {ha₂ : a ≠ ⊤}
    {hb₁ : b ≠ ⊥} {hb₂ : b ≠ ⊤} :
    (mid i a ha₁ ha₂ : HorizontalSum P) = mid j b hb₁ hb₂ ↔ ∃ h : i = j, h ▸ a = b :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- No interior element of `HorizontalSum P` lies below `⊥`. -/
theorem not_mid_le_bot (i : I) (a : P i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤) :
    ¬ ((mid i a ha₁ ha₂ : HorizontalSum P) ≤ ⊥) := fun h ↦ le_def.mp h

/-- `⊤` does not lie below any interior element of `HorizontalSum P`. -/
theorem not_top_le_mid (i : I) (a : P i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤) :
    ¬ ((⊤ : HorizontalSum P) ≤ mid i a ha₁ ha₂) := fun h ↦ le_def.mp h

/-- Every interior element of `HorizontalSum P` is strictly above `⊥`. -/
@[simp]
theorem bot_lt_mid (i : I) (a : P i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤) :
    (⊥ : HorizontalSum P) < mid i a ha₁ ha₂ :=
  bot_lt_iff_ne_bot.mpr (mid_ne_bot i a ha₁ ha₂)

/-- Every interior element of `HorizontalSum P` is strictly below `⊤`. -/
@[simp]
theorem mid_lt_top (i : I) (a : P i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤) :
    (mid i a ha₁ ha₂ : HorizontalSum P) < ⊤ :=
  lt_top_iff_ne_top.mpr (mid_ne_top i a ha₁ ha₂)

/-- Interior elements from distinct summands are incomparable (`¬ mid i a ≤ mid j b`). -/
theorem not_le_of_mid_ne {i j : I} (hij : i ≠ j) (a : P i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤)
    (b : P j) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤) :
    ¬ ((mid i a ha₁ ha₂ : HorizontalSum P) ≤ mid j b hb₁ hb₂) := by
  rw [mid_le_mid_iff]; rintro ⟨h, _⟩; exact hij h

/-- Characterization of elements lying below an interior element `mid i a`. -/
theorem le_mid_iff {i : I} {a : P i} {ha₁ : a ≠ ⊥} {ha₂ : a ≠ ⊤} {x : HorizontalSum P} :
    x ≤ mid i a ha₁ ha₂ ↔
      x = ⊥ ∨ ∃ (b : P i) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤), x = mid i b hb₁ hb₂ ∧ b ≤ a := by
  rcases x with _ | ⟨j, b, hb₁, hb₂⟩ | _
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ bot_le⟩
  · refine ⟨fun h ↦ ?_, ?_⟩
    · rcases mid_le_mid_iff.mp h with ⟨rfl, hba⟩
      exact Or.inr ⟨b, hb₁, hb₂, rfl, hba⟩
    · rintro (h | ⟨b', hb'₁, hb'₂, heq, hba⟩)
      · cases h
      · cases heq; exact mid_le_mid_iff.mpr ⟨rfl, hba⟩
  · refine ⟨fun h ↦ False.elim (not_top_le_mid i a ha₁ ha₂ h), ?_⟩
    rintro (h | ⟨_, _, _, h, _⟩) <;> cases h

/-- Characterization of elements lying above an interior element `mid i a`. -/
theorem mid_le_iff {i : I} {a : P i} {ha₁ : a ≠ ⊥} {ha₂ : a ≠ ⊤} {x : HorizontalSum P} :
    mid i a ha₁ ha₂ ≤ x ↔
      x = ⊤ ∨ ∃ (b : P i) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤), x = mid i b hb₁ hb₂ ∧ a ≤ b := by
  rcases x with _ | ⟨j, b, hb₁, hb₂⟩ | _
  · refine ⟨fun h ↦ False.elim (not_mid_le_bot i a ha₁ ha₂ h), ?_⟩
    rintro (h | ⟨_, _, _, h, _⟩) <;> cases h
  · refine ⟨fun h ↦ ?_, ?_⟩
    · rcases mid_le_mid_iff.mp h with ⟨rfl, hab⟩
      exact Or.inr ⟨b, hb₁, hb₂, rfl, hab⟩
    · rintro (h | ⟨b', hb'₁, hb'₂, heq, hab⟩)
      · cases h
      · cases heq; exact mid_le_mid_iff.mpr ⟨rfl, hab⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ le_top⟩

/-- Elements lying below `mid i a` are precisely images `inl i b` with `b ≤ a`. -/
theorem le_mid_iff_exists_inl {i : I} {a : P i} {ha₁ : a ≠ ⊥} {ha₂ : a ≠ ⊤}
    {x : HorizontalSum P} :
    x ≤ mid i a ha₁ ha₂ ↔ ∃ b : P i, b ≤ a ∧ x = inl i b := by
  rw [le_mid_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨b, hb₁, hb₂, rfl, hba⟩)
    · exact ⟨⊥, bot_le, (inl_bot i).symm⟩
    · exact ⟨b, hba, (inl_of_ne_bot_of_ne_top i hb₁ hb₂).symm⟩
  · rintro ⟨b, hba, rfl⟩
    by_cases hb₁ : b = ⊥
    · subst hb₁; exact Or.inl (inl_bot i)
    · have hb₂ : b ≠ ⊤ := fun hb ↦ ha₂ (top_le_iff.mp (hb ▸ hba))
      exact Or.inr ⟨b, hb₁, hb₂, inl_of_ne_bot_of_ne_top i hb₁ hb₂, hba⟩

/-- Elements lying above `mid i a` are precisely images `inl i b` with `a ≤ b`. -/
theorem mid_le_iff_exists_inl {i : I} {a : P i} {ha₁ : a ≠ ⊥} {ha₂ : a ≠ ⊤}
    {x : HorizontalSum P} :
    mid i a ha₁ ha₂ ≤ x ↔ ∃ b : P i, a ≤ b ∧ x = inl i b := by
  rw [mid_le_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨b, hb₁, hb₂, rfl, hab⟩)
    · have htb : (⊤ : P i) ≠ ⊥ := fun htb ↦ ha₁ (le_bot_iff.mp (htb ▸ le_top))
      exact ⟨⊤, le_top, (inl_top_of_ne_bot htb).symm⟩
    · exact ⟨b, hab, (inl_of_ne_bot_of_ne_top i hb₁ hb₂).symm⟩
  · rintro ⟨b, hab, rfl⟩
    have hb₁ : b ≠ ⊥ := fun hb ↦ ha₁ (le_bot_iff.mp (hb ▸ hab))
    by_cases hb₂ : b = ⊤
    · subst hb₂; exact Or.inl (inl_top_of_ne_bot hb₁)
    · exact Or.inr ⟨b, hb₁, hb₂, inl_of_ne_bot_of_ne_top i hb₁ hb₂, hab⟩

/-- The lower cone of two interior elements from distinct summands is `{⊥}`. -/
theorem lowerBounds_mid_pair_of_ne {i j : I} (hij : i ≠ j) (a : P i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤)
    (b : P j) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤) :
    lowerBounds {(mid i a ha₁ ha₂ : HorizontalSum P), mid j b hb₁ hb₂} = {⊥} := by
  ext u
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨hua, hub⟩ ↦ ?_, fun h ↦ h ▸ ⟨bot_le, bot_le⟩⟩
  rcases le_mid_iff.mp hua with rfl | ⟨_, _, _, rfl, _⟩
  · rfl
  · rcases le_mid_iff.mp hub with h | ⟨_, _, _, heq, _⟩
    · cases h
    · rcases mid_eq_mid_iff.mp heq with ⟨hji, _⟩; exact (hij hji).elim

/-- The upper cone of two interior elements from distinct summands is `{⊤}`. -/
theorem upperBounds_mid_pair_of_ne {i j : I} (hij : i ≠ j) (a : P i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤)
    (b : P j) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤) :
    upperBounds {(mid i a ha₁ ha₂ : HorizontalSum P), mid j b hb₁ hb₂} = {⊤} := by
  ext u
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨hau, hbu⟩ ↦ ?_, fun h ↦ h ▸ ⟨le_top, le_top⟩⟩
  rcases mid_le_iff.mp hau with rfl | ⟨_, _, _, rfl, _⟩
  · rfl
  · rcases mid_le_iff.mp hbu with h | ⟨_, _, _, heq, _⟩
    · cases h
    · rcases mid_eq_mid_iff.mp heq with ⟨hji, _⟩; exact (hij hji).elim

/-- Lower cone transport along `HorizontalSum.inl i` for any subset containing a non-top
element. -/
theorem lowerBounds_image_inl_of_exists_ne_top {i : I} {s : Set (P i)}
    (hs : ∃ x ∈ s, x ≠ ⊤) :
    lowerBounds (inl (L := P) i '' s) = inl (L := P) i '' lowerBounds s := by
  ext u
  simp only [mem_lowerBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun hu ↦ ?_, fun ⟨b, hb, hbu⟩ x hxs ↦ hbu ▸ (inl i).monotone (hb x hxs)⟩
  obtain ⟨x₀, hx₀s, hx₀_top⟩ := hs
  have hux₀ : u ≤ inl i x₀ := hu x₀ hx₀s
  by_cases hx₀_bot : x₀ = ⊥
  · rw [hx₀_bot, inl_bot] at hux₀
    refine ⟨⊥, fun _ _ ↦ bot_le, ?_⟩
    rw [inl_bot, le_bot_iff.mp hux₀]
  · rw [inl_of_ne_bot_of_ne_top i hx₀_bot hx₀_top, le_mid_iff_exists_inl] at hux₀
    obtain ⟨b, _, rfl⟩ := hux₀
    exact ⟨b, fun x hxs ↦ (inl_le_inl_iff i).mp (hu x hxs), rfl⟩

/-- Upper cone transport along `HorizontalSum.inl i` for any subset containing a non-bottom
element. -/
theorem upperBounds_image_inl_of_exists_ne_bot {i : I} {s : Set (P i)}
    (hs : ∃ x ∈ s, x ≠ ⊥) :
    upperBounds (inl (L := P) i '' s) = inl (L := P) i '' upperBounds s := by
  ext u
  simp only [mem_upperBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun hu ↦ ?_, fun ⟨b, hb, hbu⟩ x hxs ↦ hbu ▸ (inl i).monotone (hb x hxs)⟩
  obtain ⟨x₀, hx₀s, hx₀_bot⟩ := hs
  have hx₀u : inl i x₀ ≤ u := hu x₀ hx₀s
  by_cases hx₀_top : x₀ = ⊤
  · have htb : (⊤ : P i) ≠ ⊥ := hx₀_top ▸ hx₀_bot
    rw [hx₀_top, inl_top_of_ne_bot htb] at hx₀u
    refine ⟨⊤, fun _ _ ↦ le_top, ?_⟩
    rw [inl_top_of_ne_bot htb, top_le_iff.mp hx₀u]
  · rw [inl_of_ne_bot_of_ne_top i hx₀_bot hx₀_top, mid_le_iff_exists_inl] at hx₀u
    obtain ⟨b, _, rfl⟩ := hx₀u
    exact ⟨b, fun x hxs ↦ (inl_le_inl_iff i).mp (hu x hxs), rfl⟩

/-- Minimal elements commute with `HorizontalSum.inl i`. -/
theorem minimalElements_image_inl (i : I) (s : Set (P i)) :
    Order.minimalElements (inl (L := P) i '' s) = inl (L := P) i '' Order.minimalElements s := by
  ext u
  simp only [Order.mem_minimalElements_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, has, rfl⟩, hmin⟩
    exact ⟨a, ⟨has, fun a' ha' hle ↦ (inl_inj i).mp (hmin a' ha' ((inl_le_inl_iff i).mpr hle))⟩,
      rfl⟩
  · rintro ⟨a, ⟨has, hmin⟩, rfl⟩
    exact ⟨⟨a, has, rfl⟩, fun a' ha' hle ↦
      (inl_inj i).mpr (hmin a' ha' ((inl_le_inl_iff i).mp hle))⟩

end OrderTransport

section OrthoposetStructure

variable {I : Type*} {P : I → Type*} [∀ i, Orthoposet (P i)]

/-- Orthocomplementation on `HorizontalSum P`, swapping `⊥` and `⊤` and acting summandwise on
interior elements. -/
@[expose]
def compl : HorizontalSum P → HorizontalSum P
  | bot => top
  | mid i a ha₁ ha₂ =>
    mid i aᶜ (mt Orthoposet.compl_eq_bot.mp ha₂) (mt Orthoposet.compl_eq_top.mp ha₁)
  | top => bot

/-- Scoped `Compl` instance on `HorizontalSum P`. -/
scoped instance instCompl : Compl (HorizontalSum P) := ⟨compl⟩

/-- Orthocomplementation of `⊥` in `HorizontalSum P` is `⊤`. -/
@[simp] theorem compl_bot : (⊥ : HorizontalSum P)ᶜ = ⊤ := rfl

/-- Orthocomplementation of `⊤` in `HorizontalSum P` is `⊥`. -/
@[simp] theorem compl_top : (⊤ : HorizontalSum P)ᶜ = ⊥ := rfl

/-- Orthocomplementation of an interior element `mid i a` in `HorizontalSum P`. -/
@[simp]
theorem compl_mid (i : I) (a : P i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤) :
    (mid i a ha₁ ha₂ : HorizontalSum P)ᶜ =
      mid i aᶜ (mt Orthoposet.compl_eq_bot.mp ha₂) (mt Orthoposet.compl_eq_top.mp ha₁) := rfl

/-- `HorizontalSum.inl i` commutes with orthocomplementation on nontrivial summands. -/
@[simp]
theorem inl_compl (i : I) [Nontrivial (P i)] (a : P i) :
    inl (L := P) i aᶜ = (inl (L := P) i a)ᶜ := by
  by_cases ha₁ : a = ⊥
  · subst ha₁; rw [Orthoposet.compl_bot, inl_top, inl_bot, compl_bot]
  · by_cases ha₂ : a = ⊤
    · subst ha₂; rw [Orthoposet.compl_top, inl_bot, inl_top, compl_top]
    · have hac₁ : aᶜ ≠ ⊥ := mt Orthoposet.compl_eq_bot.mp ha₂
      have hac₂ : aᶜ ≠ ⊤ := mt Orthoposet.compl_eq_top.mp ha₁
      rw [inl_of_ne_bot_of_ne_top i hac₁ hac₂, inl_of_ne_bot_of_ne_top i ha₁ ha₂, compl_mid]

/-- Orthoposet structure on the horizontal sum `HorizontalSum P` of a family of orthoposets. -/
@[expose, instance_reducible]
def orthoposet : Orthoposet (HorizontalSum P) where
  compl_compl x := by
    rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _
    · rfl
    · simp only [compl_mid, Orthoposet.compl_compl]
    · rfl
  compl_anti {x y} hxy := by
    rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _ <;> rcases y with _ | ⟨j, b, hb₁, hb₂⟩ | _
    all_goals try exact trivial
    all_goals try exact False.elim (le_def.mp hxy)
    rcases mid_le_mid_iff.mp hxy with ⟨rfl, hab⟩
    exact ⟨rfl, Orthoposet.compl_anti hab⟩
  isLUB_compl x := by
    rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _
    · exact ⟨fun _ _ ↦ le_top, fun _ hu ↦ hu (Set.mem_insert_of_mem _ rfl)⟩
    · refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
      have hau : mid i a ha₁ ha₂ ≤ u := hu (Set.mem_insert _ _)
      have hacu : (mid i a ha₁ ha₂ : HorizontalSum P)ᶜ ≤ u := hu (Set.mem_insert_of_mem _ rfl)
      rw [compl_mid] at hacu
      rcases mid_le_iff.mp hau with rfl | ⟨b, _, _, rfl, hab⟩
      · exact le_rfl
      · rcases mid_le_iff.mp hacu with h | ⟨_, _, hb₂, heq, hacb⟩
        · cases h
        · cases heq
          have hb_top : (⊤ : P i) ≤ b := (Orthoposet.isLUB_compl a).2 (by
            rintro t (rfl | ht)
            · exact hab
            · exact Set.mem_singleton_iff.mp ht ▸ hacb)
          exact (hb₂ (top_le_iff.mp hb_top)).elim
    · exact ⟨fun _ _ ↦ le_top, fun _ hu ↦ hu (Set.mem_insert _ _)⟩
  isGLB_compl x := by
    rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _
    · exact ⟨fun _ _ ↦ bot_le, fun _ hu ↦ hu (Set.mem_insert _ _)⟩
    · refine ⟨fun _ _ ↦ bot_le, fun u hu ↦ ?_⟩
      have hua : u ≤ mid i a ha₁ ha₂ := hu (Set.mem_insert _ _)
      have huac : u ≤ (mid i a ha₁ ha₂ : HorizontalSum P)ᶜ := hu (Set.mem_insert_of_mem _ rfl)
      rw [compl_mid] at huac
      rcases le_mid_iff.mp hua with rfl | ⟨b, _, _, rfl, hba⟩
      · exact le_rfl
      · rcases le_mid_iff.mp huac with h | ⟨_, hb₁, _, heq, hbac⟩
        · cases h
        · cases heq
          have hb_bot : b ≤ (⊥ : P i) := (Orthoposet.isGLB_compl a).2 (by
            rintro t (rfl | ht)
            · exact hba
            · exact Set.mem_singleton_iff.mp ht ▸ hbac)
          exact (hb₁ (le_bot_iff.mp hb_bot)).elim
    · exact ⟨fun _ _ ↦ bot_le, fun _ hu ↦ hu (Set.mem_insert_of_mem _ rfl)⟩

/-- Scoped `Orthoposet` instance on `HorizontalSum P`. -/
scoped instance instOrthoposet : Orthoposet (HorizontalSum P) := orthoposet

/-- The horizontal sum of generalized orthomodular posets is a generalized orthomodular
poset. -/
theorem isGeneralizedOrthomodularPoset [∀ i, IsGeneralizedOrthomodularPoset (P i)] :
    IsGeneralizedOrthomodularPoset (HorizontalSum P) where
  gom {x y} hxy := by
    rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _
    · change upperBounds {y} =
        upperBounds ({(⊥ : HorizontalSum P)} ∪ lowerBounds {y, (⊥ : HorizontalSum P)ᶜ})
      ext u
      simp only [compl_bot, mem_upperBounds, mem_lowerBounds, Set.mem_singleton_iff,
        Set.mem_union, Set.mem_insert_iff, forall_eq_or_imp, forall_eq]
      exact ⟨fun hyu ↦ ⟨bot_le.trans hyu, fun _ ⟨hty, _⟩ ↦ hty.trans hyu⟩,
        fun ⟨_, hu⟩ ↦ hu y ⟨le_rfl, le_top⟩⟩
    · rcases y with _ | ⟨j, b, hb₁, hb₂⟩ | _
      · exact False.elim (not_mid_le_bot i a ha₁ ha₂ hxy)
      · rcases mid_le_mid_iff.mp hxy with ⟨rfl, hab⟩
        have hnt : Nontrivial (P i) := ⟨⟨a, ⊥, ha₁⟩⟩
        have hpair : ({mid i b hb₁ hb₂, (mid i a ha₁ ha₂)ᶜ} : Set (HorizontalSum P)) =
            inl i '' {b, aᶜ} := by
          rw [← inl_of_ne_bot_of_ne_top i hb₁ hb₂, ← inl_of_ne_bot_of_ne_top i ha₁ ha₂,
            ← inl_compl, Set.image_pair]
        have hunion : ({mid i a ha₁ ha₂} ∪ inl i '' lowerBounds {b, aᶜ} : Set (HorizontalSum P)) =
            inl i '' ({a} ∪ lowerBounds {b, aᶜ}) := by
          rw [← inl_of_ne_bot_of_ne_top i ha₁ ha₂, ← Set.image_singleton, ← Set.image_union]
        rw [hpair, lowerBounds_image_inl_of_exists_ne_top ⟨b, Set.mem_insert b {aᶜ}, hb₂⟩,
          hunion, upperBounds_image_inl_of_exists_ne_bot ⟨a, Or.inl (Set.mem_singleton a), ha₁⟩,
          ← inl_of_ne_bot_of_ne_top i hb₁ hb₂, ← Set.image_singleton,
          upperBounds_image_inl_of_exists_ne_bot ⟨b, Set.mem_singleton b, hb₁⟩,
          IsGeneralizedOrthomodularPoset.gom hab]
      · change upperBounds {(⊤ : HorizontalSum P)} =
          upperBounds ({mid i a ha₁ ha₂} ∪
            lowerBounds {(⊤ : HorizontalSum P), (mid i a ha₁ ha₂)ᶜ})
        ext u
        simp only [mem_upperBounds, Set.mem_singleton_iff, forall_eq, Set.mem_union,
          Set.mem_insert_iff, mem_lowerBounds, forall_eq_or_imp]
        refine ⟨fun hu ↦ ⟨le_top.trans hu, fun _ _ ↦ le_top.trans hu⟩, fun ⟨hxu, hxcu⟩ ↦ ?_⟩
        exact (Orthoposet.isLUB_compl (mid i a ha₁ ha₂)).2 (by
          rintro t (rfl | ht)
          · exact hxu
          · exact Set.mem_singleton_iff.mp ht ▸ hxcu _ ⟨le_top, le_rfl⟩)
    · change upperBounds {y} =
        upperBounds ({(⊤ : HorizontalSum P)} ∪ lowerBounds {y, (⊤ : HorizontalSum P)ᶜ})
      have hy : y = ⊤ := top_le_iff.mp hxy
      subst hy
      ext u
      simp only [mem_upperBounds, Set.mem_singleton_iff, forall_eq, Set.mem_union,
        Set.mem_insert_iff, mem_lowerBounds, forall_eq_or_imp]
      exact ⟨fun hu ↦ ⟨hu, fun _ _ ↦ le_top.trans hu⟩, fun h ↦ h.1⟩

/-- Scoped `IsGeneralizedOrthomodularPoset` instance on `HorizontalSum P`. -/
scoped instance instIsGeneralizedOrthomodularPoset [∀ i, IsGeneralizedOrthomodularPoset (P i)] :
    IsGeneralizedOrthomodularPoset (HorizontalSum P) :=
  isGeneralizedOrthomodularPoset

/-- A horizontal sum of at least two nontrivial orthoposets is never a distributive poset. -/
theorem not_isDistributivePoset [Nontrivial I]
    (hnt : ∀ i, ∃ a : P i, a ≠ ⊥ ∧ a ≠ ⊤) :
    ¬ Order.IsDistributivePoset (HorizontalSum P) := by
  intro hdist
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  obtain ⟨a, ha₁, ha₂⟩ := hnt i
  obtain ⟨b, hb₁, hb₂⟩ := hnt j
  let x : HorizontalSum P := mid i a ha₁ ha₂
  let y : HorizontalSum P := mid j b hb₁ hb₂
  have hy_lhs : y ∈ lowerBounds (upperBounds {x, xᶜ} ∪ {y}) := by
    rw [PaperLib.Order.isLUB_pair_top_iff_upperBounds_eq_singleton.mp (Orthoposet.isLUB_compl x)]
    rintro u (hu | hu)
    · exact Set.mem_singleton_iff.mp hu ▸ le_top
    · exact (Set.mem_singleton_iff.mp hu).ge
  rw [Order.IsDistributivePoset.lowerBounds_upperBounds_union_singleton x xᶜ y] at hy_lhs
  have hlow_xy : lowerBounds {x, y} = {⊥} :=
    lowerBounds_mid_pair_of_ne hij a ha₁ ha₂ b hb₁ hb₂
  have hlow_xcy : lowerBounds {xᶜ, y} = {⊥} :=
    lowerBounds_mid_pair_of_ne hij aᶜ (mt Orthoposet.compl_eq_bot.mp ha₂)
      (mt Orthoposet.compl_eq_top.mp ha₁) b hb₁ hb₂
  have hup_bot : upperBounds (lowerBounds {x, y} ∪ lowerBounds {xᶜ, y}) = Set.univ := by
    rw [hlow_xy, hlow_xcy, Set.union_self]
    ext u; simp only [mem_upperBounds, Set.mem_singleton_iff, forall_eq, bot_le, Set.mem_univ]
  rw [hup_bot] at hy_lhs
  exact not_mid_le_bot j b hb₁ hb₂ (hy_lhs (Set.mem_univ ⊥))

end OrthoposetStructure

end HorizontalSum

end PaperLib
