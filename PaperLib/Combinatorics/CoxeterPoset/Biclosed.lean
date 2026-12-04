module

public import PaperLib.GroupTheory.Coxeter.ShortInversion

import PaperLib.GroupTheory.Coxeter.RootDepth

/-!
# Biclosed Sets of Positive Geometric Roots and Inversion-Set Characterization

For an arbitrary Coxeter system `cs : CoxeterSystem M W` (with no finiteness assumptions on `B` or
`W`), this module develops the theory of **biclosed sets** of positive geometric roots:

1. **Biclosed sets (`CoxeterSystem.IsBiclosed`)**: subsets `A ⊆ cs.posGeometricRoots` closed under
   two-element root cones (`cs.rootCone {α, β} ⊆ A` for `α, β ∈ A`) whose complements in
   `cs.posGeometricRoots` are likewise closed under two-element root cones.
2. **Complement symmetry**: `A ⊆ cs.posGeometricRoots` is biclosed if and only if
   `cs.posGeometricRoots \ A` is biclosed.
3. **Inversion sets are biclosed**: every root inversion set `cs.rootInversions w` is biclosed.
4. **Finite biclosed sets are root inversion sets**: every finite biclosed set `A` equals
   `cs.rootInversions w` for a unique `w : W`; thus `(cs.IsBiclosed A ∧ A.Finite)` characterizes
   the root inversion sets of `W`.
5. **Non-vacuity witnesses**: explicit proper biclosed and non-biclosed subsets on
   `TauCeti.permCoxeterSystem 3`, and an infinite biclosed set on `CoxeterMatrix.infiniteDihedral`
   not of the form `cs.rootInversions w`.

## Main declarations

* `CoxeterSystem.IsBiclosed`, `CoxeterSystem.isBiclosed_def`, `CoxeterSystem.isBiclosed_iff`,
  `CoxeterSystem.IsBiclosed.subset_posGeometricRoots`, `CoxeterSystem.IsBiclosed.closed`,
  `CoxeterSystem.IsBiclosed.coclosed`, `CoxeterSystem.isBiclosed_empty`,
  `CoxeterSystem.isBiclosed_posGeometricRoots`.
* `CoxeterSystem.IsBiclosed.sdiff`, `CoxeterSystem.isBiclosed_sdiff_iff`.
* `CoxeterSystem.rootInversions_simple`, `CoxeterSystem.isBiclosed_rootInversions`.
* `CoxeterSystem.exists_rootInversions_eq_of_isBiclosed`,
  `CoxeterSystem.existsUnique_rootInversions_eq_of_isBiclosed`,
  `CoxeterSystem.isBiclosed_and_finite_iff_exists_rootInversions`.
* `CoxeterSystem.exists_isBiclosed_and_not_isBiclosed_permCoxeterSystem`,
  `CoxeterSystem.isBiclosed_posGeometricRoots_infiniteDihedral`.
-/

public section

open scoped NNReal

namespace CoxeterSystem

/-! ### Biclosed sets of positive geometric roots -/

section Biclosed

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A subset `A` of `cs.posGeometricRoots` is **biclosed** if it is closed under two-element root
cones (`cs.rootCone {α, β} ⊆ A` for `α, β ∈ A`) and its complement in `cs.posGeometricRoots` is
likewise closed under two-element root cones (whenever `α, β ∈ cs.posGeometricRoots`, `γ ∈ A`, and
`γ ∈ cs.rootCone {α, β}`, either `α ∈ A` or `β ∈ A`). -/
def IsBiclosed (A : Set (B →₀ ℝ)) : Prop :=
  A ⊆ cs.posGeometricRoots ∧
  (∀ α ∈ A, ∀ β ∈ A, cs.rootCone {α, β} ⊆ A) ∧
  (∀ α ∈ cs.posGeometricRoots, ∀ β ∈ cs.posGeometricRoots, ∀ γ ∈ A,
    γ ∈ cs.rootCone {α, β} → α ∈ A ∨ β ∈ A)

/-- Definitional unfolding of `CoxeterSystem.IsBiclosed`. -/
theorem isBiclosed_def (A : Set (B →₀ ℝ)) :
    cs.IsBiclosed A =
      (A ⊆ cs.posGeometricRoots ∧
        (∀ α ∈ A, ∀ β ∈ A, cs.rootCone {α, β} ⊆ A) ∧
        (∀ α ∈ cs.posGeometricRoots, ∀ β ∈ cs.posGeometricRoots, ∀ γ ∈ A,
          γ ∈ cs.rootCone {α, β} → α ∈ A ∨ β ∈ A)) :=
  (rfl)

/-- Membership and closure characterization of `CoxeterSystem.IsBiclosed`. -/
@[simp, grind =]
theorem isBiclosed_iff {A : Set (B →₀ ℝ)} :
    cs.IsBiclosed A ↔
      A ⊆ cs.posGeometricRoots ∧
      (∀ α ∈ A, ∀ β ∈ A, cs.rootCone {α, β} ⊆ A) ∧
      (∀ α ∈ cs.posGeometricRoots, ∀ β ∈ cs.posGeometricRoots, ∀ γ ∈ A,
        γ ∈ cs.rootCone {α, β} → α ∈ A ∨ β ∈ A) :=
  Iff.rfl

section DotBiclosed

variable {cs}

/-- Every biclosed set is contained in `cs.posGeometricRoots`. -/
theorem IsBiclosed.subset_posGeometricRoots {A : Set (B →₀ ℝ)} (hA : cs.IsBiclosed A) :
    A ⊆ cs.posGeometricRoots :=
  hA.1

/-- Closedness of a biclosed set under two-element root cones. -/
theorem IsBiclosed.closed {A : Set (B →₀ ℝ)} (hA : cs.IsBiclosed A)
    {α β : B →₀ ℝ} (hα : α ∈ A) (hβ : β ∈ A) : cs.rootCone {α, β} ⊆ A :=
  hA.2.1 α hα β hβ

/-- Coclosedness of a biclosed set: if a root in `A` lies in the root cone of two positive
geometric roots, at least one of those two roots lies in `A`. -/
theorem IsBiclosed.coclosed {A : Set (B →₀ ℝ)} (hA : cs.IsBiclosed A)
    {α β γ : B →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots)
    (hγ : γ ∈ A) (hcone : γ ∈ cs.rootCone {α, β}) : α ∈ A ∨ β ∈ A :=
  hA.2.2 α hα β hβ γ hγ hcone

end DotBiclosed

/-- The empty set is biclosed. -/
theorem isBiclosed_empty : cs.IsBiclosed ∅ :=
  ⟨Set.empty_subset _, fun _ h ↦ h.elim, fun _ _ _ _ _ h ↦ h.elim⟩

/-- The full set of positive geometric roots `cs.posGeometricRoots` is biclosed. -/
theorem isBiclosed_posGeometricRoots : cs.IsBiclosed cs.posGeometricRoots :=
  ⟨Set.Subset.rfl, fun _ _ _ _ ↦ cs.rootCone_subset_posGeometricRoots _,
    fun _ hα _ _ _ _ _ ↦ Or.inl hα⟩

end Biclosed

/-! ### Complement symmetry -/

section Complement

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

section DotComplement

variable {cs}

/-- The complement of a biclosed set in `cs.posGeometricRoots` is biclosed. -/
theorem IsBiclosed.sdiff {A : Set (B →₀ ℝ)} (hA : cs.IsBiclosed A) :
    cs.IsBiclosed (cs.posGeometricRoots \ A) := by
  refine ⟨Set.sdiff_subset, fun α hα β hβ γ hγ ↦ ?_, fun α hα β hβ γ hγ hcone ↦ ?_⟩
  · refine ⟨cs.rootCone_subset_posGeometricRoots _ hγ, fun hγA ↦ ?_⟩
    rcases hA.coclosed hα.1 hβ.1 hγA hγ with h | h
    · exact hα.2 h
    · exact hβ.2 h
  · by_contra hnot
    rw [not_or] at hnot
    have hαA : α ∈ A := by_contra fun h ↦ hnot.1 ⟨hα, h⟩
    have hβA : β ∈ A := by_contra fun h ↦ hnot.2 ⟨hβ, h⟩
    exact hγ.2 (hA.closed hαA hβA hcone)

end DotComplement

/-- A subset `A ⊆ cs.posGeometricRoots` is biclosed if and only if its complement
`cs.posGeometricRoots \ A` is biclosed. -/
theorem isBiclosed_sdiff_iff {A : Set (B →₀ ℝ)} (hA : A ⊆ cs.posGeometricRoots) :
    cs.IsBiclosed A ↔ cs.IsBiclosed (cs.posGeometricRoots \ A) := by
  refine ⟨IsBiclosed.sdiff, fun hcomp ↦ ?_⟩
  have heq : cs.posGeometricRoots \ (cs.posGeometricRoots \ A) = A := by
    ext x
    exact ⟨fun ⟨hx, hnot⟩ ↦ by_contra fun hxA ↦ hnot ⟨hx, hxA⟩,
      fun hxA ↦ ⟨hA hxA, fun ⟨_, hnot⟩ ↦ hnot hxA⟩⟩
  exact heq ▸ hcomp.sdiff

end Complement

/-! ### Root inversion sets are biclosed -/

section RootInversions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma span_nnreal_geometricRepresentation_nonneg_of_forall
    {A : Set (B →₀ ℝ)} (y : W) (hA : ∀ γ ∈ A, 0 ≤ cs.geometricRepresentation y⁻¹ γ)
    {x : B →₀ ℝ} (hx : x ∈ Submodule.span ℝ≥0 A) :
    0 ≤ cs.geometricRepresentation y⁻¹ x := by
  induction hx using Submodule.span_induction with
  | mem v hv => exact hA v hv
  | zero => simp
  | add _ _ _ _ hv₁ hv₂ => rw [map_add]; exact add_nonneg hv₁ hv₂
  | smul r v _ hv =>
    change 0 ≤ cs.geometricRepresentation y⁻¹ ((r : ℝ) • v)
    rw [map_smul]
    exact smul_nonneg r.2 hv

/-- The only geometric root inversion of a simple reflection `cs.simple i` is its simple root
`Finsupp.single i 1`. -/
@[simp]
theorem rootInversions_simple (i : B) :
    cs.rootInversions (cs.simple i) = {Finsupp.single i 1} := by
  have h1 : ¬ cs.IsRightDescent (1 : W) i := by simp [IsRightDescent]
  have h := cs.rootInversions_mul_simple_of_not_isRightDescent h1
  simpa using h

/-- Every geometric root inversion set `cs.rootInversions w` is biclosed. -/
theorem isBiclosed_rootInversions (w : W) : cs.IsBiclosed (cs.rootInversions w) := by
  refine ⟨cs.rootInversions_subset_posGeometricRoots w, ?_, ?_⟩
  · intro α hα β hβ
    have hsub := cs.rootCone_mono (Set.pair_subset hα hβ)
    rwa [cs.rootCone_rootInversions w] at hsub
  · intro α hα β hβ γ hγ hcone
    by_contra hnot
    rw [not_or] at hnot
    have hnonneg_of : ∀ {u : B →₀ ℝ}, u ∈ cs.posGeometricRoots → u ∉ cs.rootInversions w →
        0 ≤ cs.geometricRepresentation w⁻¹ u := by
      intro u hu hnu
      have hroot : cs.geometricRepresentation w⁻¹ u ∈ cs.geometricRoots :=
        (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
          (cs.mem_posGeometricRoots.mp hu).1
      have hnot_neg : cs.geometricRepresentation w⁻¹ u ∉ cs.negGeometricRoots :=
        fun hn ↦ hnu (cs.mem_rootInversions.mpr ⟨hu, hn⟩)
      have hpos := (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mpr hnot_neg
      exact (cs.mem_posGeometricRoots.mp hpos).2.le
    have hall : ∀ x ∈ ({α, β} : Set (B →₀ ℝ)), 0 ≤ cs.geometricRepresentation w⁻¹ x := by
      rintro x (rfl | rfl)
      · exact hnonneg_of hα hnot.1
      · exact hnonneg_of hβ hnot.2
    have hγ_nonneg := cs.span_nnreal_geometricRepresentation_nonneg_of_forall w hall
      (cs.mem_rootCone.mp hcone).2
    have hγ_neg : cs.geometricRepresentation w⁻¹ γ < 0 :=
      (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hγ).2).2
    exact not_le_of_gt hγ_neg hγ_nonneg

end RootInversions

/-! ### Finite biclosed sets are root inversion sets -/

section FiniteBiclosed

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma mem_rootCone_pair_iff {α β γ : B →₀ ℝ} :
    γ ∈ cs.rootCone {α, β} ↔
      γ ∈ cs.posGeometricRoots ∧ ∃ a b : ℝ≥0, (a : ℝ) • α + (b : ℝ) • β = γ := by
  rw [cs.mem_rootCone]
  refine and_congr_right fun _ ↦ ⟨fun hspan ↦ ?_, ?_⟩
  · let S : Submodule ℝ≥0 (B →₀ ℝ) :=
      { carrier := {x | ∃ a b : ℝ≥0, (a : ℝ) • α + (b : ℝ) • β = x}
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
          push_cast
          module
        zero_mem' := ⟨0, 0, by simp⟩
        smul_mem' := by
          rintro c _ ⟨a, b, rfl⟩
          refine ⟨c * a, c * b, ?_⟩
          change ((c : ℝ) * (a : ℝ)) • α + ((c : ℝ) * (b : ℝ)) • β =
            (c : ℝ) • ((a : ℝ) • α + (b : ℝ) • β)
          module }
    have hle : Submodule.span ℝ≥0 {α, β} ≤ S := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    exact hle hspan
  · rintro ⟨a, b, rfl⟩
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert α {β})))
      (Submodule.smul_mem _ b
        (Submodule.subset_span (Set.mem_insert_of_mem α (Set.mem_singleton β))))

private lemma exists_single_mem_of_isBiclosed_nonempty {A : Set (B →₀ ℝ)}
    (hA : cs.IsBiclosed A) (hne : A.Nonempty) :
    ∃ i : B, Finsupp.single i 1 ∈ A := by
  classical
  have hex : ∃ n : ℕ, ∃ β ∈ A, cs.rootDepth β = n :=
    let ⟨x, hx⟩ := hne
    ⟨cs.rootDepth x, x, hx, rfl⟩
  obtain ⟨β, hβA, hβ_dep⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ A, cs.rootDepth β ≤ cs.rootDepth x := fun x hx ↦
    hβ_dep ▸ Nat.find_min' hex ⟨x, hx, rfl⟩
  have hβ_pos : β ∈ cs.posGeometricRoots := hA.subset_posGeometricRoots hβA
  rcases Nat.eq_zero_or_pos (cs.rootDepth β) with h0 | hpos
  · obtain ⟨i, rfl⟩ := (cs.rootDepth_eq_zero_iff hβ_pos).mp h0
    exact ⟨i, hβA⟩
  · exfalso
    obtain ⟨g, i₀, hglen, hg⟩ := cs.exists_length_eq_rootDepth hβ_pos
    have hg1 : g ≠ 1 := fun h ↦ by rw [h, cs.length_one] at hglen; omega
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hg1
    set β' := cs.geometricRepresentation (cs.simple i) β
    have hβ_ne : β ≠ Finsupp.single i 1 := fun h ↦ by
      rw [h, cs.rootDepth_single] at hpos; omega
    have hβ'_pos : β' ∈ cs.posGeometricRoots := by
      rw [show β' = M.geometricReflection i β by simp [β']]
      exact ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ_pos, hβ_ne⟩).1
    have hact : cs.geometricRepresentation (g * cs.simple i) β' = Finsupp.single i₀ 1 := by
      calc cs.geometricRepresentation (g * cs.simple i) β'
          = cs.geometricRepresentation ((g * cs.simple i) * cs.simple i) β := by
            dsimp [β']; rw [← mul_apply_eq_comp, ← map_mul]
        _ = cs.geometricRepresentation g β := by rw [cs.simple_mul_simple_cancel_right]
        _ = Finsupp.single i₀ 1 := hg
    have hdep_le : cs.rootDepth β' ≤ cs.length (g * cs.simple i) := by
      rw [cs.rootDepth_def]
      exact Nat.sInf_le ⟨g * cs.simple i, i₀, rfl, hact⟩
    have hlen_drop : cs.length (g * cs.simple i) + 1 = cs.length g := cs.isRightDescent_iff.mp hi
    have hdep_lt : cs.rootDepth β' < cs.rootDepth β := by omega
    have hform_pos : 0 < M.geometricForm (Finsupp.single i 1) β := by
      rcases lt_trichotomy (M.geometricForm (Finsupp.single i 1) β) 0 with hlt | h0 | hgt
      · have hinc := cs.rootDepth_simple_action_of_neg hβ_pos hβ_ne hlt
        change cs.rootDepth β' = cs.rootDepth β + 1 at hinc
        omega
      · have heq := cs.rootDepth_simple_action_of_zero h0
        change cs.rootDepth β' = cs.rootDepth β at heq
        omega
      · exact hgt
    have hcone : β ∈ cs.rootCone {β', Finsupp.single i 1} := by
      refine cs.mem_rootCone_pair_iff.mpr
        ⟨hβ_pos, 1, ⟨2 * M.geometricForm (Finsupp.single i 1) β, by linarith⟩, ?_⟩
      have hrefl : β' = β - (2 * M.geometricForm (Finsupp.single i 1) β) • Finsupp.single i 1 := by
        dsimp [β']; rw [cs.geometricRepresentation_simple, M.geometricReflection_apply]
      rw [hrefl]
      change (1 : ℝ) • _ + (2 * M.geometricForm (Finsupp.single i 1) β) • _ = β
      module
    rcases hA.coclosed hβ'_pos (cs.single_mem_posGeometricRoots i) hβA hcone with h1 | h2
    · have := hmin β' h1; omega
    · have := hmin (Finsupp.single i 1) h2; rw [cs.rootDepth_single] at this; omega

private lemma isBiclosed_image_simple_sdiff {A : Set (B →₀ ℝ)}
    (hA : cs.IsBiclosed A) {i : B} (hi : Finsupp.single i 1 ∈ A) :
    cs.IsBiclosed (cs.geometricRepresentation (cs.simple i) '' (A \ {Finsupp.single i 1})) := by
  set αᵢ : B →₀ ℝ := Finsupp.single i 1
  set ρ := cs.geometricRepresentation (cs.simple i)
  set A' : Set (B →₀ ℝ) := ρ '' (A \ {αᵢ})
  have hρ_inv : ∀ x : B →₀ ℝ, ρ (ρ x) = x := fun x ↦ by
    dsimp [ρ]
    rw [← mul_apply_eq_comp, ← map_mul, cs.simple_mul_simple_self, map_one, one_apply_eq_self]
  have hρ_α : ρ αᵢ = -αᵢ := by
    dsimp [ρ, αᵢ]
    rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self]
  have hα_pos : (0 : B →₀ ℝ) < αᵢ :=
    (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2
  have hmaps_pos : ∀ {x : B →₀ ℝ}, x ∈ cs.posGeometricRoots → x ≠ αᵢ →
      ρ x ∈ cs.posGeometricRoots ∧ ρ x ≠ αᵢ := fun hx hne ↦ by
    have hmaps := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hx, hne⟩
    simpa [ρ, cs.geometricRepresentation_simple] using hmaps
  have h_case_simple : ∀ {v' γ : B →₀ ℝ}, v' ∈ cs.posGeometricRoots → v' ≠ αᵢ →
      γ ∈ A → ∀ a b : ℝ≥0, (a : ℝ) • αᵢ + (b : ℝ) • v' = ρ γ → v' ∈ A' := by
    intro v' γ hv'_pos hv'_ne hγA a b hab
    have hγ_pos : (0 : B →₀ ℝ) < γ :=
      (cs.mem_posGeometricRoots.mp (hA.subset_posGeometricRoots hγA)).2
    have h := congrArg ρ hab
    rw [map_add, map_smul, map_smul, hρ_α, hρ_inv] at h
    have hbv : (b : ℝ) • ρ v' = γ + (a : ℝ) • αᵢ := by
      calc (b : ℝ) • ρ v' = (-(a : ℝ) • αᵢ + (b : ℝ) • ρ v') + (a : ℝ) • αᵢ := by module
        _ = γ + (a : ℝ) • αᵢ := by rw [← h]; module
    have hb_pos : 0 < (b : ℝ) := by
      by_contra! hle
      have hb0 : (b : ℝ) = 0 := le_antisymm hle b.2
      rw [hb0, zero_smul] at hbv
      have hpos_rhs : 0 < γ + (a : ℝ) • αᵢ :=
        add_pos_of_pos_of_nonneg hγ_pos (smul_nonneg a.2 hα_pos.le)
      rw [← hbv] at hpos_rhs
      exact lt_irrefl (0 : B →₀ ℝ) hpos_rhs
    obtain ⟨hrv'_pos, hrv'_ne⟩ := hmaps_pos hv'_pos hv'_ne
    have hrv'_cone : ρ v' ∈ cs.rootCone {γ, αᵢ} := by
      refine cs.mem_rootCone_pair_iff.mpr ⟨hrv'_pos, b⁻¹, a / b, ?_⟩
      have hsm : (b : ℝ)⁻¹ • (γ + (a : ℝ) • αᵢ) = ρ v' := by
        rw [← hbv, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
      calc ((b⁻¹ : ℝ≥0) : ℝ) • γ + ((a / b : ℝ≥0) : ℝ) • αᵢ
          = (b : ℝ)⁻¹ • (γ + (a : ℝ) • αᵢ) := by
            push_cast; rw [smul_add, smul_smul, div_eq_inv_mul]
        _ = ρ v' := hsm
    exact ⟨ρ v', ⟨hA.closed hγA hi hrv'_cone, hrv'_ne⟩, hρ_inv v'⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, ⟨huA, hune⟩, rfl⟩
    exact (hmaps_pos (hA.subset_posGeometricRoots huA) hune).1
  · rintro _ ⟨u, ⟨huA, hune⟩, rfl⟩ _ ⟨v, ⟨hvA, hvne⟩, rfl⟩ γ' hcone'
    obtain ⟨hγ'_pos, a, b, hab⟩ := cs.mem_rootCone_pair_iff.mp hcone'
    have hu_pos := (cs.mem_posGeometricRoots.mp (hA.subset_posGeometricRoots huA)).2
    have hv_pos := (cs.mem_posGeometricRoots.mp (hA.subset_posGeometricRoots hvA)).2
    have hγ'_ne : γ' ≠ αᵢ := by
      rintro rfl
      have h := congrArg ρ hab
      rw [map_add, map_smul, map_smul, hρ_inv, hρ_inv, hρ_α] at h
      have hnn : 0 ≤ (a : ℝ) • u + (b : ℝ) • v :=
        add_nonneg (smul_nonneg a.2 hu_pos.le) (smul_nonneg b.2 hv_pos.le)
      rw [h] at hnn
      exact (neg_lt_zero.mpr hα_pos).not_ge hnn
    obtain ⟨hγ_pos, hγ_ne⟩ := hmaps_pos hγ'_pos hγ'_ne
    have hcone : ρ γ' ∈ cs.rootCone {u, v} := by
      refine cs.mem_rootCone_pair_iff.mpr ⟨hγ_pos, a, b, ?_⟩
      have h := congrArg ρ hab
      rwa [map_add, map_smul, map_smul, hρ_inv, hρ_inv] at h
    exact ⟨ρ γ', ⟨hA.closed huA hvA hcone, hγ_ne⟩, hρ_inv γ'⟩
  · intro u' hu' v' hv' γ' hγ' hcone'
    obtain ⟨γ, ⟨hγA, -⟩, rfl⟩ := hγ'
    obtain ⟨_, a, b, hab⟩ := cs.mem_rootCone_pair_iff.mp hcone'
    by_cases hu'_eq : u' = αᵢ <;> by_cases hv'_eq : v' = αᵢ
    · exfalso
      have hγ_pos : (0 : B →₀ ℝ) < γ :=
        (cs.mem_posGeometricRoots.mp (hA.subset_posGeometricRoots hγA)).2
      have h := congrArg ρ hab
      rw [hu'_eq, hv'_eq, map_add, map_smul, map_smul, hρ_α, hρ_inv] at h
      have hle : γ ≤ 0 := by
        rw [← h]
        exact add_nonpos (smul_nonpos_of_nonneg_of_nonpos a.2 (neg_nonpos.mpr hα_pos.le))
          (smul_nonpos_of_nonneg_of_nonpos b.2 (neg_nonpos.mpr hα_pos.le))
      exact not_le_of_gt hγ_pos hle
    · exact Or.inr (h_case_simple hv' hv'_eq hγA a b (hu'_eq ▸ hab))
    · rw [hv'_eq, add_comm] at hab
      exact Or.inl (h_case_simple hu' hu'_eq hγA b a hab)
    · obtain ⟨hu_pos, hu_ne⟩ := hmaps_pos hu' hu'_eq
      obtain ⟨hv_pos, hv_ne⟩ := hmaps_pos hv' hv'_eq
      have hcone : γ ∈ cs.rootCone {ρ u', ρ v'} := by
        refine cs.mem_rootCone_pair_iff.mpr ⟨hA.subset_posGeometricRoots hγA, a, b, ?_⟩
        have h := congrArg ρ hab
        rwa [map_add, map_smul, map_smul, hρ_inv] at h
      rcases hA.coclosed hu_pos hv_pos hγA hcone with huA | hvA
      · exact Or.inl ⟨ρ u', ⟨huA, hu_ne⟩, hρ_inv u'⟩
      · exact Or.inr ⟨ρ v', ⟨hvA, hv_ne⟩, hρ_inv v'⟩

/-- Every finite biclosed set of positive geometric roots is the root inversion set of some element
`w : W`. -/
theorem exists_rootInversions_eq_of_isBiclosed {A : Set (B →₀ ℝ)} (hA : cs.IsBiclosed A)
    (hfin : A.Finite) : ∃ w : W, A = cs.rootInversions w := by
  induction hn : A.ncard using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨1, by rw [(Set.ncard_eq_zero hfin).mp hn, cs.rootInversions_one]⟩
    · have hne : A.Nonempty := (Set.ncard_pos hfin).mp (hn ▸ hpos)
      obtain ⟨i, hiA⟩ := cs.exists_single_mem_of_isBiclosed_nonempty hA hne
      set αᵢ : B →₀ ℝ := Finsupp.single i 1
      set ρ := cs.geometricRepresentation (cs.simple i)
      set A' : Set (B →₀ ℝ) := ρ '' (A \ {αᵢ})
      have hρ_inv : ∀ x : B →₀ ℝ, ρ (ρ x) = x := fun x ↦ by
        dsimp [ρ]
        rw [← mul_apply_eq_comp, ← map_mul, cs.simple_mul_simple_self, map_one, one_apply_eq_self]
      have hρ_inj : Function.Injective ρ := fun x y h ↦ by rw [← hρ_inv x, h, hρ_inv y]
      have hfin' : A'.Finite := hfin.sdiff.image ρ
      have hcard_lt : A'.ncard < n := by
        rw [Set.ncard_image_of_injective _ hρ_inj, Set.ncard_sdiff_singleton_of_mem hiA, hn]
        omega
      have hA' : cs.IsBiclosed A' := cs.isBiclosed_image_simple_sdiff hA hiA
      obtain ⟨v, hv⟩ := ih A'.ncard hcard_lt hA' hfin' rfl
      have hα_notMem : αᵢ ∉ A' := by
        rintro ⟨u, ⟨huA, hune⟩, hu_eq⟩
        have hmaps := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo
          ⟨hA.subset_posGeometricRoots huA, hune⟩
        have hne' : ρ u ≠ αᵢ := by simpa [ρ, cs.geometricRepresentation_simple] using hmaps.2
        exact hne' hu_eq
      have hnotL : ¬ cs.IsLeftDescent v i := fun hiL ↦ hα_notMem <| by
        rw [hv]
        exact (cs.mem_leftDescentRoots_iff_mem_rootInversions.mp ⟨i, hiL, rfl⟩).1
      have hlen_add : cs.length (cs.simple i * v) = cs.length (cs.simple i) + cs.length v := by
        rw [cs.length_simple, cs.not_isLeftDescent_iff.mp hnotL, add_comm]
      refine ⟨cs.simple i * v, ?_⟩
      rw [(cs.rootInversions_mul_of_length_add hlen_add).1, cs.rootInversions_simple, ← hv]
      have himg : ρ '' A' = A \ {αᵢ} := by
        ext x
        refine ⟨?_, fun hx ↦ ⟨ρ x, ⟨x, hx, rfl⟩, hρ_inv x⟩⟩
        rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        rwa [hρ_inv]
      rw [show cs.geometricRepresentation (cs.simple i) '' A' = ρ '' A' from rfl, himg]
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
      exact ⟨fun hx ↦ by by_cases hxα : x = αᵢ <;> simp [αᵢ, hx, hxα],
        fun h ↦ h.elim (fun heq ↦ heq ▸ hiA) And.left⟩

/-- Every finite biclosed set of positive geometric roots is the root inversion set of a unique
element `w : W`. -/
theorem existsUnique_rootInversions_eq_of_isBiclosed {A : Set (B →₀ ℝ)} (hA : cs.IsBiclosed A)
    (hfin : A.Finite) : ∃! w : W, A = cs.rootInversions w := by
  obtain ⟨w, hw⟩ := cs.exists_rootInversions_eq_of_isBiclosed hA hfin
  exact ⟨w, hw, fun w' hw' ↦ cs.rootInversions_injective (hw'.symm.trans hw)⟩

/-- A subset `A : Set (B →₀ ℝ)` is both biclosed and finite if and only if `A = cs.rootInversions w`
for some `w : W`. -/
theorem isBiclosed_and_finite_iff_exists_rootInversions {A : Set (B →₀ ℝ)} :
    (cs.IsBiclosed A ∧ A.Finite) ↔ ∃ w : W, A = cs.rootInversions w :=
  ⟨fun ⟨hA, hfin⟩ ↦ cs.exists_rootInversions_eq_of_isBiclosed hA hfin,
    fun ⟨w, hw⟩ ↦ hw ▸ ⟨cs.isBiclosed_rootInversions w, cs.finite_rootInversions w⟩⟩

end FiniteBiclosed

/-! ### Non-vacuity and sharpness witnesses -/

section NonVacuity

/-- Non-vacuity witness on `A₂ = S₃` (`TauCeti.permCoxeterSystem 3`): there exist subsets
`A₁, A₂ ⊆ cs.posGeometricRoots` such that `A₁` is nonempty, strictly contained in
`cs.posGeometricRoots`, and biclosed (`A₁ = {α₀}`), while `A₂ = {α₀ + α₁}` is nonempty and not
biclosed because `α₀ + α₁ ∈ cs.rootCone {α₀, α₁}` yet neither `α₀` nor `α₁` lies in `A₂`. -/
theorem exists_isBiclosed_and_not_isBiclosed_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ A₁ A₂ : Set (Fin 2 →₀ ℝ),
      A₁ ⊆ cs.posGeometricRoots ∧
      A₁.Nonempty ∧
      A₁ ⊂ cs.posGeometricRoots ∧
      cs.IsBiclosed A₁ ∧
      A₂ ⊆ cs.posGeometricRoots ∧
      A₂.Nonempty ∧
      ¬ cs.IsBiclosed A₂ := by
  let cs := TauCeti.permCoxeterSystem 3
  let i0 : Fin (3 - 1) := 0
  let i1 : Fin (3 - 1) := 1
  let α₀ : Fin 2 →₀ ℝ := Finsupp.single i0 1
  let α₁ : Fin 2 →₀ ℝ := Finsupp.single i1 1
  let A₁ : Set (Fin 2 →₀ ℝ) := cs.rootInversions (cs.simple i0)
  let A₂ : Set (Fin 2 →₀ ℝ) := {α₀ + α₁}
  have hA₁_sub : A₁ ⊆ cs.posGeometricRoots := cs.rootInversions_subset_posGeometricRoots _
  have hA₁_eq : A₁ = {α₀} := cs.rootInversions_simple i0
  have hA₁_ne : A₁.Nonempty := ⟨α₀, hA₁_eq ▸ Set.mem_singleton α₀⟩
  have h01 : α₁ ≠ α₀ := fun h ↦ by
    have := DFunLike.congr_fun h i1
    simp [α₀, α₁, i0, i1] at this
  have hA₁_ssub : A₁ ⊂ cs.posGeometricRoots := by
    refine ⟨hA₁_sub, fun hsub ↦ ?_⟩
    have hmem : α₁ ∈ A₁ := hsub (cs.single_mem_posGeometricRoots i1)
    rw [hA₁_eq, Set.mem_singleton_iff] at hmem
    exact h01 hmem
  have hcos : Real.cos (Real.pi / (CoxeterMatrix.A (3 - 1) i0 i1 : ℝ)) = 1 / 2 := by
    rw [show CoxeterMatrix.A (3 - 1) i0 i1 = 3 by decide, Nat.cast_ofNat, Real.cos_pi_div_three]
  have hsum_eq : cs.geometricRepresentation (cs.simple i0) α₁ = α₀ + α₁ := by
    rw [cs.geometricRepresentation_simple]
    have hpair := (CoxeterMatrix.A (3 - 1)).geometricReflection_apply_pair i0 i1 0 1
    simp only [zero_smul, zero_add, one_smul, sub_zero, hcos] at hpair
    norm_num at hpair
    simpa [α₀, α₁, one_smul] using hpair
  have hsum_pos : α₀ + α₁ ∈ cs.posGeometricRoots := by
    rw [← hsum_eq, cs.geometricRepresentation_simple]
    exact ((cs.bijOn_simple_posGeometricRoots_sdiff i0).mapsTo
      ⟨cs.single_mem_posGeometricRoots i1, h01⟩).1
  have hA₂_not : ¬ cs.IsBiclosed A₂ := by
    intro hbic
    have hcone : α₀ + α₁ ∈ cs.rootCone {α₀, α₁} := by
      refine cs.mem_rootCone.mpr ⟨hsum_pos, Submodule.add_mem _ ?_ ?_⟩
      · exact Submodule.subset_span (Set.mem_insert α₀ {α₁})
      · exact Submodule.subset_span (Set.mem_insert_of_mem α₀ (Set.mem_singleton α₁))
    rcases hbic.coclosed (cs.single_mem_posGeometricRoots i0) (cs.single_mem_posGeometricRoots i1)
        (Set.mem_singleton _) hcone with h0 | h1
    · rw [Set.mem_singleton_iff] at h0
      have := DFunLike.congr_fun h0 i1
      simp [α₀, α₁, i0, i1] at this
    · rw [Set.mem_singleton_iff] at h1
      have := DFunLike.congr_fun h1 i0
      simp [α₀, α₁, i0, i1] at this
  exact ⟨A₁, A₂, hA₁_sub, hA₁_ne, hA₁_ssub, cs.isBiclosed_rootInversions (cs.simple i0),
    Set.singleton_subset_iff.mpr hsum_pos, Set.singleton_nonempty _, hA₂_not⟩

/-- Sharpness witness on `I₂(∞)` (`CoxeterMatrix.infiniteDihedral`): `cs.posGeometricRoots` is an
infinite biclosed set that is not equal to `cs.rootInversions w` for any `w`. -/
theorem isBiclosed_posGeometricRoots_infiniteDihedral :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    cs.IsBiclosed cs.posGeometricRoots ∧
      ¬ cs.posGeometricRoots.Finite ∧
      ∀ w : CoxeterMatrix.infiniteDihedral.Group, cs.posGeometricRoots ≠ cs.rootInversions w := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have hinf : ¬ cs.posGeometricRoots.Finite :=
    cs.posGeometricRoots_finite_iff_finite.not.mpr CoxeterMatrix.not_finite_infiniteDihedral_group
  exact ⟨cs.isBiclosed_posGeometricRoots, hinf,
    fun w hw ↦ hinf (hw ▸ cs.finite_rootInversions w)⟩

end NonVacuity

end CoxeterSystem
