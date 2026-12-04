/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Coxeter.GarsideShadow
public import PaperLib.GroupTheory.Coxeter.MaxDihedralInversions
public import PaperLib.GroupTheory.Coxeter.SmallRootBipodality
public import PaperLib.GroupTheory.Coxeter.SmallRootFiniteness

import PaperLib.GroupTheory.Coxeter.InfiniteDihedral

/-!
# Short Inversion Digraphs, Low Elements, and Garside Projections

For an arbitrary Coxeter system `cs : CoxeterSystem M W` on a group `W` with simple reflections
indexed by `B` (with no finiteness assumption on `B` or `W` except in explicit finite-rank
corollaries under `[Finite B]`), this module develops the Dyer–Hohlweg theory of short inversion
digraphs, the right-descent characterization and Garside shadow structure of `m`-low elements, and
`m`-small inversion invariance under the Garside projection:

1. **Short inversion digraph and poset** (`CoxeterSystem.ShortInvEdge`,
   `CoxeterSystem.ShortInvLE`): directed edges between distinct short inversions
   `α, β ∈ cs.shortInversions w` with
   `α ∈ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β)` and
   `β ∉ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β)`, strict root-depth monotonicity,
   antisymmetry, opposite-digraph duality, incoming edges, and chains between left and right
   descent roots.
2. **Dominance-depth monotonicity and right-descent characterization of `m`-low elements**:
   monotonicity of `cs.domDepth` along `cs.ShortInvEdge w` and `cs.ShortInvLE w`, yielding
   `w ∈ cs.lowElems m ↔ cs.rightDescentRoots w ⊆ cs.smallRoots m`.
3. **Dyer's Garside shadow theorem and Garside projection invariance**: left-descent stripping,
   suffix closure, and bounded right-weak join closure (`isGarsideShadow_lowElems`), unique
   `m`-low representatives (`existsUnique_mem_lowElems_smallRootInversions_eq`), invariance of
   `m`-small inversions under Garside projection (`smallRootInversions_garsideProjection`), and
   Brink–Howlett regularity and `ℕ`-rationality of `cs.reducedWordSeries` when `[Finite B]`.
4. **Infinite dihedral witness**: verified on `CoxeterMatrix.infiniteDihedral` (`I₂(∞)`) for
   `s₀ * s₁ ∉ cs.lowElems 0` (`shortInversionGraph_infiniteDihedral_witness`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `CoxeterSystem.ShortInvEdge`: directed edge relation of the short inversion digraph of `w : W`.
* `CoxeterSystem.ShortInvLE`: reflexive-transitive closure of `cs.ShortInvEdge w`.

## Main results

* `CoxeterSystem.shortInvEdge_def`, `CoxeterSystem.shortInvEdge_iff`,
  `CoxeterSystem.shortInvLE_def`, `CoxeterSystem.shortInvLE_refl`,
  `CoxeterSystem.shortInvLE_trans`, `CoxeterSystem.shortInvLE_of_shortInvEdge`,
  `CoxeterSystem.rootDepth_lt_of_shortInvEdge`, `CoxeterSystem.rootDepth_le_of_shortInvLE`,
  `CoxeterSystem.shortInvLE_antisymm`, `CoxeterSystem.shortInvEdge_inv_iff`,
  `CoxeterSystem.shortInvLE_inv_iff`, `CoxeterSystem.mem_leftDescentRoots_or_exists_shortInvEdge`,
  `CoxeterSystem.exists_leftDescentRoots_rightDescentRoots_shortInvLE`.
* `CoxeterSystem.domDepth_le_of_shortInvEdge`, `CoxeterSystem.domDepth_le_of_shortInvLE`,
  `CoxeterSystem.mem_lowElems_iff_rightDescentRoots_subset`.
* `CoxeterSystem.simple_mul_mem_lowElems_of_isLeftDescent`,
  `CoxeterSystem.rightWeakBddSup_mem_lowElems`, `CoxeterSystem.isGarsideShadow_lowElems`,
  `CoxeterSystem.mem_lowElems_of_leftWeakLE`,
  `CoxeterSystem.rightWeakLE_of_mem_lowElems_of_smallRootInversions_eq`,
  `CoxeterSystem.existsUnique_mem_lowElems_smallRootInversions_eq`,
  `CoxeterSystem.smallRootInversions_garsideProjection`,
  `CoxeterSystem.garsideProjection_lowElems_eq_iff`,
  `CoxeterSystem.isGarsideShadow_and_finite_lowElems`,
  `CoxeterSystem.isRegular_isReduced_of_finite`,
  `CoxeterSystem.isSemiringRational_reducedWordSeries_of_finite`,
  `CoxeterSystem.shortInversionGraph_infiniteDihedral_witness`.

## References

* B. Brink and R. B. Howlett (1993), *A finiteness property and an automatic structure for Coxeter
  groups*.
* M. J. Dyer and C. Hohlweg (2016), *Small roots, low elements, and the weak order in Coxeter
  groups*.
* C. Hohlweg, P. Nadeau, and N. Williams (2016), *Automata, reduced words and Garside shadows in
  Coxeter groups*.
-/

public section

open scoped NNReal

namespace CoxeterSystem

/-! ### Internal geometric and parabolic helpers -/

section ShortInversionDigraphAndLowElements

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma not_collinear_of_posGeometricRoots_ne {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) (hne : α ≠ β) :
    ¬ ∃ c : ℝ, β = c • α := by
  rintro ⟨c, rfl⟩
  have hαm := cs.mem_posGeometricRoots.mp hα
  have hβm := cs.mem_posGeometricRoots.mp hβ
  have h1 := cs.geometricForm_self_of_mem_geometricRoots hαm.1
  have h2 := cs.geometricForm_self_of_mem_geometricRoots hβm.1
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, h1, mul_one] at h2
  rcases mul_self_eq_one_iff.mp h2 with rfl | rfl
  · exact hne (one_smul ℝ α).symm
  · rw [neg_one_smul] at hβm
    exact lt_asymm hαm.2 (neg_pos.mp hβm.2)

private lemma isMaxDihedral_of_pos_ne {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) (hne : α ≠ β) :
    cs.IsMaxDihedralReflectionSubgroup (cs.maxDihedralSubgroup α β) :=
  cs.isMaxDihedralReflectionSubgroup_maxDihedralSubgroup
    (cs.mem_posGeometricRoots.mp hα).1 (cs.mem_posGeometricRoots.mp hβ).1
    (cs.not_collinear_of_posGeometricRoots_ne hα hβ hne)

private lemma single_mem_rootInversions_iff_isLeftDescent {w : W} {i : B} :
    Finsupp.single i (1 : ℝ) ∈ cs.rootInversions w ↔ cs.IsLeftDescent w i := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (cs.mem_leftDescentRoots_iff_mem_rootInversions.mp
      (cs.mem_leftDescentRoots.mpr ⟨i, h, rfl⟩)).1⟩
  obtain ⟨j, hj, heq⟩ := cs.mem_leftDescentRoots.mp
    (cs.mem_leftDescentRoots_iff_mem_rootInversions.mpr ⟨h, i, rfl⟩)
  exact (by_contra fun hne ↦
    (Finsupp.single_left_inj (one_ne_zero : (1 : ℝ) ≠ 0)).ne.mpr hne heq.symm : j = i) ▸ hj

private lemma geometricRepresentation_inv_mem_pos_of_notMem {w : W} {α : B →₀ ℝ}
    (hαpos : α ∈ cs.posGeometricRoots) (hnot : α ∉ cs.rootInversions w) :
    cs.geometricRepresentation w⁻¹ α ∈ cs.posGeometricRoots := by
  have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
    (cs.mem_posGeometricRoots.mp hαpos).1
  exact cs.mem_posGeometricRoots.mpr
    ⟨hroot, (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦
      hnot (cs.mem_rootInversions.mpr ⟨hαpos, cs.mem_negGeometricRoots.mpr ⟨hroot, hneg⟩⟩)⟩

private lemma geometricRepresentation_notMem_rootInversions_of_pos {w : W} {β : B →₀ ℝ}
    (hβpos : β ∈ cs.posGeometricRoots) :
    cs.geometricRepresentation w β ∉ cs.rootInversions w := fun hmem ↦ by
  have hneg := (cs.mem_rootInversions.mp hmem).2; rw [Representation.inv_self_apply] at hneg
  exact lt_asymm (cs.mem_posGeometricRoots.mp hβpos).2 (cs.mem_negGeometricRoots.mp hneg).2

private lemma bruhatLT_of_bruhatStep {u v : W} (h : cs.BruhatStep u v) : cs.BruhatLT u v :=
  cs.bruhatLT_iff.mpr ⟨h.bruhatLE, fun heq ↦ h.length_lt.ne (congrArg cs.length heq)⟩

private lemma exists_other_canonicalSimpleRoot {H : Subgroup W}
    (hH : cs.IsDihedralReflectionSubgroup H) {α : B →₀ ℝ} (hα : α ∈ cs.canonicalSimpleRoots H) :
    ∃ α' : B →₀ ℝ, α ≠ α' ∧ cs.canonicalSimpleRoots H = {α, α'} := by
  obtain ⟨t₁, t₂, htne, hcan⟩ := Set.ncard_eq_two.mp hH.2
  let δ₁ := cs.reflectionOfPosRoot.symm
    ⟨t₁, (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1⟩
  let δ₂ := cs.reflectionOfPosRoot.symm
    ⟨t₂, (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1⟩
  have hδ₁ : (cs.reflectionOfPosRoot δ₁).1 = t₁ := by simp [δ₁]
  have hδ₂ : (cs.reflectionOfPosRoot δ₂).1 = t₂ := by simp [δ₂]
  have hδne : δ₁.1 ≠ δ₂.1 := fun h ↦ htne (by rw [← hδ₁, ← hδ₂, Subtype.ext h])
  have hΔ : cs.canonicalSimpleRoots H = {δ₁.1, δ₂.1} := by
    ext γ
    simp only [cs.mem_canonicalSimpleRoots, hcan, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hinj := cs.reflectionOfPosRoot.injective
    exact ⟨fun ⟨_, hγc⟩ ↦ hγc.imp
      (fun h ↦ congrArg Subtype.val (hinj (Subtype.ext (h.trans hδ₁.symm))))
      (fun h ↦ congrArg Subtype.val (hinj (Subtype.ext (h.trans hδ₂.symm)))),
      fun h ↦ h.elim (fun h ↦ h ▸ ⟨δ₁.2, Or.inl hδ₁⟩) (fun h ↦ h ▸ ⟨δ₂.2, Or.inr hδ₂⟩)⟩
  rcases (show α ∈ ({δ₁.1, δ₂.1} : Set (B →₀ ℝ)) from hΔ ▸ hα) with h1 | h2
  exacts [⟨δ₂.1, h1 ▸ hδne, h1 ▸ hΔ⟩, ⟨δ₁.1, h2 ▸ hδne.symm, by rw [hΔ, h2, Set.pair_comm]⟩]

private lemma exists_canonicalSimpleRoot_mem_rootInversions_of_inter {H : Subgroup W}
    (hH : cs.IsMaxDihedralReflectionSubgroup H) {w : W} {β : B →₀ ℝ}
    (hβw : β ∈ cs.rootInversions w) (hβH : β ∈ cs.posSubRoots H) :
    ∃ α₀ ∈ cs.canonicalSimpleRoots H, ∃ γ ∈ cs.posSubRoots H,
      cs.rootInversions w ∩ cs.posSubRoots H = cs.rootCone {α₀, γ} := by
  obtain ⟨⟨u, v⟩, huv, -⟩ := cs.existsUnique_mul_mem_minRightCosetReps hH.1.1 w
  have hinter : cs.rootInversions w ∩ cs.posSubRoots H =
      cs.rootInversions u.1 ∩ cs.posSubRoots H :=
    huv ▸ cs.rootInversions_mul_inter_posSubRoots u.2 v.2
  have hu_ne : u ≠ 1 := fun hu1 ↦ by
    have hm : β ∈ cs.rootInversions (1 : W) ∩ cs.posSubRoots H :=
      (show u.1 = 1 from congrArg Subtype.val hu1) ▸ hinter ▸ ⟨hβw, hβH⟩
    simp at hm
  obtain ⟨α₀, hα₀Δ, γ, hγH, hcone⟩ :=
    cs.exists_rootInversions_inter_posSubRoots_eq_rootCone hH hu_ne
  exact ⟨α₀, hα₀Δ, γ, hγH, hinter.trans hcone⟩

private lemma reflectionOfPosRoot_geometricRepresentation_of_pos
    (w : W) (β : cs.posGeometricRoots)
    (hpos : cs.geometricRepresentation w β.1 ∈ cs.posGeometricRoots) :
    (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation w β.1, hpos⟩).1 =
      w * (cs.reflectionOfPosRoot β).1 * w⁻¹ := by
  obtain ⟨u, i, hui⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp β.2).1
  have horb : cs.geometricRepresentation (w * u) (Finsupp.single i 1) =
      cs.geometricRepresentation w β.1 := by rw [map_mul, mul_apply_eq_comp, hui]
  rw [cs.reflectionOfPosRoot_coe_of_eq horb, cs.reflectionOfPosRoot_coe_of_eq hui]; group

private lemma mem_minRightCosetReps_parabolic_iff {J : Set B} {v : W} :
    v ∈ cs.minRightCosetReps (cs.parabolic J) ↔ ∀ i ∈ J, ¬ cs.IsLeftDescent v i := by
  rw [cs.mem_minRightCosetReps_iff_forall_canonicalGenerators
      (cs.isReflectionSubgroup_parabolic J),
    cs.canonicalGenerators_parabolic]
  refine ⟨fun h i hiJ hd ↦ ?_, ?_⟩
  · have hlt := cs.isLeftDescent_iff.mp hd
    have hge := h (cs.simple i) ⟨i, hiJ, rfl⟩
    omega
  · rintro h _ ⟨i, hiJ, rfl⟩
    have hgt := cs.not_isLeftDescent_iff.mp (h i hiJ)
    omega

private lemma mem_canonicalSimpleRoots_or_of_mem_shortInversions {w : W} {α β : B →₀ ℝ}
    (hα : α ∈ cs.shortInversions w) (hβ : β ∈ cs.shortInversions w) (hne : α ≠ β) :
    α ∈ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β) ∨
      β ∈ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β) := by
  set H := cs.maxDihedralSubgroup α β
  have hαinv := cs.shortInversions_subset_rootInversions w hα
  have hβinv := cs.shortInversions_subset_rootInversions w hβ
  have hαpos := cs.rootInversions_subset_posGeometricRoots w hαinv
  have hβpos := cs.rootInversions_subset_posGeometricRoots w hβinv
  have hHmax := cs.isMaxDihedral_of_pos_ne hαpos hβpos hne
  have hαH : α ∈ cs.posSubRoots H :=
    (cs.posSubRoots_maxDihedralSubgroup α β).symm ▸ ⟨hαpos, Submodule.subset_span (by simp)⟩
  have hβH : β ∈ cs.posSubRoots H :=
    (cs.posSubRoots_maxDihedralSubgroup α β).symm ▸ ⟨hβpos, Submodule.subset_span (by simp)⟩
  obtain ⟨α₀, hα₀Δ, γ, hγH, hcone⟩ :=
    cs.exists_canonicalSimpleRoot_mem_rootInversions_of_inter hHmax hαinv hαH
  have hsub : ({α₀, γ} : Set (B →₀ ℝ)) ⊆ cs.rootInversions w :=
    (cs.subset_rootCone (Set.pair_subset
      (cs.canonicalSimpleRoots_subset_posGeometricRoots H hα₀Δ) hγH.1)).trans
      (hcone ▸ Set.inter_subset_left)
  have hmem : ∀ {x}, x ∈ cs.shortInversions w → x ∈ cs.posSubRoots H →
      x ∈ ({α₀, γ} : Set (B →₀ ℝ)) := fun {x} hx hxH ↦ by_contra fun hnot ↦
    cs.notMem_rootCone_sdiff_of_mem_shortInversions hx (cs.rootCone_mono
      (show ({α₀, γ} : Set (B →₀ ℝ)) ⊆ cs.rootInversions w \ {x} from
        fun y hy ↦ ⟨hsub hy, fun hyx ↦ hnot (hyx ▸ hy)⟩)
      (hcone ▸ (⟨cs.shortInversions_subset_rootInversions w hx, hxH⟩ :
        x ∈ cs.rootInversions w ∩ cs.posSubRoots H)))
  rcases hmem hα hαH with rfl | hαγ
  · exact Or.inl hα₀Δ
  · rcases hmem hβ hβH with rfl | hβγ
    · exact Or.inr hα₀Δ
    · exact absurd ((Set.mem_singleton_iff.mp hαγ).trans (Set.mem_singleton_iff.mp hβγ).symm) hne

private lemma notMem_rootInversions_of_canonicalSimpleRoots_eq_pair {w : W} {α β α' : B →₀ ℝ}
    (hα : α ∈ cs.shortInversions w) (hβ : β ∈ cs.shortInversions w) (hne : α ≠ β)
    (hΔ : cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β) = {α, α'}) (hβα' : β ≠ α') :
    α' ∉ cs.rootInversions w := fun hα'inv ↦ by
  set H := cs.maxDihedralSubgroup α β
  have hαinv := cs.shortInversions_subset_rootInversions w hα
  have hαpos := cs.rootInversions_subset_posGeometricRoots w hαinv
  have hβpos := cs.rootInversions_subset_posGeometricRoots w
    (cs.shortInversions_subset_rootInversions w hβ)
  have hβH : β ∈ cs.posSubRoots H :=
    (cs.posSubRoots_maxDihedralSubgroup α β).symm ▸ ⟨hβpos, Submodule.subset_span (by simp)⟩
  have hspan := hΔ ▸ cs.posSubRoots_subset_nnrealSpan_canonicalSimpleRoots
    (cs.isMaxDihedral_of_pos_ne hαpos hβpos hne).1 hβH
  exact cs.notMem_rootCone_sdiff_of_mem_shortInversions hβ (cs.rootCone_mono
    (show ({α, α'} : Set (B →₀ ℝ)) ⊆ cs.rootInversions w \ {β} from
      Set.pair_subset ⟨hαinv, hne⟩ ⟨hα'inv, hβα'.symm⟩)
    (cs.mem_rootCone.mpr ⟨hβpos, hspan⟩))

/-! ### Short inversion digraph and poset -/

/-- The directed edge relation of the Dyer–Hohlweg short inversion digraph of `w : W`: `α` and `β`
are distinct short inversions of `w` such that `α` is a canonical simple root of
`cs.maxDihedralSubgroup α β` and `β` is not. -/
def ShortInvEdge (w : W) (α β : B →₀ ℝ) : Prop :=
  α ∈ cs.shortInversions w ∧ β ∈ cs.shortInversions w ∧ α ≠ β ∧
    α ∈ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β) ∧
    β ∉ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β)

theorem shortInvEdge_def (w : W) (α β : B →₀ ℝ) :
    cs.ShortInvEdge w α β =
      (α ∈ cs.shortInversions w ∧ β ∈ cs.shortInversions w ∧ α ≠ β ∧
        α ∈ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β) ∧
        β ∉ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β)) := by
  unfold ShortInvEdge
  rfl

@[simp, grind =]
theorem shortInvEdge_iff {w : W} {α β : B →₀ ℝ} :
    cs.ShortInvEdge w α β ↔
      α ∈ cs.shortInversions w ∧ β ∈ cs.shortInversions w ∧ α ≠ β ∧
        α ∈ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β) ∧
        β ∉ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β) :=
  (cs.shortInvEdge_def w α β).to_iff

private lemma shortInvEdge_of_notMem {w : W} {α β : B →₀ ℝ}
    (hα : α ∈ cs.shortInversions w) (hβ : β ∈ cs.shortInversions w) (hne : α ≠ β)
    (hβnot : β ∉ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α β)) :
    cs.ShortInvEdge w α β :=
  cs.shortInvEdge_iff.mpr ⟨hα, hβ, hne,
    (cs.mem_canonicalSimpleRoots_or_of_mem_shortInversions hα hβ hne).resolve_right hβnot, hβnot⟩

/-- The short inversion poset relation on `B →₀ ℝ` associated to `w : W`, defined as the
reflexive-transitive closure of `cs.ShortInvEdge w`. -/
def ShortInvLE (w : W) : (B →₀ ℝ) → (B →₀ ℝ) → Prop :=
  Relation.ReflTransGen (cs.ShortInvEdge w)

theorem shortInvLE_def (w : W) :
    cs.ShortInvLE w = Relation.ReflTransGen (cs.ShortInvEdge w) := by
  unfold ShortInvLE
  rfl

/-- Reflexivity of `cs.ShortInvLE w`. -/
theorem shortInvLE_refl (w : W) (α : B →₀ ℝ) : cs.ShortInvLE w α α := by
  rw [shortInvLE_def]

/-- Transitivity of `cs.ShortInvLE w`. -/
theorem shortInvLE_trans {w : W} {α β γ : B →₀ ℝ}
    (h₁ : cs.ShortInvLE w α β) (h₂ : cs.ShortInvLE w β γ) : cs.ShortInvLE w α γ := by
  rw [shortInvLE_def] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Every edge of `cs.ShortInvEdge w` gives an inequality in `cs.ShortInvLE w`. -/
theorem shortInvLE_of_shortInvEdge {w : W} {α β : B →₀ ℝ}
    (h : cs.ShortInvEdge w α β) : cs.ShortInvLE w α β := by
  rw [shortInvLE_def]
  exact Relation.ReflTransGen.single h

/-- Root depth strictly increases along every directed edge of the short inversion digraph. -/
theorem rootDepth_lt_of_shortInvEdge {w : W} {α β : B →₀ ℝ} (h : cs.ShortInvEdge w α β) :
    cs.rootDepth α < cs.rootDepth β := by
  obtain ⟨hα, hβ, hne, hαΔ, hβnotΔ⟩ := cs.shortInvEdge_iff.mp h
  have hαpos := cs.rootInversions_subset_posGeometricRoots w
    (cs.shortInversions_subset_rootInversions w hα)
  have hβpos := cs.rootInversions_subset_posGeometricRoots w
    (cs.shortInversions_subset_rootInversions w hβ)
  exact cs.rootDepth_lt_of_mem_canonicalSimpleRoots_of_notMem
    (cs.isMaxDihedral_of_pos_ne hαpos hβpos hne).1 hαΔ
    ((cs.posSubRoots_maxDihedralSubgroup α β).symm ▸ ⟨hβpos, Submodule.subset_span (by simp)⟩)
    hβnotΔ

/-- Root depth is monotone along the short inversion poset relation `cs.ShortInvLE w`. -/
theorem rootDepth_le_of_shortInvLE {w : W} {α β : B →₀ ℝ} (h : cs.ShortInvLE w α β) :
    cs.rootDepth α ≤ cs.rootDepth β := by
  rw [shortInvLE_def] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (cs.rootDepth_lt_of_shortInvEdge hstep).le

private lemma rootDepth_lt_of_shortInvLE_of_ne {w : W} {α β : B →₀ ℝ}
    (h : cs.ShortInvLE w α β) (hne : α ≠ β) : cs.rootDepth α < cs.rootDepth β := by
  rw [shortInvLE_def] at h
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, hαγ, hγβ⟩
  · exact absurd rfl hne
  · rw [← shortInvLE_def] at hαγ
    exact lt_of_le_of_lt (cs.rootDepth_le_of_shortInvLE hαγ) (cs.rootDepth_lt_of_shortInvEdge hγβ)

/-- Antisymmetry of the short inversion poset relation `cs.ShortInvLE w`. -/
theorem shortInvLE_antisymm {w : W} {α β : B →₀ ℝ}
    (h₁ : cs.ShortInvLE w α β) (h₂ : cs.ShortInvLE w β α) : α = β := by
  by_contra hne
  exact lt_asymm (cs.rootDepth_lt_of_shortInvLE_of_ne h₁ hne)
    (cs.rootDepth_lt_of_shortInvLE_of_ne h₂ (Ne.symm hne))

/-! ### Opposite-digraph duality under inversion -/

private lemma maxDihedralSubgroup_neg_neg (α β : B →₀ ℝ) :
    cs.maxDihedralSubgroup (-α) (-β) = cs.maxDihedralSubgroup α β := by
  have hle : ∀ u v : B →₀ ℝ,
      Submodule.span ℝ ({-u, -v} : Set (B →₀ ℝ)) ≤ Submodule.span ℝ ({u, v} : Set (B →₀ ℝ)) :=
    fun u v ↦ Submodule.span_le.mpr fun _ h ↦ h.elim
      (fun h ↦ h ▸ Submodule.neg_mem _ (Submodule.subset_span (by simp)))
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸
        Submodule.neg_mem _ (Submodule.subset_span (by simp)))
  rw [cs.maxDihedralSubgroup_def, cs.maxDihedralSubgroup_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  rw [le_antisymm (hle α β) (by simpa [neg_neg] using hle (-α) (-β))]

private lemma shortInvEdge_inv_of_shortInvEdge {w : W} {α β : B →₀ ℝ}
    (h : cs.ShortInvEdge w α β) :
    cs.ShortInvEdge w⁻¹
      (-cs.geometricRepresentation w⁻¹ β) (-cs.geometricRepresentation w⁻¹ α) := by
  -- Step 1: Membership and distinctness of the dual short inversions `v, u ∈ shortInversions w⁻¹`
  obtain ⟨hα, hβ, hne, hαΔ, hβnotΔ⟩ := cs.shortInvEdge_iff.mp h
  set u := -cs.geometricRepresentation w⁻¹ α
  set v := -cs.geometricRepresentation w⁻¹ β
  have hu : u ∈ cs.shortInversions w⁻¹ := by
    rw [cs.mem_shortInversions_inv_iff]
    simpa [u] using hα
  have hv : v ∈ cs.shortInversions w⁻¹ := by
    rw [cs.mem_shortInversions_inv_iff]
    simpa [v] using hβ
  have hvu_ne : v ≠ u := fun heq ↦
    hne (((cs.geometricRepresentation.apply_bijective w⁻¹).injective (neg_inj.mp heq)).symm)
  refine cs.shortInvEdge_of_notMem hv hu hvu_ne ?_
  -- Step 2: Write `β = a • α + b • γ` in `Δ(H) = {α, γ}` with `a > 0`
  set H := cs.maxDihedralSubgroup α β
  have hαpos := cs.rootInversions_subset_posGeometricRoots w
    (cs.shortInversions_subset_rootInversions w hα)
  have hβpos := cs.rootInversions_subset_posGeometricRoots w
    (cs.shortInversions_subset_rootInversions w hβ)
  have hHmax := cs.isMaxDihedral_of_pos_ne hαpos hβpos hne
  obtain ⟨γ, -, hΔα⟩ := cs.exists_other_canonicalSimpleRoot hHmax.1 hαΔ
  have hγΔ : γ ∈ cs.canonicalSimpleRoots H := by rw [hΔα]; simp
  have hγpos := cs.canonicalSimpleRoots_subset_posGeometricRoots H hγΔ
  have hγH := cs.canonicalSimpleRoots_subset_posSubRoots H hγΔ
  have hβH : β ∈ cs.posSubRoots H := by
    rw [cs.posSubRoots_maxDihedralSubgroup]
    exact ⟨hβpos, Submodule.subset_span (by simp)⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
    (hΔα ▸ cs.posSubRoots_subset_nnrealSpan_canonicalSimpleRoots hHmax.1 hβH)
  have ha : (0 : ℝ) < a := NNReal.coe_pos.mpr <| pos_iff_ne_zero.mpr fun ha0 ↦ by
    rw [ha0, zero_smul, zero_add] at hab
    exact hβnotΔ (hΔα ▸ Set.mem_insert_of_mem _ (by_contra fun hne' ↦
      cs.not_collinear_of_posGeometricRoots_ne hγpos hβpos (Ne.symm hne') ⟨(b : ℝ), hab.symm⟩))
  -- Step 3: Transport `γ ∉ rootInversions w` to `z := w⁻¹(γ) ∈ posSubRoots H'` with `z ≠ u`
  have hγnotinv : γ ∉ cs.rootInversions w :=
    cs.notMem_rootInversions_of_canonicalSimpleRoots_eq_pair hα hβ hne hΔα
      (fun h' ↦ hβnotΔ (by rw [hΔα, h']; simp))
  set z := cs.geometricRepresentation w⁻¹ γ
  have hz_pos := cs.geometricRepresentation_inv_mem_pos_of_notMem hγpos hγnotinv
  set H' := cs.maxDihedralSubgroup v u
  have hH'_eq : H' = H.map (MulAut.conj w⁻¹ : W →* W) := by
    have hswap : H' = cs.maxDihedralSubgroup u v := by
      simp only [H', cs.maxDihedralSubgroup_def, Set.pair_comm]
    rw [hswap, cs.maxDihedralSubgroup_neg_neg, cs.maxDihedralSubgroup_geometricRepresentation]
  have hupos := cs.rootInversions_subset_posGeometricRoots w⁻¹
    (cs.shortInversions_subset_rootInversions w⁻¹ hu)
  have hvpos := cs.rootInversions_subset_posGeometricRoots w⁻¹
    (cs.shortInversions_subset_rootInversions w⁻¹ hv)
  have hvH' : v ∈ cs.posSubRoots H' :=
    (cs.posSubRoots_maxDihedralSubgroup v u).symm ▸ ⟨hvpos, Submodule.subset_span (by simp)⟩
  have hzH' : z ∈ cs.posSubRoots H' := ⟨hz_pos, by
    rw [hH'_eq, cs.reflectionOfPosRoot_geometricRepresentation_of_pos w⁻¹ ⟨γ, hγpos⟩ hz_pos]
    exact Subgroup.mem_map_of_mem (MulAut.conj w⁻¹ : W →* W) hγH.2⟩
  have hzu_ne : z ≠ u := fun heq ↦ by
    have h1 : cs.geometricRepresentation w⁻¹ (γ + α) = 0 := by
      rw [map_add]
      dsimp only [z, u] at heq
      rw [heq, neg_add_cancel]
    have h2 : α = -γ := eq_neg_of_add_eq_zero_right
      ((cs.geometricRepresentation.apply_bijective w⁻¹).injective (by simpa using h1))
    exact lt_asymm (cs.mem_posGeometricRoots.mp hαpos).2
      (cs.mem_negGeometricRoots.mp (h2 ▸ cs.neg_mem_negGeometricRoots_iff.mpr hγpos)).2
  -- Step 4: Assuming `u ∈ Δ(H')`, apply `s_u` to `a • u = v + b • z` for a sign contradiction
  intro huΔ
  set su := (cs.reflectionOfPosRoot ⟨u, hupos⟩).1
  have hsu_inv : su⁻¹ = su := (cs.reflectionOfPosRoot ⟨u, hupos⟩).2.inv
  have hinter := (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter ⟨u, hupos⟩).mp huΔ
  have hu_mem : u ∈ cs.rootInversions su :=
    (hinter ▸ Set.mem_singleton u : u ∈ cs.rootInversions su ∩ cs.posSubRoots H').1
  have hsv_pos : cs.geometricRepresentation su v ∈ cs.posGeometricRoots :=
    hsu_inv ▸ cs.geometricRepresentation_inv_mem_pos_of_notMem hvpos
      (fun hm ↦ hvu_ne (Set.mem_singleton_iff.mp (hinter ▸ ⟨hm, hvH'⟩)))
  have hsz_pos : cs.geometricRepresentation su z ∈ cs.posGeometricRoots :=
    hsu_inv ▸ cs.geometricRepresentation_inv_mem_pos_of_notMem hz_pos
      (fun hm ↦ hzu_ne (Set.mem_singleton_iff.mp (hinter ▸ ⟨hm, hzH'⟩)))
  have hlin : (a : ℝ) • cs.geometricRepresentation su u =
      cs.geometricRepresentation su v + (b : ℝ) • cs.geometricRepresentation su z := by
    have h1 := congrArg (fun x ↦ -cs.geometricRepresentation w⁻¹ x) hab
    simp only [map_add, map_smul, neg_add, NNReal.smul_def] at h1
    have h2 : (a : ℝ) • u = v + (b : ℝ) • z := by
      dsimp only [u, v, z]
      rw [← h1]
      module
    simpa [map_add, map_smul] using congrArg (cs.geometricRepresentation su) h2
  have hneg : (a : ℝ) • cs.geometricRepresentation su u < 0 :=
    smul_neg_of_pos_of_neg ha
      (hsu_inv ▸ (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hu_mem).2).2)
  have hpos : 0 < cs.geometricRepresentation su v + (b : ℝ) • cs.geometricRepresentation su z :=
    add_pos_of_pos_of_nonneg (cs.mem_posGeometricRoots.mp hsv_pos).2
      (smul_nonneg b.coe_nonneg (cs.mem_posGeometricRoots.mp hsz_pos).2.le)
  exact lt_asymm hpos (hlin ▸ hneg)

/-- Opposite-digraph duality: the involution `γ ↦ -cs.geometricRepresentation w⁻¹ γ` reverses
directed edges between the short inversion digraphs of `w` and `w⁻¹`. -/
theorem shortInvEdge_inv_iff {w : W} {α β : B →₀ ℝ} :
    cs.ShortInvEdge w⁻¹ (-cs.geometricRepresentation w⁻¹ β) (-cs.geometricRepresentation w⁻¹ α) ↔
      cs.ShortInvEdge w α β :=
  ⟨fun h ↦ by simpa using cs.shortInvEdge_inv_of_shortInvEdge h,
    cs.shortInvEdge_inv_of_shortInvEdge⟩

/-- Order-reversing duality of `cs.ShortInvLE` under `w ↦ w⁻¹` and `γ ↦ -w⁻¹(γ)`. -/
theorem shortInvLE_inv_iff {w : W} {α β : B →₀ ℝ} :
    cs.ShortInvLE w⁻¹ (-cs.geometricRepresentation w⁻¹ β) (-cs.geometricRepresentation w⁻¹ α) ↔
      cs.ShortInvLE w α β := by
  have hmp : ∀ {u : W} {x y : B →₀ ℝ}, cs.ShortInvLE u x y →
      cs.ShortInvLE u⁻¹ (-cs.geometricRepresentation u⁻¹ y)
        (-cs.geometricRepresentation u⁻¹ x) := fun hxy ↦ by
    rw [shortInvLE_def] at hxy
    induction hxy with
    | refl => exact cs.shortInvLE_refl _ _
    | tail _ hstep ih =>
      exact cs.shortInvLE_trans
        (cs.shortInvLE_of_shortInvEdge (cs.shortInvEdge_inv_iff.mpr hstep)) ih
  exact ⟨fun h ↦ by simpa using hmp h, hmp⟩

/-! ### Incoming edges and chains between left and right descent roots -/

private lemma mem_shortInversions_of_mem_shortInversions_mul {x w : W} {α : B →₀ ℝ}
    (hlen : cs.length (x * w) = cs.length x + cs.length w)
    (hαnot : α ∉ cs.rootInversions x) (hα : α ∈ cs.shortInversions (x * w)) :
    cs.geometricRepresentation x⁻¹ α ∈ cs.shortInversions w := by
  have hαinv := cs.shortInversions_subset_rootInversions (x * w) hα
  have hαpos := cs.rootInversions_subset_posGeometricRoots (x * w) hαinv
  have hxα_pos := cs.geometricRepresentation_inv_mem_pos_of_notMem hαpos hαnot
  have hxα_inv : cs.geometricRepresentation x⁻¹ α ∈ cs.rootInversions w := by
    have hm := cs.mem_rootInversions.mp hαinv
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp] at hm
    exact cs.mem_rootInversions.mpr ⟨hxα_pos, hm.2⟩
  have hlt := (cs.mem_leftInversions.mp
    ((cs.mem_leftInversions_reflectionOfPosRoot_iff w ⟨_, hxα_pos⟩).mpr hxα_inv)).2
  have hconj : x * ((cs.reflectionOfPosRoot ⟨_, hxα_pos⟩).1 * w) =
      (cs.reflectionOfPosRoot ⟨α, hαpos⟩).1 * (x * w) := by
    rw [cs.reflectionOfPosRoot_geometricRepresentation_of_pos x⁻¹ ⟨α, hαpos⟩ hxα_pos]
    group
  have hαlen := (cs.mem_shortInversions.mp hα).2
  have htri : cs.length ((cs.reflectionOfPosRoot ⟨α, hαpos⟩).1 * (x * w)) ≤
      cs.length x + cs.length ((cs.reflectionOfPosRoot ⟨_, hxα_pos⟩).1 * w) :=
    hconj ▸ cs.length_mul_le x _
  exact cs.mem_shortInversions.mpr ⟨hxα_pos, by omega⟩

private lemma shortInvEdge_of_shortInvEdge_mul {x w : W} {α γ : B →₀ ℝ}
    (hlen : cs.length (x * w) = cs.length x + cs.length w)
    (hαnot : α ∉ cs.rootInversions x) (hγnot : γ ∉ cs.rootInversions x)
    (hedge : cs.ShortInvEdge (x * w) α γ) :
    cs.ShortInvEdge w
      (cs.geometricRepresentation x⁻¹ α) (cs.geometricRepresentation x⁻¹ γ) := by
  obtain ⟨hα, hγ, hne, hαΔ, hγnotΔ⟩ := cs.shortInvEdge_iff.mp hedge
  refine cs.shortInvEdge_of_notMem
    (cs.mem_shortInversions_of_mem_shortInversions_mul hlen hαnot hα)
    (cs.mem_shortInversions_of_mem_shortInversions_mul hlen hγnot hγ)
    (fun heq ↦ hne ((cs.geometricRepresentation.apply_bijective x⁻¹).injective heq)) ?_
  set H := cs.maxDihedralSubgroup α γ
  have hαpos := cs.rootInversions_subset_posGeometricRoots (x * w)
    (cs.shortInversions_subset_rootInversions (x * w) hα)
  have hγpos := cs.rootInversions_subset_posGeometricRoots (x * w)
    (cs.shortInversions_subset_rootInversions (x * w) hγ)
  have hHmax := cs.isMaxDihedral_of_pos_ne hαpos hγpos hne
  obtain ⟨α', -, hΔα⟩ := cs.exists_other_canonicalSimpleRoot hHmax.1 hαΔ
  have hα'notxw := cs.notMem_rootInversions_of_canonicalSimpleRoots_eq_pair
    hα hγ hne hΔα (fun heq ↦ hγnotΔ (by rw [hΔα, heq]; simp))
  have hα'notx : α' ∉ cs.rootInversions x := fun h ↦
    hα'notxw ((cs.rootInversions_mul_of_length_add hlen).1 ▸ Or.inl h)
  have hpos_all : ∀ δ ∈ cs.canonicalSimpleRoots H,
      cs.geometricRepresentation x⁻¹ δ ∈ cs.posGeometricRoots := fun δ hδ ↦
    cs.geometricRepresentation_inv_mem_pos_of_notMem
      (cs.canonicalSimpleRoots_subset_posGeometricRoots H hδ)
      (by rw [hΔα] at hδ; rcases hδ with rfl | rfl; exacts [hαnot, hα'notx])
  rw [cs.maxDihedralSubgroup_geometricRepresentation x⁻¹ α γ,
    cs.canonicalSimpleRoots_map_conj_of_pos hHmax.1.1 hpos_all]
  rintro ⟨δ, hδΔ, hδeq⟩
  exact hγnotΔ ((cs.geometricRepresentation.apply_bijective x⁻¹).injective hδeq ▸ hδΔ)

private lemma mem_shortInversions_mul_of_length_add {x w : W}
    (β : cs.posGeometricRoots) (hβ : β.1 ∈ cs.shortInversions w)
    (hxw : cs.length (x * w) = cs.length x + cs.length w)
    (hxw' : cs.length (x * ((cs.reflectionOfPosRoot β).1 * w)) =
      cs.length x + cs.length ((cs.reflectionOfPosRoot β).1 * w)) :
    cs.geometricRepresentation x β.1 ∈ cs.shortInversions (x * w) := by
  have hβinv := cs.shortInversions_subset_rootInversions w hβ
  have hxβ_inv : cs.geometricRepresentation x β.1 ∈ cs.rootInversions (x * w) :=
    (cs.rootInversions_mul_of_length_add hxw).1 ▸ Or.inr ⟨β.1, hβinv, rfl⟩
  have hxβ_pos := cs.rootInversions_subset_posGeometricRoots (x * w) hxβ_inv
  have hlen_w' : cs.length ((cs.reflectionOfPosRoot β).1 * w) + 1 = cs.length w :=
    (cs.mem_shortInversions.mp hβ).2
  have hconj : (cs.reflectionOfPosRoot ⟨_, hxβ_pos⟩).1 * (x * w) =
      x * ((cs.reflectionOfPosRoot β).1 * w) := by
    rw [cs.reflectionOfPosRoot_geometricRepresentation_of_pos x β hxβ_pos]
    group
  exact cs.mem_shortInversions.mpr ⟨hxβ_pos, by rw [hconj, hxw', hxw]; omega⟩

private lemma length_mul_eq_add_of_length_mul_assoc {a b c : W}
    (habc : cs.length (a * b * c) = cs.length a + cs.length b + cs.length c) :
    cs.length (b * c) = cs.length b + cs.length c := by
  have h1 := cs.length_mul_le b c
  have h2 := cs.length_mul_le a (b * c)
  rw [← mul_assoc] at h2
  omega

private lemma exists_shortInvEdge_pullback_simple {x w : W} {β : B →₀ ℝ} {s : B}
    (hβpos : β ∈ cs.posGeometricRoots)
    (hxw : cs.length (x * w) = cs.length x + cs.length w)
    (hnotL : ¬ cs.IsLeftDescent x s)
    (hαs : Finsupp.single s (1 : ℝ) ∈ cs.shortInversions (x * w))
    (hxβ : cs.geometricRepresentation x β ∈ cs.shortInversions (x * w))
    (hne : Finsupp.single s (1 : ℝ) ≠ cs.geometricRepresentation x β)
    (hnotΔ : cs.geometricRepresentation x β ∉
      cs.canonicalSimpleRoots
        (cs.maxDihedralSubgroup (Finsupp.single s 1) (cs.geometricRepresentation x β))) :
    ∃ α ∈ cs.shortInversions w, cs.ShortInvEdge w α β := by
  have hedge : cs.ShortInvEdge w (cs.geometricRepresentation x⁻¹ (Finsupp.single s 1)) β := by
    simpa using cs.shortInvEdge_of_shortInvEdge_mul hxw
      (fun h ↦ hnotL (cs.single_mem_rootInversions_iff_isLeftDescent.mp h))
      (cs.geometricRepresentation_notMem_rootInversions_of_pos hβpos)
      (cs.shortInvEdge_of_notMem hαs hxβ hne hnotΔ)
  exact ⟨_, (cs.shortInvEdge_iff.mp hedge).1, hedge⟩

private lemma length_mul_reflection_mul_eq_add_of_leftWeakLE {w g x : W} {r : B}
    (β : cs.posGeometricRoots) (hβ : β.1 ∈ cs.shortInversions w)
    (hg : cs.geometricRepresentation g β.1 = Finsupp.single r 1)
    (hglen : cs.length g = cs.rootDepth β.1)
    (hxg : cs.LeftWeakLE x g) (hxw : cs.length (x * w) = cs.length x + cs.length w) :
    cs.length (x * ((cs.reflectionOfPosRoot β).1 * w)) =
      cs.length x + cs.length ((cs.reflectionOfPosRoot β).1 * w) := by
  generalize hk : cs.length x = k
  induction k generalizing x with
  | zero => simp [cs.length_eq_zero_iff.mp hk]
  | succ k ih =>
    -- Step 1: Peel a left descent `s` from `x = s * x'` and apply the induction hypothesis to `x'`
    obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one (w := x)
      (fun h ↦ by rw [h, cs.length_one] at hk; omega)
    set x' := cs.simple s * x
    have hx_eq : x = cs.simple s * x' := by simp [x']
    have hx'len : cs.length x' = k := by
      have hlt := cs.isLeftDescent_iff.mp hs
      dsimp only [x'] at *
      omega
    have hxx' : cs.length x' < cs.length (cs.simple s * x') := by rw [← hx_eq]; omega
    have hx'g : cs.LeftWeakLE x' g :=
      (cs.leftWeakLE_iff.mpr (by
        rw [show x * x'⁻¹ = cs.simple s by simp [x'], cs.length_simple]; omega)).trans hxg
    have hx'w : cs.length (x' * w) = cs.length x' + cs.length w :=
      cs.length_mul_eq_add_of_length_mul_assoc
        (by rw [← hx_eq, hxw, cs.length_simple]; omega)
    have hx'w' := ih hx'g hx'w hx'len
    -- Step 2: Failure of additivity yields a 3-step Bruhat chain contradicting minimal-depth `g`
    set w' := (cs.reflectionOfPosRoot β).1 * w
    have hlen_w' : cs.length w' + 1 = cs.length w := (cs.mem_shortInversions.mp hβ).2
    by_contra hnot
    have hxw'_lt : cs.length (cs.simple s * (x' * w')) < cs.length (x' * w') := by
      rcases cs.length_simple_mul (x' * w') s with h | h
      · exact absurd (by rw [hx_eq, mul_assoc, h, hx'w']; omega) hnot
      · omega
    obtain ⟨hx'β_pos, -, hconj_len⟩ :=
      cs.mem_rootInversions_and_length_conj_of_leftWeakLE β.2 hg hglen (hx_eq ▸ hxg) hxx'
    set γ : cs.posGeometricRoots := ⟨cs.geometricRepresentation x' β.1, hx'β_pos⟩
    set z := x * w'
    have hsz : cs.simple s * z = x' * w' := by simp [z, hx_eq, mul_assoc]
    have htsz : (cs.reflectionOfPosRoot γ).1 * (cs.simple s * z) = x' * w := by
      rw [hsz, cs.reflectionOfPosRoot_geometricRepresentation_of_pos x' β hx'β_pos]
      have hsq : (cs.reflectionOfPosRoot β).1 * w' = w := by
        simp [w', ← mul_assoc, (cs.reflectionOfPosRoot β).2.mul_self]
      calc x' * (cs.reflectionOfPosRoot β).1 * x'⁻¹ * (x' * w')
          = x' * ((cs.reflectionOfPosRoot β).1 * w') := by group
        _ = x' * w := by rw [hsq]
    have hstsz : cs.simple s * ((cs.reflectionOfPosRoot γ).1 * (cs.simple s * z)) = x * w := by
      rw [htsz, ← mul_assoc, ← hx_eq]
    have hz_eq : z = cs.simple s * (x' * w') := by
      rw [← hsz, cs.simple_mul_simple_cancel_left]
    exact (cs.canonicalGenerators_maxDihedralSubgroup_of_bruhat_chain γ
      (cs.bruhatLT_of_bruhatStep (cs.bruhatStep_simple_mul s (by rw [hsz, hz_eq]; exact hxw'_lt)))
      (cs.bruhatLT_of_bruhatStep (cs.bruhatStep_mul_left (cs.reflectionOfPosRoot γ).2
        (by rw [htsz, hsz, hx'w, hx'w']; omega)))
      (cs.bruhatLT_of_bruhatStep (cs.bruhatStep_simple_mul s
        (by rw [hstsz, htsz, hxw, hx'w]; omega)))
      (by rw [htsz, hsz, hx'w, hx'w']; omega)).2 hconj_len

private lemma exists_shortInvEdge_of_reduced_mul {g w : W} {β : B →₀ ℝ} {r : B}
    (hβ : β ∈ cs.shortInversions w) (hg : cs.geometricRepresentation g β = Finsupp.single r 1)
    (hglen : cs.length g = cs.rootDepth β) (hg_ne : g ≠ 1)
    (hgw : cs.length (g * w) = cs.length g + cs.length w) :
    ∃ α ∈ cs.shortInversions w, cs.ShortInvEdge w α β := by
  -- Step 1: Factor `g = g₁ * g₂` relative to the rank-2 parabolic `WI := W_{\{r, t\}}`
  obtain ⟨t, ht⟩ := cs.exists_leftDescent_of_ne_one hg_ne
  have hβinv := cs.shortInversions_subset_rootInversions w hβ
  have hβpos := cs.rootInversions_subset_posGeometricRoots w hβinv
  have hnr : ¬ cs.IsLeftDescent g r := fun hr ↦
    cs.geometricRepresentation_notMem_rootInversions_of_pos hβpos
      (hg.symm ▸ cs.single_mem_rootInversions_iff_isLeftDescent.mpr hr)
  have hrt : r ≠ t := fun h ↦ hnr (h ▸ ht)
  set I : Set B := {r, t}
  set WI : Subgroup W := cs.parabolic I
  have hWI_max : cs.IsMaxDihedralReflectionSubgroup WI :=
    cs.isMaxDihedralReflectionSubgroup_parabolic_pair hrt
  obtain ⟨⟨g₁, g₂⟩, hfac, -⟩ :=
    cs.existsUnique_mul_mem_minRightCosetReps (cs.isReflectionSubgroup_parabolic I) g
  dsimp only at hfac
  have hg₂_noL := cs.mem_minRightCosetReps_parabolic_iff.mp g₂.2
  have hg_len_add : cs.length g = cs.length g₁.1 + cs.length g₂.1 :=
    hfac ▸ cs.length_mul_of_forall_not_isLeftDescent g₁.2 hg₂_noL
  have hg₁_ne : g₁.1 ≠ 1 := fun h1 ↦ by
    rw [h1, one_mul] at hfac
    exact hg₂_noL t (Set.mem_insert_of_mem _ rfl) (hfac ▸ ht)
  have hg₁_nr : ¬ cs.IsLeftDescent g₁.1 r := fun hr₁ ↦ hnr <|
    cs.single_mem_rootInversions_iff_isLeftDescent.mp <| by
      rw [← hfac, (cs.rootInversions_mul_of_length_add (hfac.symm ▸ hg_len_add)).1]
      exact Or.inl (cs.single_mem_rootInversions_iff_isLeftDescent.mpr hr₁)
  -- Step 2: Transport `β` to `γ := g₂(β) ∈ shortInversions (g₂ * w) ∩ posSubRoots WI`
  set γ := cs.geometricRepresentation g₂.1 β
  have hγ_eq : γ = cs.geometricRepresentation g₁.1⁻¹ (Finsupp.single r 1) := by
    rw [← hg, ← hfac, map_mul, mul_apply_eq_comp, Representation.inv_self_apply]
  have hγpos : γ ∈ cs.posGeometricRoots := hγ_eq ▸
    cs.geometricRepresentation_inv_mem_pos_of_notMem (cs.single_mem_posGeometricRoots r)
      (fun h ↦ hg₁_nr (cs.single_mem_rootInversions_iff_isLeftDescent.mp h))
  have hγWI : γ ∈ cs.posSubRoots WI := ⟨hγpos, by
    have h1 := cs.reflectionOfPosRoot_geometricRepresentation_of_pos g₁.1⁻¹
      ⟨Finsupp.single r 1, cs.single_mem_posGeometricRoots r⟩ (hγ_eq ▸ hγpos)
    have h2 : (cs.reflectionOfPosRoot ⟨γ, hγpos⟩).1 = g₁.1⁻¹ * cs.simple r * g₁.1 := by
      rw [show (⟨γ, hγpos⟩ : cs.posGeometricRoots) = ⟨_, hγ_eq ▸ hγpos⟩ from Subtype.ext hγ_eq,
        h1, cs.reflectionOfPosRoot_single, inv_inv]
    rw [h2]
    exact mul_mem (mul_mem (inv_mem g₁.2) (cs.simple_mem_parabolic (Set.mem_insert _ _))) g₁.2⟩
  obtain ⟨u, huI, huR⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one g₁.2 hg₁_ne
  obtain ⟨s, hsI, hI_eq⟩ : ∃ s ∈ I, I = {s, u} := by
    rcases huI with hu1 | hu2
    · exact ⟨t, by simp [I], hu1 ▸ Set.pair_comm r t⟩
    · exact ⟨r, by simp [I], (Set.mem_singleton_iff.mp hu2) ▸ rfl⟩
  have hg₂_le_g : cs.LeftWeakLE g₂.1 g := cs.leftWeakLE_iff.mpr <| by
    rw [show g * g₂.1⁻¹ = g₁.1 by rw [← hfac, mul_inv_cancel_right], hg_len_add]
  have hg₂w_red : cs.length (g₂.1 * w) = cs.length g₂.1 + cs.length w :=
    cs.length_mul_eq_add_of_length_mul_assoc (by rw [hfac, hgw, hg_len_add])
  have hg₂w'_red := cs.length_mul_reflection_mul_eq_add_of_leftWeakLE
    ⟨β, hβpos⟩ hβ hg hglen hg₂_le_g hg₂w_red
  have hγ_short : γ ∈ cs.shortInversions (g₂.1 * w) :=
    cs.mem_shortInversions_mul_of_length_add ⟨β, hβpos⟩ hβ hg₂w_red hg₂w'_red
  -- Step 3: Conclude `α_s ∈ shortInversions (g₂ * w)` and `γ ∉ Δ(WI)` to form an edge in `g₂ * w`
  have hαu_not : Finsupp.single u (1 : ℝ) ∉ cs.rootInversions (g₂.1 * w) := fun h ↦ by
    have h1 := cs.isLeftDescent_iff.mp (cs.single_mem_rootInversions_iff_isLeftDescent.mp h)
    have h2 := cs.isRightDescent_iff.mp huR
    have h3 := cs.length_mul_le (g₁.1 * cs.simple u) (cs.simple u * (g₂.1 * w))
    rw [show g₁.1 * cs.simple u * (cs.simple u * (g₂.1 * w)) = g * w by
      rw [← hfac]; simp [mul_assoc], hgw, hg_len_add] at h3
    omega
  obtain ⟨α₀, hα₀Δ, η, hηWI, hcone⟩ :=
    cs.exists_canonicalSimpleRoot_mem_rootInversions_of_inter hWI_max
      (cs.shortInversions_subset_rootInversions (g₂.1 * w) hγ_short) hγWI
  have hα₀_inv : α₀ ∈ cs.rootInversions (g₂.1 * w) :=
    (hcone ▸ cs.subset_rootCone
      (Set.pair_subset (cs.canonicalSimpleRoots_subset_posGeometricRoots WI hα₀Δ) hηWI.1)
      (Set.mem_insert _ _)).1
  have hαs_short : Finsupp.single s (1 : ℝ) ∈ cs.shortInversions (g₂.1 * w) := by
    rw [cs.canonicalSimpleRoots_parabolic, hI_eq, Set.image_pair] at hα₀Δ
    rcases hα₀Δ with rfl | rfl
    · exact cs.leftDescentRoots_subset_shortInversions (g₂.1 * w)
        (cs.mem_leftDescentRoots_iff_mem_rootInversions.mpr ⟨hα₀_inv, s, rfl⟩)
    · exact absurd hα₀_inv hαu_not
  have hγ_notΔ : γ ∉ cs.canonicalSimpleRoots WI := by
    rw [cs.canonicalSimpleRoots_parabolic]
    rintro ⟨i, -, hi⟩
    have hle : cs.rootDepth β ≤ cs.length g₂.1 :=
      cs.rootDepth_def _ ▸ Nat.sInf_le ⟨g₂.1, i, rfl, hi.symm⟩
    have hpos1 := Nat.pos_of_ne_zero fun h0 ↦ hg₁_ne (cs.length_eq_zero_iff.mp h0)
    omega
  have hs_ne_γ : Finsupp.single s (1 : ℝ) ≠ γ := fun h ↦
    hγ_notΔ (h ▸ by rw [cs.canonicalSimpleRoots_parabolic]; exact ⟨s, hsI, rfl⟩)
  have hαs_WI : Finsupp.single s (1 : ℝ) ∈ cs.posSubRoots WI :=
    cs.canonicalSimpleRoots_subset_posSubRoots WI
      (by rw [cs.canonicalSimpleRoots_parabolic]; exact ⟨s, hsI, rfl⟩)
  have hM_eq : cs.maxDihedralSubgroup (Finsupp.single s 1) γ = WI :=
    (cs.eq_maxDihedralSubgroup_of_isMaxDihedral hWI_max hαs_WI hγWI hs_ne_γ).symm
  -- Step 4: Pull the directed edge `α_s →_{g₂ * w} γ` back along `g₂` to `w`
  exact cs.exists_shortInvEdge_pullback_simple hβpos hg₂w_red (hg₂_noL s hsI)
    hαs_short hγ_short hs_ne_γ (hM_eq.symm ▸ hγ_notΔ)

private lemma exists_leftWeak_drop_of_not_length_add {g w : W}
    (hnot : cs.length (g * w) ≠ cs.length g + cs.length w) :
    ∃ (x : W) (t : B), cs.length x < cs.length (cs.simple t * x) ∧
      cs.LeftWeakLE (cs.simple t * x) g ∧ cs.length (x * w) = cs.length x + cs.length w ∧
      cs.length (cs.simple t * x * w) ≠ cs.length (cs.simple t * x) + cs.length w := by
  generalize hn : cs.length g = n
  induction n generalizing g with
  | zero => rw [cs.length_eq_zero_iff.mp hn] at hnot; simp at hnot
  | succ n ih =>
    obtain ⟨a, ha⟩ := cs.exists_leftDescent_of_ne_one (w := g)
      (fun h ↦ by rw [h, cs.length_one] at hn; omega)
    set x' := cs.simple a * g
    have hg_eq : g = cs.simple a * x' := by simp [x']
    have hx'_len : cs.length x' = n := by
      have hlt := cs.isLeftDescent_iff.mp ha
      dsimp only [x'] at *
      omega
    by_cases hx'w : cs.length (x' * w) = cs.length x' + cs.length w
    · exact ⟨x', a, by rw [← hg_eq]; omega, hg_eq ▸ cs.leftWeakLE_refl _, hx'w, hg_eq ▸ hnot⟩
    · obtain ⟨x, t, hxt, htxx', hxw, htxw⟩ := ih hx'w hx'_len
      have hx'le : cs.LeftWeakLE x' g := cs.leftWeakLE_iff.mpr <| by
        rw [hg_eq, show cs.simple a * x' * x'⁻¹ = cs.simple a by simp [mul_assoc],
          cs.length_simple, ← hg_eq]
        omega
      exact ⟨x, t, hxt, htxx'.trans hx'le, hxw, htxw⟩

private lemma exists_shortInvEdge_of_not_reduced_mul {g w x : W} {β : B →₀ ℝ} {r t : B}
    (hβ : β ∈ cs.shortInversions w) (hg : cs.geometricRepresentation g β = Finsupp.single r 1)
    (hglen : cs.length g = cs.rootDepth β) (hxt : cs.length x < cs.length (cs.simple t * x))
    (htxg : cs.LeftWeakLE (cs.simple t * x) g)
    (hxw : cs.length (x * w) = cs.length x + cs.length w)
    (htxw : cs.length (cs.simple t * x * w) ≠ cs.length (cs.simple t * x) + cs.length w) :
    ∃ α ∈ cs.shortInversions w, cs.ShortInvEdge w α β := by
  -- Step 1: Establish `x(β), α_t ∈ shortInversions (x * w)` with `α_t ≠ x(β)`
  have hβpos := cs.rootInversions_subset_posGeometricRoots w
    (cs.shortInversions_subset_rootInversions w hβ)
  have hxg : cs.LeftWeakLE x g :=
    (cs.leftWeakLE_iff.mpr (by
      rw [show cs.simple t * x * x⁻¹ = cs.simple t by simp [mul_assoc], cs.length_simple]
      rcases cs.length_simple_mul x t with h | h <;> omega)).trans htxg
  have hxw' := cs.length_mul_reflection_mul_eq_add_of_leftWeakLE ⟨β, hβpos⟩ hβ hg hglen hxg hxw
  have hxβ_short : cs.geometricRepresentation x β ∈ cs.shortInversions (x * w) :=
    cs.mem_shortInversions_mul_of_length_add ⟨β, hβpos⟩ hβ hxw hxw'
  have hαt_short : Finsupp.single t (1 : ℝ) ∈ cs.shortInversions (x * w) := by
    have htx_len : cs.length (cs.simple t * x) = cs.length x + 1 := by
      rcases cs.length_simple_mul x t with h | h <;> omega
    have htL : cs.IsLeftDescent (x * w) t := by
      rcases cs.length_simple_mul (x * w) t with h | h
      · exact absurd (by rw [mul_assoc, h, hxw, htx_len]; omega) htxw
      · exact cs.isLeftDescent_iff.mpr (by omega)
    exact cs.leftDescentRoots_subset_shortInversions (x * w)
      (cs.mem_leftDescentRoots.mpr ⟨t, htL, rfl⟩)
  obtain ⟨hxβ_pos, hαt_in_sxβ, -⟩ :=
    cs.mem_rootInversions_and_length_conj_of_leftWeakLE hβpos hg hglen htxg hxt
  have hne : Finsupp.single t (1 : ℝ) ≠ cs.geometricRepresentation x β := fun heq ↦ by
    have hle : cs.rootDepth β ≤ cs.length x :=
      cs.rootDepth_def _ ▸ Nat.sInf_le ⟨x, t, rfl, heq.symm⟩
    have htx_le := cs.leftWeakLE_iff.mp htxg
    omega
  -- Step 2: Show `x(β) ∉ Δ(H)` and transport `α_t →_{x * w} x(β)` back to `w`
  set H := cs.maxDihedralSubgroup (Finsupp.single t 1) (cs.geometricRepresentation x β)
  have hxβ_notΔ : cs.geometricRepresentation x β ∉ cs.canonicalSimpleRoots H := fun hmem ↦ by
    have heq := (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter
      ⟨cs.geometricRepresentation x β, hxβ_pos⟩).mp hmem
    have hm : Finsupp.single t (1 : ℝ) ∈
        cs.rootInversions (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation x β, hxβ_pos⟩).1 ∩
          cs.posSubRoots H :=
      ⟨hαt_in_sxβ, (cs.posSubRoots_maxDihedralSubgroup _ _).symm ▸
        ⟨cs.single_mem_posGeometricRoots t, Submodule.subset_span (by simp)⟩⟩
    rw [heq, Set.mem_singleton_iff] at hm
    exact hne hm
  exact cs.exists_shortInvEdge_pullback_simple hβpos hxw
    (fun h ↦ by have hlt := cs.isLeftDescent_iff.mp h; omega)
    hαt_short hxβ_short hne hxβ_notΔ

/-- Every short inversion `β ∈ cs.shortInversions w` is either a left descent root of `w` or the
target of a directed edge in `cs.ShortInvEdge w` from another short inversion
`α ∈ cs.shortInversions w`. -/
theorem mem_leftDescentRoots_or_exists_shortInvEdge {w : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.shortInversions w) :
    β ∈ cs.leftDescentRoots w ∨ ∃ α ∈ cs.shortInversions w, cs.ShortInvEdge w α β := by
  have hβinv := cs.shortInversions_subset_rootInversions w hβ
  have hβpos := cs.rootInversions_subset_posGeometricRoots w hβinv
  by_cases hd0 : cs.rootDepth β = 0
  · obtain ⟨i, rfl⟩ := (cs.rootDepth_eq_zero_iff hβpos).mp hd0
    exact Or.inl (cs.mem_leftDescentRoots_iff_mem_rootInversions.mpr ⟨hβinv, i, rfl⟩)
  · right
    obtain ⟨g, r, hglen, hg⟩ := cs.exists_length_eq_rootDepth hβpos
    have hgne : g ≠ 1 := fun h ↦ by rw [h, cs.length_one] at hglen; exact hd0 hglen.symm
    by_cases hgw : cs.length (g * w) = cs.length g + cs.length w
    · exact cs.exists_shortInvEdge_of_reduced_mul hβ hg hglen hgne hgw
    · obtain ⟨x, t, hxt, htxg, hxw, htxw⟩ := cs.exists_leftWeak_drop_of_not_length_add hgw
      exact cs.exists_shortInvEdge_of_not_reduced_mul hβ hg hglen hxt htxg hxw htxw

private lemma exists_leftDescentRoots_shortInvLE {w : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.shortInversions w) :
    ∃ α ∈ cs.leftDescentRoots w, cs.ShortInvLE w α β := by
  generalize hd : cs.rootDepth β = d
  induction d using Nat.strong_induction_on generalizing β with
  | ind d ih =>
    rcases cs.mem_leftDescentRoots_or_exists_shortInvEdge hβ with hL | ⟨β', hβ', hedge⟩
    · exact ⟨β, hL, cs.shortInvLE_refl w β⟩
    · obtain ⟨α, hαL, hαβ'⟩ := ih _ (hd ▸ cs.rootDepth_lt_of_shortInvEdge hedge) hβ' rfl
      exact ⟨α, hαL, cs.shortInvLE_trans hαβ' (cs.shortInvLE_of_shortInvEdge hedge)⟩

/-- Every short inversion `β ∈ cs.shortInversions w` lies on a directed chain in `cs.ShortInvLE w`
from a left descent root `α ∈ cs.leftDescentRoots w` to a right descent root
`γ ∈ cs.rightDescentRoots w`. -/
theorem exists_leftDescentRoots_rightDescentRoots_shortInvLE {w : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.shortInversions w) :
    ∃ α ∈ cs.leftDescentRoots w, ∃ γ ∈ cs.rightDescentRoots w,
      cs.ShortInvLE w α β ∧ cs.ShortInvLE w β γ := by
  obtain ⟨α, hαL, hαβ⟩ := cs.exists_leftDescentRoots_shortInvLE hβ
  have hβinv : -cs.geometricRepresentation w⁻¹ β ∈ cs.shortInversions w⁻¹ := by
    rw [cs.mem_shortInversions_inv_iff]
    simpa using hβ
  obtain ⟨δ, hδL, hδle⟩ := cs.exists_leftDescentRoots_shortInvLE hβinv
  set γ := -cs.geometricRepresentation w δ
  have hγR : γ ∈ cs.rightDescentRoots w := by
    rw [cs.leftDescentRoots_inv_eq] at hδL
    obtain ⟨η, hηR, hηeq⟩ := hδL
    exact (show γ = η by simp [γ, ← hηeq]) ▸ hηR
  exact ⟨α, hαL, γ, hγR, hαβ, cs.shortInvLE_inv_iff.mp (by simpa [γ] using hδle)⟩

/-! ### Dominance-depth monotonicity and right-descent characterization of m-low elements -/

/-- Dominance depth is monotone along directed edges of the short inversion digraph. -/
theorem domDepth_le_of_shortInvEdge {w : W} {α β : B →₀ ℝ} (h : cs.ShortInvEdge w α β) :
    cs.domDepth α ≤ cs.domDepth β := by
  obtain ⟨hα, hβ, hne, hαΔ, hβnotΔ⟩ := cs.shortInvEdge_iff.mp h
  have hαpos := cs.rootInversions_subset_posGeometricRoots w
    (cs.shortInversions_subset_rootInversions w hα)
  have hβpos := cs.rootInversions_subset_posGeometricRoots w
    (cs.shortInversions_subset_rootInversions w hβ)
  exact cs.domDepth_le_of_isMaxDihedral (cs.isMaxDihedral_of_pos_ne hαpos hβpos hne) hαΔ
    ⟨(cs.posSubRoots_maxDihedralSubgroup α β).symm ▸
      ⟨hβpos, Submodule.subset_span (by simp)⟩, hβnotΔ⟩

/-- Dominance depth is monotone along the short inversion poset relation `cs.ShortInvLE w`. -/
theorem domDepth_le_of_shortInvLE {w : W} {α β : B →₀ ℝ} (h : cs.ShortInvLE w α β) :
    cs.domDepth α ≤ cs.domDepth β := by
  rw [shortInvLE_def] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (cs.domDepth_le_of_shortInvEdge hstep)

/-- Right-descent characterization of `m`-low elements: `w ∈ cs.lowElems m` if and only if every
right descent root of `w` belongs to `cs.smallRoots m`. -/
theorem mem_lowElems_iff_rightDescentRoots_subset (m : ℕ) (w : W) :
    w ∈ cs.lowElems m ↔ cs.rightDescentRoots w ⊆ cs.smallRoots m := by
  rw [cs.mem_lowElems_iff_shortInversions_subset]
  refine ⟨fun h ↦ (cs.rightDescentRoots_subset_shortInversions w).trans h, fun h β hβ ↦ ?_⟩
  obtain ⟨_, -, γ, hγR, -, hβγ⟩ := cs.exists_leftDescentRoots_rightDescentRoots_shortInvLE hβ
  exact cs.mem_smallRoots.mpr
    ⟨cs.rootInversions_subset_posGeometricRoots w (cs.shortInversions_subset_rootInversions w hβ),
      (cs.domDepth_le_of_shortInvLE hβγ).trans (cs.mem_smallRoots.mp (h hγR)).2⟩

/-! ### Dyer's Garside shadow theorem and Garside projection invariance -/

private lemma geometricForm_single_simple_action (i : B) (β : B →₀ ℝ) :
    M.geometricForm (Finsupp.single i 1) (cs.geometricRepresentation (cs.simple i) β) =
      -M.geometricForm (Finsupp.single i 1) β := by
  have h := cs.geometricForm_geometricRepresentation (cs.simple i) (Finsupp.single i 1) β
  rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self,
    ← cs.geometricRepresentation_simple, map_neg, LinearMap.neg_apply] at h
  linarith

private lemma rootInversions_eq_insert_of_isRightDescent {w : W} {r : B}
    (hr : cs.IsRightDescent w r) :
    cs.rootInversions w = insert (-cs.geometricRepresentation w (Finsupp.single r 1))
      (cs.rootInversions (w * cs.simple r)) := by
  have hwu : w = (w * cs.simple r) * cs.simple r := by simp [mul_assoc]
  conv_lhs => rw [hwu]
  rw [cs.rootInversions_mul_simple_of_not_isRightDescent
      (cs.isRightDescent_iff_not_isRightDescent_mul.mp hr),
    cs.geometricRepresentation_mul_simple_single]

/-- Stripping a left descent from an `m`-low element stays inside `cs.lowElems m`. -/
theorem simple_mul_mem_lowElems_of_isLeftDescent {m : ℕ} {w : W} (hw : w ∈ cs.lowElems m)
    {s : B} (hs : cs.IsLeftDescent w s) : cs.simple s * w ∈ cs.lowElems m := by
  -- Step 1: Express a right descent root `γ` of `s * w` as `s(β)` for `β ∈ rightDescentRoots w`
  rw [cs.mem_lowElems_iff_rightDescentRoots_subset]
  intro γ hγR
  obtain ⟨r, hr, rfl⟩ := cs.mem_rightDescentRoots.mp hγR
  have hsw_len := cs.isLeftDescent_iff.mp hs
  have hswr_len := cs.isRightDescent_iff.mp hr
  have hrw : cs.IsRightDescent w r := by
    have htri : cs.length (w * cs.simple r) ≤ cs.length (cs.simple s * w * cs.simple r) + 1 := by
      rw [show w * cs.simple r = cs.simple s * (cs.simple s * w * cs.simple r) by
        simp [mul_assoc]]
      exact (cs.length_mul_le (cs.simple s) _).trans (by rw [cs.length_simple]; omega)
    rcases cs.length_mul_simple w r with h | h <;> [omega; exact cs.isRightDescent_iff.mpr h]
  set β : B →₀ ℝ := -cs.geometricRepresentation w (Finsupp.single r 1)
  have hβ_small : β ∈ cs.smallRoots m :=
    (cs.mem_lowElems_iff_rightDescentRoots_subset m w).mp hw ⟨r, hrw, rfl⟩
  have hβ_pos : β ∈ cs.posGeometricRoots := (cs.mem_smallRoots.mp hβ_small).1
  have hβ_dep : cs.domDepth β ≤ m := (cs.mem_smallRoots.mp hβ_small).2
  have hγ_eq : -cs.geometricRepresentation (cs.simple s * w) (Finsupp.single r 1) =
      cs.geometricRepresentation (cs.simple s) β := by
    dsimp only [β]
    rw [map_mul, mul_apply_eq_comp, map_neg]
  have hγ_inv :
      cs.geometricRepresentation (cs.simple s) β ∈ cs.rootInversions (cs.simple s * w) :=
    hγ_eq ▸ cs.shortInversions_subset_rootInversions _
      (cs.rightDescentRoots_subset_shortInversions _ hγR)
  have hγ_pos := cs.rootInversions_subset_posGeometricRoots _ hγ_inv
  have hβ_ne : β ≠ Finsupp.single s 1 := fun heq ↦
    lt_asymm (cs.mem_posGeometricRoots.mp hγ_pos).2 <| by
      rw [heq, cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self]
      exact neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots s)).2
  -- Step 2: Bound `B(α_s, β) > -1` since `α_s ∉ rootInversions (s * w)` cannot dominate `s(β)`
  have hnot_s : Finsupp.single s (1 : ℝ) ∉ cs.rootInversions (cs.simple s * w) := by
    rw [cs.single_mem_rootInversions_iff_isLeftDescent, cs.isLeftDescent_iff,
      cs.simple_mul_simple_cancel_left]
    omega
  have hform_γ_lt : M.geometricForm (Finsupp.single s 1)
      (cs.geometricRepresentation (cs.simple s) β) < 1 := by
    by_contra hge
    exact hnot_s ((cs.dominates_iff_forall_mem_rootInversions
      (cs.single_mem_posGeometricRoots s) hγ_pos).mp
      ((cs.dominates_iff_rootDepth_le_and_one_le_geometricForm
        (cs.single_mem_posGeometricRoots s) hγ_pos).mpr
        ⟨by rw [cs.rootDepth_single]; exact Nat.zero_le _, not_lt.mp hge⟩) _ hγ_inv)
  have hform_β_gt : -1 < M.geometricForm (Finsupp.single s 1) β := by
    rw [cs.geometricForm_single_simple_action] at hform_γ_lt
    linarith
  -- Step 3: Apply the simple-reflection dominance-depth formula to deduce `domDepth (s(β)) ≤ m`
  rw [hγ_eq]
  refine cs.mem_smallRoots.mpr ⟨hγ_pos, ?_⟩
  by_cases h1 : 1 ≤ M.geometricForm (Finsupp.single s 1) β
  · have hdep_lt := cs.domDepth_simple_action_of_one_le hβ_pos hβ_ne h1
    omega
  · rw [cs.domDepth_simple_action_of_abs_lt_one hβ_pos hβ_ne
      (abs_lt.mpr ⟨hform_β_gt, not_le.mp h1⟩)]
    exact hβ_dep

/-- Closure of `cs.lowElems m` under bounded binary joins in the right weak order. -/
theorem rightWeakBddSup_mem_lowElems {m : ℕ} {a b : W}
    (ha : a ∈ cs.lowElems m) (hb : b ∈ cs.lowElems m)
    (h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z) :
    cs.rightWeakBddSup h ∈ cs.lowElems m := by
  -- Step 1: Pick `u ∈ {a, b}` with `u ≤_R z₀` and `¬ u ≤_R z₀ * s_r` for a right descent `r`
  set z₀ := cs.rightWeakBddSup h
  rw [cs.mem_lowElems_iff_rightDescentRoots_subset]
  intro γ hγR
  obtain ⟨r, hr, rfl⟩ := cs.mem_rightDescentRoots.mp hγR
  set z' := z₀ * cs.simple r
  have hz'_len : cs.length z' + 1 = cs.length z₀ := cs.isRightDescent_iff.mp hr
  have hnot_le : ¬ cs.RightWeakLE z₀ z' := fun hle ↦ by
    have hle_len := cs.rightWeakLE_iff.mp hle
    omega
  obtain ⟨u, hu_low, hu_le, hu_not_le⟩ :
      ∃ u, u ∈ cs.lowElems m ∧ cs.RightWeakLE u z₀ ∧ ¬ cs.RightWeakLE u z' := by
    by_cases haz' : cs.RightWeakLE a z'
    · exact ⟨b, hb, cs.le_rightWeakBddSup_right h, fun hbz' ↦
        hnot_le (cs.rightWeakBddSup_le h haz' hbz')⟩
    · exact ⟨a, ha, cs.le_rightWeakBddSup_left h, haz'⟩
  -- Step 2: Conclude `-z₀(α_r)` is a short inversion of `u`, hence lies in `smallRoots m`
  have hu_sub : cs.rootInversions u ⊆ cs.rootInversions z₀ :=
    cs.rightWeakLE_iff_rootInversions_subset.mp hu_le
  have hu_not_sub : ¬ cs.rootInversions u ⊆ cs.rootInversions z' := fun hsub ↦
    hu_not_le (cs.rightWeakLE_iff_rootInversions_subset.mpr hsub)
  have hγ_u : -cs.geometricRepresentation z₀ (Finsupp.single r 1) ∈ cs.rootInversions u := by
    by_contra hnot_γ
    refine hu_not_sub fun δ hδu ↦ ?_
    have hδz := hu_sub hδu
    rw [cs.rootInversions_eq_insert_of_isRightDescent hr] at hδz
    exact hδz.resolve_left fun heq ↦ hnot_γ (heq ▸ hδu)
  have hγ_short_u : -cs.geometricRepresentation z₀ (Finsupp.single r 1) ∈ cs.shortInversions u :=
    (cs.mem_shortInversions_iff_notMem_rootCone_sdiff hγ_u).mpr fun hcone ↦
      cs.notMem_rootCone_sdiff_of_mem_shortInversions
        (cs.rightDescentRoots_subset_shortInversions z₀ hγR)
        (cs.rootCone_mono (Set.sdiff_subset_sdiff_left hu_sub) hcone)
  exact cs.mem_lowElems_iff_shortInversions_subset.mp hu_low hγ_short_u

/-- **Dyer's Garside shadow theorem**: for every `m : ℕ`, the set `cs.lowElems m` of `m`-low
elements is a Garside shadow in `cs`. -/
theorem isGarsideShadow_lowElems (m : ℕ) : cs.IsGarsideShadow (cs.lowElems m) := by
  rw [cs.isGarsideShadow_iff_isLeftDescent]
  refine ⟨cs.one_mem_lowElems m, ?_, fun _ _ ha hb h ↦ cs.rightWeakBddSup_mem_lowElems ha hb h,
    fun _ hw _ hi ↦ cs.simple_mul_mem_lowElems_of_isLeftDescent hw hi⟩
  rintro _ ⟨i, rfl⟩
  exact cs.simple_mem_lowElems m i

/-- Suffix closure of `m`-low elements: if `w ∈ cs.lowElems m` and `cs.LeftWeakLE u w`, then
`u ∈ cs.lowElems m`. -/
theorem mem_lowElems_of_leftWeakLE {m : ℕ} {u w : W} (hw : w ∈ cs.lowElems m)
    (h : cs.LeftWeakLE u w) : u ∈ cs.lowElems m :=
  (cs.isGarsideShadow_lowElems m).mem_of_leftWeakLE hw h

/-- Any `m`-low element `u ∈ cs.lowElems m` with the same `m`-small inversions as `w` precedes `w`
in the right weak order. -/
theorem rightWeakLE_of_mem_lowElems_of_smallRootInversions_eq {m : ℕ} {u w : W}
    (hu : u ∈ cs.lowElems m) (h : cs.smallRootInversions m u = cs.smallRootInversions m w) :
    cs.RightWeakLE u w := by
  refine cs.rightWeakLE_iff_rootInversions_subset.mpr ?_
  calc
    cs.rootInversions u = cs.rootCone (cs.smallRootInversions m u) := cs.mem_lowElems.mp hu
    _ = cs.rootCone (cs.smallRootInversions m w) := by rw [h]
    _ ⊆ cs.rootCone (cs.rootInversions w) := cs.rootCone_mono Set.inter_subset_left
    _ = cs.rootInversions w := cs.rootCone_rootInversions w

/-- Every `w : W` admits a unique `m`-low representative `u ∈ cs.lowElems m` having the exact same
`m`-small inversion set `cs.smallRootInversions m u = cs.smallRootInversions m w`. -/
theorem existsUnique_mem_lowElems_smallRootInversions_eq (m : ℕ) (w : W) :
    ∃! u : W, u ∈ cs.lowElems m ∧ cs.smallRootInversions m u = cs.smallRootInversions m w := by
  classical
  have hex : ∃ n : ℕ, ∃ u : W, cs.length u = n ∧
      cs.smallRootInversions m u = cs.smallRootInversions m w := ⟨cs.length w, w, rfl, rfl⟩
  obtain ⟨u, _, hueq⟩ := Nat.find_spec hex
  have hu_low : u ∈ cs.lowElems m := by
    rw [cs.mem_lowElems_iff_rightDescentRoots_subset]
    intro γ hγR
    obtain ⟨r, hr, rfl⟩ := cs.mem_rightDescentRoots.mp hγR
    have hu'_lt : cs.length (u * cs.simple r) < Nat.find hex := by
      have hr_len := cs.isRightDescent_iff.mp hr
      omega
    by_contra hnot
    refine Nat.find_min hex hu'_lt ⟨u * cs.simple r, rfl, ?_⟩
    rw [← hueq, cs.smallRootInversions_def, cs.smallRootInversions_def,
      cs.rootInversions_eq_insert_of_isRightDescent hr]
    ext δ
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    exact ⟨fun ⟨hδ, hδs⟩ ↦ ⟨Or.inr hδ, hδs⟩,
      fun ⟨hδ, hδs⟩ ↦ ⟨hδ.resolve_left fun heq ↦ hnot (heq ▸ hδs), hδs⟩⟩
  exact ⟨u, ⟨hu_low, hueq⟩, fun _ ⟨hv, hveq⟩ ↦
    cs.injOn_smallRootInversions_lowElems m hv hu_low (hveq.trans hueq.symm)⟩

/-- **Invariance of `m`-small inversions under the Garside projection onto `cs.lowElems m`**:
projecting any `w : W` onto the Garside shadow `cs.lowElems m` preserves
`cs.smallRootInversions m` exactly. -/
@[simp, grind =]
theorem smallRootInversions_garsideProjection (m : ℕ) (w : W) :
    cs.smallRootInversions m (cs.garsideProjection (cs.isGarsideShadow_lowElems m) w) =
      cs.smallRootInversions m w := by
  set hG := cs.isGarsideShadow_lowElems m
  set p := cs.garsideProjection hG w
  have hsub₁ : cs.smallRootInversions m p ⊆ cs.smallRootInversions m w := by
    rw [cs.smallRootInversions_def, cs.smallRootInversions_def]
    exact Set.inter_subset_inter_left _
      (cs.rightWeakLE_iff_rootInversions_subset.mp (cs.garsideProjection_rightWeakLE hG w))
  obtain ⟨u, ⟨hu_low, hu_eq⟩, -⟩ := cs.existsUnique_mem_lowElems_smallRootInversions_eq m w
  have hu_le_p : cs.RightWeakLE u p := cs.le_garsideProjection_of_mem hG hu_low
    (cs.rightWeakLE_of_mem_lowElems_of_smallRootInversions_eq hu_low hu_eq)
  have hsub₂ : cs.smallRootInversions m w ⊆ cs.smallRootInversions m p := by
    rw [← hu_eq, cs.smallRootInversions_def, cs.smallRootInversions_def]
    exact Set.inter_subset_inter_left _ (cs.rightWeakLE_iff_rootInversions_subset.mp hu_le_p)
  exact Set.Subset.antisymm hsub₁ hsub₂

/-- For any `w : W`, `cs.garsideProjection (cs.isGarsideShadow_lowElems m) w` is characterized as
the unique element `u ∈ cs.lowElems m` having the same `m`-small inversions as `w`. -/
theorem garsideProjection_lowElems_eq_iff (m : ℕ) {w u : W} :
    cs.garsideProjection (cs.isGarsideShadow_lowElems m) w = u ↔
      u ∈ cs.lowElems m ∧ cs.smallRootInversions m u = cs.smallRootInversions m w :=
  ⟨fun h ↦ h ▸ ⟨cs.garsideProjection_mem (cs.isGarsideShadow_lowElems m) w,
      cs.smallRootInversions_garsideProjection m w⟩,
    fun ⟨hu_low, hu_eq⟩ ↦ cs.injOn_smallRootInversions_lowElems m
      (cs.garsideProjection_mem (cs.isGarsideShadow_lowElems m) w) hu_low
      ((cs.smallRootInversions_garsideProjection m w).trans hu_eq.symm)⟩

/-- When `B` is finite, `cs.lowElems m` is a finite Garside shadow for every `m : ℕ`. -/
theorem isGarsideShadow_and_finite_lowElems [Finite B] (m : ℕ) :
    cs.IsGarsideShadow (cs.lowElems m) ∧ (cs.lowElems m).Finite :=
  ⟨cs.isGarsideShadow_lowElems m, cs.finite_lowElems m⟩

/-- **Brink–Howlett regularity theorem**: for every finitely generated Coxeter system
(`[Finite B]`), the language `{ω : List B | cs.IsReduced ω}` of reduced words is regular,
recognized by the Garside shadow automaton on the finite Garside shadow `cs.lowElems 0` of
elementary (`0`-low) elements. -/
theorem isRegular_isReduced_of_finite [Finite B] :
    Language.IsRegular ({ω : List B | cs.IsReduced ω} : Language B) :=
  cs.isRegular_isReduced_of_finite_garsideShadow (cs.isGarsideShadow_lowElems 0)
    (cs.finite_lowElems 0)

/-- For every finitely generated Coxeter system (`[Finite B]`), the reduced-word Poincaré series
`cs.reducedWordSeries` is `ℕ`-rational (`PowerSeries.IsSemiringRational`). -/
theorem isSemiringRational_reducedWordSeries_of_finite [Finite B] :
    PowerSeries.IsSemiringRational cs.reducedWordSeries :=
  cs.isSemiringRational_reducedWordSeries (cs.isGarsideShadow_lowElems 0) (cs.finite_lowElems 0)

end ShortInversionDigraphAndLowElements

/-! ### Concrete non-vacuity witness on the infinite dihedral group -/

section Witnesses

/-- Concrete non-vacuity witness on the infinite dihedral Coxeter group `I₂(∞)`
(`CoxeterMatrix.infiniteDihedral`): for the non-low element `w = s₀ * s₁` at `m = 0`,
`α₀ = Finsupp.single 0 1` and `β = 2 • α₀ + α₁` satisfy `cs.ShortInvEdge w α₀ β` with
`cs.rootDepth α₀ < cs.rootDepth β`, `cs.lowElems 0` is a finite Garside shadow not containing `w`,
and the Garside projection of `w` onto `cs.lowElems 0` equals `s₀` while preserving `0`-small
inversions. -/
theorem shortInversionGraph_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let w := cs.simple 0 * cs.simple 1
    let α₀ : Fin 2 →₀ ℝ := Finsupp.single 0 1
    let β : Fin 2 →₀ ℝ := (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1
    Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
      cs.ShortInvEdge w α₀ β ∧ cs.rootDepth α₀ < cs.rootDepth β ∧ w ∉ cs.lowElems 0 ∧
      cs.IsGarsideShadow (cs.lowElems 0) ∧ (cs.lowElems 0).Finite ∧
      cs.garsideProjection (cs.isGarsideShadow_lowElems 0) w = cs.simple 0 ∧
      cs.smallRootInversions 0 (cs.garsideProjection (cs.isGarsideShadow_lowElems 0) w) =
        cs.smallRootInversions 0 w := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  let w := cs.simple 0 * cs.simple 1
  let α₀ : Fin 2 →₀ ℝ := Finsupp.single 0 1
  let α₁ : Fin 2 →₀ ℝ := Finsupp.single 1 1
  let β : Fin 2 →₀ ℝ := (2 : ℝ) • α₀ + α₁
  have hne01 : α₀ ≠ α₁ := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp [α₀, α₁] at h0
  have hne0β : α₀ ≠ β := fun h ↦ by
    have h1 := DFunLike.congr_fun h 1
    simp [α₀, α₁, β] at h1
  -- Step 1: Compute the length, descent roots, and action `s₀(α₁) = β = -w(α₁)`
  have hw_eq : w = cs.ofSignedLength 2 := by
    rw [show w = cs.simple 0 * cs.ofSignedLength (-1) by simp [w],
      cs.simple_zero_mul_ofSignedLength]
    norm_num
  have hlen_w : cs.length w = 2 := by
    rw [hw_eq, cs.length_ofSignedLength]
    decide
  have hL0 : cs.IsLeftDescent w 0 := cs.isLeftDescent_iff.mpr <| by
    rw [show cs.simple 0 * w = cs.simple 1 by simp [w, ← mul_assoc, cs.simple_mul_simple_self],
      cs.length_simple, hlen_w]
  have hR1 : cs.IsRightDescent w 1 := cs.isRightDescent_iff.mpr <| by
    rw [show w * cs.simple 1 = cs.simple 0 by simp [w, mul_assoc, cs.simple_mul_simple_self],
      cs.length_simple, hlen_w]
  have hs0α₁ : cs.geometricRepresentation (cs.simple 0) α₁ = β := by
    rw [cs.geometricRepresentation_simple]
    have hpair := CoxeterMatrix.infiniteDihedral.geometricReflection_apply_pair 0 1 0 1
    simp only [CoxeterMatrix.infiniteDihedral_apply, show (0 : Fin 2) ≠ 1 by decide,
      ↓reduceIte, zero_smul, one_smul, zero_add, sub_zero, Nat.cast_zero, div_zero,
      Real.cos_zero, mul_one] at hpair
    exact hpair
  have hwα₁ : -cs.geometricRepresentation w α₁ = β := by
    rw [show w = cs.simple 0 * cs.simple 1 from rfl, map_mul, mul_apply_eq_comp,
      cs.geometricRepresentation_simple 1,
      CoxeterMatrix.infiniteDihedral.geometricReflection_apply_single_self 1,
      map_neg, hs0α₁, neg_neg]
  -- Step 2: Establish the short inversion edge `α₀ →_w β`
  have hα₀L : α₀ ∈ cs.leftDescentRoots w := cs.mem_leftDescentRoots.mpr ⟨0, hL0, rfl⟩
  have hβR : β ∈ cs.rightDescentRoots w := cs.mem_rightDescentRoots.mpr ⟨1, hR1, hwα₁.symm⟩
  have hβpos : β ∈ cs.posGeometricRoots := cs.rootInversions_subset_posGeometricRoots w
    (cs.shortInversions_subset_rootInversions w
      (cs.rightDescentRoots_subset_shortInversions w hβR))
  have hM_eq : cs.maxDihedralSubgroup α₀ β = cs.parabolic {0, 1} :=
    (cs.eq_maxDihedralSubgroup_of_isMaxDihedral
      (cs.isMaxDihedralReflectionSubgroup_parabolic_pair (by decide : (0 : Fin 2) ≠ 1))
      (cs.mem_posSubRoots_parabolic_iff.mpr ⟨cs.single_mem_posGeometricRoots 0,
        fun k _ ↦ by fin_cases k <;> simp⟩)
      (cs.mem_posSubRoots_parabolic_iff.mpr ⟨hβpos,
        fun k _ ↦ by fin_cases k <;> simp⟩) hne0β).symm
  have hβ_notΔ : β ∉ cs.canonicalSimpleRoots (cs.maxDihedralSubgroup α₀ β) := by
    rw [hM_eq, cs.canonicalSimpleRoots_parabolic]
    rintro ⟨i, -, hi⟩
    have h0 := congrArg (fun f : Fin 2 →₀ ℝ ↦ f 0) hi
    fin_cases i <;> simp [α₀, α₁, β] at h0
  have hedge : cs.ShortInvEdge w α₀ β :=
    cs.shortInvEdge_of_notMem (cs.leftDescentRoots_subset_shortInversions w hα₀L)
      (cs.rightDescentRoots_subset_shortInversions w hβR) hne0β hβ_notΔ
  -- Step 3: Show `domDepth β = 1` so `w ∉ lowElems 0`
  have hform01 : CoxeterMatrix.infiniteDihedral.geometricForm α₀ α₁ = -1 := by
    simp [α₀, α₁, CoxeterMatrix.geometricForm_single_single, CoxeterMatrix.infiniteDihedral_apply]
  have hdep_β : cs.domDepth β = 1 := by
    rw [← hs0α₁]
    have h := cs.domDepth_simple_action_of_le_neg_one (cs.single_mem_posGeometricRoots 1)
      hne01.symm (by linarith [hform01])
    rwa [cs.domDepth_single] at h
  have hw_not_low0 : w ∉ cs.lowElems 0 := fun hw0 ↦ by
    have hle := (cs.mem_smallRoots.mp
      ((cs.mem_lowElems_iff_rightDescentRoots_subset 0 w).mp hw0 hβR)).2
    omega
  -- Step 4: Verify that the `0`-low Garside projection of `w` is `s₀`
  have hproj_eq : cs.garsideProjection (cs.isGarsideShadow_lowElems 0) w = cs.simple 0 := by
    rw [cs.garsideProjection_lowElems_eq_iff]
    refine ⟨cs.simple_mem_lowElems 0 0, ?_⟩
    have hnotR0 : ¬ cs.IsRightDescent (cs.simple 0) 1 := by
      rw [cs.isRightDescent_iff, show cs.simple 0 * cs.simple 1 = w from rfl, hlen_w,
        cs.length_simple]
      decide
    have hinv_w : cs.rootInversions w = insert β (cs.rootInversions (cs.simple 0)) := by
      rw [show w = cs.simple 0 * cs.simple 1 from rfl,
        cs.rootInversions_mul_simple_of_not_isRightDescent hnotR0, hs0α₁]
    rw [cs.smallRootInversions_def, cs.smallRootInversions_def, hinv_w]
    ext δ
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left ?_, h2⟩⟩
    rintro rfl
    have hle := (cs.mem_smallRoots.mp h2).2
    omega
  exact ⟨⟨1, cs.simple 0, (cs.simple_ne_one 0).symm⟩, hedge,
    cs.rootDepth_lt_of_shortInvEdge hedge, hw_not_low0,
    cs.isGarsideShadow_lowElems 0, cs.finite_lowElems 0, hproj_eq,
    cs.smallRootInversions_garsideProjection 0 w⟩

end Witnesses

end CoxeterSystem
