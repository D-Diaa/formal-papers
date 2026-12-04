module

public import PaperLib.GroupTheory.BassSerre.SegmentSplitting
public import PaperLib.GroupTheory.Pushout.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer

import PaperLib.GroupTheory.BassSerre.Axis

/-!
# Elliptic Conjugacy and Centralizer Reduction in Amalgamated Free Products

This module develops the Bass–Serre geometric theory of elliptic factor conjugacy, unique fixed
vertices, length-two conjugation trapping, and Barkauskas's centralizer reduction theorem for
amalgamated free products $A *_C B$ (`Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)`)
acting on their canonical segment Bass–Serre tree `Monoid.PushoutI.bassSerreGTree`, together with
universe-polymorphic transfer corollaries for arbitrary universal pushout squares of groups
`Group.IsPushoutSquare`:

1. **Incident-dart classification and dart-stabilizer conjugacy**:
   every dart with source `bassSerreLeftVertex` lies in the `A`-orbit of `bassSerreBaseDart`, every
   dart with source `bassSerreRightVertex` lies in the `B`-orbit of the reversed base dart, and
   every group element fixing any dart of the Bass–Serre tree is conjugate into the amalgamated
   subgroup `(Monoid.PushoutI.base φ).range`.
2. **Cross-factor elliptic conjugacy and length-two conjugation trapping**:
   if `a : A` and `b : B` have conjugate images in $A *_C B$, then `a` is conjugate in `A` to an
   element of `f.range` and `b` is conjugate in `B` to an element of `g.range` (the factor case of
   Magnus–Karrass–Solitar's conjugacy theorem); moreover, for any `a ∉ f.range` and any `b : B`,
   conjugating `of false a` into `(of false).range` by `of true b` forces `b ∈ g.range`.
3. **Unique fixed vertex, same-factor conjugacy, and Barkauskas's centralizer reduction**:
   when `a : A` is not conjugate in `A` to any element of `f.range`, `bassSerreLeftVertex` is the
   unique vertex fixed by `of false a`, no conjugate of `of false a` lies in `base φ`, any element
   conjugating `of false a` into `(of false).range` already belongs to `(of false).range`, same-side
   conjugacy in $A *_C B$ reduces to conjugacy in `A`, and
   `Subgroup.centralizer {of false a} = (Subgroup.centralizer {a}).map (of false)` (with symmetric
   results for `b : B`).
4. **Universal pushout transfers and sharpness witnesses**:
   direct `Group.IsPushoutSquare` corollaries across arbitrary group pushout squares along injective
   spans, paired with concrete positive and sharpness witnesses on $\mathbb{Z} * \mathbb{Z}$ and the
   Klein bottle amalgam $\mathbb{Z} *_{2\mathbb{Z}} \mathbb{Z}$.

## Main declarations

* `Monoid.PushoutI.exists_of_false_smul_baseDart_of_src_eq`,
  `Monoid.PushoutI.exists_of_true_smul_rev_baseDart_of_src_eq`,
  `Monoid.PushoutI.exists_conj_mem_base_of_smul_dart_eq`
* `Monoid.PushoutI.exists_conj_eq_left_of_smul_vertex_eq_of_ne`,
  `Monoid.PushoutI.exists_conj_eq_right_of_smul_vertex_eq_of_ne`,
  `Monoid.PushoutI.exists_conj_base_of_isConj_of_false_of_true`,
  `Monoid.PushoutI.mem_range_of_conj_of_false_mem`, `Monoid.PushoutI.mem_range_of_conj_of_true_mem`
* `Monoid.PushoutI.eq_bassSerreLeftVertex_of_smul_eq`,
  `Monoid.PushoutI.eq_bassSerreRightVertex_of_smul_eq`,
  `Monoid.PushoutI.not_isConj_base_of_not_isConj_in_left`,
  `Monoid.PushoutI.not_isConj_base_of_not_isConj_in_right`,
  `Monoid.PushoutI.mem_of_false_range_of_conj_mem`, `Monoid.PushoutI.mem_of_true_range_of_conj_mem`,
  `Monoid.PushoutI.isConj_of_false_iff`, `Monoid.PushoutI.isConj_of_true_iff`,
  `Monoid.PushoutI.centralizer_of_false_eq`, `Monoid.PushoutI.centralizer_of_true_eq`
* `Group.IsPushoutSquare.exists_conj_of_isConj_left_right`,
  `Group.IsPushoutSquare.not_conj_eq_of_not_isConj_in_left`,
  `Group.IsPushoutSquare.not_conj_eq_of_not_isConj_in_right`,
  `Group.IsPushoutSquare.mem_left_range_of_conj_mem`,
  `Group.IsPushoutSquare.mem_right_range_of_conj_mem`,
  `Group.IsPushoutSquare.isConj_left_iff`, `Group.IsPushoutSquare.isConj_right_iff`,
  `Group.IsPushoutSquare.centralizer_left_eq`, `Group.IsPushoutSquare.centralizer_right_eq`,
  `Group.IsPushoutSquare.mem_range_of_conj_left_mem`,
  `Group.IsPushoutSquare.mem_range_of_conj_right_mem`
* `Monoid.PushoutI.centralizer_and_not_isConj_freeProduct_int`,
  `Monoid.PushoutI.centralizer_ne_map_and_conj_mem_powTwo_int`
-/

public section

universe u u₁ u₂ w x

namespace Monoid.PushoutI

section BassSerreCentralizer
open TauCeti

variable {A B : Type w} {C : Type x} [Group A] [Group B] [Group C]
  {f : C →* A} {g : C →* B} {hf : Function.Injective f} {hg : Function.Injective g}

private def ofLeft (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    A →* Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) :=
  Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) (false : SerreGraph.segment.V)

private def ofRight (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    B →* Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) :=
  Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) (true : SerreGraph.segment.V)

private theorem injective_segmentMaps (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ b : SerreGraph.segment.V,
      Function.Injective (GraphOfGroups.segmentMaps f g hf hg b) := fun b ↦ by
  cases b <;> [rw [GraphOfGroups.segmentMaps_false]; rw [GraphOfGroups.segmentMaps_true]] <;>
    assumption

private theorem of_false_injective (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (ofLeft f g hf hg) :=
  Monoid.PushoutI.of_injective (injective_segmentMaps f g hf hg) (false : SerreGraph.segment.V)

private theorem of_true_injective (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (ofRight f g hf hg) :=
  Monoid.PushoutI.of_injective (injective_segmentMaps f g hf hg) (true : SerreGraph.segment.V)

private theorem of_false_eq_base (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) (c : C) :
    ofLeft f g hf hg (f c) = Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg) c :=
  let v₀ : SerreGraph.segment.V := false
  (congrArg (Monoid.PushoutI.of v₀)
    (DFunLike.congr_fun (GraphOfGroups.segmentMaps_false f g hf hg).symm c)).trans
    (Monoid.PushoutI.of_apply_eq_base (GraphOfGroups.segmentMaps f g hf hg) v₀ c)

private theorem of_true_eq_base (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) (c : C) :
    ofRight f g hf hg (g c) = Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg) c :=
  let v₁ : SerreGraph.segment.V := true
  (congrArg (Monoid.PushoutI.of v₁)
    (DFunLike.congr_fun (GraphOfGroups.segmentMaps_true f g hf hg).symm c)).trans
    (Monoid.PushoutI.of_apply_eq_base (GraphOfGroups.segmentMaps f g hf hg) v₁ c)

private theorem of_false_smul_leftVertex (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) (a : A) :
    ofLeft f g hf hg a • bassSerreLeftVertex f g hf hg = bassSerreLeftVertex f g hf hg :=
  MulAction.mem_stabilizer_iff.mp <| by rw [stabilizer_bassSerreLeftVertex]; exact ⟨a, rfl⟩

private theorem of_true_smul_rightVertex (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) (b : B) :
    ofRight f g hf hg b • bassSerreRightVertex f g hf hg = bassSerreRightVertex f g hf hg :=
  MulAction.mem_stabilizer_iff.mp <| by rw [stabilizer_bassSerreRightVertex]; exact ⟨b, rfl⟩

private theorem exists_eq_of_of_false_smul_baseDart {a : A}
    (ha : ofLeft f g hf hg a • bassSerreBaseDart f g hf hg = bassSerreBaseDart f g hf hg) :
    ∃ c : C, a = f c := by
  have hmem : ofLeft f g hf hg a ∈
      (Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg)).range := by
    rw [← stabilizer_bassSerreBaseDart]; exact MulAction.mem_stabilizer_iff.mpr ha
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, of_false_injective f g hf hg ((of_false_eq_base f g hf hg c).trans hc).symm⟩

private theorem exists_eq_of_of_true_smul_baseDart {b : B}
    (hb : ofRight f g hf hg b • bassSerreBaseDart f g hf hg = bassSerreBaseDart f g hf hg) :
    ∃ c : C, b = g c := by
  have hmem : ofRight f g hf hg b ∈
      (Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg)).range := by
    rw [← stabilizer_bassSerreBaseDart]; exact MulAction.mem_stabilizer_iff.mpr hb
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, of_true_injective f g hf hg ((of_true_eq_base f g hf hg c).trans hc).symm⟩

/-! ### Incident-dart classification and dart-stabilizer conjugacy -/

/-- Every dart of `Monoid.PushoutI.bassSerreGTree f g hf hg` whose source is
`bassSerreLeftVertex f g hf hg` lies in the `A`-orbit of `bassSerreBaseDart f g hf hg`. -/
theorem exists_of_false_smul_baseDart_of_src_eq {d : (bassSerreGTree f g hf hg).E}
    (hd : (bassSerreGTree f g hf hg).src d = bassSerreLeftVertex f g hf hg) :
    ∃ a : A,
      Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a •
        bassSerreBaseDart f g hf hg = d := by
  let T := bassSerreGTree f g hf hg
  let e₀ := bassSerreBaseDart f g hf hg
  rcases GTree.exists_smul_dart_or_rev_of_pretransitive e₀ d with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hx : x ∈ MulAction.stabilizer
        (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg))
        (bassSerreLeftVertex f g hf hg) := by
      rw [MulAction.mem_stabilizer_iff, ← bassSerreGTree_src_baseDart, ← T.src_smul, hd,
        bassSerreGTree_src_baseDart]
    rw [stabilizer_bassSerreLeftVertex] at hx
    obtain ⟨a, rfl⟩ := hx; exact ⟨a, rfl⟩
  · have hsrc : x • T.tgt e₀ = T.src e₀ := by
      rw [← T.src_rev, ← T.src_smul, hd, bassSerreGTree_src_baseDart]
    have hinv : x⁻¹ • T.src e₀ = T.tgt e₀ := by rw [← hsrc, inv_smul_smul]
    exact absurd hinv (GTree.IsSegmentAction.smul_src_ne_tgt x⁻¹ e₀)

/-- Every dart of `Monoid.PushoutI.bassSerreGTree f g hf hg` whose source is
`bassSerreRightVertex f g hf hg` lies in the `B`-orbit of the reversed base dart
`(bassSerreGTree f g hf hg).rev (bassSerreBaseDart f g hf hg)`. -/
theorem exists_of_true_smul_rev_baseDart_of_src_eq {d : (bassSerreGTree f g hf hg).E}
    (hd : (bassSerreGTree f g hf hg).src d = bassSerreRightVertex f g hf hg) :
    ∃ b : B,
      Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b •
        (bassSerreGTree f g hf hg).rev (bassSerreBaseDart f g hf hg) = d := by
  let T := bassSerreGTree f g hf hg
  let e₀ := bassSerreBaseDart f g hf hg
  rcases GTree.exists_smul_dart_or_rev_of_pretransitive e₀ d with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hsrc : x • T.src e₀ = T.tgt e₀ := by
      rw [← T.src_smul, hd, bassSerreGTree_tgt_baseDart]
    exact absurd hsrc (GTree.IsSegmentAction.smul_src_ne_tgt x e₀)
  · have hx : x ∈ MulAction.stabilizer
        (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg))
        (bassSerreRightVertex f g hf hg) := by
      rw [MulAction.mem_stabilizer_iff, ← bassSerreGTree_tgt_baseDart, ← T.src_rev,
        ← T.src_smul, hd, ← bassSerreGTree_tgt_baseDart, T.src_rev]
    rw [stabilizer_bassSerreRightVertex] at hx
    obtain ⟨b, rfl⟩ := hx; exact ⟨b, rfl⟩

/-- Any element `x` of `Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)` fixing some dart of
`bassSerreGTree f g hf hg` is conjugate into the amalgamated subgroup
`(Monoid.PushoutI.base _).range`. -/
theorem exists_conj_mem_base_of_smul_dart_eq
    {x : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)}
    {d : (bassSerreGTree f g hf hg).E} (hxd : x • d = d) :
    ∃ y : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg), ∃ c : C,
      y * x * y⁻¹ = Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg) c := by
  let T := bassSerreGTree f g hf hg
  let e₀ := bassSerreBaseDart f g hf hg
  rcases GTree.exists_smul_dart_or_rev_of_pretransitive e₀ d with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have hz : (z⁻¹ * x * z) ∈ MulAction.stabilizer
        (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) e₀ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hxd, inv_smul_smul]
    rw [stabilizer_bassSerreBaseDart] at hz
    obtain ⟨c, hc⟩ := hz
    exact ⟨z⁻¹, c, by simpa only [inv_inv] using hc.symm⟩
  · have hrev : (z⁻¹ * x * z) • T.rev e₀ = T.rev e₀ := by
      rw [mul_smul, mul_smul, hxd, inv_smul_smul]
    have hz : (z⁻¹ * x * z) ∈ MulAction.stabilizer
        (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) e₀ := by
      rw [MulAction.mem_stabilizer_iff]
      simpa only [← T.rev_smul, T.rev_rev] using congrArg T.rev hrev
    rw [stabilizer_bassSerreBaseDart] at hz
    obtain ⟨c, hc⟩ := hz
    exact ⟨z⁻¹, c, by simpa only [inv_inv] using hc.symm⟩

/-! ### Cross-factor elliptic conjugacy and length-two conjugation trapping -/

private theorem exists_fixed_dart_src_eq_of_fixes_ne {G : Type*} [Group G] {T : GTree G}
    {g : G} {u v : T.V} (hgu : g • u = u) (hgv : g • v = v) (huv : u ≠ v) :
    ∃ d : T.E, T.src d = v ∧ g • d = d := by
  have aux : ∀ (p : T.Path u v), SerreGraph.Path.IsReduced T.toSerreGraph p →
      ∃ d : T.E, T.src d = v ∧ g • d = d := fun p hp ↦ by
    cases p with
    | nil => exact absurd rfl huv
    | @cons c _ q f =>
      have hf : g • f.1 = f.1 :=
        SerreGraph.Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action g) hgu hgv hp (by simp)
      exact ⟨T.rev f.1, by rw [T.src_rev, f.2.2], by rw [← T.rev_smul, hf]⟩
  exact aux (T.isTree.reducedPath u v) (T.isTree.reducedPath_isReduced u v)

/-- If `of false a` fixes a vertex `v` of `bassSerreGTree f g hf hg` distinct from
`bassSerreLeftVertex f g hf hg`, then `a` is conjugate in `A` to an element of `f.range`. -/
theorem exists_conj_eq_left_of_smul_vertex_eq_of_ne {a : A} {v : (bassSerreGTree f g hf hg).V}
    (hv : Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a • v = v)
    (hne : v ≠ bassSerreLeftVertex f g hf hg) :
    ∃ a' : A, ∃ c : C, a' * a * a'⁻¹ = f c := by
  obtain ⟨d, hd_src, hd_fix⟩ := exists_fixed_dart_src_eq_of_fixes_ne hv
    (of_false_smul_leftVertex f g hf hg a) hne
  obtain ⟨a₁, rfl⟩ := exists_of_false_smul_baseDart_of_src_eq hd_src
  change ofLeft f g hf hg a • (ofLeft f g hf hg a₁ • bassSerreBaseDart f g hf hg) =
    ofLeft f g hf hg a₁ • bassSerreBaseDart f g hf hg at hd_fix
  have hfix₀ : ofLeft f g hf hg (a₁⁻¹ * a * a₁) • bassSerreBaseDart f g hf hg =
      bassSerreBaseDart f g hf hg := by
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, hd_fix, inv_smul_smul]
  obtain ⟨c, hc⟩ := exists_eq_of_of_false_smul_baseDart hfix₀
  exact ⟨a₁⁻¹, c, by simpa only [inv_inv] using hc⟩

/-- If `of true b` fixes a vertex `v` of `bassSerreGTree f g hf hg` distinct from
`bassSerreRightVertex f g hf hg`, then `b` is conjugate in `B` to an element of `g.range`. -/
theorem exists_conj_eq_right_of_smul_vertex_eq_of_ne {b : B} {v : (bassSerreGTree f g hf hg).V}
    (hv : Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b • v = v)
    (hne : v ≠ bassSerreRightVertex f g hf hg) :
    ∃ b' : B, ∃ c : C, b' * b * b'⁻¹ = g c := by
  let T := bassSerreGTree f g hf hg
  obtain ⟨d, hd_src, hd_fix⟩ := exists_fixed_dart_src_eq_of_fixes_ne hv
    (of_true_smul_rightVertex f g hf hg b) hne
  obtain ⟨b₁, rfl⟩ := exists_of_true_smul_rev_baseDart_of_src_eq hd_src
  change ofRight f g hf hg b • (ofRight f g hf hg b₁ • T.rev (bassSerreBaseDart f g hf hg)) =
    ofRight f g hf hg b₁ • T.rev (bassSerreBaseDart f g hf hg) at hd_fix
  have hrev₀ : ofRight f g hf hg (b₁⁻¹ * b * b₁) • T.rev (bassSerreBaseDart f g hf hg) =
      T.rev (bassSerreBaseDart f g hf hg) := by
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, hd_fix, inv_smul_smul]
  have hfix₀ : ofRight f g hf hg (b₁⁻¹ * b * b₁) • bassSerreBaseDart f g hf hg =
      bassSerreBaseDart f g hf hg := by
    simpa only [← T.rev_smul, T.rev_rev] using congrArg T.rev hrev₀
  obtain ⟨c, hc⟩ := exists_eq_of_of_true_smul_baseDart hfix₀
  exact ⟨b₁⁻¹, c, by simpa only [inv_inv] using hc⟩

/-- **Cross-Factor Elliptic Conjugacy Theorem** (Magnus–Karrass–Solitar factor case): if `a : A`
and `b : B` have conjugate images `of false a` and `of true b` in
`Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)`, then `a` is conjugate in `A` to an element
of `f.range` and `b` is conjugate in `B` to an element of `g.range`. -/
theorem exists_conj_base_of_isConj_of_false_of_true {a : A} {b : B}
    (h : IsConj
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a)
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b)) :
    (∃ a' : A, ∃ c : C, a' * a * a'⁻¹ = f c) ∧ (∃ b' : B, ∃ c : C, b' * b * b'⁻¹ = g c) := by
  obtain ⟨z, hz⟩ := isConj_iff.mp h
  change z * ofLeft f g hf hg a * z⁻¹ = ofRight f g hf hg b at hz
  refine ⟨?_, ?_⟩
  · have hfix : ofLeft f g hf hg a • (z⁻¹ • bassSerreRightVertex f g hf hg) =
        z⁻¹ • bassSerreRightVertex f g hf hg := by
      have hconj : z⁻¹ * ofRight f g hf hg b * z = ofLeft f g hf hg a := by rw [← hz]; group
      rw [← hconj, mul_smul, mul_smul, smul_inv_smul, of_true_smul_rightVertex]
    have hne : z⁻¹ • bassSerreRightVertex f g hf hg ≠ bassSerreLeftVertex f g hf hg := fun heq ↦ by
      have hsrc : z • (bassSerreGTree f g hf hg).src (bassSerreBaseDart f g hf hg) =
          (bassSerreGTree f g hf hg).tgt (bassSerreBaseDart f g hf hg) := by
        rw [bassSerreGTree_src_baseDart, bassSerreGTree_tgt_baseDart, ← heq, smul_inv_smul]
      exact GTree.IsSegmentAction.smul_src_ne_tgt z (bassSerreBaseDart f g hf hg) hsrc
    exact exists_conj_eq_left_of_smul_vertex_eq_of_ne hfix hne
  · have hfix : ofRight f g hf hg b • (z • bassSerreLeftVertex f g hf hg) =
        z • bassSerreLeftVertex f g hf hg := by
      rw [← hz, mul_smul, mul_smul, inv_smul_smul, of_false_smul_leftVertex]
    have hne : z • bassSerreLeftVertex f g hf hg ≠ bassSerreRightVertex f g hf hg := fun heq ↦ by
      rw [← bassSerreGTree_src_baseDart, ← bassSerreGTree_tgt_baseDart] at heq
      exact GTree.IsSegmentAction.smul_src_ne_tgt z (bassSerreBaseDart f g hf hg) heq
    exact exists_conj_eq_right_of_smul_vertex_eq_of_ne hfix hne

/-- **Length-Two Conjugation Trapping (Left Factor)**: for any `a : A` with `a ∉ f.range` and any
`b : B`, if conjugating `of false a` by `of true b` lands in `(of false).range`, then
`b ∈ g.range`. -/
theorem mem_range_of_conj_of_false_mem {a : A} (ha : a ∉ f.range) {b : B}
    (hconj :
      Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b *
        Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a *
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b)⁻¹ ∈
        MonoidHom.range (G := A)
          (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false)) :
    b ∈ g.range := by
  let T := bassSerreGTree f g hf hg; let e₀ := bassSerreBaseDart f g hf hg
  let v₀ := bassSerreLeftVertex f g hf hg; let v₁ := bassSerreRightVertex f g hf hg
  let xa := ofLeft f g hf hg a; let yb := ofRight f g hf hg b
  by_cases hrev : yb⁻¹ • T.rev e₀ = T.rev e₀
  · have h1 : yb⁻¹ • e₀ = e₀ := by
      simpa only [← T.rev_smul, T.rev_rev] using congrArg T.rev hrev
    obtain ⟨c, rfl⟩ := exists_eq_of_of_true_smul_baseDart (inv_smul_eq_iff.mp h1).symm
    exact ⟨c, rfl⟩
  · exfalso
    have hyb_v₁ : yb⁻¹ • v₁ = v₁ :=
      inv_smul_eq_iff.mpr (of_true_smul_rightVertex f g hf hg b).symm
    have hxa_v₀ : T.action xa • v₀ = v₀ := of_false_smul_leftVertex f g hf hg a
    have hxa_w : T.action xa • (yb⁻¹ • v₀) = yb⁻¹ • v₀ := by
      have hstab : (yb * xa * yb⁻¹) • v₀ = v₀ := by
        rw [← MulAction.mem_stabilizer_iff, stabilizer_bassSerreLeftVertex]; exact hconj
      change xa • (yb⁻¹ • v₀) = yb⁻¹ • v₀
      calc xa • (yb⁻¹ • v₀) = yb⁻¹ • ((yb * xa * yb⁻¹) • v₀) := by
            simp only [mul_smul, inv_smul_smul]
        _ = yb⁻¹ • v₀ := by rw [hstab]
    let f₀ : Quiver.Hom v₀ v₁ :=
      ⟨e₀, bassSerreGTree_src_baseDart f g hf hg, bassSerreGTree_tgt_baseDart f g hf hg⟩
    let f₁ : Quiver.Hom v₁ (yb⁻¹ • v₀) :=
      ⟨yb⁻¹ • T.rev e₀, by rw [T.src_smul, T.src_rev, bassSerreGTree_tgt_baseDart, hyb_v₁],
        by rw [T.tgt_smul, T.tgt_rev, bassSerreGTree_src_baseDart]⟩
    let P : T.Path v₀ (yb⁻¹ • v₀) := (Quiver.Path.nil.cons f₀).cons f₁
    have hP_red : SerreGraph.Path.IsReduced T.toSerreGraph P :=
      (SerreGraph.Path.isReduced_cons_cons T.toSerreGraph .nil f₀ f₁).mpr
        ⟨SerreGraph.Path.isReduced_toPath T.toSerreGraph f₀, hrev⟩
    have hxa_e₀ : xa • e₀ = e₀ :=
      SerreGraph.Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action xa) hxa_v₀ hxa_w hP_red
        (by simp [P, f₀])
    obtain ⟨c, rfl⟩ := exists_eq_of_of_false_smul_baseDart hxa_e₀
    exact ha ⟨c, rfl⟩

/-- **Length-Two Conjugation Trapping (Right Factor)**: for any `b : B` with `b ∉ g.range` and any
`a : A`, if conjugating `of true b` by `of false a` lands in `(of true).range`, then
`a ∈ f.range`. -/
theorem mem_range_of_conj_of_true_mem {b : B} (hb : b ∉ g.range) {a : A}
    (hconj :
      Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a *
        Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b *
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a)⁻¹ ∈
        MonoidHom.range (G := B)
          (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true)) :
    a ∈ f.range := by
  let T := bassSerreGTree f g hf hg; let e₀ := bassSerreBaseDart f g hf hg
  let v₀ := bassSerreLeftVertex f g hf hg; let v₁ := bassSerreRightVertex f g hf hg
  let xa := ofLeft f g hf hg a; let yb := ofRight f g hf hg b
  by_cases hrev : xa⁻¹ • e₀ = T.rev (T.rev e₀)
  · rw [T.rev_rev] at hrev
    obtain ⟨c, rfl⟩ := exists_eq_of_of_false_smul_baseDart (inv_smul_eq_iff.mp hrev).symm
    exact ⟨c, rfl⟩
  · exfalso
    have hxa_v₀ : xa⁻¹ • v₀ = v₀ :=
      inv_smul_eq_iff.mpr (of_false_smul_leftVertex f g hf hg a).symm
    have hyb_v₁ : T.action yb • v₁ = v₁ := of_true_smul_rightVertex f g hf hg b
    have hyb_w : T.action yb • (xa⁻¹ • v₁) = xa⁻¹ • v₁ := by
      have hstab : (xa * yb * xa⁻¹) • v₁ = v₁ := by
        rw [← MulAction.mem_stabilizer_iff, stabilizer_bassSerreRightVertex]; exact hconj
      change yb • (xa⁻¹ • v₁) = xa⁻¹ • v₁
      calc yb • (xa⁻¹ • v₁) = xa⁻¹ • ((xa * yb * xa⁻¹) • v₁) := by
            simp only [mul_smul, inv_smul_smul]
        _ = xa⁻¹ • v₁ := by rw [hstab]
    let g₀ : Quiver.Hom v₁ v₀ :=
      ⟨T.rev e₀, by rw [T.src_rev, bassSerreGTree_tgt_baseDart],
        by rw [T.tgt_rev, bassSerreGTree_src_baseDart]⟩
    let g₁ : Quiver.Hom v₀ (xa⁻¹ • v₁) :=
      ⟨xa⁻¹ • e₀, by rw [T.src_smul, bassSerreGTree_src_baseDart, hxa_v₀],
        by rw [T.tgt_smul, bassSerreGTree_tgt_baseDart]⟩
    let Q : T.Path v₁ (xa⁻¹ • v₁) := (Quiver.Path.nil.cons g₀).cons g₁
    have hQ_red : SerreGraph.Path.IsReduced T.toSerreGraph Q :=
      (SerreGraph.Path.isReduced_cons_cons T.toSerreGraph .nil g₀ g₁).mpr
        ⟨SerreGraph.Path.isReduced_toPath T.toSerreGraph g₀, hrev⟩
    have hyb_rev : yb • T.rev e₀ = T.rev e₀ :=
      SerreGraph.Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action yb) hyb_v₁ hyb_w hQ_red
        (by simp [Q, g₀])
    have hyb_e₀ : yb • e₀ = e₀ := by
      simpa only [← T.rev_smul, T.rev_rev] using congrArg T.rev hyb_rev
    obtain ⟨c, rfl⟩ := exists_eq_of_of_true_smul_baseDart hyb_e₀
    exact hb ⟨c, rfl⟩

/-! ### Unique fixed vertex, same-factor conjugacy, and Barkauskas's centralizer reduction -/

/-- If `a : A` is not conjugate in `A` to any element of `f.range`, then
`bassSerreLeftVertex f g hf hg` is the unique vertex of `bassSerreGTree f g hf hg` fixed by
`of false a`. -/
theorem eq_bassSerreLeftVertex_of_smul_eq {a : A}
    (hnc : ∀ (a' : A) (c : C), a' * a * a'⁻¹ ≠ f c) {v : (bassSerreGTree f g hf hg).V}
    (hv : Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a • v = v) :
    v = bassSerreLeftVertex f g hf hg := by
  by_contra hne
  obtain ⟨a', c, hc⟩ := exists_conj_eq_left_of_smul_vertex_eq_of_ne hv hne
  exact hnc a' c hc

/-- If `b : B` is not conjugate in `B` to any element of `g.range`, then
`bassSerreRightVertex f g hf hg` is the unique vertex of `bassSerreGTree f g hf hg` fixed by
`of true b`. -/
theorem eq_bassSerreRightVertex_of_smul_eq {b : B}
    (hnc : ∀ (b' : B) (c : C), b' * b * b'⁻¹ ≠ g c) {v : (bassSerreGTree f g hf hg).V}
    (hv : Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b • v = v) :
    v = bassSerreRightVertex f g hf hg := by
  by_contra hne
  obtain ⟨b', c, hc⟩ := exists_conj_eq_right_of_smul_vertex_eq_of_ne hv hne
  exact hnc b' c hc

/-- If `a : A` is not conjugate in `A` to any element of `f.range`, then `of false a` is not
conjugate in `Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)` to any amalgamated base
element `base φ c`. -/
theorem not_isConj_base_of_not_isConj_in_left {a : A}
    (hnc : ∀ (a' : A) (c : C), a' * a * a'⁻¹ ≠ f c)
    (x : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) (c : C) :
    x * Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a * x⁻¹ ≠
      Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg) c := by
  intro heq
  rw [← of_true_eq_base f g hf hg c] at heq
  obtain ⟨⟨a', c', hc'⟩, -⟩ :=
    exists_conj_base_of_isConj_of_false_of_true (isConj_iff.mpr ⟨x, heq⟩)
  exact hnc a' c' hc'

/-- If `b : B` is not conjugate in `B` to any element of `g.range`, then `of true b` is not
conjugate in `Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)` to any amalgamated base
element `base φ c`. -/
theorem not_isConj_base_of_not_isConj_in_right {b : B}
    (hnc : ∀ (b' : B) (c : C), b' * b * b'⁻¹ ≠ g c)
    (x : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) (c : C) :
    x * Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b * x⁻¹ ≠
      Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg) c := by
  intro heq
  rw [← of_false_eq_base f g hf hg c] at heq
  obtain ⟨-, ⟨b', c', hc'⟩⟩ :=
    exists_conj_base_of_isConj_of_false_of_true (isConj_iff.mpr ⟨x, heq⟩).symm
  exact hnc b' c' hc'

/-- If `a : A` is not conjugate in `A` to any element of `f.range`, then every `x` conjugating
`of false a` into `(of false).range` already belongs to `(of false).range`. -/
theorem mem_of_false_range_of_conj_mem {a : A}
    (hnc : ∀ (a' : A) (c : C), a' * a * a'⁻¹ ≠ f c)
    {x : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)}
    (hx : x * Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a * x⁻¹ ∈
      MonoidHom.range (G := A)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false)) :
    x ∈ MonoidHom.range (G := A)
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false) := by
  let v₀ := bassSerreLeftVertex f g hf hg
  have hconj_v₀ : (x * ofLeft f g hf hg a * x⁻¹) • v₀ = v₀ := by
    rw [← MulAction.mem_stabilizer_iff, stabilizer_bassSerreLeftVertex]; exact hx
  have hfix : ofLeft f g hf hg a • (x⁻¹ • v₀) = x⁻¹ • v₀ := by
    calc ofLeft f g hf hg a • (x⁻¹ • v₀)
        = x⁻¹ • ((x * ofLeft f g hf hg a * x⁻¹) • v₀) := by simp only [mul_smul, inv_smul_smul]
      _ = x⁻¹ • v₀ := by rw [hconj_v₀]
  have hx_inv : x⁻¹ • v₀ = v₀ := eq_bassSerreLeftVertex_of_smul_eq hnc hfix
  rw [← stabilizer_bassSerreLeftVertex, MulAction.mem_stabilizer_iff]
  calc x • v₀ = x • (x⁻¹ • v₀) := by rw [hx_inv]
    _ = v₀ := smul_inv_smul x v₀

/-- If `b : B` is not conjugate in `B` to any element of `g.range`, then every `x` conjugating
`of true b` into `(of true).range` already belongs to `(of true).range`. -/
theorem mem_of_true_range_of_conj_mem {b : B}
    (hnc : ∀ (b' : B) (c : C), b' * b * b'⁻¹ ≠ g c)
    {x : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)}
    (hx : x * Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b * x⁻¹ ∈
      MonoidHom.range (G := B)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true)) :
    x ∈ MonoidHom.range (G := B)
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true) := by
  let v₁ := bassSerreRightVertex f g hf hg
  have hconj_v₁ : (x * ofRight f g hf hg b * x⁻¹) • v₁ = v₁ := by
    rw [← MulAction.mem_stabilizer_iff, stabilizer_bassSerreRightVertex]; exact hx
  have hfix : ofRight f g hf hg b • (x⁻¹ • v₁) = x⁻¹ • v₁ := by
    calc ofRight f g hf hg b • (x⁻¹ • v₁)
        = x⁻¹ • ((x * ofRight f g hf hg b * x⁻¹) • v₁) := by simp only [mul_smul, inv_smul_smul]
      _ = x⁻¹ • v₁ := by rw [hconj_v₁]
  have hx_inv : x⁻¹ • v₁ = v₁ := eq_bassSerreRightVertex_of_smul_eq hnc hfix
  rw [← stabilizer_bassSerreRightVertex, MulAction.mem_stabilizer_iff]
  calc x • v₁ = x • (x⁻¹ • v₁) := by rw [hx_inv]
    _ = v₁ := smul_inv_smul x v₁

/-- Same-factor conjugacy reduction in `A`: if `a₁ : A` is not conjugate in `A` to any element of
`f.range`, then `of false a₁` and `of false a₂` are conjugate in $A *_C B$ if and only if `a₁` and
`a₂` are conjugate in `A`. -/
theorem isConj_of_false_iff {a₁ : A}
    (hnc : ∀ (a' : A) (c : C), a' * a₁ * a'⁻¹ ≠ f c) (a₂ : A) :
    IsConj
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a₁)
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a₂) ↔
      IsConj a₁ a₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ := isConj_iff.mp h
    obtain ⟨a', rfl⟩ := mem_of_false_range_of_conj_mem hnc ⟨a₂, hx.symm⟩
    change ofLeft f g hf hg a' * ofLeft f g hf hg a₁ * (ofLeft f g hf hg a')⁻¹ =
      ofLeft f g hf hg a₂ at hx
    exact isConj_iff.mpr
      ⟨a', of_false_injective f g hf hg (by simpa only [map_mul, map_inv] using hx)⟩
  · obtain ⟨a', ha'⟩ := isConj_iff.mp h
    refine isConj_iff.mpr ⟨ofLeft f g hf hg a', ?_⟩
    change ofLeft f g hf hg a' * ofLeft f g hf hg a₁ * (ofLeft f g hf hg a')⁻¹ =
      ofLeft f g hf hg a₂
    rw [← map_inv, ← map_mul, ← map_mul, ha']

/-- Same-factor conjugacy reduction in `B`: if `b₁ : B` is not conjugate in `B` to any element of
`g.range`, then `of true b₁` and `of true b₂` are conjugate in $A *_C B$ if and only if `b₁` and
`b₂` are conjugate in `B`. -/
theorem isConj_of_true_iff {b₁ : B}
    (hnc : ∀ (b' : B) (c : C), b' * b₁ * b'⁻¹ ≠ g c) (b₂ : B) :
    IsConj
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b₁)
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b₂) ↔
      IsConj b₁ b₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ := isConj_iff.mp h
    obtain ⟨b', rfl⟩ := mem_of_true_range_of_conj_mem hnc ⟨b₂, hx.symm⟩
    change ofRight f g hf hg b' * ofRight f g hf hg b₁ * (ofRight f g hf hg b')⁻¹ =
      ofRight f g hf hg b₂ at hx
    exact isConj_iff.mpr
      ⟨b', of_true_injective f g hf hg (by simpa only [map_mul, map_inv] using hx)⟩
  · obtain ⟨b', hb'⟩ := isConj_iff.mp h
    refine isConj_iff.mpr ⟨ofRight f g hf hg b', ?_⟩
    change ofRight f g hf hg b' * ofRight f g hf hg b₁ * (ofRight f g hf hg b')⁻¹ =
      ofRight f g hf hg b₂
    rw [← map_inv, ← map_mul, ← map_mul, hb']

/-- **Barkauskas's Centralizer Reduction Theorem (Left Factor)**: if `a : A` is not conjugate in `A`
to any element of `f.range`, then the centralizer of `of false a` in
`Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)` is the image under `of false` of
`Subgroup.centralizer {a}`. -/
theorem centralizer_of_false_eq {a : A}
    (hnc : ∀ (a' : A) (c : C), a' * a * a'⁻¹ ≠ f c) :
    Subgroup.centralizer
      {Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false a} =
      Subgroup.map (G := A)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false)
        (Subgroup.centralizer {a}) := by
  apply le_antisymm
  · intro x hx
    have hcomm : x * ofLeft f g hf hg a = ofLeft f g hf hg a * x :=
      Subgroup.mem_centralizer_singleton_iff.mp hx
    have hconj : x * ofLeft f g hf hg a * x⁻¹ = ofLeft f g hf hg a := by
      rw [hcomm, mul_inv_cancel_right]
    obtain ⟨a', rfl⟩ := mem_of_false_range_of_conj_mem hnc ⟨a, hconj.symm⟩
    change ofLeft f g hf hg a' * ofLeft f g hf hg a =
      ofLeft f g hf hg a * ofLeft f g hf hg a' at hcomm
    refine (Subgroup.mem_map (G := A)).mpr
      ⟨a', Subgroup.mem_centralizer_singleton_iff.mpr ?_, rfl⟩
    exact of_false_injective f g hf hg (by simpa only [map_mul] using hcomm)
  · exact (Set.image_singleton (f := ofLeft f g hf hg) (a := a)) ▸
      Subgroup.map_centralizer_le_centralizer_image {a} (ofLeft f g hf hg)

/-- **Barkauskas's Centralizer Reduction Theorem (Right Factor)**: if `b : B` is not conjugate in
`B` to any element of `g.range`, then the centralizer of `of true b` in
`Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)` is the image under `of true` of
`Subgroup.centralizer {b}`. -/
theorem centralizer_of_true_eq {b : B}
    (hnc : ∀ (b' : B) (c : C), b' * b * b'⁻¹ ≠ g c) :
    Subgroup.centralizer
      {Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true b} =
      Subgroup.map (G := B)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true)
        (Subgroup.centralizer {b}) := by
  apply le_antisymm
  · intro x hx
    have hcomm : x * ofRight f g hf hg b = ofRight f g hf hg b * x :=
      Subgroup.mem_centralizer_singleton_iff.mp hx
    have hconj : x * ofRight f g hf hg b * x⁻¹ = ofRight f g hf hg b := by
      rw [hcomm, mul_inv_cancel_right]
    obtain ⟨b', rfl⟩ := mem_of_true_range_of_conj_mem hnc ⟨b, hconj.symm⟩
    change ofRight f g hf hg b' * ofRight f g hf hg b =
      ofRight f g hf hg b * ofRight f g hf hg b' at hcomm
    refine (Subgroup.mem_map (G := B)).mpr
      ⟨b', Subgroup.mem_centralizer_singleton_iff.mpr ?_, rfl⟩
    exact of_true_injective f g hf hg (by simpa only [map_mul] using hcomm)
  · exact (Set.image_singleton (f := ofRight f g hf hg) (a := b)) ▸
      Subgroup.map_centralizer_le_centralizer_image {b} (ofRight f g hf hg)

end BassSerreCentralizer
end Monoid.PushoutI

/-! ### Universal pushout transfers on `Group.IsPushoutSquare` -/

namespace Group
section IsPushoutSquareCentralizer
open TauCeti

variable {G₀ : Type*} {G₁ : Type u₁} {G₂ : Type u₂} {G : Type u}
  [Group G₀] [Group G₁] [Group G₂] [Group G]
  {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}

private theorem exists_segmentPushoutEquiv
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) :
    ∃ (C' A' B' : Type (max u (max u₁ u₂))) (_ : Group C') (_ : Group A') (_ : Group B')
      (f' : C' →* A') (g' : C' →* B') (hf' : Function.Injective f') (hg' : Function.Injective g')
      (e₀ : G₀ ≃* C') (e₁ : G₁ ≃* A') (e₂ : G₂ ≃* B')
      (θ : Monoid.PushoutI (GraphOfGroups.segmentMaps f' g' hf' hg') ≃* G),
      (∀ c : G₀, f' (e₀ c) = e₁ (i₁ c)) ∧ (∀ c : G₀, g' (e₀ c) = e₂ (i₂ c)) ∧
      (∀ a : G₁,
        θ (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') false (e₁ a)) =
          j₁ a) ∧
      (∀ b : G₂,
        θ (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') true (e₂ b)) =
          j₂ b) := by
  let H₀ := i₁.range; let eH : G₀ ≃* H₀ := MonoidHom.ofInjective hi₁
  let e₀ : G₀ ≃* ULift.{max u u₂} H₀ := eH.trans MulEquiv.ulift.symm
  let e₁ : G₁ ≃* ULift.{max u u₂} G₁ := MulEquiv.ulift.symm
  let e₂ : G₂ ≃* ULift.{max u u₁} G₂ := MulEquiv.ulift.symm
  let eG : G ≃* ULift.{max u₁ u₂} G := MulEquiv.ulift.symm
  let f' : ULift.{max u u₂} H₀ →* ULift.{max u u₂} G₁ :=
    (e₁ : G₁ →* _).comp (H₀.subtype.comp (MulEquiv.ulift : ULift.{max u u₂} H₀ ≃* H₀))
  let g' : ULift.{max u u₂} H₀ →* ULift.{max u u₁} G₂ :=
    (e₂ : G₂ →* _).comp (i₂.comp (e₀.symm : _ →* G₀))
  have hf' : Function.Injective f' :=
    e₁.injective.comp (H₀.subtype_injective.comp MulEquiv.ulift.injective)
  have hg' : Function.Injective g' := e₂.injective.comp (hi₂.comp e₀.symm.injective)
  let j₁' : ULift.{max u u₂} G₁ →* ULift.{max u₁ u₂} G :=
    (eG : G →* _).comp (j₁.comp (e₁.symm : _ →* G₁))
  let j₂' : ULift.{max u u₁} G₂ →* ULift.{max u₁ u₂} G :=
    (eG : G →* _).comp (j₂.comp (e₂.symm : _ →* G₂))
  have hf_comm : (e₁ : G₁ →* _).comp i₁ = f'.comp (e₀ : G₀ →* _) := MonoidHom.ext fun _ ↦ rfl
  have hg_comm : (e₂ : G₂ →* _).comp i₂ = g'.comp (e₀ : G₀ →* _) :=
    MonoidHom.ext fun c ↦ congrArg e₂ (congrArg i₂ (e₀.symm_apply_apply c)).symm
  have hj₁_comm : (eG : G →* _).comp j₁ = j₁'.comp (e₁ : G₁ →* _) :=
    MonoidHom.ext fun a ↦ congrArg eG (congrArg j₁ (e₁.symm_apply_apply a)).symm
  have hj₂_comm : (eG : G →* _).comp j₂ = j₂'.comp (e₂ : G₂ →* _) :=
    MonoidHom.ext fun b ↦ congrArg eG (congrArg j₂ (e₂.symm_apply_apply b)).symm
  have h' : IsPushoutSquare.{max u (max u₁ u₂)} f' g' j₁' j₂' :=
    h.of_mulEquiv hf_comm hg_comm hj₁_comm hj₂_comm
  let v₀ : SerreGraph.segment.V := false; let v₁ : SerreGraph.segment.V := true
  let ιA' : ULift.{max u u₂} G₁ →* Monoid.PushoutI (GraphOfGroups.segmentMaps f' g' hf' hg') :=
    Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') v₀
  let ιB' : ULift.{max u u₁} G₂ →* Monoid.PushoutI (GraphOfGroups.segmentMaps f' g' hf' hg') :=
    Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') v₁
  have hp : IsPushoutSquare.{max u (max u₁ u₂)} f' g' ιA' ιB' := by
    refine ⟨MonoidHom.ext fun c ↦
        (Monoid.PushoutI.of_false_eq_base f' g' hf' hg' c).trans
          (Monoid.PushoutI.of_true_eq_base f' g' hf' hg' c).symm,
      fun {K} _ k₁ k₂ hcomm ↦ ?_⟩
    let k : ∀ b : SerreGraph.segment.V,
        (GraphOfGroups.segment f' g' hf' hg').vertexGroup b →* K := Bool.rec k₁ k₂
    have hk : ∀ b : SerreGraph.segment.V,
        (k b).comp (GraphOfGroups.segmentMaps f' g' hf' hg' b) = k₁.comp f' :=
      Bool.rec (by rw [GraphOfGroups.segmentMaps_false]; rfl)
        (by rw [GraphOfGroups.segmentMaps_true]; exact hcomm.w.symm)
    have hlift (b : SerreGraph.segment.V) :
        (Monoid.PushoutI.lift k (k₁.comp f') hk).comp (Monoid.PushoutI.of b) = k b :=
      MonoidHom.ext (Monoid.PushoutI.lift_of k _ hk)
    have : Nonempty SerreGraph.segment.V := ⟨v₀⟩
    exact ⟨Monoid.PushoutI.lift k (k₁.comp f') hk, ⟨hlift v₀, hlift v₁⟩,
      fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦ Monoid.PushoutI.hom_ext_nonempty
        (Bool.rec (hΨ₁.trans (hlift v₀).symm) (hΨ₂.trans (hlift v₁).symm))⟩
  let θ : Monoid.PushoutI (GraphOfGroups.segmentMaps f' g' hf' hg') ≃* G :=
    (hp.mulEquiv h').trans eG.symm
  refine ⟨ULift.{max u u₂} H₀, ULift.{max u u₂} G₁, ULift.{max u u₁} G₂,
    inferInstance, inferInstance, inferInstance, f', g', hf', hg', e₀, e₁, e₂, θ,
    fun _ ↦ rfl, fun c ↦ congrArg e₂ (congrArg i₂ (e₀.symm_apply_apply c)),
    fun a ↦ (congrArg eG.symm (hp.mulEquiv_apply_left h' (e₁ a))).trans
      ((eG.symm_apply_apply _).trans (congrArg j₁ (e₁.symm_apply_apply a))),
    fun b ↦ (congrArg eG.symm (hp.mulEquiv_apply_right h' (e₂ b))).trans
      ((eG.symm_apply_apply _).trans (congrArg j₂ (e₂.symm_apply_apply b)))⟩

/-- **Cross-Factor Elliptic Conjugacy for Universal Pushout Squares**: in any universal pushout
square of groups along injective span homomorphisms `i₁` and `i₂`, if `j₁ a` and `j₂ b` are
conjugate in `G`, then `a` is conjugate in `G₁` to an element of `i₁.range` and `b` is conjugate in
`G₂` to an element of `i₂.range`. -/
theorem IsPushoutSquare.exists_conj_of_isConj_left_right
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {a : G₁} {b : G₂} (hconj : IsConj (j₁ a) (j₂ b)) :
    (∃ a' : G₁, ∃ c : G₀, a' * a * a'⁻¹ = i₁ c) ∧
      (∃ b' : G₂, ∃ c : G₀, b' * b * b'⁻¹ = i₂ c) := by
  obtain ⟨C', A', B', _, _, _, f', g', hf', hg', e₀, e₁, e₂, θ, hf₀, hg₀, hθ₁, hθ₂⟩ :=
    exists_segmentPushoutEquiv h hi₁ hi₂
  let ιA' : A' →* Monoid.PushoutI (GraphOfGroups.segmentMaps f' g' hf' hg') :=
    Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') (false : SerreGraph.segment.V)
  let ιB' : B' →* Monoid.PushoutI (GraphOfGroups.segmentMaps f' g' hf' hg') :=
    Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') (true : SerreGraph.segment.V)
  obtain ⟨z, hz⟩ := isConj_iff.mp hconj
  have hconj' : IsConj (ιA' (e₁ a)) (ιB' (e₂ b)) := by
    refine isConj_iff.mpr ⟨θ.symm z, θ.injective ?_⟩
    rw [map_mul, map_mul, map_inv, θ.apply_symm_apply]
    exact (congrArg (fun u ↦ z * u * z⁻¹) (hθ₁ a)).trans (hz.trans (hθ₂ b).symm)
  obtain ⟨⟨a', c', ha'⟩, ⟨b', c'', hb'⟩⟩ :=
    Monoid.PushoutI.exists_conj_base_of_isConj_of_false_of_true hconj'
  refine ⟨⟨e₁.symm a', e₀.symm c', e₁.injective ?_⟩, ⟨e₂.symm b', e₀.symm c'', e₂.injective ?_⟩⟩
  · rw [map_mul, map_mul, map_inv, e₁.apply_symm_apply, ← hf₀, e₀.apply_symm_apply, ha']
  · rw [map_mul, map_mul, map_inv, e₂.apply_symm_apply, ← hg₀, e₀.apply_symm_apply, hb']

/-- In a universal pushout square of groups along injective span homomorphisms `i₁` and `i₂`, if
`a : G₁` is not conjugate in `G₁` to any element of `i₁.range`, then `j₁ a` is not conjugate in `G`
to any element `j₁ (i₁ c)` of the amalgamated subgroup. -/
theorem IsPushoutSquare.not_conj_eq_of_not_isConj_in_left
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {a : G₁} (hnc : ∀ (a' : G₁) (c : G₀), a' * a * a'⁻¹ ≠ i₁ c) (x : G) (c : G₀) :
    x * j₁ a * x⁻¹ ≠ j₁ (i₁ c) := by
  intro heq
  rw [h.isCommutingSquare.apply_eq c] at heq
  obtain ⟨⟨a', c', hc'⟩, -⟩ :=
    h.exists_conj_of_isConj_left_right hi₁ hi₂ (isConj_iff.mpr ⟨x, heq⟩)
  exact hnc a' c' hc'

/-- In a universal pushout square of groups along injective span homomorphisms `i₁` and `i₂`, if
`b : G₂` is not conjugate in `G₂` to any element of `i₂.range`, then `j₂ b` is not conjugate in `G`
to any element `j₂ (i₂ c)` of the amalgamated subgroup. -/
theorem IsPushoutSquare.not_conj_eq_of_not_isConj_in_right
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {b : G₂} (hnc : ∀ (b' : G₂) (c : G₀), b' * b * b'⁻¹ ≠ i₂ c) (x : G) (c : G₀) :
    x * j₂ b * x⁻¹ ≠ j₂ (i₂ c) :=
  h.symm.not_conj_eq_of_not_isConj_in_left hi₂ hi₁ hnc x c

/-- In a universal pushout square of groups along injective span homomorphisms `i₁` and `i₂`, if
`a : G₁` is not conjugate in `G₁` to any element of `i₁.range`, then any `x : G` conjugating
`j₁ a` into `j₁.range` belongs to `j₁.range`. -/
theorem IsPushoutSquare.mem_left_range_of_conj_mem
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {a : G₁} (hnc : ∀ (a' : G₁) (c : G₀), a' * a * a'⁻¹ ≠ i₁ c)
    {x : G} (hx : x * j₁ a * x⁻¹ ∈ j₁.range) :
    x ∈ j₁.range := by
  obtain ⟨C', A', B', _, _, _, f', g', hf', hg', e₀, e₁, _, θ, hf₀, _, hθ₁, _⟩ :=
    exists_segmentPushoutEquiv h hi₁ hi₂
  let ιA' : A' →* Monoid.PushoutI (GraphOfGroups.segmentMaps f' g' hf' hg') :=
    Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') (false : SerreGraph.segment.V)
  have hnc' : ∀ (a' : A') (c' : C'), a' * e₁ a * a'⁻¹ ≠ f' c' := fun a' c' heq ↦
    hnc (e₁.symm a') (e₀.symm c') <| e₁.injective <| by
      rw [map_mul, map_mul, map_inv, e₁.apply_symm_apply, ← hf₀, e₀.apply_symm_apply, heq]
  obtain ⟨a₂, ha₂⟩ := hx
  have hconj' : θ.symm x * ιA' (e₁ a) * (θ.symm x)⁻¹ ∈
      MonoidHom.range (G := A')
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') false) := by
    refine ⟨e₁ a₂, θ.injective ?_⟩
    change θ (ιA' (e₁ a₂)) = θ (θ.symm x * ιA' (e₁ a) * (θ.symm x)⁻¹)
    rw [map_mul, map_mul, map_inv, θ.apply_symm_apply]
    exact (hθ₁ a₂).trans (ha₂.trans (congrArg (fun u ↦ x * u * x⁻¹) (hθ₁ a).symm))
  obtain ⟨a', ha'⟩ := Monoid.PushoutI.mem_of_false_range_of_conj_mem hnc' hconj'
  refine ⟨e₁.symm a', ?_⟩
  have hx' : θ (ιA' (e₁ (e₁.symm a'))) = x := by
    rw [e₁.apply_symm_apply]
    exact (congrArg θ ha').trans (θ.apply_symm_apply x)
  exact (hθ₁ (e₁.symm a')).symm.trans hx'

/-- In a universal pushout square of groups along injective span homomorphisms `i₁` and `i₂`, if
`b : G₂` is not conjugate in `G₂` to any element of `i₂.range`, then any `x : G` conjugating
`j₂ b` into `j₂.range` belongs to `j₂.range`. -/
theorem IsPushoutSquare.mem_right_range_of_conj_mem
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {b : G₂} (hnc : ∀ (b' : G₂) (c : G₀), b' * b * b'⁻¹ ≠ i₂ c)
    {x : G} (hx : x * j₂ b * x⁻¹ ∈ j₂.range) :
    x ∈ j₂.range :=
  h.symm.mem_left_range_of_conj_mem hi₂ hi₁ hnc hx

private theorem injective_left_of_segmentPushoutEquiv
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) :
    Function.Injective j₁ := by
  obtain ⟨_, _, _, _, _, _, f', g', hf', hg', _, e₁, _, θ, _, _, hθ₁, _⟩ :=
    exists_segmentPushoutEquiv h hi₁ hi₂
  intro u v huv; apply e₁.injective
  apply Monoid.PushoutI.of_injective (φ := GraphOfGroups.segmentMaps f' g' hf' hg')
    (fun b ↦ by
      cases b <;> [rw [GraphOfGroups.segmentMaps_false]; rw [GraphOfGroups.segmentMaps_true]] <;>
        assumption)
    (false : SerreGraph.segment.V)
  exact θ.injective ((hθ₁ u).trans (huv.trans (hθ₁ v).symm))

/-- Same-factor conjugacy reduction on the left factor of a universal pushout square of groups: if
`a₁ : G₁` is not conjugate in `G₁` to any element of `i₁.range`, then `j₁ a₁` and `j₁ a₂` are
conjugate in `G` if and only if `a₁` and `a₂` are conjugate in `G₁`. -/
theorem IsPushoutSquare.isConj_left_iff
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {a₁ : G₁} (hnc : ∀ (a' : G₁) (c : G₀), a' * a₁ * a'⁻¹ ≠ i₁ c) (a₂ : G₁) :
    IsConj (j₁ a₁) (j₁ a₂) ↔ IsConj a₁ a₂ := by
  refine ⟨fun hconj ↦ ?_, fun hconj ↦ ?_⟩
  · obtain ⟨x, hx⟩ := isConj_iff.mp hconj
    obtain ⟨a', rfl⟩ := h.mem_left_range_of_conj_mem hi₁ hi₂ hnc ⟨a₂, hx.symm⟩
    have hj₁ := injective_left_of_segmentPushoutEquiv h hi₁ hi₂
    exact isConj_iff.mpr ⟨a', hj₁ (by simpa only [map_mul, map_inv] using hx)⟩
  · obtain ⟨a', ha'⟩ := isConj_iff.mp hconj
    exact isConj_iff.mpr ⟨j₁ a', by rw [← map_inv, ← map_mul, ← map_mul, ha']⟩

/-- Same-factor conjugacy reduction on the right factor of a universal pushout square of groups: if
`b₁ : G₂` is not conjugate in `G₂` to any element of `i₂.range`, then `j₂ b₁` and `j₂ b₂` are
conjugate in `G` if and only if `b₁` and `b₂` are conjugate in `G₂`. -/
theorem IsPushoutSquare.isConj_right_iff
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {b₁ : G₂} (hnc : ∀ (b' : G₂) (c : G₀), b' * b₁ * b'⁻¹ ≠ i₂ c) (b₂ : G₂) :
    IsConj (j₂ b₁) (j₂ b₂) ↔ IsConj b₁ b₂ :=
  h.symm.isConj_left_iff hi₂ hi₁ hnc b₂

/-- **Barkauskas's Centralizer Reduction for Universal Pushout Squares (Left Factor)**: in any
universal pushout square of groups along injective span homomorphisms `i₁` and `i₂`, if `a : G₁` is
not conjugate in `G₁` to any element of `i₁.range`, then
`Subgroup.centralizer {j₁ a} = (Subgroup.centralizer {a}).map j₁`. -/
theorem IsPushoutSquare.centralizer_left_eq
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {a : G₁} (hnc : ∀ (a' : G₁) (c : G₀), a' * a * a'⁻¹ ≠ i₁ c) :
    Subgroup.centralizer {j₁ a} = (Subgroup.centralizer {a}).map j₁ := by
  have hj₁ := injective_left_of_segmentPushoutEquiv h hi₁ hi₂
  apply le_antisymm
  · intro x hx
    have hcomm : x * j₁ a = j₁ a * x := Subgroup.mem_centralizer_singleton_iff.mp hx
    have hconj : x * j₁ a * x⁻¹ = j₁ a := by rw [hcomm, mul_inv_cancel_right]
    obtain ⟨a', rfl⟩ := h.mem_left_range_of_conj_mem hi₁ hi₂ hnc ⟨a, hconj.symm⟩
    refine Subgroup.mem_map.mpr ⟨a', Subgroup.mem_centralizer_singleton_iff.mpr ?_, rfl⟩
    exact hj₁ (by simpa only [map_mul] using hcomm)
  · simpa only [Set.image_singleton] using Subgroup.map_centralizer_le_centralizer_image {a} j₁

/-- **Barkauskas's Centralizer Reduction for Universal Pushout Squares (Right Factor)**: in any
universal pushout square of groups along injective span homomorphisms `i₁` and `i₂`, if `b : G₂` is
not conjugate in `G₂` to any element of `i₂.range`, then
`Subgroup.centralizer {j₂ b} = (Subgroup.centralizer {b}).map j₂`. -/
theorem IsPushoutSquare.centralizer_right_eq
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {b : G₂} (hnc : ∀ (b' : G₂) (c : G₀), b' * b * b'⁻¹ ≠ i₂ c) :
    Subgroup.centralizer {j₂ b} = (Subgroup.centralizer {b}).map j₂ :=
  h.symm.centralizer_left_eq hi₂ hi₁ hnc

/-- **Length-Two Conjugation Trapping for Universal Pushout Squares (Left Factor)**: in any
universal pushout square of groups along injective span homomorphisms `i₁` and `i₂`, for any
`a : G₁` with `a ∉ i₁.range` and any `b : G₂`, if `j₂ b * j₁ a * (j₂ b)⁻¹ ∈ j₁.range`, then
`b ∈ i₂.range`. -/
theorem IsPushoutSquare.mem_range_of_conj_left_mem
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {a : G₁} (ha : a ∉ i₁.range) {b : G₂}
    (hconj : j₂ b * j₁ a * (j₂ b)⁻¹ ∈ j₁.range) :
    b ∈ i₂.range := by
  obtain ⟨C', A', B', _, _, _, f', g', hf', hg', e₀, e₁, e₂, θ, hf₀, hg₀, hθ₁, hθ₂⟩ :=
    exists_segmentPushoutEquiv h hi₁ hi₂
  let ιA' : A' →* Monoid.PushoutI (GraphOfGroups.segmentMaps f' g' hf' hg') :=
    Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') (false : SerreGraph.segment.V)
  let ιB' : B' →* Monoid.PushoutI (GraphOfGroups.segmentMaps f' g' hf' hg') :=
    Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') (true : SerreGraph.segment.V)
  have ha' : e₁ a ∉ f'.range := fun ⟨c', hc'⟩ ↦ ha ⟨e₀.symm c', e₁.injective <| by
    rw [← hf₀, e₀.apply_symm_apply, hc']⟩
  obtain ⟨a₂, ha₂⟩ := hconj
  have hconj' : ιB' (e₂ b) * ιA' (e₁ a) * (ιB' (e₂ b))⁻¹ ∈
      MonoidHom.range (G := A')
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f' g' hf' hg') false) := by
    refine ⟨e₁ a₂, θ.injective ?_⟩
    change θ (ιA' (e₁ a₂)) = θ (ιB' (e₂ b) * ιA' (e₁ a) * (ιB' (e₂ b))⁻¹)
    rw [map_mul, map_mul, map_inv]
    exact (hθ₁ a₂).trans (ha₂.trans (by
      have ha1 : j₁ a = θ (ιA' (e₁ a)) := (hθ₁ a).symm
      have hb1 : j₂ b = θ (ιB' (e₂ b)) := (hθ₂ b).symm
      rw [ha1, hb1]))
  obtain ⟨c', hc'⟩ := Monoid.PushoutI.mem_range_of_conj_of_false_mem ha' hconj'
  refine ⟨e₀.symm c', e₂.injective ?_⟩
  rw [← hg₀, e₀.apply_symm_apply, hc']

/-- **Length-Two Conjugation Trapping for Universal Pushout Squares (Right Factor)**: in any
universal pushout square of groups along injective span homomorphisms `i₁` and `i₂`, for any
`b : G₂` with `b ∉ i₂.range` and any `a : G₁`, if `j₁ a * j₂ b * (j₁ a)⁻¹ ∈ j₂.range`, then
`a ∈ i₁.range`. -/
theorem IsPushoutSquare.mem_range_of_conj_right_mem
    (h : IsPushoutSquare.{max u (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {b : G₂} (hb : b ∉ i₂.range) {a : G₁}
    (hconj : j₁ a * j₂ b * (j₁ a)⁻¹ ∈ j₂.range) :
    a ∈ i₁.range :=
  h.symm.mem_range_of_conj_left_mem hi₂ hi₁ hb hconj

end IsPushoutSquareCentralizer
end Group

/-! ### Concrete non-vacuity and sharpness witnesses -/

namespace Monoid.PushoutI
section Witnesses
open TauCeti

/-- **Positive Non-Vacuity Witness on `Multiplicative ℤ ∗ Multiplicative ℤ`**: for the generator
`a₀ = Multiplicative.ofAdd 1` in the left factor and `b₀ = Multiplicative.ofAdd 1` in the right
factor of the free product amalgamated over `PUnit`, the centralizer of `of false a₀` equals the
left-factor range `(of false).range`, excludes `of true b₀`, and `of false a₀` is not conjugate to
`of true b₀`. -/
theorem centralizer_and_not_isConj_freeProduct_int :
    let f : PUnit.{1} →* Multiplicative ℤ := 1
    let hf : Function.Injective f := Function.injective_of_subsingleton _
    let φ := GraphOfGroups.segmentMaps f f hf hf
    let a₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    Subgroup.centralizer {Monoid.PushoutI.of (φ := φ) false a₀} =
        MonoidHom.range (G := Multiplicative ℤ) (Monoid.PushoutI.of (φ := φ) false) ∧
      Monoid.PushoutI.of (φ := φ) true a₀ ∉
        Subgroup.centralizer {Monoid.PushoutI.of (φ := φ) false a₀} ∧
      ¬ IsConj (Monoid.PushoutI.of (φ := φ) false a₀) (Monoid.PushoutI.of (φ := φ) true a₀) := by
  intro f hf φ a₀
  have ha₀_ne : a₀ ≠ 1 := fun h ↦
    one_ne_zero (Multiplicative.toAdd.congr_arg h : (1 : ℤ) = 0)
  have hnc : ∀ (a' : Multiplicative ℤ) (c : PUnit.{1}), a' * a₀ * a'⁻¹ ≠ f c := fun a' _ heq ↦ by
    rw [mul_comm a' a₀, mul_inv_cancel_right] at heq; exact ha₀_ne heq
  have hcent : Subgroup.centralizer {Monoid.PushoutI.of (φ := φ) false a₀} =
      MonoidHom.range (G := Multiplicative ℤ) (Monoid.PushoutI.of (φ := φ) false) := by
    rw [centralizer_of_false_eq hnc]
    have htop : Subgroup.centralizer {a₀} = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ Subgroup.mem_centralizer_singleton_iff.mpr (mul_comm x a₀)
    rw [htop]; ext x
    exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subgroup.mem_top y, hy⟩⟩
  refine ⟨hcent, ?_, fun hconj ↦ ?_⟩
  · rw [hcent]; intro hmem
    have hinf :
        MonoidHom.range (G := Multiplicative ℤ) (Monoid.PushoutI.of (φ := φ) false) ⊓
          MonoidHom.range (G := Multiplicative ℤ) (Monoid.PushoutI.of (φ := φ) true) =
        (Monoid.PushoutI.base φ).range :=
      Monoid.PushoutI.inf_of_range_eq_base_range (φ := φ) (injective_segmentMaps f f hf hf)
        (i := (false : SerreGraph.segment.V)) (j := (true : SerreGraph.segment.V))
        Bool.false_ne_true
    obtain ⟨c, hc⟩ : Monoid.PushoutI.of (φ := φ) true a₀ ∈ (Monoid.PushoutI.base φ).range :=
      hinf ▸ ⟨hmem, ⟨a₀, rfl⟩⟩
    exact ha₀_ne (of_true_injective f f hf hf ((of_true_eq_base f f hf hf c).trans hc).symm)
  · obtain ⟨⟨a', c, hc⟩, -⟩ := exists_conj_base_of_isConj_of_false_of_true hconj
    exact hnc a' c hc

/-- **Sharpness Witness on the Klein Bottle Amalgam $\mathbb{Z} *_{2\mathbb{Z}} \mathbb{Z}$**: when
`a = Multiplicative.ofAdd 2 ∈ f.range` (`a ≠ 1`) and `b = Multiplicative.ofAdd 1 ∉ g.range` along
the injective squaring span `f = g = powMonoidHom 2`, the non-conjugacy hypothesis of
`centralizer_of_false_eq` and the non-membership hypothesis of `mem_range_of_conj_of_false_mem` are
both strictly necessary: there exist injective `f = g = powMonoidHom 2` such that `a ≠ 1`,
`b ∉ f.range`, `Subgroup.centralizer {of false a} ≠ (Subgroup.centralizer {a}).map (of false)`, and
`of true b * of false a * (of true b)⁻¹ ∈ (of false).range`. -/
theorem centralizer_ne_map_and_conj_mem_powTwo_int :
    ∃ (hf : Function.Injective (powMonoidHom (α := Multiplicative ℤ) 2)),
      let f : Multiplicative ℤ →* Multiplicative ℤ := powMonoidHom 2
      let φ := GraphOfGroups.segmentMaps f f hf hf
      let a : Multiplicative ℤ := Multiplicative.ofAdd (2 : ℤ)
      let b : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
      a ≠ 1 ∧ b ∉ f.range ∧
        Subgroup.centralizer {Monoid.PushoutI.of (φ := φ) false a} ≠
          Subgroup.map (G := Multiplicative ℤ) (Monoid.PushoutI.of (φ := φ) false)
            (Subgroup.centralizer {a}) ∧
        Monoid.PushoutI.of (φ := φ) true b * Monoid.PushoutI.of (φ := φ) false a *
          (Monoid.PushoutI.of (φ := φ) true b)⁻¹ ∈
          MonoidHom.range (G := Multiplicative ℤ) (Monoid.PushoutI.of (φ := φ) false) := by
  have hf : Function.Injective (powMonoidHom (α := Multiplicative ℤ) 2) := fun x y h ↦ by
    apply Multiplicative.toAdd.injective
    have hadd : 2 * Multiplicative.toAdd x = 2 * Multiplicative.toAdd y := by
      simpa only [powMonoidHom_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] using
        congrArg Multiplicative.toAdd h
    omega
  refine ⟨hf, ?_⟩
  intro f φ a b
  have ha_ne : a ≠ 1 := fun h ↦ by
    have h0 : (2 : ℤ) = 0 := Multiplicative.toAdd.congr_arg h; omega
  have hb_notMem : b ∉ f.range := fun ⟨c, hc⟩ ↦ by
    have h1 : 2 * Multiplicative.toAdd c = 1 := by
      simpa only [f, b, powMonoidHom_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat,
        toAdd_ofAdd] using congrArg Multiplicative.toAdd hc
    omega
  have ha_eq : a = f b := Multiplicative.toAdd.injective <| by
    simp only [a, b, f, powMonoidHom_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, toAdd_ofAdd,
      mul_one]
  have h_of_eq : ofLeft f f hf hf a = ofRight f f hf hf a := by
    rw [ha_eq]; exact (of_false_eq_base f f hf hf b).trans (of_true_eq_base f f hf hf b).symm
  have hb_comm : ofRight f f hf hf b * ofLeft f f hf hf a =
      ofLeft f f hf hf a * ofRight f f hf hf b := by
    rw [h_of_eq, ← map_mul (ofRight f f hf hf), ← map_mul (ofRight f f hf hf), mul_comm]
  have hb_not_false : ofRight f f hf hf b ∉
      MonoidHom.range (G := Multiplicative ℤ) (Monoid.PushoutI.of (φ := φ) false) := fun hmem ↦ by
    have hinf :
        MonoidHom.range (G := Multiplicative ℤ) (Monoid.PushoutI.of (φ := φ) false) ⊓
          MonoidHom.range (G := Multiplicative ℤ) (Monoid.PushoutI.of (φ := φ) true) =
        (Monoid.PushoutI.base φ).range :=
      Monoid.PushoutI.inf_of_range_eq_base_range (φ := φ) (injective_segmentMaps f f hf hf)
        (i := (false : SerreGraph.segment.V)) (j := (true : SerreGraph.segment.V))
        Bool.false_ne_true
    obtain ⟨c, hc⟩ : ofRight f f hf hf b ∈ (Monoid.PushoutI.base φ).range :=
      hinf ▸ ⟨hmem, ⟨b, rfl⟩⟩
    exact hb_notMem ⟨c, of_true_injective f f hf hf ((of_true_eq_base f f hf hf c).trans hc)⟩
  refine ⟨ha_ne, hb_notMem, fun heq ↦ hb_not_false ?_, ?_⟩
  · have hmem_cent : ofRight f f hf hf b ∈
        Subgroup.centralizer {Monoid.PushoutI.of (φ := φ) false a} :=
      Subgroup.mem_centralizer_singleton_iff.mpr hb_comm
    rw [heq] at hmem_cent
    obtain ⟨a', -, ha'⟩ := (Subgroup.mem_map (G := Multiplicative ℤ)).mp hmem_cent
    exact ⟨a', ha'⟩
  · have hconj : ofRight f f hf hf b * ofLeft f f hf hf a * (ofRight f f hf hf b)⁻¹ =
        ofLeft f f hf hf a := by rw [hb_comm, mul_inv_cancel_right]
    exact ⟨a, hconj.symm⟩

end Witnesses
end Monoid.PushoutI

end
