/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Minimum Number of Acute Dihedral Angles in an `n`-Simplex (Klamkin–Pook–Leng)

This module establishes the Klamkin–Pook–Leng lower bound on the number of acute dihedral angles in
a nondegenerate `n`-simplex (`n ≥ 1`), together with the facet-incidence acute-angle criterion and
the Schläfli orthoscheme sharpness witness. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Affine.Simplex.acuteDihedralGraph`: simple graph on `Fin (n + 1)` joining facets with strictly
  acute interior dihedral angle (`< π / 2`).
- `Affine.Simplex.obtuseDihedralGraph`: simple graph on `Fin (n + 1)` joining facets with strictly
  obtuse interior dihedral angle (`> π / 2`).
- `Affine.Simplex.schlafliOrthoschemeVertices`, `Affine.Simplex.schlafliOrthoscheme`: canonical
  `n`-dimensional Schläfli orthoscheme in `EuclideanSpace ℝ (Fin n)`.

## Main results

- `Affine.Simplex.linearIndependent_barycentricGrad_ne`: linear independence of any proper subset
  of `n` barycentric gradients of an `n`-simplex.
- `Affine.Simplex.connected_acuteDihedralGraph`: connectivity of `s.acuteDihedralGraph`.
- `Affine.Simplex.card_acuteDihedralAngles_ge`,
  `Affine.Simplex.card_nonAcuteDihedralAngles_le`, `Affine.Simplex.card_obtuseDihedralAngles_le`:
  every `n`-simplex (`n ≥ 1`) has at least `n` acute dihedral angles and at most
  `C(n + 1, 2) - n` nonacute or strictly obtuse dihedral angles, with tetrahedral specialization
  `n = 3` (`Affine.Simplex.three_le_card_acuteDihedralAngles_three`,
  `Affine.Simplex.card_nonAcuteDihedralAngles_three_le_three`,
  `Affine.Simplex.card_obtuseDihedralAngles_three_le_three`).
- `Affine.Simplex.barycentricAffine_altitudeFoot_self`,
  `Affine.Simplex.barycentricAffine_altitudeFoot_of_ne`,
  `Affine.Simplex.exists_dihedralAngle_lt_pi_div_two_of_facet`: every facet of an `n`-simplex
  (`n ≥ 1`) makes an acute dihedral angle with at least one other facet.
- `Affine.Simplex.schlafliOrthoscheme_acuteDihedralGraph_eq_pathGraph`,
  `Affine.Simplex.card_acuteDihedralAngles_schlafliOrthoscheme`,
  `Affine.Simplex.exists_simplex_card_acuteDihedralAngles_eq`: the acute dihedral graph of
  `schlafliOrthoscheme n` is `SimpleGraph.pathGraph (n + 1)`, proving sharpness of the lower
  bound `n`.

## References

- M. Berger, *Geometry I*, Springer, 1987, `doi:10.1007/978-3-540-93815-6`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2013, `doi:10.1017/cbo9781139003858`.
- I. J. Schoenberg, *Remarks to Maurice Fréchet's article "Sur la définition axiomatique d'une
  classe d'espaces distanciés vectoriellement applicable sur l'espace de Hilbert"*, Ann. of Math.
  (1935), `doi:10.2307/1968654`.
- L. Gerber, *The orthocentric simplex as an extreme simplex*, Pacific J. Math. **56** (1975),
  97–111, `doi:10.2140/pjm.1975.56.97`.

## Tags

simplex, dihedral angle, acute angle, barycentric gradient, Schläfli orthoscheme
-/

public section

open scoped RealInnerProductSpace

namespace Affine.Simplex

/-! ### Acute dihedral graph, Klamkin–Pook–Leng lower bound, and facet criterion -/

section AcuteDihedralGraph

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Any proper subset of `n` barycentric gradients (omitting index `m`) of a nondegenerate
`n`-simplex (`n ≥ 1`) is linearly independent over `ℝ`. -/
theorem linearIndependent_barycentricGrad_ne {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (m : Fin (n + 1)) :
    LinearIndependent ℝ (fun i : {i : Fin (n + 1) // i ≠ m} ↦ s.barycentricGrad i.1) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
  have hinner := congrArg (fun v : V ↦ ⟪v, s.points k.1 -ᵥ s.points m⟫) hc
  rw [sum_inner, inner_zero_left] at hinner
  have hmk : m ≠ k.1 := k.2.symm
  have hsum :
      ∑ i : {i : Fin (n + 1) // i ≠ m},
          ⟪c i • s.barycentricGrad i.1, s.points k.1 -ᵥ s.points m⟫ = c k := by
    rw [Finset.sum_eq_single k]
    · simp [real_inner_smul_left, hmk]
    · intro i _ hik
      have hik' : i.1 ≠ k.1 := fun h ↦ hik (Subtype.ext h)
      simp [real_inner_smul_left, hik'.symm, i.2.symm]
    · intro hk_mem
      exact absurd (Finset.mem_univ k) hk_mem
  exact hsum.symm.trans hinner

/-- The acute dihedral graph of an `n`-simplex `s` (`n ≥ 1`): vertices are the facet indices
`Fin (n + 1)` and two distinct facets `i ≠ j` are adjacent iff their interior dihedral angle
is strictly acute (`s.dihedralAngle i j < π / 2`). -/
@[expose] noncomputable def acuteDihedralGraph {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    SimpleGraph (Fin (n + 1)) where
  Adj i j := i ≠ j ∧ s.dihedralAngle i j < Real.pi / 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (s.dihedralAngle_comm _ _).symm ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Affine.Simplex.acuteDihedralGraph`. -/
theorem acuteDihedralGraph_def {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    s.acuteDihedralGraph =
      { Adj := fun i j ↦ i ≠ j ∧ s.dihedralAngle i j < Real.pi / 2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (s.dihedralAngle_comm _ _).symm ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Two facet indices are adjacent in `s.acuteDihedralGraph` iff they are distinct and form an
acute dihedral angle (`< π / 2`). -/
@[simp, grind =]
theorem acuteDihedralGraph_adj {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i j : Fin (n + 1)) :
    s.acuteDihedralGraph.Adj i j ↔ i ≠ j ∧ s.dihedralAngle i j < Real.pi / 2 :=
  Iff.rfl

/-- Classical decidability of adjacency in `s.acuteDihedralGraph`. -/
noncomputable scoped instance instDecidableRelAcuteDihedralGraphAdj {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ P n) : DecidableRel s.acuteDihedralGraph.Adj :=
  Classical.decRel _

/-- Two facet indices are adjacent in the complement `s.acuteDihedralGraphᶜ` iff they are distinct
and form a nonacute dihedral angle (`π / 2 ≤ s.dihedralAngle i j`). -/
@[grind =]
theorem compl_acuteDihedralGraph_adj {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i j : Fin (n + 1)) :
    s.acuteDihedralGraphᶜ.Adj i j ↔ i ≠ j ∧ Real.pi / 2 ≤ s.dihedralAngle i j := by
  simp only [SimpleGraph.compl_adj, acuteDihedralGraph_adj, not_and, not_lt]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩⟩

/-- The obtuse dihedral graph of an `n`-simplex `s` (`n ≥ 1`): two distinct facets `i ≠ j` are
adjacent iff their interior dihedral angle is strictly obtuse (`π / 2 < s.dihedralAngle i j`). -/
@[expose] noncomputable def obtuseDihedralGraph {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    SimpleGraph (Fin (n + 1)) where
  Adj i j := i ≠ j ∧ Real.pi / 2 < s.dihedralAngle i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (s.dihedralAngle_comm _ _).symm ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Affine.Simplex.obtuseDihedralGraph`. -/
theorem obtuseDihedralGraph_def {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    s.obtuseDihedralGraph =
      { Adj := fun i j ↦ i ≠ j ∧ Real.pi / 2 < s.dihedralAngle i j
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (s.dihedralAngle_comm _ _).symm ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Two facet indices are adjacent in `s.obtuseDihedralGraph` iff they are distinct and form a
strictly obtuse dihedral angle (`> π / 2`). -/
@[simp, grind =]
theorem obtuseDihedralGraph_adj {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i j : Fin (n + 1)) :
    s.obtuseDihedralGraph.Adj i j ↔ i ≠ j ∧ Real.pi / 2 < s.dihedralAngle i j :=
  Iff.rfl

/-- Classical decidability of adjacency in `s.obtuseDihedralGraph`. -/
noncomputable scoped instance instDecidableRelObtuseDihedralGraphAdj {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ P n) : DecidableRel s.obtuseDihedralGraph.Adj :=
  Classical.decRel _

/-- Every obtuse dihedral edge is nonacute, so `s.obtuseDihedralGraph ≤ s.acuteDihedralGraphᶜ`. -/
theorem obtuseDihedralGraph_le_compl_acuteDihedralGraph {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ P n) : s.obtuseDihedralGraph ≤ s.acuteDihedralGraphᶜ := by
  intro i j h
  rw [obtuseDihedralGraph_adj] at h
  rw [compl_acuteDihedralGraph_adj]
  exact ⟨h.1, h.2.le⟩

/-- If `π / 2 ≤ s.dihedralAngle i j`, then `0 ≤ ⟪s.barycentricGrad i, s.barycentricGrad j⟫`. -/
private lemma inner_barycentricGrad_nonneg_of_pi_div_two_le {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ P n) {i j : Fin (n + 1)} (h : Real.pi / 2 ≤ s.dihedralAngle i j) :
    0 ≤ ⟪s.barycentricGrad i, s.barycentricGrad j⟫ := by
  have hcos : Real.cos (s.dihedralAngle i j) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le h
      (le_trans (s.dihedralAngle_le_pi i j) (by linarith [Real.pi_pos]))
  rw [cos_dihedralAngle] at hcos
  have hden : 0 < ‖s.barycentricGrad i‖ * ‖s.barycentricGrad j‖ := by
    have hgi := norm_pos_iff.mpr (s.barycentricGrad_ne_zero i)
    have hgj := norm_pos_iff.mpr (s.barycentricGrad_ne_zero j)
    positivity
  by_contra! hlt
  linarith [div_pos (neg_pos.mpr hlt) hden]

/-- **Connectivity of the acute dihedral graph.** For every `n`-simplex `s` (`n ≥ 1`), the
graph on `Fin (n + 1)` joining pairs of facets with acute dihedral angle (`< π / 2`) is
connected. -/
theorem connected_acuteDihedralGraph {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    s.acuteDihedralGraph.Connected := by
  classical
  -- Step 1: Assume an unreachable vertex `m` exists and split vertices along the `0`-component `S`.
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨m, hm_not⟩ := hnot
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun j ↦ s.acuteDihedralGraph.Reachable 0 j)
  have h0S : (0 : Fin (n + 1)) ∈ S := by
    simp [S]
  have hmS : m ∉ S := by
    simpa [S] using hm_not
  have hnonneg : ∀ i ∈ S, ∀ j ∈ Sᶜ, 0 ≤ ⟪s.barycentricGrad i, s.barycentricGrad j⟫ := by
    intro i hi j hj
    have hiR : s.acuteDihedralGraph.Reachable 0 i := (Finset.mem_filter.mp hi).2
    have hjR : ¬ s.acuteDihedralGraph.Reachable 0 j := by
      simpa [S] using Finset.mem_compl.mp hj
    have hnotAdj : ¬ s.acuteDihedralGraph.Adj i j :=
      fun hadj ↦ hjR (hiR.trans hadj.reachable)
    have hij : i ≠ j := fun heq ↦ hjR (heq ▸ hiR)
    have hge : Real.pi / 2 ≤ s.dihedralAngle i j := by
      rw [acuteDihedralGraph_adj] at hnotAdj
      push Not at hnotAdj
      exact hnotAdj hij
    exact inner_barycentricGrad_nonneg_of_pi_div_two_le s hge
  -- Step 2: Show `v = ∑ i ∈ S, s.barycentricGrad i = 0` from `‖v‖ ^ 2 ≤ 0`.
  let v : V := ∑ i ∈ S, s.barycentricGrad i
  have hv_compl : v = -∑ j ∈ Sᶜ, s.barycentricGrad j := by
    have htot := Finset.sum_add_sum_compl S (fun i ↦ s.barycentricGrad i)
    rw [s.sum_barycentricGrad] at htot
    exact eq_neg_of_add_eq_zero_left htot
  have hnorm_sq : ‖v‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; rw [hv_compl]
    rw [inner_neg_right, neg_nonpos]
    dsimp [v]
    rw [sum_inner]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [inner_sum]
    exact Finset.sum_nonneg fun j hj ↦ hnonneg i hi j hj
  have hv0 : v = 0 := by
    have hsq0 : ‖v‖ ^ 2 = 0 := le_antisymm hnorm_sq (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  -- Step 3: Contradict linear independence of `{barycentricGrad i | i ≠ m}`.
  let c : {i : Fin (n + 1) // i ≠ m} → ℝ := fun i ↦ if i.1 ∈ S then 1 else 0
  have hc_sum : ∑ i : {i : Fin (n + 1) // i ≠ m}, c i • s.barycentricGrad i.1 = 0 := by
    have hsum_eq :
        ∑ i : {i : Fin (n + 1) // i ≠ m}, c i • s.barycentricGrad i.1 =
          ∑ i ∈ S, s.barycentricGrad i := by
      simp_rw [c, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Subtype.ext h
      · intro i hi
        refine ⟨⟨i, fun him ↦ hmS (him ▸ hi)⟩, ?_, rfl⟩
        simp [hi]
      · intro _ _
        rfl
    exact hsum_eq.trans hv0
  have h0m : (0 : Fin (n + 1)) ≠ m := fun h0 ↦ hmS (h0 ▸ h0S)
  have hc0 := Fintype.linearIndependent_iff.mp (linearIndependent_barycentricGrad_ne s m)
    c hc_sum ⟨0, h0m⟩
  simp [c, h0S] at hc0

/-- **Klamkin–Pook–Leng lower bound.** Every nondegenerate `n`-simplex (`n ≥ 1`) has at least `n`
acute dihedral angles. -/
theorem card_acuteDihedralAngles_ge {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    n ≤ s.acuteDihedralGraph.edgeFinset.card := by
  have h := s.connected_acuteDihedralGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at h
  omega

/-- Every nondegenerate `n`-simplex (`n ≥ 1`) has at most `C(n + 1, 2) - n` nonacute
(`≥ π / 2`) dihedral angles. -/
theorem card_nonAcuteDihedralAngles_le {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    s.acuteDihedralGraphᶜ.edgeFinset.card ≤ (n + 1).choose 2 - n := by
  classical
  have hcard :
      (s.acuteDihedralGraph ⊔ s.acuteDihedralGraphᶜ).edgeFinset.card =
        (n + 1).choose 2 := by
    have hiso : s.acuteDihedralGraph ⊔ s.acuteDihedralGraphᶜ ≃g (⊤ : SimpleGraph (Fin (n + 1))) :=
      ⟨Equiv.refl _, fun {i j} ↦ by simp [sup_compl_eq_top]⟩
    rw [hiso.card_edgeFinset_eq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  have hsum :
      s.acuteDihedralGraph.edgeFinset.card + s.acuteDihedralGraphᶜ.edgeFinset.card =
        (n + 1).choose 2 := by
    rw [← Finset.card_union_of_disjoint
        (SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right),
      ← SimpleGraph.edgeFinset_sup, hcard]
  have hge := s.card_acuteDihedralAngles_ge
  omega

/-- Every nondegenerate `n`-simplex (`n ≥ 1`) has at most `C(n + 1, 2) - n` strictly obtuse
(`> π / 2`) dihedral angles. -/
theorem card_obtuseDihedralAngles_le {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    s.obtuseDihedralGraph.edgeFinset.card ≤ (n + 1).choose 2 - n :=
  (Finset.card_le_card
      (SimpleGraph.edgeFinset_mono s.obtuseDihedralGraph_le_compl_acuteDihedralGraph)).trans
    s.card_nonAcuteDihedralAngles_le

/-- Every nondegenerate tetrahedron (`n = 3`) has at least `3` acute dihedral angles. -/
theorem three_le_card_acuteDihedralAngles_three (T : Affine.Simplex ℝ P 3) :
    3 ≤ T.acuteDihedralGraph.edgeFinset.card :=
  T.card_acuteDihedralAngles_ge

/-- Every nondegenerate tetrahedron (`n = 3`) has at most `3` nonacute (`≥ π / 2`) dihedral
angles. -/
theorem card_nonAcuteDihedralAngles_three_le_three (T : Affine.Simplex ℝ P 3) :
    T.acuteDihedralGraphᶜ.edgeFinset.card ≤ 3 :=
  (T.card_nonAcuteDihedralAngles_le).trans (by decide)

/-- Every nondegenerate tetrahedron (`n = 3`) has at most `3` strictly obtuse (`> π / 2`)
dihedral angles. -/
theorem card_obtuseDihedralAngles_three_le_three (T : Affine.Simplex ℝ P 3) :
    T.obtuseDihedralGraph.edgeFinset.card ≤ 3 :=
  (T.card_obtuseDihedralAngles_le).trans (by decide)

/-- The `i`-th barycentric affine functional vanishes at the `i`-th altitude foot
`s.altitudeFoot i`. -/
theorem barycentricAffine_altitudeFoot_self {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) :
    s.barycentricAffine i (s.altitudeFoot i) = 0 := by
  rw [barycentricAffine_apply, vsub_self, inner_zero_right]

/-- For `j ≠ i`, the `j`-th barycentric affine functional evaluated at `s.altitudeFoot i` equals
`-(s.height i ^ 2) * ⟪s.barycentricGrad j, s.barycentricGrad i⟫`. -/
theorem barycentricAffine_altitudeFoot_of_ne {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    {i j : Fin (n + 1)} (hji : j ≠ i) :
    s.barycentricAffine j (s.altitudeFoot i) =
      -(s.height i ^ 2) * ⟪s.barycentricGrad j, s.barycentricGrad i⟫ := by
  have h1 : s.altitudeFoot i -ᵥ s.altitudeFoot j =
      (s.altitudeFoot i -ᵥ s.points i) + (s.points i -ᵥ s.altitudeFoot j) := by
    simp
  rw [barycentricAffine_apply, h1, inner_add_right]
  have h2 : ⟪s.barycentricGrad j, s.points i -ᵥ s.altitudeFoot j⟫ = 0 := by
    rw [inner_barycentricGrad_vsub_altitudeFoot, ite_eq_right_iff.mpr (fun h ↦ absurd h hji.symm)]
  have h3 : s.altitudeFoot i -ᵥ s.points i = -(s.height i ^ 2 • s.barycentricGrad i) := by
    rw [barycentricGrad_def, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (s.height_pos i).ne'),
      one_smul, neg_vsub_eq_vsub_rev]
  rw [h2, add_zero, h3, inner_neg_right, real_inner_smul_right, neg_mul]

/-- For every `n`-simplex `s` (`n ≥ 1`) and every facet index `i`, there exists another facet
`j ≠ i` such that the interior dihedral angle between facets `i` and `j` is strictly acute
(`< π / 2`). -/
theorem exists_dihedralAngle_lt_pi_div_two_of_facet {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    ∃ j : Fin (n + 1), j ≠ i ∧ s.dihedralAngle i j < Real.pi / 2 := by
  by_contra h
  push Not at h
  have hsum : ∑ j : Fin (n + 1), s.barycentricAffine j (s.altitudeFoot i) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      rw [s.barycentricAffine_altitudeFoot_self]
    · rw [s.barycentricAffine_altitudeFoot_of_ne hji]
      have hge : Real.pi / 2 ≤ s.dihedralAngle i j := h j hji
      have hinner : 0 ≤ ⟪s.barycentricGrad j, s.barycentricGrad i⟫ := by
        rw [real_inner_comm]
        exact inner_barycentricGrad_nonneg_of_pi_div_two_le s hge
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hinner
  have h1 : ∑ j : Fin (n + 1), s.barycentricAffine j (s.altitudeFoot i) = 1 :=
    s.sum_barycentricAffine (s.altitudeFoot i)
  linarith

end AcuteDihedralGraph

/-! ### Schläfli orthoscheme sharpness witness -/

section SchlafliOrthoscheme

/-- Coordinate projection functional `x ↦ x m` on `EuclideanSpace ℝ (Fin n)`. -/
private def coordProj {n : ℕ} (m : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  (LinearMap.proj m : (Fin n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

private lemma coordProj_apply {n : ℕ} (m : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordProj m x = x m :=
  rfl

/-- Inner product of two conditionally supported standard basis vectors in
`EuclideanSpace ℝ (Fin n)`. -/
private lemma inner_dite_single_dite_single {n : ℕ} {p q : Prop} [Decidable p] [Decidable q]
    (a : p → Fin n) (b : q → Fin n) :
    ⟪if h : p then EuclideanSpace.single (a h) (1 : ℝ) else 0,
      if h' : q then EuclideanSpace.single (b h') (1 : ℝ) else 0⟫ =
      if ∃ (h : p) (h' : q), a h = b h' then (1 : ℝ) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;>
    simp [hp, hq, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

/-- Vertices `v_k = ∑_{j < k} e_j` in `EuclideanSpace ℝ (Fin n)` of the canonical `n`-dimensional
Schläfli orthoscheme (`0 ≤ k ≤ n`). -/
@[expose] noncomputable def schlafliOrthoschemeVertices (n : ℕ) (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), EuclideanSpace.single j (1 : ℝ)

/-- Definitional unfolding of `Affine.Simplex.schlafliOrthoschemeVertices`. -/
theorem schlafliOrthoschemeVertices_def (n : ℕ) (k : Fin (n + 1)) :
    schlafliOrthoschemeVertices n k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val),
        EuclideanSpace.single j (1 : ℝ) :=
  rfl

/-- Coordinate evaluation of `schlafliOrthoschemeVertices`: the `m`-th coordinate of vertex `k`
is `1` if `m.val < k.val` and `0` otherwise. -/
@[simp, grind =]
theorem schlafliOrthoschemeVertices_apply (n : ℕ) (k : Fin (n + 1)) (m : Fin n) :
    schlafliOrthoschemeVertices n k m = if m.val < k.val then 1 else 0 := by
  rw [schlafliOrthoschemeVertices_def]
  have hcoord :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val),
          EuclideanSpace.single j (1 : ℝ)) m =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val),
          (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) m :=
    map_sum (coordProj m) _ _
  rw [hcoord]
  by_cases hm : m.val < k.val
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      simp [hjm]
    · intro hm_mem
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩) hm_mem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j.val < k.val := (Finset.mem_filter.mp hj).2
    have hjm : j ≠ m := fun heq ↦ hm (heq ▸ hjlt)
    simp [hjm]

/-- The `0`-th vertex of the Schläfli orthoscheme is the origin `0`. -/
@[simp, grind =]
theorem schlafliOrthoschemeVertices_zero (n : ℕ) :
    schlafliOrthoschemeVertices n 0 = 0 := by
  ext m
  simp

/-- The vertices of the canonical `n`-dimensional Schläfli orthoscheme are affinely independent. -/
theorem affineIndependent_schlafliOrthoschemeVertices (n : ℕ) :
    AffineIndependent ℝ (schlafliOrthoschemeVertices n) := by
  rw [affineIndependent_iff_linearIndependent_sub_zero]
  refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
  -- Step 1: Project the linear dependence relation onto each coordinate `r`.
  have heval (r : Fin n) : ∑ i : Fin n, c i * (if r.val ≤ i.val then (1 : ℝ) else 0) = 0 := by
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) hc
    have hproj :
        coordProj r (∑ i : Fin n,
            c i • (schlafliOrthoschemeVertices n i.succ - schlafliOrthoschemeVertices n 0)) =
          ∑ i : Fin n,
            c i * (schlafliOrthoschemeVertices n i.succ r - schlafliOrthoschemeVertices n 0 r) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, coordProj_apply, PiLp.sub_apply]
    change coordProj r (∑ i : Fin n,
        c i • (schlafliOrthoschemeVertices n i.succ - schlafliOrthoschemeVertices n 0)) =
      (0 : EuclideanSpace ℝ (Fin n)) r at hr
    rw [hproj, PiLp.zero_apply] at hr
    simpa [Nat.lt_succ_iff] using hr
  -- Step 2: Solve the upper-triangular system via backward differences `m` and `m + 1`.
  by_cases hm : m.val + 1 < n
  · let m' : Fin n := ⟨m.val + 1, hm⟩
    have hdiff := sub_eq_zero.mpr (Eq.trans (heval m) (heval m').symm)
    rw [← Finset.sum_sub_distrib] at hdiff
    have hsingle :
        ∑ i : Fin n,
            (c i * (if m.val ≤ i.val then (1 : ℝ) else 0) -
              c i * (if m'.val ≤ i.val then (1 : ℝ) else 0)) = c m := by
      rw [Finset.sum_eq_single m]
      · simp [m']
      · intro i _ him
        have him' : m.val ≠ i.val := fun h ↦ him (Fin.ext h).symm
        dsimp [m']
        by_cases hlt : m.val < i.val
        · have h1 : m.val ≤ i.val := hlt.le
          have h2 : m.val + 1 ≤ i.val := hlt
          simp [h1, h2]
        · have h1 : ¬ m.val ≤ i.val := by omega
          have h2 : ¬ m.val + 1 ≤ i.val := by omega
          simp [h1, h2]
      · intro hm_mem
        exact absurd (Finset.mem_univ m) hm_mem
    exact hsingle.symm.trans hdiff
  · have hm_last : ∀ i : Fin n, m.val ≤ i.val ↔ i = m := by
      intro i
      refine ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; rfl⟩
    have hm_eq := heval m
    simp_rw [hm_last] at hm_eq
    simpa using hm_eq

/-- The canonical `n`-dimensional Schläfli orthoscheme simplex in `EuclideanSpace ℝ (Fin n)` with
vertices `v_k = ∑_{j < k} e_j` (`0 ≤ k ≤ n`). -/
@[expose] noncomputable def schlafliOrthoscheme (n : ℕ) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n where
  points := schlafliOrthoschemeVertices n
  independent := affineIndependent_schlafliOrthoschemeVertices n

/-- Definitional unfolding of `Affine.Simplex.schlafliOrthoscheme`. -/
theorem schlafliOrthoscheme_def (n : ℕ) :
    schlafliOrthoscheme n =
      ⟨schlafliOrthoschemeVertices n, affineIndependent_schlafliOrthoschemeVertices n⟩ :=
  rfl

/-- Vertex evaluation for `Affine.Simplex.schlafliOrthoscheme`. -/
@[simp, grind =]
theorem schlafliOrthoscheme_points (n : ℕ) (k : Fin (n + 1)) :
    (schlafliOrthoscheme n).points k = schlafliOrthoschemeVertices n k :=
  rfl

/-- Exact formula for all barycentric gradients of `schlafliOrthoscheme n` (`n ≥ 1`):
`∇λ_0 = -e_0`, `∇λ_k = e_{k-1} - e_k` for `0 < k < n`, and `∇λ_n = e_{n-1}`. -/
theorem schlafliOrthoscheme_barycentricGrad {n : ℕ} [NeZero n] (k : Fin (n + 1)) :
    (schlafliOrthoscheme n).barycentricGrad k =
      (if h0 : 0 < k.val then EuclideanSpace.single ⟨k.val - 1, by omega⟩ (1 : ℝ) else 0) -
        if hn : k.val < n then EuclideanSpace.single ⟨k.val, hn⟩ (1 : ℝ) else 0 := by
  let v : EuclideanSpace ℝ (Fin n) :=
    (if h0 : 0 < k.val then EuclideanSpace.single ⟨k.val - 1, by omega⟩ (1 : ℝ) else 0) -
      if hn : k.val < n then EuclideanSpace.single ⟨k.val, hn⟩ (1 : ℝ) else 0
  symm
  refine (schlafliOrthoscheme n).barycentricGrad_eq_of_inner_vsub k ?_ ?_
  · -- Step 1: Show each standard basis vector `e_i`, hence `v`, lies in the edge-vector span.
    rw [← span_edgeVecs_eq_vectorSpan]
    have he_mem (i : Fin n) :
        EuclideanSpace.single i (1 : ℝ) ∈
          Submodule.span ℝ (Set.range fun j : Fin n ↦
            (schlafliOrthoscheme n).points j.succ -ᵥ (schlafliOrthoscheme n).points 0) := by
      have hsucc : (schlafliOrthoscheme n).points i.succ -ᵥ (schlafliOrthoscheme n).points 0 ∈
          Submodule.span ℝ (Set.range fun j : Fin n ↦
            (schlafliOrthoscheme n).points j.succ -ᵥ (schlafliOrthoscheme n).points 0) :=
        Submodule.subset_span ⟨i, rfl⟩
      by_cases hi : i.val = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        have h0 :
            EuclideanSpace.single (0 : Fin n) (1 : ℝ) =
              (schlafliOrthoscheme n).points (0 : Fin n).succ -ᵥ
                (schlafliOrthoscheme n).points 0 := by
          ext m
          simp only [vsub_eq_sub, schlafliOrthoscheme_points, schlafliOrthoschemeVertices_zero,
            sub_zero, PiLp.single_apply, schlafliOrthoschemeVertices_apply, Fin.val_succ,
            Fin.val_zero, zero_add]
          by_cases hm : m = 0
          · subst hm; simp
          · have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
            have hlt : ¬ m.val < 1 := by omega
            simp [hm, hlt]
        rw [h0]
        exact hsucc
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
        let i' : Fin n := ⟨i.val - 1, by omega⟩
        have hsucc' :
            (schlafliOrthoscheme n).points i'.succ -ᵥ (schlafliOrthoscheme n).points 0 ∈
              Submodule.span ℝ (Set.range fun j : Fin n ↦
                (schlafliOrthoscheme n).points j.succ -ᵥ (schlafliOrthoscheme n).points 0) :=
          Submodule.subset_span ⟨i', rfl⟩
        have hsub :
            EuclideanSpace.single i (1 : ℝ) =
              ((schlafliOrthoscheme n).points i.succ -ᵥ (schlafliOrthoscheme n).points 0) -
                ((schlafliOrthoscheme n).points i'.succ -ᵥ (schlafliOrthoscheme n).points 0) := by
          ext m
          simp only [vsub_eq_sub, schlafliOrthoscheme_points, schlafliOrthoschemeVertices_zero,
            sub_zero, PiLp.sub_apply, PiLp.single_apply, schlafliOrthoschemeVertices_apply,
            Fin.val_succ, i']
          by_cases hm : m = i
          · subst hm
            have hnot : ¬ m.val < m.val - 1 + 1 := by omega
            simp [hnot]
          · have hneq : m.val ≠ i.val := fun h ↦ hm (Fin.ext h)
            by_cases h1 : m.val < i.val + 1
            · have h2 : m.val < i.val - 1 + 1 := by omega
              simp [hm, h1, h2]
            · have h2 : ¬ m.val < i.val - 1 + 1 := by omega
              simp [hm, h1, h2]
        rw [hsub]
        exact Submodule.sub_mem _ hsucc hsucc'
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs with h0
      · exact he_mem _
      · exact Submodule.zero_mem _
    · split_ifs with hn
      · exact he_mem _
      · exact Submodule.zero_mem _
  · -- Step 2: Check `⟪v, v_a -ᵥ v_b⟫ = δ_{a,k} - δ_{b,k}` via `⟪v, v_m⟫`.
    intro a b
    have hpt (m : Fin (n + 1)) :
        ⟪v, (schlafliOrthoscheme n).points m⟫ =
          (if m = k then (1 : ℝ) else 0) - (if k.val = 0 then 1 else 0) := by
      have h1 :
          ⟪if h0 : 0 < k.val then EuclideanSpace.single ⟨k.val - 1, by omega⟩ (1 : ℝ) else 0,
            (schlafliOrthoscheme n).points m⟫ =
            if 0 < k.val ∧ k.val ≤ m.val then 1 else 0 := by
        by_cases h0 : 0 < k.val
        · rw [dite_eq_left h0]
          by_cases hle : k.val ≤ m.val
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h0, hle⟩ h)]
            simp [EuclideanSpace.inner_single_left, show k.val - 1 < m.val by omega]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hle)]
            simp [EuclideanSpace.inner_single_left, show ¬ k.val - 1 < m.val by omega]
        · rw [dite_eq_right h0, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h0), inner_zero_left]
      have h2 :
          ⟪if hn : k.val < n then EuclideanSpace.single ⟨k.val, hn⟩ (1 : ℝ) else 0,
            (schlafliOrthoscheme n).points m⟫ =
            if k.val < m.val then 1 else 0 := by
        by_cases hn : k.val < n
        · rw [dite_eq_left hn]
          simp [EuclideanSpace.inner_single_left]
        · rw [dite_eq_right hn]
          have hm : m.val ≤ n := Nat.lt_succ_iff.mp m.isLt
          have hnot : ¬ k.val < m.val := by omega
          simp [hnot]
      rw [show v = _ - _ from rfl, inner_sub_left, h1, h2]
      by_cases hk0 : k.val = 0
      · have hk_eq : k = 0 := Fin.ext hk0
        subst hk_eq
        simp only [Fin.val_zero, lt_self_iff_false, false_and, ↓reduceIte, zero_sub]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hpos : 0 < m.val := Nat.pos_of_ne_zero (fun h ↦ hm0 (Fin.ext h))
          simp [hm0, hpos]
      · have hpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        simp only [hpos, true_and, hk0, ↓reduceIte, sub_zero]
        by_cases hmk : m = k
        · subst hmk; simp
        · have hne : m.val ≠ k.val := fun h ↦ hmk (Fin.ext h)
          by_cases hle : k.val ≤ m.val
          · have hlt : k.val < m.val := lt_of_le_of_ne hle hne.symm
            simp [hle, hlt, hmk]
          · have hlt : ¬ k.val < m.val := by omega
            simp [hle, hlt, hmk]
    rw [vsub_eq_sub, inner_sub_right, hpt a, hpt b]
    ring

/-- The `0`-th barycentric gradient of `schlafliOrthoscheme n` (`n ≥ 1`) is `-e_0`. -/
theorem schlafliOrthoscheme_barycentricGrad_zero (n : ℕ) [NeZero n] :
    (schlafliOrthoscheme n).barycentricGrad 0 = -EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
  have hpos : (0 : ℕ) < n := NeZero.pos n
  rw [schlafliOrthoscheme_barycentricGrad 0]
  simp [hpos]

/-- For `0 < k.val < n`, the `k`-th barycentric gradient of `schlafliOrthoscheme n` is
`e_{k-1} - e_k`. -/
theorem schlafliOrthoscheme_barycentricGrad_of_pos_of_lt {n : ℕ} [NeZero n] {k : Fin (n + 1)}
    (hk0 : 0 < k.val) (hkn : k.val < n) :
    (schlafliOrthoscheme n).barycentricGrad k =
      EuclideanSpace.single ⟨k.val - 1, by omega⟩ (1 : ℝ) -
        EuclideanSpace.single ⟨k.val, hkn⟩ (1 : ℝ) := by
  rw [schlafliOrthoscheme_barycentricGrad k, dite_eq_left hk0, dite_eq_left hkn]

/-- The `n`-th barycentric gradient of `schlafliOrthoscheme n` (`n ≥ 1`) is `e_{n-1}`. -/
theorem schlafliOrthoscheme_barycentricGrad_last (n : ℕ) [NeZero n] :
    (schlafliOrthoscheme n).barycentricGrad (Fin.last n) =
      EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ (1 : ℝ) := by
  have hpos : (0 : ℕ) < n := NeZero.pos n
  rw [schlafliOrthoscheme_barycentricGrad (Fin.last n)]
  simp [hpos]

/-- Inner product of distinct barycentric gradients of `schlafliOrthoscheme n` (`n ≥ 1`): it
equals `-1` for consecutive facet indices (`|k - l| = 1`) and `0` otherwise. -/
theorem schlafliOrthoscheme_inner_barycentricGrad_of_ne {n : ℕ} [NeZero n]
    {k l : Fin (n + 1)} (hkl : k ≠ l) :
    ⟪(schlafliOrthoscheme n).barycentricGrad k, (schlafliOrthoscheme n).barycentricGrad l⟫ =
      if k.val + 1 = l.val ∨ l.val + 1 = k.val then -1 else 0 := by
  rw [schlafliOrthoscheme_barycentricGrad k, schlafliOrthoscheme_barycentricGrad l]
  have hk_ne : k.val ≠ l.val := fun h ↦ hkl (Fin.ext h)
  have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hl_le : l.val ≤ n := Nat.lt_succ_iff.mp l.isLt
  have h11 :
      ⟪if h0 : 0 < k.val then EuclideanSpace.single (⟨k.val - 1, by omega⟩ : Fin n) (1 : ℝ) else 0,
        if h0' : 0 < l.val then
          EuclideanSpace.single (⟨l.val - 1, by omega⟩ : Fin n) (1 : ℝ) else 0⟫ =
        0 := by
    rw [inner_dite_single_dite_single, ite_eq_right]
    rintro ⟨h0, h0', heq⟩
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  have h12 :
      ⟪if h0 : 0 < k.val then EuclideanSpace.single (⟨k.val - 1, by omega⟩ : Fin n) (1 : ℝ) else 0,
        if hn' : l.val < n then EuclideanSpace.single (⟨l.val, hn'⟩ : Fin n) (1 : ℝ) else 0⟫ =
        if l.val + 1 = k.val then (1 : ℝ) else 0 := by
    rw [inner_dite_single_dite_single]
    congr 1
    refine propext ⟨fun ⟨_, _, heq⟩ ↦ ?_, fun hcon ↦ ?_⟩
    · have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    · refine ⟨by omega, by omega, Fin.ext (by dsimp; omega)⟩
  have h21 :
      ⟪if hn : k.val < n then EuclideanSpace.single (⟨k.val, hn⟩ : Fin n) (1 : ℝ) else 0,
        if h0' : 0 < l.val then
          EuclideanSpace.single (⟨l.val - 1, by omega⟩ : Fin n) (1 : ℝ) else 0⟫ =
        if k.val + 1 = l.val then (1 : ℝ) else 0 := by
    rw [inner_dite_single_dite_single]
    congr 1
    refine propext ⟨fun ⟨_, _, heq⟩ ↦ ?_, fun hcon ↦ ?_⟩
    · have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    · refine ⟨by omega, by omega, Fin.ext (by dsimp; omega)⟩
  have h22 :
      ⟪if hn : k.val < n then EuclideanSpace.single (⟨k.val, hn⟩ : Fin n) (1 : ℝ) else 0,
        if hn' : l.val < n then EuclideanSpace.single (⟨l.val, hn'⟩ : Fin n) (1 : ℝ) else 0⟫ =
        0 := by
    rw [inner_dite_single_dite_single, ite_eq_right]
    rintro ⟨_, _, heq⟩
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h11, h12, h21, h22]
  by_cases hkl1 : k.val + 1 = l.val <;> by_cases hlk1 : l.val + 1 = k.val
  · omega
  · simp [hkl1, hlk1]
  · simp [hkl1, hlk1]
  · simp [hkl1, hlk1]

/-- In `schlafliOrthoscheme n`, non-consecutive distinct facets `k, l` (`|k - l| ≠ 1`) meet at a
right dihedral angle `π / 2`. -/
theorem schlafliOrthoscheme_dihedralAngle_eq_pi_div_two {n : ℕ} [NeZero n]
    {k l : Fin (n + 1)} (hkl : k ≠ l) (hnot : k.val + 1 ≠ l.val)
    (hnot' : l.val + 1 ≠ k.val) :
    (schlafliOrthoscheme n).dihedralAngle k l = Real.pi / 2 := by
  have hcos : Real.cos ((schlafliOrthoscheme n).dihedralAngle k l) = Real.cos (Real.pi / 2) := by
    rw [cos_dihedralAngle, schlafliOrthoscheme_inner_barycentricGrad_of_ne hkl,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hnot, hnot'⟩)),
      neg_zero, zero_div, Real.cos_pi_div_two]
  refine Real.strictAntiOn_cos.injOn ?_ ?_ hcos
  · exact ⟨(schlafliOrthoscheme n).dihedralAngle_nonneg k l,
      (schlafliOrthoscheme n).dihedralAngle_le_pi k l⟩
  · exact ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- Two facets `k, l` of `schlafliOrthoscheme n` (`n ≥ 1`) are adjacent in `acuteDihedralGraph`
if and only if their indices are consecutive (`k.val + 1 = l.val ∨ l.val + 1 = k.val`). -/
@[grind =]
theorem schlafliOrthoscheme_acuteDihedralGraph_adj {n : ℕ} [NeZero n] (k l : Fin (n + 1)) :
    (schlafliOrthoscheme n).acuteDihedralGraph.Adj k l ↔
      k.val + 1 = l.val ∨ l.val + 1 = k.val := by
  rw [acuteDihedralGraph_adj]
  refine ⟨fun ⟨hkl, hlt⟩ ↦ ?_, fun hcon ↦ ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    have heq := schlafliOrthoscheme_dihedralAngle_eq_pi_div_two hkl hnot.1 hnot.2
    exact absurd heq hlt.ne
  · have hkl : k ≠ l := by
      intro heq
      subst heq
      omega
    refine ⟨hkl, ?_⟩
    have hcos_pos : 0 < Real.cos ((schlafliOrthoscheme n).dihedralAngle k l) := by
      rw [cos_dihedralAngle, schlafliOrthoscheme_inner_barycentricGrad_of_ne hkl,
        ite_eq_left_iff.mpr (fun h ↦ absurd hcon h)]
      have hden :
          0 < ‖(schlafliOrthoscheme n).barycentricGrad k‖ *
            ‖(schlafliOrthoscheme n).barycentricGrad l‖ := by
        have hgk := norm_pos_iff.mpr ((schlafliOrthoscheme n).barycentricGrad_ne_zero k)
        have hgl := norm_pos_iff.mpr ((schlafliOrthoscheme n).barycentricGrad_ne_zero l)
        positivity
      exact div_pos (by norm_num) hden
    have hlt : Real.cos (Real.pi / 2) < Real.cos ((schlafliOrthoscheme n).dihedralAngle k l) := by
      rwa [Real.cos_pi_div_two]
    exact (Real.strictAntiOn_cos.lt_iff_gt
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨(schlafliOrthoscheme n).dihedralAngle_nonneg k l,
        (schlafliOrthoscheme n).dihedralAngle_le_pi k l⟩).mp hlt

/-- The acute dihedral graph of `schlafliOrthoscheme n` (`n ≥ 1`) coincides with the path graph
`SimpleGraph.pathGraph (n + 1)`. -/
theorem schlafliOrthoscheme_acuteDihedralGraph_eq_pathGraph (n : ℕ) [NeZero n] :
    (schlafliOrthoscheme n).acuteDihedralGraph = SimpleGraph.pathGraph (n + 1) := by
  ext k l
  rw [schlafliOrthoscheme_acuteDihedralGraph_adj, SimpleGraph.pathGraph_adj]

/-- **Sharpness of Klamkin–Pook–Leng.** The `n`-dimensional Schläfli orthoscheme (`n ≥ 1`) has
exactly `n` acute dihedral angles. -/
theorem card_acuteDihedralAngles_schlafliOrthoscheme (n : ℕ) [NeZero n] :
    (schlafliOrthoscheme n).acuteDihedralGraph.edgeFinset.card = n := by
  classical
  have htree := SimpleGraph.isTree_pathGraph_add_one n
  have hcard := htree.card_edgeFinset
  have hiso :
      (schlafliOrthoscheme n).acuteDihedralGraph ≃g SimpleGraph.pathGraph (n + 1) :=
    ⟨Equiv.refl _, fun {k l} ↦ SimpleGraph.pathGraph_adj.trans
      (schlafliOrthoscheme_acuteDihedralGraph_adj k l).symm⟩
  rw [hiso.card_edgeFinset_eq]
  rw [Fintype.card_fin] at hcard
  omega

/-- Combined Klamkin–Pook–Leng theorem: every `n`-simplex (`n ≥ 1`) has at least `n` acute
dihedral angles, and there exists an `n`-simplex in `EuclideanSpace ℝ (Fin n)` with exactly `n`
acute dihedral angles. -/
theorem exists_simplex_card_acuteDihedralAngles_eq (n : ℕ) [NeZero n] :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      s.acuteDihedralGraph.edgeFinset.card = n :=
  ⟨schlafliOrthoscheme n, card_acuteDihedralAngles_schlafliOrthoscheme n⟩

end SchlafliOrthoscheme

end Affine.Simplex
