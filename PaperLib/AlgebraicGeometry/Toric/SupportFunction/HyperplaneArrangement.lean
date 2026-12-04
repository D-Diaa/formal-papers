module

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Projectivity

import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Central Rational Hyperplane Arrangement Fans

Given an integral lattice `i : N →+ V` and a finite family `M : Finset (N →+ ℤ)` of integral
characters separating points of `V`, the central hyperplanes `{v | m_ℝ(v) = 0}` (`m ∈ M`) cut `V`
into lattice-rational salient chamber cones `hyperplaneArrangementChamber hi M P` indexed by
nonnegative sign subsets `P ⊆ M`. Their faces form a complete finite toric fan
`hyperplaneArrangementFan hi M hspan`.

We prove that intersecting a lattice-rational cone with an integral linear half-space preserves
lattice rationality (`isLatticeRational_inf_dual_realCharacter`), construct the hyperplane
arrangement fan and prove its completeness and projectivity via the zonotope support function
`x ↦ -∑ m ∈ M, |m_ℝ(x)|` (`hyperplaneArrangementSupportFunction`,
`isProjective_hyperplaneArrangementFan`), establish sign-change invariance of the arrangement fan
(`hyperplaneArrangementFan_congr_sign`) and the half-space containment and subdivision criteria
(`exists_le_hyperplaneArrangementChamber_of_halfspace`,
`mem_hyperplaneArrangementFan_cones_of_halfspace`,
`isSubdivision_hyperplaneArrangementFan_of_halfspace`), and provide a concrete 2-dimensional
projective witness (`a2ArrangementFanFin2`).

## Main declarations

- `TauCeti.Toric.Fan.isLatticeRational_inf_dual_realCharacter`: lattice rationality under integral
  half-space intersection.
- `TauCeti.Toric.Fan.hyperplaneArrangementChamber`,
  `TauCeti.Toric.Fan.hyperplaneArrangementChamber_def`,
  `TauCeti.Toric.Fan.mem_hyperplaneArrangementChamber_iff`,
  `TauCeti.Toric.Fan.isToricCone_hyperplaneArrangementChamber`: chamber cones of a central rational
  hyperplane arrangement.
- `TauCeti.Toric.Fan.hyperplaneArrangementFan`,
  `TauCeti.Toric.Fan.mem_hyperplaneArrangementFan_cones`,
  `TauCeti.Toric.Fan.hyperplaneArrangementChamber_mem_cones`,
  `TauCeti.Toric.Fan.isComplete_hyperplaneArrangementFan`,
  `TauCeti.Toric.Fan.hyperplaneArrangementSupportFunction`,
  `TauCeti.Toric.Fan.isStrictlyUpperConvexOnMaximal_hyperplaneArrangementSupportFunction`,
  `TauCeti.Toric.Fan.isProjective_hyperplaneArrangementFan`: the hyperplane arrangement fan, its
  completeness, zonotope support function, and projectivity.
- `TauCeti.Toric.Fan.hyperplaneArrangementFan_congr_sign`,
  `TauCeti.Toric.Fan.exists_le_hyperplaneArrangementChamber_of_halfspace`,
  `TauCeti.Toric.Fan.mem_hyperplaneArrangementFan_cones_of_halfspace`,
  `TauCeti.Toric.Fan.isSubdivision_hyperplaneArrangementFan_of_halfspace`: sign-invariance and
  half-space containment / subdivision criteria.
- `TauCeti.Toric.Fan.a2ArrangementCharactersFin2`,
  `TauCeti.Toric.Fan.a2ArrangementCharactersFin2_span`,
  `TauCeti.Toric.Fan.a2ArrangementFanFin2`,
  `TauCeti.Toric.Fan.isProjective_a2ArrangementFanFin2`: concrete 2-dimensional `A₂` arrangement
  witness under standard Lean axioms.
-/

public section

namespace TauCeti.Toric.Fan

section HyperplaneArrangementFan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Intersecting a lattice-rational cone with an integral linear half-space `{v | 0 ≤ m_ℝ(v)}`
preserves lattice rationality. -/
theorem isLatticeRational_inf_dual_realCharacter (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (m : N →+ ℤ) :
    IsLatticeRational i
      (σ ⊓ PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        {hi.realCharacter m}) := by
  classical
  obtain ⟨s, rfl⟩ := isLatticeRational_iff.1 hσ
  have himg : i '' (s : Set N) = ((s.image i : Finset V) : Set V) := by simp
  rw [himg, ← Finset.hull_halfspaceGenerators (s.image i) (hi.realCharacter m)]
  have hmem_range : ∀ x ∈ Finset.halfspaceGenerators (s.image i) (hi.realCharacter m),
      ∃ n : N, i n = x := fun x hx ↦ by
    rcases Finset.mem_halfspaceGenerators_iff.1 hx with ⟨hxs, -⟩ | ⟨u, hu, v, hv, -, -, rfl⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxs
      exact ⟨a, rfl⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
      refine ⟨(-m b) • a + (m a) • b, ?_⟩
      rw [LinearMap.boundaryCombination_def, hi.realCharacter_apply, hi.realCharacter_apply,
        map_add, map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ (-m b) (i a),
        ← Int.cast_smul_eq_zsmul ℝ (m a) (i b), Int.cast_neg]
  let T := Finset.halfspaceGenerators (s.image i) (hi.realCharacter m)
  let t : Finset N := T.attach.image fun x ↦ (hmem_range x.1 x.2).choose
  have hT_eq : (T : Set V) = i '' (t : Set N) := by
    ext x
    simp only [Finset.mem_coe, Set.mem_image, t, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · intro hx
      exact ⟨(hmem_range x hx).choose, ⟨x, hx, rfl⟩, (hmem_range x hx).choose_spec⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [(hmem_range y hy).choose_spec]
  rw [hT_eq]
  exact isLatticeRational_hull_image i t

/-- The ambient space `⊤` is lattice-rational with respect to any integral lattice. -/
private lemma isLatticeRational_top (hi : IsIntegralLattice i) :
    IsLatticeRational i (⊤ : PointedCone ℝ V) := by
  classical
  let _ := hi.free
  let _ := hi.finite
  let b := Module.Free.chooseBasis ℤ N
  let s : Finset N := Finset.univ.image b ∪ Finset.univ.image (fun j ↦ -b j)
  refine isLatticeRational_iff.2 ⟨s, le_antisymm (fun v _ ↦ ?_) le_top⟩
  let c := hi.isBaseChange.basis b
  have hcb : ∀ j, c j = i (b j) := fun j ↦ by
    simpa [c] using hi.isBaseChange.basis_apply b j
  have hv : v = ∑ j, c.repr v j • i (b j) := by
    conv_lhs => rw [← c.sum_repr v]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcb j]
  rw [hv]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hj : 0 ≤ c.repr v j
  · exact PointedCone.smul_mem _ hj
      (PointedCone.subset_hull (R := ℝ) ⟨b j, by simp [s], rfl⟩)
  · have hj' : 0 ≤ -c.repr v j := by linarith
    have hterm : c.repr v j • i (b j) = (-c.repr v j) • i (-b j) := by
      rw [map_neg, smul_neg, neg_smul, neg_neg]
    rw [hterm]
    exact PointedCone.smul_mem _ hj'
      (PointedCone.subset_hull (R := ℝ) ⟨-b j, by simp [s], rfl⟩)

/-- The dual cone of any finite set of integral characters is lattice-rational. -/
private lemma isLatticeRational_dual_finset (hi : IsIntegralLattice i) (T : Finset (N →+ ℤ)) :
    IsLatticeRational i
      (PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        (hi.realCharacter '' (T : Set (N →+ ℤ)))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have htop : PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        (hi.realCharacter '' ((∅ : Finset (N →+ ℤ)) : Set (N →+ ℤ))) = ⊤ := by
      ext v; simp
    rw [htop]
    exact isLatticeRational_top hi
  | insert m T _ ih =>
    have heq : PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
          (hi.realCharacter '' ((insert m T : Finset (N →+ ℤ)) : Set (N →+ ℤ))) =
        PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
          (hi.realCharacter '' (T : Set (N →+ ℤ))) ⊓
        PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
          {hi.realCharacter m} := by
      ext v
      simp only [Finset.coe_insert, Set.image_insert_eq, Submodule.mem_inf, PointedCone.mem_dual,
        Set.mem_insert_iff, Set.mem_singleton_iff, LinearMap.id_apply, forall_eq_or_imp,
        forall_eq, and_comm]
    rw [heq]
    exact isLatticeRational_inf_dual_realCharacter hi ih m

/-- The chamber cone of a central rational hyperplane arrangement `M` determined by the nonnegative
subset `P ⊆ M` (with `m_ℝ(v) ≥ 0` for `m ∈ P` and `m_ℝ(v) ≤ 0` for `m ∈ M \ P`). -/
noncomputable def hyperplaneArrangementChamber (hi : IsIntegralLattice i)
    (M P : Finset (N →+ ℤ)) : PointedCone ℝ V :=
  PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
    ((hi.realCharacter '' (P : Set (N →+ ℤ))) ∪
      ((fun m ↦ -hi.realCharacter m) '' ((M : Set (N →+ ℤ)) \ (P : Set (N →+ ℤ)))))

/-- Definitional unfolding of `hyperplaneArrangementChamber hi M P`. -/
theorem hyperplaneArrangementChamber_def (hi : IsIntegralLattice i) (M P : Finset (N →+ ℤ)) :
    hyperplaneArrangementChamber hi M P =
      PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        ((hi.realCharacter '' (P : Set (N →+ ℤ))) ∪
          ((fun m ↦ -hi.realCharacter m) '' ((M : Set (N →+ ℤ)) \ (P : Set (N →+ ℤ))))) :=
  (rfl)

/-- Membership in `hyperplaneArrangementChamber hi M P`. -/
@[simp, grind =]
theorem mem_hyperplaneArrangementChamber_iff (hi : IsIntegralLattice i) (M P : Finset (N →+ ℤ))
    {v : V} :
    v ∈ hyperplaneArrangementChamber hi M P ↔
      (∀ m ∈ P, 0 ≤ hi.realCharacter m v) ∧ (∀ m ∈ M, m ∉ P → hi.realCharacter m v ≤ 0) := by
  rw [hyperplaneArrangementChamber_def, PointedCone.mem_dual]
  constructor
  · intro h
    refine ⟨fun m hm ↦ h (Or.inl ⟨m, hm, rfl⟩), fun m hm hmP ↦ ?_⟩
    have hneg := h (Or.inr ⟨m, ⟨hm, hmP⟩, rfl⟩)
    simp only [LinearMap.id_apply, LinearMap.neg_apply, Left.nonneg_neg_iff] at hneg
    exact hneg
  · rintro ⟨hpos, hneg⟩ φ (⟨m, hm, rfl⟩ | ⟨m, ⟨hmM, hmP⟩, rfl⟩)
    · exact hpos m hm
    · simp only [LinearMap.id_apply, LinearMap.neg_apply, Left.nonneg_neg_iff]
      exact hneg m hmM hmP

/-- Every chamber cone of a spanning central rational hyperplane arrangement is a toric cone. -/
theorem isToricCone_hyperplaneArrangementChamber (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ)) (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0)
    (P : Finset (N →+ ℤ)) :
    IsToricCone i (hyperplaneArrangementChamber hi M P) where
  rational := by
    classical
    let T : Finset (N →+ ℤ) := P ∪ (M \ P).image Neg.neg
    have hT : hi.realCharacter '' (T : Set (N →+ ℤ)) =
        (hi.realCharacter '' (P : Set (N →+ ℤ))) ∪
          ((fun m ↦ -hi.realCharacter m) '' ((M : Set (N →+ ℤ)) \ (P : Set (N →+ ℤ)))) := by
      ext φ
      simp only [T, Finset.coe_union, Finset.coe_image, Finset.coe_sdiff, Set.image_union,
        Set.mem_union, Set.mem_image]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        exact ⟨m, hm, by simp⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨-m, ⟨m, hm, rfl⟩, by simp⟩
    rw [hyperplaneArrangementChamber_def, ← hT]
    exact isLatticeRational_dual_finset hi T
  salient := by
    intro v hv hne hneg
    apply hne
    refine hspan v fun m hm ↦ ?_
    obtain ⟨hpos, hnonpos⟩ := (mem_hyperplaneArrangementChamber_iff hi M P).1 hv
    obtain ⟨hpos', hnonpos'⟩ := (mem_hyperplaneArrangementChamber_iff hi M P).1 hneg
    by_cases hmP : m ∈ P
    · have h1 := hpos m hmP
      have h2 := hpos' m hmP
      rw [map_neg] at h2
      linarith
    · have h1 := hnonpos m hm hmP
      have h2 := hnonpos' m hm hmP
      rw [map_neg] at h2
      linarith

/-- Two chambers of a central rational hyperplane arrangement intersect in a face of the first. -/
private lemma hyperplaneArrangementChamber_inf_isFaceOf (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ)) {P Q : Finset (N →+ ℤ)} (hPM : P ⊆ M) (hQM : Q ⊆ M) :
    (hyperplaneArrangementChamber hi M P ⊓ hyperplaneArrangementChamber hi M Q).IsFaceOf
      (hyperplaneArrangementChamber hi M P) := by
  classical
  let σ := hyperplaneArrangementChamber hi M P
  let τ := hyperplaneArrangementChamber hi M Q
  let φ : Module.Dual ℝ V :=
    (∑ m ∈ P \ Q, hi.realCharacter m) + ∑ m ∈ Q \ P, (-hi.realCharacter m)
  have hφ_nonneg : ∀ v ∈ σ, 0 ≤ φ v := fun v hv ↦ by
    obtain ⟨hpos, hnonpos⟩ := (mem_hyperplaneArrangementChamber_iff hi M P).1 hv
    simp only [φ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.neg_apply]
    refine add_nonneg (Finset.sum_nonneg fun m hm ↦ hpos m (Finset.mem_sdiff.1 hm).1)
      (Finset.sum_nonneg fun m hm ↦ ?_)
    have hm' := Finset.mem_sdiff.1 hm
    linarith [hnonpos m (hQM hm'.1) hm'.2]
  have hinf_eq : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) = σ ⊓ τ := by
    ext v
    simp only [Submodule.mem_inf]
    refine and_congr_right fun hvσ ↦ ?_
    change φ v = 0 ↔ v ∈ τ
    obtain ⟨hposP, hnonposP⟩ := (mem_hyperplaneArrangementChamber_iff hi M P).1 hvσ
    have hsum_eq : φ v =
        (∑ m ∈ P \ Q, hi.realCharacter m v) + ∑ m ∈ Q \ P, (-hi.realCharacter m v) := by
      simp [φ]
    have h1_nonneg : ∀ m ∈ P \ Q, 0 ≤ hi.realCharacter m v := fun m hm ↦
      hposP m (Finset.mem_sdiff.1 hm).1
    have h2_nonneg : ∀ m ∈ Q \ P, 0 ≤ -hi.realCharacter m v := fun m hm ↦ by
      have hm' := Finset.mem_sdiff.1 hm
      linarith [hnonposP m (hQM hm'.1) hm'.2]
    rw [hsum_eq, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1_nonneg)
      (Finset.sum_nonneg h2_nonneg),
      Finset.sum_eq_zero_iff_of_nonneg h1_nonneg,
      Finset.sum_eq_zero_iff_of_nonneg h2_nonneg,
      mem_hyperplaneArrangementChamber_iff]
    constructor
    · rintro ⟨hPQ, hQP⟩
      refine ⟨fun m hmQ ↦ ?_, fun m hmM hmQ ↦ ?_⟩
      · by_cases hmP : m ∈ P
        · exact hposP m hmP
        · have h0 := hQP m (Finset.mem_sdiff.2 ⟨hmQ, hmP⟩)
          linarith
      · by_cases hmP : m ∈ P
        · exact (hPQ m (Finset.mem_sdiff.2 ⟨hmP, hmQ⟩)).le
        · exact hnonposP m hmM hmP
    · rintro ⟨hposQ, hnonposQ⟩
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · have hm' := Finset.mem_sdiff.1 hm
        exact le_antisymm (hnonposQ m (hPM hm'.1) hm'.2) (hposP m hm'.1)
      · have hm' := Finset.mem_sdiff.1 hm
        have h0 : hi.realCharacter m v = 0 :=
          le_antisymm (hnonposP m (hQM hm'.1) hm'.2) (hposQ m hm'.1)
        linarith
  rw [← hinf_eq]
  exact PointedCone.isFaceOf_inf_ker hφ_nonneg

/-- The central rational hyperplane arrangement fan determined by a finite spanning family of
integral characters `M : Finset (N →+ ℤ)`. Its cones are the chambers
`hyperplaneArrangementChamber hi M P` (`P ⊆ M`) and their faces. -/
noncomputable def hyperplaneArrangementFan (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0) : Fan i :=
  Fan.ofCones hi
    (hyperplaneArrangementChamber hi M '' (M.powerset : Set (Finset (N →+ ℤ))))
    (M.powerset.finite_toSet.image _)
    (by
      rintro _ ⟨P, -, rfl⟩
      exact isToricCone_hyperplaneArrangementChamber hi M hspan P)
    (by
      rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
      exact hyperplaneArrangementChamber_inf_isFaceOf hi M
        (Finset.mem_powerset.1 hP) (Finset.mem_powerset.1 hQ))

/-- Cones of `hyperplaneArrangementFan hi M hspan` are precisely faces of chambers `P ⊆ M`. -/
theorem mem_hyperplaneArrangementFan_cones (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0)
    {σ : PointedCone ℝ V} :
    σ ∈ (hyperplaneArrangementFan hi M hspan).cones ↔
      ∃ P ∈ M.powerset, σ.IsFaceOf (hyperplaneArrangementChamber hi M P) := by
  rw [hyperplaneArrangementFan, mem_ofCones_cones]
  simp only [Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]

/-- Every chamber `hyperplaneArrangementChamber hi M P` (`P ⊆ M`) belongs to the hyperplane
arrangement fan. -/
theorem hyperplaneArrangementChamber_mem_cones (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0)
    {P : Finset (N →+ ℤ)} (hPM : P ⊆ M) :
    hyperplaneArrangementChamber hi M P ∈ (hyperplaneArrangementFan hi M hspan).cones :=
  (mem_hyperplaneArrangementFan_cones hi M hspan).2
    ⟨P, Finset.mem_powerset.2 hPM, PointedCone.IsFaceOf.refl _⟩

/-- Every central rational hyperplane arrangement fan is complete. -/
theorem isComplete_hyperplaneArrangementFan (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0) :
    (hyperplaneArrangementFan hi M hspan).IsComplete := by
  classical
  rw [isComplete_iff]
  intro v
  let P : Finset (N →+ ℤ) := M.filter fun m ↦ 0 ≤ hi.realCharacter m v
  refine ⟨hyperplaneArrangementChamber hi M P,
    hyperplaneArrangementChamber_mem_cones hi M hspan (Finset.filter_subset _ M), ?_⟩
  rw [mem_hyperplaneArrangementChamber_iff]
  refine ⟨fun m hm ↦ (Finset.mem_filter.1 hm).2, fun m hm hmP ↦ ?_⟩
  have hnot : ¬ 0 ≤ hi.realCharacter m v := fun h ↦ hmP (Finset.mem_filter.2 ⟨hm, h⟩)
  linarith

/-- Exact difference identity comparing the zonotope character `m_P = ∑_{M \ P} m - ∑_P m` against
`-∑_{m ∈ M} |m_ℝ(v)|`. -/
private lemma zonotope_character_sub_eq (hi : IsIntegralLattice i)
    {M P : Finset (N →+ ℤ)} [DecidableEq (N →+ ℤ)] (hPM : P ⊆ M) (v : V) :
    hi.realCharacter ((∑ m ∈ M \ P, m) - ∑ m ∈ P, m) v -
        (-∑ m ∈ M, |hi.realCharacter m v|) =
      (∑ m ∈ P, (|hi.realCharacter m v| - hi.realCharacter m v)) +
        ∑ m ∈ M \ P, (|hi.realCharacter m v| + hi.realCharacter m v) := by
  have hsplit : ∑ m ∈ M, |hi.realCharacter m v| =
      (∑ m ∈ M \ P, |hi.realCharacter m v|) + ∑ m ∈ P, |hi.realCharacter m v| :=
    (Finset.sum_sdiff hPM).symm
  simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, sub_neg_eq_add, hsplit,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- The zonotope support function `x ↦ -∑ m ∈ M, |m_ℝ(x)|` on `hyperplaneArrangementFan hi M hspan`
(associated with the Minkowski sum of intervals `∑_{m ∈ M} [-m, m]`). -/
noncomputable def hyperplaneArrangementSupportFunction (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0) :
    SupportFunction (hyperplaneArrangementFan hi M hspan) where
  toFun x := -∑ m ∈ M, |hi.realCharacter m x.1|
  exists_character σ hσ := by
    classical
    obtain ⟨P, hP, hface⟩ := (mem_hyperplaneArrangementFan_cones hi M hspan).1 hσ
    have hPM : P ⊆ M := Finset.mem_powerset.1 hP
    refine ⟨(∑ m ∈ M \ P, m) - ∑ m ∈ P, m, fun x hx ↦ ?_⟩
    obtain ⟨hpos, hnonpos⟩ := (mem_hyperplaneArrangementChamber_iff hi M P).1 (hface.le hx)
    have hdiff := zonotope_character_sub_eq hi hPM x
    have hsum1 : ∑ m ∈ P, (|hi.realCharacter m x| - hi.realCharacter m x) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by rw [abs_of_nonneg (hpos m hm), sub_self]
    have hsum2 : ∑ m ∈ M \ P, (|hi.realCharacter m x| + hi.realCharacter m x) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hm' := Finset.mem_sdiff.1 hm
        rw [abs_of_nonpos (hnonpos m hm'.1 hm'.2), neg_add_cancel]
    rw [hsum1, hsum2, add_zero, sub_eq_zero] at hdiff
    exact hdiff.symm

/-- Evaluation of `hyperplaneArrangementSupportFunction` at a point of the support. -/
@[simp, grind =]
theorem hyperplaneArrangementSupportFunction_apply (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0)
    (x : (hyperplaneArrangementFan hi M hspan).support) :
    hyperplaneArrangementSupportFunction hi M hspan x =
      -∑ m ∈ M, |hi.realCharacter m x.1| := (rfl)

/-- The zonotope support function `x ↦ -∑ m ∈ M, |m_ℝ(x)|` is strictly upper convex on all maximal
cones of `hyperplaneArrangementFan hi M hspan`. -/
theorem isStrictlyUpperConvexOnMaximal_hyperplaneArrangementSupportFunction
    (hi : IsIntegralLattice i) (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0) :
    (hyperplaneArrangementSupportFunction hi M hspan).IsStrictlyUpperConvexOnMaximal := by
  classical
  rw [SupportFunction.isStrictlyUpperConvexOnMaximal_iff_forall_maximal]
  intro σ hσ
  obtain ⟨P, hP, hface⟩ := (mem_hyperplaneArrangementFan_cones hi M hspan).1 hσ.prop
  have hPM : P ⊆ M := Finset.mem_powerset.1 hP
  have hσ_eq : σ = hyperplaneArrangementChamber hi M P :=
    le_antisymm hface.le (hσ.le_of_ge (hyperplaneArrangementChamber_mem_cones hi M hspan hPM)
      hface.le)
  refine ⟨(∑ m ∈ M \ P, m) - ∑ m ∈ P, m, fun x hx ↦ ?_, fun y hyσ ↦ ?_⟩
  · rw [hyperplaneArrangementSupportFunction_apply]
    obtain ⟨hpos, hnonpos⟩ := (mem_hyperplaneArrangementChamber_iff hi M P).1 (hσ_eq ▸ hx)
    have hdiff := zonotope_character_sub_eq hi hPM x
    have hsum1 : ∑ m ∈ P, (|hi.realCharacter m x| - hi.realCharacter m x) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by rw [abs_of_nonneg (hpos m hm), sub_self]
    have hsum2 : ∑ m ∈ M \ P, (|hi.realCharacter m x| + hi.realCharacter m x) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hm' := Finset.mem_sdiff.1 hm
        rw [abs_of_nonpos (hnonpos m hm'.1 hm'.2), neg_add_cancel]
    rw [hsum1, hsum2, add_zero, sub_eq_zero] at hdiff
    exact hdiff.symm
  · rw [hyperplaneArrangementSupportFunction_apply]
    have hdiff := zonotope_character_sub_eq hi hPM y.1
    have h1 : ∀ m ∈ P, 0 ≤ |hi.realCharacter m y.1| - hi.realCharacter m y.1 := fun m _ ↦
      sub_nonneg.2 (le_abs_self _)
    have h2 : ∀ m ∈ M \ P, 0 ≤ |hi.realCharacter m y.1| + hi.realCharacter m y.1 := fun m _ ↦ by
      linarith [neg_le_abs (hi.realCharacter m y.1)]
    have hnonneg : 0 ≤ hi.realCharacter ((∑ m ∈ M \ P, m) - ∑ m ∈ P, m) y.1 -
        (-∑ m ∈ M, |hi.realCharacter m y.1|) := by
      rw [hdiff]
      exact add_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2)
    have hne : hi.realCharacter ((∑ m ∈ M \ P, m) - ∑ m ∈ P, m) y.1 -
        (-∑ m ∈ M, |hi.realCharacter m y.1|) ≠ 0 := by
      intro h0
      rw [hdiff, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2),
        Finset.sum_eq_zero_iff_of_nonneg h1, Finset.sum_eq_zero_iff_of_nonneg h2] at h0
      apply hyσ
      rw [hσ_eq, mem_hyperplaneArrangementChamber_iff]
      refine ⟨fun m hmP ↦ ?_, fun m hmM hmP ↦ ?_⟩
      · exact abs_eq_self.1 (sub_eq_zero.1 (h0.1 m hmP))
      · have hneg := h0.2 m (Finset.mem_sdiff.2 ⟨hmM, hmP⟩)
        exact abs_eq_neg_self.1 (by linarith)
    have hpos : 0 < hi.realCharacter ((∑ m ∈ M \ P, m) - ∑ m ∈ P, m) y.1 -
        (-∑ m ∈ M, |hi.realCharacter m y.1|) := lt_of_le_of_ne hnonneg hne.symm
    linarith

/-- Every central rational hyperplane arrangement fan is projective. -/
theorem isProjective_hyperplaneArrangementFan (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0) :
    (hyperplaneArrangementFan hi M hspan).IsProjective :=
  isProjective_iff.2
    ⟨isComplete_hyperplaneArrangementFan hi M hspan,
      hyperplaneArrangementSupportFunction hi M hspan,
      isStrictlyUpperConvexOnMaximal_hyperplaneArrangementSupportFunction hi M hspan⟩

/-- Every cone of `hyperplaneArrangementFan hi M₁ hspan₁` lies in
`hyperplaneArrangementFan hi M₂ hspan₂` whenever `M₁` and `M₂` define the same set of hyperplanes
up to sign. -/
private lemma hyperplaneArrangementFan_cones_subset_of_sign (hi : IsIntegralLattice i)
    {M₁ M₂ : Finset (N →+ ℤ)}
    (hspan₁ : ∀ v : V, (∀ m ∈ M₁, hi.realCharacter m v = 0) → v = 0)
    (hspan₂ : ∀ v : V, (∀ m ∈ M₂, hi.realCharacter m v = 0) → v = 0)
    (h₁₂ : ∀ m ∈ M₁, m ∈ M₂ ∨ -m ∈ M₂) (h₂₁ : ∀ m ∈ M₂, m ∈ M₁ ∨ -m ∈ M₁) :
    (hyperplaneArrangementFan hi M₁ hspan₁).cones ⊆
      (hyperplaneArrangementFan hi M₂ hspan₂).cones := by
  classical
  intro σ hσ
  obtain ⟨P, hP, hface⟩ := (mem_hyperplaneArrangementFan_cones hi M₁ hspan₁).1 hσ
  have hPM : P ⊆ M₁ := Finset.mem_powerset.1 hP
  let Qpos : Finset (N →+ ℤ) := M₂.filter fun m ↦ m ∈ P ∨ -m ∈ M₁ \ P
  let Qneg : Finset (N →+ ℤ) := M₂.filter fun m ↦ m ∈ M₁ \ P ∨ -m ∈ P
  have hQposM : Qpos ⊆ M₂ := Finset.filter_subset _ M₂
  have hQnegM : Qneg ⊆ M₂ := Finset.filter_subset _ M₂
  have hcov : ∀ m ∈ M₂, m ∈ Qpos ∨ m ∈ Qneg := fun m hm ↦ by
    rcases h₂₁ m hm with hm1 | hnm1
    · by_cases hmP : m ∈ P
      · exact Or.inl (Finset.mem_filter.2 ⟨hm, Or.inl hmP⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨hm, Or.inl (Finset.mem_sdiff.2 ⟨hm1, hmP⟩)⟩)
    · by_cases hnmP : -m ∈ P
      · exact Or.inr (Finset.mem_filter.2 ⟨hm, Or.inr hnmP⟩)
      · exact Or.inl (Finset.mem_filter.2 ⟨hm, Or.inr (Finset.mem_sdiff.2 ⟨hnm1, hnmP⟩)⟩)
  have hchamber_eq : hyperplaneArrangementChamber hi M₁ P =
      hyperplaneArrangementChamber hi M₂ Qpos ⊓ hyperplaneArrangementChamber hi M₂ (M₂ \ Qneg) := by
    ext v
    simp only [Submodule.mem_inf, mem_hyperplaneArrangementChamber_iff]
    constructor
    · rintro ⟨hpos, hnonpos⟩
      have hQp : ∀ m ∈ Qpos, 0 ≤ hi.realCharacter m v := fun m hm ↦ by
        rcases (Finset.mem_filter.1 hm).2 with hmP | hnm
        · exact hpos m hmP
        · have h := hnonpos (-m) (Finset.mem_sdiff.1 hnm).1 (Finset.mem_sdiff.1 hnm).2
          rw [map_neg, LinearMap.neg_apply] at h
          linarith
      have hQn : ∀ m ∈ Qneg, hi.realCharacter m v ≤ 0 := fun m hm ↦ by
        rcases (Finset.mem_filter.1 hm).2 with hmS | hnmP
        · exact hnonpos m (Finset.mem_sdiff.1 hmS).1 (Finset.mem_sdiff.1 hmS).2
        · have h := hpos (-m) hnmP
          rw [map_neg, LinearMap.neg_apply] at h
          linarith
      refine ⟨⟨hQp, fun m hmM hmQ ↦ hQn m ((hcov m hmM).resolve_left hmQ)⟩,
        ⟨fun m hm ↦ hQp m ((hcov m (Finset.mem_sdiff.1 hm).1).resolve_right
          (Finset.mem_sdiff.1 hm).2),
        fun m hmM hmS ↦ hQn m (by
          by_contra hmQn
          exact hmS (Finset.mem_sdiff.2 ⟨hmM, hmQn⟩))⟩⟩
    · rintro ⟨⟨hQp, _⟩, ⟨_, hQn_raw⟩⟩
      have hQn : ∀ m ∈ Qneg, hi.realCharacter m v ≤ 0 := fun m hm ↦
        hQn_raw m (hQnegM hm) (fun h ↦ (Finset.mem_sdiff.1 h).2 hm)
      refine ⟨fun m hmP ↦ ?_, fun m hmM hmP ↦ ?_⟩
      · rcases h₁₂ m (hPM hmP) with hm2 | hnm2
        · exact hQp m (Finset.mem_filter.2 ⟨hm2, Or.inl hmP⟩)
        · have h := hQn (-m) (Finset.mem_filter.2 ⟨hnm2, Or.inr (by simpa using hmP)⟩)
          rw [map_neg, LinearMap.neg_apply] at h
          linarith
      · rcases h₁₂ m hmM with hm2 | hnm2
        · exact hQn m (Finset.mem_filter.2 ⟨hm2, Or.inl (Finset.mem_sdiff.2 ⟨hmM, hmP⟩)⟩)
        · have h := hQp (-m)
            (Finset.mem_filter.2 ⟨hnm2, Or.inr (by simpa [Finset.mem_sdiff] using ⟨hmM, hmP⟩)⟩)
          rw [map_neg, LinearMap.neg_apply] at h
          linarith
  have hmem : hyperplaneArrangementChamber hi M₁ P ∈
      (hyperplaneArrangementFan hi M₂ hspan₂).cones := by
    rw [hchamber_eq]
    exact (hyperplaneArrangementFan hi M₂ hspan₂).inf_mem
      (hyperplaneArrangementChamber_mem_cones hi M₂ hspan₂ hQposM)
      (hyperplaneArrangementChamber_mem_cones hi M₂ hspan₂ Finset.sdiff_subset)
  exact (hyperplaneArrangementFan hi M₂ hspan₂).mem_of_isFaceOf hmem hface

/-- Replacing characters in a spanning family `M` by opposites (or adding/removing duplicates up to
sign) produces the exact same central rational hyperplane arrangement fan. -/
theorem hyperplaneArrangementFan_congr_sign (hi : IsIntegralLattice i)
    {M₁ M₂ : Finset (N →+ ℤ)}
    (hspan₁ : ∀ v : V, (∀ m ∈ M₁, hi.realCharacter m v = 0) → v = 0)
    (hspan₂ : ∀ v : V, (∀ m ∈ M₂, hi.realCharacter m v = 0) → v = 0)
    (h₁₂ : ∀ m ∈ M₁, m ∈ M₂ ∨ -m ∈ M₂) (h₂₁ : ∀ m ∈ M₂, m ∈ M₁ ∨ -m ∈ M₁) :
    hyperplaneArrangementFan hi M₁ hspan₁ = hyperplaneArrangementFan hi M₂ hspan₂ :=
  Fan.ext (Set.Subset.antisymm
    (hyperplaneArrangementFan_cones_subset_of_sign hi hspan₁ hspan₂ h₁₂ h₂₁)
    (hyperplaneArrangementFan_cones_subset_of_sign hi hspan₂ hspan₁ h₂₁ h₁₂))

/-- If every character `m ∈ M` has constant sign on a cone `σ`, then `σ` is contained in some
chamber `hyperplaneArrangementChamber hi M P` with `P ⊆ M`. -/
theorem exists_le_hyperplaneArrangementChamber_of_halfspace (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ)) {σ : PointedCone ℝ V}
    (hsign : ∀ m ∈ M,
      (∀ x ∈ σ, 0 ≤ hi.realCharacter m x) ∨ (∀ x ∈ σ, hi.realCharacter m x ≤ 0)) :
    ∃ P ⊆ M, σ ≤ hyperplaneArrangementChamber hi M P := by
  classical
  let P : Finset (N →+ ℤ) := M.filter fun m ↦ ∀ x ∈ σ, 0 ≤ hi.realCharacter m x
  refine ⟨P, Finset.filter_subset _ M, fun x hx ↦ ?_⟩
  rw [mem_hyperplaneArrangementChamber_iff]
  refine ⟨fun m hmP ↦ (Finset.mem_filter.1 hmP).2 x hx, fun m hmM hmP ↦ ?_⟩
  have hnot : ¬ ∀ y ∈ σ, 0 ≤ hi.realCharacter m y := fun h ↦ hmP (Finset.mem_filter.2 ⟨hmM, h⟩)
  exact (hsign m hmM).resolve_left hnot x hx

/-- If every character `m ∈ M` has constant sign on a cone `σ`, then `σ` is contained in some cone
of `hyperplaneArrangementFan hi M hspan`. -/
theorem mem_hyperplaneArrangementFan_cones_of_halfspace (hi : IsIntegralLattice i)
    (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, hi.realCharacter m v = 0) → v = 0)
    {σ : PointedCone ℝ V}
    (hsign : ∀ m ∈ M,
      (∀ x ∈ σ, 0 ≤ hi.realCharacter m x) ∨ (∀ x ∈ σ, hi.realCharacter m x ≤ 0)) :
    ∃ α ∈ (hyperplaneArrangementFan hi M hspan).cones, σ ≤ α := by
  obtain ⟨P, hPM, hle⟩ := exists_le_hyperplaneArrangementChamber_of_halfspace hi M hsign
  exact ⟨hyperplaneArrangementChamber hi M P,
    hyperplaneArrangementChamber_mem_cones hi M hspan hPM, hle⟩

/-- A complete fan whose cones each lie on one side of every hyperplane `m_ℝ = 0` (`m ∈ M`)
subdivides `hyperplaneArrangementFan Φ.lattice M hspan`. -/
theorem isSubdivision_hyperplaneArrangementFan_of_halfspace (Φ : Fan i)
    (hΦ : Φ.IsComplete) (M : Finset (N →+ ℤ))
    (hspan : ∀ v : V, (∀ m ∈ M, Φ.lattice.realCharacter m v = 0) → v = 0)
    (hsign : ∀ σ ∈ Φ.cones, ∀ m ∈ M,
      (∀ x ∈ σ, 0 ≤ Φ.lattice.realCharacter m x) ∨
        (∀ x ∈ σ, Φ.lattice.realCharacter m x ≤ 0)) :
    Φ.IsSubdivision (hyperplaneArrangementFan Φ.lattice M hspan) where
  exists_cone_le σ hσ :=
    mem_hyperplaneArrangementFan_cones_of_halfspace Φ.lattice M hspan (hsign σ hσ)
  support_eq := by
    ext x
    simp only [Fan.mem_support]
    exact ⟨fun _ ↦
        (hyperplaneArrangementFan Φ.lattice M hspan).isComplete_iff.1
          (isComplete_hyperplaneArrangementFan Φ.lattice M hspan) x,
      fun _ ↦ Φ.isComplete_iff.1 hΦ x⟩

end HyperplaneArrangementFan

section ConcreteWitnesses

private def fin2ProjChar (j : Fin 2) : (Fin 2 → ℤ) →+ ℤ :=
  (LinearMap.proj (R := ℤ) j).toAddMonoidHom

private lemma realCharacter_fin2ProjChar (j : Fin 2) (v : Fin 2 → ℝ) :
    (isIntegralLattice_intCast 2).realCharacter (fin2ProjChar j) v = v j := by
  have heq : LinearMap.proj (R := ℝ) j =
      (isIntegralLattice_intCast 2).realCharacter (fin2ProjChar j) :=
    (isIntegralLattice_intCast 2).eq_realCharacter fun n ↦ rfl
  simpa using (congrArg (fun φ : Module.Dual ℝ (Fin 2 → ℝ) ↦ φ v) heq).symm

/-- The three-line `A₂` character family `{x₀, x₁, x₀ + x₁}` in `ℤ²`. -/
noncomputable def a2ArrangementCharactersFin2 : Finset ((Fin 2 → ℤ) →+ ℤ) := by
  classical
  exact {fin2ProjChar 0, fin2ProjChar 1, fin2ProjChar 0 + fin2ProjChar 1}

/-- The `A₂` character family `{x₀, x₁, x₀ + x₁}` separates points in `ℝ²`. -/
theorem a2ArrangementCharactersFin2_span (v : Fin 2 → ℝ)
    (hv : ∀ m ∈ a2ArrangementCharactersFin2,
      (isIntegralLattice_intCast 2).realCharacter m v = 0) : v = 0 := by
  ext j
  fin_cases j
  · have h0 : fin2ProjChar 0 ∈ a2ArrangementCharactersFin2 := by
      simp [a2ArrangementCharactersFin2]
    simpa [realCharacter_fin2ProjChar] using hv _ h0
  · have h1 : fin2ProjChar 1 ∈ a2ArrangementCharactersFin2 := by
      simp [a2ArrangementCharactersFin2]
    simpa [realCharacter_fin2ProjChar] using hv _ h1

/-- The 2-dimensional `A₂` hyperplane arrangement fan in `ℝ²` cut out by `x₀ = 0`, `x₁ = 0`, and
`x₀ + x₁ = 0`. -/
noncomputable def a2ArrangementFanFin2 : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)) :=
  hyperplaneArrangementFan (isIntegralLattice_intCast 2) a2ArrangementCharactersFin2
    a2ArrangementCharactersFin2_span

/-- Definitional unfolding of `a2ArrangementFanFin2`. -/
theorem a2ArrangementFanFin2_def :
    a2ArrangementFanFin2 =
      hyperplaneArrangementFan (isIntegralLattice_intCast 2) a2ArrangementCharactersFin2
        a2ArrangementCharactersFin2_span := (rfl)

/-- Concrete 2-dimensional projective witness: the `A₂` hyperplane arrangement fan is projective. -/
theorem isProjective_a2ArrangementFanFin2 : a2ArrangementFanFin2.IsProjective :=
  isProjective_hyperplaneArrangementFan (isIntegralLattice_intCast 2) a2ArrangementCharactersFin2
    a2ArrangementCharactersFin2_span

end ConcreteWitnesses

end TauCeti.Toric.Fan
