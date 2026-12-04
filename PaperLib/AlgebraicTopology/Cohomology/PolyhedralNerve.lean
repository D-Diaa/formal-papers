module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanier
public import PaperLib.AlgebraicTopology.Cohomology.SimplexBoundaryDegree
public import PaperLib.Topology.Dimension.CoveringDimension

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UrysohnsLemma
import PaperLib.AlgebraicTopology.Cohomology.SpherePinchDegree

/-!
# Polyhedral Nerves, Open-Cover Refinements, and Skeleton Extensions

This module provides reusable finite polyhedral and open-cover infrastructure for compact
Hausdorff spaces and geometric realizations of finite abstract simplicial complexes on `Fin m`:

- Star refinements, normal closed shrinkings, finite common refinements, covering-dimension
  refinements, and subordinate partitions of unity.
- Barycentric polyhedra `PolySet m K`, affine simplex inclusions `affineSimplex`, simplicial maps
  `simpMapBary`, single-simplex gluing, skeleton-by-skeleton sphere extensions, face-pinching on
  codimension-1 skeletons, and top-dimensional degree-zero extensions.
- Alternating simplicial coboundary vanishing on degenerate tuples.

## Main declarations

- `PaperLib.Bary`
- `PaperLib.PolySet`
- `PaperLib.affineSimplex`
- `PaperLib.simpMapBary`
- `PaperLib.exists_skeleton_extension`
- `PaperLib.exists_facePinch_on_skeleton`
- `PaperLib.exists_top_extension_of_deg_zero`
- `PaperLib.exists_partition_of_unity`
- `PaperLib.alternating_coboundary_eq_zero_of_not_injective`

## References

- Spanier (1966), *Algebraic Topology*, Springer (1981).
- Engelking (1978), *Dimension Theory*, North-Holland.
-/

public section

universe u

open Set Topology AlgebraicTopology

namespace PaperLib

section CoverHelpers

/-- Star refinement of a finite open cover of a compact Hausdorff space. -/
theorem exists_star_refinement_of_compact_t2 {Z : Type u} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] {M : ℕ} (U : Fin M → Set Z)
    (hUo : ∀ a, IsOpen (U a)) (hUcov : (⋃ a, U a) = univ) :
    ∃ (p : ℕ) (W : Fin p → Set Z),
      (∀ q, IsOpen (W q)) ∧ (⋃ q, W q) = univ ∧
      ∀ z : Z, ∃ a : Fin M, ∀ q : Fin p, z ∈ W q → W q ⊆ U a := by
  classical
  have hpick : ∀ z : Z, ∃ (a : Fin M) (G : Set Z),
      IsOpen G ∧ z ∈ G ∧ closure G ⊆ U a := fun z ↦ by
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hUcov ▸ mem_univ z)
    obtain ⟨G, hGo, hzG, hGcl⟩ := normal_exists_closure_subset isClosed_singleton (hUo a)
      (singleton_subset_iff.mpr ha)
    exact ⟨a, G, hGo, hzG (mem_singleton z), hGcl⟩
  choose az Gz hGzo hzGz hGzcl using hpick
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover Gz hGzo
    (fun z _ ↦ mem_iUnion.mpr ⟨z, hzGz z⟩)
  let S : Z → Set Z := fun y ↦
    (⋂ j ∈ F.filter (fun j ↦ y ∈ closure (Gz j)), U (az j)) ∩
    (⋂ j ∈ F.filter (fun j ↦ y ∉ closure (Gz j)), (closure (Gz j))ᶜ)
  have hSo : ∀ y : Z, IsOpen (S y) := fun y ↦
    (isOpen_biInter_finset fun j _ ↦ hUo (az j)).inter
      (isOpen_biInter_finset fun j _ ↦ isClosed_closure.isOpen_compl)
  have hyS : ∀ y : Z, y ∈ S y := fun y ↦ by
    refine ⟨mem_iInter₂.mpr fun j hj ↦ ?_, mem_iInter₂.mpr fun j hj ↦ ?_⟩
    · exact hGzcl j (Finset.mem_filter.mp hj).2
    · exact (Finset.mem_filter.mp hj).2
  obtain ⟨P, hPcov⟩ := isCompact_univ.elim_finite_subcover S hSo
    (fun y _ ↦ mem_iUnion.mpr ⟨y, hyS y⟩)
  let e : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  refine ⟨P.card, fun q ↦ S (e q).1, fun q ↦ hSo (e q).1, ?_, ?_⟩
  · refine eq_univ_of_forall fun z ↦ ?_
    have hz := hPcov (mem_univ z)
    simp only [mem_iUnion] at hz
    obtain ⟨y, hyP, hzy⟩ := hz
    exact mem_iUnion.mpr ⟨e.symm ⟨y, hyP⟩, by simpa using hzy⟩
  · intro z
    have hz := hFcov (mem_univ z)
    simp only [mem_iUnion] at hz
    obtain ⟨j, hjF, hzj⟩ := hz
    refine ⟨az j, fun q hzq ↦ ?_⟩
    have hyj : (e q).1 ∈ closure (Gz j) := by
      by_contra hnot
      have hcompl : z ∈ (closure (Gz j))ᶜ :=
        mem_iInter₂.mp hzq.2 j (Finset.mem_filter.mpr ⟨hjF, hnot⟩)
      exact hcompl (subset_closure hzj)
    exact inter_subset_left.trans
      (biInter_subset_of_mem (Finset.mem_filter.mpr ⟨hjF, hyj⟩))

/-- Closed shrinking of a finite open cover of a normal space. -/
theorem exists_closed_shrinking_of_normal {Z : Type u} [TopologicalSpace Z] [NormalSpace Z] :
    ∀ (m : ℕ) (V : Fin m → Set Z), (∀ i, IsOpen (V i)) → (⋃ i, V i) = univ →
      ∃ V' : Fin m → Set Z,
        (∀ i, IsOpen (V' i)) ∧ (∀ i, closure (V' i) ⊆ V i) ∧ (⋃ i, V' i) = univ := by
  intro m V hVo hcov
  have haux : ∀ k ≤ m,
      ∃ W : Fin m → Set Z,
        (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ V i) ∧
        (∀ i : Fin m, (i : ℕ) < k → closure (W i) ⊆ V i) ∧
        (⋃ i, W i) = univ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨V, hVo, fun _ ↦ Subset.rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), hcov⟩
    | succ k ihk =>
      intro hk
      obtain ⟨W, hWo, hWsub, hWcl, hWcov⟩ := ihk (Nat.le_of_succ_le hk)
      let idx : Fin m := ⟨k, hk⟩
      let K : Set Z := (⋃ j : {j : Fin m // j ≠ idx}, W j.1)ᶜ
      have hKc : IsClosed K :=
        (isOpen_iUnion fun j : {j : Fin m // j ≠ idx} ↦ hWo j.1).isClosed_compl
      have hKsub : K ⊆ W idx := fun z hz ↦ by
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hWcov ▸ mem_univ z)
        by_cases hjeq : j = idx
        · exact hjeq ▸ hj
        · exact absurd (mem_iUnion.mpr ⟨⟨j, hjeq⟩, hj⟩) hz
      obtain ⟨W', hW'o, hKW', hW'cl⟩ := normal_exists_closure_subset hKc (hWo idx) hKsub
      classical
      let Wnext : Fin m → Set Z := fun i ↦ if i = idx then W' else W i
      refine ⟨Wnext, fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · by_cases h : i = idx <;> simp [Wnext, h, hW'o, hWo i]
      · by_cases h : i = idx
        · simp only [Wnext, h, ↓reduceIte]
          exact subset_closure.trans (hW'cl.trans (hWsub idx))
        · simp only [Wnext, h, ↓reduceIte]; exact hWsub i
      · by_cases h : i = idx
        · simp only [Wnext, h, ↓reduceIte]
          exact hW'cl.trans (hWsub idx)
        · simp only [Wnext, h, ↓reduceIte]
          have hlt : (i : ℕ) < k := by
            have hne : (i : ℕ) ≠ k := fun heq ↦ h (Fin.ext heq)
            omega
          exact hWcl i hlt
      · refine eq_univ_of_forall fun z ↦ ?_
        by_cases hz : z ∈ K
        · exact mem_iUnion.mpr ⟨idx, by simp [Wnext, hKW' hz]⟩
        · simp only [K, mem_compl_iff, not_not, mem_iUnion] at hz
          obtain ⟨⟨j, hjne⟩, hj⟩ := hz
          exact mem_iUnion.mpr ⟨j, by simp [Wnext, hjne, hj]⟩
  obtain ⟨W, hWo, _, hWcl, hWcov⟩ := haux m le_rfl
  exact ⟨W, hWo, fun i ↦ hWcl i i.isLt, hWcov⟩

/-- Finite common refinement of an open cover and `m` two-set covers `{U i, W i}`. -/
theorem exists_common_refinement_two {Z : Type u} [TopologicalSpace Z]
    {p : ℕ} (A : Fin p → Set Z) (hAo : ∀ a, IsOpen (A a)) (hAcov : (⋃ a, A a) = univ)
    (m : ℕ) (U W : Fin m → Set Z) (hUo : ∀ i, IsOpen (U i)) (hWo : ∀ i, IsOpen (W i))
    (hUWcov : ∀ i, U i ∪ W i = univ) :
    ∃ (q : ℕ) (B : Fin q → Set Z),
      (∀ b, IsOpen (B b)) ∧ (⋃ b, B b) = univ ∧
      (∀ b, ∃ a, B b ⊆ A a) ∧ (∀ b i, B b ⊆ U i ∨ B b ⊆ W i) := by
  let idxType := Fin p × (Fin m → Bool)
  let e : Fin (Fintype.card idxType) ≃ idxType := (Fintype.equivFin idxType).symm
  let B : Fin (Fintype.card idxType) → Set Z := fun b ↦
    A (e b).1 ∩ ⋂ i : Fin m, if (e b).2 i then U i else W i
  refine ⟨Fintype.card idxType, B, fun b ↦ ?_, ?_, fun b ↦ ⟨(e b).1, inter_subset_left⟩,
    fun b i ↦ ?_⟩
  · refine (hAo (e b).1).inter (isOpen_iInter_of_finite fun i ↦ ?_)
    cases (e b).2 i <;> simp [hUo i, hWo i]
  · refine eq_univ_of_forall fun z ↦ ?_
    classical
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hAcov ▸ mem_univ z)
    let g : Fin m → Bool := fun i ↦ decide (z ∈ U i)
    refine mem_iUnion.mpr ⟨e.symm (a, g), ?_⟩
    simp only [B, Equiv.apply_symm_apply]
    refine ⟨ha, mem_iInter.mpr fun i ↦ ?_⟩
    by_cases hzu : z ∈ U i
    · simp [g, hzu]
    · simp only [g, hzu, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases (hUWcov i ▸ mem_univ z) with h1 | h2
      · exact absurd h1 hzu
      · exact h2
  · cases h : (e b).2 i
    · right
      exact inter_subset_right.trans ((iInter_subset _ i).trans (by simp [h]))
    · left
      exact inter_subset_right.trans ((iInter_subset _ i).trans (by simp [h]))

/-- Common refinement of two finite open covers. -/
theorem exists_common_refinement_pair {Z : Type u} [TopologicalSpace Z]
    {p₁ p₂ : ℕ} (U₁ : Fin p₁ → Set Z) (hU₁o : ∀ a, IsOpen (U₁ a)) (hU₁cov : (⋃ a, U₁ a) = univ)
    (U₂ : Fin p₂ → Set Z) (hU₂o : ∀ b, IsOpen (U₂ b)) (hU₂cov : (⋃ b, U₂ b) = univ) :
    ∃ (q : ℕ) (W : Fin q → Set Z),
      (∀ c, IsOpen (W c)) ∧ (⋃ c, W c) = univ ∧
      (∀ c, ∃ a, W c ⊆ U₁ a) ∧ (∀ c, ∃ b, W c ⊆ U₂ b) := by
  let e : Fin (Fintype.card (Fin p₁ × Fin p₂)) ≃ Fin p₁ × Fin p₂ :=
    (Fintype.equivFin (Fin p₁ × Fin p₂)).symm
  refine ⟨_, fun c ↦ U₁ (e c).1 ∩ U₂ (e c).2, fun c ↦ (hU₁o _).inter (hU₂o _), ?_,
    fun c ↦ ⟨(e c).1, inter_subset_left⟩, fun c ↦ ⟨(e c).2, inter_subset_right⟩⟩
  refine eq_univ_of_forall fun z ↦ ?_
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hU₁cov ▸ mem_univ z)
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hU₂cov ▸ mem_univ z)
  exact mem_iUnion.mpr ⟨e.symm (a, b), by simp [ha, hb]⟩

/-- From an open cover of a compact space, extract a finite subcover indexed by `Fin M`. -/
theorem exists_fin_subcover_of_compact {Z : Type u} [TopologicalSpace Z] [CompactSpace Z]
    {ι : Type*} (U : ι → Set Z) (hUo : ∀ i, IsOpen (U i)) (hUcov : (⋃ i, U i) = univ) :
    ∃ (M : ℕ) (idx : Fin M → ι), (⋃ a, U (idx a)) = univ := by
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hUo (fun z _ ↦ hUcov ▸ mem_univ z)
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  refine ⟨F.card, fun a ↦ (e a).1, eq_univ_of_forall fun z ↦ ?_⟩
  have hz := hF (mem_univ z)
  simp only [mem_iUnion] at hz
  obtain ⟨i, hiF, hzi⟩ := hz
  exact mem_iUnion.mpr ⟨e.symm ⟨i, hiF⟩, by simpa using hzi⟩

/-- Covering-dimension refinement in `Fin`-indexed form: any finite open cover of a space
with `HasCoveringDimLE Z n` admits a finite open refinement `V : Fin m → Set Z` such that every
point belongs to at most `n + 1` members of `V`. -/
theorem exists_fin_open_refinement_of_dim {Z : Type u} [TopologicalSpace Z]
    {n M : ℕ} (hdim : HasCoveringDimLE Z n)
    (U : Fin M → Set Z) (hUo : ∀ a, IsOpen (U a)) (hUcov : (⋃ a, U a) = univ) :
    ∃ (m : ℕ) (V : Fin m → Set Z),
      (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
      (∀ i, ∃ a, V i ⊆ U a) ∧
      ∀ z : Z, {i : Fin m | z ∈ V i}.ncard ≤ n + 1 := by
  obtain ⟨V, hVo, hVsub, hVcov, hVcard⟩ := hdim M U hUo hUcov
  exact ⟨M, V, hVo, hVcov, fun i ↦ ⟨i, hVsub i⟩, hVcard⟩

end CoverHelpers

section PolyhedraAndSimplices

/-- Standard barycentric coordinate simplex on `Fin m`. -/
abbrev Bary (m : ℕ) : Type :=
  {x : Fin m → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Open-coordinate support of a barycentric point `x : Bary m`. -/
noncomputable def barySupp {m : ℕ} (x : Bary m) : Finset (Fin m) :=
  by classical exact Finset.univ.filter fun i ↦ x.1 i ≠ 0

/-- Membership in `barySupp x` holds iff the corresponding coordinate is nonzero. -/
theorem mem_barySupp {m : ℕ} (x : Bary m) (i : Fin m) :
    i ∈ barySupp x ↔ x.1 i ≠ 0 := by
  classical simp [barySupp]

/-- Closed geometric simplex spanned by `s : Finset (Fin m)`. -/
abbrev ClosedSimplex {m : ℕ} (s : Finset (Fin m)) : Set (Bary m) :=
  {x : Bary m | ∀ i, i ∉ s → x.1 i = 0}

/-- Membership in `ClosedSimplex s` is equivalent to `barySupp x ⊆ s`. -/
theorem mem_closedSimplex_iff {m : ℕ} {s : Finset (Fin m)} {x : Bary m} :
    x ∈ ClosedSimplex s ↔ barySupp x ⊆ s := by
  constructor
  · intro hx i hi
    by_contra hnot
    exact (mem_barySupp x i).mp hi (hx i hnot)
  · intro hsub i hnot
    by_contra hne
    exact hnot (hsub ((mem_barySupp x i).mpr hne))

/-- Every `ClosedSimplex s` is closed in `Bary m`. -/
theorem isClosed_closedSimplex {m : ℕ} (s : Finset (Fin m)) :
    IsClosed (ClosedSimplex s) := by
  have hEq : ClosedSimplex s = ⋂ i ∈ sᶜ, {x : Bary m | x.1 i = 0} := by
    ext x
    simp [ClosedSimplex]
  rw [hEq]
  exact isClosed_biInter fun i _ ↦
    isClosed_singleton.preimage ((continuous_apply i).comp continuous_subtype_val)

/-- Geometric realization of an abstract simplicial complex `K : Finset (Fin m) → Prop`. -/
abbrev PolySet (m : ℕ) (K : Finset (Fin m) → Prop) : Set (Bary m) :=
  {x : Bary m | K (barySupp x)}

/-- Membership characterization for `PolySet`. -/
@[simp]
theorem mem_polySet_iff {m : ℕ} {K : Finset (Fin m) → Prop} {x : Bary m} :
    x ∈ PolySet m K ↔ K (barySupp x) := Iff.rfl

/-- The geometric realization of a downward-closed finite simplicial complex is closed
in `Bary m`. -/
theorem isClosed_polySet {m : ℕ} {K : Finset (Fin m) → Prop}
    (hdown : ∀ s t, s ⊆ t → K t → K s) : IsClosed (PolySet m K) := by
  have hEq : PolySet m K = ⋃ s : {s : Finset (Fin m) // K s}, ClosedSimplex s.1 := by
    ext x
    simp only [PolySet, mem_ofPred_eq, mem_iUnion, Subtype.exists]
    exact ⟨fun hx ↦ ⟨barySupp x, hx, mem_closedSimplex_iff.mpr Finset.Subset.rfl⟩,
      fun ⟨s, hs, hsub⟩ ↦ hdown _ _ (mem_closedSimplex_iff.mp hsub) hs⟩
  rw [hEq]
  exact isClosed_iUnion_of_finite fun s ↦ isClosed_closedSimplex s.1

/-- Affine simplex map `StdSimplexFun k → Bary m` determined by a vertex tuple `u`. -/
noncomputable def affineSimplex {m k : ℕ} (u : Fin (k + 1) → Fin m) :
    C(StdSimplexFun k, Bary m) where
  toFun t := by
    classical
    refine ⟨fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ u j = i), t.1 j, fun i ↦
      Finset.sum_nonneg fun j _ ↦ t.2.1 j, ?_⟩
    dsimp only
    rw [Finset.sum_fiberwise_of_maps_to (g := u) (fun _ _ ↦ Finset.mem_univ _)]
    exact t.2.2
  continuous_toFun := by
    classical
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp continuous_subtype_val

/-- Coordinate evaluation of `affineSimplex u` when `u` is injective. -/
theorem affineSimplex_apply_of_injective {m k : ℕ} {u : Fin (k + 1) → Fin m}
    (hu : Function.Injective u) (t : StdSimplexFun k) (j : Fin (k + 1)) :
    (affineSimplex u t).1 (u j) = t.1 j := by
  classical
  change ∑ j' ∈ Finset.univ.filter (fun j' ↦ u j' = u j), t.1 j' = t.1 j
  have hEq : Finset.univ.filter (fun j' ↦ u j' = u j) = {j} := by
    ext j'; simp [hu.eq_iff]
  rw [hEq, Finset.sum_singleton]

/-- `affineSimplex u t` vanishes at vertices outside `Finset.univ.image u`. -/
theorem affineSimplex_apply_of_not_mem {m k : ℕ} (u : Fin (k + 1) → Fin m)
    (t : StdSimplexFun k) {i : Fin m} (hi : i ∉ Finset.univ.image u) :
    (affineSimplex u t).1 i = 0 := by
  classical
  change ∑ j' ∈ Finset.univ.filter (fun j' ↦ u j' = i), t.1 j' = 0
  have hemp : Finset.univ.filter (fun j' ↦ u j' = i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hj
    exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  rw [hemp, Finset.sum_empty]

/-- The support of `affineSimplex u t` is contained in `Finset.univ.image u`. -/
theorem barySupp_affineSimplex_subset {m k : ℕ} (u : Fin (k + 1) → Fin m)
    (t : StdSimplexFun k) : barySupp (affineSimplex u t) ⊆ Finset.univ.image u := by
  intro i hi
  by_contra hnot
  exact (mem_barySupp _ i).mp hi (affineSimplex_apply_of_not_mem u t hnot)

/-- `affineSimplex u t` lies in `ClosedSimplex (Finset.univ.image u)`. -/
theorem affineSimplex_mem_closedSimplex {m k : ℕ} (u : Fin (k + 1) → Fin m)
    (t : StdSimplexFun k) : affineSimplex u t ∈ ClosedSimplex (Finset.univ.image u) :=
  mem_closedSimplex_iff.mpr (barySupp_affineSimplex_subset u t)

/-- Permuting vertices in `affineSimplex` corresponds to permuting barycentric coordinates. -/
theorem affineSimplex_comp_perm {m k : ℕ} (u : Fin (k + 1) → Fin m)
    (ρ : Equiv.Perm (Fin (k + 1))) (t : StdSimplexFun k) :
    affineSimplex (u ∘ ρ) t = affineSimplex u ⟨t.1 ∘ ρ.symm, fun j ↦ t.2.1 _, by
      have h := Equiv.sum_comp ρ.symm t.1
      exact h.trans t.2.2⟩ := by
  classical
  apply Subtype.ext; ext i
  change ∑ j ∈ Finset.univ.filter (fun j ↦ u (ρ j) = i), t.1 j =
    ∑ j' ∈ Finset.univ.filter (fun j' ↦ u j' = i), t.1 (ρ.symm j')
  refine Finset.sum_bij (fun j _ ↦ ρ j) ?_ ?_ ?_ ?_
  · intro j hj; simpa using hj
  · intro j₁ _ j₂ _ h; exact ρ.injective h
  · intro j' hj'; refine ⟨ρ.symm j', ?_, by simp⟩; simpa using hj'
  · intro j _; simp

/-- Restricting `affineSimplex u` along `faceEmbed r` equals `affineSimplex (u ∘ r.succAbove)`. -/
theorem affineSimplex_comp_faceEmbed {m k : ℕ} (u : Fin (k + 2) → Fin m)
    (r : Fin (k + 2)) (t : StdSimplexFun k) :
    affineSimplex u (faceEmbed r t).1 = affineSimplex (u ∘ r.succAbove) t := by
  classical
  apply Subtype.ext; ext i
  change ∑ j ∈ Finset.univ.filter (fun j ↦ u j = i), (faceEmbed r t).1.1 j =
    ∑ j' ∈ Finset.univ.filter (fun j' ↦ u (r.succAbove j') = i), t.1 j'
  have hsplit : ∑ j ∈ Finset.univ.filter (fun j ↦ u j = i), (faceEmbed r t).1.1 j =
      ∑ j : Fin (k + 2), if u j = i then (faceEmbed r t).1.1 j else 0 := by
    rw [Finset.sum_filter]
  rw [hsplit, Fin.sum_univ_succAbove _ r]
  have hr0 : (faceEmbed r t).1.1 r = 0 := by simp [faceEmbed_apply]
  simp only [hr0, ite_self, zero_add]
  have hstep : ∀ j : Fin (k + 1),
      (if u (r.succAbove j) = i then (faceEmbed r t).1.1 (r.succAbove j) else 0) =
      if u (r.succAbove j) = i then t.1 j else 0 := fun j ↦ by
    simp [faceEmbed_apply]
  simp_rw [hstep, Finset.sum_filter]

/-- Image of `s.orderEmbOfFin hs` on `Finset.univ` is `s`. -/
theorem image_orderEmbOfFin {m k : ℕ} {s : Finset (Fin m)} (hs : s.card = k + 1) :
    Finset.univ.image (s.orderEmbOfFin hs) = s := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem s hs j, fun hi ↦ by
    have hmem : i ∈ Set.range (s.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin s hs]; exact hi
    exact hmem⟩

/-- Support of `affineSimplex (s.orderEmbOfFin hs) t` is contained in `s`. -/
theorem barySupp_affineSimplex_orderEmbOfFin_subset {m k : ℕ} {s : Finset (Fin m)}
    (hs : s.card = k + 1) (t : StdSimplexFun k) :
    barySupp (affineSimplex (s.orderEmbOfFin hs) t) ⊆ s :=
  (barySupp_affineSimplex_subset _ t).trans (image_orderEmbOfFin hs).subset

/-- `affineSimplex (s.orderEmbOfFin hs) t` lies in `ClosedSimplex s`. -/
theorem affineSimplex_orderEmbOfFin_mem_closedSimplex {m k : ℕ} {s : Finset (Fin m)}
    (hs : s.card = k + 1) (t : StdSimplexFun k) :
    affineSimplex (s.orderEmbOfFin hs) t ∈ ClosedSimplex s :=
  mem_closedSimplex_iff.mpr (barySupp_affineSimplex_orderEmbOfFin_subset hs t)

/-- Inverse coordinate map `ClosedSimplex s → StdSimplexFun k` for a simplex `s` of card `k + 1`. -/
def pullBackSimplex {m k : ℕ} {s : Finset (Fin m)} (hs : s.card = k + 1) :
    C(ClosedSimplex s, StdSimplexFun k) where
  toFun x :=
    ⟨fun j ↦ x.1.1 (s.orderEmbOfFin hs j), fun j ↦ x.1.2.1 _, by
      have h1 : ∑ j : Fin (k + 1), x.1.1 (s.orderEmbOfFin hs j) = ∑ i ∈ s, x.1.1 i := by
        refine Finset.sum_bij (fun j _ ↦ s.orderEmbOfFin hs j) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.orderEmbOfFin_mem s hs j
        · intro j₁ _ j₂ _ h; exact (s.orderEmbOfFin hs).injective h
        · intro i hi
          have hmem : i ∈ Set.range (s.orderEmbOfFin hs) := by
            rw [Finset.range_orderEmbOfFin s hs]; exact hi
          obtain ⟨j, hj⟩ := hmem
          exact ⟨j, Finset.mem_univ j, hj⟩
        · intro _ _; rfl
      rw [h1]
      have h2 : ∑ i ∈ s, x.1.1 i = ∑ i : Fin m, x.1.1 i :=
        Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ x.2 i hi
      rw [h2]
      exact x.1.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    exact (continuous_apply (s.orderEmbOfFin hs j)).comp
      (continuous_subtype_val.comp continuous_subtype_val)

/-- `affineSimplex (s.orderEmbOfFin hs)` is a left inverse to `pullBackSimplex hs`. -/
theorem affineSimplex_pullBackSimplex {m k : ℕ} {s : Finset (Fin m)} (hs : s.card = k + 1)
    (x : ClosedSimplex s) :
    affineSimplex (s.orderEmbOfFin hs) (pullBackSimplex hs x) = x.1 := by
  apply Subtype.ext; ext i
  by_cases hi : i ∈ s
  · have hmem : i ∈ Set.range (s.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin s hs]; exact hi
    obtain ⟨j, rfl⟩ := hmem
    rw [affineSimplex_apply_of_injective (s.orderEmbOfFin hs).injective]
    rfl
  · have hnot : i ∉ Finset.univ.image (s.orderEmbOfFin hs) := by
      rw [image_orderEmbOfFin hs]; exact hi
    rw [affineSimplex_apply_of_not_mem _ _ hnot, x.2 i hi]

/-- `pullBackSimplex hs` is a left inverse to `affineSimplex (s.orderEmbOfFin hs)`. -/
theorem pullBackSimplex_affineSimplex {m k : ℕ} {s : Finset (Fin m)} (hs : s.card = k + 1)
    (t : StdSimplexFun k) :
    pullBackSimplex hs ⟨affineSimplex (s.orderEmbOfFin hs) t,
      affineSimplex_orderEmbOfFin_mem_closedSimplex hs t⟩ = t := by
  apply Subtype.ext; ext j
  change (affineSimplex (s.orderEmbOfFin hs) t).1 (s.orderEmbOfFin hs j) = t.1 j
  exact affineSimplex_apply_of_injective (s.orderEmbOfFin hs).injective t j

/-- Induced piecewise-linear map `Bary m₂ → Bary m₁` of a vertex map `π : Fin m₂ → Fin m₁`. -/
noncomputable def simpMapBary {m₁ m₂ : ℕ} (π : Fin m₂ → Fin m₁) :
    C(Bary m₂, Bary m₁) where
  toFun x := by
    classical
    refine ⟨fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ π j = i), x.1 j,
      fun i ↦ Finset.sum_nonneg fun j _ ↦ x.2.1 j, ?_⟩
    dsimp only
    rw [Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ Finset.mem_univ _)]
    exact x.2.2
  continuous_toFun := by
    classical
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp continuous_subtype_val

/-- Support of `simpMapBary π x` equals `(barySupp x).image π`. -/
theorem barySupp_simpMapBary {m₁ m₂ : ℕ} (π : Fin m₂ → Fin m₁) (x : Bary m₂) :
    barySupp (simpMapBary π x) = (barySupp x).image π := by
  classical
  ext i
  simp only [mem_barySupp, Finset.mem_image]
  change (∑ j ∈ Finset.univ.filter (fun j ↦ π j = i), x.1 j) ≠ 0 ↔ ∃ j, x.1 j ≠ 0 ∧ π j = i
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    exact Finset.sum_eq_zero fun j hj ↦ by
      by_contra hj0
      exact hall j hj0 (Finset.mem_filter.mp hj).2
  · rintro ⟨j, hjne, hπj⟩ hsum
    have hge : x.1 j ≤ ∑ j' ∈ Finset.univ.filter (fun j' ↦ π j' = i), x.1 j' :=
      Finset.single_le_sum (fun j' _ ↦ x.2.1 j') (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hπj⟩)
    have hpos : 0 < x.1 j := lt_of_le_of_ne (x.2.1 j) (Ne.symm hjne)
    linarith

/-- `simpMapBary π` sends `affineSimplex u t` to `affineSimplex (π ∘ u) t`. -/
theorem simpMapBary_affineSimplex {m₁ m₂ k : ℕ} (π : Fin m₂ → Fin m₁)
    (u : Fin (k + 1) → Fin m₂) (t : StdSimplexFun k) :
    simpMapBary π (affineSimplex u t) = affineSimplex (π ∘ u) t := by
  classical
  apply Subtype.ext; ext i
  change ∑ j ∈ Finset.univ.filter (fun j ↦ π j = i),
      (∑ r ∈ Finset.univ.filter (fun r ↦ u r = j), t.1 r) =
    ∑ r ∈ Finset.univ.filter (fun r ↦ π (u r) = i), t.1 r
  rw [← Finset.sum_biUnion]
  · congr 1; ext r; simp
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    exact hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2)

/-- Partition of unity subordinate to a finite open cover `V : Fin m → Set Z` of a compact
Hausdorff space `Z`. -/
theorem exists_partition_of_unity {Z : Type u} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] {m : ℕ} (V : Fin m → Set Z)
    (hVo : ∀ i, IsOpen (V i)) (hVcov : (⋃ i, V i) = univ) :
    ∃ κ : C(Z, Bary m), ∀ (z : Z) (i : Fin m), (κ z).1 i ≠ 0 → z ∈ V i := by
  obtain ⟨V', hV'o, hV'cl, hV'cov⟩ := exists_closed_shrinking_of_normal m V hVo hVcov
  have hfn : ∀ i : Fin m, ∃ φ : C(Z, ℝ),
      EqOn φ 0 (V i)ᶜ ∧ EqOn φ 1 (closure (V' i)) ∧ ∀ z, φ z ∈ Icc (0 : ℝ) 1 := fun i ↦
    exists_continuous_zero_one_of_isClosed (hVo i).isClosed_compl isClosed_closure
      (disjoint_compl_left_iff_subset.mpr (hV'cl i))
  choose φ hφ0 hφ1 hφI using hfn
  have hsum_pos : ∀ z : Z, 0 < ∑ i : Fin m, φ i z := fun z ↦ by
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hV'cov ▸ mem_univ z)
    have h1 : φ i₀ z = 1 := hφ1 i₀ (subset_closure hi₀)
    have hle : φ i₀ z ≤ ∑ i : Fin m, φ i z :=
      Finset.single_le_sum (fun i _ ↦ (hφI i z).1) (Finset.mem_univ i₀)
    linarith
  have hsum_cont : Continuous (fun z : Z ↦ ∑ i : Fin m, φ i z) :=
    continuous_finsetSum _ fun i _ ↦ (φ i).continuous
  let κfun : Z → Bary m := fun z ↦
    ⟨fun i ↦ φ i z / ∑ j : Fin m, φ j z,
      fun i ↦ div_nonneg (hφI i z).1 (hsum_pos z).le, by
        rw [← Finset.sum_div]
        exact div_self (hsum_pos z).ne'⟩
  have hκ_cont : Continuous κfun :=
    Continuous.subtype_mk
      (continuous_pi fun i ↦ (φ i).continuous.div hsum_cont fun z ↦ (hsum_pos z).ne') _
  refine ⟨⟨κfun, hκ_cont⟩, fun z i hne ↦ ?_⟩
  by_contra hnot
  have h0 : φ i z = 0 := hφ0 i hnot
  apply hne
  change φ i z / ∑ j : Fin m, φ j z = 0
  rw [h0, zero_div]

/-- Gluing a continuous extension over a single new maximal simplex `s` onto a downward-closed
subcomplex `K`. -/
theorem glue_simplex_extension {m k n : ℕ} {K : Finset (Fin m) → Prop}
    (hdown : ∀ s t, s ⊆ t → K t → K s)
    {s : Finset (Fin m)} (hs : s.card = k + 1) (hs_not : ¬ K s)
    (hs_bdry : ∀ t, t ⊂ s → K t)
    (g : C(PolySet m K, StdSphere n))
    (h : C(StdSimplexFun k, StdSphere n))
    (hagree : ∀ t : StdSimplexBdry k,
      h t.1 = g ⟨affineSimplex (s.orderEmbOfFin hs) t.1, by
        have hsub := barySupp_affineSimplex_orderEmbOfFin_subset hs t.1
        have hne : barySupp (affineSimplex (s.orderEmbOfFin hs) t.1) ≠ s := by
          obtain ⟨j, hj⟩ := t.2
          intro hEq
          have hmem : s.orderEmbOfFin hs j ∈ barySupp (affineSimplex (s.orderEmbOfFin hs) t.1) := by
            rw [hEq]; exact Finset.orderEmbOfFin_mem s hs j
          rw [mem_barySupp, affineSimplex_apply_of_injective (s.orderEmbOfFin hs).injective] at hmem
          exact hmem hj
        exact hs_bdry _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)⟩) :
    ∃ g' : C(PolySet m (fun t ↦ K t ∨ t = s), StdSphere n),
      (∀ x : PolySet m K, g' ⟨x.1, Or.inl x.2⟩ = g x) ∧
      (∀ t : StdSimplexFun k,
        g' ⟨affineSimplex (s.orderEmbOfFin hs) t, by
          have hsub := barySupp_affineSimplex_orderEmbOfFin_subset hs t
          by_cases hEq : barySupp (affineSimplex (s.orderEmbOfFin hs) t) = s
          · exact Or.inr hEq
          · exact Or.inl (hs_bdry _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩))⟩ = h t) := by
  classical
  let K' : Finset (Fin m) → Prop := fun t ↦ K t ∨ t = s
  have hUnion : PolySet m K' = PolySet m K ∪ ClosedSimplex s := by
    ext x
    simp only [PolySet, K', mem_ofPred_eq, mem_union]
    constructor
    · rintro (hx | hEq)
      · exact Or.inl hx
      · exact Or.inr (mem_closedSimplex_iff.mpr (hEq ▸ Finset.Subset.rfl))
    · rintro (hx | hsub)
      · exact Or.inl hx
      · have hsub' : barySupp x ⊆ s := mem_closedSimplex_iff.mp hsub
        by_cases hEq : barySupp x = s
        · exact Or.inr hEq
        · exact Or.inl (hs_bdry _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hEq⟩))
  have hA1 : IsClosed (PolySet m K) := isClosed_polySet hdown
  have hA2 : IsClosed (ClosedSimplex s) := isClosed_closedSimplex s
  let pt0 : StdSimplexFun k :=
    ⟨fun j ↦ if j = 0 then (1 : ℝ) else 0,
      fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
  let raw : Bary m → StdSphere n := fun x ↦
    if hx : x ∈ ClosedSimplex s then h (pullBackSimplex hs ⟨x, hx⟩)
    else if hxK : x ∈ PolySet m K then g ⟨x, hxK⟩
    else h pt0
  have hraw_on_K : ∀ x (hx : x ∈ PolySet m K), raw x = g ⟨x, hx⟩ := fun x hx ↦ by
    by_cases hxs : x ∈ ClosedSimplex s
    · simp only [raw, hxs, ↓reduceDIte]
      have hbdry : ∃ j : Fin (k + 1), (pullBackSimplex hs ⟨x, hxs⟩).1 j = 0 := by
        by_contra hnot
        push Not at hnot
        have hEq : barySupp x = s := by
          apply Finset.Subset.antisymm (mem_closedSimplex_iff.mp hxs)
          intro i hi
          have hmem : i ∈ Set.range (s.orderEmbOfFin hs) := by
            rw [Finset.range_orderEmbOfFin s hs]; exact hi
          obtain ⟨j, rfl⟩ := hmem
          exact (mem_barySupp x _).mpr (hnot j)
        exact hs_not (hEq ▸ hx)
      have h1 := hagree ⟨pullBackSimplex hs ⟨x, hxs⟩, hbdry⟩
      rw [h1]
      congr 1
      exact Subtype.ext (affineSimplex_pullBackSimplex hs ⟨x, hxs⟩)
    · simp only [raw, hxs, ↓reduceDIte, hx]
  have hcont : ContinuousOn raw (PolySet m K') := by
    rw [hUnion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA1 hA2
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (PolySet m K).domRestrict raw = g := funext fun x ↦ hraw_on_K x.1 x.2
      rw [hEq]
      exact g.continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (ClosedSimplex s).domRestrict raw = fun x ↦ h (pullBackSimplex hs x) :=
        funext fun x ↦ by
          change raw x.1 = h (pullBackSimplex hs x)
          simp only [raw, x.2, ↓reduceDIte]
      rw [hEq]
      exact h.continuous.comp (pullBackSimplex hs).continuous
  refine ⟨⟨fun x ↦ raw x.1, continuousOn_iff_continuous_domRestrict.mp hcont⟩,
    fun x ↦ hraw_on_K x.1 x.2, fun t ↦ ?_⟩
  have hmem : affineSimplex (s.orderEmbOfFin hs) t ∈ ClosedSimplex s :=
    affineSimplex_orderEmbOfFin_mem_closedSimplex hs t
  change raw (affineSimplex (s.orderEmbOfFin hs) t) = h t
  simp only [raw, hmem, ↓reduceDIte]
  rw [pullBackSimplex_affineSimplex hs t]

/-- Extending a sphere-valued map from a subcomplex `L` to `L ∪ K^{(d+2)}` skeleton by skeleton. -/
theorem exists_skeleton_extension {m d : ℕ} {K L : Finset (Fin m) → Prop}
    (hKdown : ∀ s t, s ⊆ t → K t → K s) (hLdown : ∀ s t, s ⊆ t → L t → L s)
    (g : C(PolySet m L, StdSphere (d + 2))) :
    ∃ gbar : C(PolySet m (fun s ↦ L s ∨ (K s ∧ s.card ≤ d + 3)), StdSphere (d + 2)),
      ∀ x : PolySet m L, gbar ⟨x.1, Or.inl x.2⟩ = g x := by
  classical
  let e0 : StdSphere (d + 2) :=
    ⟨WithLp.toLp 2 (fun j : Fin (d + 3) ↦ if j = 0 then (1 : ℝ) else 0), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 (fun j : Fin (d + 3) ↦ if j = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Finset.sum_ite_eq']
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin (d + 3) ↦ if j = 0 then (1 : ℝ) else 0))]⟩
  have hstep : ∀ (r : ℕ), r ≤ d + 3 →
      ∃ gr : C(PolySet m (fun s ↦ L s ∨ (K s ∧ s.card ≤ r)), StdSphere (d + 2)),
        ∀ x : PolySet m L, gr ⟨x.1, Or.inl x.2⟩ = g x := by
    intro r
    induction r with
    | zero =>
      intro _
      have hmem0 : ∀ x : PolySet m (fun s ↦ L s ∨ (K s ∧ s.card ≤ 0)), x.1 ∈ PolySet m L :=
        fun x ↦ by
          rcases x.2 with hL | ⟨_, hc⟩
          · exact hL
          · exfalso
            have hemp : barySupp x.1 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
            have h0 : ∑ i : Fin m, x.1.1 i = 0 := Finset.sum_eq_zero fun i _ ↦ by
              by_contra hne
              have hmem : i ∈ barySupp x.1 := (mem_barySupp x.1 i).mpr hne
              rw [hemp] at hmem; exact Finset.notMem_empty i hmem
            linarith [x.1.2.2]
      exact ⟨⟨fun x ↦ g ⟨x.1, hmem0 x⟩,
        g.continuous.comp (continuous_subtype_val.subtype_mk hmem0)⟩, fun _ ↦ rfl⟩
    | succ r ihr =>
      intro hr
      obtain ⟨gr, hgr⟩ := ihr (Nat.le_of_succ_le hr)
      let Kr : Finset (Fin m) → Prop := fun s ↦ L s ∨ (K s ∧ s.card ≤ r)
      have hKrdown : ∀ s t, s ⊆ t → Kr t → Kr s := fun s t hst ht ↦ by
        rcases ht with hL | ⟨hK, hc⟩
        · exact Or.inl (hLdown s t hst hL)
        · exact Or.inr ⟨hKdown s t hst hK, (Finset.card_le_card hst).trans hc⟩
      let S : Finset (Finset (Fin m)) :=
        Finset.univ.filter fun s ↦ K s ∧ ¬ L s ∧ s.card = r + 1
      have hind : ∀ T : Finset (Finset (Fin m)), T ⊆ S →
          ∃ gT : C(PolySet m (fun s ↦ Kr s ∨ s ∈ T), StdSphere (d + 2)),
            ∀ x : PolySet m Kr, gT ⟨x.1, Or.inl x.2⟩ = gr x := by
        intro T
        induction T using Finset.induction with
        | empty =>
          intro _
          have hmemE : ∀ x : PolySet m (fun s ↦ Kr s ∨ s ∈ (∅ : Finset (Finset (Fin m)))),
              x.1 ∈ PolySet m Kr := fun x ↦ by
            rcases x.2 with h | h
            · exact h
            · exact absurd h (Finset.notMem_empty _)
          refine ⟨⟨fun x ↦ gr ⟨x.1, hmemE x⟩,
            gr.continuous.comp (continuous_subtype_val.subtype_mk hmemE)⟩, fun _ ↦ rfl⟩
        | @insert s T hsT ihT =>
          intro hsub
          have hTsub : T ⊆ S := (Finset.subset_insert s T).trans hsub
          obtain ⟨gT, hgT⟩ := ihT hTsub
          have hsS := Finset.mem_filter.mp (hsub (Finset.mem_insert_self s T))
          have hsK : K s := hsS.2.1
          have hsnotL : ¬ L s := hsS.2.2.1
          have hscard : s.card = r + 1 := hsS.2.2.2
          let KT : Finset (Fin m) → Prop := fun t ↦ Kr t ∨ t ∈ T
          have hKTdown : ∀ a b, a ⊆ b → KT b → KT a := fun a b hab hb ↦ by
            rcases hb with hKr | hbT
            · exact Or.inl (hKrdown a b hab hKr)
            · by_cases heq : a = b
              · exact Or.inr (heq ▸ hbT)
              · have hbS := Finset.mem_filter.mp (hTsub hbT)
                have hlt : a.card < b.card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hab, heq⟩)
                have hle : a.card ≤ r := by omega
                exact Or.inl (Or.inr ⟨hKdown a b hab hbS.2.1, hle⟩)
          have hsnotKT : ¬ KT s := by
            rintro ((hL | ⟨_, hc⟩) | hsInT)
            · exact hsnotL hL
            · omega
            · exact hsT hsInT
          have hsbdry : ∀ t, t ⊂ s → KT t := fun t ht ↦ by
            have hlt : t.card < s.card := Finset.card_lt_card ht
            have hle : t.card ≤ r := by omega
            exact Or.inl (Or.inr ⟨hKdown t s ht.subset hsK, hle⟩)
          have hmemBdry : ∀ t : StdSimplexBdry r,
              affineSimplex (s.orderEmbOfFin hscard) t.1 ∈ PolySet m KT := fun t ↦ by
            have hsub' := barySupp_affineSimplex_orderEmbOfFin_subset hscard t.1
            have hne : barySupp (affineSimplex (s.orderEmbOfFin hscard) t.1) ≠ s := by
              obtain ⟨j, hj⟩ := t.2
              intro hEq
              have hmem : s.orderEmbOfFin hscard j ∈
                  barySupp (affineSimplex (s.orderEmbOfFin hscard) t.1) := by
                rw [hEq]; exact Finset.orderEmbOfFin_mem s hscard j
              rw [mem_barySupp,
                affineSimplex_apply_of_injective (s.orderEmbOfFin hscard).injective] at hmem
              exact hmem hj
            exact hsbdry _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hne⟩)
          let fb : C(StdSimplexBdry r, StdSphere (d + 2)) :=
            ⟨fun t ↦ gT ⟨affineSimplex (s.orderEmbOfFin hscard) t.1, hmemBdry t⟩,
              gT.continuous.comp (((affineSimplex (s.orderEmbOfFin hscard)).continuous.comp
                continuous_subtype_val).subtype_mk hmemBdry)⟩
          have hexExt : ∃ hExt : C(StdSimplexFun r, StdSphere (d + 2)),
              ∀ t : StdSimplexBdry r, hExt t.1 = fb t := by
            cases r with
            | zero =>
              refine ⟨ContinuousMap.const _ e0, fun t ↦ ?_⟩
              obtain ⟨j, hj⟩ := t.2
              fin_cases j
              have h1 := t.1.2.2
              rw [Fin.sum_univ_one] at h1
              exact absurd (hj.symm.trans h1) zero_ne_one
            | succ k =>
              exact exists_extension_stdSimplex_of_lt (k := k) (n := d + 2) (by omega) fb
          obtain ⟨hExt, hhExt⟩ := hexExt
          obtain ⟨g', hg'1, _⟩ := glue_simplex_extension hKTdown hscard hsnotKT hsbdry gT hExt
            (fun t ↦ hhExt t)
          have hmemIns : ∀ x : PolySet m (fun t ↦ Kr t ∨ t ∈ insert s T),
              x.1 ∈ PolySet m (fun t ↦ KT t ∨ t = s) := fun x ↦ by
            rcases x.2 with hKr | hxins
            · exact Or.inl (Or.inl hKr)
            · rcases Finset.mem_insert.mp hxins with hEq | hxT
              · exact Or.inr hEq
              · exact Or.inl (Or.inr hxT)
          refine ⟨⟨fun x ↦ g' ⟨x.1, hmemIns x⟩,
            g'.continuous.comp (continuous_subtype_val.subtype_mk hmemIns)⟩, fun x ↦ ?_⟩
          exact (hg'1 ⟨x.1, Or.inl x.2⟩).trans (hgT x)
      obtain ⟨gS, hgS⟩ := hind S Finset.Subset.rfl
      have hmemS : ∀ x : PolySet m (fun s ↦ L s ∨ (K s ∧ s.card ≤ r + 1)),
          x.1 ∈ PolySet m (fun s ↦ Kr s ∨ s ∈ S) := fun x ↦ by
        rcases x.2 with hL | ⟨hK, hc⟩
        · exact Or.inl (Or.inl hL)
        · by_cases hL' : L (barySupp x.1)
          · exact Or.inl (Or.inl hL')
          · by_cases hle : (barySupp x.1).card ≤ r
            · exact Or.inl (Or.inr ⟨hK, hle⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK, hL', by omega⟩)
      refine ⟨⟨fun x ↦ gS ⟨x.1, hmemS x⟩,
        gS.continuous.comp (continuous_subtype_val.subtype_mk hmemS)⟩, fun x ↦ ?_⟩
      exact (hgS ⟨x.1, Or.inl x.2⟩).trans (hgr x)
  exact hstep (d + 3) le_rfl

end PolyhedraAndSimplices

section AlternatingAndPinching

/-- Adjacent-transposition slide permutation sending `a` to `a + len` and shifting intermediate
entries down by `1`, with sign `(-1) ^ len`. -/
private def slidePerm {k : ℕ} :
    (len : ℕ) → (a : Fin (k + 1)) → a.1 + len ≤ k → Equiv.Perm (Fin (k + 1))
  | 0, _, _ => 1
  | len + 1, a, h =>
    Equiv.swap ⟨a.1 + len, by omega⟩ ⟨a.1 + len + 1, by omega⟩ *
      slidePerm len a (by omega)

private lemma sign_slidePerm {k : ℕ} :
    ∀ (len : ℕ) (a : Fin (k + 1)) (h : a.1 + len ≤ k),
      (Equiv.Perm.sign (slidePerm len a h) : ℤ) = (-1 : ℤ) ^ len
  | 0, _, _ => by simp [slidePerm]
  | len + 1, a, h => by
    simp only [slidePerm, map_mul, Units.val_mul]
    rw [sign_slidePerm len a (by omega)]
    have hne : (⟨a.1 + len, by omega⟩ : Fin (k + 1)) ≠ ⟨a.1 + len + 1, by omega⟩ := by
      intro heq
      have hval : a.1 + len = a.1 + len + 1 := congrArg Fin.val heq
      omega
    rw [Equiv.Perm.sign_swap hne]
    simp [pow_succ, mul_comm]

private lemma slidePerm_apply {k : ℕ} :
    ∀ (len : ℕ) (a : Fin (k + 1)) (h : a.1 + len ≤ k) (x : Fin (k + 1)),
      (slidePerm len a h x).1 =
        if x.1 < a.1 then x.1
        else if x.1 = a.1 then a.1 + len
        else if x.1 ≤ a.1 + len then x.1 - 1
        else x.1
  | 0, a, _, x => by
    simp only [slidePerm, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | len + 1, a, h, x => by
    simp only [slidePerm, Equiv.Perm.coe_mul, Function.comp_apply]
    let p : Fin (k + 1) := ⟨a.1 + len, by omega⟩
    let q : Fin (k + 1) := ⟨a.1 + len + 1, by omega⟩
    let y : Fin (k + 1) := slidePerm len a (by omega) x
    have hy : y.1 =
        if x.1 < a.1 then x.1
        else if x.1 = a.1 then a.1 + len
        else if x.1 ≤ a.1 + len then x.1 - 1
        else x.1 := slidePerm_apply len a (by omega) x
    change (Equiv.swap p q y).1 = _
    by_cases hyp : y = p
    · rw [hyp, Equiv.swap_apply_left]
      have hyval : y.1 = a.1 + len := congrArg Fin.val hyp
      rw [hyval] at hy
      change a.1 + len + 1 = _
      split_ifs at hy ⊢ <;> omega
    · by_cases hyq : y = q
      · rw [hyq, Equiv.swap_apply_right]
        have hyval : y.1 = a.1 + len + 1 := congrArg Fin.val hyq
        rw [hyval] at hy
        change a.1 + len = _
        split_ifs at hy ⊢ <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne hyp hyq]
        have hy1 : y.1 ≠ a.1 + len := fun heq ↦ hyp (Fin.ext heq)
        have hy2 : y.1 ≠ a.1 + len + 1 := fun heq ↦ hyq (Fin.ext heq)
        rw [hy] at hy1 hy2 ⊢
        split_ifs at hy1 hy2 ⊢ <;> omega

/-- If `c` is alternating on `(k + 1)`-tuples and vanishes on non-injective tuples, then its
simplicial coboundary vanishes on every non-injective `(k + 2)`-tuple. -/
theorem alternating_coboundary_eq_zero_of_not_injective {α : Type*} {k : ℕ}
    (c : (Fin (k + 1) → α) → ℤ)
    (hperm : ∀ (u : Fin (k + 1) → α) (ρ : Equiv.Perm (Fin (k + 1))),
      c (u ∘ ρ) = (Equiv.Perm.sign ρ : ℤ) * c u)
    (hdup : ∀ u : Fin (k + 1) → α, ¬ Function.Injective u → c u = 0)
    (w : Fin (k + 2) → α) (hw : ¬ Function.Injective w) :
    rawASCoboundary k c w = 0 := by
  have hex : ∃ a b : Fin (k + 2), a < b ∧ w a = w b := by
    by_contra hnone
    push Not at hnone
    apply hw
    intro x y hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd hxy (hnone x y hlt)
    · exact heq
    · exact absurd hxy.symm (hnone y x hgt)
  obtain ⟨a, b, hab, hwab⟩ := hex
  have hother : ∀ r : Fin (k + 2), r ≠ a → r ≠ b → c (w ∘ r.succAbove) = 0 := fun r hra hrb ↦ by
    apply hdup
    obtain ⟨ia, hia⟩ := Fin.exists_succAbove_eq hra.symm
    obtain ⟨ib, hib⟩ := Fin.exists_succAbove_eq hrb.symm
    intro hinj
    have hEq : ia = ib := hinj (by simp [hia, hib, hwab])
    have habEq : a = b := hia.symm.trans (congrArg r.succAbove hEq |>.trans hib)
    exact hab.ne habEq
  rw [rawASCoboundary]
  have hsum : ∑ r : Fin (k + 2), (-1 : ℤ) ^ (r : ℕ) * c (w ∘ r.succAbove) =
      (-1 : ℤ) ^ (a : ℕ) * c (w ∘ a.succAbove) + (-1 : ℤ) ^ (b : ℕ) * c (w ∘ b.succAbove) := by
    rw [Finset.sum_eq_add a b hab.ne]
    · rintro r _ ⟨hra, hrb⟩; rw [hother r hra hrb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hsum]
  let a' : Fin (k + 1) := ⟨a.1, by omega⟩
  let len : ℕ := b.1 - a.1 - 1
  have hlen : a'.1 + len ≤ k := by dsimp [a', len]; omega
  let ρ : Equiv.Perm (Fin (k + 1)) := slidePerm len a' hlen
  have hcomp : w ∘ b.succAbove = (w ∘ a.succAbove) ∘ ρ := by
    funext x
    simp only [Function.comp_apply]
    have hρx := slidePerm_apply len a' hlen x
    by_cases h1 : x.1 < a.1
    · have hval : (ρ x).1 = x.1 := by
        dsimp [ρ]; rw [hρx]; simp only [a', h1, ↓reduceIte]
      have ha_s : (a.succAbove (ρ x)).1 = x.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hval ▸ h1))]
        exact hval
      have hb_s : (b.succAbove x).1 = x.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change x.1 < b.1; omega))]
        rfl
      exact congrArg w (Fin.ext (hb_s.trans ha_s.symm))
    · by_cases h2 : x.1 = a.1
      · have hval : (ρ x).1 = b.1 - 1 := by
          dsimp [ρ]; rw [hρx]; dsimp [a', len]; split_ifs; omega
        have ha_s : a.succAbove (ρ x) = b := by
          apply Fin.ext
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change a.1 ≤ (ρ x).1; omega))]
          change (ρ x).1 + 1 = b.1; omega
        have hb_s : b.succAbove x = a := by
          apply Fin.ext
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change x.1 < b.1; omega))]
          exact h2
        rw [ha_s, hb_s, hwab]
      · by_cases h3 : x.1 ≤ a.1 + len
        · have hval : (ρ x).1 = x.1 - 1 := by
            dsimp [ρ]; rw [hρx]; dsimp [a', len]; split_ifs; omega
          have ha_s : (a.succAbove (ρ x)).1 = x.1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change a.1 ≤ (ρ x).1; omega))]
            change (ρ x).1 + 1 = x.1; omega
          have hb_s : (b.succAbove x).1 = x.1 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change x.1 < b.1; omega))]
            rfl
          exact congrArg w (Fin.ext (hb_s.trans ha_s.symm))
        · have hval : (ρ x).1 = x.1 := by
            dsimp [ρ]; rw [hρx]; dsimp [a', len]; split_ifs; omega
          have ha_s : (a.succAbove (ρ x)).1 = x.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change a.1 ≤ (ρ x).1; omega))]
            change (ρ x).1 + 1 = x.1 + 1; omega
          have hb_s : (b.succAbove x).1 = x.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change b.1 ≤ x.1; omega))]
            rfl
          exact congrArg w (Fin.ext (hb_s.trans ha_s.symm))
  rw [hcomp, hperm (w ∘ a.succAbove) ρ, sign_slidePerm len a' hlen]
  have hpow : (-1 : ℤ) ^ (b : ℕ) * (-1 : ℤ) ^ len = -((-1 : ℤ) ^ (a : ℕ)) := by
    have hb_eq : (b : ℕ) = (a : ℕ) + len + 1 := by dsimp [len]; omega
    rw [hb_eq, ← pow_add]
    have hsplit : (a : ℕ) + len + 1 + len = (a : ℕ) + (2 * len + 1) := by omega
    rw [hsplit, pow_add, pow_succ, pow_mul]
    norm_num
  calc (-1 : ℤ) ^ (a : ℕ) * c (w ∘ a.succAbove) +
        (-1 : ℤ) ^ (b : ℕ) * ((-1 : ℤ) ^ len * c (w ∘ a.succAbove))
      = ((-1 : ℤ) ^ (a : ℕ) + (-1 : ℤ) ^ (b : ℕ) * (-1 : ℤ) ^ len) *
          c (w ∘ a.succAbove) := by ring
    _ = 0 := by rw [hpow, add_neg_cancel, zero_mul]

/-- Order-embedding of `s.erase (s.orderEmbOfFin hs r)` equals
`(s.orderEmbOfFin hs) ∘ r.succAbove`. -/
theorem orderEmbOfFin_erase_eq_comp_succAbove {m k : ℕ} {s : Finset (Fin m)}
    (hs : s.card = k + 2) (r : Fin (k + 2)) :
    let τ := s.erase (s.orderEmbOfFin hs r)
    have hτ : τ.card = k + 1 := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s hs r), hs]; rfl
    ⇑(τ.orderEmbOfFin hτ) = (s.orderEmbOfFin hs) ∘ r.succAbove := by
  intro τ hτ
  have hstrict : StrictMono ((s.orderEmbOfFin hs) ∘ r.succAbove) :=
    (s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove r)
  have hmem : ∀ j : Fin (k + 1), s.orderEmbOfFin hs (r.succAbove j) ∈ τ := fun j ↦ by
    refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem s hs _⟩
    intro heq
    exact Fin.succAbove_ne r j ((s.orderEmbOfFin hs).injective heq)
  exact (Finset.orderEmbOfFin_unique hτ hmem hstrict).symm

/-- Any boundary point of a `(d + 3)`-simplex in `K` lies in `PolySet m (L ∪ K^{(d+2)})`. -/
theorem affineSimplex_orderEmbOfFin_bdry_mem_base {m d : ℕ} {K L : Finset (Fin m) → Prop}
    (hKdown : ∀ s t, s ⊆ t → K t → K s) {σ : Finset (Fin m)} (hσK : K σ)
    (hσcard : σ.card = d + 4) (t : StdSimplexBdry (d + 3)) :
    affineSimplex (σ.orderEmbOfFin hσcard) t.1 ∈
      PolySet m (fun s ↦ L s ∨ (K s ∧ s.card ≤ d + 3)) := by
  have hsub := barySupp_affineSimplex_orderEmbOfFin_subset hσcard t.1
  have hne : barySupp (affineSimplex (σ.orderEmbOfFin hσcard) t.1) ≠ σ := by
    obtain ⟨j, hj⟩ := t.2
    intro hEq
    have hmem : σ.orderEmbOfFin hσcard j ∈
        barySupp (affineSimplex (σ.orderEmbOfFin hσcard) t.1) := by
      rw [hEq]; exact Finset.orderEmbOfFin_mem σ hσcard j
    rw [mem_barySupp,
      affineSimplex_apply_of_injective (σ.orderEmbOfFin hσcard).injective] at hmem
    exact hmem hj
  have hlt : (barySupp (affineSimplex (σ.orderEmbOfFin hσcard) t.1)).card < σ.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  exact Or.inr ⟨hKdown _ _ hsub hσK, by omega⟩

/-- Inductive face-pinching step on a finite collection `T` of `(d + 2)`-simplices in `K \ L`:
modifies `g₀` on `PolySet m (L ∪ K^{(d+2)})` while fixing `PolySet m L`, shifting the boundary
degree of every `(d + 3)`-simplex `σ ∈ K` by the signed sum of `shift τ` over its faces `τ ∈ T`. -/
theorem exists_facePinch_on_skeleton {m d : ℕ} {K L : Finset (Fin m) → Prop}
    (hKdown : ∀ s t, s ⊆ t → K t → K s) (hLdown : ∀ s t, s ⊆ t → L t → L s)
    (g₀ : C(PolySet m (fun s ↦ L s ∨ (K s ∧ s.card ≤ d + 3)), StdSphere (d + 2)))
    (shift : Finset (Fin m) → ℤ)
    (T : Finset (Finset (Fin m)))
    (hT : ∀ τ ∈ T, K τ ∧ ¬ L τ ∧ τ.card = d + 3) :
    let Kbase : Finset (Fin m) → Prop := fun s ↦ L s ∨ (K s ∧ s.card ≤ d + 3)
    ∃ g : C(PolySet m Kbase, StdSphere (d + 2)),
      (∀ x : PolySet m L, g ⟨x.1, Or.inl x.2⟩ = g₀ ⟨x.1, Or.inl x.2⟩) ∧
      ∀ (σ : Finset (Fin m)) (hσK : K σ) (hσcard : σ.card = d + 4),
        let bdryMap (h : C(PolySet m Kbase, StdSphere (d + 2))) :
            C(StdSimplexBdry (d + 3), StdSphere (d + 2)) :=
          ⟨fun t ↦ h ⟨affineSimplex (σ.orderEmbOfFin hσcard) t.1,
              affineSimplex_orderEmbOfFin_bdry_mem_base hKdown hσK hσcard t⟩,
            h.continuous.comp (((affineSimplex (σ.orderEmbOfFin hσcard)).continuous.comp
              continuous_subtype_val).subtype_mk
                (affineSimplex_orderEmbOfFin_bdry_mem_base hKdown hσK hσcard))⟩
        simplexBoundaryDeg d (bdryMap g) =
          simplexBoundaryDeg d (bdryMap g₀) +
            ∑ r : Fin (d + 4),
              if σ.erase (σ.orderEmbOfFin hσcard r) ∈ T then
                (-1 : ℤ) ^ (r : ℕ) * shift (σ.erase (σ.orderEmbOfFin hσcard r))
              else 0 := by
  classical
  intro Kbase
  induction T using Finset.induction with
  | empty =>
    exact ⟨g₀, fun _ ↦ rfl, fun σ hσK hσcard ↦ by simp⟩
  | @insert τ T hτT ihT =>
    obtain ⟨gT, hgTL, hgTdeg⟩ := ihT fun s hs ↦ hT s (Finset.mem_insert_of_mem hs)
    obtain ⟨hτK, hτnotL, hτcard⟩ := hT τ (Finset.mem_insert_self τ T)
    let Kother : Finset (Fin m) → Prop := fun s ↦ Kbase s ∧ s ≠ τ
    have hKother_down : ∀ a b, a ⊆ b → Kother b → Kother a := fun a b hab ⟨hb, hne⟩ ↦ by
      refine ⟨?_, ?_⟩
      · rcases hb with hL | ⟨hK, hc⟩
        · exact Or.inl (hLdown a b hab hL)
        · exact Or.inr ⟨hKdown a b hab hK, (Finset.card_le_card hab).trans hc⟩
      · intro rfl
        rcases hb with hL | ⟨_, hc⟩
        · exact hτnotL (hLdown a b hab hL)
        · have heq : a = b := Finset.eq_of_subset_of_card_le hab (by omega)
          exact hne heq.symm
    have hτ_bdry : ∀ t, t ⊂ τ → Kother t := fun t ht ↦ by
      have hlt : t.card < τ.card := Finset.card_lt_card ht
      exact ⟨Or.inr ⟨hKdown t τ ht.subset hτK, by omega⟩, ht.ne⟩
    have hτ_mem_Kbase : ∀ t : StdSimplexFun (d + 2),
        affineSimplex (τ.orderEmbOfFin hτcard) t ∈ PolySet m Kbase := fun t ↦ by
      have hsub := barySupp_affineSimplex_orderEmbOfFin_subset hτcard t
      exact Or.inr ⟨hKdown _ _ hsub hτK, (Finset.card_le_card hsub).trans (by omega)⟩
    let f₀ : C(StdSimplexFun (d + 2), StdSphere (d + 2)) :=
      ⟨fun t ↦ gT ⟨affineSimplex (τ.orderEmbOfFin hτcard) t, hτ_mem_Kbase t⟩,
        gT.continuous.comp ((affineSimplex (τ.orderEmbOfFin hτcard)).continuous.subtype_mk
          hτ_mem_Kbase)⟩
    obtain ⟨f₁, hf₁_bdry, hf₁_deg⟩ := exists_facePinch_simplexBoundaryDeg d f₀ (shift τ)
    let gT_res : C(PolySet m Kother, StdSphere (d + 2)) :=
      ⟨fun x ↦ gT ⟨x.1, x.2.1⟩,
        gT.continuous.comp (continuous_subtype_val.subtype_mk fun x ↦ x.2.1)⟩
    obtain ⟨gNew, hgNew_other, hgNew_face⟩ :=
      glue_simplex_extension hKother_down hτcard (fun h ↦ h.2 rfl) hτ_bdry gT_res f₁
        (fun t ↦ hf₁_bdry t)
    have hmem_gNew : ∀ x : PolySet m Kbase, x.1 ∈ PolySet m (fun s ↦ Kother s ∨ s = τ) :=
      fun x ↦ by
        by_cases hEq : barySupp x.1 = τ
        · exact Or.inr hEq
        · exact Or.inl ⟨x.2, hEq⟩
    let g : C(PolySet m Kbase, StdSphere (d + 2)) :=
      ⟨fun x ↦ gNew ⟨x.1, hmem_gNew x⟩,
        gNew.continuous.comp (continuous_subtype_val.subtype_mk hmem_gNew)⟩
    have hg_other : ∀ (x : PolySet m Kbase), barySupp x.1 ≠ τ → g x = gT x := fun x hne ↦ by
      have h1 := hgNew_other ⟨x.1, ⟨x.2, hne⟩⟩
      change gNew ⟨x.1, _⟩ = gT x
      convert h1 using 2
    have hg_L : ∀ x : PolySet m L, g ⟨x.1, Or.inl x.2⟩ = g₀ ⟨x.1, Or.inl x.2⟩ := fun x ↦ by
      have hne : barySupp x.1 ≠ τ := fun hEq ↦ hτnotL (hEq ▸ x.2)
      exact (hg_other ⟨x.1, Or.inl x.2⟩ hne).trans (hgTL x)
    refine ⟨g, hg_L, fun σ hσK hσcard ↦ ?_⟩
    dsimp only
    let bdryMap (h : C(PolySet m Kbase, StdSphere (d + 2))) :
        C(StdSimplexBdry (d + 3), StdSphere (d + 2)) :=
      ⟨fun t ↦ h ⟨affineSimplex (σ.orderEmbOfFin hσcard) t.1,
          affineSimplex_orderEmbOfFin_bdry_mem_base hKdown hσK hσcard t⟩,
        h.continuous.comp (((affineSimplex (σ.orderEmbOfFin hσcard)).continuous.comp
          continuous_subtype_val).subtype_mk
            (affineSimplex_orderEmbOfFin_bdry_mem_base hKdown hσK hσcard))⟩
    by_cases hsub : τ ⊆ σ
    · have hcard_sdiff : (σ \ τ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hσcard, hτcard]; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hvσ : v ∈ σ := (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)).1
      have hmem_range : v ∈ Set.range (σ.orderEmbOfFin hσcard) := by
        rw [Finset.range_orderEmbOfFin σ hσcard]; exact hvσ
      obtain ⟨r₀, hr₀⟩ := hmem_range
      have hτ_eq : σ.erase (σ.orderEmbOfFin hσcard r₀) = τ := by
        rw [hr₀]
        ext a
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hav, haσ⟩
          by_contra haτ
          have hmem : a ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨haσ, haτ⟩
          rw [hv] at hmem
          exact hav (Finset.mem_singleton.mp hmem)
        · intro haτ
          refine ⟨?_, hsub haτ⟩
          intro rfl
          exact (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self a)).2 haτ
      have hemb_eq : (σ.orderEmbOfFin hσcard) ∘ r₀.succAbove = τ.orderEmbOfFin hτcard := by
        have h1 := orderEmbOfFin_erase_eq_comp_succAbove hσcard r₀
        dsimp only at h1
        rw [← h1]
        subst hτ_eq
        rfl
      have haff_eq : ∀ x : StdSimplexFun (d + 2),
          affineSimplex (σ.orderEmbOfFin hσcard) (faceEmbed r₀ x).1 =
            affineSimplex (τ.orderEmbOfFin hτcard) x := fun x ↦
        (affineSimplex_comp_faceEmbed _ r₀ x).trans (congrArg (fun f ↦ affineSimplex f x) hemb_eq)
      have hface_old : ∀ x : StdSimplexFun (d + 2),
          bdryMap gT (faceEmbed r₀ x) = f₀ x := fun x ↦ by
        change gT ⟨affineSimplex (σ.orderEmbOfFin hσcard) (faceEmbed r₀ x).1, _⟩ =
          gT ⟨affineSimplex (τ.orderEmbOfFin hτcard) x, _⟩
        congr 1; exact Subtype.ext (haff_eq x)
      have hface_new : ∀ x : StdSimplexFun (d + 2),
          bdryMap g (faceEmbed r₀ x) = f₁ x := fun x ↦ by
        change gNew ⟨affineSimplex (σ.orderEmbOfFin hσcard) (faceEmbed r₀ x).1, _⟩ = f₁ x
        have h2 := hgNew_face x
        convert h2 using 2
        exact Subtype.ext (haff_eq x)
      have hother_pt : ∀ x : StdSimplexBdry (d + 3), x.1.1 r₀ ≠ 0 →
          bdryMap g x = bdryMap gT x := fun x hxr₀ ↦ by
        apply hg_other
        intro hsupp
        have hv_in : σ.orderEmbOfFin hσcard r₀ ∈
            barySupp (affineSimplex (σ.orderEmbOfFin hσcard) x.1) := by
          rw [mem_barySupp,
            affineSimplex_apply_of_injective (σ.orderEmbOfFin hσcard).injective]
          exact hxr₀
        rw [hsupp, ← hτ_eq] at hv_in
        exact (Finset.mem_erase.mp hv_in).1 rfl
      have hshift_eq := hf₁_deg r₀ (bdryMap gT) (bdryMap g) hface_old hface_new hother_pt
      change simplexBoundaryDeg d (bdryMap g) =
        simplexBoundaryDeg d (bdryMap g₀) + _
      rw [hshift_eq, hgTdeg σ hσK hσcard, add_assoc]
      congr 1
      have hsum_split :
          (∑ r : Fin (d + 4),
              if σ.erase (σ.orderEmbOfFin hσcard r) ∈ insert τ T then
                (-1 : ℤ) ^ (r : ℕ) * shift (σ.erase (σ.orderEmbOfFin hσcard r))
              else 0) =
          (∑ r : Fin (d + 4),
              if σ.erase (σ.orderEmbOfFin hσcard r) ∈ T then
                (-1 : ℤ) ^ (r : ℕ) * shift (σ.erase (σ.orderEmbOfFin hσcard r))
              else 0) +
          (-1 : ℤ) ^ (r₀ : ℕ) * shift τ := by
        have hterm : ∀ r : Fin (d + 4),
            (if σ.erase (σ.orderEmbOfFin hσcard r) ∈ insert τ T then
                (-1 : ℤ) ^ (r : ℕ) * shift (σ.erase (σ.orderEmbOfFin hσcard r))
              else 0) =
            (if σ.erase (σ.orderEmbOfFin hσcard r) ∈ T then
                (-1 : ℤ) ^ (r : ℕ) * shift (σ.erase (σ.orderEmbOfFin hσcard r))
              else 0) +
            (if r = r₀ then (-1 : ℤ) ^ (r₀ : ℕ) * shift τ else 0) := fun r ↦ by
          by_cases hr : r = r₀
          · subst hr
            simp [hτ_eq, hτT]
          · have hne : σ.erase (σ.orderEmbOfFin hσcard r) ≠ τ := by
              rw [← hτ_eq]
              intro hEq
              have hmem : σ.orderEmbOfFin hσcard r₀ ∈ σ.erase (σ.orderEmbOfFin hσcard r) := by
                refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem σ hσcard r₀⟩
                intro heq; exact hr ((σ.orderEmbOfFin hσcard).injective heq).symm
              rw [hEq] at hmem
              exact (Finset.mem_erase.mp hmem).1 rfl
            simp [hr, hne]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      exact hsum_split.symm
    · have hEq_map : bdryMap g = bdryMap gT := by
        apply ContinuousMap.ext; intro x
        apply hg_other
        intro hsupp
        apply hsub
        rw [← hsupp]
        exact barySupp_affineSimplex_orderEmbOfFin_subset hσcard x.1
      change simplexBoundaryDeg d (bdryMap g) =
        simplexBoundaryDeg d (bdryMap g₀) + _
      rw [hEq_map, hgTdeg σ hσK hσcard]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hne : σ.erase (σ.orderEmbOfFin hσcard r) ≠ τ := fun hEq ↦
        hsub (hEq ▸ Finset.erase_subset _ σ)
      simp [hne]

/-- Extending a map from `PolySet m (L ∪ K^{(d+2)})` to `PolySet m K` when every simplex of `K` has
cardinality at most `d + 4` and every `(d + 3)`-simplex in `K \ L` has boundary degree `0`. -/
theorem exists_top_extension_of_deg_zero {m d : ℕ} {K L : Finset (Fin m) → Prop}
    (hKdown : ∀ s t, s ⊆ t → K t → K s) (hLdown : ∀ s t, s ⊆ t → L t → L s)
    (hLK : ∀ s, L s → K s) (hKdim : ∀ s, K s → s.card ≤ d + 4)
    (g : C(PolySet m (fun s ↦ L s ∨ (K s ∧ s.card ≤ d + 3)), StdSphere (d + 2)))
    (hdeg0 : ∀ (σ : Finset (Fin m)) (hσK : K σ) (_ : ¬ L σ) (hσcard : σ.card = d + 4),
      simplexBoundaryDeg d ⟨fun t ↦ g ⟨affineSimplex (σ.orderEmbOfFin hσcard) t.1,
          affineSimplex_orderEmbOfFin_bdry_mem_base hKdown hσK hσcard t⟩,
        g.continuous.comp (((affineSimplex (σ.orderEmbOfFin hσcard)).continuous.comp
          continuous_subtype_val).subtype_mk
            (affineSimplex_orderEmbOfFin_bdry_mem_base hKdown hσK hσcard))⟩ = 0) :
    ∃ G : C(PolySet m K, StdSphere (d + 2)),
      ∀ x : PolySet m (fun s ↦ L s ∨ (K s ∧ s.card ≤ d + 3)),
        G ⟨x.1, x.2.elim (hLK _) And.left⟩ = g x := by
  classical
  let Kbase : Finset (Fin m) → Prop := fun s ↦ L s ∨ (K s ∧ s.card ≤ d + 3)
  have hKbase_down : ∀ a b, a ⊆ b → Kbase b → Kbase a := fun a b hab hb ↦ by
    rcases hb with hL | ⟨hK, hc⟩
    · exact Or.inl (hLdown a b hab hL)
    · exact Or.inr ⟨hKdown a b hab hK, (Finset.card_le_card hab).trans hc⟩
  let S : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun σ ↦ K σ ∧ ¬ L σ ∧ σ.card = d + 4
  have hind : ∀ T : Finset (Finset (Fin m)), T ⊆ S →
      ∃ gT : C(PolySet m (fun s ↦ Kbase s ∨ s ∈ T), StdSphere (d + 2)),
        ∀ x : PolySet m Kbase, gT ⟨x.1, Or.inl x.2⟩ = g x := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      have hmemE : ∀ x : PolySet m (fun s ↦ Kbase s ∨ s ∈ (∅ : Finset (Finset (Fin m)))),
          x.1 ∈ PolySet m Kbase := fun x ↦ by
        rcases x.2 with h | h
        · exact h
        · exact absurd h (Finset.notMem_empty _)
      refine ⟨⟨fun x ↦ g ⟨x.1, hmemE x⟩,
        g.continuous.comp (continuous_subtype_val.subtype_mk hmemE)⟩, fun _ ↦ rfl⟩
    | @insert σ T hσT ihT =>
      intro hsub
      have hTsub : T ⊆ S := (Finset.subset_insert σ T).trans hsub
      obtain ⟨gT, hgT⟩ := ihT hTsub
      have hσS := Finset.mem_filter.mp (hsub (Finset.mem_insert_self σ T))
      have hσK : K σ := hσS.2.1
      have hσnotL : ¬ L σ := hσS.2.2.1
      have hσcard : σ.card = d + 4 := hσS.2.2.2
      let KT : Finset (Fin m) → Prop := fun s ↦ Kbase s ∨ s ∈ T
      have hKTdown : ∀ a b, a ⊆ b → KT b → KT a := fun a b hab hb ↦ by
        rcases hb with hKb | hbT
        · exact Or.inl (hKbase_down a b hab hKb)
        · by_cases heq : a = b
          · exact Or.inr (heq ▸ hbT)
          · have hbS := Finset.mem_filter.mp (hTsub hbT)
            have hlt : a.card < b.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hab, heq⟩)
            exact Or.inl (Or.inr ⟨hKdown a b hab hbS.2.1, by omega⟩)
      have hσnotKT : ¬ KT σ := by
        rintro ((hL | ⟨_, hc⟩) | hσInT)
        · exact hσnotL hL
        · omega
        · exact hσT hσInT
      have hσbdry : ∀ t, t ⊂ σ → KT t := fun t ht ↦ by
        have hlt : t.card < σ.card := Finset.card_lt_card ht
        exact Or.inl (Or.inr ⟨hKdown t σ ht.subset hσK, by omega⟩)
      have hmemBase : ∀ t : StdSimplexBdry (d + 3),
          affineSimplex (σ.orderEmbOfFin hσcard) t.1 ∈ PolySet m Kbase := fun t ↦ by
        have hsub' := barySupp_affineSimplex_orderEmbOfFin_subset hσcard t.1
        have hne : barySupp (affineSimplex (σ.orderEmbOfFin hσcard) t.1) ≠ σ := by
          obtain ⟨j, hj⟩ := t.2
          intro hEq
          have hmem : σ.orderEmbOfFin hσcard j ∈
              barySupp (affineSimplex (σ.orderEmbOfFin hσcard) t.1) := by
            rw [hEq]; exact Finset.orderEmbOfFin_mem σ hσcard j
          rw [mem_barySupp,
            affineSimplex_apply_of_injective (σ.orderEmbOfFin hσcard).injective] at hmem
          exact hmem hj
        have hlt : (barySupp (affineSimplex (σ.orderEmbOfFin hσcard) t.1)).card < σ.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hne⟩)
        exact Or.inr ⟨hKdown _ _ hsub' hσK, by omega⟩
      let fb : C(StdSimplexBdry (d + 3), StdSphere (d + 2)) :=
        ⟨fun t ↦ g ⟨affineSimplex (σ.orderEmbOfFin hσcard) t.1, hmemBase t⟩,
          g.continuous.comp (((affineSimplex (σ.orderEmbOfFin hσcard)).continuous.comp
            continuous_subtype_val).subtype_mk hmemBase)⟩
      obtain ⟨hExt, hhExt⟩ :=
        exists_extension_of_simplexBoundaryDeg_eq_zero d fb (hdeg0 σ hσK hσnotL hσcard)
      obtain ⟨g', hg'1, _⟩ := glue_simplex_extension hKTdown hσcard hσnotKT hσbdry gT hExt
        (fun t ↦ (hhExt t).trans (hgT ⟨affineSimplex (σ.orderEmbOfFin hσcard) t.1,
          hmemBase t⟩).symm)
      have hmemIns : ∀ x : PolySet m (fun s ↦ Kbase s ∨ s ∈ insert σ T),
          x.1 ∈ PolySet m (fun s ↦ KT s ∨ s = σ) := fun x ↦ by
        rcases x.2 with hKb | hxins
        · exact Or.inl (Or.inl hKb)
        · rcases Finset.mem_insert.mp hxins with hEq | hxT
          · exact Or.inr hEq
          · exact Or.inl (Or.inr hxT)
      refine ⟨⟨fun x ↦ g' ⟨x.1, hmemIns x⟩,
        g'.continuous.comp (continuous_subtype_val.subtype_mk hmemIns)⟩, fun x ↦ ?_⟩
      exact (hg'1 ⟨x.1, Or.inl x.2⟩).trans (hgT x)
  obtain ⟨gS, hgS⟩ := hind S Finset.Subset.rfl
  have hmemS : ∀ x : PolySet m K, x.1 ∈ PolySet m (fun s ↦ Kbase s ∨ s ∈ S) := fun x ↦ by
    by_cases hL' : L (barySupp x.1)
    · exact Or.inl (Or.inl hL')
    · by_cases hle : (barySupp x.1).card ≤ d + 3
      · exact Or.inl (Or.inr ⟨x.2, hle⟩)
      · have hle4 := hKdim _ x.2
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hL', by omega⟩)
  refine ⟨⟨fun x ↦ gS ⟨x.1, hmemS x⟩,
    gS.continuous.comp (continuous_subtype_val.subtype_mk hmemS)⟩, fun x ↦ ?_⟩
  change gS ⟨x.1, _⟩ = g x
  convert hgS x using 2

end AlternatingAndPinching

end PaperLib
