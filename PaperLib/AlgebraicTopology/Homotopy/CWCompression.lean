module

public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

/-!
# Bounded-Dimension CW Compression and Finite-Connectivity Whitehead Criteria

Whitehead's theorem characterizes weak homotopy equivalences via postcomposition on free homotopy
sets `[C, -]` out of arbitrary CW complexes. Tracking cell dimensions in cellular compression
refines Whitehead's lifting and uniqueness theorem to `n`-connected continuous maps `f : C(X, Y)`
against classical CW complexes of bounded dimension:

1. **Bounded-dimension CW lifting (surjectivity up to dimension `n`)**: if `f : C(X, Y)` is
   `n`-connected and a classical CW complex `C ⊆ W` inside a Hausdorff space `W` (or a whole-space
   CW complex `univ : Set K`) has no cells in dimensions strictly greater than `n`, then every
   continuous map `g : C → Y` lifts through `f` up to homotopy (`f.comp g' ≃ g`), so
   `ContinuousMap.FreeHomotopySet.mapRight f : [C, X] → [C, Y]` is surjective;
2. **Bounded-dimension CW uniqueness (injectivity and bijectivity below dimension `n`)**: if `C`
   has no cells in dimensions at least `n`, then cylinder compression relative to `C × {0, 1}`
   shows `(f.comp g₀).Homotopic (f.comp g₁) ↔ g₀.Homotopic g₁`, making
   `ContinuousMap.FreeHomotopySet.mapRight f` bijective (`freeHomotopySetEquivOfIsEmptyCell`,
   `freeHomotopySetUnivEquivOfIsEmptyCell`);
3. **Bounded-dimension Whitehead homotopy equivalences**: if `C₁` has no cells in dimensions `≥ d`,
   `C₂` has no cells in dimensions `> d`, and `f : C(C₁, C₂)` is `d`-connected (in particular, if
   both have cells of dimension `≤ d` and `f` is `(d + 1)`-connected), then `f` is the forward map
   of a homotopy equivalence `C₁ ≃ₕ C₂` (with whole-space counterparts on `X` and `Y`);
4. **Sharpness and `[Nontrivial]` witnesses**: the antipodal map on `S^d` realizes the positive
   bounded-dimension Whitehead equivalence on a `[Nontrivial]` CW sphere, whereas for every `d : ℕ`
   (in particular `d ≥ 1`) the terminal map `S^d → PUnit` is `d`-connected between `[Nontrivial]`
   `d`-dimensional `S^d` and `0`-dimensional `PUnit` yet admits no homotopy equivalence
   `S^d ≃ₕ PUnit`, establishing sharpness of the `(d + 1)`-connectivity threshold.

## Main declarations

- `ContinuousMap.IsNConnected.exists_comp_homotopic_of_isEmpty_cell`,
  `ContinuousMap.IsNConnected.surjective_freeHomotopySet_mapRight`,
  `ContinuousMap.IsNConnected.exists_comp_homotopic_univ_of_isEmpty_cell`,
  `ContinuousMap.IsNConnected.surjective_freeHomotopySet_mapRight_univ`: bounded-dimension CW
  lifting and surjectivity on free homotopy classes up to dimension `n`.
- `ContinuousMap.IsNConnected.homotopic_of_comp_homotopic_of_isEmpty_cell`,
  `ContinuousMap.IsNConnected.comp_homotopic_comp_iff_of_isEmpty_cell`,
  `ContinuousMap.IsNConnected.injective_freeHomotopySet_mapRight`,
  `ContinuousMap.IsNConnected.bijective_freeHomotopySet_mapRight`,
  `ContinuousMap.IsNConnected.freeHomotopySetEquivOfIsEmptyCell`,
  `ContinuousMap.IsNConnected.homotopic_of_comp_homotopic_univ_of_isEmpty_cell`,
  `ContinuousMap.IsNConnected.comp_homotopic_comp_univ_iff_of_isEmpty_cell`,
  `ContinuousMap.IsNConnected.injective_freeHomotopySet_mapRight_univ`,
  `ContinuousMap.IsNConnected.bijective_freeHomotopySet_mapRight_univ`,
  `ContinuousMap.IsNConnected.freeHomotopySetUnivEquivOfIsEmptyCell`: bounded-dimension CW
  uniqueness, injectivity, and bijectivity below dimension `n`.
- `ContinuousMap.IsNConnected.homotopyEquivSubtypeOfIsEmptyCellAsymmetric`,
  `ContinuousMap.IsNConnected.homotopyEquivSubtypeOfIsEmptyCell`,
  `ContinuousMap.IsNConnected.homotopyEquivOfIsEmptyCellAsymmetric`,
  `ContinuousMap.IsNConnected.homotopyEquivOfIsEmptyCell`: asymmetric and symmetric
  bounded-dimension Whitehead homotopy equivalences on CW subspaces and whole-space CW complexes.
- `TauCeti.nontrivial_sphere_euclideanSpace_succ`,
  `TauCeti.exists_homotopyEquiv_sphere_antipodal_of_bounded_cw`,
  `TauCeti.isNConnected_const_sphere_punit`,
  `TauCeti.isEmpty_homotopyEquiv_sphere_punit`,
  `TauCeti.bounded_cw_whitehead_sharpness_sphere_punit`: `[Nontrivial]` positive witness and
  sharpness counterexample for the `(d + 1)`-connectivity threshold.
-/

public section

open Module Set Topology Topology.RelCWComplex
open scoped unitInterval Topology.Homotopy ContinuousMap

namespace ContinuousMap.IsNConnected

/-! ### Bounded-Dimension CW Lifting (Surjectivity up to Dimension `n`) -/

section SubspaceCompression

variable {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [T2Space W] {C : Set W} [CWComplex C] {f : C(X, Y)} {n : ℕ}

/-- If `f : C(X, Y)` is `n`-connected and the classical CW complex `C ⊆ W` inside a Hausdorff space
`W` has no cells of dimension strictly greater than `n`, then every continuous map `g : C(C, Y)`
lifts through `f` up to homotopy: there exists `g' : C(C, X)` with `(f.comp g').Homotopic g`. -/
theorem exists_comp_homotopic_of_isEmpty_cell (hf : f.IsNConnected n)
    (hC : ∀ m > n, IsEmpty (cell C m)) (g : C(C, Y)) :
    ∃ g' : C(C, X), (f.comp g').Homotopic g := by
  open TauCeti TauCeti.MappingCylinder in
  have hrel : ∀ k, Nonempty (cell C (k + 1)) →
      ∀ b : range (incl f),
        Subsingleton (RelHomotopyGroup (Fin k)
          ⟨TopPair.ofSubset (X := TopCat.of (MappingCylinder f)) (range (incl f)), b⟩) := by
    intro k hk b
    have hkn : k < n := by
      by_contra hge
      exact hk.elim (hC (k + 1) (by omega)).false
    exact hf.subsingleton_relHomotopyGroup_mappingCylinder (Fin k) (by simpa using hkn) b
  obtain ⟨g₁, hg₁, hrange⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (C := C) (D := ∅) (Y := TopCat.of (MappingCylinder f)) (B := range (incl f))
    (fun _ ↦ exists_mem_range_incl_joined hf.exists_joined)
    hrel ((mkBase f).comp g) (fun _ hx ↦ absurd hx (notMem_empty _))
  let ψ := inclHomeomorph f
  let g' : C(C, X) := (ψ.symm : C(range (incl f), X)).comp
    ⟨fun c ↦ (⟨g₁ c, hrange (mem_range_self c)⟩ : range (incl f)), g₁.continuous.subtype_mk _⟩
  have hg' : (incl f).comp g' = g₁ := by
    ext c
    rw [ContinuousMap.comp_apply, ← inclHomeomorph_apply_coe]
    exact congrArg Subtype.val (ψ.apply_symm_apply ⟨g₁ c, hrange (mem_range_self c)⟩)
  refine ⟨g', ?_⟩
  have h := (ContinuousMap.Homotopic.refl (proj f)).comp hg₁.homotopic.symm
  rwa [← comp_assoc, proj_comp_mkBase, id_comp, ← hg', ← comp_assoc, proj_comp_incl] at h

/-- Postcomposition with an `n`-connected map `f : C(X, Y)` is surjective on free homotopy classes
`[C, X] → [C, Y]` whenever `C` has no cells in dimensions strictly greater than `n`. -/
theorem surjective_freeHomotopySet_mapRight (hf : f.IsNConnected n)
    (hC : ∀ m > n, IsEmpty (cell C m)) :
    Function.Surjective (FreeHomotopySet.mapRight (B := C) f) := by
  intro q
  induction q using FreeHomotopySet.ind with
  | h g =>
    obtain ⟨g', hg'⟩ := hf.exists_comp_homotopic_of_isEmpty_cell hC g
    exact ⟨FreeHomotopySet.mk g', FreeHomotopySet.mk_eq_mk_iff.2 hg'⟩

/-! ### Bounded-Dimension CW Uniqueness (Injectivity and Bijectivity below Dimension `n`) -/

/-- If `f : C(X, Y)` is `n`-connected and `C ⊆ W` has no cells of dimension at least `n`, then any
two continuous maps `g₀, g₁ : C(C, X)` with `(f.comp g₀).Homotopic (f.comp g₁)` are homotopic. -/
theorem homotopic_of_comp_homotopic_of_isEmpty_cell (hf : f.IsNConnected n)
    (hC : ∀ m ≥ n, IsEmpty (cell C m)) {g₀ g₁ : C(C, X)}
    (h : (f.comp g₀).Homotopic (f.comp g₁)) : g₀.Homotopic g₁ := by
  open TauCeti TauCeti.MappingCylinder in
  have hM : ((incl f).comp g₀).Homotopic ((incl f).comp g₁) := by
    have h₀ := (incl_homotopic_mkBase_comp (f := f)).comp (ContinuousMap.Homotopic.refl g₀)
    have h₁ := (incl_homotopic_mkBase_comp (f := f)).comp (ContinuousMap.Homotopic.refl g₁)
    rw [comp_assoc] at h₀ h₁
    exact h₀.trans (((ContinuousMap.Homotopic.refl (mkBase f)).comp h).trans h₁.symm)
  obtain ⟨F⟩ := hM
  let _ := relCWComplexCylinder C (∅ : Set W)
  let Φ : C(↥(C ×ˢ (univ : Set I)), TopCat.of (MappingCylinder f)) :=
    ⟨fun p ↦ F (p.1.2, ⟨p.1.1, p.2.1⟩), by fun_prop⟩
  have hΦ : MapsTo Φ {p | (p : W × I) ∈ C ×ˢ {0, 1} ∪ ∅ ×ˢ univ} (range (incl f)) := by
    rintro ⟨⟨x, t⟩, hx, -⟩ (⟨-, (rfl | rfl)⟩ | ⟨⟨⟩, -⟩)
    · exact ⟨g₀ ⟨x, hx⟩, (F.apply_zero _).symm⟩
    · exact ⟨g₁ ⟨x, hx⟩, (F.apply_one _).symm⟩
  have hrel : ∀ k,
      Nonempty (@cell (W × I) _ (C ×ˢ univ) _ (relCWComplexCylinder C (∅ : Set W)) (k + 1)) →
      ∀ b : range (incl f),
        Subsingleton (RelHomotopyGroup (Fin k)
          ⟨TopPair.ofSubset (X := TopCat.of (MappingCylinder f)) (range (incl f)), b⟩) := by
    intro k hk b
    have hkn : k < n := by
      by_contra hge
      exact (hC k (by omega)).false (cellCylinderEquiv k hk.some)
    exact hf.subsingleton_relHomotopyGroup_mappingCylinder (Fin k) (by simpa using hkn) b
  obtain ⟨Φ', ⟨H⟩, hrange⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (C := C ×ˢ (univ : Set I)) (D := C ×ˢ {0, 1} ∪ ∅ ×ˢ univ)
    (Y := TopCat.of (MappingCylinder f)) (B := range (incl f)) (fun h0 ↦ isEmptyElim h0.some)
    hrel Φ hΦ
  let ψ := inclHomeomorph f
  let κ : C(I × C, ↥(C ×ˢ (univ : Set I))) :=
    ⟨fun q ↦ ⟨(q.2, q.1), q.2.2, mem_univ _⟩, by fun_prop⟩
  have hend (c : C) (t : I) (ht : t ∈ ({0, 1} : Set I)) : Φ' (κ (t, c)) = F (t, c) :=
    (H.fst_eq_snd (Or.inl ⟨c.2, ht⟩)).symm
  refine ⟨⟨(ψ.symm : C(range (incl f), X)).comp
    ((⟨fun p ↦ ⟨Φ' p, hrange (mem_range_self p)⟩, Φ'.continuous.subtype_mk _⟩ :
      C(↥(C ×ˢ (univ : Set I)), range (incl f))).comp κ), fun c ↦ ?_, fun c ↦ ?_⟩⟩
  · refine ψ.symm_apply_eq.2 (Subtype.ext ?_)
    exact (hend c 0 (Or.inl rfl)).trans ((F.apply_zero c).trans (inclHomeomorph_apply_coe _).symm)
  · refine ψ.symm_apply_eq.2 (Subtype.ext ?_)
    exact (hend c 1 (Or.inr rfl)).trans ((F.apply_one c).trans (inclHomeomorph_apply_coe _).symm)

/-- When `f : C(X, Y)` is `n`-connected and `C` has no cells in dimensions `≥ n`, postcomposition
with `f` reflects and preserves homotopy of continuous maps `C → X`. -/
theorem comp_homotopic_comp_iff_of_isEmpty_cell (hf : f.IsNConnected n)
    (hC : ∀ m ≥ n, IsEmpty (cell C m)) {g₀ g₁ : C(C, X)} :
    (f.comp g₀).Homotopic (f.comp g₁) ↔ g₀.Homotopic g₁ :=
  ⟨hf.homotopic_of_comp_homotopic_of_isEmpty_cell hC, (ContinuousMap.Homotopic.refl f).comp⟩

/-- Postcomposition with an `n`-connected map `f : C(X, Y)` is injective on `[C, X] → [C, Y]`
whenever `C` has no cells in dimensions `≥ n`. -/
theorem injective_freeHomotopySet_mapRight (hf : f.IsNConnected n)
    (hC : ∀ m ≥ n, IsEmpty (cell C m)) :
    Function.Injective (FreeHomotopySet.mapRight (B := C) f) := by
  intro q₀ q₁ hq
  induction q₀ using FreeHomotopySet.ind with
  | h g₀ =>
    induction q₁ using FreeHomotopySet.ind with
    | h g₁ =>
      rw [FreeHomotopySet.mapRight_mk, FreeHomotopySet.mapRight_mk,
        FreeHomotopySet.mk_eq_mk_iff] at hq
      exact FreeHomotopySet.mk_eq_mk_iff.2 (hf.homotopic_of_comp_homotopic_of_isEmpty_cell hC hq)

/-- Postcomposition with an `n`-connected map `f : C(X, Y)` is bijective on `[C, X] → [C, Y]`
whenever `C` has no cells in dimensions `≥ n`. -/
theorem bijective_freeHomotopySet_mapRight (hf : f.IsNConnected n)
    (hC : ∀ m ≥ n, IsEmpty (cell C m)) :
    Function.Bijective (FreeHomotopySet.mapRight (B := C) f) :=
  ⟨hf.injective_freeHomotopySet_mapRight hC,
    hf.surjective_freeHomotopySet_mapRight fun m hm ↦ hC m (Nat.le_of_lt hm)⟩

/-- Canonical bijection `[C, X] ≃ [C, Y]` induced by postcomposition with an `n`-connected map
`f : C(X, Y)` when the CW complex `C` has no cells in dimensions `≥ n`. -/
@[expose] noncomputable def freeHomotopySetEquivOfIsEmptyCell (hf : f.IsNConnected n)
    (hC : ∀ m ≥ n, IsEmpty (cell C m)) :
    FreeHomotopySet C X ≃ FreeHomotopySet C Y :=
  Equiv.ofBijective (FreeHomotopySet.mapRight (B := C) f)
    (hf.bijective_freeHomotopySet_mapRight hC)

/-- Explicit definitional unfolding of
`ContinuousMap.IsNConnected.freeHomotopySetEquivOfIsEmptyCell`. -/
theorem freeHomotopySetEquivOfIsEmptyCell_def (hf : f.IsNConnected n)
    (hC : ∀ m ≥ n, IsEmpty (cell C m)) :
    hf.freeHomotopySetEquivOfIsEmptyCell hC =
      Equiv.ofBijective (FreeHomotopySet.mapRight (B := C) f)
        (hf.bijective_freeHomotopySet_mapRight hC) :=
  rfl

/-- Forward evaluation of `freeHomotopySetEquivOfIsEmptyCell` is `FreeHomotopySet.mapRight f`. -/
@[simp, grind =]
theorem freeHomotopySetEquivOfIsEmptyCell_apply (hf : f.IsNConnected n)
    (hC : ∀ m ≥ n, IsEmpty (cell C m)) (q : FreeHomotopySet C X) :
    hf.freeHomotopySetEquivOfIsEmptyCell hC q = FreeHomotopySet.mapRight f q :=
  rfl

/-- Right-inverse cancellation for `freeHomotopySetEquivOfIsEmptyCell`. -/
@[simp, grind =]
theorem mapRight_freeHomotopySetEquivOfIsEmptyCell_symm (hf : f.IsNConnected n)
    (hC : ∀ m ≥ n, IsEmpty (cell C m)) (q : FreeHomotopySet C Y) :
    FreeHomotopySet.mapRight f ((hf.freeHomotopySetEquivOfIsEmptyCell hC).symm q) = q :=
  (hf.freeHomotopySetEquivOfIsEmptyCell hC).apply_symm_apply q

end SubspaceCompression

/-! ### Whole-Space Bounded-Dimension CW Compression (`univ : Set K`) -/

section WholeSpaceCompression

variable {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  [T2Space K] [CWComplex (univ : Set K)] {f : C(X, Y)} {n : ℕ}

/-- Whole-space bounded-dimension CW lifting: if `f : C(X, Y)` is `n`-connected and `univ : Set K`
has no cells in dimensions strictly greater than `n`, then every `g : C(K, Y)` lifts through `f` up
to homotopy. -/
theorem exists_comp_homotopic_univ_of_isEmpty_cell (hf : f.IsNConnected n)
    (hK : ∀ m > n, IsEmpty (cell (univ : Set K) m)) (g : C(K, Y)) :
    ∃ g' : C(K, X), (f.comp g').Homotopic g := by
  let u : K ≃ₜ (univ : Set K) := (Homeomorph.Set.univ K).symm
  obtain ⟨g', hg'⟩ :=
    hf.exists_comp_homotopic_of_isEmpty_cell hK (g.comp (u.symm : C((univ : Set K), K)))
  refine ⟨g'.comp (u : C(K, (univ : Set K))), ?_⟩
  have h := hg'.comp (ContinuousMap.Homotopic.refl (u : C(K, (univ : Set K))))
  have hgu : (g.comp (u.symm : C((univ : Set K), K))).comp (u : C(K, (univ : Set K))) = g := by
    ext k
    exact congrArg g (u.symm_apply_apply k)
  rwa [comp_assoc, hgu] at h

/-- Postcomposition with an `n`-connected map `f : C(X, Y)` is surjective on `[K, X] → [K, Y]`
whenever `univ : Set K` has no cells in dimensions `> n`. -/
theorem surjective_freeHomotopySet_mapRight_univ (hf : f.IsNConnected n)
    (hK : ∀ m > n, IsEmpty (cell (univ : Set K) m)) :
    Function.Surjective (FreeHomotopySet.mapRight (B := K) f) := by
  intro q
  induction q using FreeHomotopySet.ind with
  | h g =>
    obtain ⟨g', hg'⟩ := hf.exists_comp_homotopic_univ_of_isEmpty_cell hK g
    exact ⟨FreeHomotopySet.mk g', FreeHomotopySet.mk_eq_mk_iff.2 hg'⟩

/-- Whole-space bounded-dimension CW uniqueness: if `f : C(X, Y)` is `n`-connected and
`univ : Set K` has no cells in dimensions `≥ n`, then `f.comp g₀ ≃ f.comp g₁` implies `g₀ ≃ g₁`
for `g₀, g₁ : C(K, X)`. -/
theorem homotopic_of_comp_homotopic_univ_of_isEmpty_cell (hf : f.IsNConnected n)
    (hK : ∀ m ≥ n, IsEmpty (cell (univ : Set K) m)) {g₀ g₁ : C(K, X)}
    (h : (f.comp g₀).Homotopic (f.comp g₁)) : g₀.Homotopic g₁ := by
  let u : K ≃ₜ (univ : Set K) := (Homeomorph.Set.univ K).symm
  have hu := h.comp (ContinuousMap.Homotopic.refl (u.symm : C((univ : Set K), K)))
  rw [comp_assoc, comp_assoc] at hu
  have hC := hf.homotopic_of_comp_homotopic_of_isEmpty_cell hK hu
  have h' := hC.comp (ContinuousMap.Homotopic.refl (u : C(K, (univ : Set K))))
  have hu₀ : (g₀.comp (u.symm : C((univ : Set K), K))).comp (u : C(K, (univ : Set K))) = g₀ := by
    ext k
    exact congrArg g₀ (u.symm_apply_apply k)
  have hu₁ : (g₁.comp (u.symm : C((univ : Set K), K))).comp (u : C(K, (univ : Set K))) = g₁ := by
    ext k
    exact congrArg g₁ (u.symm_apply_apply k)
  rwa [hu₀, hu₁] at h'

/-- Whole-space homotopy-invariance characterization `(f.comp g₀).Homotopic (f.comp g₁) ↔
g₀.Homotopic g₁` when `f` is `n`-connected and `univ : Set K` has no cells in dimensions `≥ n`. -/
theorem comp_homotopic_comp_univ_iff_of_isEmpty_cell (hf : f.IsNConnected n)
    (hK : ∀ m ≥ n, IsEmpty (cell (univ : Set K) m)) {g₀ g₁ : C(K, X)} :
    (f.comp g₀).Homotopic (f.comp g₁) ↔ g₀.Homotopic g₁ :=
  ⟨hf.homotopic_of_comp_homotopic_univ_of_isEmpty_cell hK, (ContinuousMap.Homotopic.refl f).comp⟩

/-- Postcomposition with an `n`-connected map `f : C(X, Y)` is injective on `[K, X] → [K, Y]`
whenever `univ : Set K` has no cells in dimensions `≥ n`. -/
theorem injective_freeHomotopySet_mapRight_univ (hf : f.IsNConnected n)
    (hK : ∀ m ≥ n, IsEmpty (cell (univ : Set K) m)) :
    Function.Injective (FreeHomotopySet.mapRight (B := K) f) := by
  intro q₀ q₁ hq
  induction q₀ using FreeHomotopySet.ind with
  | h g₀ =>
    induction q₁ using FreeHomotopySet.ind with
    | h g₁ =>
      rw [FreeHomotopySet.mapRight_mk, FreeHomotopySet.mapRight_mk,
        FreeHomotopySet.mk_eq_mk_iff] at hq
      exact FreeHomotopySet.mk_eq_mk_iff.2
        (hf.homotopic_of_comp_homotopic_univ_of_isEmpty_cell hK hq)

/-- Postcomposition with an `n`-connected map `f : C(X, Y)` is bijective on `[K, X] → [K, Y]`
whenever `univ : Set K` has no cells in dimensions `≥ n`. -/
theorem bijective_freeHomotopySet_mapRight_univ (hf : f.IsNConnected n)
    (hK : ∀ m ≥ n, IsEmpty (cell (univ : Set K) m)) :
    Function.Bijective (FreeHomotopySet.mapRight (B := K) f) :=
  ⟨hf.injective_freeHomotopySet_mapRight_univ hK,
    hf.surjective_freeHomotopySet_mapRight_univ fun m hm ↦ hK m (Nat.le_of_lt hm)⟩

/-- Canonical bijection `[K, X] ≃ [K, Y]` induced by postcomposition with an `n`-connected map
`f : C(X, Y)` when the whole-space CW complex `univ : Set K` has no cells in dimensions `≥ n`. -/
@[expose] noncomputable def freeHomotopySetUnivEquivOfIsEmptyCell (hf : f.IsNConnected n)
    (hK : ∀ m ≥ n, IsEmpty (cell (univ : Set K) m)) :
    FreeHomotopySet K X ≃ FreeHomotopySet K Y :=
  Equiv.ofBijective (FreeHomotopySet.mapRight (B := K) f)
    (hf.bijective_freeHomotopySet_mapRight_univ hK)

/-- Explicit definitional unfolding of
`ContinuousMap.IsNConnected.freeHomotopySetUnivEquivOfIsEmptyCell`. -/
theorem freeHomotopySetUnivEquivOfIsEmptyCell_def (hf : f.IsNConnected n)
    (hK : ∀ m ≥ n, IsEmpty (cell (univ : Set K) m)) :
    hf.freeHomotopySetUnivEquivOfIsEmptyCell hK =
      Equiv.ofBijective (FreeHomotopySet.mapRight (B := K) f)
        (hf.bijective_freeHomotopySet_mapRight_univ hK) :=
  rfl

/-- Forward evaluation of `freeHomotopySetUnivEquivOfIsEmptyCell` is
`FreeHomotopySet.mapRight f`. -/
@[simp, grind =]
theorem freeHomotopySetUnivEquivOfIsEmptyCell_apply (hf : f.IsNConnected n)
    (hK : ∀ m ≥ n, IsEmpty (cell (univ : Set K) m)) (q : FreeHomotopySet K X) :
    hf.freeHomotopySetUnivEquivOfIsEmptyCell hK q = FreeHomotopySet.mapRight f q :=
  rfl

/-- Right-inverse cancellation for `freeHomotopySetUnivEquivOfIsEmptyCell`. -/
@[simp, grind =]
theorem mapRight_freeHomotopySetUnivEquivOfIsEmptyCell_symm (hf : f.IsNConnected n)
    (hK : ∀ m ≥ n, IsEmpty (cell (univ : Set K) m)) (q : FreeHomotopySet K Y) :
    FreeHomotopySet.mapRight f ((hf.freeHomotopySetUnivEquivOfIsEmptyCell hK).symm q) = q :=
  (hf.freeHomotopySetUnivEquivOfIsEmptyCell hK).apply_symm_apply q

end WholeSpaceCompression

/-! ### Bounded-Dimension Whitehead Homotopy Equivalences -/

section SubspaceWhitehead

variable {W₁ W₂ : Type*} [TopologicalSpace W₁] [T2Space W₁] [TopologicalSpace W₂] [T2Space W₂]
  {C₁ : Set W₁} [CWComplex C₁] {C₂ : Set W₂} [CWComplex C₂] {f : C(C₁, C₂)} {d : ℕ}

/-- Asymmetric bounded-dimension Whitehead criterion on CW subspaces: if `C₁` has no cells in
dimensions `≥ d`, `C₂` has no cells in dimensions `> d`, and `f : C(C₁, C₂)` is `d`-connected,
then `f` is the forward map of a homotopy equivalence `C₁ ≃ₕ C₂`. -/
@[expose] noncomputable def homotopyEquivSubtypeOfIsEmptyCellAsymmetric (hf : f.IsNConnected d)
    (hC₁ : ∀ m ≥ d, IsEmpty (cell C₁ m)) (hC₂ : ∀ m > d, IsEmpty (cell C₂ m)) :
    C₁ ≃ₕ C₂ :=
  let hfg := (hf.exists_comp_homotopic_of_isEmpty_cell hC₂ (ContinuousMap.id C₂)).choose_spec
  { toFun := f
    invFun := (hf.exists_comp_homotopic_of_isEmpty_cell hC₂ (ContinuousMap.id C₂)).choose
    left_inv := by
      refine hf.homotopic_of_comp_homotopic_of_isEmpty_cell hC₁ ?_
      rw [← comp_assoc, comp_id]
      have h := hfg.comp (ContinuousMap.Homotopic.refl f)
      rwa [id_comp] at h
    right_inv := hfg }

/-- The forward map of `homotopyEquivSubtypeOfIsEmptyCellAsymmetric` is `f`. -/
@[simp, grind =]
theorem homotopyEquivSubtypeOfIsEmptyCellAsymmetric_toFun (hf : f.IsNConnected d)
    (hC₁ : ∀ m ≥ d, IsEmpty (cell C₁ m)) (hC₂ : ∀ m > d, IsEmpty (cell C₂ m)) :
    (hf.homotopyEquivSubtypeOfIsEmptyCellAsymmetric hC₁ hC₂).toFun = f :=
  rfl

/-- Symmetric bounded-dimension Whitehead criterion on CW subspaces: if `C₁` and `C₂` have no
cells in dimensions `> d` and `f : C(C₁, C₂)` is `(d + 1)`-connected, then `f` is the forward map
of a homotopy equivalence `C₁ ≃ₕ C₂`. -/
@[expose] noncomputable def homotopyEquivSubtypeOfIsEmptyCell (hf : f.IsNConnected (d + 1))
    (hC₁ : ∀ m > d, IsEmpty (cell C₁ m)) (hC₂ : ∀ m > d, IsEmpty (cell C₂ m)) :
    C₁ ≃ₕ C₂ :=
  hf.homotopyEquivSubtypeOfIsEmptyCellAsymmetric
    (fun m hm ↦ hC₁ m (by omega)) (fun m hm ↦ hC₂ m (by omega))

/-- Explicit definitional unfolding of
`ContinuousMap.IsNConnected.homotopyEquivSubtypeOfIsEmptyCell`. -/
theorem homotopyEquivSubtypeOfIsEmptyCell_def (hf : f.IsNConnected (d + 1))
    (hC₁ : ∀ m > d, IsEmpty (cell C₁ m)) (hC₂ : ∀ m > d, IsEmpty (cell C₂ m)) :
    hf.homotopyEquivSubtypeOfIsEmptyCell hC₁ hC₂ =
      hf.homotopyEquivSubtypeOfIsEmptyCellAsymmetric
        (fun m hm ↦ hC₁ m (by omega)) (fun m hm ↦ hC₂ m (by omega)) :=
  rfl

/-- The forward map of `homotopyEquivSubtypeOfIsEmptyCell` is `f`. -/
@[simp, grind =]
theorem homotopyEquivSubtypeOfIsEmptyCell_toFun (hf : f.IsNConnected (d + 1))
    (hC₁ : ∀ m > d, IsEmpty (cell C₁ m)) (hC₂ : ∀ m > d, IsEmpty (cell C₂ m)) :
    (hf.homotopyEquivSubtypeOfIsEmptyCell hC₁ hC₂).toFun = f :=
  rfl

end SubspaceWhitehead

section WholeSpaceWhitehead

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)] {f : C(X, Y)} {d : ℕ}

/-- Asymmetric bounded-dimension Whitehead criterion on whole-space CW complexes: if `univ : Set X`
has no cells in dimensions `≥ d`, `univ : Set Y` has no cells in dimensions `> d`, and `f : C(X, Y)`
is `d`-connected, then `f` is the forward map of a homotopy equivalence `X ≃ₕ Y`. -/
@[expose] noncomputable def homotopyEquivOfIsEmptyCellAsymmetric (hf : f.IsNConnected d)
    (hX : ∀ m ≥ d, IsEmpty (cell (univ : Set X) m))
    (hY : ∀ m > d, IsEmpty (cell (univ : Set Y) m)) :
    X ≃ₕ Y :=
  let hfg := (hf.exists_comp_homotopic_univ_of_isEmpty_cell hY (ContinuousMap.id Y)).choose_spec
  { toFun := f
    invFun := (hf.exists_comp_homotopic_univ_of_isEmpty_cell hY (ContinuousMap.id Y)).choose
    left_inv := by
      refine hf.homotopic_of_comp_homotopic_univ_of_isEmpty_cell hX ?_
      rw [← comp_assoc, comp_id]
      have h := hfg.comp (ContinuousMap.Homotopic.refl f)
      rwa [id_comp] at h
    right_inv := hfg }

/-- The forward map of `homotopyEquivOfIsEmptyCellAsymmetric` is `f`. -/
@[simp, grind =]
theorem homotopyEquivOfIsEmptyCellAsymmetric_toFun (hf : f.IsNConnected d)
    (hX : ∀ m ≥ d, IsEmpty (cell (univ : Set X) m))
    (hY : ∀ m > d, IsEmpty (cell (univ : Set Y) m)) :
    (hf.homotopyEquivOfIsEmptyCellAsymmetric hX hY).toFun = f :=
  rfl

/-- Symmetric bounded-dimension Whitehead criterion on whole-space CW complexes: if `univ : Set X`
and `univ : Set Y` have no cells in dimensions `> d` and `f : C(X, Y)` is `(d + 1)`-connected,
then `f` is the forward map of a homotopy equivalence `X ≃ₕ Y`. -/
@[expose] noncomputable def homotopyEquivOfIsEmptyCell (hf : f.IsNConnected (d + 1))
    (hX : ∀ m > d, IsEmpty (cell (univ : Set X) m))
    (hY : ∀ m > d, IsEmpty (cell (univ : Set Y) m)) :
    X ≃ₕ Y :=
  hf.homotopyEquivOfIsEmptyCellAsymmetric
    (fun m hm ↦ hX m (by omega)) (fun m hm ↦ hY m (by omega))

/-- Explicit definitional unfolding of `ContinuousMap.IsNConnected.homotopyEquivOfIsEmptyCell`. -/
theorem homotopyEquivOfIsEmptyCell_def (hf : f.IsNConnected (d + 1))
    (hX : ∀ m > d, IsEmpty (cell (univ : Set X) m))
    (hY : ∀ m > d, IsEmpty (cell (univ : Set Y) m)) :
    hf.homotopyEquivOfIsEmptyCell hX hY =
      hf.homotopyEquivOfIsEmptyCellAsymmetric
        (fun m hm ↦ hX m (by omega)) (fun m hm ↦ hY m (by omega)) :=
  rfl

/-- The forward map of `homotopyEquivOfIsEmptyCell` is `f`. -/
@[simp, grind =]
theorem homotopyEquivOfIsEmptyCell_toFun (hf : f.IsNConnected (d + 1))
    (hX : ∀ m > d, IsEmpty (cell (univ : Set X) m))
    (hY : ∀ m > d, IsEmpty (cell (univ : Set Y) m)) :
    (hf.homotopyEquivOfIsEmptyCell hX hY).toFun = f :=
  rfl

end WholeSpaceWhitehead

end ContinuousMap.IsNConnected

/-! ### `[Nontrivial]` Witnesses and Sharpness of the `(d + 1)`-Connectivity Threshold -/

namespace TauCeti

/-- For every dimension `d : ℕ`, the Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` is `[Nontrivial]`. -/
theorem nontrivial_sphere_euclideanSpace_succ (d : ℕ) :
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  let xPos : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  let xNeg : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (-1)
  have hxPos : xPos ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    simp [xPos]
  have hxNeg : xNeg ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    simp [xNeg]
  refine ⟨⟨xPos, hxPos⟩, ⟨xNeg, hxNeg⟩, fun h ↦ ?_⟩
  have hval : xPos = xNeg := congrArg Subtype.val h
  have h0 : xPos.ofLp 0 = xNeg.ofLp 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ w.ofLp 0) hval
  simp [xPos, xNeg] at h0
  norm_num at h0

/-- `[Nontrivial]` positive witness: on the `d`-dimensional CW sphere
`S^d = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`, the antipodal map is a nontrivial
`(d + 1)`-connected map (not equal to the identity) that induces a homotopy equivalence `S^d ≃ₕ S^d`
via `homotopyEquivSubtypeOfIsEmptyCell`. -/
theorem exists_homotopyEquiv_sphere_antipodal_of_bounded_cw (d : ℕ) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
    let _ : CWComplex S := sphereCWComplex (Fintype.card_fin (d + 1))
    Nontrivial S ∧ (∀ m > d, IsEmpty (cell S m)) ∧
      ∃ f : C(S, S), f ≠ ContinuousMap.id S ∧ f.IsNConnected (d + 1) ∧
        ∃ e : S ≃ₕ S, e.toFun = f := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let _ : CWComplex S := sphereCWComplex (Fintype.card_fin (d + 1))
  have hdim : ∀ m > d, IsEmpty (cell S m) := fun m hm ↦
    isEmpty_cell_sphereCWComplex (Fintype.card_fin (d + 1)) hm
  have hneg (x : S) : -x.1 ∈ S := by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.1 x.2
  let antiHomeo : S ≃ₜ S :=
    { toFun := fun x ↦ ⟨-x.1, hneg x⟩
      invFun := fun x ↦ ⟨-x.1, hneg x⟩
      left_inv := fun x ↦ Subtype.ext (neg_neg x.1)
      right_inv := fun x ↦ Subtype.ext (neg_neg x.1)
      continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _ }
  let f : C(S, S) := antiHomeo
  have hfne : f ≠ ContinuousMap.id S := by
    intro hfid
    have hxPos : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1))) ∈ S := by simp [S]
    let pPos : S := ⟨EuclideanSpace.single 0 1, hxPos⟩
    have hval : (f pPos).1 = pPos.1 := congrArg Subtype.val (DFunLike.congr_fun hfid pPos)
    have hx : (f pPos).1.ofLp 0 = pPos.1.ofLp 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ w.ofLp 0) hval
    simp [f, antiHomeo, pPos] at hx
    norm_num at hx
  have hfconn : f.IsNConnected (d + 1) :=
    antiHomeo.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected (d + 1)
  exact ⟨nontrivial_sphere_euclideanSpace_succ d, hdim, f, hfne, hfconn,
    hfconn.homotopyEquivSubtypeOfIsEmptyCell hdim hdim,
    hfconn.homotopyEquivSubtypeOfIsEmptyCell_toFun hdim hdim⟩

/-- For every `d : ℕ`, the terminal continuous map `S^d → PUnit` from the unit sphere in
`EuclideanSpace ℝ (Fin (d + 1))` is `d`-connected. -/
theorem isNConnected_const_sphere_punit (d : ℕ) :
    (ContinuousMap.const
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      (PUnit.unit : PUnit.{1})).IsNConnected d where
  exists_joined := fun ⟨⟩ ↦
    ⟨⟨spherePole (Fintype.card_fin (d + 1)), spherePole_mem_sphere (Fintype.card_fin (d + 1))⟩,
      Joined.refl _⟩
  injective k hk x := by
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := finrank_euclideanSpace_fin
    have : Subsingleton (π_ k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x) :=
      subsingleton_homotopyGroup_sphere_of_lt hfin (by simpa using hk) x
    exact Function.injective_of_subsingleton _
  surjective _ _ _ _ := ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩

/-- For every `d : ℕ`, there is no homotopy equivalence between the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` and `PUnit`. -/
theorem isEmpty_homotopyEquiv_sphere_punit (d : ℕ) :
    IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₕ PUnit.{1}) :=
  ⟨fun e ↦ not_contractibleSpace_sphere e.contractibleSpace⟩

/-- Sharpness witness for the `(d + 1)`-connectivity threshold in the bounded-dimension Whitehead
theorem: for every `d : ℕ` (in particular for
every `d ≥ 1`), the `[Nontrivial]` sphere `S^d` has CW dimension `d` (no cells in dimensions `> d`),
`PUnit` has CW dimension `0` (no cells in dimensions `> 0`, hence none in dimensions `> d`), and the
constant map `S^d → PUnit` is `d`-connected, yet `IsEmpty (S^d ≃ₕ PUnit)`. -/
theorem bounded_cw_whitehead_sharpness_sphere_punit (d : ℕ) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
    let _ : CWComplex S := sphereCWComplex (Fintype.card_fin (d + 1))
    Nontrivial S ∧
      (∀ m > d, IsEmpty (cell S m)) ∧
      (∀ m > 0, IsEmpty (cell (univ : Set PUnit.{1}) m)) ∧
      (∀ m > d, IsEmpty (cell (univ : Set PUnit.{1}) m)) ∧
      (ContinuousMap.const S (PUnit.unit : PUnit.{1})).IsNConnected d ∧
      IsEmpty (S ≃ₕ PUnit.{1}) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let _ : CWComplex S := sphereCWComplex (Fintype.card_fin (d + 1))
  have hpunit : ∀ m > 0, IsEmpty (cell (univ : Set PUnit.{1}) m) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.1 hm)
    exact isEmpty_cell_univ_succ k
  exact ⟨nontrivial_sphere_euclideanSpace_succ d,
    fun m hm ↦ isEmpty_cell_sphereCWComplex (Fintype.card_fin (d + 1)) hm,
    hpunit,
    fun m hm ↦ hpunit m (by omega),
    isNConnected_const_sphere_punit d,
    isEmpty_homotopyEquiv_sphere_punit d⟩

end TauCeti
