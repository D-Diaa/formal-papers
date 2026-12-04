module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.ComplementTriangulation
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.NDRPair
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood
public import TauCeti.Geometry.RealAlgebraic.HermitianProjectorEmbedding

import Mathlib.Topology.Compactness.Compact
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

/-!
# Fiber-Preserving Regular Neighborhoods of Projective Hypersurfaces

This module constructs fiber-preserving strong deformation retractions (`FiberPreservingNDR`) onto
closed subcomplexes of finite simplicial complexes and transports them to complex projective
hypersurfaces `V(F) ⊆ ℙ^N(ℂ)` via semialgebraic triangulation of the Hermitian projector
model.

## Main declarations

* `AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR`: a control function `s : P → [0, 1]`,
  a retraction `r : {s < 1} → H`, and a homotopy `R` deforming `{s < 1}` onto `H` while preserving
  `r`-fibers (`r (R (t, x)) = r x`) and never increasing `s` (`s (R (t, x)) ≤ s x`).
* `AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR.isIso_singularCohomologyMap_pair`:
  for any `0 < c ≤ 1` and `W ⊆ H`, the inclusion `(H, W) ↪ ({s < c}, r⁻¹(W) ∩ {s < c})`
  induces an isomorphism on relative singular cohomology in every degree.
* `AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR.isIso_singularCohomologyMap_sublevel`:
  for any `0 < c ≤ 1`, the inclusion `H ↪ {s < c}` induces an isomorphism on singular cohomology in
  every degree.
* `AlgebraicGeometry.RegularNeighborhood.fiberPreservingNDRFullSubcomplex`: fiber-preserving NDR
  data for any full subcomplex of an abstract simplicial complex.
* `AlgebraicGeometry.RegularNeighborhood.exists_fiberPreservingNDR_of_finite_simplicialComplex`:
  every closed open-simplex-compatible subset of a finite geometric simplicial complex admits a
  `FiberPreservingNDR`.
* `AlgebraicGeometry.RegularNeighborhood.exists_fiberPreservingNDR_complexProjectiveZeroLocus`:
  every complex projective hypersurface `V(F) ⊆ ℙ^N(ℂ)` admits a `FiberPreservingNDR`.
-/

public section

noncomputable section

open CategoryTheory Geometry Set Topology
open AbstractSimplicialComplex
  (preimage_barycentricSubdivisionRealizationHomeomorph_setOf_support_mem)
open scoped LinearAlgebra.Projectivization

namespace AlgebraicGeometry.RegularNeighborhood

open SemialgebraicTriangulation

/-! ### Fiber-preserving NDR data and relative cohomology comparison -/

/-- Control function `s : P → [0, 1]`, retraction `r : {s < 1} → H`, and strong deformation
retraction `R` of `{s < 1}` onto `H` preserving `r`-fibers and non-increasing `s`. -/
structure FiberPreservingNDR (P : Type*) [TopologicalSpace P] (H : Set P) where
  /-- Continuous control function vanishing precisely on `H`. -/
  s : C(P, unitInterval)
  /-- Continuous retraction from the open neighborhood `{s < 1}` onto `H`. -/
  r : C({x : P | s x < 1}, H)
  /-- Fiber-preserving strong deformation retraction of `{s < 1}` onto `H`. -/
  R : C(unitInterval × {x : P | s x < 1}, {x : P | s x < 1})
  /-- The control function `s` vanishes precisely on `H`. -/
  s_eq_zero_iff : ∀ x, s x = 0 ↔ x ∈ H
  /-- The retraction `r` fixes every point of `H` inside `{s < 1}`. -/
  r_of_mem : ∀ x (hx : s x < 1), x ∈ H → (r ⟨x, hx⟩ : P) = x
  /-- At time `t = 0`, the deformation `R` is the identity on `{s < 1}`. -/
  R_zero : ∀ x, R (0, x) = x
  /-- At time `t = 1`, the deformation `R` agrees with the retraction `r`. -/
  R_one : ∀ x, (R (1, x) : P) = (r x : P)
  /-- Points of `H` remain fixed under `R` for all times `t ∈ [0, 1]`. -/
  R_fixed : ∀ t (x : {x : P | s x < 1}), (x : P) ∈ H → R (t, x) = x
  /-- The deformation `R` preserves fibers of the retraction `r`. -/
  r_R : ∀ t x, r (R (t, x)) = r x
  /-- The control function `s` is non-increasing along the deformation `R`. -/
  s_R_le : ∀ t x, s (R (t, x)) ≤ s x

namespace FiberPreservingNDR

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {H : Set P} {H' : Set Q}

/-- Transport a `FiberPreservingNDR` along a homeomorphism `e : P ≃ₜ Q` taking `H` onto `H'`. -/
def transport (d : FiberPreservingNDR P H) (e : P ≃ₜ Q) (he : e '' H = H') :
    FiberPreservingNDR Q H' := by
  let s' : C(Q, unitInterval) := d.s.comp ⟨e.symm, e.symm.continuous⟩
  have hs' : ∀ y : Q, s' y = d.s (e.symm y) := fun _ ↦ rfl
  have hmem : ∀ y : Q, y ∈ H' ↔ e.symm y ∈ H := by
    intro y
    rw [← he]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, e.symm_apply_apply],
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  let eLt : {y : Q | s' y < 1} ≃ₜ {x : P | d.s x < 1} :=
    { toFun := fun y ↦ ⟨e.symm y.1, by have h := y.2; change s' y.1 < 1 at h; rwa [hs'] at h⟩
      invFun := fun x ↦ ⟨e x.1, by
        change s' (e x.1) < 1
        rw [hs', e.symm_apply_apply]
        exact x.2⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      continuous_toFun :=
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by
          have h := y.2; change s' y.1 < 1 at h; rwa [hs'] at h
      continuous_invFun :=
        (e.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ by
          change s' (e x.1) < 1; rw [hs', e.symm_apply_apply]; exact x.2 }
  let eH : H ≃ₜ H' :=
    { toFun := fun x ↦ ⟨e x.1, he ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hmem y.1).mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine
    { s := s'
      r := (⟨eH, eH.continuous⟩ : C(H, H')).comp (d.r.comp ⟨eLt, eLt.continuous⟩)
      R := (⟨eLt.symm, eLt.symm.continuous⟩ :
          C({x : P | d.s x < 1}, {y : Q | s' y < 1})).comp
        (d.R.comp (ContinuousMap.prodMap (ContinuousMap.id _) ⟨eLt, eLt.continuous⟩))
      s_eq_zero_iff := fun y ↦ by
        rw [hs']
        exact (d.s_eq_zero_iff (e.symm y)).trans (hmem y).symm
      r_of_mem := fun y hy hyH ↦ by
        have hy' : d.s (e.symm y) < 1 := by rwa [hs'] at hy
        change e (d.r ⟨e.symm y, hy'⟩ : P) = y
        rw [d.r_of_mem (e.symm y) hy' ((hmem y).mp hyH), e.apply_symm_apply]
      R_zero := fun y ↦ by
        apply Subtype.ext
        change e (d.R (0, eLt y) : P) = y.1
        rw [d.R_zero]
        exact e.apply_symm_apply y.1
      R_one := fun y ↦ by
        change e (d.R (1, eLt y) : P) = e (d.r (eLt y) : P)
        rw [d.R_one]
      R_fixed := fun t y hy ↦ by
        apply Subtype.ext
        change e (d.R (t, eLt y) : P) = y.1
        rw [d.R_fixed t (eLt y) ((hmem y.1).mp hy)]
        exact e.apply_symm_apply y.1
      r_R := fun t y ↦ by
        apply Subtype.ext
        change e (d.r (eLt (eLt.symm (d.R (t, eLt y)))) : P) = e (d.r (eLt y) : P)
        rw [eLt.apply_symm_apply, d.r_R]
      s_R_le := fun t y ↦ by
        change d.s (e.symm (e (d.R (t, eLt y) : P))) ≤ d.s (e.symm y.1)
        rw [e.symm_apply_apply]
        exact d.s_R_le t (eLt y) }

/-- Open sublevel set `{x : P | (d.s x : ℝ) < c}` of the control function `d.s`. -/
def sublevel (d : FiberPreservingNDR P H) (c : ℝ) : Set P :=
  {x : P | (d.s x : ℝ) < c}

/-- Membership characterization of the open sublevel set `d.sublevel c`. -/
@[simp]
theorem mem_sublevel (d : FiberPreservingNDR P H) (c : ℝ) (x : P) :
    x ∈ d.sublevel c ↔ (d.s x : ℝ) < c := Iff.rfl

/-- Tubular preimage of `W ⊆ H` inside `d.sublevel c` along the retraction `d.r`. -/
def tube (d : FiberPreservingNDR P H) (c : ℝ) (W : Set H) : Set P :=
  {x : P | ∃ hx : d.s x < 1, d.r ⟨x, hx⟩ ∈ W ∧ (d.s x : ℝ) < c}

/-- Membership characterization of the tubular preimage `d.tube c W`. -/
@[grind =]
theorem mem_tube (d : FiberPreservingNDR P H) (c : ℝ) (W : Set H) (x : P) :
    x ∈ d.tube c W ↔ ∃ hx : d.s x < 1, d.r ⟨x, hx⟩ ∈ W ∧ (d.s x : ℝ) < c := Iff.rfl

/-- Every sublevel set `d.sublevel c` is open in `P`. -/
theorem isOpen_sublevel (d : FiberPreservingNDR P H) (c : ℝ) : IsOpen (d.sublevel c) :=
  isOpen_lt (continuous_subtype_val.comp d.s.continuous) continuous_const

/-- The subset `H` is contained in `d.sublevel c` for every `c > 0`. -/
theorem subset_sublevel (d : FiberPreservingNDR P H) {c : ℝ} (hc : 0 < c) :
    H ⊆ d.sublevel c := by
  intro x hx
  change (d.s x : ℝ) < c
  rw [(d.s_eq_zero_iff x).mpr hx]
  exact hc

/-- For `c ≤ 1`, the sublevel `d.sublevel c` is contained in the domain `{x | d.s x < 1}` of
`d.r`. -/
theorem sublevel_subset_lt_one (d : FiberPreservingNDR P H) {c : ℝ} (hc : c ≤ 1) :
    d.sublevel c ⊆ {x : P | d.s x < 1} := fun _ hx ↦
  Subtype.coe_lt_coe.mp (lt_of_lt_of_le hx hc)

/-- Every tubular preimage `d.tube c W` is contained in `d.sublevel c`. -/
theorem tube_subset_sublevel (d : FiberPreservingNDR P H) (c : ℝ) (W : Set H) :
    d.tube c W ⊆ d.sublevel c := fun _ ⟨_, _, hx⟩ ↦ hx

/-- For `c ≤ 1` and an open subset `W ⊆ H`, the tube `d.tube c W` is open in `P`. -/
theorem isOpen_tube (d : FiberPreservingNDR P H) {c : ℝ} (hc : c ≤ 1)
    {W : Set H} (hW : IsOpen W) : IsOpen (d.tube c W) := by
  let f : d.sublevel c → H := fun x ↦ d.r ⟨x.1, d.sublevel_subset_lt_one hc x.2⟩
  have hf : Continuous f :=
    d.r.continuous.comp (continuous_subtype_val.subtype_mk _)
  have heq : d.tube c W = Subtype.val '' (f ⁻¹' W) := by
    ext x
    constructor
    · rintro ⟨hx, hrW, hxc⟩
      exact ⟨⟨x, hxc⟩, hrW, rfl⟩
    · rintro ⟨⟨x, hxc⟩, hrW, rfl⟩
      exact ⟨d.sublevel_subset_lt_one hc hxc, hrW, hxc⟩
  rw [heq]
  exact (d.isOpen_sublevel c).isOpenMap_subtype_val _ (hW.preimage hf)

/-- Inclusion `H → sublevel c` as a continuous map for `0 < c`. -/
@[expose] def inclSublevel (d : FiberPreservingNDR P H) {c : ℝ} (hc : 0 < c) :
    C(H, d.sublevel c) where
  toFun h := ⟨h.1, d.subset_sublevel hc h.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The coercion of `d.inclSublevel hc h` to `P` is the underlying point `h.1`. -/
@[simp]
theorem coe_inclSublevel (d : FiberPreservingNDR P H) {c : ℝ} (hc : 0 < c) (h : H) :
    (d.inclSublevel hc h : P) = h.1 := rfl

/-- Homotopy equivalence between `H` and `sublevel c` for `0 < c ≤ 1`. -/
def sublevelHomotopyEquiv (d : FiberPreservingNDR P H) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ContinuousMap.HomotopyEquiv H (d.sublevel c) where
  toFun := d.inclSublevel hc0
  invFun :=
    ⟨fun x ↦ d.r ⟨x.1, d.sublevel_subset_lt_one hc1 x.2⟩,
      d.r.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  left_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id H)
    ext h
    exact d.r_of_mem h.1 (d.sublevel_subset_lt_one hc1 (d.subset_sublevel hc0 h.2)) h.2
  right_inv := by
    refine ⟨(ContinuousMap.Homotopy.symm ?_)⟩
    refine
      { toFun := fun p ↦
          ⟨(d.R (p.1, ⟨p.2.1, d.sublevel_subset_lt_one hc1 p.2.2⟩) : P),
            lt_of_le_of_lt (Subtype.coe_le_coe.mpr (d.s_R_le p.1 _)) p.2.2⟩
        continuous_toFun :=
          (continuous_subtype_val.comp <| d.R.continuous.comp <|
            continuous_fst.prodMk <|
              (continuous_subtype_val.comp continuous_snd).subtype_mk _).subtype_mk _
        map_zero_left := fun x ↦ Subtype.ext <| by
          change (d.R (0, ⟨x.1, _⟩) : P) = x.1
          rw [d.R_zero]
        map_one_left := fun x ↦ Subtype.ext <| by
          change (d.R (1, ⟨x.1, _⟩) : P) = (d.r ⟨x.1, _⟩ : P)
          exact d.R_one _ }

/-- For `0 < c ≤ 1`, every point of `W ⊆ H` lies in the tubular preimage `d.tube c W`. -/
theorem mem_tube_of_mem (d : FiberPreservingNDR P H) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {W : Set H} {w : H} (hw : w ∈ W) : (w : P) ∈ d.tube c W := by
  refine ⟨d.sublevel_subset_lt_one hc1 (d.subset_sublevel hc0 w.2), ?_, d.subset_sublevel hc0 w.2⟩
  have hr : d.r ⟨w.1, d.sublevel_subset_lt_one hc1 (d.subset_sublevel hc0 w.2)⟩ = w :=
    Subtype.ext (d.r_of_mem w.1 _ w.2)
  rwa [hr]

/-- Inclusion `W → tube c W` as a continuous map for `0 < c ≤ 1`. -/
@[expose] def inclTube (d : FiberPreservingNDR P H) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (W : Set H) : C(W, d.tube c W) where
  toFun w := ⟨w.1.1, d.mem_tube_of_mem hc0 hc1 w.2⟩
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The coercion of `d.inclTube hc0 hc1 W w` to `P` is the underlying point `w.1.1`. -/
@[simp]
theorem coe_inclTube (d : FiberPreservingNDR P H) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (W : Set H) (w : W) : (d.inclTube hc0 hc1 W w : P) = w.1.1 := rfl

/-- Homotopy equivalence between `W ⊆ H` and `tube c W` for `0 < c ≤ 1`. -/
def tubeHomotopyEquiv (d : FiberPreservingNDR P H) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (W : Set H) : ContinuousMap.HomotopyEquiv W (d.tube c W) where
  toFun := d.inclTube hc0 hc1 W
  invFun :=
    ⟨fun x ↦ ⟨d.r ⟨x.1, x.2.choose⟩, x.2.choose_spec.1⟩,
      (d.r.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  left_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id W)
    ext w
    exact d.r_of_mem w.1.1 _ w.1.2
  right_inv := by
    refine ⟨(ContinuousMap.Homotopy.symm ?_)⟩
    refine
      { toFun := fun p ↦
          let y := d.R (p.1, ⟨p.2.1, p.2.2.choose⟩)
          ⟨y.1, y.2, by rw [d.r_R]; exact p.2.2.choose_spec.1,
            lt_of_le_of_lt (Subtype.coe_le_coe.mpr (d.s_R_le p.1 _)) p.2.2.choose_spec.2⟩
        continuous_toFun :=
          (continuous_subtype_val.comp <| d.R.continuous.comp <|
            continuous_fst.prodMk <|
              (continuous_subtype_val.comp continuous_snd).subtype_mk _).subtype_mk _
        map_zero_left := fun x ↦ Subtype.ext <| by
          dsimp only
          change (d.R (0, ⟨x.1, _⟩) : P) = x.1
          rw [d.R_zero]
        map_one_left := fun x ↦ Subtype.ext <| by
          dsimp only
          exact d.R_one _ }

/-- The inclusion of pairs `(H, W) ⟶ (sublevel c, tube c W)` for `0 < c ≤ 1`. -/
def pairInclusion (d : FiberPreservingNDR P H) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (W : Set H) :
    TopPair.ofSubset (X := TopCat.of H) W ⟶
      TopPair.ofInclusion (X := TopCat.of P) (d.tube_subset_sublevel c W) :=
  TopPair.ofHom (TopCat.ofHom (d.inclSublevel hc0)) (TopCat.ofHom (d.inclTube hc0 hc1 W))
    (by ext w; rfl)

/-- The ambient component of `d.pairInclusion hc0 hc1 W` is `d.inclSublevel hc0`. -/
theorem pairInclusion_fst (d : FiberPreservingNDR P H) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (W : Set H) :
    TopPair.Hom.fst (d.pairInclusion hc0 hc1 W) = TopCat.ofHom (d.inclSublevel hc0) := by rfl

/-- For any `0 < c ≤ 1` and `W ⊆ H`, the inclusion `(H, W) ⟶ (sublevel c, tube c W)` induces
an isomorphism on relative singular cohomology in every degree `n`. -/
theorem isIso_singularCohomologyMap_pair {C : Type*} [Category C] [Limits.HasCoproducts C]
    [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
    (d : FiberPreservingNDR P H) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (W : Set H) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (d.pairInclusion hc0 hc1 W) n) :=
  TopPair.isIso_singularCohomologyMap_of_forall_isIso (d.pairInclusion hc0 hc1 W)
    (fun m ↦ (d.sublevelHomotopyEquiv hc0 hc1).isIso_singularCohomologyMap R k M m)
    (fun m ↦ (d.tubeHomotopyEquiv hc0 hc1 W).isIso_singularCohomologyMap R k M m) n

/-- For any `0 < c ≤ 1`, the inclusion `H ⟶ sublevel c` induces an isomorphism on singular
cohomology in every degree `n`. -/
theorem isIso_singularCohomologyMap_sublevel {C : Type*} [Category C] [Limits.HasCoproducts C]
    [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
    (d : FiberPreservingNDR P H) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (d.inclSublevel hc0)) n) :=
  (d.sublevelHomotopyEquiv hc0 hc1).isIso_singularCohomologyMap R k M n

end FiberPreservingNDR

/-! ### Full subcomplexes of abstract simplicial complexes -/

/-- The open star control, retraction, and straight-line deformation of a full subcomplex form a
`FiberPreservingNDR`. -/
def fiberPreservingNDRFullSubcomplex {ι : Type*} (K : AbstractSimplicialComplex ι) (s : Set ι) :
    FiberPreservingNDR (AbstractSimplicialComplex.Realization K)
      {x : AbstractSimplicialComplex.Realization K | (x.1.support : Set ι) ⊆ s} := by
  classical
  let eStar : {x : AbstractSimplicialComplex.Realization K | K.openStarControl s x < 1} ≃ₜ
      K.openStarRealizationSet s :=
    Homeomorph.setCongr (Set.ext fun _ ↦ K.openStarControl_lt_one_iff s)
  let defMap : C(unitInterval × K.openStarRealizationSet s, K.openStarRealizationSet s) :=
    ⟨(K.openStarDeformation s).toFun, (K.openStarDeformation s).continuous_toFun⟩
  have hmass_eq : ∀ x : AbstractSimplicialComplex.Realization K,
      (x.1.filter (· ∈ s)).sum (fun _ r ↦ r) = ∑ᶠ v ∈ s, x.1 v := by
    intro x
    rw [TauCeti.finsum_mem_eq_sum_filter_of_support_subset _ s (Finsupp.fun_support_eq _).subset,
      Finsupp.sum, Finsupp.support_filter]
    exact Finset.sum_congr rfl fun v hv ↦
      Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hv).2
  have hmass_pos : ∀ x : K.openStarRealizationSet s,
      0 < (x.1.1.filter (· ∈ s)).sum (fun _ r ↦ r) := by
    intro x
    rw [hmass_eq,
      TauCeti.finsum_mem_eq_sum_filter_of_support_subset _ s (Finsupp.fun_support_eq _).subset]
    have hxmem : ∃ v ∈ s, 0 < x.1.1 v :=
      (AbstractSimplicialComplex.mem_openStarRealizationSet (K := K) (s := s)).mp x.2
    obtain ⟨v, hv, hpos⟩ := hxmem
    exact Finset.sum_pos' (fun w _ ↦ AbstractSimplicialComplex.Realization.nonneg K x.1 w)
      ⟨v, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hpos.ne', hv⟩, hpos⟩
  have hmass_le_one : ∀ x : AbstractSimplicialComplex.Realization K,
      (x.1.filter (· ∈ s)).sum (fun _ r ↦ r) ≤ 1 := by
    intro x
    rw [hmass_eq]
    have h0 : 0 ≤ (K.openStarControl s x : ℝ) := (K.openStarControl s x).2.1
    rw [AbstractSimplicialComplex.coe_openStarControl_apply] at h0
    linarith
  have hfilter_def : ∀ (t : unitInterval) (x : K.openStarRealizationSet s),
      (K.openStarDeformation s (t, x) : AbstractSimplicialComplex.Realization K).1.filter
          (· ∈ s) =
        ((1 - (t : ℝ)) + (t : ℝ) * ((x.1.1.filter (· ∈ s)).sum fun _ r ↦ r)⁻¹) •
          x.1.1.filter (· ∈ s) := by
    intro t x
    ext v
    by_cases hv : v ∈ s
    · simp only [Finsupp.filter_apply_pos _ _ hv, Finsupp.smul_apply, smul_eq_mul,
        AbstractSimplicialComplex.openStarDeformation_apply_coe,
        AbstractSimplicialComplex.openStarRetraction_apply_coe, Finsupp.add_apply]
      ring
    · simp [Finsupp.filter_apply_neg _ _ hv]
  have hsum_smul : ∀ (a : ℝ) (f : ι →₀ ℝ),
      (a • f).sum (fun _ r ↦ r) = a * f.sum (fun _ r ↦ r) := by
    intro a f
    rw [Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  refine
    { s := K.openStarControl s
      r := (K.openStarRetraction s).comp ⟨eStar, eStar.continuous⟩
      R := (⟨eStar.symm, eStar.symm.continuous⟩ :
          C(K.openStarRealizationSet s,
            {x : AbstractSimplicialComplex.Realization K | K.openStarControl s x < 1})).comp
        (defMap.comp (ContinuousMap.prodMap (ContinuousMap.id _) ⟨eStar, eStar.continuous⟩))
      s_eq_zero_iff := fun _ ↦ K.openStarControl_eq_zero_iff s
      r_of_mem := fun x hx hxH ↦ by
        change ((K.openStarRetraction s (eStar ⟨x, hx⟩) :
          AbstractSimplicialComplex.Realization K) : AbstractSimplicialComplex.Realization K) = x
        have heq := K.openStarRetraction_inclusion s ⟨x, hxH⟩
        exact congrArg Subtype.val heq
      R_zero := fun x ↦ Subtype.ext <| by
        change (K.openStarDeformation s (0, eStar x) :
          AbstractSimplicialComplex.Realization K) = x.1
        have h0 := (K.openStarDeformation s).map_zero_left (eStar x)
        exact congrArg Subtype.val h0
      R_one := fun x ↦ by
        change (K.openStarDeformation s (1, eStar x) :
          AbstractSimplicialComplex.Realization K) = (K.openStarRetraction s (eStar x) : _)
        have h1 := (K.openStarDeformation s).map_one_left (eStar x)
        exact congrArg Subtype.val h1
      R_fixed := fun t x hxH ↦ Subtype.ext <| by
        change (K.openStarDeformation s (t, eStar x) :
          AbstractSimplicialComplex.Realization K) = x.1
        have hf := (K.openStarDeformation s).prop' t (eStar x) hxH
        exact congrArg Subtype.val hf
      r_R := fun t x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        let y := K.openStarDeformation s (t, eStar x)
        have hmpos : 0 < ((eStar x).1.1.filter (· ∈ s)).sum (fun _ r ↦ r) :=
          hmass_pos (eStar x)
        have hmle : ((eStar x).1.1.filter (· ∈ s)).sum (fun _ r ↦ r) ≤ 1 := hmass_le_one x.1
        set m := ((eStar x).1.1.filter (· ∈ s)).sum (fun _ r ↦ r)
        set c := (1 - (t : ℝ)) + (t : ℝ) * m⁻¹
        have hc1 : 1 ≤ c := by
          have hinv : 1 ≤ m⁻¹ := (one_le_inv₀ hmpos).mpr hmle
          have hmul : (t : ℝ) * 1 ≤ (t : ℝ) * m⁻¹ := mul_le_mul_of_nonneg_left hinv t.2.1
          linarith
        have hc0 : c ≠ 0 := by linarith
        change ((K.openStarRetraction s (eStar (eStar.symm y)) :
          AbstractSimplicialComplex.Realization K) : ι →₀ ℝ) =
          ((K.openStarRetraction s (eStar x) :
            AbstractSimplicialComplex.Realization K) : ι →₀ ℝ)
        rw [eStar.apply_symm_apply, AbstractSimplicialComplex.openStarRetraction_apply_coe,
          AbstractSimplicialComplex.openStarRetraction_apply_coe, hfilter_def t (eStar x),
          hsum_smul, smul_smul]
        congr 1
        change (c * m)⁻¹ * c = m⁻¹
        rw [mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      s_R_le := fun t x ↦ by
        rw [← Subtype.coe_le_coe, AbstractSimplicialComplex.coe_openStarControl_apply,
          AbstractSimplicialComplex.coe_openStarControl_apply]
        let y := K.openStarDeformation s (t, eStar x)
        change 1 - ∑ᶠ v ∈ s, y.1.1 v ≤ 1 - ∑ᶠ v ∈ s, x.1.1 v
        rw [← hmass_eq y.1, ← hmass_eq x.1]
        have hmpos : 0 < ((eStar x).1.1.filter (· ∈ s)).sum (fun _ r ↦ r) :=
          hmass_pos (eStar x)
        have hmle : ((eStar x).1.1.filter (· ∈ s)).sum (fun _ r ↦ r) ≤ 1 := hmass_le_one x.1
        set m := ((eStar x).1.1.filter (· ∈ s)).sum (fun _ r ↦ r)
        set c := (1 - (t : ℝ)) + (t : ℝ) * m⁻¹
        have hc1 : 1 ≤ c := by
          have hinv : 1 ≤ m⁻¹ := (one_le_inv₀ hmpos).mpr hmle
          have hmul : (t : ℝ) * 1 ≤ (t : ℝ) * m⁻¹ := mul_le_mul_of_nonneg_left hinv t.2.1
          linarith
        have hmy : (y.1.1.filter (· ∈ s)).sum (fun _ r ↦ r) = c * m := by
          rw [hfilter_def t (eStar x), hsum_smul]
        have hmx : (x.1.1.filter (· ∈ s)).sum (fun _ r ↦ r) = m := rfl
        have hle : m ≤ c * m := by nlinarith
        rw [hmy, hmx]
        linarith }

/-! ### Geometric simplicial complexes to abstract realizations -/

private def toAbstractSimplicialComplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (K : SimplicialComplex ℝ E) : AbstractSimplicialComplex K.vertices where
  faces := {σ : Finset K.vertices | σ.image Subtype.val ∈ K.faces}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨?_, fun τ hτσ hτne ↦ ?_⟩
    · obtain ⟨x, hx⟩ := K.isRelLowerSet_faces.prop_of_mem hσ
      obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
      exact ⟨v, hv⟩
    · exact K.down_closed hσ (Finset.image_subset_image hτσ) (hτne.image _)
  singleton_mem := fun v ↦ by
    change ({v} : Finset K.vertices).image Subtype.val ∈ K.faces
    rw [Finset.image_singleton]
    exact (SimplicialComplex.mem_vertices).mp v.2

private theorem mem_toAbstractSimplicialComplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] (K : SimplicialComplex ℝ E) {σ : Finset K.vertices} :
    σ ∈ toAbstractSimplicialComplex K ↔ σ.image Subtype.val ∈ K.faces := Iff.rfl

/-- A finite geometric simplicial complex `K` with a closed, open-simplex-compatible subset `H`
admits a `FiberPreservingNDR`. -/
theorem exists_fiberPreservingNDR_of_finite_simplicialComplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : SimplicialComplex ℝ E) (hKfin : K.faces.Finite)
    (H : Set K.space) (hHclosed : IsClosed H)
    (hHcompat : ∀ s ∈ K.faces,
      ({x : K.space | x.1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))} ⊆ H) ∨
      Disjoint {x : K.space | x.1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))} H) :
    Nonempty (FiberPreservingNDR K.space H) := by
  classical
  have hVfin : K.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hKfin.biUnion fun s _ ↦ s.finite_toSet
  let _ : Finite K.vertices := hVfin.to_subtype
  let Kabs : AbstractSimplicialComplex K.vertices := toAbstractSimplicialComplex K
  let _ : CompactSpace (AbstractSimplicialComplex.Realization Kabs) :=
    (AbstractSimplicialComplex.compactSpace_realization_iff_finite Kabs).mpr inferInstance
  -- Map `Realization Kabs → K.space` by barycentric evaluation.
  let ψVal : AbstractSimplicialComplex.Realization Kabs → E := fun x ↦
    x.1.sum fun v r ↦ r • v.1
  have hψ_open : ∀ x : AbstractSimplicialComplex.Realization Kabs,
      ψVal x ∈ intrinsicInterior ℝ
        (convexHull ℝ ((x.1.support.image Subtype.val : Finset E) : Set E)) := by
    intro x
    have hs : x.1.support.image Subtype.val ∈ K.faces :=
      (mem_toAbstractSimplicialComplex K).mp (AbstractSimplicialComplex.support_mem Kabs x)
    let s : Finset E := x.1.support.image Subtype.val
    have hindep : AffineIndependent ℝ ((↑) : s → E) := K.indep hs
    have hrange : range ((↑) : s → E) = (s : Set E) := by ext z; simp
    rw [← hrange, hindep.mem_intrinsicInterior_convexHull_iff]
    let e : x.1.support ≃ s :=
      { toFun := fun v ↦ ⟨v.1.1, Finset.mem_image_of_mem Subtype.val v.2⟩
        invFun := fun u ↦
          let hu := Finset.mem_image.mp u.2
          ⟨hu.choose, hu.choose_spec.1⟩
        left_inv := fun v ↦ by
          apply Subtype.ext
          apply Subtype.ext
          exact (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val v.2)).choose_spec.2
        right_inv := fun u ↦ Subtype.ext (Finset.mem_image.mp u.2).choose_spec.2 }
    let w : s → ℝ := fun u ↦ x.1 (e.symm u).1
    have hw_pos : ∀ u : s, 0 < w u := fun u ↦
      AbstractSimplicialComplex.Realization.pos_of_mem_support Kabs x (e.symm u).2
    have hw_sum : ∑ u : s, w u = 1 := by
      have h1 : ∑ u : s, w u = ∑ v : x.1.support, x.1 v.1 :=
        Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      rw [h1, Finset.sum_coe_sort]
      exact AbstractSimplicialComplex.Realization.sum_eq_one Kabs x
    refine ⟨w, hw_pos, hw_sum, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum]
    have h2 : ∑ u : s, w u • (u : E) = ∑ v : x.1.support, x.1 v.1 • v.1.1 := by
      refine Fintype.sum_equiv e.symm _ _ fun u ↦ ?_
      have hu : ((e.symm u).1 : E) = u.1 := (Finset.mem_image.mp u.2).choose_spec.2
      rw [hu]
    rw [h2, Finset.sum_coe_sort x.1.support (fun v ↦ x.1 v • v.1)]
    rfl
  let ψ : AbstractSimplicialComplex.Realization Kabs → K.space := fun x ↦
    ⟨ψVal x, K.convexHull_subset_space
      ((mem_toAbstractSimplicialComplex K).mp (AbstractSimplicialComplex.support_mem Kabs x))
      (intrinsicInterior_subset (hψ_open x))⟩
  have hψ_cont : Continuous ψ := by
    refine continuous_induced_rng.mpr
      (AbstractSimplicialComplex.continuous_iff_faceInclusion.mpr ?_)
    intro σ
    have hcoord : ∀ v : K.vertices,
        Continuous fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ y.1 v := fun v ↦
      (continuous_apply v).comp (continuous_induced_dom :
        Continuous fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
          (y.1 : K.vertices → ℝ))
    have hsum : Continuous fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
        ∑ v ∈ σ.1, y.1 v • v.1 := by
      have hgen : ∀ t : Finset K.vertices,
          Continuous fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
            ∑ v ∈ t, y.1 v • v.1 := fun t ↦
        Finset.induction_on t (by simpa using continuous_const) fun a s has ih ↦
          (((hcoord a).smul (continuous_const (y := a.1))).add ih).congr
            fun y ↦ (Finset.sum_insert (f := fun v ↦ y.1 v • v.1) has).symm
      exact hgen σ.1
    refine hsum.congr fun y ↦ ?_
    change ∑ v ∈ σ.1, y.1 v • v.1 =
      (AbstractSimplicialComplex.faceInclusion Kabs σ y).1.sum fun v r ↦ r • v.1
    rw [AbstractSimplicialComplex.faceInclusion_val]
    exact (Finsupp.sum_of_support_subset y.1
      (AbstractSimplicialComplex.StandardSimplex.support_subset y) (fun v r ↦ r • v.1)
      fun _ _ ↦ zero_smul ℝ _).symm
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have hval : ψVal x = ψVal y := congrArg Subtype.val hxy
    have hsx : x.1.support.image Subtype.val ∈ K.faces :=
      (mem_toAbstractSimplicialComplex K).mp (AbstractSimplicialComplex.support_mem Kabs x)
    have hsy : y.1.support.image Subtype.val ∈ K.faces :=
      (mem_toAbstractSimplicialComplex K).mp (AbstractSimplicialComplex.support_mem Kabs y)
    have hseq : x.1.support.image Subtype.val = y.1.support.image Subtype.val :=
      K.eq_of_mem_intrinsicInterior hsx hsy (hψ_open x) (hval ▸ hψ_open y)
    have hsuppeq : x.1.support = y.1.support := by
      ext v
      have hv := Finset.ext_iff.mp hseq v.1
      simpa [Finset.mem_image, Subtype.val_injective.eq_iff] using hv
    let s : Finset E := x.1.support.image Subtype.val
    have hindep : AffineIndependent ℝ ((↑) : s → E) := K.indep hsx
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ x.1.support
    · have hvy : v ∈ y.1.support := hsuppeq ▸ hv
      let e : x.1.support ≃ s :=
        { toFun := fun u ↦ ⟨u.1.1, Finset.mem_image_of_mem Subtype.val u.2⟩
          invFun := fun u ↦ let hu := Finset.mem_image.mp u.2; ⟨hu.choose, hu.choose_spec.1⟩
          left_inv := fun u ↦ Subtype.ext <| Subtype.ext
            (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val u.2)).choose_spec.2
          right_inv := fun u ↦ Subtype.ext (Finset.mem_image.mp u.2).choose_spec.2 }
      let wx : s → ℝ := fun u ↦ x.1 (e.symm u).1
      let wy : s → ℝ := fun u ↦ y.1 (e.symm u).1
      have hwx_sum : ∑ u : s, wx u = 1 := by
        have h1 : ∑ u : s, wx u = ∑ u : x.1.support, x.1 u.1 :=
          Fintype.sum_equiv e.symm wx (fun u ↦ x.1 u.1) fun _ ↦ rfl
        rw [h1, Finset.sum_coe_sort]
        exact AbstractSimplicialComplex.Realization.sum_eq_one Kabs x
      have hwy_sum : ∑ u : s, wy u = 1 := by
        have h1 : ∑ u : s, wy u = ∑ u : x.1.support, y.1 u.1 :=
          Fintype.sum_equiv e.symm wy (fun u ↦ y.1 u.1) fun _ ↦ rfl
        rw [h1, Finset.sum_coe_sort, hsuppeq]
        exact AbstractSimplicialComplex.Realization.sum_eq_one Kabs y
      have haffx : ∑ u : s, wx u • (u : E) = ψVal x := by
        have h2 : ∑ u : s, wx u • (u : E) = ∑ u : x.1.support, x.1 u.1 • u.1.1 :=
          Fintype.sum_equiv e.symm _ _ fun u ↦ by
            have hu : ((e.symm u).1 : E) = u.1 := (Finset.mem_image.mp u.2).choose_spec.2
            rw [hu]
        rw [h2, Finset.sum_coe_sort x.1.support (fun u ↦ x.1 u • u.1)]; rfl
      have haffy : ∑ u : s, wy u • (u : E) = ψVal y := by
        have h2 : ∑ u : s, wy u • (u : E) = ∑ u : x.1.support, y.1 u.1 • u.1.1 :=
          Fintype.sum_equiv e.symm _ _ fun u ↦ by
            have hu : ((e.symm u).1 : E) = u.1 := (Finset.mem_image.mp u.2).choose_spec.2
            rw [hu]
        rw [h2, Finset.sum_coe_sort x.1.support (fun u ↦ y.1 u • u.1), hsuppeq]; rfl
      have h0 : ∑ i : s, (wx - wy) i = 0 := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hwx_sum, hwy_sum, sub_self]
      have hvsub : Finset.univ.weightedVSub ((↑) : s → E) (wx - wy) = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ h0 0]
        simp only [Finset.weightedVSubOfPoint_apply, Pi.sub_apply, vsub_eq_sub, sub_zero,
          sub_smul, Finset.sum_sub_distrib, haffx, haffy, hval, sub_self]
      have hEq : wx (e ⟨v, hv⟩) = wy (e ⟨v, hv⟩) :=
        sub_eq_zero.mp (hindep Finset.univ (wx - wy) h0 hvsub (e ⟨v, hv⟩) (Finset.mem_univ _))
      simpa [wx, wy] using hEq
    · have hvy : v ∉ y.1.support := hsuppeq ▸ hv
      rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp hvy]
  have hψ_surj : Function.Surjective ψ := by
    intro p
    obtain ⟨s, hs, hpint⟩ := (K.existsUnique_mem_intrinsicInterior p.2).exists
    have hindep : AffineIndependent ℝ ((↑) : s → E) := K.indep hs
    have hrange : range ((↑) : s → E) = (s : Set E) := by ext z; simp
    rw [← hrange, hindep.mem_intrinsicInterior_convexHull_iff] at hpint
    obtain ⟨w, hwpos, hwsum, hwcomb⟩ := hpint
    have hsV : ∀ u ∈ s, u ∈ K.vertices := fun u hu ↦
      K.vertices_eq.symm ▸ Set.mem_biUnion hs hu
    let f : K.vertices →₀ ℝ :=
      ∑ u : s, Finsupp.single ⟨u.1, hsV u.1 u.2⟩ (w u)
    have hf_apply : ∀ v : K.vertices, f v = if hv : v.1 ∈ s then w ⟨v.1, hv⟩ else 0 := by
      intro v
      dsimp only [f]
      rw [← Finsupp.applyAddHom_apply, map_sum]
      simp only [Finsupp.applyAddHom_apply]
      by_cases hv : v.1 ∈ s
      · simp only [hv, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨v.1, hv⟩]
        · simp
        · intro b _ hne
          exact Finsupp.single_eq_of_ne fun heq ↦
            hne (Subtype.ext (congrArg (Subtype.val : K.vertices → E) heq).symm)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hv, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        exact Finsupp.single_eq_of_ne fun heq ↦
          hv ((congrArg (Subtype.val : K.vertices → E) heq) ▸ b.2)
    have hf_nonneg : ∀ v, 0 ≤ f v := fun v ↦ by
      rw [hf_apply]
      split_ifs with hv
      · exact (hwpos ⟨v.1, hv⟩).le
      · exact le_rfl
    have hf_supp : f.support.image Subtype.val = s := by
      ext u
      simp only [Finset.mem_image, Finsupp.mem_support_iff, hf_apply]
      constructor
      · rintro ⟨v, hv, rfl⟩
        by_contra hus
        simp only [hus, ↓reduceDIte] at hv
        exact hv rfl
      · intro hus
        refine ⟨⟨u, hsV u hus⟩, ?_, rfl⟩
        simp only [hus, ↓reduceDIte]
        exact (hwpos ⟨u, hus⟩).ne'
    have hf_sum : f.sum (fun _ r ↦ r) = 1 := by
      have hsub : f.support ⊆
          Finset.univ.image (fun u : s ↦ (⟨u.1, hsV u.1 u.2⟩ : K.vertices)) := by
        intro v hv
        have hvs : v.1 ∈ s := hf_supp ▸ Finset.mem_image_of_mem Subtype.val hv
        exact Finset.mem_image.mpr ⟨⟨v.1, hvs⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      rw [Finsupp.sum_of_support_subset f hsub _ fun _ _ ↦ rfl, Finset.sum_image]
      · refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hwsum
        rw [hf_apply]
        simp only [u.2, ↓reduceDIte]
      · intro a _ b _ hab
        exact Subtype.ext (congrArg (Subtype.val : K.vertices → E) hab)
    have hf_mem : f ∈ (AbstractSimplicialComplex.standardGeometricComplex Kabs).space :=
      TauCeti.mem_standardGeometricComplex_space_iff.mpr
        ⟨hf_nonneg, hf_sum,
          (mem_toAbstractSimplicialComplex K).mpr (show f.support.image Subtype.val ∈ K.faces from
            hf_supp ▸ hs)⟩
    refine ⟨⟨f, hf_mem⟩, Subtype.ext ?_⟩
    change f.sum (fun v r ↦ r • v.1) = p.1
    have hsub : f.support ⊆
        Finset.univ.image (fun u : s ↦ (⟨u.1, hsV u.1 u.2⟩ : K.vertices)) := by
      intro v hv
      have hvs : v.1 ∈ s := hf_supp ▸ Finset.mem_image_of_mem Subtype.val hv
      exact Finset.mem_image.mpr ⟨⟨v.1, hvs⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    rw [Finsupp.sum_of_support_subset f hsub (fun v r ↦ r • v.1) fun _ _ ↦ zero_smul ℝ _,
      Finset.sum_image]
    · rw [← hwcomb, Finset.univ.affineCombination_eq_linear_combination _ _ hwsum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hf_apply]
      simp only [u.2, ↓reduceDIte]
    · intro a _ b _ hab
      exact Subtype.ext (congrArg (Subtype.val : K.vertices → E) hab)
  let ψHomeo : AbstractSimplicialComplex.Realization Kabs ≃ₜ K.space :=
    hψ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  -- Build the abstract subcomplex corresponding to `H`.
  let Pabs : PreAbstractSimplicialComplex K.vertices :=
    { faces := {σ : Finset K.vertices | σ ∈ Kabs ∧
        ∀ x : K.space,
          x.1 ∈ intrinsicInterior ℝ
            (convexHull ℝ ((σ.image Subtype.val : Finset E) : Set E)) →
          x ∈ H}
      isRelLowerSet_faces := by
        intro σ ⟨hσK, hσH⟩
        refine ⟨Kabs.isRelLowerSet_faces.prop_of_mem hσK, fun τ hτσ hτne ↦ ?_⟩
        refine ⟨Kabs.isRelLowerSet_faces.mem_of_le hσK hτσ hτne, fun x hx ↦ ?_⟩
        let s := σ.image Subtype.val
        have hsK : s ∈ K.faces := (mem_toAbstractSimplicialComplex K).mp hσK
        have hindep : AffineIndependent ℝ ((↑) : s → E) := K.indep hsK
        have hrange : range ((↑) : s → E) = (s : Set E) := by ext z; simp
        have hch : x.1 ∈ convexHull ℝ (s : Set E) :=
          convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image hτσ))
            (intrinsicInterior_subset hx)
        obtain ⟨wE, hw0E, hw1E, hwcombE⟩ := Finset.mem_convexHull'.mp hch
        let w : s → ℝ := fun i ↦ wE i.1
        have hw0 : ∀ i : s, 0 ≤ w i := fun i ↦ hw0E i.1 i.2
        have hw1 : ∑ i : s, w i = 1 := by
          dsimp only [w]
          rw [Finset.sum_coe_sort s wE]
          exact hw1E
        have hwcomb : Finset.univ.affineCombination ℝ ((↑) : s → E) w = x.1 := by
          rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1]
          dsimp only [w]
          rw [Finset.sum_coe_sort s (fun y ↦ wE y • y)]
          exact hwcombE
        have hsne : (Finset.univ : Finset s).Nonempty := by
          obtain ⟨u, hu⟩ := (hτne.mono hτσ).image Subtype.val
          exact ⟨⟨u, hu⟩, Finset.mem_univ _⟩
        have hcard_pos : (0 : ℝ) < (Fintype.card s : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hsne
        -- Approximate `x` by strictly positive convex combinations in the open simplex of `s`.
        let seq : ℕ → E := fun n ↦
          let t : ℝ := ((n : ℝ) + 2)⁻¹
          Finset.univ.affineCombination ℝ ((↑) : s → E)
            (fun i ↦ (1 - t) * w i + t / (Fintype.card s : ℝ))
        have hseq_int :
            ∀ n, seq n ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := fun n ↦ by
          let t : ℝ := ((n : ℝ) + 2)⁻¹
          have ht0 : 0 < t := by positivity
          have ht1 : t < 1 := by
            have : (1 : ℝ) < (n : ℝ) + 2 := by linarith
            exact inv_lt_one_of_one_lt₀ this
          rw [← hrange, hindep.mem_intrinsicInterior_convexHull_iff]
          refine ⟨fun i ↦ (1 - t) * w i + t / (Fintype.card s : ℝ), fun i ↦ ?_, ?_, rfl⟩
          · have : 0 ≤ (1 - t) * w i := mul_nonneg (sub_nonneg.mpr ht1.le) (hw0 i)
            have : 0 < t / (Fintype.card s : ℝ) := div_pos ht0 hcard_pos
            linarith
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
            ring
        have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds x.1) := by
          let c : E := Finset.univ.centroid ℝ ((↑) : s → E)
          have hseq_eq : seq = fun n : ℕ ↦
              (1 - ((n : ℝ) + 2)⁻¹) • x.1 + (((n : ℝ) + 2)⁻¹) • c := by
            funext n
            let t : ℝ := ((n : ℝ) + 2)⁻¹
            have hsum_w : ∑ i : s, ((1 - t) * w i + t / (Fintype.card s : ℝ)) = 1 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
              ring
            have hsum_c : ∑ _i : s, ((Fintype.card s : ℝ)⁻¹) = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_inv_cancel₀ hcard_pos.ne']
            dsimp only [seq, c]
            rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum_w, ← hwcomb,
              Finset.univ.affineCombination_eq_linear_combination _ _ hw1,
              Finset.centroid_def, Finset.univ.affineCombination_eq_linear_combination _ _ (by
                simpa [Finset.centroidWeights] using hsum_c)]
            rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.centroidWeights_apply, Finset.card_univ, add_smul, mul_smul,
              div_eq_mul_inv]
            rfl
          rw [hseq_eq]
          have ht0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹)
              Filter.atTop (nhds (0 : ℝ)) := by
            refine tendsto_inv_atTop_zero.comp ?_
            exact Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
          have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) • x.1 +
              (((n : ℝ) + 2)⁻¹) • c) Filter.atTop
              (nhds ((1 - (0 : ℝ)) • x.1 + (0 : ℝ) • c)) :=
            ((tendsto_const_nhds.sub ht0).smul_const x.1).add (ht0.smul_const c)
          simpa using h1
        have hxcl : x ∈ closure H := by
          refine mem_closure_of_tendsto
            (tendsto_subtype_rng.mpr (show Filter.Tendsto
              (fun n ↦ (⟨seq n, K.convexHull_subset_space hsK
                (intrinsicInterior_subset (hseq_int n))⟩ : K.space).1)
              Filter.atTop (nhds x.1) from hseq_tendsto)) ?_
          exact Filter.Eventually.of_forall fun n ↦ hσH _ (hseq_int n)
        exact hHclosed.closure_subset hxcl }
  have hpre : ψHomeo ⁻¹' H =
      {y : AbstractSimplicialComplex.Realization Kabs | y.1.support ∈ Pabs} := by
    ext y
    constructor
    · intro hyH
      have hs : y.1.support ∈ Kabs := AbstractSimplicialComplex.support_mem Kabs y
      refine ⟨hs, ?_⟩
      rcases hHcompat _ ((mem_toAbstractSimplicialComplex K).mp hs) with hsub | hdisj
      · exact fun x hx ↦ hsub hx
      · exact (Set.disjoint_left.mp hdisj (hψ_open y) hyH).elim
    · rintro ⟨_, hH⟩
      exact hH (ψHomeo y) (hψ_open y)
  let eSub := (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph Kabs).trans
    ψHomeo
  have heSub_img : eSub '' {x | (x.1.support : Set (TauCeti.SetLike.Face Kabs)) ⊆
      {σ | σ.1 ∈ Pabs}} = H := by
    have hpre_sub :=
      preimage_barycentricSubdivisionRealizationHomeomorph_setOf_support_mem Kabs Pabs
    rw [← hpre_sub, ← hpre]
    exact eSub.image_preimage H
  exact ⟨(fiberPreservingNDRFullSubcomplex
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Kabs.toPreAbstractSimplicialComplex)
    {σ : TauCeti.SetLike.Face Kabs | σ.1 ∈ Pabs}).transport eSub heSub_img⟩

/-! ### Instantiation on complex projective hypersurfaces -/

/-- For any homogeneous polynomial `F` of degree `d` in `N + 1` variables over `ℂ`, its complex
projective zero locus `V(F) ⊆ ℙ^N(ℂ)` admits a `FiberPreservingNDR`. -/
theorem exists_fiberPreservingNDR_complexProjectiveZeroLocus
    {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ} (hF : F.IsHomogeneous d) :
    Nonempty (FiberPreservingNDR (ℙ ℂ (Fin (N + 1) → ℂ))
      (TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F))) := by
  let ι := Fin (N + 1)
  let α := (ι × ι) ⊕ (ι × ι)
  let eIdx : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eReal : (Fin (Fintype.card α) → ℝ) ≃ₜ (α → ℝ) :=
    { toFun := fun v a ↦ v (eIdx a)
      invFun := fun a i ↦ a (eIdx.symm i)
      left_inv := fun v ↦ funext fun i ↦ by simp
      right_inv := fun a ↦ funext fun x ↦ by simp
      continuous_toFun := continuous_pi fun a ↦ continuous_apply (eIdx a)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (eIdx.symm i) }
  let eMat : (ι × ι → ℂ) ≃ₜ Matrix ι ι ℂ :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      invFun := fun A p ↦ A p.1 p.2
      left_inv := fun f ↦ funext fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
      continuous_invFun :=
        continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1) }
  let eCoord : (Fin (Fintype.card α) → ℝ) ≃ₜ Matrix ι ι ℂ :=
    eReal.trans ((TauCeti.complexToRealPi (ι × ι)).symm.toHomeomorph.trans eMat)
  let B : Set (Fin (Fintype.card α) → ℝ) :=
    eCoord ⁻¹' TauCeti.hermitianProjectorLocus ι ℂ
  let H : Set (ℙ ℂ (Fin (N + 1) → ℂ)) :=
    TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)
  let S₀ : Set (Fin (Fintype.card α) → ℝ) :=
    eCoord ⁻¹' (Projectivization.hermitianProjector '' H)
  have hBcomp : IsCompact B :=
    eCoord.isCompact_preimage.mpr
      (TauCeti.isCompact_hermitianProjectorLocus (ι := ι) (𝕜 := ℂ))
  have hBsa : TauCeti.IsSemialgebraic B :=
    (TauCeti.isSemialgebraic_preimage_comp_equiv eIdx).mpr
      (TauCeti.isSemialgebraic_hermitianProjectorLocus (ι := ι))
  have hSsa : TauCeti.IsSemialgebraic S₀ :=
    (TauCeti.isSemialgebraic_preimage_comp_equiv eIdx).mpr
      (TauCeti.isSemialgebraic_image_hermitianProjector_complexProjectiveZeroLocus
        (p := fun _ : Unit ↦ F) (d := fun _ ↦ d) (fun _ ↦ hF))
  obtain ⟨K, Φ, hKfin, hKcompat⟩ :=
    exists_finite_simplicialComplex_homeomorph_of_isCompact_isSemialgebraic
      hBcomp hBsa (r := 1) (fun _ ↦ S₀) (fun _ ↦ hSsa)
  -- Homeomorphism `ℙ ℂ (Fin (N + 1) → ℂ) ≃ₜ B` via Hermitian projectors.
  have hEmb := Projectivization.isClosedEmbedding_hermitianProjector (ι := ι) (𝕜 := ℂ)
  let eLocus : ℙ ℂ (Fin (N + 1) → ℂ) ≃ₜ TauCeti.hermitianProjectorLocus ι ℂ :=
    hEmb.toIsEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (Projectivization.range_hermitianProjector (ι := ι) (𝕜 := ℂ)))
  let eB : TauCeti.hermitianProjectorLocus ι ℂ ≃ₜ B :=
    { toFun := fun A ↦ ⟨eCoord.symm A.1, by simp [B, A.2]⟩
      invFun := fun b ↦ ⟨eCoord b.1, b.2⟩
      left_inv := fun A ↦ Subtype.ext (eCoord.apply_symm_apply A.1)
      right_inv := fun b ↦ Subtype.ext (eCoord.symm_apply_apply b.1)
      continuous_toFun :=
        continuous_induced_rng.mpr (eCoord.symm.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (eCoord.continuous.comp continuous_subtype_val) }
  let eTot : K.space ≃ₜ ℙ ℂ (Fin (N + 1) → ℂ) := Φ.trans (eLocus.trans eB).symm
  let H_K : Set K.space := eTot ⁻¹' H
  have hH_K_closed : IsClosed H_K :=
    (TauCeti.isClosed_complexProjectiveZeroLocus _).preimage eTot.continuous
  have hH_K_iff : ∀ x : K.space, x ∈ H_K ↔ (Φ x).1 ∈ S₀ := by
    intro x
    change eTot x ∈ H ↔ eCoord (Φ x).1 ∈ Projectivization.hermitianProjector '' H
    have hproj : Projectivization.hermitianProjector (eTot x) = eCoord (Φ x).1 := by
      have h1 : (eB (eLocus (eTot x)) : Fin (Fintype.card α) → ℝ) = (Φ x).1 :=
        congrArg Subtype.val ((eLocus.trans eB).apply_symm_apply (Φ x))
      have h2 : eCoord (eB (eLocus (eTot x))).1 = (eLocus (eTot x)).1 :=
        eCoord.apply_symm_apply _
      rw [← h1, h2]
      rfl
    rw [← hproj, Projectivization.hermitianProjector_injective.mem_set_image]
  have hH_K_compat : ∀ s ∈ K.faces,
      ({x : K.space | x.1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set _))} ⊆ H_K) ∨
      Disjoint {x : K.space | x.1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set _))} H_K := by
    intro s hs
    rcases hKcompat 0 s hs with hsub | hdisj
    · left
      intro x hx
      exact (hH_K_iff x).mpr (hsub ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩)
    · right
      refine Set.disjoint_left.mpr fun x hx hxH ↦ ?_
      exact Set.disjoint_left.mp hdisj ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩ ((hH_K_iff x).mp hxH)
  obtain ⟨dK⟩ := exists_fiberPreservingNDR_of_finite_simplicialComplex K hKfin H_K hH_K_closed
    hH_K_compat
  exact ⟨dK.transport eTot (eTot.image_preimage H)⟩

end AlgebraicGeometry.RegularNeighborhood
