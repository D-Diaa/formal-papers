/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreDiskCross
public import TauCeti.AlgebraicTopology.Cellular.LocalDegree
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.Topology.CWComplex.Classical.OpenCells
public import TauCeti.Topology.Homotopy.HurewiczFibration.Transport

/-!
# Local Radial Trivializations and Diagonal Probe for Serre Fibrations

For a Hurewicz fibration `p : E ⟶ B` with lifting function `Λ` over a simply connected CW complex
`B`, this module constructs:

1. Canonical path-independent fibre homology transport `scFiberTransIso`.
2. Radial Hurewicz trivializations `cellTriv` over characteristic `k`-disks and `openCellTriv`
   over open `k`-cells, yielding the cell summand inclusions `cellSummand`, the coproduct
   identification `preimageSkeletonIsoCoprod`, and the local chart coordinate probe `probe`.
3. Off-diagonal vanishing (`cellSummand_comp_probe_of_ne`) and diagonal normalization
   (`cellSummand_comp_probe_self`) of `probe` on `cellSummand`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 2.2 and 3.B.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
  AlgebraicTopology Metric Set Topology Topology.RelCWComplex unitInterval
open scoped Simplicial

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

section Geometry

variable {E B : TopCat.{u}} {p : E ⟶ B} [T2Space B] [CWComplex (univ : Set B)]

omit [T2Space B] [CWComplex (univ : Set B)] in
theorem serreFibrations_of_liftingFunction (Λ : TauCeti.LiftingFunction p.hom) :
    TauCeti.TopCat.serreFibrations p :=
  (TauCeti.LiftingFunction.isHurewiczFibration.{0} Λ).mem_serreFibrations

omit [T2Space B] in
theorem map_zero_mem_openCell (k : ℕ) (i : cell (univ : Set B) k) :
    map k i 0 ∈ openCell (C := (univ : Set B)) k i := by
  have h := (TauCeti.openCellHomeomorph k i ⟨0, mem_ball_self one_pos⟩).2
  rwa [TauCeti.openCellHomeomorph_apply] at h

private theorem smul_mem_closedBall {k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {v : ULiftRn.{u} k} (hv : v ∈ closedBall (0 : ULiftRn.{u} k) 1) :
    r • v ∈ closedBall (0 : ULiftRn.{u} k) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
  calc r * ‖v‖ ≤ 1 * 1 := mul_le_mul hr1 (mem_closedBall_zero_iff.1 hv) (norm_nonneg v) zero_le_one
    _ = 1 := one_mul 1

/-- Radial path in the `k`-cell `j` from the centre `map k j 0` to `map k j x.down`. -/
def cellRadialPath (k : ℕ) (j : cell (univ : Set B) k) (x : diskTop.{u} k) :
    Path (map k j 0) (map k j (x : ULiftRn.{u} k).down) where
  toFun t := TauCeti.TopCat.cellULiftMap (univ : Set B) k j
    ⟨(t : ℝ) • (x : ULiftRn.{u} k), smul_mem_closedBall t.2.1 t.2.2 x.2⟩
  continuous_toFun :=
    (TauCeti.TopCat.cellULiftMap (univ : Set B) k j).hom.continuous.comp
      ((continuous_subtype_val.smul continuous_const).subtype_mk _)
  source' := by
    rw [TauCeti.TopCat.cellULiftMap_apply]
    change map k j ((0 : ℝ) • (x : ULiftRn.{u} k).down) = map k j 0
    rw [zero_smul]
  target' := by
    rw [TauCeti.TopCat.cellULiftMap_apply]
    change map k j ((1 : ℝ) • (x : ULiftRn.{u} k).down) = map k j (x : ULiftRn.{u} k).down
    rw [one_smul]

omit [T2Space B] in
/-- The radial path to the centre `0` of a `k`-cell is the constant path `Path.refl`. -/
theorem cellRadialPath_zero (k : ℕ) (j : cell (univ : Set B) k) :
    cellRadialPath k j ⟨0, mem_closedBall_self zero_le_one⟩ = Path.refl (map k j 0) := by
  ext t
  change TauCeti.TopCat.cellULiftMap (univ : Set B) k j _ = map k j 0
  rw [TauCeti.TopCat.cellULiftMap_apply]
  change map k j ((t : ℝ) • (0 : Fin k → ℝ)) = map k j 0
  rw [smul_zero]

private def cellTrivHom (Λ : TauCeti.LiftingFunction p.hom) (k : ℕ)
    (j : cell (univ : Set B) k) :
    diskTop.{u} k ⊗ p.fiber (map k j 0) ⟶
      (TauCeti.TopCat.cellDiskPullbackPair p (univ : Set B) k j).fst :=
  let γFam : C((diskTop.{u} k × p.fiber (map k j 0)) × I, B) :=
    { toFun := fun z ↦ TauCeti.TopCat.cellULiftMap (univ : Set B) k j
        ⟨(z.2 : ℝ) • (z.1.1 : ULiftRn.{u} k), smul_mem_closedBall z.2.2.1 z.2.2.2 z.1.1.2⟩
      continuous_toFun :=
        (TauCeti.TopCat.cellULiftMap (univ : Set B) k j).hom.continuous.comp
          (((continuous_subtype_val.comp continuous_snd).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).subtype_mk
            fun z ↦ smul_mem_closedBall z.2.2.1 z.2.2.2 z.1.1.2) }
  let f₀ : C(diskTop.{u} k × p.fiber (map k j 0), E) :=
    ⟨fun z ↦ z.2.1, continuous_subtype_val.comp continuous_snd⟩
  let h0 : ∀ z, γFam (z, 0) = p.hom (f₀ z) := fun z ↦
    (cellRadialPath k j z.1).source.trans (Set.mem_singleton_iff.1 z.2.2).symm
  let L := Λ.liftFamily f₀ γFam h0
  TopCat.ofHom
    ⟨fun z ↦ ⟨(z.1, L (z, 1)),
        ((Λ.apply_liftFamily f₀ γFam h0 z 1).trans
          ((cellRadialPath k j z.1).target.trans
            (TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k j z.1).symm)).symm⟩,
      (continuous_fst.prodMk
        (L.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩

/-- Radial Hurewicz trivialization `(diskTop k × F_j, sphereSub k × F_j) ⟶`
`cellDiskPullbackPair j`. -/
def cellTriv (Λ : TauCeti.LiftingFunction p.hom) (k : ℕ) (j : cell (univ : Set B) k) :
    TopPair.ofSubset
        (CartesianMonoidalCategory.fst (diskTop.{u} k) (p.fiber (map k j 0)) ⁻¹' sphereSub.{u} k) ⟶
      TauCeti.TopCat.cellDiskPullbackPair p (univ : Set B) k j :=
  TopPair.ofSubsetMap (cellTrivHom Λ k j) fun _ hx ↦ hx

omit [T2Space B] in
theorem cellTriv_fst_apply_fst (Λ : TauCeti.LiftingFunction p.hom) (k : ℕ)
    (j : cell (univ : Set B) k) (z : (diskTop.{u} k ⊗ p.fiber (map k j 0) : TopCat.{u})) :
    (TopPair.Hom.fst (cellTriv Λ k j) z).1.1 = z.1 := by
  have hfst : TopPair.Hom.fst (cellTriv Λ k j) z = cellTrivHom Λ k j z :=
    TopPair.ofSubsetMap_fst_apply (cellTrivHom Λ k j) _ z
  exact congrArg (fun x ↦ x.1.1) hfst

omit [T2Space B] in
theorem cellTriv_fst_apply_snd (Λ : TauCeti.LiftingFunction p.hom) (k : ℕ)
    (j : cell (univ : Set B) k) (x : diskTop.{u} k) (e : p.fiber (map k j 0)) :
    (TopPair.Hom.fst (cellTriv Λ k j) (x, e)).1.2 =
      (Λ.transport (cellRadialPath k j x) e).1 := by
  have hfst : TopPair.Hom.fst (cellTriv Λ k j) (x, e) = cellTrivHom Λ k j (x, e) :=
    TopPair.ofSubsetMap_fst_apply (cellTrivHom Λ k j) _ (x, e)
  rw [congrArg (fun w ↦ w.1.2) hfst]
  dsimp only [cellTrivHom]
  exact (Λ.liftFamily_apply _ _ _ (x, e) 1).trans
    ((congrFun (congrArg DFunLike.coe (Λ.lift_congr rfl (by
      ext t
      rfl) _ _)) 1).trans
      (Λ.transport_apply_coe (cellRadialPath k j x) e).symm)

private theorem mem_skeletonLT_succ_of_mem_openCell {k : ℕ} {i : cell (univ : Set B) k} {b : B}
    (hb : b ∈ openCell (C := (univ : Set B)) k i) :
    b ∈ (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) := by
  exact_mod_cast openCell_subset_skeletonLT k i hb

/-- Open-cell coordinate homeomorphism `U_i ≃ₜ ballTop k` inside the `k`-skeleton `X^k`. -/
def openCellBallHomeo (k : ℕ) (i : cell (univ : Set B) k) :
    TopCat.of (Subtype.val ⁻¹' openCell (C := (univ : Set B)) k i :
        Set (TauCeti.skeletonObj (univ : Set B) (k + 1))) ≃ₜ
      ballTop.{u} k :=
  let e₁ : TopCat.of (Subtype.val ⁻¹' openCell (C := (univ : Set B)) k i :
        Set (TauCeti.skeletonObj (univ : Set B) (k + 1))) ≃ₜ
      openCell (C := (univ : Set B)) k i :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, mem_skeletonLT_succ_of_mem_openCell y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let e₂ : ball (0 : Fin k → ℝ) 1 ≃ₜ ballTop.{u} k :=
    { toFun := fun v ↦ ⟨ULift.up v.1, mem_ball_zero_iff.2 (mem_ball_zero_iff.1 v.2)⟩
      invFun := fun w ↦ ⟨w.1.down, mem_ball_zero_iff.2 (mem_ball_zero_iff.1 w.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (Homeomorph.ulift.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (Homeomorph.ulift.continuous.comp continuous_subtype_val).subtype_mk _ }
  (e₁.trans (TauCeti.openCellHomeomorph k i).symm).trans e₂

theorem coe_openCellBallHomeo_symm_apply (k : ℕ) (i : cell (univ : Set B) k) (v : ballTop.{u} k) :
    ((openCellBallHomeo.{u} k i).symm v : B) = map k i (v : ULiftRn.{u} k).down := by
  change (TauCeti.openCellHomeomorph k i ⟨(v : ULiftRn.{u} k).down, _⟩ : B) = _
  rw [TauCeti.openCellHomeomorph_apply]

theorem openCellBallHomeo_eq_zero_iff (k : ℕ) (i : cell (univ : Set B) k)
    (x : (Subtype.val ⁻¹' openCell (C := (univ : Set B)) k i :
      Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))) :
    ((openCellBallHomeo.{u} k i x : ULiftRn.{u} k) = 0) ↔ (x.1 : B) = map k i 0 := by
  constructor
  · intro h0
    have h1 := congrArg (fun v : ballTop.{u} k ↦ ((openCellBallHomeo.{u} k i).symm v : B))
      (Subtype.ext h0 : openCellBallHomeo.{u} k i x = ⟨0, mem_ball_self one_pos⟩)
    rw [Homeomorph.symm_apply_apply, coe_openCellBallHomeo_symm_apply] at h1
    exact h1
  · intro hx
    apply ULift.ext
    change ((openCellBallHomeo.{u} k i x : ULiftRn.{u} k).down : Fin k → ℝ) = 0
    have h0 : x = (openCellBallHomeo.{u} k i).symm ⟨0, mem_ball_self one_pos⟩ :=
      Subtype.ext <| Subtype.ext
        (hx.trans (coe_openCellBallHomeo_symm_apply k i ⟨0, mem_ball_self one_pos⟩).symm)
    rw [h0, Homeomorph.apply_symm_apply]
    rfl

/-- Radial path in the open `k`-cell `i` from `map k i v.down` back to `map k i 0`. -/
def openCellRadialBackPath (k : ℕ) (i : cell (univ : Set B) k) (v : ballTop.{u} k) :
    Path (map k i (v : ULiftRn.{u} k).down) (map k i 0) where
  toFun t := TauCeti.TopCat.cellULiftMap (univ : Set B) k i
    ⟨(1 - (t : ℝ)) • (v : ULiftRn.{u} k),
      smul_mem_closedBall (sub_nonneg.2 t.2.2) (sub_le_self 1 t.2.1) (ball_subset_closedBall v.2)⟩
  continuous_toFun :=
    (TauCeti.TopCat.cellULiftMap (univ : Set B) k i).hom.continuous.comp
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).subtype_mk _)
  source' := by
    rw [TauCeti.TopCat.cellULiftMap_apply]
    change map k i ((1 - (0 : ℝ)) • (v : ULiftRn.{u} k).down) = map k i (v : ULiftRn.{u} k).down
    rw [sub_zero, one_smul]
  target' := by
    rw [TauCeti.TopCat.cellULiftMap_apply]
    change map k i ((1 - (1 : ℝ)) • (v : ULiftRn.{u} k).down) = map k i 0
    rw [sub_self, zero_smul]

/-- The `k`-skeleton preimage space `p⁻¹(X^k)`. -/
abbrev skelPreimageObj (p : E ⟶ B) (k : ℕ) : TopCat.{u} :=
  (TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k).fst

/-- The preimage of the open `k`-cell `i` inside `p⁻¹(X^k)`. -/
abbrev openCellPreimageSet (p : E ⟶ B) (k : ℕ) (i : cell (univ : Set B) k) :
    Set (skelPreimageObj p k) :=
  {e | p e.1 ∈ openCell (C := (univ : Set B)) k i}

/-- The fibre over the centre of the `k`-cell `i` inside `p⁻¹(X^k)`. -/
abbrev fiberPreimageSet (p : E ⟶ B) (k : ℕ) (i : cell (univ : Set B) k) :
    Set (skelPreimageObj p k) :=
  {e | p e.1 = map k i 0}

theorem isOpen_openCellPreimageSet (p : E ⟶ B) (k : ℕ) (i : cell (univ : Set B) k) :
    IsOpen (openCellPreimageSet p k i) := by
  have hpSk : Continuous (fun e : skelPreimageObj p k ↦
      (⟨p e.1, e.2⟩ : TauCeti.skeletonObj (univ : Set B) (k + 1))) :=
    (p.hom.continuous.comp continuous_subtype_val).subtype_mk fun e ↦ e.2
  exact (TauCeti.isOpen_preimage_val_openCell (C := (univ : Set B)) k subset_rfl i).preimage hpSk

theorem isClosed_fiberPreimageSet (p : E ⟶ B) (k : ℕ) (i : cell (univ : Set B) k) :
    IsClosed (fiberPreimageSet p k i) :=
  isClosed_singleton.preimage (p.hom.continuous.comp continuous_subtype_val)

theorem fiberPreimageSet_subset_openCellPreimageSet (p : E ⟶ B) (k : ℕ)
    (i : cell (univ : Set B) k) :
    fiberPreimageSet p k i ⊆ openCellPreimageSet p k i := by
  intro e he
  change p e.1 ∈ openCell (C := (univ : Set B)) k i
  rw [show p e.1 = map k i 0 from he]
  exact map_zero_mem_openCell k i

theorem map_openCellBallHomeo_down (k : ℕ) (i : cell (univ : Set B) k)
    (e : TopCat.of (openCellPreimageSet p k i)) :
    map k i (openCellBallHomeo.{u} k i ⟨⟨p e.1.1, e.1.2⟩, e.2⟩ : ULiftRn.{u} k).down =
      p e.1.1 := by
  have hsymm := coe_openCellBallHomeo_symm_apply k i
    (openCellBallHomeo.{u} k i ⟨⟨p e.1.1, e.1.2⟩, e.2⟩)
  rw [← hsymm]
  change ((openCellBallHomeo.{u} k i).symm (openCellBallHomeo.{u} k i ⟨⟨p e.1.1, e.1.2⟩, e.2⟩) :
    B) = p e.1.1
  rw [Homeomorph.symm_apply_apply]

private def openCellTrivHom (Λ : TauCeti.LiftingFunction p.hom) (k : ℕ)
    (i : cell (univ : Set B) k) :
    TopCat.of (openCellPreimageSet p k i) ⟶ ballTop.{u} k ⊗ p.fiber (map k i 0) :=
  let coord : C(TopCat.of (openCellPreimageSet p k i), ballTop.{u} k) :=
    ⟨fun e ↦ openCellBallHomeo.{u} k i ⟨⟨p e.1.1, e.1.2⟩, e.2⟩,
      (openCellBallHomeo.{u} k i).continuous.comp
        (((p.hom.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
          _).subtype_mk _)⟩
  let γFam : C(TopCat.of (openCellPreimageSet p k i) × I, B) :=
    { toFun := fun z ↦ TauCeti.TopCat.cellULiftMap (univ : Set B) k i
        ⟨(1 - (z.2 : ℝ)) • (coord z.1 : ULiftRn.{u} k),
          smul_mem_closedBall (sub_nonneg.2 z.2.2.2) (sub_le_self 1 z.2.2.1)
            (ball_subset_closedBall (coord z.1).2)⟩
      continuous_toFun :=
        (TauCeti.TopCat.cellULiftMap (univ : Set B) k i).hom.continuous.comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
            (continuous_subtype_val.comp (coord.continuous.comp continuous_fst))).subtype_mk
            fun z ↦ smul_mem_closedBall (sub_nonneg.2 z.2.2.2) (sub_le_self 1 z.2.2.1)
              (ball_subset_closedBall (coord z.1).2)) }
  let f₀ : C(TopCat.of (openCellPreimageSet p k i), E) :=
    ⟨fun e ↦ e.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
  let h0 : ∀ e, γFam (e, 0) = p.hom (f₀ e) := fun e ↦
    (openCellRadialBackPath k i (coord e)).source.trans (map_openCellBallHomeo_down k i e)
  let L := Λ.liftFamily f₀ γFam h0
  TopCat.ofHom
    ⟨fun e ↦ (coord e, ⟨L (e, 1),
        (Λ.apply_liftFamily f₀ γFam h0 e 1).trans (openCellRadialBackPath k i (coord e)).target⟩),
      coord.continuous.prodMk
        ((L.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)⟩

/-- Radial Hurewicz trivialization over the open `k`-cell `U_i`:
`(E|_{U_i}, E|_{U_i \ {x_i}}) ⟶ (ballTop k × F_i, punctSub k × F_i)`. -/
def openCellTriv (Λ : TauCeti.LiftingFunction p.hom) (k : ℕ) (i : cell (univ : Set B) k) :
    TopPair.interPair (X := skelPreimageObj p k)
        (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ ⟶
      TopPair.ofSubset
        (CartesianMonoidalCategory.fst (ballTop.{u} k) (p.fiber (map k i 0)) ⁻¹' punctSub.{u} k) :=
  TopPair.ofSubsetMap (openCellTrivHom Λ k i) fun e he ↦
    (not_congr (openCellBallHomeo_eq_zero_iff k i ⟨⟨p e.1.1, e.1.2⟩, e.2⟩)).2 he

theorem openCellTriv_fst_apply (Λ : TauCeti.LiftingFunction p.hom) (k : ℕ)
    (i : cell (univ : Set B) k) (e : TopCat.of (openCellPreimageSet p k i)) :
    let v : ballTop.{u} k := openCellBallHomeo.{u} k i ⟨⟨p e.1.1, e.1.2⟩, e.2⟩
    (TopPair.Hom.fst (openCellTriv Λ k i) e).1 = v ∧
      ((TopPair.Hom.fst (openCellTriv Λ k i) e).2 : E) =
        Λ.lift e.1.1 (openCellRadialBackPath k i v).toContinuousMap
          ((openCellRadialBackPath k i v).source.trans (map_openCellBallHomeo_down k i e)) 1 := by
  intro v
  have hfst : TopPair.Hom.fst (openCellTriv Λ k i) e = openCellTrivHom Λ k i e :=
    TopPair.ofSubsetMap_fst_apply (openCellTrivHom Λ k i) _ e
  refine ⟨congrArg Prod.fst hfst, ?_⟩
  rw [congrArg (fun x ↦ (x.2 : E)) hfst]
  dsimp only [openCellTrivHom]
  exact (Λ.liftFamily_apply _ _ _ e 1).trans
    (congrFun (congrArg DFunLike.coe (Λ.lift_congr rfl (by
      ext t
      rfl) _ _)) 1)

private theorem notMem_fiberPreimage_of_mem_skeletonLT (k : ℕ) (i : cell (univ : Set B) k)
    (e : (TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k).snd) :
    (⟨e.1, TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) k e.2⟩ :
      skelPreimageObj p k) ∈ (fiberPreimageSet p k i)ᶜ := by
  intro he
  have hm : p e.1 ∈ openCell (C := (univ : Set B)) k i := by
    rw [show p e.1 = map k i 0 from he]
    exact map_zero_mem_openCell k i
  exact TauCeti.notMem_skeletonLT_of_mem_openCell k hm e.2

/-- The pair inclusion `(E_k, E_{k-1}) ⟶ (E_k, E_k \ F_i)`. -/
def skelPairToComplFiber (k : ℕ) (i : cell (univ : Set B) k) :
    TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k ⟶
      TopPair.ofSubset (fiberPreimageSet p k i)ᶜ :=
  TopPair.ofHom (𝟙 _)
    (TopCat.ofHom
      ⟨fun e ↦ ⟨⟨e.1, TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) k e.2⟩,
          notMem_fiberPreimage_of_mem_skeletonLT k i e⟩,
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩)
    (by
      ext e
      rfl)

theorem skelPairToComplFiber_fst (k : ℕ) (i : cell (univ : Set B) k) :
    TopPair.Hom.fst (skelPairToComplFiber (p := p) k i) = 𝟙 _ := (rfl)

end Geometry

section SimplyConnectedTransport

variable {E B : TopCat.{u}} {p : E ⟶ B} [SimplyConnectedSpace B]
  (Λ : TauCeti.LiftingFunction p.hom) (R : Type u) [CommRing R]

/-- Canonical simply-connected fibre homology transport isomorphism `H_q(p⁻¹(b₁)) ≅ H_q(p⁻¹(b₂))`,
independent of the choice of path between `b₁` and `b₂`. -/
def scFiberTransIso (b₁ b₂ : B) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₁) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₂) :=
  let hp := serreFibrations_of_liftingFunction Λ
  let γ : Path b₁ b₂ := (PathConnectedSpace.joined b₁ b₂).somePath
  { hom := TauCeti.TopCat.fiberHomologyTransport hp (ModuleCat.of R R) q γ
    inv := TauCeti.TopCat.fiberHomologyTransport hp (ModuleCat.of R R) q γ.symm
    hom_inv_id := by
      rw [← TauCeti.TopCat.fiberHomologyTransport_trans,
        TauCeti.TopCat.fiberHomologyTransport_congr hp _ q (Path.Homotopic.trans_symm γ),
        TauCeti.TopCat.fiberHomologyTransport_refl]
    inv_hom_id := by
      rw [← TauCeti.TopCat.fiberHomologyTransport_trans,
        TauCeti.TopCat.fiberHomologyTransport_congr hp _ q (Path.Homotopic.symm_trans γ),
        TauCeti.TopCat.fiberHomologyTransport_refl] }

theorem fiberHomologyTransport_eq_scFiberTransIso (b₁ b₂ : B) (q : ℕ) (γ : Path b₁ b₂) :
    TauCeti.TopCat.fiberHomologyTransport (serreFibrations_of_liftingFunction Λ)
        (ModuleCat.of R R) q γ =
      (scFiberTransIso Λ R b₁ b₂ q).hom := by
  have huniq : Nonempty (Unique (Path.Homotopic.Quotient b₁ b₂)) :=
    ((simply_connected_iff_unique_homotopic B).1 inferInstance).2 b₁ b₂
  obtain ⟨u⟩ := huniq
  have hhom : γ.Homotopic (PathConnectedSpace.joined b₁ b₂).somePath :=
    Quotient.exact ((u.uniq ⟦γ⟧).trans (u.uniq _).symm)
  exact TauCeti.TopCat.fiberHomologyTransport_congr (serreFibrations_of_liftingFunction Λ)
    (ModuleCat.of R R) q hhom

theorem singularHomologyMap_fiberTransport_eq_scFiberTransIso {b₁ b₂ : B} (γ : Path b₁ b₂) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (TauCeti.fiberTransport Λ γ) =
      (scFiberTransIso Λ R b₁ b₂ q).hom := by
  rw [← TauCeti.TopCat.fiberHomologyTransport_eq_singularHomologyMap_fiberTransport
    (serreFibrations_of_liftingFunction Λ) (ModuleCat.of R R) q Λ γ]
  exact fiberHomologyTransport_eq_scFiberTransIso Λ R b₁ b₂ q γ

theorem scFiberTransIso_trans (b₁ b₂ b₃ : B) (q : ℕ) :
    (scFiberTransIso Λ R b₁ b₂ q).hom ≫ (scFiberTransIso Λ R b₂ b₃ q).hom =
      (scFiberTransIso Λ R b₁ b₃ q).hom := by
  let γ₁ : Path b₁ b₂ := (PathConnectedSpace.joined b₁ b₂).somePath
  let γ₂ : Path b₂ b₃ := (PathConnectedSpace.joined b₂ b₃).somePath
  rw [← fiberHomologyTransport_eq_scFiberTransIso Λ R b₁ b₂ q γ₁,
    ← fiberHomologyTransport_eq_scFiberTransIso Λ R b₂ b₃ q γ₂,
    ← TauCeti.TopCat.fiberHomologyTransport_trans,
    fiberHomologyTransport_eq_scFiberTransIso Λ R b₁ b₃ q (γ₁.trans γ₂)]

theorem scFiberTransIso_self (b : B) (q : ℕ) :
    (scFiberTransIso Λ R b b q).hom = 𝟙 _ := by
  rw [← fiberHomologyTransport_eq_scFiberTransIso Λ R b b q (Path.refl b),
    TauCeti.TopCat.fiberHomologyTransport_refl]

end SimplyConnectedTransport

section SimplyConnectedProbe

variable {E B : TopCat.{u}} {p : E ⟶ B} [T2Space B] [CWComplex (univ : Set B)]
  [SimplyConnectedSpace B] (Λ : TauCeti.LiftingFunction p.hom) (R : Type u) [CommRing R]

omit [T2Space B] [SimplyConnectedSpace B] in
theorem isIso_singularHomologyMap_cellTriv (k q : ℕ) (j : cell (univ : Set B) k) :
    IsIso (TopPair.singularHomologyMap (cellTriv Λ k j) (ModuleCat.of R R) (k + q)) := by
  have hp := serreFibrations_of_liftingFunction Λ
  have hp1 : TauCeti.TopCat.serreFibrations
      (CartesianMonoidalCategory.fst (diskTop.{u} k) (p.fiber (map k j 0))) :=
    TauCeti.TopCat.mem_serreFibrations_fst
  have hp2 : TauCeti.TopCat.serreFibrations
      (TopCat.pullbackFst (TauCeti.TopCat.cellULiftMap (univ : Set B) k j) p) :=
    TauCeti.TopCat.mem_serreFibrations_pullbackFst hp _
  have hf : TopPair.Hom.fst (cellTriv Λ k j) ≫
      TopCat.pullbackFst (TauCeti.TopCat.cellULiftMap (univ : Set B) k j) p =
      CartesianMonoidalCategory.fst (diskTop.{u} k) (p.fiber (map k j 0)) :=
    ConcreteCategory.hom_ext _ _ fun z ↦ cellTriv_fst_apply_fst Λ k j z
  have hgMem : ∀ z : TopCat.of
      (CartesianMonoidalCategory.fst (diskTop.{u} k) (p.fiber (map k j 0)) ⁻¹'
        {x | (x : ULiftRn.{u} k) = 0}),
      TopPair.Hom.fst (cellTriv Λ k j) z.1 ∈
        TopCat.pullbackFst (TauCeti.TopCat.cellULiftMap (univ : Set B) k j) p ⁻¹'
          {x | (x : ULiftRn.{u} k) = 0} := fun z ↦ by
    change ((TopPair.Hom.fst (cellTriv Λ k j) z.1).1.1 : ULiftRn.{u} k) = 0
    rw [cellTriv_fst_apply_fst Λ k j z.1]
    exact z.2
  have hsub_g : Continuous (fun z : TopCat.of
      (CartesianMonoidalCategory.fst (diskTop.{u} k) (p.fiber (map k j 0)) ⁻¹'
        {x | (x : ULiftRn.{u} k) = 0}) ↦
      (z.1 : (diskTop.{u} k ⊗ p.fiber (map k j 0) : TopCat.{u}))) := continuous_subtype_val
  let g : TopCat.of (CartesianMonoidalCategory.fst (diskTop.{u} k) (p.fiber (map k j 0)) ⁻¹'
        {x | (x : ULiftRn.{u} k) = 0}) ⟶
      TopCat.of (TopCat.pullbackFst (TauCeti.TopCat.cellULiftMap (univ : Set B) k j) p ⁻¹'
        {x | (x : ULiftRn.{u} k) = 0}) :=
    TopCat.ofHom
      ⟨fun z ↦ ⟨TopPair.Hom.fst (cellTriv Λ k j) z.1, hgMem z⟩,
        ((TopPair.Hom.fst (cellTriv Λ k j)).hom.continuous.comp hsub_g).subtype_mk hgMem⟩
  have hnat := TauCeti.TopCat.singularHomologyPreimageSphereIso_hom_naturality
    (ModuleCat.of R R) hp1 hp2 hf g (fun _ ↦ rfl) q (k + q)
    (by rw [finrank_uliftRn, add_comm])
  let eL : p.fiber (map k j 0) ≃ₜ
      TopCat.of (CartesianMonoidalCategory.fst (diskTop.{u} k) (p.fiber (map k j 0)) ⁻¹'
        {x | (x : ULiftRn.{u} k) = 0}) :=
    { toFun := fun e ↦ ⟨(⟨0, mem_closedBall_self zero_le_one⟩, e), rfl⟩
      invFun := fun z ↦ z.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext (Prod.ext (Subtype.ext z.2.symm) rfl)
      continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_snd.comp continuous_subtype_val }
  let eR : TopCat.of (TopCat.pullbackFst (TauCeti.TopCat.cellULiftMap (univ : Set B) k j) p ⁻¹'
        {x | (x : ULiftRn.{u} k) = 0}) ≅ p.fiber (map k j 0) :=
    TopCat.isoOfHomeo (X := TopCat.of (TopCat.pullbackFst
        (TauCeti.TopCat.cellULiftMap (univ : Set B) k j) p ⁻¹' {x | (x : ULiftRn.{u} k) = 0}))
      (Y := p.fiber (map k j 0))
      (TauCeti.TopCat.cellDiskPullbackFiberHomeomorph p (univ : Set B) k j)
  have hg_conj : (TopCat.isoOfHomeo eL).hom ≫ g ≫ eR.hom =
      TauCeti.fiberTransport Λ (cellRadialPath k j ⟨0, mem_closedBall_self zero_le_one⟩) := by
    ext e
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, TopCat.isoOfHomeo_hom]
    exact (TauCeti.TopCat.coe_cellDiskPullbackFiberHomeomorph_apply k j
      (g ((TopCat.ofHom eL) e))).trans
      ((cellTriv_fst_apply_snd Λ k j ⟨0, mem_closedBall_self zero_le_one⟩ e).trans
        (congrArg Subtype.val
          (congrArg (fun φ : C(_, _) ↦ φ e)
            (TauCeti.fiberTransport_hom Λ
              (cellRadialPath k j ⟨0, mem_closedBall_self zero_le_one⟩)))).symm)
  have hiso_tr : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
      (TauCeti.fiberTransport Λ (cellRadialPath k j ⟨0, mem_closedBall_self zero_le_one⟩))) := by
    rw [← TauCeti.TopCat.fiberHomologyTransport_eq_singularHomologyMap_fiberTransport
      hp (ModuleCat.of R R) q Λ]
    have hrefl : cellRadialPath k j ⟨0, mem_closedBall_self zero_le_one⟩ =
        Path.refl (map k j 0) := by
      ext t
      change TauCeti.TopCat.cellULiftMap (univ : Set B) k j _ = map k j 0
      rw [TauCeti.TopCat.cellULiftMap_apply]
      change map k j ((t : ℝ) • (0 : Fin k → ℝ)) = map k j 0
      rw [smul_zero]
    rw [hrefl, TauCeti.TopCat.fiberHomologyTransport_refl]
    infer_instance
  have hiso_g : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).map g) := by
    have hcomp := congrArg (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).map) hg_conj
    rw [Functor.map_comp, Functor.map_comp] at hcomp
    have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (TopCat.isoOfHomeo eL).hom ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map g ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map eR.hom) := by
      rw [hcomp]
      exact hiso_tr
    have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map g ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map eR.hom) :=
      IsIso.of_isIso_comp_left
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
          (TopCat.isoOfHomeo eL).hom) _
    exact IsIso.of_isIso_comp_right _
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map eR.hom)
  have h1 : TopPair.singularHomologyMap (cellTriv Λ k j) (ModuleCat.of R R) (k + q) =
      (TauCeti.TopCat.singularHomologyPreimageSphereIso (ModuleCat.of R R) hp1 q (k + q)
        (by rw [finrank_uliftRn, add_comm])).hom ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map g ≫
      (TauCeti.TopCat.singularHomologyPreimageSphereIso (ModuleCat.of R R) hp2 q (k + q)
        (by rw [finrank_uliftRn, add_comm])).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    refine (congrArg
      (fun φ ↦ TopPair.singularHomologyMap φ (ModuleCat.of R R) (k + q) ≫ _) ?_).trans hnat
    exact TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
  rw [h1]
  infer_instance

/-- The `k`-cell summand morphism `H_q(p⁻¹(χ_j(0)); R) ⟶ H_{k+q}(E_k, E_{k-1}; R)`. -/
def cellSummand (k q : ℕ) (j : cell (univ : Set B) k) :
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (map k j 0)) ⟶
      (TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k).singularHomology
        (ModuleCat.of R R) (k + q) :=
  (thetaDisk R k q (p.fiber (map k j 0))).hom ≫
    TopPair.singularHomologyMap (cellTriv Λ k j) (ModuleCat.of R R) (k + q) ≫
    TopPair.singularHomologyMap (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k j)
      (ModuleCat.of R R) (k + q)

omit [SimplyConnectedSpace B] in
theorem cellSummand_def (k q : ℕ) (j : cell (univ : Set B) k) :
    cellSummand Λ R k q j =
      (thetaDisk R k q (p.fiber (map k j 0))).hom ≫
        TopPair.singularHomologyMap (cellTriv Λ k j) (ModuleCat.of R R) (k + q) ≫
        TopPair.singularHomologyMap (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k j)
          (ModuleCat.of R R) (k + q) := (rfl)

/-- Coproduct isomorphism `∐_{j : cell k} H_q(p⁻¹(b₀); R) ≅ H_{k+q}(E_k, E_{k-1}; R)` built from
`cellSummand` and canonical simply-connected fibre transport. -/
def preimageSkeletonIsoCoprod (b₀ : B) (k q : ℕ) :
    (∐ fun _ : cell (univ : Set B) k ↦
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₀)) ≅
      (TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k).singularHomology
        (ModuleCat.of R R) (k + q) :=
  let hp := serreFibrations_of_liftingFunction Λ
  let hc := TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair
    (univ : Set B) hp R k (k + q)
  let eCell (j : cell (univ : Set B) k) :
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₀) ≅
        (TauCeti.TopCat.cellDiskPullbackPair p (univ : Set B) k j).singularHomology
          (ModuleCat.of R R) (k + q) :=
    have := isIso_singularHomologyMap_cellTriv Λ R k q j
    scFiberTransIso Λ R b₀ (map k j 0) q ≪≫
      thetaDisk R k q (p.fiber (map k j 0)) ≪≫
      asIso (TopPair.singularHomologyMap (cellTriv Λ k j) (ModuleCat.of R R) (k + q))
  (Limits.Sigma.mapIso eCell) ≪≫
    (colimit.isoColimitCocone ⟨_, hc⟩)

@[reassoc (attr := simp)]
theorem iota_preimageSkeletonIsoCoprod_hom (b₀ : B) (k q : ℕ) (j : cell (univ : Set B) k) :
    Sigma.ι (fun _ : cell (univ : Set B) k ↦
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₀)) j ≫
        (preimageSkeletonIsoCoprod Λ R b₀ k q).hom =
      (scFiberTransIso Λ R b₀ (map k j 0) q).hom ≫ cellSummand Λ R k q j := by
  dsimp only [preimageSkeletonIsoCoprod]
  rw [Iso.trans_hom, Sigma.ι_mapIso_hom_assoc, colimit.isoColimitCocone_ι_hom]
  simp only [Iso.trans_hom, asIso_hom, Cofan.mk_ι_app, Category.assoc, cellSummand]

/-- Local coordinate probe
`H_{k+q}(E_k, E_{k-1}; R) ⟶ H_{k+q}(ballTop k × F_i, punctSub k × F_i; R)` at open `k`-cell `i`. -/
def probe (k q : ℕ) (i : cell (univ : Set B) k) :
    (TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k).singularHomology
        (ModuleCat.of R R) (k + q) ⟶
      (TopPair.ofSubset
        (CartesianMonoidalCategory.fst (ballTop.{u} k)
          (p.fiber (map k i 0)) ⁻¹' punctSub.{u} k)).singularHomology
          (ModuleCat.of R R) (k + q) :=
  have := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (ModuleCat.of R R)
    (isOpen_openCellPreimageSet p k i) (isClosed_fiberPreimageSet p k i)
    (fiberPreimageSet_subset_openCellPreimageSet p k i) (k + q)
  TopPair.singularHomologyMap (skelPairToComplFiber (p := p) k i) (ModuleCat.of R R) (k + q) ≫
    inv (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := skelPreimageObj p k)
        (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
      (ModuleCat.of R R) (k + q)) ≫
    TopPair.singularHomologyMap (openCellTriv Λ k i) (ModuleCat.of R R) (k + q)

omit [SimplyConnectedSpace B] in
theorem probe_def (k q : ℕ) (i : cell (univ : Set B) k) :
    have := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (ModuleCat.of R R)
      (isOpen_openCellPreimageSet p k i) (isClosed_fiberPreimageSet p k i)
      (fiberPreimageSet_subset_openCellPreimageSet p k i) (k + q)
    probe Λ R k q i =
      TopPair.singularHomologyMap (skelPairToComplFiber (p := p) k i) (ModuleCat.of R R) (k + q) ≫
        inv (TopPair.singularHomologyMap
          (TopPair.excisionMap (X := skelPreimageObj p k)
            (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
          (ModuleCat.of R R) (k + q)) ≫
        TopPair.singularHomologyMap (openCellTriv Λ k i) (ModuleCat.of R R) (k + q) := (rfl)

omit [SimplyConnectedSpace B] in
/-- **Off-diagonal vanishing of the local probe.** For `l ≠ i`, `cellSummand l ≫ probe i = 0`. -/
theorem cellSummand_comp_probe_of_ne (k q : ℕ) {l i : cell (univ : Set B) k} (hli : l ≠ i) :
    cellSummand Λ R k q l ≫ probe Λ R k q i = 0 := by
  dsimp only [cellSummand, probe]
  simp only [Category.assoc]
  have hzero : TopPair.singularHomologyMap
      (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k l ≫
        skelPairToComplFiber (p := p) k i) (ModuleCat.of R R) (k + q) = 0 := by
    have hmiss : ∀ z : (TauCeti.TopCat.cellDiskPullbackPair p (univ : Set B) k l).fst,
        p (TopPair.Hom.fst (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k l) z).1 ≠
          map k i 0 := by
      intro z hz
      have hmemL : map k i 0 ∈ closedCell (C := (univ : Set B)) k l := by
        have hpc : p (TopPair.Hom.fst
            (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k l) z).1 = p z.1.2 :=
          congrArg p (TauCeti.TopCat.coe_cellDiskPullbackPairMap_fst_apply
            (p := p) (C := (univ : Set B)) k l z)
        rw [← hz, hpc, ← z.2, TauCeti.TopCat.cellULiftMap_apply]
        exact ⟨z.1.1.1.down, mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 z.1.1.2), rfl⟩
      exact (TauCeti.disjoint_closedCell_openCell_of_ne k le_rfl
        (fun h ↦ hli (eq_of_heq (Sigma.mk.inj_iff.1 h).2))).notMem_of_mem_left hmemL
        (map_zero_mem_openCell k i)
    exact TopPair.singularHomologyMap_eq_zero_of_fac
      (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k l ≫
        skelPairToComplFiber (p := p) k i) (ModuleCat.of R R)
      (TopCat.ofHom
        ⟨fun z ↦ ⟨TopPair.Hom.fst (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k l) z,
            hmiss z⟩,
          (TopPair.Hom.fst
            (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k l)).hom.continuous.subtype_mk
            _⟩)
      rfl (k + q)
  have hcomp0 :
      TopPair.singularHomologyMap (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k l)
          (ModuleCat.of R R) (k + q) ≫
        TopPair.singularHomologyMap (skelPairToComplFiber (p := p) k i)
          (ModuleCat.of R R) (k + q) = 0 := by
    rw [← TopPair.singularHomologyMap_comp, hzero]
  rw [reassoc_of% hcomp0, zero_comp, comp_zero, comp_zero]

omit [SimplyConnectedSpace B] in
/-- **Diagonal normalization of the local probe.** On cell `i`,
`cellSummand i ≫ probe i = thetaBall i`. -/
theorem cellSummand_comp_probe_self (k q : ℕ) (i : cell (univ : Set B) k) :
    cellSummand Λ R k q i ≫ probe Λ R k q i = (thetaBall R k q (p.fiber (map k i 0))).hom := by
  let F_i := p.fiber (map k i 0)
  have hExcIso := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
    (ModuleCat.of R R) (isOpen_openCellPreimageSet p k i) (isClosed_fiberPreimageSet p k i)
    (fiberPreimageSet_subset_openCellPreimageSet p k i) (k + q)
  have := isIso_singularHomologyMap_ballToDiskPair_prod R k F_i (ModuleCat.of R R) (k + q)
  let fDisk : diskTop.{u} k ⊗ F_i ⟶ skelPreimageObj p k :=
    TopPair.Hom.fst (cellTriv Λ k i) ≫
      TopPair.Hom.fst (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k i)
  have hpe_cell : ∀ z : (diskTop.{u} k ⊗ F_i : TopCat.{u}),
      p (fDisk z).1 = map k i (z.1 : ULiftRn.{u} k).down := by
    intro z
    have hpc : p (fDisk z).1 = p (TopPair.Hom.fst (cellTriv Λ k i) z).1.2 :=
      congrArg p (TauCeti.TopCat.coe_cellDiskPullbackPairMap_fst_apply
        (p := p) (C := (univ : Set B)) k i (TopPair.Hom.fst (cellTriv Λ k i) z))
    rw [hpc]
    have hpb := (TopPair.Hom.fst (cellTriv Λ k i) z).2
    have hfst := cellTriv_fst_apply_fst Λ k i z
    calc p (TopPair.Hom.fst (cellTriv Λ k i) z).1.2
        = TauCeti.TopCat.cellULiftMap (univ : Set B) k i (TopPair.Hom.fst (cellTriv Λ k i) z).1.1 :=
          hpb.symm
      _ = TauCeti.TopCat.cellULiftMap (univ : Set B) k i z.1 := by rw [hfst]
      _ = map k i (z.1 : ULiftRn.{u} k).down :=
          TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k i z.1
  have hMapsDisk : Set.MapsTo fDisk
      (CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' diskPunctSub.{u} k)
      (fiberPreimageSet p k i)ᶜ := by
    intro z hz h0
    have hpe : p (fDisk z).1 = map k i (z.1 : ULiftRn.{u} k).down := hpe_cell z
    have hEq : map k i (z.1 : ULiftRn.{u} k).down = map k i 0 := hpe.symm.trans h0
    have hball : (z.1 : ULiftRn.{u} k).down ∈ closedBall (0 : Fin k → ℝ) 1 :=
      mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 z.1.2)
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hball) with hlt | heq1
    · have hv : (⟨(z.1 : ULiftRn.{u} k).down, mem_ball_zero_iff.2 hlt⟩ :
          ball (0 : Fin k → ℝ) 1) = ⟨0, mem_ball_self one_pos⟩ :=
        (TauCeti.openCellHomeomorph k i).injective
          (Subtype.ext (by
            rw [TauCeti.openCellHomeomorph_apply, TauCeti.openCellHomeomorph_apply]
            exact hEq))
      exact hz (ULift.ext (congrArg Subtype.val hv))
    · have hbd : map k i (z.1 : ULiftRn.{u} k).down ∈
          (skeletonLT (univ : Set B) (k : ℕ∞) : Set B) :=
        cellFrontier_subset_skeletonLT k i ⟨(z.1 : ULiftRn.{u} k).down,
          mem_sphere_zero_iff_norm.2 heq1, rfl⟩
      rw [hEq] at hbd
      exact TauCeti.notMem_skeletonLT_of_mem_openCell k (map_zero_mem_openCell k i) hbd
  let gDisk : TopPair.ofSubset (CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹'
        diskPunctSub.{u} k) ⟶ TopPair.ofSubset (fiberPreimageSet p k i)ᶜ :=
    TopPair.ofSubsetMap fDisk hMapsDisk
  have hgDisk_eq : TopPair.Hom.fst gDisk = fDisk := TopPair.ofSubsetMap_fst fDisk hMapsDisk
  have hfacDisk : cellTriv Λ k i ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k i ≫
      skelPairToComplFiber (p := p) k i =
      TopPair.ofSubsetMap (𝟙 (diskTop.{u} k ⊗ F_i))
        (fun _ hx ↦ sphereSub_subset_diskPunctSub k hx) ≫ gDisk := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hL : TopPair.Hom.fst
        (cellTriv Λ k i ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k i ≫
          skelPairToComplFiber (p := p) k i) = fDisk := by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
      change TopPair.Hom.fst (cellTriv Λ k i) ≫
        TopPair.Hom.fst (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k i) ≫ 𝟙 _ = fDisk
      rw [Category.comp_id]
      rfl
    have hR : TopPair.Hom.fst
        (TopPair.ofSubsetMap
          (B := CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' sphereSub.{u} k)
          (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' diskPunctSub.{u} k)
          (𝟙 (diskTop.{u} k ⊗ F_i)) (fun _ hx ↦ sphereSub_subset_diskPunctSub k hx) ≫ gDisk) =
        fDisk := by
      rw [TopPair.Hom.fst_comp]
      have h1 : TopPair.Hom.fst
          (TopPair.ofSubsetMap
            (B := CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' sphereSub.{u} k)
            (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' diskPunctSub.{u} k)
            (𝟙 (diskTop.{u} k ⊗ F_i)) (fun _ hx ↦ sphereSub_subset_diskPunctSub k hx)) =
          𝟙 (diskTop.{u} k ⊗ F_i) :=
        TopPair.ofSubsetMap_fst _ _
      exact (congrArg₂ CategoryStruct.comp h1 hgDisk_eq).trans (Category.id_comp fDisk)
    exact hL.trans hR.symm
  have hOpenBall : ∀ z : (ballTop.{u} k ⊗ F_i : TopCat.{u}),
      fDisk ((ballToDiskIncl.{u} k ▷ F_i) z) ∈ openCellPreimageSet p k i := fun z ↦ by
    change p (fDisk ((ballToDiskIncl.{u} k ▷ F_i) z)).1 ∈ openCell (C := (univ : Set B)) k i
    rw [hpe_cell]
    have hcoeB : (((ballToDiskIncl.{u} k ▷ F_i) z).1 : ULiftRn.{u} k).down =
        (z.1 : ULiftRn.{u} k).down := by
      change ((ballToDiskIncl.{u} k z.1 : ULiftRn.{u} k).down : Fin k → ℝ) = _
      rw [coe_ballToDiskIncl_apply]
    rw [hcoeB]
    have hv : (z.1 : ULiftRn.{u} k).down ∈ ball (0 : Fin k → ℝ) 1 :=
      mem_ball_zero_iff.2 (mem_ball_zero_iff.1 z.1.2)
    have hm := (TauCeti.openCellHomeomorph k i ⟨(z.1 : ULiftRn.{u} k).down, hv⟩).2
    rwa [TauCeti.openCellHomeomorph_apply] at hm
  let fBall : ballTop.{u} k ⊗ F_i ⟶ TopCat.of (openCellPreimageSet p k i) :=
    TopCat.ofHom
      ⟨fun z ↦ ⟨fDisk ((ballToDiskIncl.{u} k ▷ F_i) z), hOpenBall z⟩,
        (fDisk.hom.continuous.comp (ballToDiskIncl.{u} k ▷ F_i).hom.continuous).subtype_mk
          hOpenBall⟩
  have hMapsBall : Set.MapsTo fBall
      (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ⁻¹' punctSub.{u} k)
      (Subtype.val ⁻¹' (fiberPreimageSet p k i)ᶜ) := fun z hz ↦
    hMapsDisk (x := (ballToDiskIncl.{u} k ▷ F_i) z) (by
      change ((ballToDiskIncl.{u} k z.1 : ULiftRn.{u} k) ≠ 0)
      rw [coe_ballToDiskIncl_apply]
      exact hz)
  let gBall : TopPair.ofSubset (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ⁻¹'
        punctSub.{u} k) ⟶
      TopPair.ofSubset (X := TopCat.of (openCellPreimageSet p k i))
        (Subtype.val ⁻¹' (fiberPreimageSet p k i)ᶜ) :=
    TopPair.ofSubsetMap fBall hMapsBall
  have hgBall_eq : TopPair.Hom.fst gBall = fBall := TopPair.ofSubsetMap_fst fBall hMapsBall
  have hfacBall : TopPair.ofSubsetMap
        (B := CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ⁻¹' punctSub.{u} k)
        (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' diskPunctSub.{u} k)
        (ballToDiskIncl.{u} k ▷ F_i) (mapsTo_ballToDiskIncl_whiskerRight k F_i) ≫ gDisk =
      gBall ≫ TopPair.excisionMap (X := skelPreimageObj p k)
        (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hL : TopPair.Hom.fst
        (TopPair.ofSubsetMap
          (B := CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ⁻¹' punctSub.{u} k)
          (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' diskPunctSub.{u} k)
          (ballToDiskIncl.{u} k ▷ F_i) (mapsTo_ballToDiskIncl_whiskerRight k F_i) ≫ gDisk) =
        (ballToDiskIncl.{u} k ▷ F_i) ≫ fDisk := by
      rw [TopPair.Hom.fst_comp]
      exact congrArg₂ CategoryStruct.comp (TopPair.ofSubsetMap_fst _ _) hgDisk_eq
    have hR : TopPair.Hom.fst
        (gBall ≫ TopPair.excisionMap (X := skelPreimageObj p k)
          (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ) =
        (ballToDiskIncl.{u} k ▷ F_i) ≫ fDisk := by
      rw [TopPair.Hom.fst_comp]
      have hfst_exc : TopPair.Hom.fst (TopPair.excisionMap (X := skelPreimageObj p k)
          (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ) =
          TopCat.ofHom (ContinuousMap.subtypeVal _) :=
        ConcreteCategory.hom_ext _ _ fun x ↦ TopPair.excisionMap_fst_apply _ _ x
      have heq : fBall ≫ TopPair.Hom.fst (TopPair.excisionMap (X := skelPreimageObj p k)
          (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ) =
          (ballToDiskIncl.{u} k ▷ F_i) ≫ fDisk := by
        rw [hfst_exc]
        exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      exact (congrArg (· ≫ _) hgBall_eq).trans heq
    exact hL.trans hR.symm
  let τ : ballTop.{u} k ⊗ F_i ⟶ F_i :=
    TopPair.Hom.fst (gBall ≫ openCellTriv Λ k i) ≫ CartesianMonoidalCategory.snd (ballTop.{u} k) F_i
  let hMapsSkew : Set.MapsTo
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ≫ 𝟙 (ballTop.{u} k)) τ)
      (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ⁻¹' punctSub.{u} k)
      (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ⁻¹' punctSub.{u} k) :=
    fun _ hz ↦ hz
  have hcomp_eq : gBall ≫ openCellTriv Λ k i =
      TopPair.ofSubsetMap
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ≫
          𝟙 (ballTop.{u} k)) τ)
        hMapsSkew := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hR := TopPair.ofSubsetMap_fst
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ≫
        𝟙 (ballTop.{u} k)) τ) hMapsSkew
    refine (?_ : TopPair.Hom.fst (gBall ≫ openCellTriv Λ k i) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ≫
        𝟙 (ballTop.{u} k)) τ).trans hR.symm
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    apply Prod.ext
    · rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      have hgb : TopPair.Hom.fst gBall z = fBall z :=
        congrArg (fun φ : ballTop.{u} k ⊗ F_i ⟶ TopCat.of (openCellPreimageSet p k i) ↦ φ z)
          hgBall_eq
      rw [hgb, (openCellTriv_fst_apply Λ k i (fBall z)).1]
      have hpe : p (fBall z).1.1 = map k i (z.1 : ULiftRn.{u} k).down := by
        change p (fDisk ((ballToDiskIncl.{u} k ▷ F_i) z)).1 = _
        rw [hpe_cell]
        change map k i (ballToDiskIncl.{u} k z.1 : ULiftRn.{u} k).down = _
        rw [coe_ballToDiskIncl_apply]
      have hsub : (⟨⟨p (fBall z).1.1, (fBall z).1.2⟩, (fBall z).2⟩ :
            (Subtype.val ⁻¹' openCell (C := (univ : Set B)) k i :
              Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))) =
          (openCellBallHomeo.{u} k i).symm z.1 :=
        Subtype.ext <| Subtype.ext (hpe.trans (coe_openCellBallHomeo_symm_apply k i z.1).symm)
      rw [hsub, Homeomorph.apply_symm_apply]
      rfl
    · rfl
  have hT : ∀ v : ballTop.{u} k,
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (CartesianMonoidalCategory.lift
          (TopCat.ofHom (ContinuousMap.const F_i v)) (𝟙 F_i) ≫ τ) = 𝟙 _ := by
    intro v
    let vDisk : diskTop.{u} k := ⟨v.1, ball_subset_closedBall v.2⟩
    have hvDisk : ballToDiskIncl.{u} k v = vDisk := Subtype.ext (coe_ballToDiskIncl_apply k v)
    let γ₁ := cellRadialPath k i vDisk
    let γ₂ := openCellRadialBackPath k i v
    have hslice : CartesianMonoidalCategory.lift
        (TopCat.ofHom (ContinuousMap.const F_i v)) (𝟙 F_i) ≫ τ =
        TauCeti.fiberTransport Λ γ₁ ≫ TauCeti.fiberTransport Λ γ₂ := by
      ext e
      have hgb : TopPair.Hom.fst gBall (v, e) = fBall (v, e) :=
        congrArg (fun φ : ballTop.{u} k ⊗ F_i ⟶ TopCat.of (openCellPreimageSet p k i) ↦ φ (v, e))
          hgBall_eq
      have htr := (openCellTriv_fst_apply Λ k i (fBall (v, e))).2
      have hpe : p (fBall (v, e)).1.1 = map k i (v : ULiftRn.{u} k).down := by
        change p (fDisk ((ballToDiskIncl.{u} k ▷ F_i) (v, e))).1 = _
        rw [hpe_cell]
        change map k i (ballToDiskIncl.{u} k v : ULiftRn.{u} k).down = _
        rw [coe_ballToDiskIncl_apply]
      have hvEq : openCellBallHomeo.{u} k i
          ⟨⟨p (fBall (v, e)).1.1, (fBall (v, e)).1.2⟩, (fBall (v, e)).2⟩ = v := by
        have hsub : (⟨⟨p (fBall (v, e)).1.1, (fBall (v, e)).1.2⟩, (fBall (v, e)).2⟩ :
              (Subtype.val ⁻¹' openCell (C := (univ : Set B)) k i :
                Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))) =
            (openCellBallHomeo.{u} k i).symm v :=
          Subtype.ext <| Subtype.ext (hpe.trans (coe_openCellBallHomeo_symm_apply k i v).symm)
        rw [hsub, Homeomorph.apply_symm_apply]
      have hmid : (fBall (v, e)).1.1 = (Λ.transport γ₁ e).1 := by
        change (TopPair.Hom.fst (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k i)
          (TopPair.Hom.fst (cellTriv Λ k i) ((ballToDiskIncl.{u} k ▷ F_i) (v, e)))).1 = _
        have hcoe := TauCeti.TopCat.coe_cellDiskPullbackPairMap_fst_apply
          (p := p) (C := (univ : Set B)) k i
          (TopPair.Hom.fst (cellTriv Λ k i) ((ballToDiskIncl.{u} k ▷ F_i) (v, e)))
        refine hcoe.trans ?_
        have hpair : ((ballToDiskIncl.{u} k ▷ F_i) (v, e) : diskTop.{u} k ⊗ F_i) = (vDisk, e) :=
          Prod.ext hvDisk rfl
        rw [hpair]
        exact cellTriv_fst_apply_snd Λ k i vDisk e
      have hfT : ∀ {b₀ b₁ : B} (γ : Path b₀ b₁) (x : p.fiber b₀),
          TauCeti.fiberTransport Λ γ x = Λ.transport γ x := fun γ x ↦
        congrArg (fun φ : C(_, _) ↦ φ x) (TauCeti.fiberTransport_hom Λ γ)
      change ((TopPair.Hom.fst (openCellTriv Λ k i) (TopPair.Hom.fst gBall (v, e))).2 : E) = _
      rw [hgb, htr, ConcreteCategory.comp_apply, hfT, hfT, Λ.transport_apply_coe]
      exact congrFun (congrArg DFunLike.coe (Λ.lift_congr hmid (by rw [hvEq]) _ _)) 1
    have hγ2 : γ₂ = γ₁.symm := by
      ext t
      rfl
    rw [hslice, Functor.map_comp,
      ← TauCeti.TopCat.fiberHomologyTransport_eq_singularHomologyMap_fiberTransport
        (serreFibrations_of_liftingFunction Λ) (ModuleCat.of R R) q Λ γ₁,
      ← TauCeti.TopCat.fiberHomologyTransport_eq_singularHomologyMap_fiberTransport
        (serreFibrations_of_liftingFunction Λ) (ModuleCat.of R R) q Λ γ₂,
      ← TauCeti.TopCat.fiberHomologyTransport_trans, hγ2,
      TauCeti.TopCat.fiberHomologyTransport_congr (serreFibrations_of_liftingFunction Λ)
        (ModuleCat.of R R) q (Path.Homotopic.trans_symm γ₁),
      TauCeti.TopCat.fiberHomologyTransport_refl]
  have hskew := singularHomologyCrossRel_comp_skewMap_ball (R := R) (V := ULiftRn.{u} k)
    one_pos (𝟙 (ballTop.{u} k)) (fun _ hz ↦ hz) τ q (𝟙 _) hT
  have hskew' :
      (thetaBall R k q F_i).hom ≫
        TopPair.singularHomologyMap (gBall ≫ openCellTriv Λ k i) (ModuleCat.of R R) (k + q) =
      (thetaBall R k q F_i).hom := by
    rw [hcomp_eq]
    have hfr : Module.finrank ℝ (ULiftRn.{u} k) = k := finrank_uliftRn k
    have hsk := hskew
    revert hsk
    rw [hfr]
    intro hsk
    have hlam := coeffLamPair_hom_naturality R
      (TopPair.ofSubsetMap (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ≫ 𝟙 (ballTop.{u} k)) τ)
        hMapsSkew) (k + q)
    have hsk_assoc := congrArg (· ≫ (coeffLamPair R _ (k + q)).hom) hsk
    simp only [Category.assoc] at hsk_assoc
    rw [thetaBall_hom, Category.assoc, Category.assoc, Category.assoc, ← hlam, hsk_assoc]
    have hid : TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := punctSub.{u} k) (B' := punctSub.{u} k)
          (𝟙 (ballTop.{u} k)) (fun _ hz ↦ hz)) (ModuleCat.of R R) k = 𝟙 _ := by
      have : TopPair.ofSubsetMap (B := punctSub.{u} k) (B' := punctSub.{u} k)
          (𝟙 (ballTop.{u} k)) (fun _ hz ↦ hz) = 𝟙 _ :=
        TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _)
      rw [this, TopPair.singularHomologyMap_id]
    rw [hid, id_tensorHom_id, Category.id_comp]
  calc cellSummand Λ R k q i ≫ probe Λ R k q i
      = (thetaDisk R k q F_i).hom ≫
          TopPair.singularHomologyMap
            (cellTriv Λ k i ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k i ≫
              skelPairToComplFiber (p := p) k i) (ModuleCat.of R R) (k + q) ≫
          inv (TopPair.singularHomologyMap
            (TopPair.excisionMap (X := skelPreimageObj p k)
              (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
            (ModuleCat.of R R) (k + q)) ≫
          TopPair.singularHomologyMap (openCellTriv Λ k i) (ModuleCat.of R R) (k + q) := by
            simp only [cellSummand, probe, F_i, TopPair.singularHomologyMap_comp, Category.assoc]
    _ = ((thetaDisk R k q F_i).hom ≫
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap
              (B := CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' sphereSub.{u} k)
              (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' diskPunctSub.{u} k)
              (𝟙 (diskTop.{u} k ⊗ F_i)) fun _ hx ↦ sphereSub_subset_diskPunctSub k hx)
            (ModuleCat.of R R) (k + q)) ≫
          TopPair.singularHomologyMap gDisk (ModuleCat.of R R) (k + q) ≫
          inv (TopPair.singularHomologyMap
            (TopPair.excisionMap (X := skelPreimageObj p k)
              (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
            (ModuleCat.of R R) (k + q)) ≫
          TopPair.singularHomologyMap (openCellTriv Λ k i) (ModuleCat.of R R) (k + q) := by
            rw [hfacDisk, TopPair.singularHomologyMap_comp, Category.assoc, Category.assoc]
    _ = (thetaBall R k q F_i).hom ≫
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap
              (B := CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ⁻¹' punctSub.{u} k)
              (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) F_i ⁻¹' diskPunctSub.{u} k)
              (ballToDiskIncl.{u} k ▷ F_i) (mapsTo_ballToDiskIncl_whiskerRight k F_i) ≫ gDisk)
            (ModuleCat.of R R) (k + q) ≫
          inv (TopPair.singularHomologyMap
            (TopPair.excisionMap (X := skelPreimageObj p k)
              (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
            (ModuleCat.of R R) (k + q)) ≫
          TopPair.singularHomologyMap (openCellTriv Λ k i) (ModuleCat.of R R) (k + q) := by
            rw [thetaDisk_comp_sphereToPunct_eq_thetaBall_comp_ballToDisk,
              TopPair.singularHomologyMap_comp, Category.assoc, Category.assoc]
    _ = (thetaBall R k q F_i).hom ≫
          TopPair.singularHomologyMap (gBall ≫ openCellTriv Λ k i) (ModuleCat.of R R) (k + q) := by
            rw [hfacBall, TopPair.singularHomologyMap_comp, Category.assoc,
              IsIso.hom_inv_id_assoc, ← TopPair.singularHomologyMap_comp]
    _ = (thetaBall R k q F_i).hom := hskew'

end SimplyConnectedProbe

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
