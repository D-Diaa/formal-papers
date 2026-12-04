module

public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.Topology.CWComplex.Classical.Disk
public import TauCeti.Topology.CWComplex.Classical.Pushout

import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Cancelling `(2, 3)`-Cell Pairs

Given a topological space `W`, a loop `γ : ∂D² → W`, and a null-homotopy extension `g : D² → W`
satisfying `g ∘ ∂D² = γ`, attaching a `2`-cell along `γ` to form `W₁ = W ∪_γ D²` and then
attaching a `3`-cell along the northern/southern hemisphere map `ψ : ∂D³ → W₁` (sending the
northern hemisphere onto the attached `2`-cell and the southern hemisphere into `W` via `g`)
produces a space `W₂ = W₁ ∪_ψ D³` that strongly deformation retracts onto `W`.

This elementary cancelling `(2, 3)`-cell pair construction is the topological engine behind
Geoghegan's one-dimensional cell trading lemma (`PaperLib.Topology.CWComplex.OneReduction`).

## Main declarations

- `Topology.CWComplex.singleDiskSet`, `Topology.CWComplex.singleDiskAdj`,
  `Topology.CWComplex.singleDiskAdj_inl_bdry`: `PUnit`-indexed single-disk adjunction space and
  its boundary identification lemma.
- `Topology.CWComplex.cancellingPairMap`: northern/southern hemisphere attaching map
  `∂D³ → W ∪_γ D²`.
- `Topology.CWComplex.cancellingPairHomotopyEquiv`: strong deformation retraction equivalence
  `W ≃ₕ (W ∪_γ D²) ∪_ψ D³`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex
open scoped ContinuousMap Topology.Homotopy

universe u

namespace Topology.CWComplex

/-- Orthogonal projection from the `3`-disk to the `2`-disk: `(x, y, z) ↦ (x, y)`. -/
private def disk3Proj2 : C(TopCat.disk.{u} 3, TopCat.disk.{u} 2) where
  toFun v := ULift.up ⟨WithLp.toLp 2 ![v.down.1 0, v.down.1 1], by
    rw [mem_closedBall_zero_iff]
    have hv : ‖v.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.down.2
    have hsq : ‖WithLp.toLp 2 (![v.down.1 0, v.down.1 1] : Fin 2 → ℝ)‖ ^ 2 ≤ ‖v.down.1‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v.down.1 2)]
    nlinarith [norm_nonneg (WithLp.toLp 2 (![v.down.1 0, v.down.1 1] : Fin 2 → ℝ)),
      norm_nonneg v.down.1]⟩
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _)
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_uliftDown))
    · exact ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_uliftDown))

/-- Projection of the `2`-sphere `∂D³` onto the `2`-disk `D²`. -/
private def sphere2Proj2 : C(TopCat.diskBoundary.{u} 3, TopCat.disk.{u} 2) :=
  disk3Proj2.comp (TopCat.diskBoundaryInclusion.{u} 3).hom

private lemma norm_sq_disk3Proj2 (v : TopCat.disk.{u} 3) :
    ‖(disk3Proj2 v).down.1‖ ^ 2 = v.down.1 0 ^ 2 + v.down.1 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma norm_sq_sphere2 (s : TopCat.diskBoundary.{u} 3) :
    s.down.1 0 ^ 2 + s.down.1 1 ^ 2 + s.down.1 2 ^ 2 = 1 := by
  have h : ‖s.down.1‖ = 1 := mem_sphere_zero_iff_norm.1 s.down.2
  have hsq := EuclideanSpace.real_norm_sq_eq s.down.1
  rw [h, one_pow, Fin.sum_univ_three] at hsq
  linarith

private lemma sphere2Proj2_mem_boundary_of_z_eq_zero {s : TopCat.diskBoundary.{u} 3}
    (hz : s.down.1 2 = 0) :
    ∃ c : TopCat.diskBoundary.{u} 2, TopCat.diskBoundaryInclusion.{u} 2 c = sphere2Proj2 s := by
  rw [← mem_range, TauCeti.mem_range_diskBoundaryInclusion_iff]
  have hsq : ‖(sphere2Proj2 s).down.1‖ ^ 2 = 1 := by
    change ‖(disk3Proj2 (TopCat.diskBoundaryInclusion 3 s)).down.1‖ ^ 2 = 1
    rw [norm_sq_disk3Proj2]
    have hs := norm_sq_sphere2 s
    change s.down.1 0 ^ 2 + s.down.1 1 ^ 2 = 1
    nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq

/-- Vertical chord homotopy in `D³` lifting `(t, (x, y)) ∈ I × D²` to
`(x, y, (1 - 2t) √(1 - x² - y²)) ∈ D³`. -/
private def disk2LiftChord : C(unitInterval × TopCat.disk.{u} 2, TopCat.disk.{u} 3) where
  toFun p := ULift.up ⟨WithLp.toLp 2
    ![p.2.down.1 0, p.2.down.1 1, (1 - 2 * (p.1 : ℝ)) * √(1 - ‖p.2.down.1‖ ^ 2)], by
    rw [mem_closedBall_zero_iff]
    have hu : ‖p.2.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.down.2
    have h1 : 0 ≤ 1 - ‖p.2.down.1‖ ^ 2 := by nlinarith [norm_nonneg p.2.down.1]
    have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hsq_t : (1 - 2 * (p.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have hnorm2 : ‖WithLp.toLp 2 (![p.2.down.1 0, p.2.down.1 1,
        (1 - 2 * (p.1 : ℝ)) * √(1 - ‖p.2.down.1‖ ^ 2)] : Fin 3 → ℝ)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hu2 : p.2.down.1 0 ^ 2 + p.2.down.1 1 ^ 2 = ‖p.2.down.1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_pow, Real.sq_sqrt h1]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (![p.2.down.1 0, p.2.down.1 1,
      (1 - 2 * (p.1 : ℝ)) * √(1 - ‖p.2.down.1‖ ^ 2)] : Fin 3 → ℝ))]⟩
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _)
    refine continuous_pi fun i ↦ ?_
    have h2 : Continuous (fun p : unitInterval × TopCat.disk.{u} 2 ↦ p.2.down.1) :=
      continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp h2
    · exact (PiLp.continuous_apply 2 _ 1).comp h2
    · exact (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp
        continuous_fst))).mul (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_norm.comp h2).pow 2)))

/-- Vertical downward slide in `D³` sending `(t, (x, y, z))` to
`(x, y, (1 - t) z - t √(1 - x² - y²)) ∈ D³`. -/
private def disk3SlideDown : C(unitInterval × TopCat.disk.{u} 3, TopCat.disk.{u} 3) where
  toFun p := ULift.up ⟨WithLp.toLp 2
    ![p.2.down.1 0, p.2.down.1 1,
      (1 - (p.1 : ℝ)) * p.2.down.1 2 -
        (p.1 : ℝ) * √(1 - (p.2.down.1 0 ^ 2 + p.2.down.1 1 ^ 2))], by
    rw [mem_closedBall_zero_iff]
    have hv : ‖p.2.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.down.2
    have hv2 : p.2.down.1 0 ^ 2 + p.2.down.1 1 ^ 2 + p.2.down.1 2 ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.real_norm_sq_eq p.2.down.1
      rw [Fin.sum_univ_three] at hsq
      nlinarith [norm_nonneg p.2.down.1]
    set r := √(1 - (p.2.down.1 0 ^ 2 + p.2.down.1 1 ^ 2))
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = 1 - (p.2.down.1 0 ^ 2 + p.2.down.1 1 ^ 2) :=
      Real.sq_sqrt (by nlinarith [sq_nonneg (p.2.down.1 2)])
    have hz_le : p.2.down.1 2 ≤ r := by nlinarith
    have hneg_le : -r ≤ p.2.down.1 2 := by nlinarith
    have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    set z' := (1 - (p.1 : ℝ)) * p.2.down.1 2 - (p.1 : ℝ) * r
    have hz'_sq : z' ^ 2 ≤ r ^ 2 := by
      have h1 : -r ≤ z' := by nlinarith
      have h2 : z' ≤ r := by nlinarith
      nlinarith
    have hnorm2 : ‖WithLp.toLp 2 (![p.2.down.1 0, p.2.down.1 1, z'] : Fin 3 → ℝ)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (![p.2.down.1 0, p.2.down.1 1, z'] : Fin 3 → ℝ))]⟩
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _)
    refine continuous_pi fun i ↦ ?_
    have hv : Continuous (fun p : unitInterval × TopCat.disk.{u} 3 ↦ p.2.down.1) :=
      continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)
    have h0 : Continuous (fun p : unitInterval × TopCat.disk.{u} 3 ↦ p.2.down.1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp hv
    have h1 : Continuous (fun p : unitInterval × TopCat.disk.{u} 3 ↦ p.2.down.1 1) :=
      (PiLp.continuous_apply 2 _ 1).comp hv
    have h2 : Continuous (fun p : unitInterval × TopCat.disk.{u} 3 ↦ p.2.down.1 2) :=
      (PiLp.continuous_apply 2 _ 2).comp hv
    have ht : Continuous (fun p : unitInterval × TopCat.disk.{u} 3 ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    fin_cases i
    · exact h0
    · exact h1
    · exact ((continuous_const.sub ht).mul h2).sub
        (ht.mul (Real.continuous_sqrt.comp (continuous_const.sub ((h0.pow 2).add (h1.pow 2)))))

/-- Build a boundary sphere point `s : ∂D³` from a point `v : D³` of unit norm squared. -/
private def sphere2OfDisk3 (v : TopCat.disk.{u} 3) (hv : ‖v.down.1‖ ^ 2 = 1) :
    TopCat.diskBoundary.{u} 3 :=
  ULift.up ⟨v.down.1, mem_sphere_zero_iff_norm.2
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv)⟩

/-- A single `k`-disk viewed as a `PUnit`-indexed sigma of disks. -/
abbrev singleDiskSet (k : ℕ) : Set (Σ _ : PUnit.{u + 1}, TopCat.disk.{u} k) :=
  univ.sigma fun _ ↦ (univ : Set (TopCat.disk.{u} k))

/-- Attach a single `k`-disk to `Y` along `a : C(∂D^k, Y)` via `TauCeti.relCWAdjunctionSpace`. -/
abbrev singleDiskAdj {Y : Type u} [TopologicalSpace Y] (k : ℕ)
    (a : C(TopCat.diskBoundary.{u} k, Y)) : TopCat.{u} :=
  let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ k)
  TauCeti.relCWAdjunctionSpace (singleDiskSet.{u} k)
    (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ k) (fun _ ↦ a))

/-- Boundary identification in `singleDiskAdj k a`: pushing a boundary point `c : ∂D^k` through
`pushout.inl` agrees with pushing `a c` through `pushout.inr`. -/
lemma singleDiskAdj_inl_bdry {Y : Type u} [TopologicalSpace Y] (k : ℕ)
    (a : C(TopCat.diskBoundary.{u} k, Y)) (c : TopCat.diskBoundary.{u} k) :
    let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ k)
    pushout.inl (TauCeti.relCWBaseInclusion (singleDiskSet.{u} k))
      (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ k) (fun _ ↦ a)))
      ⟨⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} k c⟩, mk_mem_sigma (mem_univ _) (mem_univ _)⟩ =
    pushout.inr (TauCeti.relCWBaseInclusion (singleDiskSet.{u} k))
      (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ k) (fun _ ↦ a)))
      (a c) := by
  let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ k)
  have hcond := ConcreteCategory.congr_hom (pushout.condition
    (f := TauCeti.relCWBaseInclusion (singleDiskSet.{u} k))
    (g := TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ k)
      (fun _ ↦ a))))
    ((TauCeti.sigmaDiskBoundaryHomeomorph (fun _ : PUnit.{u + 1} ↦ k)).symm ⟨PUnit.unit, c⟩)
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    TauCeti.sigmaDiskAttachingMap_apply] at hcond
  have hsub : (⟨⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} k c⟩,
      mk_mem_sigma (mem_univ _) (mem_univ _)⟩ : singleDiskSet.{u} k) =
      TauCeti.relCWBaseInclusion (singleDiskSet.{u} k)
        ((TauCeti.sigmaDiskBoundaryHomeomorph (fun _ : PUnit.{u + 1} ↦ k)).symm
          ⟨PUnit.unit, c⟩) := by
    apply Subtype.ext
    exact (TauCeti.coe_sigmaDiskBoundaryHomeomorph_symm_apply
      (fun _ : PUnit.{u + 1} ↦ k) ⟨PUnit.unit, c⟩).symm
  exact (congrArg (pushout.inl (TauCeti.relCWBaseInclusion (singleDiskSet.{u} k)) _) hsub).trans
    hcond

/-- The northern/southern hemisphere attaching map `ψ : ∂D³ → W ∪_γ D²`, sending the northern
hemisphere `z ≥ 0` onto the attached `2`-cell and the southern hemisphere `z ≤ 0` into `W` via
`g : D² → W`. -/
def cancellingPairMap {W : Type u} [TopologicalSpace W]
    {γ : C(TopCat.diskBoundary.{u} 2, W)} (g : C(TopCat.disk.{u} 2, W))
    (hg : ∀ c, g (TopCat.diskBoundaryInclusion.{u} 2 c) = γ c) :
    C(TopCat.diskBoundary.{u} 3, singleDiskAdj 2 γ) := by
  let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 2)
  let inl₂ := pushout.inl (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2))
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ)))
  let inr₂ := pushout.inr (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2))
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ)))
  let fN : TopCat.diskBoundary.{u} 3 → singleDiskAdj 2 γ :=
    fun s ↦ inl₂ ⟨⟨PUnit.unit, sphere2Proj2 s⟩, mk_mem_sigma (mem_univ _) (mem_univ _)⟩
  let fS : TopCat.diskBoundary.{u} 3 → singleDiskAdj 2 γ :=
    fun s ↦ inr₂ (g (sphere2Proj2 s))
  have hfN_cont : Continuous fN :=
    inl₂.hom.continuous.comp ((continuous_sigmaMk (i := PUnit.unit).comp
      sphere2Proj2.continuous).subtype_mk _)
  have hfS_cont : Continuous fS :=
    inr₂.hom.continuous.comp (g.continuous.comp sphere2Proj2.continuous)
  have hagree : ∀ s : TopCat.diskBoundary.{u} 3, s.down.1 2 = 0 → fN s = fS s := by
    intro s hs0
    obtain ⟨c, hc⟩ := sphere2Proj2_mem_boundary_of_z_eq_zero hs0
    change inl₂ ⟨⟨PUnit.unit, sphere2Proj2 s⟩, _⟩ = inr₂ (g (sphere2Proj2 s))
    rw [← hc, hg c]
    exact singleDiskAdj_inl_bdry 2 γ c
  classical
  let f : TopCat.diskBoundary.{u} 3 → singleDiskAdj 2 γ :=
    fun s ↦ if 0 ≤ s.down.1 2 then fN s else fS s
  have hf_cont : Continuous f := by
    have hz_cont : Continuous (fun s : TopCat.diskBoundary.{u} 3 ↦ s.down.1 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
        (continuous_subtype_val.comp continuous_uliftDown)
    have hN_closed : IsClosed {s : TopCat.diskBoundary.{u} 3 | 0 ≤ s.down.1 2} :=
      isClosed_le continuous_const hz_cont
    have hS_closed : IsClosed {s : TopCat.diskBoundary.{u} 3 | s.down.1 2 ≤ 0} :=
      isClosed_le hz_cont continuous_const
    have hcov : {s : TopCat.diskBoundary.{u} 3 | 0 ≤ s.down.1 2} ∪
        {s : TopCat.diskBoundary.{u} 3 | s.down.1 2 ≤ 0} = univ := by
      ext s
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      exact le_total 0 (s.down.1 2)
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hN_closed hS_closed
    · exact hfN_cont.continuousOn.congr fun s hs ↦ ite_eq_left hs
    · exact hfS_cont.continuousOn.congr fun s hs ↦ by
        dsimp only [f]
        by_cases h0 : 0 ≤ s.down.1 2
        · rw [ite_eq_left h0]
          exact hagree s (le_antisymm hs h0)
        · rw [ite_eq_right h0]
  exact ⟨f, hf_cont⟩

/-- On the northern hemisphere `z ≥ 0`, `cancellingPairMap g hg` lands in the attached `2`-cell. -/
private lemma cancellingPairMap_of_nonneg {W : Type u} [TopologicalSpace W]
    {γ : C(TopCat.diskBoundary.{u} 2, W)} (g : C(TopCat.disk.{u} 2, W))
    (hg : ∀ c, g (TopCat.diskBoundaryInclusion.{u} 2 c) = γ c)
    {s : TopCat.diskBoundary.{u} 3} (hs : 0 ≤ s.down.1 2) :
    let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 2)
    cancellingPairMap g hg s =
      pushout.inl (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2))
        (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ)))
        ⟨⟨PUnit.unit, sphere2Proj2 s⟩, mk_mem_sigma (mem_univ _) (mem_univ _)⟩ := by
  classical
  change (if 0 ≤ s.down.1 2 then _ else _) = _
  rw [ite_eq_left hs]

/-- On the southern hemisphere `z ≤ 0`, `cancellingPairMap g hg` lands in `W` via `g`. -/
private lemma cancellingPairMap_of_nonpos {W : Type u} [TopologicalSpace W]
    {γ : C(TopCat.diskBoundary.{u} 2, W)} (g : C(TopCat.disk.{u} 2, W))
    (hg : ∀ c, g (TopCat.diskBoundaryInclusion.{u} 2 c) = γ c)
    {s : TopCat.diskBoundary.{u} 3} (hs : s.down.1 2 ≤ 0) :
    let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 2)
    cancellingPairMap g hg s =
      pushout.inr (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2))
        (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ)))
        (g (sphere2Proj2 s)) := by
  classical
  let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 2)
  change (if 0 ≤ s.down.1 2 then _ else _) = _
  split_ifs with h0
  · obtain ⟨c, hc⟩ := sphere2Proj2_mem_boundary_of_z_eq_zero (le_antisymm hs h0)
    let a₂ := TopCat.ofHom
      (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ))
    change pushout.inl (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2)) a₂
        ⟨⟨PUnit.unit, sphere2Proj2 s⟩, mk_mem_sigma (mem_univ _) (mem_univ _)⟩ =
      pushout.inr (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2)) a₂ (g (sphere2Proj2 s))
    rw [← hc, hg c]
    exact singleDiskAdj_inl_bdry 2 γ c
  · rfl

/-- **Cancelling `(2, 3)`-cell pair homotopy equivalence.** Attaching a `2`-cell along `γ : ∂D² → W`
and then attaching a `3`-cell along the northern/southern hemisphere map `cancellingPairMap g hg`
yields a space that strongly deformation retracts onto `W`, hence `W ≃ₕ (W ∪_γ D²) ∪_ψ D³`. -/
def cancellingPairHomotopyEquiv {W : Type u} [TopologicalSpace W]
    {γ : C(TopCat.diskBoundary.{u} 2, W)} (g : C(TopCat.disk.{u} 2, W))
    (hg : ∀ c, g (TopCat.diskBoundaryInclusion.{u} 2 c) = γ c) :
    W ≃ₕ singleDiskAdj 3 (cancellingPairMap g hg) := by
  let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 2)
  let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 3)
  let i₂ := TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2)
  let a₂ := TopCat.ofHom
    (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ))
  let W₁ := singleDiskAdj 2 γ
  let inl₂ : TopCat.of (singleDiskSet.{u} 2) ⟶ W₁ := pushout.inl i₂ a₂
  let inr₂ : TopCat.of W ⟶ W₁ := pushout.inr i₂ a₂
  let hP₂ : IsPushout i₂ a₂ inl₂ inr₂ := IsPushout.of_hasPushout i₂ a₂
  let ψ := cancellingPairMap g hg
  let i₃ := TauCeti.relCWBaseInclusion (singleDiskSet.{u} 3)
  let a₃ := TopCat.ofHom
    (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 3) (fun _ ↦ ψ))
  let W₂ := singleDiskAdj 3 ψ
  let inl₃ : TopCat.of (singleDiskSet.{u} 3) ⟶ W₂ := pushout.inl i₃ a₃
  let inr₃ : W₁ ⟶ W₂ := pushout.inr i₃ a₃
  let hP₃ : IsPushout i₃ a₃ inl₃ inr₃ := IsPushout.of_hasPushout i₃ a₃
  let j : TopCat.of W ⟶ W₂ := inr₂ ≫ inr₃
  let g₂ : TopCat.of (singleDiskSet.{u} 2) ⟶ TopCat.of W :=
    TopCat.ofHom ⟨fun p ↦ g p.1.2, g.continuous.comp (continuous_snd_of_sigma_const 2)⟩
  have hR₁_w : i₂ ≫ g₂ = a₂ ≫ 𝟙 (TopCat.of W) := by
    ext b
    obtain ⟨⟨⟨⟩, c⟩, rfl⟩ :=
      (TauCeti.sigmaDiskBoundaryHomeomorph (fun _ : PUnit.{u + 1} ↦ 2)).symm.surjective b
    have hbdry : (i₂ ((TauCeti.sigmaDiskBoundaryHomeomorph
        (fun _ : PUnit.{u + 1} ↦ 2)).symm ⟨PUnit.unit, c⟩)).1 =
        ⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} 2 c⟩ :=
      TauCeti.coe_sigmaDiskBoundaryHomeomorph_symm_apply (fun _ : PUnit.{u + 1} ↦ 2) ⟨PUnit.unit, c⟩
    simp only [ConcreteCategory.comp_apply, a₂, TopCat.hom_ofHom,
      TauCeti.sigmaDiskAttachingMap_apply, ConcreteCategory.id_apply]
    change g (i₂ _).1.2 = γ c
    rw [hbdry]
    exact hg c
  let R₁ : W₁ ⟶ TopCat.of W := hP₂.desc g₂ (𝟙 (TopCat.of W)) hR₁_w
  let g₃ : TopCat.of (singleDiskSet.{u} 3) ⟶ TopCat.of W :=
    TopCat.ofHom ⟨fun p ↦ g (disk3Proj2 p.1.2),
      g.continuous.comp (disk3Proj2.continuous.comp (continuous_snd_of_sigma_const 3))⟩
  have hR_w : i₃ ≫ g₃ = a₃ ≫ R₁ := by
    ext b
    obtain ⟨⟨⟨⟩, s⟩, rfl⟩ :=
      (TauCeti.sigmaDiskBoundaryHomeomorph (fun _ : PUnit.{u + 1} ↦ 3)).symm.surjective b
    have hbdry : (i₃ ((TauCeti.sigmaDiskBoundaryHomeomorph
        (fun _ : PUnit.{u + 1} ↦ 3)).symm ⟨PUnit.unit, s⟩)).1 =
        ⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} 3 s⟩ :=
      TauCeti.coe_sigmaDiskBoundaryHomeomorph_symm_apply (fun _ : PUnit.{u + 1} ↦ 3) ⟨PUnit.unit, s⟩
    simp only [ConcreteCategory.comp_apply, a₃, TopCat.hom_ofHom,
      TauCeti.sigmaDiskAttachingMap_apply]
    have hlhs : g₃ (i₃ ((TauCeti.sigmaDiskBoundaryHomeomorph
        (fun _ : PUnit.{u + 1} ↦ 3)).symm ⟨PUnit.unit, s⟩)) = g (sphere2Proj2 s) := by
      change g (disk3Proj2 (i₃ _).1.2) = g (disk3Proj2 (TopCat.diskBoundaryInclusion.{u} 3 s))
      rw [hbdry]
    rw [hlhs]
    rcases le_total 0 (s.down.1 2) with hs | hs
    · rw [cancellingPairMap_of_nonneg g hg hs]
      exact (ConcreteCategory.congr_hom (hP₂.inl_desc g₂ (𝟙 (TopCat.of W)) hR₁_w)
        ⟨⟨PUnit.unit, sphere2Proj2 s⟩, mk_mem_sigma (mem_univ _) (mem_univ _)⟩).symm
    · rw [cancellingPairMap_of_nonpos g hg hs]
      exact (ConcreteCategory.congr_hom (hP₂.inr_desc g₂ (𝟙 (TopCat.of W)) hR₁_w) _).symm
  let R : W₂ ⟶ TopCat.of W := hP₃.desc g₃ R₁ hR_w
  have hjR : j ≫ R = 𝟙 (TopCat.of W) := by
    rw [Category.assoc, hP₃.inr_desc, hP₂.inr_desc]
  have hinl₃_bdry (s : TopCat.diskBoundary.{u} 3) :
      inl₃ ⟨⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} 3 s⟩,
        mk_mem_sigma (mem_univ _) (mem_univ _)⟩ = inr₃ (ψ s) :=
    singleDiskAdj_inl_bdry 3 ψ s
  have hHW_eq : (inr₃.hom.comp inr₂.hom) = ((R ≫ j).hom.comp inr₃.hom).comp inr₂.hom := by
    ext w
    change (inr₂ ≫ inr₃) w = (R ≫ j) ((inr₂ ≫ inr₃) w)
    rw [show inr₂ ≫ inr₃ = j from rfl, ConcreteCategory.comp_apply (f := R) (g := j),
      ← ConcreteCategory.comp_apply (f := j) (g := R), hjR]
    rfl
  let HW : (inr₃.hom.comp inr₂.hom).Homotopy (((R ≫ j).hom.comp inr₃.hom).comp inr₂.hom) :=
    (ContinuousMap.Homotopy.refl _).cast rfl hHW_eq
  let HD₂ : (inr₃.hom.comp inl₂.hom).Homotopy (((R ≫ j).hom.comp inr₃.hom).comp inl₂.hom) :=
    { toContinuousMap := ⟨fun q ↦ inl₃ ⟨⟨PUnit.unit, disk2LiftChord (q.1, q.2.1.2)⟩,
          mk_mem_sigma (mem_univ _) (mem_univ _)⟩,
        inl₃.hom.continuous.comp ((continuous_sigmaMk (i := PUnit.unit).comp
          (disk2LiftChord.continuous.comp (continuous_fst.prodMk
            ((continuous_snd_of_sigma_const 2).comp continuous_snd)))).subtype_mk _)⟩
      map_zero_left := fun p ↦ by
        let u := p.1.2
        have hsq : 1 - ‖u.down.1‖ ^ 2 ≥ 0 := by
          have := mem_closedBall_zero_iff.1 u.down.2
          nlinarith [norm_nonneg u.down.1]
        let s : TopCat.diskBoundary.{u} 3 := sphere2OfDisk3 (disk2LiftChord (0, u)) (by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          have hu2 : u.down.1 0 ^ 2 + u.down.1 1 ^ 2 = ‖u.down.1‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          change u.down.1 0 ^ 2 + u.down.1 1 ^ 2 +
            ((1 - 2 * (0 : ℝ)) * √(1 - ‖u.down.1‖ ^ 2)) ^ 2 = 1
          rw [mul_zero, sub_zero, one_mul, Real.sq_sqrt hsq, hu2]
          ring)
        have hs_ge : 0 ≤ s.down.1 2 := by
          change 0 ≤ (1 - 2 * (0 : ℝ)) * √(1 - ‖u.down.1‖ ^ 2)
          nlinarith [Real.sqrt_nonneg (1 - ‖u.down.1‖ ^ 2)]
        have hs_proj : sphere2Proj2 s = u := by
          apply ULift.ext; apply Subtype.ext; ext k; fin_cases k <;> rfl
        change inl₃ ⟨⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} 3 s⟩, _⟩ = inr₃ (inl₂ p)
        rw [hinl₃_bdry s, cancellingPairMap_of_nonneg g hg hs_ge, hs_proj]
      map_one_left := fun p ↦ by
        let u := p.1.2
        have hsq : 1 - ‖u.down.1‖ ^ 2 ≥ 0 := by
          have := mem_closedBall_zero_iff.1 u.down.2
          nlinarith [norm_nonneg u.down.1]
        let s : TopCat.diskBoundary.{u} 3 := sphere2OfDisk3 (disk2LiftChord (1, u)) (by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          have hu2 : u.down.1 0 ^ 2 + u.down.1 1 ^ 2 = ‖u.down.1‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          change u.down.1 0 ^ 2 + u.down.1 1 ^ 2 +
            ((1 - 2 * (1 : ℝ)) * √(1 - ‖u.down.1‖ ^ 2)) ^ 2 = 1
          have : (1 - 2 * (1 : ℝ)) ^ 2 = 1 := by norm_num
          rw [mul_pow, this, one_mul, Real.sq_sqrt hsq, hu2]
          ring)
        have hs_le : s.down.1 2 ≤ 0 := by
          change (1 - 2 * (1 : ℝ)) * √(1 - ‖u.down.1‖ ^ 2) ≤ 0
          nlinarith [Real.sqrt_nonneg (1 - ‖u.down.1‖ ^ 2)]
        have hs_proj : sphere2Proj2 s = u := by
          apply ULift.ext; apply Subtype.ext; ext k; fin_cases k <;> rfl
        have hRp : R (inr₃ (inl₂ p)) = g u :=
          (ConcreteCategory.congr_hom (hP₃.inr_desc g₃ R₁ hR_w) (inl₂ p)).trans
            (ConcreteCategory.congr_hom (hP₂.inl_desc g₂ (𝟙 (TopCat.of W)) hR₁_w) p)
        change inl₃ ⟨⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} 3 s⟩, _⟩ = j (R (inr₃ (inl₂ p)))
        rw [hinl₃_bdry s, cancellingPairMap_of_nonpos g hg hs_le, hs_proj, hRp]
        rfl }
  let HW₁ : inr₃.hom.Homotopy ((R ≫ j).hom.comp inr₃.hom) :=
    hP₂.homotopyDesc HD₂ HW fun t b ↦ by
      obtain ⟨⟨⟨⟩, c⟩, rfl⟩ :=
        (TauCeti.sigmaDiskBoundaryHomeomorph (fun _ : PUnit.{u + 1} ↦ 2)).symm.surjective b
      let u := TopCat.diskBoundaryInclusion.{u} 2 c
      have hu1 : ‖u.down.1‖ = 1 := TauCeti.TopCat.norm_diskBoundaryInclusion c
      let s : TopCat.diskBoundary.{u} 3 := sphere2OfDisk3 (disk2LiftChord (t, u)) (by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hu2 : u.down.1 0 ^ 2 + u.down.1 1 ^ 2 = 1 := by
          have := EuclideanSpace.real_norm_sq_eq u.down.1
          rw [Fin.sum_univ_two, hu1, one_pow] at this
          exact this.symm
        change u.down.1 0 ^ 2 + u.down.1 1 ^ 2 +
          ((1 - 2 * (t : ℝ)) * √(1 - ‖u.down.1‖ ^ 2)) ^ 2 = 1
        rw [hu1, one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_pow two_ne_zero, add_zero, hu2])
      have hs_le : s.down.1 2 ≤ 0 := by
        change (1 - 2 * (t : ℝ)) * √(1 - ‖u.down.1‖ ^ 2) ≤ 0
        rw [hu1, one_pow, sub_self, Real.sqrt_zero, mul_zero]
      have hs_proj : sphere2Proj2 s = u := by
        apply ULift.ext; apply Subtype.ext; ext k; fin_cases k <;> rfl
      have hbdry : (i₂ ((TauCeti.sigmaDiskBoundaryHomeomorph
          (fun _ : PUnit.{u + 1} ↦ 2)).symm ⟨PUnit.unit, c⟩)).1 = ⟨PUnit.unit, u⟩ :=
        TauCeti.coe_sigmaDiskBoundaryHomeomorph_symm_apply
          (fun _ : PUnit.{u + 1} ↦ 2) ⟨PUnit.unit, c⟩
      change inl₃ ⟨⟨PUnit.unit, disk2LiftChord (t, (i₂ _).1.2)⟩, _⟩ =
        j (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ)
          ((TauCeti.sigmaDiskBoundaryHomeomorph (fun _ : PUnit.{u + 1} ↦ 2)).symm ⟨PUnit.unit, c⟩))
      rw [hbdry]
      change inl₃ ⟨⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} 3 s⟩, _⟩ = _
      rw [hinl₃_bdry s, cancellingPairMap_of_nonpos g hg hs_le, hs_proj,
        TauCeti.sigmaDiskAttachingMap_apply, hg c]
      rfl
  let HD₃ : ((ContinuousMap.id W₂).comp inl₃.hom).Homotopy ((R ≫ j).hom.comp inl₃.hom) :=
    { toContinuousMap := ⟨fun q ↦ inl₃ ⟨⟨PUnit.unit, disk3SlideDown (q.1, q.2.1.2)⟩,
          mk_mem_sigma (mem_univ _) (mem_univ _)⟩,
        inl₃.hom.continuous.comp ((continuous_sigmaMk (i := PUnit.unit).comp
          (disk3SlideDown.continuous.comp (continuous_fst.prodMk
            ((continuous_snd_of_sigma_const 3).comp continuous_snd)))).subtype_mk _)⟩
      map_zero_left := fun p ↦ by
        have h0 : disk3SlideDown (0, p.1.2) = p.1.2 := by
          apply ULift.ext; apply Subtype.ext; ext k; fin_cases k
          · rfl
          · rfl
          · change (1 - (0 : ℝ)) * p.1.2.down.1 2 - (0 : ℝ) * _ = p.1.2.down.1 2
            ring
        change inl₃ ⟨⟨PUnit.unit, disk3SlideDown (0, p.1.2)⟩, _⟩ = inl₃ p
        rw [h0]
      map_one_left := fun p ↦ by
        let v := p.1.2
        have hv2 : v.down.1 0 ^ 2 + v.down.1 1 ^ 2 ≤ 1 := by
          have := mem_closedBall_zero_iff.1 (disk3Proj2 v).down.2
          have hsq := norm_sq_disk3Proj2 v
          nlinarith [norm_nonneg (disk3Proj2 v).down.1]
        let s : TopCat.diskBoundary.{u} 3 := sphere2OfDisk3 (disk3SlideDown (1, v)) (by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          change v.down.1 0 ^ 2 + v.down.1 1 ^ 2 +
            ((1 - (1 : ℝ)) * v.down.1 2 -
              (1 : ℝ) * √(1 - (v.down.1 0 ^ 2 + v.down.1 1 ^ 2))) ^ 2 = 1
          have h1 : 0 ≤ 1 - (v.down.1 0 ^ 2 + v.down.1 1 ^ 2) := by linarith
          have : (1 - (1 : ℝ)) * v.down.1 2 -
              (1 : ℝ) * √(1 - (v.down.1 0 ^ 2 + v.down.1 1 ^ 2)) =
            -√(1 - (v.down.1 0 ^ 2 + v.down.1 1 ^ 2)) := by ring
          rw [this, neg_sq, Real.sq_sqrt h1]
          ring)
        have hs_le : s.down.1 2 ≤ 0 := by
          change (1 - (1 : ℝ)) * v.down.1 2 -
            (1 : ℝ) * √(1 - (v.down.1 0 ^ 2 + v.down.1 1 ^ 2)) ≤ 0
          nlinarith [Real.sqrt_nonneg (1 - (v.down.1 0 ^ 2 + v.down.1 1 ^ 2))]
        have hs_proj : sphere2Proj2 s = disk3Proj2 v := by
          apply ULift.ext; apply Subtype.ext; ext k; fin_cases k <;> rfl
        have hRp : R (inl₃ p) = g (disk3Proj2 v) :=
          ConcreteCategory.congr_hom (hP₃.inl_desc g₃ R₁ hR_w) p
        change inl₃ ⟨⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} 3 s⟩, _⟩ = j (R (inl₃ p))
        rw [hinl₃_bdry s, cancellingPairMap_of_nonpos g hg hs_le, hs_proj, hRp]
        rfl }
  let H : (ContinuousMap.id W₂).Homotopy (j.hom.comp R.hom) :=
    hP₃.homotopyDesc HD₃ (HW₁.cast (ContinuousMap.id_comp _).symm rfl) fun t b ↦ by
      obtain ⟨⟨⟨⟩, s⟩, rfl⟩ :=
        (TauCeti.sigmaDiskBoundaryHomeomorph (fun _ : PUnit.{u + 1} ↦ 3)).symm.surjective b
      have hs2 := norm_sq_sphere2 s
      have hr : √(1 - (s.down.1 0 ^ 2 + s.down.1 1 ^ 2)) = |s.down.1 2| := by
        rw [show 1 - (s.down.1 0 ^ 2 + s.down.1 1 ^ 2) = s.down.1 2 ^ 2 by linarith,
          Real.sqrt_sq_eq_abs]
      have hbdry : (i₃ ((TauCeti.sigmaDiskBoundaryHomeomorph
          (fun _ : PUnit.{u + 1} ↦ 3)).symm ⟨PUnit.unit, s⟩)).1 =
          ⟨PUnit.unit, TopCat.diskBoundaryInclusion.{u} 3 s⟩ :=
        TauCeti.coe_sigmaDiskBoundaryHomeomorph_symm_apply
          (fun _ : PUnit.{u + 1} ↦ 3) ⟨PUnit.unit, s⟩
      change inl₃ ⟨⟨PUnit.unit, disk3SlideDown (t, (i₃ _).1.2)⟩, _⟩ = HW₁ (t, a₃ _)
      have ha₃ : a₃ ((TauCeti.sigmaDiskBoundaryHomeomorph
          (fun _ : PUnit.{u + 1} ↦ 3)).symm ⟨PUnit.unit, s⟩) = ψ s :=
        TauCeti.sigmaDiskAttachingMap_apply (n := fun _ : PUnit.{u + 1} ↦ 3) (fun _ ↦ ψ)
          PUnit.unit s
      rw [hbdry, ha₃]
      change inl₃ ⟨⟨PUnit.unit, disk3SlideDown (t, TopCat.diskBoundaryInclusion.{u} 3 s)⟩, _⟩ =
        HW₁ (t, ψ s)
      rcases le_total 0 (s.down.1 2) with hs | hs
      · rw [cancellingPairMap_of_nonneg g hg hs]
        have hHW₁ : HW₁ (t, inl₂ ⟨⟨PUnit.unit, sphere2Proj2 s⟩,
            mk_mem_sigma (mem_univ _) (mem_univ _)⟩) =
          HD₂ (t, ⟨⟨PUnit.unit, sphere2Proj2 s⟩, mk_mem_sigma (mem_univ _) (mem_univ _)⟩) :=
          hP₂.homotopyDesc_apply_inl HD₂ HW _ t _
        rw [hHW₁]
        have hslide : disk3SlideDown (t, TopCat.diskBoundaryInclusion.{u} 3 s) =
            disk2LiftChord (t, sphere2Proj2 s) := by
          apply ULift.ext; apply Subtype.ext; ext k; fin_cases k
          · rfl
          · rfl
          · change (1 - (t : ℝ)) * s.down.1 2 - (t : ℝ) * √(1 - (s.down.1 0 ^ 2 + s.down.1 1 ^ 2)) =
              (1 - 2 * (t : ℝ)) * √(1 - ‖(sphere2Proj2 s).down.1‖ ^ 2)
            have hnorm_p : ‖(sphere2Proj2 s).down.1‖ ^ 2 = s.down.1 0 ^ 2 + s.down.1 1 ^ 2 :=
              norm_sq_disk3Proj2 (TopCat.diskBoundaryInclusion.{u} 3 s)
            rw [hnorm_p, hr, abs_of_nonneg hs]
            ring
        change inl₃ ⟨⟨PUnit.unit, disk3SlideDown (t, TopCat.diskBoundaryInclusion.{u} 3 s)⟩, _⟩ =
          inl₃ ⟨⟨PUnit.unit, disk2LiftChord (t, sphere2Proj2 s)⟩, _⟩
        rw [hslide]
      · rw [cancellingPairMap_of_nonpos g hg hs]
        have hHW₁ : HW₁ (t, inr₂ (g (sphere2Proj2 s))) = HW (t, g (sphere2Proj2 s)) :=
          hP₂.homotopyDesc_apply_inr HD₂ HW _ t _
        rw [hHW₁]
        have hslide : disk3SlideDown (t, TopCat.diskBoundaryInclusion.{u} 3 s) =
            TopCat.diskBoundaryInclusion.{u} 3 s := by
          apply ULift.ext; apply Subtype.ext; ext k; fin_cases k
          · rfl
          · rfl
          · change (1 - (t : ℝ)) * s.down.1 2 - (t : ℝ) * √(1 - (s.down.1 0 ^ 2 + s.down.1 1 ^ 2)) =
              s.down.1 2
            rw [hr, abs_of_nonpos hs]
            ring
        rw [hslide, hinl₃_bdry s, cancellingPairMap_of_nonpos g hg hs]
        rfl
  exact
    { toFun := j.hom
      invFun := R.hom
      left_inv := by
        have : R.hom.comp j.hom = ContinuousMap.id W := by
          ext w; exact ConcreteCategory.congr_hom hjR w
        rw [this]
      right_inv := ⟨H.symm⟩ }
where
  continuous_snd_of_sigma_const (k : ℕ) :
      Continuous (fun p : singleDiskSet.{u} k ↦ p.1.2) := by
    let e : (Σ _ : PUnit.{u + 1}, TopCat.disk.{u} k) ≃ₜ TopCat.disk.{u} k :=
      { toFun := fun q ↦ q.2
        invFun := fun d ↦ ⟨PUnit.unit, d⟩
        left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_sigma_iff.2 fun _ ↦ continuous_id
        continuous_invFun :=
          continuous_sigmaMk (σ := fun _ : PUnit.{u + 1} ↦ TopCat.disk.{u} k) (i := PUnit.unit) }
    exact e.continuous.comp continuous_subtype_val

/-- The forward map of `cancellingPairHomotopyEquiv` is the canonical inclusion of `W` into
`(W ∪_γ D²) ∪_ψ D³`. -/
@[simp]
lemma cancellingPairHomotopyEquiv_apply {W : Type u} [TopologicalSpace W]
    {γ : C(TopCat.diskBoundary.{u} 2, W)} (g : C(TopCat.disk.{u} 2, W))
    (hg : ∀ c, g (TopCat.diskBoundaryInclusion.{u} 2 c) = γ c) (w : W) :
    let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 2)
    let _ := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 3)
    cancellingPairHomotopyEquiv g hg w =
      pushout.inr (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 3))
        (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 3)
          (fun _ ↦ cancellingPairMap g hg)))
        (pushout.inr (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2))
          (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2)
            (fun _ ↦ γ))) w) := by
  rfl

end Topology.CWComplex
