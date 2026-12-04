module

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.LinearAlgebra.PiTensorProduct.SmoothLocus

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth Segre Submanifold, Hausdorff Dimension, and Smooth Terracini Formula

This module establishes the differential-geometric and Hausdorff-dimension properties of the
punctured and affine coordinate Segre cones over $\mathbb{R}$, together with the smooth Terracini
characterization of the curve-velocity tangent space:
1. Using axial slice-extraction charts around anchor multi-indices, the punctured coordinate Segre
   cone $\Sigma_{1,*}(\kappa)$ (`PiTensorProduct.coordPuncturedSegre`) and its Euclidean image
   (`PiTensorProduct.euclideanCoordEquiv`) are smooth embedded submanifolds of dimension
   `PiTensorProduct.segreDim κ` (`PiTensorProduct.isSmoothSubmanifold_coordPuncturedSegre`,
   `PiTensorProduct.isSmoothSubmanifold_euclideanPuncturedSegre`) and are locally closed in their
   ambient spaces (`PiTensorProduct.isLocallyClosed_coordPuncturedSegre`,
   `PiTensorProduct.isLocallyClosed_euclideanPuncturedSegre`).
2. Whenever every factor index set $\kappa_i$ is nonempty, both $\Sigma_{1,*}(\kappa)$ and the
   full affine Segre cone $\Sigma_1(\kappa)$ (`PiTensorProduct.coordSegreCone`) — as well as their
   Euclidean counterparts — have exact Hausdorff dimension `PiTensorProduct.segreDim κ`
   (`PiTensorProduct.dimH_coordPuncturedSegre_eq`, `PiTensorProduct.dimH_coordSegreCone_eq`,
   `PiTensorProduct.dimH_euclideanPuncturedSegre_eq`,
   `PiTensorProduct.dimH_euclideanSegreCone_eq`).
3. At every nonzero factor tuple $h \in \mathcal{H}_*(\mathbb{R}^\kappa)$, the curve-velocity
   tangent space $T_{P(h)} \Sigma_{1,*}(\kappa)$ (`PiTensorProduct.submanifoldTangentSpace`) equals
   the image of the first-order coordinate Segre differential
   `PiTensorProduct.coordSegreDifferential`
   (`PiTensorProduct.submanifoldTangentSpace_coordPuncturedSegre_eq`).

## Main declarations

* `PiTensorProduct.isSmoothSubmanifold_coordPuncturedSegre`,
  `PiTensorProduct.isSmoothSubmanifold_euclideanPuncturedSegre`: smooth embedded submanifold
  structure of dimension `PiTensorProduct.segreDim` on $\Sigma_{1,*}(\kappa)$ and its Euclidean
  image.
* `PiTensorProduct.isLocallyClosed_coordPuncturedSegre`,
  `PiTensorProduct.isLocallyClosed_euclideanPuncturedSegre`: local closedness of
  $\Sigma_{1,*}(\kappa)$ and its Euclidean image.
* `PiTensorProduct.dimH_coordPuncturedSegre_eq`, `PiTensorProduct.dimH_coordSegreCone_eq`,
  `PiTensorProduct.dimH_euclideanPuncturedSegre_eq`,
  `PiTensorProduct.dimH_euclideanSegreCone_eq`: exact Hausdorff dimension `segreDim κ` of the
  punctured and full Segre cones.
* `PiTensorProduct.submanifoldTangentSpace_coordPuncturedSegre_eq`: smooth Terracini formula
  identifying $T_{P(h)} \Sigma_{1,*}(\kappa)$ with `LinearMap.range (coordSegreDifferential ℝ κ h)`.
-/

@[expose] public section

open Set Filter
open scoped ContDiff ENNReal Topology

namespace PiTensorProduct

section SegreSubmanifoldAndHausdorffDim

/-- The punctured coordinate Segre cone $\Sigma_{1,*}(\kappa)$
(`PiTensorProduct.coordPuncturedSegre`) over $\mathbb{R}$ is a smooth embedded submanifold of
dimension `PiTensorProduct.segreDim κ`
whenever $\iota$ is nonempty. -/
theorem isSmoothSubmanifold_coordPuncturedSegre {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    IsSmoothSubmanifold (segreDim κ) (coordPuncturedSegre ℝ κ) := by
  classical
  rw [isSmoothSubmanifold_iff]
  intro T₀ hT₀
  rcases mem_coordPuncturedSegre_iff.mp hT₀ with ⟨h₀, hh₀, rfl⟩
  rw [mem_nonzeroFactors_iff] at hh₀
  choose p₀ hp₀ using fun i ↦ Function.ne_iff.mp (hh₀ i)
  have hT₀_ne : coordSegreMap ℝ κ h₀ p₀ ≠ 0 := by
    rw [coordSegreMap_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp₀ i
  let d := segreDim κ
  let Ax := {p : ∀ i, κ i // IsAxialIndex p₀ p}
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ (Ax → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_pi, card_axialIndex_eq_segreDim p₀]
  let eAx : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Ax → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfin
  let q₀ : Ax := ⟨p₀, isAxialIndex_self p₀⟩
  let qUpd : ∀ (i : ι) (c : κ i), Ax := fun i c ↦
    ⟨Function.update p₀ i c, isAxialIndex_update p₀ i c⟩
  let baseVal : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ eAx u q₀ + coordSegreMap ℝ κ h₀ p₀
  let dom : Set (EuclideanSpace ℝ (Fin d)) := {u | baseVal u ≠ 0}
  let cod : Set ((∀ i, κ i) → ℝ) := {T | T p₀ ≠ 0}
  let param : EuclideanSpace ℝ (Fin d) → ((∀ i, κ i) → ℝ) := fun u p ↦
    baseVal u * ∏ i : ι,
      ((eAx u (qUpd i (p i)) + coordSegreMap ℝ κ h₀ (Function.update p₀ i (p i))) / baseVal u)
  let retract : ((∀ i, κ i) → ℝ) → EuclideanSpace ℝ (Fin d) := fun T ↦
    eAx.symm (fun q : Ax ↦ T q.1 - coordSegreMap ℝ κ h₀ q.1)
  have hbase_smooth : ContDiff ℝ ∞ baseVal :=
    ((ContinuousLinearMap.proj q₀).comp eAx.toContinuousLinearMap).contDiff.add contDiff_const
  have hparam_smooth : ContDiffOn ℝ ∞ param dom := by
    rw [contDiffOn_pi]
    intro p
    refine hbase_smooth.contDiffOn.mul (contDiffOn_prod fun i _ ↦ ?_)
    exact (((ContinuousLinearMap.proj (qUpd i (p i))).comp
      eAx.toContinuousLinearMap).contDiff.add contDiff_const).contDiffOn.div
      hbase_smooth.contDiffOn fun _ hu ↦ hu
  have hretract_smooth : ContDiff ℝ ∞ retract :=
    eAx.symm.contDiff.comp (contDiff_pi.mpr fun q ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ∀ i, κ i ↦ ℝ) q.1).contDiff.sub
        contDiff_const)
  have hq_self : ∀ i : ι, qUpd i (p₀ i) = q₀ :=
    fun i ↦ Subtype.ext (Function.update_eq_self i p₀)
  have hparam_axial : ∀ u ∈ dom, ∀ q : Ax, param u q.1 = eAx u q + coordSegreMap ℝ κ h₀ q.1 := by
    intro u hu ⟨p, hp⟩
    dsimp only [param]
    rcases eq_or_exists_update_of_isAxialIndex hp with hp_eq | ⟨j, _, hupd⟩
    · have hq_eq : (⟨p, hp⟩ : Ax) = q₀ := Subtype.ext hp_eq
      rw [hq_eq]
      simp only [hp_eq]
      have hp1 : (∏ i : ι, ((eAx u (qUpd i (p₀ i)) +
          coordSegreMap ℝ κ h₀ (Function.update p₀ i (p₀ i))) / baseVal u)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by rw [hq_self i, Function.update_eq_self, div_self hu]
      rw [hp1, mul_one]
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have herase : (∏ i ∈ Finset.univ.erase j, ((eAx u (qUpd i (p i)) +
          coordSegreMap ℝ κ h₀ (Function.update p₀ i (p i))) / baseVal u)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hpi : p i = p₀ i := by
            simpa [Function.update_of_ne (Finset.ne_of_mem_erase hi)] using congrFun hupd i
          rw [hpi, hq_self i, Function.update_eq_self, div_self hu]
      have hqj : qUpd j (p j) = ⟨p, hp⟩ := Subtype.ext hupd.symm
      rw [herase, mul_one, hqj, ← hupd, mul_div_cancel₀ _ hu]
  have hparam_mem : ∀ u ∈ dom, param u ∈ coordPuncturedSegre ℝ κ ∩ cod := by
    intro u hu
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let g : ∀ i, κ i → ℝ := fun i c ↦
      if i = i₀ then eAx u (qUpd i c) + coordSegreMap ℝ κ h₀ (Function.update p₀ i c)
      else (eAx u (qUpd i c) + coordSegreMap ℝ κ h₀ (Function.update p₀ i c)) / baseVal u
    have hg_ne : g ∈ NonzeroFactors (fun i ↦ κ i → ℝ) := by
      rw [mem_nonzeroFactors_iff]
      intro i hgi
      have hval := congrFun hgi (p₀ i)
      dsimp only [g, Pi.zero_apply] at hval
      split_ifs at hval
      · rw [hq_self i, Function.update_eq_self] at hval
        exact hu hval
      · rw [hq_self i, Function.update_eq_self, div_self hu] at hval
        exact one_ne_zero hval
    have hparam_eq : param u = coordSegreMap ℝ κ g := by
      ext p
      rw [coordSegreMap_apply]
      let num : ∀ i, ℝ := fun i ↦
        eAx u (qUpd i (p i)) + coordSegreMap ℝ κ h₀ (Function.update p₀ i (p i))
      change baseVal u * (∏ i : ι, (num i / baseVal u)) =
        ∏ i : ι, (if i = i₀ then num i else num i / baseVal u)
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ num i / baseVal u) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ if i = i₀ then num i else num i / baseVal u)
          (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      have herase : (∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then num i else num i / baseVal u)) =
          ∏ i ∈ Finset.univ.erase i₀, (num i / baseVal u) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      rw [herase, ← mul_assoc, mul_div_cancel₀ _ hu]
    refine ⟨?_, by change param u p₀ ≠ 0; rw [hparam_axial u hu q₀]; exact hu⟩
    rw [hparam_eq, mem_coordPuncturedSegre_iff]
    exact ⟨g, hg_ne, rfl⟩
  have hright : ∀ T ∈ coordPuncturedSegre ℝ κ ∩ cod, param (retract T) = T := by
    rintro T ⟨hTpunc, hTp₀⟩
    rcases mem_coordPuncturedSegre_iff.mp hTpunc with ⟨g, _, rfl⟩
    change coordSegreMap ℝ κ g p₀ ≠ 0 at hTp₀
    ext p
    have heAx_ret : ∀ q : Ax, eAx (retract (coordSegreMap ℝ κ g)) q +
        coordSegreMap ℝ κ h₀ q.1 = coordSegreMap ℝ κ g q.1 := fun q ↦ by
      have h1 := congrFun (eAx.apply_symm_apply
        (fun r : Ax ↦ coordSegreMap ℝ κ g r.1 - coordSegreMap ℝ κ h₀ r.1)) q
      dsimp only [retract]
      rw [h1]
      exact sub_add_cancel _ _
    have hnum : ∀ i : ι, eAx (retract (coordSegreMap ℝ κ g)) (qUpd i (p i)) +
        coordSegreMap ℝ κ h₀ (Function.update p₀ i (p i)) =
          coordSegreMap ℝ κ g (Function.update p₀ i (p i)) := fun i ↦ heAx_ret (qUpd i (p i))
    dsimp only [param]
    simp_rw [show baseVal (retract (coordSegreMap ℝ κ g)) = coordSegreMap ℝ κ g p₀ from
      heAx_ret q₀, hnum]
    exact (coordSegreMap_eq_mul_prod_div hTp₀ p).symm
  have hret0 : retract (coordSegreMap ℝ κ h₀) = 0 := by
    dsimp only [retract]
    convert eAx.symm.map_zero using 2
    ext q
    exact sub_self _
  have h0dom : (0 : EuclideanSpace ℝ (Fin d)) ∈ dom := by
    change eAx 0 q₀ + coordSegreMap ℝ κ h₀ p₀ ≠ 0
    rw [eAx.map_zero, Pi.zero_apply, zero_add]
    exact hT₀_ne
  rw [isSmoothPointOfDim_iff]
  refine ⟨hT₀, dom, cod, param, retract,
    isOpen_compl_singleton.preimage hbase_smooth.continuous, h0dom,
    isOpen_compl_singleton.preimage (continuous_apply p₀), hT₀_ne,
    hparam_smooth, hretract_smooth.contDiffOn,
    by rw [← hret0]; exact hright (coordSegreMap ℝ κ h₀) ⟨hT₀, hT₀_ne⟩,
    hret0, ?_, ?_, hright⟩
  · ext T
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hparam_mem u hu
    · intro hT
      refine ⟨retract T, ?_, hright T hT⟩
      change eAx (retract T) q₀ + coordSegreMap ℝ κ h₀ p₀ ≠ 0
      have h1 := congrFun (eAx.apply_symm_apply
        (fun r : Ax ↦ T r.1 - coordSegreMap ℝ κ h₀ r.1)) q₀
      dsimp only [retract]
      rw [h1]
      dsimp only [q₀]
      rw [sub_add_cancel]
      exact hT.2
  · intro u hu
    refine eAx.injective (funext fun q ↦ ?_)
    have h1 := congrFun (eAx.apply_symm_apply
      (fun r : Ax ↦ param u r.1 - coordSegreMap ℝ κ h₀ r.1)) q
    dsimp only [retract]
    rw [h1, hparam_axial u hu q, add_sub_cancel_right]

/-- The Euclidean punctured Segre cone `euclideanCoordEquiv κ '' coordPuncturedSegre ℝ κ` inside
`EuclideanSpace ℝ (∀ i, κ i)` is a smooth embedded submanifold of dimension
`PiTensorProduct.segreDim κ` whenever $\iota$ is nonempty. -/
theorem isSmoothSubmanifold_euclideanPuncturedSegre {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    IsSmoothSubmanifold (segreDim κ) (euclideanCoordEquiv κ '' coordPuncturedSegre ℝ κ) :=
  (isSmoothSubmanifold_coordPuncturedSegre κ).image_continuousLinearEquiv (euclideanCoordEquiv κ)

/-- The punctured coordinate Segre cone $\Sigma_{1,*}(\kappa)$ over $\mathbb{R}$ is locally closed
in `(∀ i, κ i) → ℝ`. -/
theorem isLocallyClosed_coordPuncturedSegre {ι : Type*} [Fintype ι]
    [Nonempty ι] (κ : ι → Type*) [∀ i, Finite (κ i)] :
    IsLocallyClosed (coordPuncturedSegre ℝ κ) := by
  classical
  have := fun i ↦ Fintype.ofFinite (κ i)
  exact (isSmoothSubmanifold_coordPuncturedSegre κ).isLocallyClosed

/-- The Euclidean punctured Segre cone `euclideanCoordEquiv κ '' coordPuncturedSegre ℝ κ` is
locally closed in `EuclideanSpace ℝ (∀ i, κ i)`. -/
theorem isLocallyClosed_euclideanPuncturedSegre {ι : Type*} [Fintype ι]
    [Nonempty ι] (κ : ι → Type*) [∀ i, Finite (κ i)] :
    IsLocallyClosed (euclideanCoordEquiv κ '' coordPuncturedSegre ℝ κ) := by
  classical
  have := fun i ↦ Fintype.ofFinite (κ i)
  exact (isSmoothSubmanifold_euclideanPuncturedSegre κ).isLocallyClosed

/-- Exact Hausdorff dimension `segreDim κ` of `PiTensorProduct.coordPuncturedSegre ℝ κ` whenever
$\iota$ and every factor index set $\kappa_i$ are nonempty. -/
theorem dimH_coordPuncturedSegre_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] :
    dimH (coordPuncturedSegre ℝ κ) = segreDim κ :=
  (isSmoothSubmanifold_coordPuncturedSegre κ).dimH_eq (nonempty_coordPuncturedSegre κ)

/-- Exact Hausdorff dimension `segreDim κ` of the full coordinate Segre cone
`PiTensorProduct.coordSegreCone ℝ κ` whenever $\iota$ and every factor index set $\kappa_i$ are
nonempty. -/
theorem dimH_coordSegreCone_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] :
    dimH (coordSegreCone ℝ κ) = segreDim κ := by
  have hpunc := dimH_coordPuncturedSegre_eq κ
  have hcone_eq : coordSegreCone ℝ κ = {0} ∪ coordPuncturedSegre ℝ κ := by
    rw [coordPuncturedSegre_eq_diff_zero, singleton_union, insert_sdiff_singleton,
      insert_eq_of_mem zero_mem_coordSegreCone]
  rw [hcone_eq, dimH_union, dimH_singleton, hpunc, zero_max]

/-- Exact Hausdorff dimension `segreDim κ` of the Euclidean punctured Segre cone
`euclideanCoordEquiv κ '' coordPuncturedSegre ℝ κ` whenever $\iota$ and every $\kappa_i$ are
nonempty. -/
theorem dimH_euclideanPuncturedSegre_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] :
    dimH (euclideanCoordEquiv κ '' coordPuncturedSegre ℝ κ) = segreDim κ := by
  rw [(euclideanCoordEquiv κ).dimH_image, dimH_coordPuncturedSegre_eq κ]

/-- Exact Hausdorff dimension `segreDim κ` of the Euclidean Segre cone
`euclideanCoordEquiv κ '' coordSegreCone ℝ κ` whenever $\iota$ and every $\kappa_i$ are nonempty.
-/
theorem dimH_euclideanSegreCone_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] :
    dimH (euclideanCoordEquiv κ '' coordSegreCone ℝ κ) = segreDim κ := by
  rw [(euclideanCoordEquiv κ).dimH_image, dimH_coordSegreCone_eq κ]

end SegreSubmanifoldAndHausdorffDim

section SmoothTerracini

/-- Smooth Terracini formula: for any nonzero factor tuple
$h \in \mathcal{H}_*(\mathbb{R}^\kappa)$, the curve-velocity tangent space of
`PiTensorProduct.coordPuncturedSegre ℝ κ` at `coordSegreMap ℝ κ h` equals the range of
`PiTensorProduct.coordSegreDifferential ℝ κ h`. -/
theorem submanifoldTangentSpace_coordPuncturedSegre_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {h : ∀ i, κ i → ℝ} (hh : h ∈ NonzeroFactors (fun i ↦ κ i → ℝ)) :
    submanifoldTangentSpace (coordPuncturedSegre ℝ κ) (coordSegreMap ℝ κ h) =
      LinearMap.range (coordSegreDifferential ℝ κ h) := by
  classical
  have hh_ne : ∀ i, h i ≠ 0 := mem_nonzeroFactors_iff.mp hh
  have : ∀ i, Nonempty (κ i) := fun i ↦ let ⟨c, _⟩ := Function.ne_iff.mp (hh_ne i); ⟨c⟩
  have hsub : LinearMap.range (coordSegreDifferential ℝ κ h) ≤
      submanifoldTangentSpace (coordPuncturedSegre ℝ κ) (coordSegreMap ℝ κ h) := by
    rintro _ ⟨w, rfl⟩
    apply IsTangentVectorAt.mem_submanifoldTangentSpace
    let γ : ℝ → ((∀ i, κ i) → ℝ) := fun t ↦ coordSegreMap ℝ κ (fun i ↦ h i + t • w i)
    have hγ_smooth : ContDiff ℝ ∞ γ := contDiff_pi.mpr fun p ↦ by
      simp_rw [γ, coordSegreMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact contDiff_prod fun i _ ↦
        contDiff_const.add (contDiff_id.mul contDiff_const)
    choose c₀ hc₀ using fun i ↦ Function.ne_iff.mp (hh_ne i)
    have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ coordPuncturedSegre ℝ κ := by
      let U₀ : Set ℝ := ⋂ i : ι, {t : ℝ | h i (c₀ i) + t * w i (c₀ i) ≠ 0}
      have hopen : IsOpen U₀ := isOpen_iInter_of_finite fun i ↦
        isOpen_compl_singleton.preimage (continuous_const.add (continuous_id.mul continuous_const))
      have h0mem : (0 : ℝ) ∈ U₀ := mem_iInter.mpr fun i ↦ by simpa using hc₀ i
      filter_upwards [hopen.mem_nhds h0mem] with t ht
      rw [mem_coordPuncturedSegre_iff]
      refine ⟨fun i ↦ h i + t • w i, mem_nonzeroFactors_iff.mpr fun i hi ↦
        (mem_iInter.mp ht i) ?_, rfl⟩
      simpa using congrFun hi (c₀ i)
    have hγ_coord : ∀ p : ∀ i, κ i, HasDerivAt (fun t ↦ γ t p)
        (coordSegreDifferential ℝ κ h w p) 0 := fun p ↦ by
      have hlin : ∀ i ∈ (Finset.univ : Finset ι),
          HasDerivAt (fun t : ℝ ↦ h i (p i) + t * w i (p i)) (w i (p i)) 0 := fun i _ ↦ by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i (p i))).const_add (h i (p i))
      have hd := HasDerivAt.fun_finsetProd hlin
      simp_rw [γ, coordSegreMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine hd.congr_deriv ?_
      rw [coordSegreDifferential_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coordSegreMap_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self, smul_eq_mul, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), zero_mul, add_zero]
    have hγ_deriv : HasDerivAt γ (coordSegreDifferential ℝ κ h w) 0 := by
      let eP : ∀ p : ∀ i, κ i, (∀ i, κ i) → ℝ := fun p ↦ Pi.single p (1 : ℝ)
      have hγ_eq : γ = fun t ↦ ∑ p : ∀ i, κ i, γ t p • eP p := by
        ext t q
        simp [eP, Finset.sum_apply, Pi.single_apply]
      have hw_eq : coordSegreDifferential ℝ κ h w =
          ∑ p : ∀ i, κ i, coordSegreDifferential ℝ κ h w p • eP p := by
        ext q
        simp [eP, Finset.sum_apply, Pi.single_apply]
      rw [hγ_eq, hw_eq]
      exact HasDerivAt.fun_sum fun p _ ↦ (hγ_coord p).smul_const (eP p)
    rw [isTangentVectorAt_iff]
    exact ⟨γ, hγ_smooth.contDiffAt, by ext p; simp [γ], hγ_mem, hγ_deriv⟩
  refine (Submodule.eq_of_le_of_finrank_eq hsub ?_).symm
  have hsm_pt : IsSmoothPointOfDim (segreDim κ) (coordPuncturedSegre ℝ κ) (coordSegreMap ℝ κ h) :=
    isSmoothSubmanifold_coordPuncturedSegre κ _ (mem_coordPuncturedSegre_iff.mpr ⟨h, hh, rfl⟩)
  rw [hsm_pt.finrank_submanifoldTangentSpace]
  have hmap : LinearMap.range (coordSegreDifferential ℝ κ h) =
      (segreTangentSubspace ℝ (fun i ↦ κ i → ℝ) h).map (piFunEquiv (R := ℝ) κ).toLinearMap := by
    rw [coordSegreDifferential_def, segreTangentSubspace_def]
    exact LinearMap.range_comp _ _
  rw [hmap, LinearEquiv.finrank_map_eq, finrank_segreTangentSubspace hh, segreDim_def]
  simp

end SmoothTerracini

end PiTensorProduct
