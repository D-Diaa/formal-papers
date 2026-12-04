module

public import PaperLib.Geometry.Convex.ConeSubgroup.Pairing
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Monoid.FunOnFinite

/-!
# Dual Cones, Planar Salient Cones, and Cone Threshold Functionals

Convex dual cones under a continuous perfect pairing `B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ` on
finite-dimensional Hausdorff real topological vector spaces, cone biduality `(σᵛ)ᵛ = closure σ`,
characterization of `interior σᵛ`, equivalences between salience, dual solidity, and spanning,
compactness of dual-interior cross-sections and order intervals, the planar salient cone quadrant
representation theorem, and the cone threshold functional `γ`.

## Main declarations

- `PaperLib.ConeSubgroup.dualCone`, `PaperLib.ConeSubgroup.mem_dualCone_iff`,
  `PaperLib.ConeSubgroup.isClosed_dualCone`, `PaperLib.ConeSubgroup.dualCone_closure`: dual cone
  under a bilinear pairing and topological closure properties.
- `PaperLib.ConeSubgroup.IsSalientCone`, `PaperLib.ConeSubgroup.isSalientCone_iff_salient`,
  `PaperLib.ConeSubgroup.IsSolidCone`: salience (strong convexity) and full-dimensionality
  (solidity).
- `PaperLib.ConeSubgroup.dualCone_flip_dualCone_eq_closure`,
  `PaperLib.ConeSubgroup.dualCone_flip_dualCone_eq`, `PaperLib.ConeSubgroup.interior_dualCone_eq`,
  `PaperLib.ConeSubgroup.nonempty_interior_dualCone_iff_isSalientCone`,
  `PaperLib.ConeSubgroup.nonempty_interior_iff_isSolidCone`,
  `PaperLib.ConeSubgroup.nonempty_interior_iff_isSalientCone_dualCone`: cone biduality and interior
  equivalences.
- `PaperLib.ConeSubgroup.isCompact_coneSlice`,
  `PaperLib.ConeSubgroup.isCompact_dualCone_orderInterval`: compactness of cross-sections and order
  intervals.
- `PaperLib.ConeSubgroup.exists_planar_salient_cone_quadrant_equiv`: simultaneous linear
  homeomorphisms identifying a closed salient solid planar cone and its dual with the nonnegative
  quadrant.
- `PaperLib.ConeSubgroup.coneThreshold`, `PaperLib.ConeSubgroup.coneThreshold_zero`,
  `PaperLib.ConeSubgroup.coneThreshold_lt_top_and_mem_frontier`,
  `PaperLib.ConeSubgroup.coneThreshold_smul`, `PaperLib.ConeSubgroup.inv_coneThreshold_le_iff`,
  `PaperLib.ConeSubgroup.convex_inv_coneThreshold`,
  `PaperLib.ConeSubgroup.coneThreshold_ge_one_eq_orderInterval`,
  `PaperLib.ConeSubgroup.isCompact_coneThreshold_ge_one`: the cone threshold functional and its
  finiteness, frontier attainment, inverse homogeneity, reciprocal convexity, and compact
  superlevel sets.
-/

public section

namespace PaperLib.ConeSubgroup

section SalienceDef

variable {V : Type*} [AddCommGroup V]

/-- A subset `s ⊆ V` is a salient (strongly convex) cone if `s ∩ (-s) ⊆ {0}`. -/
def IsSalientCone (s : Set V) : Prop :=
  ∀ v ∈ s, -v ∈ s → v = 0

/-- Unfolding lemma for `IsSalientCone`. -/
theorem isSalientCone_def (s : Set V) :
    IsSalientCone s ↔ ∀ v ∈ s, -v ∈ s → v = 0 := by
  rfl

end SalienceDef

section DualConeBasics

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The dual cone of a subset `s ⊆ V` with respect to an `ℝ`-bilinear pairing
`B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ`, consisting of all `φ ∈ W` with `0 ≤ B v φ` for every `v ∈ s`. -/
def dualCone (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V) : PointedCone ℝ W :=
  PointedCone.dual B s

theorem mem_dualCone_iff (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V) (φ : W) :
    φ ∈ dualCone B s ↔ ∀ v ∈ s, 0 ≤ B v φ := by
  rfl

/-- Unfolding lemma for the carrier set of `dualCone B s`. -/
theorem dualCone_def (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V) :
    (dualCone B s : Set W) = { φ : W | ∀ v ∈ s, 0 ≤ B v φ } := by
  rfl

@[simp]
theorem dualCone_empty (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) : dualCone B ∅ = ⊤ := by
  exact PointedCone.dual_empty

@[simp]
theorem dualCone_zero (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) : dualCone B {0} = ⊤ := by
  exact PointedCone.dual_singleton_zero

@[gcongr]
theorem dualCone_anti (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) {s t : Set V} (h : t ⊆ s) :
    dualCone B s ≤ dualCone B t := by
  exact PointedCone.dual_anti h

/-- Every subset `s ⊆ V` is contained in its bidual cone `(sᵛ)ᵛ`. -/
theorem subset_dualCone_flip_dualCone (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V) :
    s ⊆ (dualCone B.flip (dualCone B s : Set W) : Set V) := by
  exact PointedCone.subset_dual_dual

/-- Under a continuous perfect pairing, `dualCone B s` is closed in `W`. -/
theorem isClosed_dualCone [TopologicalSpace V] [TopologicalSpace W]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B) (s : Set V) :
    IsClosed (dualCone B s : Set W) := by
  exact PointedCone.isClosed_dual fun _ ↦
    hB.continuous_uncurry.comp (continuous_const.prodMk continuous_id)

/-- Taking the topological closure of `s` does not change its dual cone. -/
theorem dualCone_closure [TopologicalSpace V] [TopologicalSpace W]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B) (s : Set V) :
    dualCone B (closure s) = dualCone B s := by
  refine le_antisymm (dualCone_anti B subset_closure) fun φ hφ v hv ↦ ?_
  have hcont : Continuous (fun u : V ↦ B u φ) :=
    hB.continuous_uncurry.comp (continuous_id.prodMk continuous_const)
  exact closure_minimal (fun _ hu ↦ hφ hu) (isClosed_Ici.preimage hcont) hv

/-- Equivalence between `IsSalientCone` and Mathlib's `ConvexCone.Salient` on a `PointedCone`. -/
theorem isSalientCone_iff_salient (C : PointedCone ℝ V) :
    IsSalientCone (C : Set V) ↔ (C : ConvexCone ℝ V).Salient := by
  constructor
  · intro hSal v hv hv0 hneg
    exact hv0 (hSal v hv hneg)
  · intro hSal v hv hneg
    by_contra hv0
    exact hSal v hv hv0 hneg

/-- A subset `s ⊆ V` is a solid (full-dimensional) cone if its `ℝ`-linear span is all of `V`. -/
def IsSolidCone (s : Set V) : Prop :=
  Submodule.span ℝ s = ⊤

/-- Unfolding lemma for `IsSolidCone`. -/
theorem isSolidCone_def (s : Set V) :
    IsSolidCone s ↔ Submodule.span ℝ s = ⊤ := by
  rfl

end DualConeBasics

section BidualityAndInterior

open scoped RealInnerProductSpace

variable {V W : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}

private lemma exists_euclidean_pairing_equiv
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (hB : ContinuousPerfectPairing B) :
    ∃ (eV : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V)
      (eW : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] W),
      ∀ x y, B (eV x) (eW y) = ⟪x, y⟫ := by
  obtain ⟨fV, fW, hfg⟩ := hB.exists_dualBasis_continuousLinearEquiv
  let eLp : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ]
      (Fin (Module.finrank ℝ V) → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)
  refine ⟨eLp.trans fV, eLp.trans fW, fun x y ↦ ?_⟩
  simp only [ContinuousLinearEquiv.trans_apply, hfg]
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [eLp, mul_comm]

private lemma exists_pairing_eq_one_right
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (hB : ContinuousPerfectPairing B) {v : V} (hv : v ≠ 0) :
    ∃ ψ : W, B v ψ = 1 := by
  obtain ⟨eV, eW, he⟩ := exists_euclidean_pairing_equiv hB
  let x := eV.symm v
  have hx : x ≠ 0 := fun hx0 ↦ hv (by simpa [x] using congrArg eV hx0)
  have hex : ∃ i, x.ofLp i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (PiLp.ext h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨eW (EuclideanSpace.single i (x.ofLp i)⁻¹), ?_⟩
  have hvx : v = eV x := (eV.apply_symm_apply v).symm
  rw [hvx, he, PiLp.inner_apply, Finset.sum_eq_single i]
  · dsimp [EuclideanSpace.single]
    simp [hi]
  · intro j _ hj
    dsimp [EuclideanSpace.single]
    simp [hj]
  · intro hi'; exact absurd (Finset.mem_univ i) hi'

private lemma isCompact_convexHull_euclidean {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Δ : Set (Fin (d + 1) → ℝ) :=
    { w : Fin (d + 1) → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 }
  have hsum_cont : ∀ s : Finset (Fin (d + 1)),
      Continuous (fun w : Fin (d + 1) → ℝ ↦ ∑ j ∈ s, w j) :=
    fun s ↦ Finset.induction_on s (by simp only [Finset.sum_empty]; fun_prop) fun a s ha ih ↦ by
      simp only [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  have hΔeq : Δ = (⋂ j : Fin (d + 1), (fun w : Fin (d + 1) → ℝ ↦ w j) ⁻¹' Set.Ici 0) ∩
      { w : Fin (d + 1) → ℝ | ∑ j, w j = 1 } := by
    ext w; simp [Δ]
  have hΔclosed : IsClosed Δ := by
    rw [hΔeq]
    exact (isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_apply j)).inter
      (isClosed_eq (hsum_cont Finset.univ) continuous_const)
  have hΔsub : Δ ⊆ Set.Icc (0 : Fin (d + 1) → ℝ) 1 := fun w hw ↦
    ⟨hw.1, fun j ↦ by
      rw [Pi.one_apply, ← hw.2]
      exact Finset.single_le_sum (fun i _ ↦ hw.1 i) (Finset.mem_univ j)⟩
  have hΔcomp : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔclosed hΔsub
  let _ : CompactSpace Δ := isCompact_iff_compactSpace.mp hΔcomp
  let S := Δ × (Fin (d + 1) → K)
  have hS : IsCompact (Set.univ : Set S) := isCompact_univ
  let f : S → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ∑ i : Fin (d + 1), p.1.1 i • (p.2 i : EuclideanSpace ℝ (Fin d))
  have hf_cont : ∀ s : Finset (Fin (d + 1)),
      Continuous (fun p : S ↦ ∑ i ∈ s, p.1.1 i • (p.2 i : EuclideanSpace ℝ (Fin d))) :=
    fun s ↦ Finset.induction_on s (by simp only [Finset.sum_empty]; fun_prop) fun a s ha ih ↦ by
      simp only [Finset.sum_insert ha]
      exact (((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd))).add ih
  have hf : Continuous f := hf_cont Finset.univ
  have heq : convexHull ℝ K = f '' Set.univ := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, hfin, z, w, hzK, haff, hwpos, hwsum, rfl⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hne_ι : Nonempty ι := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        simp at hwsum
      have hcard : Fintype.card ι ≤ d + 1 := by
        have h1 := haff.finrank_vectorSpan_add_one
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
            Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
        rw [finrank_euclideanSpace_fin] at h2
        omega
      let emb : ι ↪ Fin (d + 1) :=
        (Fintype.truncEquivFin ι).out.toEmbedding.trans (Fin.castLEEmb hcard)
      let w' : Fin (d + 1) → ℝ := fun j ↦
        if hj : ∃ i, emb i = j then w hj.choose else 0
      let z' : Fin (d + 1) → K := fun j ↦
        if hj : ∃ i, emb i = j then ⟨z hj.choose, hzK (Set.mem_range_self _)⟩ else ⟨k₀, hk₀⟩
      have hw'nonneg : ∀ j, 0 ≤ w' j := fun j ↦ by
        dsimp [w']; split_ifs with hj
        · exact (hwpos hj.choose).le
        · exact le_rfl
      have hnot_emb : ∀ j ∉ Finset.univ.map emb, w' j = 0 := fun j hj ↦ by
        rw [Finset.mem_map] at hj
        dsimp [w']; rw [dite_eq_right]
        rintro ⟨i, hi⟩; exact absurd ⟨i, Finset.mem_univ i, hi⟩ hj
      have hw'sum : ∑ j : Fin (d + 1), w' j = 1 := by
        have hsub : ∑ j ∈ Finset.univ.map emb, w' j = ∑ j : Fin (d + 1), w' j :=
          Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hnot_emb j hj
        rw [← hsub, Finset.sum_map]
        have hterm : ∀ i : ι, w' (emb i) = w i := fun i ↦ by
          have hex : ∃ i', emb i' = emb i := ⟨i, rfl⟩
          dsimp [w']; rw [dite_eq_left hex]; exact congrArg w (emb.injective hex.choose_spec)
        simp_rw [hterm]; exact hwsum
      refine ⟨⟨⟨w', hw'nonneg, hw'sum⟩, z'⟩, Set.mem_univ _, ?_⟩
      dsimp [f]
      have hsub : ∑ j ∈ Finset.univ.map emb, w' j • (z' j : EuclideanSpace ℝ (Fin d)) =
          ∑ j : Fin (d + 1), w' j • (z' j : EuclideanSpace ℝ (Fin d)) :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hnot_emb j hj]
      rw [← hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hex : ∃ i', emb i' = emb i := ⟨i, rfl⟩
      have hwi : w' (emb i) = w i := by
        dsimp [w']; rw [dite_eq_left hex]; exact congrArg w (emb.injective hex.choose_spec)
      have hzi : (z' (emb i) : EuclideanSpace ℝ (Fin d)) = z i := by
        dsimp [z']; rw [dite_eq_left hex]; exact congrArg z (emb.injective hex.choose_spec)
      rw [hwi, hzi]
    · rintro ⟨p, -, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ ↦ p.1.2.1 i) p.1.2.2
        (fun i _ ↦ subset_convexHull ℝ K (p.2 i).2)
  rw [heq]
  exact hS.image hf

private lemma eq_zero_of_preimage_inter_sphere_empty {d : ℕ}
    (eV : EuclideanSpace ℝ (Fin d) ≃L[ℝ] V) (C : PointedCone ℝ V)
    (hKempty : (eV ⁻¹' (C : Set V)) ∩ Metric.sphere 0 1 = ∅)
    {v : V} (hv : v ∈ (C : Set V)) :
    v = 0 := by
  by_contra hv0
  let x := eV.symm v
  have hx0 : x ≠ 0 := fun h ↦ hv0 (eV.symm.injective (h.trans (map_zero eV.symm).symm))
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have huC' : ‖x‖⁻¹ • x ∈ eV ⁻¹' (C : Set V) := by
    change eV (‖x‖⁻¹ • x) ∈ (C : Set V); rw [map_smul]
    exact C.smul_mem (inv_nonneg.mpr (norm_nonneg x)) (by simpa [x] using hv)
  have huS : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hnx]
  have huK : ‖x‖⁻¹ • x ∈ (eV ⁻¹' (C : Set V)) ∩ Metric.sphere 0 1 := ⟨huC', huS⟩
  rw [hKempty] at huK
  exact huK

/-- Cone biduality for a closed pointed cone: `(σᵛ)ᵛ = σ` as pointed cones. -/
theorem dualCone_flip_dualCone
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V)) :
    dualCone B.flip (dualCone B (C : Set V) : Set W) = C := by
  obtain ⟨eV, eW, he⟩ := exists_euclidean_pairing_equiv hB
  let d := Module.finrank ℝ V
  let P : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
    { toSubmodule := (C : PointedCone ℝ V).comap eV.toLinearMap
      isClosed' := hC.preimage eV.continuous }
  have hinner_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      y ∈ ProperCone.innerDual (P : Set (EuclideanSpace ℝ (Fin d))) ↔
        eW y ∈ dualCone B (C : Set V) := by
    intro y
    rw [ProperCone.mem_innerDual, mem_dualCone_iff]
    constructor
    · intro hy v hv
      have hmem : eV.symm v ∈ (P : Set (EuclideanSpace ℝ (Fin d))) := by
        change eV (eV.symm v) ∈ (C : Set V); simpa using hv
      have hvx : v = eV (eV.symm v) := (eV.apply_symm_apply v).symm
      rw [hvx, he]; exact hy hmem
    · intro hy x hx; rw [← he]; exact hy (eV x) hx
  ext v
  rw [mem_dualCone_iff]
  constructor
  · intro hv
    have hmem : eV.symm v ∈ ProperCone.innerDual
        (ProperCone.innerDual (P : Set (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) := by
      rw [ProperCone.mem_innerDual]
      intro y hy
      rw [real_inner_comm, ← he, eV.apply_symm_apply]
      exact hv (eW y) ((hinner_eq y).mp hy)
    rw [ProperCone.innerDual_innerDual] at hmem
    change eV (eV.symm v) ∈ C at hmem
    simpa using hmem
  · intro hv φ hφ; rw [LinearMap.flip_apply]; exact hφ hv

/-- Cone biduality for a closed pointed cone on underlying sets: `(σᵛ)ᵛ = σ`. -/
theorem dualCone_flip_dualCone_eq
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V)) :
    (dualCone B.flip (dualCone B (C : Set V) : Set W) : Set V) = (C : Set V) :=
  congrArg SetLike.coe (dualCone_flip_dualCone hB hC)

/-- Cone biduality for an arbitrary pointed cone: `(σᵛ)ᵛ = closure σ`. -/
theorem dualCone_flip_dualCone_eq_closure
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (hB : ContinuousPerfectPairing B)
    (C : PointedCone ℝ V) :
    (dualCone B.flip (dualCone B (C : Set V) : Set W) : Set V) = closure (C : Set V) := by
  have hcl : IsClosed ((C.closure : PointedCone ℝ V) : Set V) := isClosed_closure
  have h1 := dualCone_flip_dualCone_eq hB hcl
  rw [PointedCone.coe_closure, dualCone_closure hB] at h1
  exact h1

/-- Characterization of the topological interior of the dual cone `σᵛ` of a closed convex cone
`σ`: `φ ∈ interior σᵛ` if and only if `0 < B v φ` for every nonzero `v ∈ σ`. -/
theorem interior_dualCone_eq
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V)) :
    interior (dualCone B (C : Set V) : Set W) =
      { φ : W | ∀ v ∈ (C : Set V), v ≠ 0 → 0 < B v φ } := by
  ext φ
  constructor
  · intro hφ v hv hv0
    obtain ⟨ψ, hψ⟩ := exists_pairing_eq_one_right hB hv0
    have hnhds : (dualCone B (C : Set V) : Set W) ∈ nhds φ :=
      mem_interior_iff_mem_nhds.mp hφ
    have hcont : Continuous (fun t : ℝ ↦ φ - t • ψ) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hev : ∀ᶠ t : ℝ in nhds 0, φ - t • ψ ∈ (dualCone B (C : Set V) : Set W) :=
      hcont.tendsto' 0 φ (by simp) |>.eventually hnhds
    obtain ⟨ε, hε0, hε⟩ := Filter.eventually_iff_exists_mem.mp hev
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hε0
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      simp [Metric.mem_ball, abs_of_pos hδpos, half_lt_self hδpos]
    have hge := (hε (δ / 2) (hδ hmem)) hv
    simp only [map_sub, map_smul, smul_eq_mul, hψ, mul_one] at hge
    linarith [half_pos hδpos]
  · intro hstrict
    obtain ⟨eV, eW, he⟩ := exists_euclidean_pairing_equiv hB
    let d := Module.finrank ℝ V
    let C' : Set (EuclideanSpace ℝ (Fin d)) := eV ⁻¹' (C : Set V)
    have hC'closed : IsClosed C' := hC.preimage eV.continuous
    let y₀ : EuclideanSpace ℝ (Fin d) := eW.symm φ
    have hstrict' : ∀ x ∈ C', x ≠ 0 → 0 < ⟪x, y₀⟫ := by
      intro x hx hx0
      have hevx : eV x ≠ 0 := fun h ↦ hx0 (eV.injective (h.trans (map_zero eV).symm))
      have hpos := hstrict (eV x) hx hevx
      have hφy : φ = eW y₀ := (eW.apply_symm_apply φ).symm
      rw [hφy, he] at hpos; exact hpos
    let K : Set (EuclideanSpace ℝ (Fin d)) := C' ∩ Metric.sphere 0 1
    have hKcomp : IsCompact K := (isCompact_sphere 0 1).inter_left hC'closed
    rcases K.eq_empty_or_nonempty with hKempty | hKnonempty
    · have huniv : (dualCone B (C : Set V) : Set W) = Set.univ := by
        ext ψ; simp only [SetLike.mem_coe, mem_dualCone_iff, Set.mem_univ, iff_true]
        intro v hv
        rw [eq_zero_of_preimage_inter_sphere_empty eV C hKempty hv]
        simp
      rw [huniv, interior_univ]; exact Set.mem_univ φ
    · obtain ⟨x₀, hx₀K, hx₀min⟩ :=
        hKcomp.exists_isMinOn (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, y₀⟫) hKnonempty
          ((continuous_id (X := EuclideanSpace ℝ (Fin d))).inner continuous_const).continuousOn
      have hx₀ne : x₀ ≠ 0 := fun h0 ↦ by have hs := hx₀K.2; simp [h0] at hs
      set δ : ℝ := ⟪x₀, y₀⟫
      have hδpos : 0 < δ := hstrict' x₀ hx₀K.1 hx₀ne
      refine mem_interior.mpr ⟨eW '' Metric.ball y₀ δ, ?_,
        eW.toHomeomorph.isOpenMap _ Metric.isOpen_ball,
        ⟨y₀, Metric.mem_ball_self hδpos, eW.apply_symm_apply φ⟩⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_dualCone_iff]
      intro v hv
      let x := eV.symm v
      have hvx : v = eV x := (eV.apply_symm_apply v).symm
      rw [hvx, he]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hnxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u := ‖x‖⁻¹ • x
        have huC' : u ∈ C' := by
          change eV u ∈ (C : Set V); rw [map_smul]
          exact C.smul_mem (inv_nonneg.mpr hnxpos.le) (by simpa [x] using hv)
        have huS : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnxpos.ne']
        have hδle : δ ≤ ⟪u, y₀⟫ := hx₀min ⟨huC', huS⟩
        have hcs : ⟪u, y₀ - y⟫ ≤ ‖u‖ * ‖y₀ - y‖ := real_inner_le_norm u (y₀ - y)
        have hunorm : ‖u‖ = 1 := by simpa [dist_zero_right] using huS
        rw [hunorm, one_mul, ← dist_eq_norm, dist_comm] at hcs
        rw [Metric.mem_ball] at hy
        have huy : 0 < ⟪u, y⟫ := by rw [inner_sub_right] at hcs; linarith
        have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnxpos.ne']
        rw [hxu, real_inner_smul_left]
        exact mul_nonneg hnxpos.le huy.le

/-- For a closed pointed cone `C`, `interior (dualCone B C)` is nonempty if and only if `C` is
salient (`C ∩ (-C) = {0}`). -/
theorem nonempty_interior_dualCone_iff_isSalientCone
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V)) :
    (interior (dualCone B (C : Set V) : Set W)).Nonempty ↔ IsSalientCone (C : Set V) := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ v hv hneg
    rw [interior_dualCone_eq hB hC] at hφ
    by_contra hv0
    have h1 := hφ v hv hv0
    have h2 := hφ (-v) hneg (neg_ne_zero.mpr hv0)
    rw [map_neg, LinearMap.neg_apply] at h2; linarith
  · intro hSal
    obtain ⟨eV, eW, he⟩ := exists_euclidean_pairing_equiv hB
    let d := Module.finrank ℝ V
    let C' : Set (EuclideanSpace ℝ (Fin d)) := eV ⁻¹' (C : Set V)
    have hC'closed : IsClosed C' := hC.preimage eV.continuous
    let K : Set (EuclideanSpace ℝ (Fin d)) := C' ∩ Metric.sphere 0 1
    have hKcomp : IsCompact K := (isCompact_sphere 0 1).inter_left hC'closed
    rcases K.eq_empty_or_nonempty with hKempty | _
    · refine ⟨0, ?_⟩
      rw [interior_dualCone_eq hB hC]
      intro v hv hv0
      exact absurd (eq_zero_of_preimage_inter_sphere_empty eV C hKempty hv) hv0
    · have hHcomp : IsCompact (convexHull ℝ K) := isCompact_convexHull_euclidean hKcomp
      have hHclosed : IsClosed (convexHull ℝ K) := hHcomp.isClosed
      have hHconv : Convex ℝ (convexHull ℝ K) := convex_convexHull ℝ K
      have h0not : (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ K := by
        intro h0
        obtain ⟨ι, hfin, z, w, hzK, _, hwpos, hwsum, hcomb⟩ :=
          eq_pos_convex_span_of_mem_convexHull h0
        have hne_ι : Nonempty ι := by
          by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hwsum
        obtain ⟨i₀⟩ := hne_ι
        have hzC' : ∀ i, z i ∈ C' := fun i ↦ (hzK (Set.mem_range_self i)).1
        have hterm₀ : eV (w i₀ • z i₀) ∈ (C : Set V) := by
          rw [map_smul]; exact C.smul_mem (hwpos i₀).le (hzC' i₀)
        have hsum_mem : eV (∑ i ∈ Finset.univ.erase i₀, w i • z i) ∈ (C : Set V) := by
          rw [map_sum]; refine Submodule.sum_mem C fun i _ ↦ ?_
          rw [map_smul]; exact C.smul_mem (hwpos i).le (hzC' i)
        have hneg_eq : -(eV (w i₀ • z i₀)) = eV (∑ i ∈ Finset.univ.erase i₀, w i • z i) := by
          rw [← map_neg]; congr 1
          have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ w i • z i) (Finset.mem_univ i₀)
          rw [hcomb] at hadd; exact neg_eq_of_add_eq_zero_right hadd
        have hzero_vec : eV (w i₀ • z i₀) = 0 := hSal _ hterm₀ (hneg_eq ▸ hsum_mem)
        have hwi0 : w i₀ • z i₀ = 0 := eV.injective (hzero_vec.trans (map_zero eV).symm)
        have hzi0 : z i₀ = 0 := (smul_eq_zero.mp hwi0).resolve_left (hwpos i₀).ne'
        have hsphere := (hzK (Set.mem_range_self i₀)).2
        simp [hzi0] at hsphere
      obtain ⟨f, u, hfu₀, hfuH⟩ := geometric_hahn_banach_point_closed hHconv hHclosed h0not
      have hupos : 0 < u := by simpa using hfu₀
      let y₀ : EuclideanSpace ℝ (Fin d) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
      refine ⟨eW y₀, ?_⟩
      rw [interior_dualCone_eq hB hC]
      intro v hv hv0
      let x := eV.symm v
      have hvx : v = eV x := (eV.apply_symm_apply v).symm
      rw [hvx, he]
      have hx0 : x ≠ 0 := fun h ↦ hv0 (by rw [hvx, h, map_zero])
      have hnxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u_vec := ‖x‖⁻¹ • x
      have huC' : u_vec ∈ C' := by
        change eV u_vec ∈ (C : Set V); rw [map_smul]
        exact C.smul_mem (inv_nonneg.mpr hnxpos.le) (by simpa [x] using hv)
      have huS : u_vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [u_vec, norm_smul, inv_mul_cancel₀ hnxpos.ne']
      have huH : u_vec ∈ convexHull ℝ K := subset_convexHull ℝ K ⟨huC', huS⟩
      have hinner_u : 0 < ⟪u_vec, y₀⟫ := by
        rw [real_inner_comm, show ⟪y₀, u_vec⟫ = f u_vec by
          simp [y₀, InnerProductSpace.toDual_symm_apply]]
        exact hupos.trans (hfuH u_vec huH)
      have hxu : x = ‖x‖ • u_vec := by simp [u_vec, smul_smul, mul_inv_cancel₀ hnxpos.ne']
      rw [hxu, real_inner_smul_left]
      exact mul_pos hnxpos hinner_u

/-- A pointed cone `C` in a finite-dimensional Hausdorff real TVS has nonempty interior if and only
if it spans `V` (`IsSolidCone C`). -/
theorem nonempty_interior_iff_isSolidCone
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (C : PointedCone ℝ V) :
    (interior (C : Set V)).Nonempty ↔ IsSolidCone (C : Set V) := by
  constructor
  · rintro ⟨u, hu⟩
    rw [isSolidCone_def, eq_top_iff]
    rintro v -
    have hnhds : (C : Set V) ∈ nhds u := mem_interior_iff_mem_nhds.mp hu
    have hcont : Continuous (fun t : ℝ ↦ u + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev : ∀ᶠ t : ℝ in nhds 0, u + t • v ∈ (C : Set V) :=
      hcont.tendsto' 0 u (by simp) |>.eventually hnhds
    obtain ⟨ε, hε0, hε⟩ := Filter.eventually_iff_exists_mem.mp hev
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hε0
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      simp [Metric.mem_ball, abs_of_pos hδpos, half_lt_self hδpos]
    have hstep : u + (δ / 2) • v ∈ (C : Set V) := hε (δ / 2) (hδ hmem)
    have hdiff : (δ / 2) • v ∈ Submodule.span ℝ (C : Set V) := by
      simpa using Submodule.sub_mem (Submodule.span ℝ (C : Set V))
        (Submodule.subset_span hstep) (Submodule.subset_span (interior_subset hu))
    have hsmul := (Submodule.span ℝ (C : Set V)).smul_mem (δ / 2)⁻¹ hdiff
    rw [smul_smul, inv_mul_cancel₀ (half_pos hδpos).ne', one_smul] at hsmul
    exact hsmul
  · intro hSol
    rw [isSolidCone_def] at hSol
    obtain ⟨s, hsC, hsspan, hsli⟩ := exists_linearIndependent ℝ (C : Set V)
    rw [hSol] at hsspan
    have hfin : s.Finite := hsli.setFinite
    let _ : Fintype s := hfin.fintype
    have hrange_span : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : s → V)) := by
      rw [Subtype.range_coe, hsspan]
    let b : Module.Basis s ℝ V := Module.Basis.mk hsli hrange_span
    let U : Set V := { v : V | ∀ i : s, 0 < b.repr v i }
    have hUopen : IsOpen U := by
      have heq : U = b.equivFun ⁻¹' Set.pi Set.univ (fun _ ↦ Set.Ioi 0) := by
        ext v; simp [U, Module.Basis.equivFun_apply]
      rw [heq]
      exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).preimage
        b.equivFun.toContinuousLinearEquiv.continuous
    have hUsub : U ⊆ (C : Set V) := by
      intro v hv
      rw [← b.sum_repr v]
      refine Submodule.sum_mem C fun i _ ↦ C.smul_mem (hv i).le ?_
      rw [Module.Basis.mk_apply hsli hrange_span i]; exact hsC i.2
    refine ⟨∑ i : s, b i, mem_interior.mpr ⟨U, hUsub, hUopen, fun i ↦ ?_⟩⟩
    change 0 < b.repr (∑ j : s, b j) i; simp

/-- For a closed pointed cone `C`, `interior C` is nonempty if and only if `dualCone B C` is
salient. -/
theorem nonempty_interior_iff_isSalientCone_dualCone
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V)) :
    (interior (C : Set V)).Nonempty ↔ IsSalientCone (dualCone B (C : Set V) : Set W) := by
  have heq := dualCone_flip_dualCone_eq hB hC
  have hiff :=
    nonempty_interior_dualCone_iff_isSalientCone hB.flip (isClosed_dualCone hB (C : Set V))
  rw [heq] at hiff
  exact hiff

/-- For a closed pointed cone `C` and any `ψ₀ ∈ interior (dualCone B C)`, the cross-section
`{ v ∈ C | B v ψ₀ = 1 }` is compact. -/
theorem isCompact_coneSlice
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V))
    {ψ₀ : W} (hψ₀ : ψ₀ ∈ interior (dualCone B (C : Set V) : Set W)) :
    IsCompact { v ∈ (C : Set V) | B v ψ₀ = 1 } := by
  have hSclosed : IsClosed { v ∈ (C : Set V) | B v ψ₀ = 1 } :=
    hC.inter (isClosed_eq (hB.continuous_left ψ₀) continuous_const)
  obtain ⟨eV, eW, he⟩ := exists_euclidean_pairing_equiv hB
  let d := Module.finrank ℝ V
  let C' : Set (EuclideanSpace ℝ (Fin d)) := eV ⁻¹' (C : Set V)
  have hC'closed : IsClosed C' := hC.preimage eV.continuous
  let y₀ : EuclideanSpace ℝ (Fin d) := eW.symm ψ₀
  rw [interior_dualCone_eq hB hC] at hψ₀
  have hstrict' : ∀ x ∈ C', x ≠ 0 → 0 < ⟪x, y₀⟫ := by
    intro x hx hx0
    have hevx : eV x ≠ 0 := fun h ↦ hx0 (eV.injective (h.trans (map_zero eV).symm))
    have hpos := hψ₀ (eV x) hx hevx
    have hψy : ψ₀ = eW y₀ := (eW.apply_symm_apply ψ₀).symm
    rw [hψy, he] at hpos; exact hpos
  let K : Set (EuclideanSpace ℝ (Fin d)) := C' ∩ Metric.sphere 0 1
  have hKcomp : IsCompact K := (isCompact_sphere 0 1).inter_left hC'closed
  rcases K.eq_empty_or_nonempty with hKempty | hKnonempty
  · have hemp : { v ∈ (C : Set V) | B v ψ₀ = 1 } = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hv hBv
      rw [eq_zero_of_preimage_inter_sphere_empty eV C hKempty hv] at hBv
      simp at hBv
    rw [hemp]; exact isCompact_empty
  · obtain ⟨x₀, hx₀K, hx₀min⟩ :=
      hKcomp.exists_isMinOn (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, y₀⟫) hKnonempty
        ((continuous_id (X := EuclideanSpace ℝ (Fin d))).inner continuous_const).continuousOn
    have hx₀ne : x₀ ≠ 0 := fun h0 ↦ by have hs := hx₀K.2; simp [h0] at hs
    set δ : ℝ := ⟪x₀, y₀⟫
    have hδpos : 0 < δ := hstrict' x₀ hx₀K.1 hx₀ne
    let S' : Set (EuclideanSpace ℝ (Fin d)) := eV ⁻¹' { v ∈ (C : Set V) | B v ψ₀ = 1 }
    have hS'closed : IsClosed S' := hSclosed.preimage eV.continuous
    have hS'sub : S' ⊆ Metric.closedBall 0 δ⁻¹ := by
      intro x hx; obtain ⟨hxC, hx1⟩ := hx
      have hψy : ψ₀ = eW y₀ := (eW.apply_symm_apply ψ₀).symm
      rw [hψy, he] at hx1
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
      have hnxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u := ‖x‖⁻¹ • x
      have huC' : u ∈ C' := by
        change eV u ∈ (C : Set V); rw [map_smul]
        exact C.smul_mem (inv_nonneg.mpr hnxpos.le) hxC
      have huS : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnxpos.ne']
      have hδle : δ ≤ ⟪u, y₀⟫ := hx₀min ⟨huC', huS⟩
      have hinner_u : ⟪u, y₀⟫ = ‖x‖⁻¹ := by simp [u, real_inner_smul_left, hx1]
      rw [hinner_u] at hδle; rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_inv_comm₀ hδpos hnxpos).mp hδle
    have hS'comp : IsCompact S' :=
      (isCompact_closedBall 0 δ⁻¹).of_isClosed_subset hS'closed hS'sub
    rw [← Set.image_preimage_eq { v ∈ (C : Set V) | B v ψ₀ = 1 } eV.surjective]
    exact hS'comp.image eV.continuous

/-- For a closed pointed cone `C` with nonempty interior, every order interval
`dualCone B C ∩ (ψ - dualCone B C)` is compact. -/
theorem isCompact_dualCone_orderInterval
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V)) (hint : (interior (C : Set V)).Nonempty)
    (ψ : W) :
    IsCompact ((dualCone B (C : Set V) : Set W) ∩
      { φ : W | ψ - φ ∈ dualCone B (C : Set V) }) := by
  have hDclosed : IsClosed (dualCone B (C : Set V) : Set W) := isClosed_dualCone hB (C : Set V)
  have hIclosed : IsClosed ((dualCone B (C : Set V) : Set W) ∩
      { φ : W | ψ - φ ∈ dualCone B (C : Set V) }) :=
    hDclosed.inter (hDclosed.preimage (continuous_const.sub continuous_id))
  have hSal : IsSalientCone (dualCone B (C : Set V) : Set W) :=
    (nonempty_interior_iff_isSalientCone_dualCone hB hC).mp hint
  obtain ⟨_, eW, _⟩ := exists_euclidean_pairing_equiv hB
  let d := Module.finrank ℝ V
  let D' : Set (EuclideanSpace ℝ (Fin d)) := eW ⁻¹' (dualCone B (C : Set V) : Set W)
  have hD'closed : IsClosed D' := hDclosed.preimage eW.continuous
  let yψ : EuclideanSpace ℝ (Fin d) := eW.symm ψ
  let I' : Set (EuclideanSpace ℝ (Fin d)) :=
    eW ⁻¹' ((dualCone B (C : Set V) : Set W) ∩ { φ : W | ψ - φ ∈ dualCone B (C : Set V) })
  have hI'closed : IsClosed I' := hIclosed.preimage eW.continuous
  have hI'bdd : Bornology.IsBounded I' := by
    by_contra hunbdd
    have hnot_sub : ∀ n : ℕ, ¬ I' ⊆ Metric.closedBall 0 (n + 1 : ℝ) :=
      fun n hsub ↦ hunbdd (Metric.isBounded_closedBall.subset hsub)
    choose x hxI hxnorm using fun n : ℕ ↦ Set.not_subset.mp (hnot_sub n)
    have hnpos : ∀ n : ℕ, (n + 1 : ℝ) < ‖x n‖ := fun n ↦ by
      have h1 := hxnorm n; rw [Metric.mem_closedBall, dist_zero_right, not_le] at h1; exact h1
    have hnne : ∀ n : ℕ, ‖x n‖ ≠ 0 :=
      fun n ↦ ((by positivity : (0 : ℝ) < n + 1).trans (hnpos n)).ne'
    let u : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ ‖x n‖⁻¹ • x n
    have huS : ∀ n : ℕ, u n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun n ↦ by
      simp [u, norm_smul, inv_mul_cancel₀ (hnne n)]
    obtain ⟨u₀, _, φ_sub, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).tendsto_subseq huS
    have huD' : ∀ n : ℕ, u n ∈ D' := fun n ↦ by
      change eW (‖x n‖⁻¹ • x n) ∈ (dualCone B (C : Set V) : Set W); rw [map_smul]
      exact (dualCone B (C : Set V)).smul_mem (inv_nonneg.mpr (norm_nonneg (x n))) (hxI n).1
    have hu₀D' : u₀ ∈ D' :=
      hD'closed.mem_of_tendsto hφ_tendsto (Filter.Eventually.of_forall fun k ↦ huD' _)
    have hneg_tendsto :
        Filter.Tendsto (fun k ↦ ‖x (φ_sub k)‖⁻¹ • yψ - u (φ_sub k)) Filter.atTop (nhds (-u₀)) := by
      have hinv_lim : Filter.Tendsto (fun k ↦ ‖x (φ_sub k)‖⁻¹) Filter.atTop (nhds 0) := by
        refine tendsto_inv_atTop_zero.comp ?_
        refine Filter.tendsto_atTop_mono (fun k ↦ (hnpos (φ_sub k)).le) ?_
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp
          hφ_mono.tendsto_atTop
      simpa using (hinv_lim.smul_const yψ).sub hφ_tendsto
    have hneg_mem : ∀ n : ℕ, ‖x n‖⁻¹ • yψ - u n ∈ D' := fun n ↦ by
      have hscaled :=
        (dualCone B (C : Set V)).smul_mem (inv_nonneg.mpr (norm_nonneg (x n))) (hxI n).2
      change eW (‖x n‖⁻¹ • yψ - ‖x n‖⁻¹ • x n) ∈ (dualCone B (C : Set V) : Set W)
      rw [eW.map_sub, eW.map_smul, eW.map_smul, eW.apply_symm_apply]
      rw [smul_sub] at hscaled
      exact hscaled
    have hnegu₀D' : -u₀ ∈ D' :=
      hD'closed.mem_of_tendsto hneg_tendsto (Filter.Eventually.of_forall fun k ↦ hneg_mem _)
    have hnegu₀W : -(eW u₀) ∈ (dualCone B (C : Set V) : Set W) := by
      rw [← map_neg]; exact hnegu₀D'
    have hu₀0 : u₀ = 0 :=
      eW.injective ((hSal (eW u₀) hu₀D' hnegu₀W).trans (map_zero eW).symm)
    have hu₀S' : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).isClosed.mem_of_tendsto hφ_tendsto
        (Filter.Eventually.of_forall fun k ↦ huS _)
    simp [hu₀0] at hu₀S'
  have hI'comp : IsCompact I' :=
    (Metric.isCompact_iff_isClosed_bounded).mpr ⟨hI'closed, hI'bdd⟩
  rw [← Set.image_preimage_eq ((dualCone B (C : Set V) : Set W) ∩
    { φ : W | ψ - φ ∈ dualCone B (C : Set V) }) eW.surjective]
  exact hI'comp.image eW.continuous

end BidualityAndInterior

section PlanarQuadrant

variable {V W : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}

/-- Planar salient cone quadrant representation: any closed, salient, full-dimensional convex cone
`C` in a `2`-dimensional Hausdorff real TVS admits simultaneous linear homeomorphisms
`eV : V ≃L[ℝ] (Fin 2 → ℝ)` and `eW : W ≃L[ℝ] (Fin 2 → ℝ)` intertwining `B` with the standard
inner product and mapping both `C` and `dualCone B C` onto the nonnegative quadrant `ℝ≥0²`. -/
theorem exists_planar_salient_cone_quadrant_equiv
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    (hB : ContinuousPerfectPairing B) (hdim : Module.finrank ℝ V = 2)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V))
    (hSal : IsSalientCone (C : Set V)) (hSol : IsSolidCone (C : Set V)) :
    ∃ (eV : V ≃L[ℝ] (Fin 2 → ℝ)) (eW : W ≃L[ℝ] (Fin 2 → ℝ)),
      (∀ v φ, B v φ = eV v 0 * eW φ 0 + eV v 1 * eW φ 1) ∧
      eV '' (C : Set V) = { x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 } ∧
      eW '' (dualCone B (C : Set V) : Set W) = { y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 } := by
  obtain ⟨ψ₀, hψ₀⟩ := (nonempty_interior_dualCone_iff_isSalientCone hB hC).mpr hSal
  have hψ₀' := hψ₀
  rw [interior_dualCone_eq hB hC] at hψ₀'
  rw [isSolidCone_def] at hSol
  obtain ⟨s, hsC, hsspan, hsli⟩ := exists_linearIndependent ℝ (C : Set V)
  rw [hSol] at hsspan
  have hfin : s.Finite := hsli.setFinite
  let _ : Fintype s := hfin.fintype
  have hrange_span : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : s → V)) := by
    rw [Subtype.range_coe, hsspan]
  let b₀ : Module.Basis s ℝ V := Module.Basis.mk hsli hrange_span
  have hcards : Fintype.card s = 2 := by
    rw [← Module.finrank_eq_card_basis b₀, hdim]
  let es : Fin 2 ≃ s := (Fintype.equivFinOfCardEq hcards).symm
  let u₁ : V := b₀ (es 0)
  let u₂ : V := b₀ (es 1)
  have hu₁C : u₁ ∈ (C : Set V) := by
    have h1 := Module.Basis.mk_apply hsli hrange_span (es 0)
    rw [show u₁ = b₀ (es 0) from rfl, h1]; exact hsC (es 0).2
  have hu₂C : u₂ ∈ (C : Set V) := by
    have h1 := Module.Basis.mk_apply hsli hrange_span (es 1)
    rw [show u₂ = b₀ (es 1) from rfl, h1]; exact hsC (es 1).2
  have hBu₁ : 0 < B u₁ ψ₀ := hψ₀' u₁ hu₁C (b₀.ne_zero (es 0))
  have hBu₂ : 0 < B u₂ ψ₀ := hψ₀' u₂ hu₂C (b₀.ne_zero (es 1))
  let w₀ : V := (B u₁ ψ₀)⁻¹ • u₁
  have hw₀C : w₀ ∈ (C : Set V) := C.smul_mem (inv_nonneg.mpr hBu₁.le) hu₁C
  have hBw₀ : B w₀ ψ₀ = 1 := by simp [w₀, map_smul, inv_mul_cancel₀ hBu₁.ne']
  let K : Submodule ℝ V := LinearMap.ker (B.flip ψ₀)
  have hrange : LinearMap.range (B.flip ψ₀) = ⊤ := by
    rw [eq_top_iff]; rintro r -
    exact ⟨r • w₀, by simp [LinearMap.flip_apply, map_smul, hBw₀]⟩
  have hKdim : Module.finrank ℝ K = 1 := by
    change Module.finrank ℝ (LinearMap.ker (B.flip ψ₀)) = 1
    have hrk := LinearMap.finrank_range_add_finrank_ker (B.flip ψ₀)
    rw [hrange, finrank_top ℝ ℝ, Module.finrank_self ℝ, hdim] at hrk
    omega
  have hKne : K ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hKdim; omega
  obtain ⟨e, heK, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  have hKspan : Submodule.span ℝ {e} = K := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heK)) ?_
    rw [finrank_span_singleton he0, hKdim]
  have hslice_param : ∀ v : V, B v ψ₀ = 1 → ∃ t : ℝ, v = w₀ + t • e := by
    intro v hv
    have hdiff : v - w₀ ∈ K := by
      change B.flip ψ₀ (v - w₀) = 0; simp [LinearMap.flip_apply, hv, hBw₀]
    rw [← hKspan, Submodule.mem_span_singleton] at hdiff
    obtain ⟨t, ht⟩ := hdiff
    exact ⟨t, eq_add_of_sub_eq' ht.symm⟩
  obtain ⟨η, hBη⟩ := exists_pairing_eq_one_right hB he0
  let α : ℝ → V := fun t ↦ w₀ + t • e
  let S : Set V := { v ∈ (C : Set V) | B v ψ₀ = 1 }
  let I : Set ℝ := α ⁻¹' S
  have hScomp : IsCompact S := isCompact_coneSlice hB hC hψ₀
  let π : V → ℝ := fun v ↦ B v η - B w₀ η
  have hIeq : I = π '' S := by
    ext t; constructor
    · intro ht; exact ⟨α t, ht, by simp [π, α, map_add, map_smul, hBη]⟩
    · rintro ⟨v, hvS, rfl⟩
      obtain ⟨s', hs'⟩ := hslice_param v hvS.2
      have hts : π v = s' := by simp [π, hs', map_add, map_smul, hBη]
      rw [hts]; change α s' ∈ S; simpa [α, ← hs'] using hvS
  have hIcomp : IsCompact I := by
    rw [hIeq]; exact hScomp.image ((hB.continuous_left η).sub continuous_const)
  have hIconv : Convex ℝ I := by
    have hSconv : Convex ℝ S := by
      change Convex ℝ ((C : Set V) ∩ { v : V | B v ψ₀ = 1 })
      refine C.convex.inter fun x hx y hy a b _ _ hab ↦ ?_
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      simp [map_add, map_smul, hx, hy, hab]
    let αAff : ℝ →ᵃ[ℝ] V :=
      { toFun := α
        linear := LinearMap.toSpanSingleton ℝ V e
        map_vadd' := fun p v ↦ by
          simp only [α, vadd_eq_add, LinearMap.toSpanSingleton_apply, add_smul]; abel }
    exact hSconv.affine_preimage αAff
  have hp₁S : (B u₁ ψ₀)⁻¹ • u₁ ∈ S := ⟨hw₀C, hBw₀⟩
  have hp₂S : (B u₂ ψ₀)⁻¹ • u₂ ∈ S :=
    ⟨C.smul_mem (inv_nonneg.mpr hBu₂.le) hu₂C, by simp [map_smul, inv_mul_cancel₀ hBu₂.ne']⟩
  obtain ⟨t₁, ht₁eq⟩ := hslice_param _ hp₁S.2
  obtain ⟨t₂, ht₂eq⟩ := hslice_param _ hp₂S.2
  have ht₁I : t₁ ∈ I := by change α t₁ ∈ S; simpa [α, ← ht₁eq] using hp₁S
  have ht₂I : t₂ ∈ I := by change α t₂ ∈ S; simpa [α, ← ht₂eq] using hp₂S
  have ht₁₂ : t₁ ≠ t₂ := by
    classical
    intro heq
    have hp12 : (B u₁ ψ₀)⁻¹ • u₁ = (B u₂ ψ₀)⁻¹ • u₂ := by rw [ht₁eq, ht₂eq, heq]
    have hlin : (B u₁ ψ₀)⁻¹ • b₀ (es 0) - (B u₂ ψ₀)⁻¹ • b₀ (es 1) = 0 := sub_eq_zero.mpr hp12
    have hc0 : (B u₁ ψ₀)⁻¹ = 0 := by
      have h0 := Fintype.linearIndependent_iff.mp b₀.linearIndependent
        (fun i ↦ if i = es 0 then (B u₁ ψ₀)⁻¹ else if i = es 1 then -(B u₂ ψ₀)⁻¹ else 0)
        ?_ (es 0)
      · simpa using h0
      · have hne01 : es 0 ≠ es 1 := fun h ↦ absurd (es.injective h) (by decide)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (es 0))]
        rw [Finset.sum_eq_single (es 1)]
        · simp only [Fin.isValue, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, one_ne_zero,
            neg_smul] at hlin ⊢
          rw [← sub_eq_add_neg]
          exact hlin
        · intro j hj hne1; simp [(Finset.mem_erase.mp hj).1, hne1]
        · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩) hmem
    exact inv_ne_zero hBu₁.ne' hc0
  set a : ℝ := sInf I
  set b : ℝ := sSup I
  have haI : a ∈ I := hIcomp.isClosed.csInf_mem ⟨t₁, ht₁I⟩ hIcomp.bddBelow
  have hbI : b ∈ I := hIcomp.isClosed.csSup_mem ⟨t₁, ht₁I⟩ hIcomp.bddAbove
  have hab_lt : a < b := by
    rcases lt_or_gt_of_ne ht₁₂ with hlt | hgt
    · exact (csInf_le hIcomp.bddBelow ht₁I).trans_lt (hlt.trans_le (le_csSup hIcomp.bddAbove ht₂I))
    · exact (csInf_le hIcomp.bddBelow ht₂I).trans_lt (hgt.trans_le (le_csSup hIcomp.bddAbove ht₁I))
  have hI_icc : I = Set.Icc a b := by
    ext t; constructor
    · intro ht; exact ⟨csInf_le hIcomp.bddBelow ht, le_csSup hIcomp.bddAbove ht⟩
    · rintro ⟨hat, htb⟩; exact hIconv.ordConnected.out haI hbI ⟨hat, htb⟩
  let v₀ : V := α a
  let v₁ : V := α b
  have hv₀S : v₀ ∈ S := haI
  have hv₁S : v₁ ∈ S := hbI
  have hli_v : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hpair0 : B (c 0 • v₀ + c 1 • v₁) ψ₀ = 0 := by simp [hc]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hv₀S.2, hv₁S.2, mul_one] at hpair0
    have hc1 : c 1 = -c 0 := by linarith
    rw [hc1] at hc
    have heq0 : (c 0 * (a - b)) • e = 0 := by
      have hdiff : v₀ - v₁ = (a - b) • e := by
        simp only [v₀, v₁, α]; rw [add_sub_add_left_eq_sub, ← sub_smul]
      calc (c 0 * (a - b)) • e = c 0 • (v₀ - v₁) := by rw [hdiff, mul_smul]
        _ = c 0 • v₀ + (-c 0) • v₁ := by rw [smul_sub, neg_smul, sub_eq_add_neg]
        _ = 0 := hc
    have hc0 : c 0 = 0 :=
      ((smul_eq_zero.mp heq0).resolve_right he0 |> mul_eq_zero.mp).resolve_right
        (sub_ne_zero.mpr hab_lt.ne)
    intro i; fin_cases i
    · exact hc0
    · simp [hc1, hc0]
  let bV : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hli_v (by simp [hdim])
  have hbV0 : bV 0 = v₀ := by simp [bV]
  have hbV1 : bV 1 = v₁ := by simp [bV]
  let eV : V ≃L[ℝ] (Fin 2 → ℝ) := bV.equivFun.toContinuousLinearEquiv
  let bDual : Module.Basis (Fin 2) ℝ (Module.Dual ℝ V) := bV.dualBasis
  let bW : Module.Basis (Fin 2) ℝ W := bDual.map hB.toDualRight.symm
  let eW : W ≃L[ℝ] (Fin 2 → ℝ) := bW.equivFun.toContinuousLinearEquiv
  have hpair_coord : ∀ v φ, B v φ = eV v 0 * eW φ 0 + eV v 1 * eW φ 1 := by
    intro v φ
    have hv_exp : v = eV v 0 • bV 0 + eV v 1 • bV 1 := by
      have h := bV.sum_repr v; rw [Fin.sum_univ_two] at h
      simpa [eV, Module.Basis.equivFun_apply] using h.symm
    have hφ_exp : φ = eW φ 0 • bW 0 + eW φ 1 • bW 1 := by
      have h := bW.sum_repr φ; rw [Fin.sum_univ_two] at h
      simpa [eW, Module.Basis.equivFun_apply] using h.symm
    have hij : ∀ i j : Fin 2, B (bV i) (bW j) = if i = j then 1 else 0 := fun i j ↦ by
      rw [← hB.toDualRight_apply]
      simp [bW, bDual, Finsupp.single_apply]
    conv_lhs => rw [hv_exp, hφ_exp]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hij]
    simp only [zero_ne_one, one_ne_zero, ↓reduceIte]
    ring
  have heVC : eV '' (C : Set V) = { x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 } := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hrpos : 0 < B v ψ₀ := hψ₀' v hv hv0
        have hpS : (B v ψ₀)⁻¹ • v ∈ S :=
          ⟨C.smul_mem (inv_nonneg.mpr hrpos.le) hv, by simp [map_smul, inv_mul_cancel₀ hrpos.ne']⟩
        obtain ⟨t, hteq⟩ := hslice_param _ hpS.2
        have htI : t ∈ I := by change α t ∈ S; simpa [α, ← hteq] using hpS
        rw [hI_icc] at htI
        let θ : ℝ := (t - a) / (b - a)
        have hba : 0 < b - a := sub_pos.mpr hab_lt
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr htI.1) hba.le
        have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right htI.2 a)
        have hp_combo : (B v ψ₀)⁻¹ • v = (1 - θ) • bV 0 + θ • bV 1 := by
          rw [hbV0, hbV1, hteq]; simp only [α, v₀, v₁]
          have hcoeff : (1 - θ) * a + θ * b = t := by dsimp [θ]; field_simp [hba.ne']; ring
          calc w₀ + t • e = ((1 - θ) + θ) • w₀ + ((1 - θ) * a + θ * b) • e := by simp [hcoeff]
            _ = (1 - θ) • (w₀ + a • e) + θ • (w₀ + b • e) := by
                rw [add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul]; abel
        have hv_combo : v = (B v ψ₀ * (1 - θ)) • bV 0 + (B v ψ₀ * θ) • bV 1 := by
          calc v = B v ψ₀ • ((B v ψ₀)⁻¹ • v) := by simp [smul_smul, mul_inv_cancel₀ hrpos.ne']
            _ = (B v ψ₀ * (1 - θ)) • bV 0 + (B v ψ₀ * θ) • bV 1 := by
                rw [hp_combo, smul_add, smul_smul, smul_smul]
        have hx0 : eV v 0 = B v ψ₀ * (1 - θ) := by
          simpa [eV, Module.Basis.equivFun_apply] using congrArg (fun u ↦ eV u 0) hv_combo
        have hx1 : eV v 1 = B v ψ₀ * θ := by
          simpa [eV, Module.Basis.equivFun_apply] using congrArg (fun u ↦ eV u 1) hv_combo
        change 0 ≤ eV v 0 ∧ 0 ≤ eV v 1; rw [hx0, hx1]
        exact ⟨mul_nonneg hrpos.le (sub_nonneg.mpr hθ1), mul_nonneg hrpos.le hθ0⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨x 0 • bV 0 + x 1 • bV 1, ?_, ?_⟩
      · exact C.add_mem (C.smul_mem hx0 (hbV0 ▸ hv₀S.1)) (C.smul_mem hx1 (hbV1 ▸ hv₁S.1))
      · ext i; fin_cases i <;> simp [eV, Module.Basis.equivFun_apply]
  have heWdual : eW '' (dualCone B (C : Set V) : Set W) =
      { y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 } := by
    ext y; constructor
    · rintro ⟨φ, hφ, rfl⟩
      rw [SetLike.mem_coe, mem_dualCone_iff] at hφ
      have h0 := hφ (bV 0) (hbV0 ▸ hv₀S.1)
      have h1 := hφ (bV 1) (hbV1 ▸ hv₁S.1)
      rw [hpair_coord] at h0 h1
      have hev00 : eV (bV 0) 0 = 1 := by simp [eV]
      have hev01 : eV (bV 0) 1 = 0 := by simp [eV]
      have hev10 : eV (bV 1) 0 = 0 := by simp [eV]
      have hev11 : eV (bV 1) 1 = 1 := by simp [eV]
      rw [hev00, hev01, one_mul, zero_mul, add_zero] at h0
      rw [hev10, hev11, zero_mul, one_mul, zero_add] at h1
      exact ⟨h0, h1⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨eW.symm y, ?_, eW.apply_symm_apply y⟩
      rw [SetLike.mem_coe, mem_dualCone_iff]; intro v hv
      rw [hpair_coord, eW.apply_symm_apply]
      have hev : eV v ∈ eV '' (C : Set V) := ⟨v, hv, rfl⟩
      rw [heVC] at hev
      exact add_nonneg (mul_nonneg hev.1 hy0) (mul_nonneg hev.2 hy1)
  exact ⟨eV, eW, hpair_coord, heVC, heWdual⟩

end PlanarQuadrant

section ConeThreshold

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}

/-- The cone threshold functional `γ(m) = sup { r ≥ 0 | ψ - r • m ∈ dualCone B s }` in `ENNReal`. -/
noncomputable def coneThreshold (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V) (ψ m : W) : ENNReal :=
  sSup { t : ENNReal | ∃ r : NNReal, (r : ENNReal) = t ∧ ψ - (r : ℝ) • m ∈ dualCone B s }

/-- Unfolding lemma for `coneThreshold`. -/
theorem coneThreshold_def (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V) (ψ m : W) :
    coneThreshold B s ψ m =
      sSup { t : ENNReal | ∃ r : NNReal, (r : ENNReal) = t ∧ ψ - (r : ℝ) • m ∈ dualCone B s } := by
  rfl

/-- Any `r : NNReal` with `ψ - r • m ∈ dualCone B s` gives a lower bound on `coneThreshold`. -/
theorem coe_nnreal_le_coneThreshold {s : Set V} {ψ m : W}
    {r : NNReal} (hr : ψ - (r : ℝ) • m ∈ dualCone B s) :
    (r : ENNReal) ≤ coneThreshold B s ψ m := by
  exact le_sSup ⟨r, rfl, hr⟩

/-- An upper bound on `coneThreshold` from all admissible `r : NNReal`. -/
theorem coneThreshold_le_of_forall {s : Set V} {ψ m : W}
    {a : ENNReal} (ha : ∀ r : NNReal, ψ - (r : ℝ) • m ∈ dualCone B s → (r : ENNReal) ≤ a) :
    coneThreshold B s ψ m ≤ a := by
  refine sSup_le ?_; rintro _ ⟨r, rfl, hr⟩; exact ha r hr

/-- At `m = 0`, `coneThreshold B s ψ 0 = ⊤` whenever `ψ ∈ dualCone B s`. -/
theorem coneThreshold_zero (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V)
    {ψ : W} (hψ : ψ ∈ dualCone B s) :
    coneThreshold B s ψ 0 = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun _ ↦ coe_nnreal_le_coneThreshold (by simpa using hψ)

/-- Inverse positive homogeneity of `coneThreshold`:
`coneThreshold B s ψ (c • m) = c⁻¹ * coneThreshold B s ψ m` for `0 < c`. -/
theorem coneThreshold_smul (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V) (ψ m : W)
    {c : ℝ} (hc : 0 < c) :
    coneThreshold B s ψ (c • m) = ENNReal.ofReal c⁻¹ * coneThreshold B s ψ m := by
  let c₀ : NNReal := ⟨c, hc.le⟩
  have hc₀_val : (c₀ : ℝ) = c := rfl
  have hc₀ : c₀ ≠ 0 := Subtype.ext_iff.not.mpr hc.ne'
  have hc₀E : (c₀ : ENNReal) ≠ 0 := ENNReal.coe_ne_zero.mpr hc₀
  have hofReal : ENNReal.ofReal c⁻¹ = (c₀⁻¹ : ENNReal) := by
    rw [ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_eq_coe_nnreal hc.le]; rfl
  rw [hofReal]
  refine le_antisymm ?_ ?_
  · refine coneThreshold_le_of_forall fun r hr ↦ ?_
    have hmul : ψ - ((c₀ * r : NNReal) : ℝ) • m ∈ dualCone B s := by
      have heq : ((c₀ * r : NNReal) : ℝ) • m = (r : ℝ) • (c • m) := by
        rw [NNReal.coe_mul, hc₀_val, smul_smul, mul_comm]
      rwa [heq]
    have hle := coe_nnreal_le_coneThreshold hmul
    rw [ENNReal.coe_mul] at hle
    calc (r : ENNReal) = (c₀⁻¹ : ENNReal) * ((c₀ : ENNReal) * (r : ENNReal)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀E ENNReal.coe_ne_top, one_mul]
      _ ≤ (c₀⁻¹ : ENNReal) * coneThreshold B s ψ m := by gcongr
  · have hbound : coneThreshold B s ψ m ≤ (c₀ : ENNReal) * coneThreshold B s ψ (c • m) := by
      refine coneThreshold_le_of_forall fun r hr ↦ ?_
      have hdiv : ψ - ((c₀⁻¹ * r : NNReal) : ℝ) • (c • m) ∈ dualCone B s := by
        have heq : ((c₀⁻¹ * r : NNReal) : ℝ) • (c • m) = (r : ℝ) • m := by
          rw [NNReal.coe_mul, NNReal.coe_inv, hc₀_val, smul_smul]
          field_simp [hc.ne']
        rwa [heq]
      have hle := coe_nnreal_le_coneThreshold hdiv
      rw [ENNReal.coe_mul, ENNReal.coe_inv hc₀] at hle
      calc (r : ENNReal) = (c₀ : ENNReal) * ((c₀⁻¹ : ENNReal) * (r : ENNReal)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hc₀E ENNReal.coe_ne_top, one_mul]
        _ ≤ (c₀ : ENNReal) * coneThreshold B s ψ (c • m) := by gcongr
    calc (c₀⁻¹ : ENNReal) * coneThreshold B s ψ m
        ≤ (c₀⁻¹ : ENNReal) * ((c₀ : ENNReal) * coneThreshold B s ψ (c • m)) := by gcongr
      _ = coneThreshold B s ψ (c • m) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀E ENNReal.coe_ne_top, one_mul]

/-- Characterization of `(coneThreshold B s ψ m)⁻¹ ≤ ENNReal.ofReal r` for strictly positive `r`. -/
theorem inv_coneThreshold_le_iff_of_pos (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V)
    {ψ : W} (hψ : ψ ∈ dualCone B s) (m : W) {r : ℝ} (hr : 0 < r) :
    (coneThreshold B s ψ m)⁻¹ ≤ ENNReal.ofReal r ↔ r • ψ - m ∈ dualCone B s := by
  let r₀ : NNReal := ⟨r, hr.le⟩
  have hr₀_val : (r₀ : ℝ) = r := rfl
  have hr₀ : r₀ ≠ 0 := Subtype.ext_iff.not.mpr hr.ne'
  rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
  change (coneThreshold B s ψ m)⁻¹ ≤ (r₀ : ENNReal) ↔ r • ψ - m ∈ dualCone B s
  rw [ENNReal.inv_le_iff_inv_le]
  constructor
  · intro hle
    rw [mem_dualCone_iff]; intro v hv
    by_contra hneg; push Not at hneg
    have hBvm : r * B v ψ < B v m := by simpa [map_sub, map_smul, smul_eq_mul] using hneg
    have hBmpos : 0 < B v m := (mul_nonneg hr.le (hψ hv)).trans_lt hBvm
    have hub : ∀ t : NNReal, ψ - (t : ℝ) • m ∈ dualCone B s → (t : ENNReal) < (r₀⁻¹ : ENNReal) := by
      intro t ht
      have htv := ht hv
      simp only [map_sub, map_smul, smul_eq_mul, sub_nonneg] at htv
      have ht_lt : (t : ℝ) < r⁻¹ := by
        have hmul_lt : (t : ℝ) * B v m < r⁻¹ * B v m := by
          have h1 : r * ((t : ℝ) * B v m) < B v m := by nlinarith
          calc (t : ℝ) * B v m = r⁻¹ * (r * ((t : ℝ) * B v m)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
            _ < r⁻¹ * B v m := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hr)
        exact lt_of_mul_lt_mul_right hmul_lt hBmpos.le
      rw [← ENNReal.coe_inv hr₀, ENNReal.coe_lt_coe]
      exact NNReal.coe_lt_coe.mp ht_lt
    have heq_inv : coneThreshold B s ψ m = (r₀⁻¹ : ENNReal) :=
      le_antisymm (coneThreshold_le_of_forall fun t ht ↦ (hub t ht).le) hle
    have hlim_ineq : r⁻¹ * B v m ≤ B v ψ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ : ℝ := min (r⁻¹ / 2) (ε / B v m)
      have hδpos : 0 < δ := lt_min (half_pos (inv_pos.mpr hr)) (div_pos hε hBmpos)
      have hsub_pos : 0 < r⁻¹ - δ := by
        have : δ ≤ r⁻¹ / 2 := min_le_left _ _
        linarith [inv_pos.mpr hr]
      let t₀ : NNReal := ⟨r⁻¹ - δ, hsub_pos.le⟩
      have ht₀_lt : (t₀ : ENNReal) < coneThreshold B s ψ m := by
        rw [heq_inv, ← ENNReal.coe_inv hr₀, ENNReal.coe_lt_coe]
        exact NNReal.coe_lt_coe.mp (sub_lt_self r⁻¹ hδpos)
      obtain ⟨_, ⟨t, rfl, ht⟩, htt₀⟩ := lt_sSup_iff.mp ht₀_lt
      have htv := ht hv
      simp only [map_sub, map_smul, smul_eq_mul, sub_nonneg] at htv
      have htt₀' : r⁻¹ - δ < (t : ℝ) := ENNReal.coe_lt_coe.mp htt₀
      have h1 : (r⁻¹ - δ) * B v m ≤ (t : ℝ) * B v m :=
        mul_le_mul_of_nonneg_right htt₀'.le hBmpos.le
      have h2 : δ * B v m ≤ ε := (le_div_iff₀ hBmpos).mp (min_le_right _ _)
      linarith
    have : B v m ≤ r * B v ψ := by
      calc B v m = r * (r⁻¹ * B v m) := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
        _ ≤ r * B v ψ := mul_le_mul_of_nonneg_left hlim_ineq hr.le
    linarith
  · intro hrψm
    have hinv_mem : ψ - ((r₀⁻¹ : NNReal) : ℝ) • m ∈ dualCone B s := by
      have heq : ψ - ((r₀⁻¹ : NNReal) : ℝ) • m = r⁻¹ • (r • ψ - m) := by
        rw [NNReal.coe_inv, hr₀_val, smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [heq]
      exact (dualCone B s).smul_mem (inv_nonneg.mpr hr.le) hrψm
    rw [← ENNReal.coe_inv hr₀]
    exact coe_nnreal_le_coneThreshold hinv_mem

/-- Characterization of `(coneThreshold B s ψ m)⁻¹ ≤ ENNReal.ofReal r` for all `0 ≤ r` when `B` is
a continuous perfect pairing and `ψ ∈ dualCone B s`. -/
theorem inv_coneThreshold_le_iff [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (hB : ContinuousPerfectPairing B) (s : Set V)
    {ψ : W} (hψ : ψ ∈ dualCone B s) (m : W) {r : ℝ} (hr : 0 ≤ r) :
    (coneThreshold B s ψ m)⁻¹ ≤ ENNReal.ofReal r ↔ r • ψ - m ∈ dualCone B s := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.inv_eq_zero, zero_smul, zero_sub]
    constructor
    · intro htop
      have hDclosed : IsClosed (dualCone B s : Set W) := isClosed_dualCone hB s
      have hseq : ∀ n : ℕ, ∃ t : NNReal,
          (n + 1 : ℝ) < (t : ℝ) ∧ ψ - (t : ℝ) • m ∈ dualCone B s := by
        intro n
        let a : NNReal := ⟨n + 1, by positivity⟩
        have ha : (a : ENNReal) < coneThreshold B s ψ m := by rw [htop]; exact ENNReal.coe_lt_top
        obtain ⟨_, ⟨t, rfl, ht⟩, hat⟩ := lt_sSup_iff.mp ha
        exact ⟨t, ENNReal.coe_lt_coe.mp hat, ht⟩
      choose t ht_gt ht_mem using hseq
      have ht_pos : ∀ n : ℕ, 0 < (t n : ℝ) :=
        fun n ↦ (by positivity : (0 : ℝ) < n + 1).trans (ht_gt n)
      have hscaled : ∀ n : ℕ, (t n : ℝ)⁻¹ • ψ - m ∈ dualCone B s := fun n ↦ by
        have h1 := (dualCone B s).smul_mem (inv_nonneg.mpr (ht_pos n).le) (ht_mem n)
        have heq : (t n : ℝ)⁻¹ • (ψ - (t n : ℝ) • m) = (t n : ℝ)⁻¹ • ψ - m := by
          simp [smul_sub, smul_smul, inv_mul_cancel₀ (ht_pos n).ne']
        rwa [heq] at h1
      have htend :
          Filter.Tendsto (fun n : ℕ ↦ (t n : ℝ)⁻¹ • ψ - m) Filter.atTop (nhds (-m)) := by
        have hinv : Filter.Tendsto (fun n : ℕ ↦ (t n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
          refine tendsto_inv_atTop_zero.comp ?_
          refine Filter.tendsto_atTop_mono (fun n ↦ (ht_gt n).le) ?_
          exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using (hinv.smul_const ψ).sub_const m
      exact hDclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hscaled)
    · intro hnegm
      refine ENNReal.eq_top_of_forall_nnreal_le fun t ↦ coe_nnreal_le_coneThreshold ?_
      rw [show ψ - (t : ℝ) • m = ψ + (t : ℝ) • (-m) by simp [smul_neg, sub_eq_add_neg]]
      exact (dualCone B s).add_mem hψ ((dualCone B s).smul_mem t.2 hnegm)
  · exact inv_coneThreshold_le_iff_of_pos B s hψ m hrpos

/-- Convexity of the reciprocal cone threshold `m ↦ (coneThreshold B s ψ m)⁻¹` on `dualCone B s`
in `ENNReal`. -/
theorem convex_inv_coneThreshold [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (hB : ContinuousPerfectPairing B) (s : Set V)
    {ψ : W} (hψ : ψ ∈ dualCone B s)
    {m₁ m₂ : W} (_hm₁ : m₁ ∈ dualCone B s) (_hm₂ : m₂ ∈ dualCone B s)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (coneThreshold B s ψ ((1 - θ) • m₁ + θ • m₂))⁻¹ ≤
      ENNReal.ofReal (1 - θ) * (coneThreshold B s ψ m₁)⁻¹ +
        ENNReal.ofReal θ * (coneThreshold B s ψ m₂)⁻¹ := by
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ₀'; · simp
  rcases eq_or_lt_of_le hθ₁ with rfl | hθ₁'; · simp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁'
  have hc1 : ENNReal.ofReal (1 - θ) ≠ 0 := (ENNReal.ofReal_pos.mpr h1θ).ne'
  have hc2 : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ₀').ne'
  by_cases htop1 : (coneThreshold B s ψ m₁)⁻¹ = ⊤; · simp [htop1, ENNReal.mul_top hc1]
  by_cases htop2 : (coneThreshold B s ψ m₂)⁻¹ = ⊤; · simp [htop2, ENNReal.mul_top hc2]
  set r₁ : ℝ := ((coneThreshold B s ψ m₁)⁻¹).toReal
  set r₂ : ℝ := ((coneThreshold B s ψ m₂)⁻¹).toReal
  have heq1 : (coneThreshold B s ψ m₁)⁻¹ = ENNReal.ofReal r₁ := (ENNReal.ofReal_toReal htop1).symm
  have heq2 : (coneThreshold B s ψ m₂)⁻¹ = ENNReal.ofReal r₂ := (ENNReal.ofReal_toReal htop2).symm
  have hm1_cone := (inv_coneThreshold_le_iff hB s hψ m₁ ENNReal.toReal_nonneg).mp heq1.le
  have hm2_cone := (inv_coneThreshold_le_iff hB s hψ m₂ ENNReal.toReal_nonneg).mp heq2.le
  have hcomb_cone : ((1 - θ) * r₁ + θ * r₂) • ψ - ((1 - θ) • m₁ + θ • m₂) ∈ dualCone B s := by
    have heq : ((1 - θ) * r₁ + θ * r₂) • ψ - ((1 - θ) • m₁ + θ • m₂) =
        (1 - θ) • (r₁ • ψ - m₁) + θ • (r₂ • ψ - m₂) := by
      rw [add_smul, mul_smul, mul_smul, smul_sub, smul_sub]; abel
    rw [heq]
    exact (dualCone B s).add_mem
      ((dualCone B s).smul_mem h1θ.le hm1_cone)
      ((dualCone B s).smul_mem hθ₀'.le hm2_cone)
  have hcomb_le := (inv_coneThreshold_le_iff hB s hψ ((1 - θ) • m₁ + θ • m₂)
    (by positivity)).mpr hcomb_cone
  rw [heq1, heq2, ← ENNReal.ofReal_mul h1θ.le, ← ENNReal.ofReal_mul hθ₀'.le,
    ← ENNReal.ofReal_add (mul_nonneg h1θ.le ENNReal.toReal_nonneg)
      (mul_nonneg hθ₀'.le ENNReal.toReal_nonneg)]
  exact hcomb_le

/-- The superlevel set `{ m ∈ dualCone B s | 1 ≤ coneThreshold B s ψ m }` equals the order
interval `dualCone B s ∩ { m | ψ - m ∈ dualCone B s }`. -/
theorem coneThreshold_ge_one_eq_orderInterval (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : Set V) (ψ : W) :
    { m ∈ (dualCone B s : Set W) | 1 ≤ coneThreshold B s ψ m } =
      (dualCone B s : Set W) ∩ { m : W | ψ - m ∈ dualCone B s } := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, and_congr_right_iff]
  intro hm
  constructor
  · intro h1
    have hpos : ((1 / 2 : NNReal) : ENNReal) < coneThreshold B s ψ m := by
      refine lt_of_lt_of_le ?_ h1
      exact ENNReal.coe_lt_coe.mpr (by norm_num)
    obtain ⟨_, ⟨t, rfl, ht⟩, _⟩ := lt_sSup_iff.mp hpos
    have hψ : ψ ∈ dualCone B s := by
      have heq : ψ = (ψ - (t : ℝ) • m) + (t : ℝ) • m := by simp
      rw [heq]
      exact (dualCone B s).add_mem ht ((dualCone B s).smul_mem t.2 hm)
    have h1' : (coneThreshold B s ψ m)⁻¹ ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one, ENNReal.inv_le_one]; exact h1
    simpa [one_smul] using (inv_coneThreshold_le_iff_of_pos B s hψ m zero_lt_one).mp h1'
  · intro hψm
    have hψ : ψ ∈ dualCone B s := by
      have heq : ψ = (ψ - m) + m := by simp
      rw [heq]
      exact (dualCone B s).add_mem hψm hm
    have h1' := (inv_coneThreshold_le_iff_of_pos B s hψ m zero_lt_one).mpr (by simpa using hψm)
    rw [ENNReal.ofReal_one, ENNReal.inv_le_one] at h1'
    exact h1'

section FiniteDimThreshold

variable
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
  [T2Space W] [FiniteDimensional ℝ W]

/-- Finiteness and frontier attainment of the cone threshold functional: when `C` is closed with
nonempty interior, `ψ ∈ dualCone B C`, and `m ∈ dualCone B C \ {0}`, we have
`coneThreshold B C ψ m < ⊤`, `ψ - (coneThreshold B C ψ m).toReal • m ∈ dualCone B C`, and
`ψ - (coneThreshold B C ψ m).toReal • m ∈ frontier (dualCone B C)`. -/
theorem coneThreshold_lt_top_and_mem_frontier
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V)) (hint : (interior (C : Set V)).Nonempty)
    {ψ m : W} (hψ : ψ ∈ dualCone B (C : Set V)) (hm : m ∈ dualCone B (C : Set V))
    (hm0 : m ≠ 0) :
    coneThreshold B (C : Set V) ψ m < ⊤ ∧
    ψ - (coneThreshold B (C : Set V) ψ m).toReal • m ∈ dualCone B (C : Set V) ∧
    ψ - (coneThreshold B (C : Set V) ψ m).toReal • m ∈
      frontier (dualCone B (C : Set V) : Set W) := by
  obtain ⟨u, hu⟩ := hint
  have heq_bid := dualCone_flip_dualCone_eq hB hC
  have hu_int : u ∈ interior (dualCone B.flip (dualCone B (C : Set V) : Set W) : Set V) := by
    rwa [heq_bid]
  rw [interior_dualCone_eq hB.flip (isClosed_dualCone hB (C : Set V))] at hu_int
  have hBum : 0 < B u m := hu_int m hm hm0
  let M : NNReal := ⟨B u ψ / B u m, div_nonneg (hψ (interior_subset hu)) hBum.le⟩
  have hbound : coneThreshold B (C : Set V) ψ m ≤ (M : ENNReal) := by
    refine coneThreshold_le_of_forall fun r hr ↦ ?_
    have hru := hr (interior_subset hu)
    simp only [map_sub, map_smul, smul_eq_mul, sub_nonneg] at hru
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp ((le_div_iff₀ hBum).mpr hru))
  have hlt_top : coneThreshold B (C : Set V) ψ m < ⊤ := hbound.trans_lt ENNReal.coe_lt_top
  let A : Set NNReal := { r : NNReal | ψ - (r : ℝ) • m ∈ dualCone B (C : Set V) }
  have hA0 : (0 : NNReal) ∈ A := by simpa [A] using hψ
  have hAbdd : BddAbove A :=
    ⟨M, fun r hr ↦ ENNReal.coe_le_coe.mp ((coe_nnreal_le_coneThreshold hr).trans hbound)⟩
  have hDclosed : IsClosed (dualCone B (C : Set V) : Set W) := isClosed_dualCone hB (C : Set V)
  have hAclosed : IsClosed A :=
    hDclosed.preimage (continuous_const.sub (NNReal.continuous_coe.smul continuous_const))
  let r₀ : NNReal := ⟨(coneThreshold B (C : Set V) ψ m).toReal, ENNReal.toReal_nonneg⟩
  have hr₀_coe : (r₀ : ENNReal) = coneThreshold B (C : Set V) ψ m :=
    (ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg).symm.trans
      (ENNReal.ofReal_toReal hlt_top.ne)
  have hr₀_eq_sSup : r₀ = sSup A := by
    refine le_antisymm ?_ ?_
    · rw [← ENNReal.coe_le_coe, hr₀_coe]
      exact coneThreshold_le_of_forall fun r hr ↦ ENNReal.coe_le_coe.mpr (le_csSup hAbdd hr)
    · refine csSup_le ⟨0, hA0⟩ fun r hr ↦ ?_
      rw [← ENNReal.coe_le_coe, hr₀_coe]; exact coe_nnreal_le_coneThreshold hr
  have hr₀A : r₀ ∈ A := hr₀_eq_sSup ▸ hAclosed.csSup_mem ⟨0, hA0⟩ hAbdd
  have hattain : ψ - (coneThreshold B (C : Set V) ψ m).toReal • m ∈ dualCone B (C : Set V) :=
    hr₀A
  have hnot_int :
      ψ - (coneThreshold B (C : Set V) ψ m).toReal • m ∉
        interior (dualCone B (C : Set V) : Set W) := by
    intro hint_pt
    have hnhds : (dualCone B (C : Set V) : Set W) ∈
        nhds (ψ - (coneThreshold B (C : Set V) ψ m).toReal • m) :=
      mem_interior_iff_mem_nhds.mp hint_pt
    have hcont : Continuous (fun t : ℝ ↦ ψ - ((r₀ : ℝ) + t) • m) :=
      continuous_const.sub ((continuous_const.add continuous_id).smul continuous_const)
    have hev : ∀ᶠ t : ℝ in nhds 0,
        ψ - ((r₀ : ℝ) + t) • m ∈ (dualCone B (C : Set V) : Set W) :=
      hcont.tendsto' 0 (ψ - (r₀ : ℝ) • m) (by simp) |>.eventually hnhds
    obtain ⟨ε, hε0, hε⟩ := Filter.eventually_iff_exists_mem.mp hev
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hε0
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      simp [Metric.mem_ball, abs_of_pos hδpos, half_lt_self hδpos]
    let r₁ : NNReal := ⟨(r₀ : ℝ) + δ / 2, by positivity⟩
    have hr₁le : (r₁ : ENNReal) ≤ coneThreshold B (C : Set V) ψ m :=
      coe_nnreal_le_coneThreshold (hε (δ / 2) (hδ hmem))
    rw [← hr₀_coe, ENNReal.coe_le_coe] at hr₁le
    change (r₀ : ℝ) + δ / 2 ≤ (r₀ : ℝ) at hr₁le
    linarith [half_pos hδpos]
  have hfront :
      ψ - (coneThreshold B (C : Set V) ψ m).toReal • m ∈
        frontier (dualCone B (C : Set V) : Set W) := by
    rw [frontier, hDclosed.closure_eq]; exact ⟨hattain, hnot_int⟩
  exact ⟨hlt_top, hattain, hfront⟩

/-- Compactness of the superlevel set `{ m ∈ dualCone B C | 1 ≤ coneThreshold B C ψ m }` when `C`
is closed with nonempty interior. -/
theorem isCompact_coneThreshold_ge_one
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V)) (hint : (interior (C : Set V)).Nonempty)
    (ψ : W) :
    IsCompact { m ∈ (dualCone B (C : Set V) : Set W) | 1 ≤ coneThreshold B (C : Set V) ψ m } := by
  rw [coneThreshold_ge_one_eq_orderInterval]
  exact isCompact_dualCone_orderInterval hB hC hint ψ

end FiniteDimThreshold

end ConeThreshold

end PaperLib.ConeSubgroup
