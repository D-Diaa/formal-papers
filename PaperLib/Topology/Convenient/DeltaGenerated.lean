module

public import PaperLib.Topology.Convenient.WeakHausdorff
public import Mathlib.Topology.Category.DeltaGenerated
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Convenient.OpenClosed
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Delta-Generated Spaces, Dugger–Vogt Equivalences, and Cartesian Closedness

This module develops delta-generated (Euclidean-generated) topological spaces on top of
`Mathlib.Topology.Compactness.DeltaGeneratedSpace`, `Mathlib.Topology.Category.DeltaGenerated`,
`PaperLib.Topology.Convenient.CartesianClosed`, `PaperLib.Topology.Convenient.WeakHausdorff`,
and `TauCeti.Topology.Compactness.DeltaGeneratedSpace`:
1. The four geometric probe families (`Topology.euclideanProbe`, `Topology.unitIntervalProbe`,
   `Topology.cubeProbe`, and `Topology.stdSimplexProbe`);
2. Harmonic loop-stitching proof that every first-countable locally path-connected space is
   $[0, 1]$-generated and delta-generated
   (`DeltaGeneratedSpace.of_firstCountable_locallyPathConnected`), with consequences for
   pseudometrizable locally path-connected spaces, real seminormed spaces, convex subsets
   (`Convex.deltaGeneratedSpace`), $[0, 1]$, cubes $[0, 1]^n$, finite-dimensional standard simplices
   `Convexity.StdSimplex ℝ M`, and arbitrary open subsets and open embeddings
   (`IsOpen.deltaGeneratedSpace`, `Topology.IsOpenEmbedding.deltaGeneratedSpace`);
3. Dugger–Vogt generation equivalence across $\mathbb{R}^n$, $[0, 1]$, $[0, 1]^n$, and $\Delta^n$
   for generated topologies, `IsGeneratedBy`, `Topology.ContinuousGeneratedBy`, and the categories
   `DeltaGenerated` and `GeneratedByTopCat` (`DeltaGenerated.equivUnitIntervalProbe`,
   `DeltaGenerated.equivCubeProbe`, `DeltaGenerated.equivStdSimplexProbe`);
4. Symmetric Cartesian closedness of `DeltaGenerated` and
   `ContinuousGeneratedByCat (fun n ↦ Fin n → ℝ)`, quotient preservation under binary
   $\Delta$-products (`Topology.IsQuotientMap.deltaGenerated_prodMap`), containment of
   delta-generated Hausdorff spaces in `CGWH` (`DeltaGeneratedSpace.uCGWHSpace`,
   `DeltaGeneratedSpace.cgwhSpace_of_t2`), discreteness of the delta-generated coreflection on
   totally disconnected spaces, and `[Nontrivial]` separation witnesses (`ℚ`, `ℕ → Bool`,
   `TopologicalSpace.LineWithTwoOrigins`).

## Main declarations

- `Topology.euclideanProbe`, `Topology.unitIntervalProbe`, `Topology.cubeProbe`,
  `Topology.stdSimplexProbe`: Euclidean, unit-interval, cube, and standard simplex probe families.
- `Topology.isGeneratedBy_unitInterval_of_firstCountable_locallyPathConnected`,
  `DeltaGeneratedSpace.of_firstCountable_locallyPathConnected`,
  `Topology.isGeneratedBy_unitInterval_of_pseudoMetrizable_locallyPathConnected`,
  `DeltaGeneratedSpace.of_pseudoMetrizable_locallyPathConnected`,
  `DeltaGeneratedSpace.instSeminormedSpace`, `Convex.isGeneratedBy_unitInterval`,
  `Convex.deltaGeneratedSpace`, `DeltaGeneratedSpace.instUnitInterval`,
  `DeltaGeneratedSpace.instCube`, `DeltaGeneratedSpace.instStdSimplex`.
- `DeltaGeneratedSpace.instOpensEuclidean`, `DeltaGeneratedSpace.instOpens`,
  `IsOpen.deltaGeneratedSpace`, `Topology.IsOpenEmbedding.deltaGeneratedSpace`.
- `TopologicalSpace.generatedBy_unitIntervalProbe_eq`,
  `TopologicalSpace.generatedBy_cubeProbe_eq`, `TopologicalSpace.generatedBy_stdSimplexProbe_eq`,
  `Topology.deltaGeneratedSpace_iff_isGeneratedBy_unitIntervalProbe`,
  `Topology.deltaGeneratedSpace_iff_isGeneratedBy_cubeProbe`,
  `Topology.deltaGeneratedSpace_iff_isGeneratedBy_stdSimplexProbe`,
  `Topology.deltaGeneratedSpace_tfae`, `Topology.continuousGeneratedBy_unitIntervalProbe_iff`,
  `Topology.continuousGeneratedBy_cubeProbe_iff`,
  `Topology.continuousGeneratedBy_stdSimplexProbe_iff`,
  `Topology.continuousGeneratedBy_geometricProbes_tfae`,
  `Topology.isGeneratedBy_cubeProbe_euclideanProbe`,
  `Topology.isGeneratedBy_stdSimplexProbe_euclideanProbe`,
  `DeltaGenerated.equivUnitIntervalProbe`, `DeltaGenerated.equivUnitIntervalProbe_def`,
  `DeltaGenerated.equivCubeProbe`, `DeltaGenerated.equivCubeProbe_def`,
  `DeltaGenerated.equivStdSimplexProbe`, `DeltaGenerated.equivStdSimplexProbe_def`.
- `Topology.locallyCompactSpace_euclideanProbe`, `DeltaGeneratedSpace.instProdEuclidean`,
  `Topology.IsQuotientMap.deltaGenerated_prodMap`, `DeltaGeneratedSpace.uCGWHSpace`,
  `DeltaGeneratedSpace.cgwhSpace_of_t2`,
  `TopologicalSpace.generatedBy_euclideanProbe_eq_bot_of_totallyDisconnected`,
  `DeltaGeneratedSpace.instDiscreteTopologyOfTotallyDisconnected`,
  `DeltaGeneratedSpace.iff_discreteTopology_of_totallyDisconnected`,
  `LocallyPathConnectedSpace.iff_discreteTopology_of_totallyDisconnected`,
  `Topology.not_deltaGeneratedSpace_rat`, `Topology.not_deltaGeneratedSpace_cantor`,
  `TopologicalSpace.LineWithTwoOrigins.instDeltaGeneratedSpace`,
  `Topology.exists_nontrivial_compact_t2_deltaGenerated`,
  `Topology.exists_nontrivial_compact_cgwh_not_deltaGenerated`,
  `Topology.exists_nontrivial_cgwh_not_deltaGenerated`,
  `Topology.exists_nontrivial_deltaGenerated_not_weakHausdorff`.
-/

@[expose] public section

open CategoryTheory Filter Set Topology

/-! ### 1. Standard Geometric Probe Families -/

namespace Topology

/-- The Euclidean probe family $\mathcal{E} = (\mathbb{R}^n)_{n \in \mathbb{N}}$, where
$\mathbb{R}^n = \mathrm{Fin}(n) \to \mathbb{R}$ carries the Euclidean product topology. -/
abbrev euclideanProbe (n : ℕ) : Type := Fin n → ℝ

/-- Definitional unfolding of `Topology.euclideanProbe`. -/
lemma euclideanProbe_def (n : ℕ) : euclideanProbe n = (Fin n → ℝ) := rfl

/-- The singleton probe family $\mathcal{I} = ([0, 1])$ indexed by `Unit`. -/
abbrev unitIntervalProbe : Unit → Type := fun () ↦ unitInterval

/-- Definitional unfolding of `Topology.unitIntervalProbe`. -/
lemma unitIntervalProbe_def (u : Unit) : unitIntervalProbe u = unitInterval := rfl

/-- The topological cube probe family $\mathcal{Q} = ([0, 1]^n)_{n \in \mathbb{N}}$, where
$[0, 1]^n = \mathrm{Fin}(n) \to [0, 1]$ carries the product topology. -/
abbrev cubeProbe (n : ℕ) : Type := Fin n → unitInterval

/-- Definitional unfolding of `Topology.cubeProbe`. -/
lemma cubeProbe_def (n : ℕ) : cubeProbe n = (Fin n → unitInterval) := rfl

/-- The standard topological simplex probe family $\Delta = (\Delta^n)_{n \in \mathbb{N}}$, where
$\Delta^n = \mathrm{StdSimplex}\,\mathbb{R}\,(\mathrm{Fin}(n + 1))$. -/
abbrev stdSimplexProbe (n : ℕ) : Type := Convexity.StdSimplex ℝ (Fin (n + 1))

/-- Definitional unfolding of `Topology.stdSimplexProbe`. -/
lemma stdSimplexProbe_def (n : ℕ) : stdSimplexProbe n = Convexity.StdSimplex ℝ (Fin (n + 1)) := rfl

end Topology

/-! ### 2. First-Countable Locally Path-Connected Spaces, Convex Subsets, and Open Subsets -/

namespace Topology

section HarmonicStitching

private noncomputable def harmonicPt (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹

private lemma harmonicPt_pos (m : ℕ) : 0 < harmonicPt m := by
  dsimp [harmonicPt]; positivity

private lemma harmonicPt_strictAnti : StrictAnti harmonicPt := fun _ _ hmn ↦
  inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.succ_lt_succ hmn)

private lemma harmonicPt_zero : harmonicPt 0 = 1 := by simp [harmonicPt]

private lemma tendsto_harmonicPt : Tendsto harmonicPt atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private noncomputable def stitchParam (m : ℕ) (t : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((t - harmonicPt (m + 1)) / (harmonicPt m - harmonicPt (m + 1)))

private lemma continuous_stitchParam (m : ℕ) : Continuous (stitchParam m) :=
  continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)

private lemma stitchParam_left (m : ℕ) : stitchParam m (harmonicPt (m + 1)) = 0 := by
  ext; simp [stitchParam]

private lemma stitchParam_right (m : ℕ) : stitchParam m (harmonicPt m) = 1 := by
  have hne : harmonicPt m - harmonicPt (m + 1) ≠ 0 :=
    sub_ne_zero.mpr (harmonicPt_strictAnti (Nat.lt_succ_self m)).ne'
  ext; simp [stitchParam, div_self hne]

private lemma stitchParam_midpoint (m : ℕ) :
    stitchParam m ((harmonicPt (m + 1) + harmonicPt m) / 2) = ⟨1 / 2, by norm_num⟩ := by
  have hne : harmonicPt m - harmonicPt (m + 1) ≠ 0 :=
    sub_ne_zero.mpr (harmonicPt_strictAnti (Nat.lt_succ_self m)).ne'
  have hcalc : ((harmonicPt (m + 1) + harmonicPt m) / 2 - harmonicPt (m + 1)) /
      (harmonicPt m - harmonicPt (m + 1)) = 1 / 2 := by
    rw [show (harmonicPt (m + 1) + harmonicPt m) / 2 - harmonicPt (m + 1) =
      (harmonicPt m - harmonicPt (m + 1)) / 2 by ring, div_right_comm, div_self hne]
  ext; rw [stitchParam, hcalc, Set.coe_projIcc]; norm_num

private noncomputable def stitchedCurve {Y : Type*} [TopologicalSpace Y]
    (y : Y) (β : ℕ → Path y y) (t : unitInterval) : Y :=
  if (t : ℝ) = 0 ∨ (t : ℝ) = 1 then y
  else
    let m := ⌊(t : ℝ)⁻¹⌋₊ - 1
    β m (stitchParam m t)

private lemma natFloor_inv_of_mem_Ioo {m : ℕ} {t : ℝ}
    (ht1 : harmonicPt (m + 1) < t) (ht2 : t < harmonicPt m) : ⌊t⁻¹⌋₊ = m + 1 := by
  have ht_pos : 0 < t := (harmonicPt_pos (m + 1)).trans ht1
  have h1 : (m : ℝ) + 1 < t⁻¹ := by simpa [harmonicPt] using inv_strictAnti₀ ht_pos ht2
  have h2 : t⁻¹ < (m : ℝ) + 1 + 1 := by
    simpa [harmonicPt, add_assoc] using inv_strictAnti₀ (harmonicPt_pos (m + 1)) ht1
  exact (Nat.floor_eq_iff (inv_nonneg.mpr ht_pos.le)).mpr
    ⟨by push_cast; exact h1.le, by push_cast; exact h2⟩

private lemma stitchedCurve_eq_on_Icc {Y : Type*} [TopologicalSpace Y]
    (y : Y) (β : ℕ → Path y y) (m : ℕ) {t : unitInterval}
    (ht : (t : ℝ) ∈ Set.Icc (harmonicPt (m + 1)) (harmonicPt m)) :
    stitchedCurve y β t = β m (stitchParam m t) := by
  rcases ht with ⟨ht_ge, ht_le⟩
  have ht_pos : 0 < (t : ℝ) := (harmonicPt_pos (m + 1)).trans_le ht_ge
  rcases eq_or_lt_of_le ht_ge with h_eq_left | ht_gt
  · have hlt1 : harmonicPt (m + 1) < 1 :=
      harmonicPt_zero ▸ harmonicPt_strictAnti (Nat.succ_pos m)
    have h_not : ¬ ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by push Not; exact ⟨ht_pos.ne', by linarith⟩
    have hfloor : ⌊(t : ℝ)⁻¹⌋₊ = m + 2 := by
      rw [← h_eq_left]; dsimp [harmonicPt]; rw [inv_inv]
      exact_mod_cast Nat.floor_natCast (m + 2)
    rw [stitchedCurve, ite_eq_right_iff.mpr fun h ↦ (h_not h).elim]
    dsimp only
    rw [hfloor, show m + 2 - 1 = m + 1 by omega, ← h_eq_left, stitchParam_right (m + 1),
      stitchParam_left m, Path.target, Path.source]
  · rcases eq_or_lt_of_le ht_le with h_eq_right | ht_lt
    · by_cases hm0 : m = 0
      · subst hm0
        rw [harmonicPt_zero] at h_eq_right
        rw [stitchedCurve, ite_eq_left_iff.mpr fun h ↦ (h (Or.inr h_eq_right)).elim,
          h_eq_right, ← harmonicPt_zero, stitchParam_right, Path.target]
      · have ht1 : harmonicPt m < 1 :=
          harmonicPt_zero ▸ harmonicPt_strictAnti (Nat.pos_of_ne_zero hm0)
        have h_not : ¬ ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by push Not; exact ⟨ht_pos.ne', by linarith⟩
        have hfloor : ⌊(t : ℝ)⁻¹⌋₊ = m + 1 := by
          rw [h_eq_right]; dsimp [harmonicPt]; rw [inv_inv]
          exact_mod_cast Nat.floor_natCast (m + 1)
        rw [stitchedCurve, ite_eq_right_iff.mpr fun h ↦ (h_not h).elim]
        dsimp only; rw [hfloor, Nat.add_sub_cancel]
    · have ht1 : (t : ℝ) < 1 :=
        ht_lt.trans_le (harmonicPt_zero ▸ harmonicPt_strictAnti.antitone (Nat.zero_le m))
      have h_not : ¬ ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by push Not; exact ⟨ht_pos.ne', ht1.ne⟩
      rw [stitchedCurve, ite_eq_right_iff.mpr fun h ↦ (h_not h).elim]
      dsimp only; rw [natFloor_inv_of_mem_Ioo ht_gt ht_lt, Nat.add_sub_cancel]

private lemma continuousOn_stitchedCurve_Icc {Y : Type*} [TopologicalSpace Y]
    (y : Y) (β : ℕ → Path y y) (N : ℕ) :
    ContinuousOn (stitchedCurve y β) {t : unitInterval | harmonicPt N ≤ (t : ℝ)} := by
  induction N with
  | zero =>
    have h_eq : {t : unitInterval | harmonicPt 0 ≤ (t : ℝ)} = {(1 : unitInterval)} := by
      ext t; rw [mem_ofPred_eq, Set.mem_singleton_iff, harmonicPt_zero, Subtype.ext_iff]
      exact ⟨fun h ↦ le_antisymm t.2.2 h, fun h ↦ by simp [h]⟩
    rw [h_eq]; exact continuousOn_singleton _ _
  | succ N ih =>
    have h_union : {t : unitInterval | harmonicPt (N + 1) ≤ (t : ℝ)} =
        {t : unitInterval | harmonicPt N ≤ (t : ℝ)} ∪
          {t : unitInterval | (t : ℝ) ∈ Set.Icc (harmonicPt (N + 1)) (harmonicPt N)} := by
      ext t; simp only [mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
      exact ⟨fun ht ↦ (le_total (harmonicPt N) (t : ℝ)).imp id fun h2 ↦ ⟨ht, h2⟩,
        fun h ↦ h.elim ((harmonicPt_strictAnti (Nat.lt_succ_self N)).le.trans ·) And.left⟩
    rw [h_union]
    refine ContinuousOn.union_of_isClosed ih ?_
      (isClosed_le continuous_const continuous_subtype_val)
      ((isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const))
    have hpiece : Continuous (fun t : unitInterval ↦ β N (stitchParam N t)) :=
      (β N).continuous.comp ((continuous_stitchParam N).comp continuous_subtype_val)
    exact hpiece.continuousOn.congr fun t ht ↦ stitchedCurve_eq_on_Icc y β N ht

private lemma stitchedCurve_mem_of_pos {Y : Type*} [TopologicalSpace Y]
    (y : Y) (β : ℕ → Path y y) (B : ℕ → Set Y) (hanti : Antitone B)
    (hβ : ∀ m, Set.range (β m) ⊆ B m) {M : ℕ} {t : unitInterval}
    (ht0 : 0 < (t : ℝ)) (htM : (t : ℝ) ≤ harmonicPt M) :
    stitchedCurve y β t ∈ B M := by
  have hinv_ge : ((M : ℝ) + 1) ≤ (t : ℝ)⁻¹ := by
    have h := (inv_le_inv₀ (harmonicPt_pos M) ht0).mpr htM
    dsimp [harmonicPt] at h; rwa [inv_inv] at h
  have hfloor_ge : M + 1 ≤ ⌊(t : ℝ)⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hinv_ge)
  let m := ⌊(t : ℝ)⁻¹⌋₊ - 1
  have hm_ge : M ≤ m := by omega
  have hm1 : m + 1 = ⌊(t : ℝ)⁻¹⌋₊ := by omega
  have ht_mem : (t : ℝ) ∈ Set.Icc (harmonicPt (m + 1)) (harmonicPt m) := by
    have hfl_le : ((m + 1 : ℕ) : ℝ) ≤ (t : ℝ)⁻¹ := hm1 ▸ Nat.floor_le (inv_nonneg.mpr ht0.le)
    have hlt_fl : (t : ℝ)⁻¹ < ((m + 1 : ℕ) : ℝ) + 1 := hm1 ▸ Nat.lt_floor_add_one (t : ℝ)⁻¹
    refine ⟨?_, ?_⟩
    · have h1 : (t : ℝ)⁻¹ ≤ (m : ℝ) + 1 + 1 := (hlt_fl.trans_eq (by push_cast; ring)).le
      have h2 := inv_anti₀ (inv_pos.mpr ht0) h1
      rw [inv_inv] at h2; simpa [harmonicPt, add_assoc] using h2
    · simpa [harmonicPt] using inv_anti₀ (by positivity) (show (m : ℝ) + 1 ≤ (t : ℝ)⁻¹ by
        exact_mod_cast hfl_le)
  rw [stitchedCurve_eq_on_Icc y β m ht_mem]
  exact hanti hm_ge (hβ m (Set.mem_range_self _))

private lemma continuous_stitchedCurve {Y : Type*} [TopologicalSpace Y]
    (y : Y) (β : ℕ → Path y y) (B : ℕ → Set Y) (hbasis : (𝓝 y).HasAntitoneBasis B)
    (hβ : ∀ m, Set.range (β m) ⊆ B m) : Continuous (stitchedCurve y β) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht0 : (t : ℝ) = 0
  · obtain rfl : t = 0 := Subtype.ext ht0
    rw [ContinuousAt, show stitchedCurve y β 0 = y by simp [stitchedCurve],
      hbasis.toHasBasis.tendsto_right_iff]
    intro M _
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
      (harmonicPt_pos M)] with s hs
    rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
    · obtain rfl : s = 0 := Subtype.ext hs0.symm
      simpa [stitchedCurve] using mem_of_mem_nhds (hbasis.mem M)
    · exact stitchedCurve_mem_of_pos y β B hbasis.antitone hβ hs_pos (le_of_lt hs)
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    obtain ⟨N, hN⟩ := (tendsto_harmonicPt.eventually (gt_mem_nhds ht_pos)).exists
    exact (continuousOn_stitchedCurve_Icc y β N).continuousAt
      (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds hN)
        fun _ hs ↦ le_of_lt hs)

/-- Every topological space $Y$ that is both first-countable and locally path-connected is
generated by the closed unit interval $[0, 1]$ (`IsGeneratedBy unitIntervalProbe Y`). -/
theorem isGeneratedBy_unitInterval_of_firstCountable_locallyPathConnected
    (Y : Type*) [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyPathConnectedSpace Y] :
    IsGeneratedBy unitIntervalProbe Y := by
  rw [IsGeneratedBy.iff_le_generatedBy]
  intro U hU
  rw [← isClosed_compl_iff]
  refine SequentialSpace.isClosed_of_seq Uᶜ fun u y hu hy ↦ ?_
  by_contra hy_not
  have hyU : y ∈ U := Set.notMem_compl_iff.mp hy_not
  obtain ⟨B, hB⟩ := (𝓝 y).exists_antitone_basis
  have hex : ∀ m : ℕ, ∃ β : Path y y, Set.range β ⊆ B m ∧
      β ⟨1 / 2, by norm_num⟩ ∈ Uᶜ := fun m ↦ by
    obtain ⟨P, ⟨hP_nhds, hP_pc⟩, hPB⟩ := (path_connected_basis y).mem_iff.mp (hB.mem m)
    obtain ⟨k, hk⟩ := (hy.eventually hP_nhds).exists
    obtain ⟨γ, hγ⟩ := hP_pc.joinedIn y (mem_of_mem_nhds hP_nhds) (u k) hk
    refine ⟨γ.trans γ.symm, ?_, ?_⟩
    · rw [Path.trans_range, Path.symm_range, Set.union_self]
      exact (Set.range_subset_iff.mpr hγ).trans hPB
    · have hhalf : (γ.trans γ.symm) ⟨1 / 2, by norm_num⟩ = u k := by
        rw [← Path.extend_extends', Path.extend_trans_of_le_half _ _ (le_refl _)]
        norm_num
      rw [hhalf]
      exact hu k
  choose β hβ_range hβ_mid using hex
  let Γ : C(unitIntervalProbe (), Y) :=
    ⟨stitchedCurve y β, continuous_stitchedCurve y β B hB hβ_range⟩
  have hΓ_open : IsOpen (Γ ⁻¹' U) := by
    rw [TopologicalSpace.generatedBy, isOpen_iSup_iff] at hU
    have hU0 := hU (); rw [isOpen_iSup_iff] at hU0
    exact isOpen_coinduced.mp (hU0 Γ)
  have h0_mem : (0 : unitInterval) ∈ Γ ⁻¹' U := by
    change stitchedCurve y β 0 ∈ U; simpa [stitchedCurve] using hyU
  let midPt (m : ℕ) : unitInterval :=
    ⟨(harmonicPt (m + 1) + harmonicPt m) / 2, by
      have h1 := (harmonicPt_pos (m + 1)).le
      have h2 := (harmonicPt_pos m).le
      have h3 : harmonicPt m ≤ 1 :=
        harmonicPt_zero ▸ harmonicPt_strictAnti.antitone (Nat.zero_le m)
      have h4 : harmonicPt (m + 1) ≤ 1 :=
        (harmonicPt_strictAnti (Nat.lt_succ_self m)).le.trans h3
      constructor <;> linarith⟩
  have hmid_tendsto : Tendsto midPt atTop (𝓝 (0 : unitInterval)) := by
    rw [tendsto_subtype_rng]
    have hsum : Tendsto (fun m : ℕ ↦ (harmonicPt (m + 1) + harmonicPt m) / 2)
        atTop (𝓝 ((0 + 0) / 2)) :=
      ((tendsto_harmonicPt.comp (tendsto_add_atTop_nat 1)).add tendsto_harmonicPt).div_const 2
    simpa using hsum
  obtain ⟨m, hm⟩ := (hmid_tendsto.eventually (hΓ_open.mem_nhds h0_mem)).exists
  have hm_val : Γ (midPt m) = β m ⟨1 / 2, by norm_num⟩ := by
    have hlt := (harmonicPt_strictAnti (Nat.lt_succ_self m)).le
    have hmem : ((midPt m : unitInterval) : ℝ) ∈ Set.Icc (harmonicPt (m + 1)) (harmonicPt m) := by
      dsimp [midPt]; constructor <;> linarith
    change stitchedCurve y β (midPt m) = _
    rw [stitchedCurve_eq_on_Icc y β m hmem]; dsimp [midPt]; rw [stitchParam_midpoint]
  exact hβ_mid m (hm_val ▸ hm)

/-- Every pseudometrizable locally path-connected topological space is generated by the closed unit
interval $[0, 1]$. -/
theorem isGeneratedBy_unitInterval_of_pseudoMetrizable_locallyPathConnected
    (Y : Type*) [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [LocallyPathConnectedSpace Y] : IsGeneratedBy unitIntervalProbe Y :=
  isGeneratedBy_unitInterval_of_firstCountable_locallyPathConnected Y

end HarmonicStitching

end Topology

namespace DeltaGeneratedSpace

/-- The closed unit interval $[0, 1]$ is delta-generated, as a continuous clamping retract of
$\mathbb{R}^1$. -/
instance instUnitInterval : DeltaGeneratedSpace unitInterval := by
  let r : (Fin 1 → ℝ) → unitInterval := fun x ↦ Set.projIcc 0 1 zero_le_one (x 0)
  let s : unitInterval → (Fin 1 → ℝ) := fun t _ ↦ (t : ℝ)
  have hr : Continuous r := continuous_projIcc.comp (continuous_apply 0)
  have hs : Continuous s := continuous_pi fun _ ↦ continuous_subtype_val
  exact (IsQuotientMap.of_inverse hs hr fun t ↦ Set.projIcc_val zero_le_one t).isGeneratedBy

/-- Every topological space $Y$ that is both first-countable and locally path-connected is
delta-generated. Kept as a `theorem` rather than a global `instance` to avoid a typeclass cycle
with `DeltaGeneratedSpace → LocallyPathConnectedSpace`. -/
theorem of_firstCountable_locallyPathConnected
    (Y : Type*) [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyPathConnectedSpace Y] :
    DeltaGeneratedSpace Y :=
  (Topology.isGeneratedBy_unitInterval_of_firstCountable_locallyPathConnected Y).trans
    (fun _ ↦ instUnitInterval)

/-- Every pseudometrizable locally path-connected topological space is delta-generated. -/
theorem of_pseudoMetrizable_locallyPathConnected
    (Y : Type*) [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [LocallyPathConnectedSpace Y] : DeltaGeneratedSpace Y :=
  of_firstCountable_locallyPathConnected Y

/-- Every real seminormed space $E$ is delta-generated. -/
instance instSeminormedSpace (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] : DeltaGeneratedSpace E :=
  of_firstCountable_locallyPathConnected E

end DeltaGeneratedSpace

/-- Every convex subset $s \subseteq E$ of a real seminormed space is generated by the closed unit
interval $[0, 1]$ in the subspace topology. -/
theorem Convex.isGeneratedBy_unitInterval {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : IsGeneratedBy Topology.unitIntervalProbe s := by
  have hlpc : LocallyPathConnectedSpace s := hs.locallyPathConnectedSpace
  exact Topology.isGeneratedBy_unitInterval_of_firstCountable_locallyPathConnected s

/-- Every convex subset $s \subseteq E$ of a real seminormed space is delta-generated in the
subspace topology. -/
theorem Convex.deltaGeneratedSpace {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : DeltaGeneratedSpace s := by
  have hlpc : LocallyPathConnectedSpace s := hs.locallyPathConnectedSpace
  exact DeltaGeneratedSpace.of_firstCountable_locallyPathConnected s

namespace Topology

/-- The closed unit interval $[0, 1]$ is locally path-connected. -/
instance instLocallyPathConnectedSpaceUnitInterval :
    LocallyPathConnectedSpace unitInterval := inferInstance

end Topology

namespace DeltaGeneratedSpace

/-- Every finite topological cube $[0, 1]^n = \mathrm{Fin}(n) \to [0, 1]$ is delta-generated. -/
instance instCube (n : ℕ) : DeltaGeneratedSpace (Fin n → unitInterval) :=
  of_firstCountable_locallyPathConnected (Fin n → unitInterval)

end DeltaGeneratedSpace

namespace Convexity.StdSimplex

/-- Every finite-dimensional standard topological simplex $\mathrm{StdSimplex}\,\mathbb{R}\,M$
($M$ finite) is first-countable. -/
instance instFirstCountableTopology (M : Type*) [Finite M] :
    FirstCountableTopology (Convexity.StdSimplex ℝ M) :=
  (isEmbedding_toFun_comp_weights ℝ M).firstCountableTopology

/-- Every finite-dimensional standard topological simplex $\mathrm{StdSimplex}\,\mathbb{R}\,M$
($M$ finite) is locally path-connected. -/
instance instLocallyPathConnectedSpace (M : Type*) [Finite M] :
    LocallyPathConnectedSpace (Convexity.StdSimplex ℝ M) := by
  let S : Set (M → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ M ↦ (t.weights : M → ℝ))
  have hS : LocallyPathConnectedSpace S :=
    (convex_range_toFun_comp_weights ℝ M).locallyPathConnectedSpace
  exact (isEmbedding_toFun_comp_weights ℝ M).toHomeomorph.symm.locallyPathConnectedSpace

end Convexity.StdSimplex

namespace DeltaGeneratedSpace

/-- Every finite-dimensional standard topological simplex $\mathrm{StdSimplex}\,\mathbb{R}\,M$
($M$ finite) is delta-generated. -/
instance instStdSimplex (M : Type*) [Finite M] :
    DeltaGeneratedSpace (Convexity.StdSimplex ℝ M) :=
  of_firstCountable_locallyPathConnected (Convexity.StdSimplex ℝ M)

/-- Every open subset of $\mathbb{R}^n$ is delta-generated in the subspace topology. -/
instance instOpensEuclidean (n : ℕ)
    (U : TopologicalSpace.Opens (Fin n → ℝ)) : DeltaGeneratedSpace U := by
  have hlpc : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  exact of_firstCountable_locallyPathConnected U

end DeltaGeneratedSpace

/-- Every open subset $U \subseteq Y$ of an arbitrary delta-generated topological space $Y$ (whether
first-countable or not) is delta-generated in the subspace topology. -/
theorem IsOpen.deltaGeneratedSpace {Y : Type*} [TopologicalSpace Y] [DeltaGeneratedSpace Y]
    {U : Set Y} (hU : IsOpen U) : DeltaGeneratedSpace U :=
  hU.isGeneratedBy (X := fun n : ℕ ↦ Fin n → ℝ)

namespace DeltaGeneratedSpace

/-- Every bundled open subset `U : TopologicalSpace.Opens Y` of a delta-generated space $Y$ is
delta-generated. -/
instance instOpens {Y : Type*} [TopologicalSpace Y] [DeltaGeneratedSpace Y]
    (U : TopologicalSpace.Opens Y) : DeltaGeneratedSpace U :=
  U.isOpen.deltaGeneratedSpace

end DeltaGeneratedSpace

/-- The domain of any topological open embedding into a delta-generated space is delta-generated. -/
theorem Topology.IsOpenEmbedding.deltaGeneratedSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [DeltaGeneratedSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) : DeltaGeneratedSpace X :=
  hf.isGeneratedBy (X := fun n : ℕ ↦ Fin n → ℝ)

/-! ### 3. Dugger–Vogt Equivalence of Geometric Probe Families -/

namespace Topology

/-- The closed unit interval $[0, 1]$ is generated by the cube family
$([0, 1]^n)_{n \in \mathbb{N}}$. -/
theorem isGeneratedBy_cubeProbe_unitInterval : IsGeneratedBy cubeProbe unitInterval := by
  have h1 : IsGeneratedBy cubeProbe (cubeProbe 1) := inferInstance
  exact (Homeomorph.funUnique (Fin 1) unitInterval).isQuotientMap.isGeneratedBy

/-- The closed unit interval $[0, 1]$ is generated by the standard simplex family
$(\Delta^n)_{n \in \mathbb{N}}$. -/
theorem isGeneratedBy_stdSimplexProbe_unitInterval :
    IsGeneratedBy stdSimplexProbe unitInterval := by
  have h1 : IsGeneratedBy stdSimplexProbe (stdSimplexProbe 1) := inferInstance
  exact Convexity.StdSimplex.homeomorphI.isQuotientMap.isGeneratedBy

/-- Every Euclidean space $\mathbb{R}^n$ is generated by the closed unit interval $[0, 1]$. -/
instance instIsGeneratedByUnitIntervalEuclideanProbe (n : ℕ) :
    IsGeneratedBy unitIntervalProbe (euclideanProbe n) :=
  isGeneratedBy_unitInterval_of_firstCountable_locallyPathConnected (Fin n → ℝ)

/-- Every finite cube $[0, 1]^n$ is generated by the closed unit interval $[0, 1]$. -/
instance instIsGeneratedByUnitIntervalCubeProbe (n : ℕ) :
    IsGeneratedBy unitIntervalProbe (cubeProbe n) :=
  isGeneratedBy_unitInterval_of_firstCountable_locallyPathConnected (Fin n → unitInterval)

/-- Every standard topological $n$-simplex $\Delta^n$ is generated by the closed unit interval
$[0, 1]$. -/
instance instIsGeneratedByUnitIntervalStdSimplexProbe (n : ℕ) :
    IsGeneratedBy unitIntervalProbe (stdSimplexProbe n) :=
  isGeneratedBy_unitInterval_of_firstCountable_locallyPathConnected
    (Convexity.StdSimplex ℝ (Fin (n + 1)))

end Topology

namespace TopologicalSpace

/-- **Dugger–Vogt topology identity ($[0, 1]$ vs. $\mathbb{R}^n$).** On every topological space $Y$,
the topology generated by $[0, 1]$ coincides with the delta-generated topology coinduced by
$(\mathbb{R}^n)_{n \in \mathbb{N}}$. -/
@[simp, grind =]
theorem generatedBy_unitIntervalProbe_eq (Y : Type*) [TopologicalSpace Y] :
    generatedBy Topology.unitIntervalProbe (Y := Y) =
      generatedBy (fun n : ℕ ↦ Fin n → ℝ) (Y := Y) :=
  generatedBy_eq_generatedBy (fun _ ↦ DeltaGeneratedSpace.instUnitInterval)
    Topology.instIsGeneratedByUnitIntervalEuclideanProbe

/-- **Dugger–Vogt topology identity ($[0, 1]^n$ vs. $\mathbb{R}^n$).** On every topological space
$Y$, the topology generated by all cubes $([0, 1]^n)_{n \in \mathbb{N}}$ coincides with the
delta-generated topology coinduced by $(\mathbb{R}^n)_{n \in \mathbb{N}}$. -/
@[simp, grind =]
theorem generatedBy_cubeProbe_eq (Y : Type*) [TopologicalSpace Y] :
    generatedBy Topology.cubeProbe (Y := Y) =
      generatedBy (fun n : ℕ ↦ Fin n → ℝ) (Y := Y) :=
  (generatedBy_eq_generatedBy Topology.instIsGeneratedByUnitIntervalCubeProbe
    (fun _ ↦ Topology.isGeneratedBy_cubeProbe_unitInterval)).trans
    (generatedBy_unitIntervalProbe_eq Y)

/-- **Dugger–Vogt topology identity ($\Delta^n$ vs. $\mathbb{R}^n$).** On every topological space
$Y$, the topology generated by all standard simplices $(\Delta^n)_{n \in \mathbb{N}}$ coincides with
the delta-generated topology coinduced by $(\mathbb{R}^n)_{n \in \mathbb{N}}$. -/
@[simp, grind =]
theorem generatedBy_stdSimplexProbe_eq (Y : Type*) [TopologicalSpace Y] :
    generatedBy Topology.stdSimplexProbe (Y := Y) =
      generatedBy (fun n : ℕ ↦ Fin n → ℝ) (Y := Y) :=
  (generatedBy_eq_generatedBy Topology.instIsGeneratedByUnitIntervalStdSimplexProbe
    (fun _ ↦ Topology.isGeneratedBy_stdSimplexProbe_unitInterval)).trans
    (generatedBy_unitIntervalProbe_eq Y)

end TopologicalSpace

namespace Topology

/-- A topological space $Y$ is delta-generated if and only if it is generated by the closed unit
interval $[0, 1]$. -/
theorem deltaGeneratedSpace_iff_isGeneratedBy_unitIntervalProbe (Y : Type*) [TopologicalSpace Y] :
    DeltaGeneratedSpace Y ↔ IsGeneratedBy unitIntervalProbe Y :=
  isGeneratedBy_iff_of_forall_isGeneratedBy instIsGeneratedByUnitIntervalEuclideanProbe
    (fun _ ↦ DeltaGeneratedSpace.instUnitInterval)

/-- A topological space $Y$ is delta-generated if and only if it is generated by the cube family
$([0, 1]^n)_{n \in \mathbb{N}}$. -/
theorem deltaGeneratedSpace_iff_isGeneratedBy_cubeProbe (Y : Type*) [TopologicalSpace Y] :
    DeltaGeneratedSpace Y ↔ IsGeneratedBy cubeProbe Y :=
  (deltaGeneratedSpace_iff_isGeneratedBy_unitIntervalProbe Y).trans
    (isGeneratedBy_iff_of_forall_isGeneratedBy (fun _ ↦ isGeneratedBy_cubeProbe_unitInterval)
      instIsGeneratedByUnitIntervalCubeProbe)

/-- A topological space $Y$ is delta-generated if and only if it is generated by the standard
simplex family $(\Delta^n)_{n \in \mathbb{N}}$. -/
theorem deltaGeneratedSpace_iff_isGeneratedBy_stdSimplexProbe (Y : Type*) [TopologicalSpace Y] :
    DeltaGeneratedSpace Y ↔ IsGeneratedBy stdSimplexProbe Y :=
  (deltaGeneratedSpace_iff_isGeneratedBy_unitIntervalProbe Y).trans
    (isGeneratedBy_iff_of_forall_isGeneratedBy (fun _ ↦ isGeneratedBy_stdSimplexProbe_unitInterval)
      instIsGeneratedByUnitIntervalStdSimplexProbe)

/-- **Dugger–Vogt equivalence of geometric probe families (`List.TFAE`).** For every topological
space $Y$, being delta-generated (`DeltaGeneratedSpace Y`), $[0, 1]$-generated, cube-generated, and
simplex-generated are equivalent. -/
theorem deltaGeneratedSpace_tfae (Y : Type*) [TopologicalSpace Y] :
    [DeltaGeneratedSpace Y, IsGeneratedBy unitIntervalProbe Y,
      IsGeneratedBy cubeProbe Y, IsGeneratedBy stdSimplexProbe Y].TFAE := by
  tfae_have 1 ↔ 2 := deltaGeneratedSpace_iff_isGeneratedBy_unitIntervalProbe Y
  tfae_have 1 ↔ 3 := deltaGeneratedSpace_iff_isGeneratedBy_cubeProbe Y
  tfae_have 1 ↔ 4 := deltaGeneratedSpace_iff_isGeneratedBy_stdSimplexProbe Y
  tfae_finish

/-- A map $g : Y \to Z$ between topological spaces is $[0, 1]$-continuous if and only if it is
Euclidean-continuous (`ContinuousGeneratedBy euclideanProbe g`). -/
@[simp, grind =]
theorem continuousGeneratedBy_unitIntervalProbe_iff
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (g : Y → Z) :
    ContinuousGeneratedBy unitIntervalProbe g ↔
      ContinuousGeneratedBy (fun n : ℕ ↦ Fin n → ℝ) g :=
  continuousGeneratedBy_iff_of_forall_isGeneratedBy (fun _ ↦ DeltaGeneratedSpace.instUnitInterval)
    instIsGeneratedByUnitIntervalEuclideanProbe

/-- A map $g : Y \to Z$ between topological spaces is cube-continuous if and only if it is
Euclidean-continuous. -/
@[simp, grind =]
theorem continuousGeneratedBy_cubeProbe_iff
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (g : Y → Z) :
    ContinuousGeneratedBy cubeProbe g ↔
      ContinuousGeneratedBy (fun n : ℕ ↦ Fin n → ℝ) g :=
  (continuousGeneratedBy_iff_of_forall_isGeneratedBy instIsGeneratedByUnitIntervalCubeProbe
    (fun _ ↦ isGeneratedBy_cubeProbe_unitInterval)).trans
    (continuousGeneratedBy_unitIntervalProbe_iff g)

/-- A map $g : Y \to Z$ between topological spaces is simplex-continuous if and only if it is
Euclidean-continuous. -/
@[simp, grind =]
theorem continuousGeneratedBy_stdSimplexProbe_iff
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (g : Y → Z) :
    ContinuousGeneratedBy stdSimplexProbe g ↔
      ContinuousGeneratedBy (fun n : ℕ ↦ Fin n → ℝ) g :=
  (continuousGeneratedBy_iff_of_forall_isGeneratedBy instIsGeneratedByUnitIntervalStdSimplexProbe
    (fun _ ↦ isGeneratedBy_stdSimplexProbe_unitInterval)).trans
    (continuousGeneratedBy_unitIntervalProbe_iff g)

/-- Four-way `List.TFAE` equivalence of probe-continuity across Euclidean spaces, $[0, 1]$, finite
cubes, and standard simplices. -/
theorem continuousGeneratedBy_geometricProbes_tfae
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (g : Y → Z) :
    [ContinuousGeneratedBy (fun n : ℕ ↦ Fin n → ℝ) g, ContinuousGeneratedBy unitIntervalProbe g,
      ContinuousGeneratedBy cubeProbe g, ContinuousGeneratedBy stdSimplexProbe g].TFAE := by
  tfae_have 2 ↔ 1 := continuousGeneratedBy_unitIntervalProbe_iff g
  tfae_have 3 ↔ 1 := continuousGeneratedBy_cubeProbe_iff g
  tfae_have 4 ↔ 1 := continuousGeneratedBy_stdSimplexProbe_iff g
  tfae_finish

end Topology

section CategoricalProbeEquivalences

universe u

/-- Every Euclidean space $\mathbb{R}^n$ is generated by the cube family
$([0, 1]^m)_{m \in \mathbb{N}}$. -/
theorem Topology.isGeneratedBy_cubeProbe_euclideanProbe (n : ℕ) :
    IsGeneratedBy Topology.cubeProbe (Fin n → ℝ) :=
  (Topology.instIsGeneratedByUnitIntervalEuclideanProbe n).trans
    (fun _ ↦ Topology.isGeneratedBy_cubeProbe_unitInterval)

/-- Every Euclidean space $\mathbb{R}^n$ is generated by the standard simplex family
$(\Delta^m)_{m \in \mathbb{N}}$. -/
theorem Topology.isGeneratedBy_stdSimplexProbe_euclideanProbe (n : ℕ) :
    IsGeneratedBy Topology.stdSimplexProbe (Fin n → ℝ) :=
  (Topology.instIsGeneratedByUnitIntervalEuclideanProbe n).trans
    (fun _ ↦ Topology.isGeneratedBy_stdSimplexProbe_unitInterval)

namespace DeltaGenerated

/-- Categorical equivalence between `DeltaGenerated.{u}` and the category of $[0, 1]$-generated
topological spaces. -/
def equivUnitIntervalProbe :
    DeltaGenerated.{u} ≌ GeneratedByTopCat.{u} Topology.unitIntervalProbe :=
  GeneratedByTopCat.changeProbesEquivalence
    Topology.instIsGeneratedByUnitIntervalEuclideanProbe
    (fun _ ↦ DeltaGeneratedSpace.instUnitInterval)

/-- Definitional unfolding of `DeltaGenerated.equivUnitIntervalProbe`. -/
theorem equivUnitIntervalProbe_def :
    equivUnitIntervalProbe.{u} =
      GeneratedByTopCat.changeProbesEquivalence
        Topology.instIsGeneratedByUnitIntervalEuclideanProbe
        (fun _ ↦ DeltaGeneratedSpace.instUnitInterval) := rfl

/-- Underlying `TopCat` object of `DeltaGenerated.equivUnitIntervalProbe.functor`. -/
@[simp] theorem equivUnitIntervalProbe_functor_obj_obj (X : DeltaGenerated.{u}) :
    (equivUnitIntervalProbe.{u}.functor.obj X).obj = X.obj := rfl

/-- Underlying `TopCat` object of `DeltaGenerated.equivUnitIntervalProbe.inverse`. -/
@[simp] theorem equivUnitIntervalProbe_inverse_obj_obj
    (X : GeneratedByTopCat.{u} Topology.unitIntervalProbe) :
    (equivUnitIntervalProbe.{u}.inverse.obj X).obj = X.obj := rfl

/-- Categorical equivalence between `DeltaGenerated.{u}` and the category of cube-generated
topological spaces. -/
def equivCubeProbe :
    DeltaGenerated.{u} ≌ GeneratedByTopCat.{u} Topology.cubeProbe :=
  GeneratedByTopCat.changeProbesEquivalence
    Topology.isGeneratedBy_cubeProbe_euclideanProbe
    DeltaGeneratedSpace.instCube

/-- Definitional unfolding of `DeltaGenerated.equivCubeProbe`. -/
theorem equivCubeProbe_def :
    equivCubeProbe.{u} =
      GeneratedByTopCat.changeProbesEquivalence
        Topology.isGeneratedBy_cubeProbe_euclideanProbe
        DeltaGeneratedSpace.instCube := rfl

/-- Underlying `TopCat` object of `DeltaGenerated.equivCubeProbe.functor`. -/
@[simp] theorem equivCubeProbe_functor_obj_obj (X : DeltaGenerated.{u}) :
    (equivCubeProbe.{u}.functor.obj X).obj = X.obj := rfl

/-- Underlying `TopCat` object of `DeltaGenerated.equivCubeProbe.inverse`. -/
@[simp] theorem equivCubeProbe_inverse_obj_obj (X : GeneratedByTopCat.{u} Topology.cubeProbe) :
    (equivCubeProbe.{u}.inverse.obj X).obj = X.obj := rfl

/-- Categorical equivalence between `DeltaGenerated.{u}` and the category of simplex-generated
topological spaces. -/
noncomputable def equivStdSimplexProbe :
    DeltaGenerated.{u} ≌ GeneratedByTopCat.{u} Topology.stdSimplexProbe :=
  GeneratedByTopCat.changeProbesEquivalence
    Topology.isGeneratedBy_stdSimplexProbe_euclideanProbe
    (fun m ↦ DeltaGeneratedSpace.instStdSimplex (Fin (m + 1)))

/-- Definitional unfolding of `DeltaGenerated.equivStdSimplexProbe`. -/
theorem equivStdSimplexProbe_def :
    equivStdSimplexProbe.{u} =
      GeneratedByTopCat.changeProbesEquivalence
        Topology.isGeneratedBy_stdSimplexProbe_euclideanProbe
        (fun m ↦ DeltaGeneratedSpace.instStdSimplex (Fin (m + 1))) := rfl

/-- Underlying `TopCat` object of `DeltaGenerated.equivStdSimplexProbe.functor`. -/
@[simp] theorem equivStdSimplexProbe_functor_obj_obj (X : DeltaGenerated.{u}) :
    (equivStdSimplexProbe.{u}.functor.obj X).obj = X.obj := rfl

/-- Underlying `TopCat` object of `DeltaGenerated.equivStdSimplexProbe.inverse`. -/
@[simp] theorem equivStdSimplexProbe_inverse_obj_obj
    (X : GeneratedByTopCat.{u} Topology.stdSimplexProbe) :
    (equivStdSimplexProbe.{u}.inverse.obj X).obj = X.obj := rfl

end DeltaGenerated

end CategoricalProbeEquivalences

/-! ### 4. Cartesian Closedness, Quotient Products, and `CGWH` Hierarchy Separation -/

section CartesianClosedAndHierarchy

universe u v

/-- Every Euclidean probe space $\mathbb{R}^n = \mathrm{Fin}(n) \to \mathbb{R}$ is locally
compact, supplying the first Escardó–Lawson–Simpson hypothesis for `DeltaGenerated.{u}` and
`ContinuousGeneratedByCat.{u} (fun n ↦ Fin n → ℝ)`. -/
theorem Topology.locallyCompactSpace_euclideanProbe (n : ℕ) :
    LocallyCompactSpace (euclideanProbe n) := inferInstance

namespace DeltaGeneratedSpace

/-- Binary products $\mathbb{R}^m \times \mathbb{R}^n$ of Euclidean probe spaces are
delta-generated, supplying the second Escardó–Lawson–Simpson hypothesis so that
`MonoidalClosed DeltaGenerated.{u}` and
`MonoidalClosed (ContinuousGeneratedByCat.{u} (fun n ↦ Fin n → ℝ))` synthesize automatically. -/
instance instProdEuclidean (m n : ℕ) :
    DeltaGeneratedSpace ((Fin m → ℝ) × (Fin n → ℝ)) :=
  of_firstCountable_locallyPathConnected ((Fin m → ℝ) × (Fin n → ℝ))

end DeltaGeneratedSpace

/-- Binary $\Delta$-products preserve quotient maps between delta-generated spaces: if
$p : A \to B$ and $q : C \to D$ are quotient maps between delta-generated spaces, then their
refined product `WithGeneratedByTopology.prodMap (fun n ↦ Fin n → ℝ) p q` is a quotient map. -/
theorem Topology.IsQuotientMap.deltaGenerated_prodMap {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    [DeltaGeneratedSpace A] [DeltaGeneratedSpace B]
    [DeltaGeneratedSpace C] [DeltaGeneratedSpace D]
    {p : A → B} {q : C → D} (hp : IsQuotientMap p) (hq : IsQuotientMap q) :
    IsQuotientMap (WithGeneratedByTopology.prodMap (fun n : ℕ ↦ Fin n → ℝ)
      p q hp.continuous hq.continuous) :=
  hp.withGeneratedByTopology_prodMap hq

/-- Every delta-generated space is compactly generated with respect to compact Hausdorff probes in
every universe $u$ (via `DeltaGeneratedSpace → SequentialSpace → UCompactlyGeneratedSpace.{u}`). -/
theorem DeltaGeneratedSpace.uCompactlyGeneratedSpace (Y : Type v) [TopologicalSpace Y]
    [DeltaGeneratedSpace Y] : UCompactlyGeneratedSpace.{u} Y := inferInstance

/-- Every delta-generated space is compactly generated (`CompactlyGeneratedSpace`). -/
theorem DeltaGeneratedSpace.compactlyGeneratedSpace (Y : Type u) [TopologicalSpace Y]
    [DeltaGeneratedSpace Y] : CompactlyGeneratedSpace Y := inferInstance

/-- Every delta-generated `u`-weak Hausdorff space is `u`-CGWH (`UCGWHSpace.{u}`). -/
theorem DeltaGeneratedSpace.uCGWHSpace {Y : Type v} [TopologicalSpace Y]
    [DeltaGeneratedSpace Y] [UWeakHausdorffSpace.{u} Y] : UCGWHSpace.{u} Y := inferInstance

/-- Every delta-generated Hausdorff (`T2Space`) space is compactly generated weak Hausdorff
(`CGWHSpace`). -/
theorem DeltaGeneratedSpace.cgwhSpace_of_t2 {Y : Type u} [TopologicalSpace Y]
    [DeltaGeneratedSpace Y] [T2Space Y] : CGWHSpace Y := inferInstance

/-- Every continuous map from $\mathbb{R}^n$ into a totally disconnected space $Z$ is constant. -/
theorem Topology.continuousMap_euclideanProbe_eq_const_of_totallyDisconnected
    {Z : Type*} [TopologicalSpace Z] [TotallyDisconnectedSpace Z] {n : ℕ}
    (f : C(Topology.euclideanProbe n, Z)) (x y : Topology.euclideanProbe n) : f x = f y :=
  TotallyDisconnectedSpace.eq_of_continuous f f.continuous x y

/-- On any totally disconnected space $Z$, the delta-generated topology coinduced by all continuous
maps $\mathbb{R}^n \to Z$ is the discrete topology `⊥`. -/
@[simp, grind =]
theorem TopologicalSpace.generatedBy_euclideanProbe_eq_bot_of_totallyDisconnected
    (Z : Type*) [TopologicalSpace Z] [TotallyDisconnectedSpace Z] :
    TopologicalSpace.generatedBy (fun n : ℕ ↦ Fin n → ℝ) (Y := Z) = ⊥ := by
  rw [eq_bot_iff]; intro U _
  rw [TopologicalSpace.generatedBy, isOpen_iSup_iff]; intro n
  rw [isOpen_iSup_iff]; intro f; rw [isOpen_coinduced]
  have hconst : ∀ x : Fin n → ℝ, f x = f 0 :=
    fun x ↦ TotallyDisconnectedSpace.eq_of_continuous f f.continuous x 0
  by_cases h0 : f 0 ∈ U
  · convert isOpen_univ; ext x; simp [hconst x, h0]
  · convert isOpen_empty; ext x; simp [hconst x, h0]

namespace DeltaGeneratedSpace

/-- The delta-generated coreflection $k_\Delta Z$ (`DeltaGeneratedSpace.of (Y := Z)`) of any
totally disconnected space $Z$ carries the discrete topology. -/
instance instDiscreteTopologyOfTotallyDisconnected
    (Z : Type*) [TopologicalSpace Z] [TotallyDisconnectedSpace Z] :
    DiscreteTopology (DeltaGeneratedSpace.of (Y := Z)) := by
  rw [discreteTopology_iff_forall_isOpen]; intro U
  rw [WithGeneratedByTopology.isOpen_iff]; intro n f
  have hconst : ∀ x : Fin n → ℝ, f x = f 0 :=
    fun x ↦ TotallyDisconnectedSpace.eq_of_continuous f f.continuous x 0
  by_cases h0 : f 0 ∈ WithGeneratedByTopology.equiv.symm ⁻¹' U
  · convert isOpen_univ; ext x; simp [hconst x, h0]
  · convert isOpen_empty; ext x; simp [hconst x, h0]

/-- Every discrete topological space is delta-generated. -/
instance instOfDiscreteTopology
    (Z : Type*) [TopologicalSpace Z] [DiscreteTopology Z] : DeltaGeneratedSpace Z := by
  rw [DeltaGeneratedSpace, IsGeneratedBy.iff_le_generatedBy, DiscreteTopology.eq_bot (α := Z)]
  exact bot_le

/-- A totally disconnected topological space $Z$ is delta-generated if and only if $Z$ is
discrete. -/
theorem iff_discreteTopology_of_totallyDisconnected
    (Z : Type*) [TopologicalSpace Z] [TotallyDisconnectedSpace Z] :
    DeltaGeneratedSpace Z ↔ DiscreteTopology Z :=
  ⟨fun _ ↦ (IsGeneratedBy.homeomorph (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Z)).discreteTopology,
    fun _ ↦ inferInstance⟩

end DeltaGeneratedSpace

/-- A totally disconnected topological space $Z$ is locally path-connected if and only if $Z$ is
discrete. -/
theorem LocallyPathConnectedSpace.iff_discreteTopology_of_totallyDisconnected
    (Z : Type*) [TopologicalSpace Z] [TotallyDisconnectedSpace Z] :
    LocallyPathConnectedSpace Z ↔ DiscreteTopology Z := by
  refine ⟨fun _ ↦ discreteTopology_iff_isOpen_singleton.mpr fun z ↦ ?_, fun _ ↦ inferInstance⟩
  have hsub : pathComponent z = {z} :=
    Set.Subset.antisymm
      ((pathComponent_subset_component z).trans_eq (connectedComponent_eq_singleton z))
      (Set.singleton_subset_iff.mpr (mem_pathComponent_self z))
  exact hsub ▸ IsOpen.pathComponent z

namespace Topology

/-- The rational line $\mathbb{Q}$ is not discrete ($1 / (n + 1) \to 0$). -/
theorem not_discreteTopology_rat : ¬ DiscreteTopology ℚ := by
  intro _
  have hopen : IsOpen ({(0 : ℚ)} : Set ℚ) := isOpen_discrete _
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℚ) + 1)⁻¹) atTop (𝓝 (0 : ℚ)) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := (htend.eventually (hopen.mem_nhds rfl)).exists
  exact (show (0 : ℚ) < ((n : ℚ) + 1)⁻¹ by positivity).ne' (Set.mem_singleton_iff.mp hn)

/-- The rational line $\mathbb{Q}$ is not locally path-connected. -/
theorem not_locallyPathConnectedSpace_rat : ¬ LocallyPathConnectedSpace ℚ :=
  (LocallyPathConnectedSpace.iff_discreteTopology_of_totallyDisconnected ℚ).not.mpr
    not_discreteTopology_rat

/-- The rational line $\mathbb{Q}$ is not delta-generated. -/
theorem not_deltaGeneratedSpace_rat : ¬ DeltaGeneratedSpace ℚ :=
  (DeltaGeneratedSpace.iff_discreteTopology_of_totallyDisconnected ℚ).not.mpr
    not_discreteTopology_rat

/-- The delta-generated coreflection $k_\Delta \mathbb{Q}$ of the rational line is discrete. -/
theorem discreteTopology_deltaGeneratedOf_rat :
    DiscreteTopology (DeltaGeneratedSpace.of (Y := ℚ)) := inferInstance

/-- The Cantor space $2^{\mathbb{N}} = (\mathbb{N} \to \mathrm{Bool})$ is not discrete. -/
theorem not_discreteTopology_cantor : ¬ DiscreteTopology (ℕ → Bool) := by
  intro _
  have hopen : IsOpen ({(fun _ : ℕ ↦ true)} : Set (ℕ → Bool)) := isOpen_discrete _
  let u : ℕ → ℕ → Bool := fun n k ↦ decide (k < n)
  have htend : Tendsto u atTop (𝓝 (fun _ : ℕ ↦ true)) := by
    rw [tendsto_pi_nhds]; intro k
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_gt_atTop k] with n hn; simp [u, hn]
  obtain ⟨n, hn⟩ := (htend.eventually (hopen.mem_nhds rfl)).exists
  have htrue : u n n = true := congrFun (Set.mem_singleton_iff.mp hn) n
  simp [u] at htrue

/-- The Cantor space $2^{\mathbb{N}} = (\mathbb{N} \to \mathrm{Bool})$ is not locally
path-connected. -/
theorem not_locallyPathConnectedSpace_cantor : ¬ LocallyPathConnectedSpace (ℕ → Bool) :=
  (LocallyPathConnectedSpace.iff_discreteTopology_of_totallyDisconnected (ℕ → Bool)).not.mpr
    not_discreteTopology_cantor

/-- The Cantor space $2^{\mathbb{N}} = (\mathbb{N} \to \mathrm{Bool})$ is not delta-generated,
despite being metrizable, compact Hausdorff, and `CGWH`. -/
theorem not_deltaGeneratedSpace_cantor : ¬ DeltaGeneratedSpace (ℕ → Bool) :=
  (DeltaGeneratedSpace.iff_discreteTopology_of_totallyDisconnected (ℕ → Bool)).not.mpr
    not_discreteTopology_cantor

/-- The delta-generated coreflection $k_\Delta(2^{\mathbb{N}})$ of the Cantor space is discrete. -/
theorem discreteTopology_deltaGeneratedOf_cantor :
    DiscreteTopology (DeltaGeneratedSpace.of (Y := ℕ → Bool)) := inferInstance

end Topology

namespace TopologicalSpace.LineWithTwoOrigins

/-- The line with two origins `TopologicalSpace.LineWithTwoOrigins` is delta-generated, being a
quotient of $\mathbb{R} \times \mathrm{Bool} \cong \mathbb{R} \sqcup \mathbb{R}$. -/
instance instDeltaGeneratedSpace :
    DeltaGeneratedSpace TopologicalSpace.LineWithTwoOrigins := by
  have hRB : DeltaGeneratedSpace (ℝ × Bool) :=
    DeltaGeneratedSpace.of_firstCountable_locallyPathConnected (ℝ × Bool)
  exact Quotient.isGeneratedBy

end TopologicalSpace.LineWithTwoOrigins

namespace Topology

/-- Non-vacuity witness: the unit interval $[0, 1]$ is a nontrivial compact Hausdorff (hence
`CGWH`) delta-generated topological space. -/
theorem exists_nontrivial_compact_t2_deltaGenerated :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @CompactSpace X t ∧ @T2Space X t ∧
        @CGWHSpace X t ∧ @DeltaGeneratedSpace X t :=
  ⟨unitInterval, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- **Strictness of $\mathbf{\Delta} \cap \mathbf{Haus} \subsetneq \mathbf{CompHaus} \subseteq
\mathbf{CGWH}$ on nontrivial spaces.** The Cantor space $\mathbb{N} \to \mathrm{Bool}$ is a
nontrivial compact, metrizable, Hausdorff, `CGWH`, totally disconnected, non-discrete space that is
neither locally path-connected nor delta-generated. -/
theorem exists_nontrivial_compact_cgwh_not_deltaGenerated :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @CompactSpace X t ∧ @TopologicalSpace.MetrizableSpace X t ∧
        @T2Space X t ∧ @CGWHSpace X t ∧ @TotallyDisconnectedSpace X t ∧
        ¬ @DiscreteTopology X t ∧ ¬ @LocallyPathConnectedSpace X t ∧
        ¬ @DeltaGeneratedSpace X t :=
  ⟨ℕ → Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, not_discreteTopology_cantor,
    not_locallyPathConnectedSpace_cantor, not_deltaGeneratedSpace_cantor⟩

/-- **Strictness of $\mathbf{\Delta} \cap \mathbf{Haus} \subsetneq \mathbf{CGWH}$ on non-compact
nontrivial spaces.** The rational line $\mathbb{Q}$ is a nontrivial metrizable, Hausdorff, `CGWH`,
totally disconnected, non-discrete space that is neither locally path-connected nor
delta-generated. -/
theorem exists_nontrivial_cgwh_not_deltaGenerated :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @TopologicalSpace.MetrizableSpace X t ∧ @T2Space X t ∧
        @CGWHSpace X t ∧ @TotallyDisconnectedSpace X t ∧ ¬ @DiscreteTopology X t ∧
        ¬ @LocallyPathConnectedSpace X t ∧ ¬ @DeltaGeneratedSpace X t :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_discreteTopology_rat, not_locallyPathConnectedSpace_rat,
    not_deltaGeneratedSpace_rat⟩

/-- **Strictness of $\mathbf{\Delta} \cap \mathbf{Haus} \subsetneq \mathbf{\Delta}$ on nontrivial
spaces.** The line with two origins `TopologicalSpace.LineWithTwoOrigins` is a nontrivial
delta-generated, locally Hausdorff, $T_1$ topological space that is not weak Hausdorff
(`¬ WeakHausdorffSpace`). -/
theorem exists_nontrivial_deltaGenerated_not_weakHausdorff :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @DeltaGeneratedSpace X t ∧
        @TopologicalSpace.IsLocallyHausdorff X t ∧ @T1Space X t ∧ ¬ @WeakHausdorffSpace X t :=
  ⟨TopologicalSpace.LineWithTwoOrigins, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, TopologicalSpace.LineWithTwoOrigins.not_weakHausdorffSpace⟩

end Topology

end CartesianClosedAndHierarchy
