module

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import PaperLib.Topology.MetricSpace.QuasiIsometry

import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
import PaperLib.GroupTheory.Index.FiniteIndexRigidity
import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Cut-Pair-Free Gromov Boundaries and Outer Automorphisms of Hyperbolic Groups

This module formalizes topological cut pairs (`PaperLib.TopologicalSpace.HasCutPair`), connected
cut-pair-free sequential Gromov boundaries of word-hyperbolic groups
(`PaperLib.Group.HasConnectedCutPairFreeBoundary`), generating-set and finite-index subgroup
invariance under standard Lean axioms, the Paulin–Bowditch–Levitt outer automorphism finiteness
`megatheorem` (`PaperLib.Group.levitt_bowditch_finite_outerAut_of_cutPairFree_boundary`) together
with its finite-index corollaries, and unconditional base-case and sharpness theorems under standard
Lean axioms.

## Main declarations

- `PaperLib.TopologicalSpace.HasCutPair`, `PaperLib.TopologicalSpace.hasCutPair_def`,
  `PaperLib.TopologicalSpace.hasCutPair_iff`, `PaperLib.Homeomorph.hasCutPair_iff`,
  `PaperLib.TopologicalSpace.hasCutPair_real`,
  `PaperLib.TopologicalSpace.not_hasCutPair_euclidean_fin_two`.
- `PaperLib.Group.HasConnectedCutPairFreeBoundary`,
  `PaperLib.Group.hasConnectedCutPairFreeBoundary_def`,
  `PaperLib.Group.hasConnectedCutPairFreeBoundary_iff`,
  `PaperLib.Group.HasConnectedCutPairFreeBoundary.isWordHyperbolicGroup`,
  `PaperLib.Group.hasConnectedCutPairFreeBoundary_iff_of_isFiniteSymmGenSet`,
  `PaperLib.Group.HasConnectedCutPairFreeBoundary.connectedSpace_and_not_hasCutPair`,
  `PaperLib.MulEquiv.hasConnectedCutPairFreeBoundary_iff`.
- `PaperLib.Group.exists_isQuasiIsometry_subtype_of_finiteIndex`,
  `PaperLib.Group.isWordHyperbolicGroup_subgroup_iff`,
  `PaperLib.Group.hasConnectedCutPairFreeBoundary_subgroup_iff`,
  `PaperLib.Group.isWordHyperbolicGroup_of_injective_finiteIndex`,
  `PaperLib.Group.hasConnectedCutPairFreeBoundary_of_injective_finiteIndex`.
- `PaperLib.Group.levitt_bowditch_finite_outerAut_of_cutPairFree_boundary` (`megatheorem`),
  `PaperLib.Group.finite_outAut_of_finiteIndex_subgroup`,
  `PaperLib.Group.finite_outAut_of_injective_finiteIndex`.
- `PaperLib.Group.not_hasConnectedCutPairFreeBoundary_of_finite`,
  `PaperLib.MulAut.OutAut.finite_of_finite`,
  `PaperLib.FreeGroup.infinite_outAut_fin_two`,
  `PaperLib.FreeGroup.isWordHyperbolic_and_infinite_outAut_fin_two`.
-/

public section

universe u v

open Group

namespace PaperLib

/-! ### 1. Topological Cut Pairs and Euclidean Witnesses -/

namespace TopologicalSpace

/-- A topological space $Z$ **has a cut pair** if there exist two distinct points $x, y \in Z$
whose complement $Z \setminus \{x, y\}$ is not connected. -/
def HasCutPair (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∃ x y : Z, x ≠ y ∧ ¬ IsConnected ({x, y}ᶜ : Set Z)

/-- Definitional unfolding of `PaperLib.TopologicalSpace.HasCutPair`. -/
lemma hasCutPair_def (Z : Type*) [TopologicalSpace Z] :
    HasCutPair Z = (∃ x y : Z, x ≠ y ∧ ¬ IsConnected ({x, y}ᶜ : Set Z)) := propext Iff.rfl

/-- Characterization of `PaperLib.TopologicalSpace.HasCutPair`. -/
@[grind =] theorem hasCutPair_iff {Z : Type*} [TopologicalSpace Z] :
    HasCutPair Z ↔ ∃ x y : Z, x ≠ y ∧ ¬ IsConnected ({x, y}ᶜ : Set Z) := by rfl

private lemma hasCutPair_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : HasCutPair X) : HasCutPair Y := by
  obtain ⟨x, y, hne, hnc⟩ := h
  refine ⟨e x, e y, e.injective.ne hne, fun hconn ↦ hnc ?_⟩
  have him : e.symm '' ({e x, e y}ᶜ : Set Y) = ({x, y}ᶜ : Set X) := by
    ext z; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨e z, ?_, e.symm_apply_apply z⟩⟩
    · subst hwz; exact fun hxy ↦ hw (hxy.imp (fun h ↦ by simpa using congrArg e h)
        (fun h ↦ by simpa using congrArg e h))
    · exact fun hxy ↦ hz (hxy.imp (fun h ↦ e.injective h) (fun h ↦ e.injective h))
  exact him ▸ hconn.image e.symm e.symm.continuous.continuousOn

end TopologicalSpace

namespace Homeomorph

/-- Homeomorphisms preserve `PaperLib.TopologicalSpace.HasCutPair`. -/
theorem hasCutPair_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.HasCutPair X ↔ TopologicalSpace.HasCutPair Y :=
  ⟨TopologicalSpace.hasCutPair_of_homeomorph e,
   TopologicalSpace.hasCutPair_of_homeomorph e.symm⟩

end Homeomorph

namespace TopologicalSpace

/-- Positive witness: the real line `ℝ` has a cut pair (witnessed by `{0, 1}`). -/
theorem hasCutPair_real : HasCutPair ℝ := by
  refine ⟨0, 1, zero_ne_one, fun hconn ↦ ?_⟩
  let s : Set ℝ := {(0 : ℝ), 1}ᶜ
  obtain ⟨w, _, hw1, hw2⟩ := hconn.isPreconnected (Set.Iio 1) (Set.Ioi 1) isOpen_Iio isOpen_Ioi
    (fun z hz ↦ lt_or_gt_of_ne fun h1 ↦ hz (Or.inr h1))
    ⟨1 / 2, by norm_num [s], by norm_num⟩ ⟨2, by norm_num [s], by norm_num⟩
  exact lt_asymm hw1 hw2

private lemma not_hasCutPair_prod_real : ¬ HasCutPair (ℝ × ℝ) := by
  rintro ⟨x, y, _, hnc⟩
  refine hnc ⟨⟨(0, max x.2 y.2 + 1), fun hxy ↦ ?_⟩, ?_⟩
  · rcases hxy with h | h <;> have h2 := congrArg Prod.snd h
    · linarith [le_max_left x.2 y.2]
    · linarith [le_max_right x.2 y.2]
  · intro U V hU hV hsub ⟨a, haS, haU⟩ ⟨b, hbS, hbV⟩
    let r₀ : ℝ := max (max a.2 b.2) (max x.2 y.2) + 1
    have hr_ab : max a.2 b.2 < r₀ := by linarith [le_max_left (max a.2 b.2) (max x.2 y.2)]
    have hr_xy : max x.2 y.2 < r₀ := by linarith [le_max_right (max a.2 b.2) (max x.2 y.2)]
    let bad : ℝ × ℝ → ℝ × ℝ → ℝ := fun p z ↦ (z.1 - p.1) * (r₀ - p.2) / (z.2 - p.2)
    let m : ℝ := max (max (bad a x) (bad a y)) (max (bad b x) (bad b y)) + 1
    have hm_a : max (bad a x) (bad a y) < m :=
      by linarith [le_max_left (max (bad a x) (bad a y)) (max (bad b x) (bad b y))]
    have hm_b : max (bad b x) (bad b y) < m :=
      by linarith [le_max_right (max (bad a x) (bad a y)) (max (bad b x) (bad b y))]
    let γ : ℝ × ℝ → ℝ → ℝ × ℝ := fun p s ↦ (p.1 + s * m, p.2 + s * (r₀ - p.2))
    let β : ℝ → ℝ × ℝ := fun s ↦ ((1 - s) * (a.1 + m) + s * (b.1 + m), r₀)
    have hγ_avoid : ∀ {p z : ℝ × ℝ}, p ≠ z → p.2 < r₀ → bad p z < m →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, γ p s ≠ z := by
      intro p z hpz _ hbm s _ hEq
      have h1 : p.1 + s * m = z.1 := congrArg Prod.fst hEq
      have h2 : p.2 + s * (r₀ - p.2) = z.2 := congrArg Prod.snd hEq
      have hs0 : s ≠ 0 := fun hs ↦ hpz (Prod.ext (by simp [hs] at h1; linarith)
        (by simp [hs] at h2; linarith))
      have hz2 : z.2 - p.2 ≠ 0 := fun h0 ↦ hs0 (by nlinarith)
      have hm_eq : m = bad p z := by
        dsimp only [bad]; rw [eq_div_iff hz2]
        calc m * (z.2 - p.2) = m * (s * (r₀ - p.2)) := by
              rw [show z.2 - p.2 = s * (r₀ - p.2) by linarith]
          _ = (s * m) * (r₀ - p.2) := by ring
          _ = (z.1 - p.1) * (r₀ - p.2) := by rw [show s * m = z.1 - p.1 by linarith]
      linarith
    let C₁ : Set (ℝ × ℝ) := γ a '' Set.Icc 0 1
    let C₂ : Set (ℝ × ℝ) := β '' Set.Icc 0 1
    let C₃ : Set (ℝ × ℝ) := γ b '' Set.Icc 0 1
    have hcont_γ : ∀ p : ℝ × ℝ, Continuous (γ p) := fun _ ↦ by fun_prop
    have hcont_β : Continuous β := by fun_prop
    have h12 : (C₁ ∩ C₂).Nonempty := ⟨(a.1 + m, r₀),
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [β]⟩⟩
    have h12_pre : IsPreconnected (C₁ ∪ C₂) :=
      (isPreconnected_Icc.image _ (hcont_γ a).continuousOn).union' h12
        (isPreconnected_Icc.image _ hcont_β.continuousOn)
    have h123 : ((C₁ ∪ C₂) ∩ C₃).Nonempty := ⟨(b.1 + m, r₀),
      Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [β]⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩⟩
    have hpre : IsPreconnected ((C₁ ∪ C₂) ∪ C₃) :=
      h12_pre.union' h123 (isPreconnected_Icc.image _ (hcont_γ b).continuousOn)
    have hC_sub : (C₁ ∪ C₂) ∪ C₃ ⊆ ({x, y}ᶜ : Set (ℝ × ℝ)) := by
      rintro z ((⟨s, hs, rfl⟩ | ⟨s, _, rfl⟩) | ⟨s, hs, rfl⟩) hxy
      · exact hxy.elim (hγ_avoid (fun h ↦ haS (Or.inl h)) (lt_of_le_of_lt (le_max_left _ _) hr_ab)
            (lt_of_le_of_lt (le_max_left _ _) hm_a) s hs)
          (hγ_avoid (fun h ↦ haS (Or.inr h)) (lt_of_le_of_lt (le_max_left _ _) hr_ab)
            (lt_of_le_of_lt (le_max_right _ _) hm_a) s hs)
      · rcases hxy with h | h <;> have h2 := congrArg Prod.snd h <;> simp [β] at h2
        · linarith [le_max_left x.2 y.2]
        · linarith [le_max_right x.2 y.2]
      · exact hxy.elim (hγ_avoid (fun h ↦ hbS (Or.inl h)) (lt_of_le_of_lt (le_max_right _ _) hr_ab)
            (lt_of_le_of_lt (le_max_left _ _) hm_b) s hs)
          (hγ_avoid (fun h ↦ hbS (Or.inr h)) (lt_of_le_of_lt (le_max_right _ _) hr_ab)
            (lt_of_le_of_lt (le_max_right _ _) hm_b) s hs)
    have haC : a ∈ (C₁ ∪ C₂) ∪ C₃ := Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩)
    have hbC : b ∈ (C₁ ∪ C₂) ∪ C₃ := Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
    obtain ⟨w, hwC, hwUV⟩ := hpre U V hU hV (hC_sub.trans hsub) ⟨a, haC, haU⟩ ⟨b, hbC, hbV⟩
    exact ⟨w, hC_sub hwC, hwUV⟩

/-- Negative witness: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` has no cut pair. -/
theorem not_hasCutPair_euclidean_fin_two : ¬ HasCutPair (EuclideanSpace ℝ (Fin 2)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
      (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ)
  rw [PaperLib.Homeomorph.hasCutPair_iff e]; exact not_hasCutPair_prod_real

end TopologicalSpace

/-! ### 2. Connected Cut-Pair-Free Gromov Boundaries and Finite-Index Invariance -/

namespace Group

/-- A group $G$ **has a connected cut-pair-free Gromov boundary** if there exists a finite
symmetric generating set $S \ni 1$ such that $(G, d_S)$ is Gromov hyperbolic and the sequential
Gromov boundary `Metric.GromovBoundary (1 : G)` is connected and has no cut pair. -/
def HasConnectedCutPairFreeBoundary (G : Type*) [Group G] : Prop :=
  ∃ (S : Set G) (hS : IsFiniteSymmGenSet S)
    (_hhyp : @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace),
    let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
    ConnectedSpace (Metric.GromovBoundary (1 : G)) ∧
      ¬ TopologicalSpace.HasCutPair (Metric.GromovBoundary (1 : G))

/-- Definitional unfolding of `PaperLib.Group.HasConnectedCutPairFreeBoundary`. -/
theorem hasConnectedCutPairFreeBoundary_def (G : Type*) [Group G] :
    HasConnectedCutPairFreeBoundary G =
      (∃ (S : Set G) (hS : IsFiniteSymmGenSet S)
        (_hhyp : @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace),
        let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
        ConnectedSpace (Metric.GromovBoundary (1 : G)) ∧
          ¬ TopologicalSpace.HasCutPair (Metric.GromovBoundary (1 : G))) := propext (by rfl)

/-- Characterization of `PaperLib.Group.HasConnectedCutPairFreeBoundary`. -/
@[grind =] theorem hasConnectedCutPairFreeBoundary_iff {G : Type*} [Group G] :
    HasConnectedCutPairFreeBoundary G ↔
      ∃ (S : Set G) (hS : IsFiniteSymmGenSet S)
        (_hhyp : @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace),
        let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
        ConnectedSpace (Metric.GromovBoundary (1 : G)) ∧
          ¬ TopologicalSpace.HasCutPair (Metric.GromovBoundary (1 : G)) := by rfl

/-- Every group with a connected cut-pair-free Gromov boundary is word-hyperbolic. -/
theorem HasConnectedCutPairFreeBoundary.isWordHyperbolicGroup {G : Type*} [Group G]
    (h : HasConnectedCutPairFreeBoundary G) : TauCeti.IsWordHyperbolicGroup G :=
  let ⟨S, hS, hhyp, _⟩ := h; ⟨hS.fg, S, hS, hhyp⟩

private lemma monoidHom_cayleyWordDist_bound {K₁ K₂ : Type*} [Group K₁] [Group K₂]
    (φ : K₁ →* K₂) {A : Set K₁} {B : Set K₂}
    (hA : IsFiniteSymmGenSet A) (hB : IsFiniteSymmGenSet B) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x y : K₁,
      (cayleyWordDist B (φ x) (φ y) : ℝ) ≤ (M : ℝ) * (cayleyWordDist A x y : ℝ) := by
  classical
  let M : ℕ := (hA.finite.toFinset.sup fun s ↦ cayleyWordLength B (φ s)) + 1
  have hball : ∀ (n : ℕ) (g : K₁), g ∈ cayleyBall A n → φ g ∈ cayleyBall B (M * n) := fun n ↦ by
    induction n with
    | zero => intro g hg; rw [cayleyBall_zero, Set.mem_singleton_iff] at hg; subst hg; simp
    | succ n ih =>
      intro g hg; rw [cayleyBall_succ] at hg; obtain ⟨u, hu, s, hs, rfl⟩ := hg
      have hsl : cayleyWordLength B (φ s) ≤ M :=
        (Finset.le_sup (f := fun s ↦ cayleyWordLength B (φ s))
          (hA.finite.mem_toFinset.mpr hs)).trans (Nat.le_succ _)
      rw [map_mul, mul_add, mul_one, cayleyBall_add]
      exact ⟨φ u, ih u hu, φ s, hB.cayleyWordLength_le_iff.mp hsl, rfl⟩
  refine ⟨M, Nat.succ_le_succ (Nat.zero_le _), fun x y ↦ ?_⟩
  rw [cayleyWordDist_def, cayleyWordDist_def, ← map_inv, ← map_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (hB.cayleyWordLength_le_iff.mpr
    (hball _ (x⁻¹ * y) (hA.mem_cayleyBall_cayleyWordLength _)))

private lemma exists_isQuasiIsometry_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {S : Set G} {T : Set H} (hS : IsFiniteSymmGenSet S) (hT : IsFiniteSymmGenSet T) :
    ∃ L : ℝ, @Metric.IsQuasiIsometry G H hS.wordMetricSpace.toPseudoMetricSpace
      hT.wordMetricSpace.toPseudoMetricSpace L 0 e := by
  obtain ⟨M₁, hM₁, hd₁⟩ := monoidHom_cayleyWordDist_bound e.toMonoidHom hS hT
  obtain ⟨M₂, _, hd₂⟩ := monoidHom_cayleyWordDist_bound e.symm.toMonoidHom hT hS
  let L : ℝ := max (M₁ : ℝ) (M₂ : ℝ)
  have hL1 : 1 ≤ L := le_trans (by exact_mod_cast hM₁) (le_max_left _ _)
  refine ⟨L, ⟨hL1, le_rfl, fun x y ↦ ⟨?_, ?_⟩⟩, fun y ↦ ⟨e.symm y, ?_⟩⟩
  · have hdr : (cayleyWordDist S x y : ℝ) ≤ L * (cayleyWordDist T (e x) (e y) : ℝ) := by
      have h0 := hd₂ (e x) (e y)
      simp only [MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    change L⁻¹ * (cayleyWordDist S x y : ℝ) - 0 ≤ (cayleyWordDist T (e x) (e y) : ℝ)
    linarith [(inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one hL1)).mpr hdr]
  · change (cayleyWordDist T (e x) (e y) : ℝ) ≤ L * (cayleyWordDist S x y : ℝ) + 0
    have hdr := (hd₁ x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left (M₁ : ℝ) (M₂ : ℝ)) (Nat.cast_nonneg _))
    simp only [MulEquiv.coe_toMonoidHom] at hdr; linarith
  · change (cayleyWordDist T (e (e.symm y)) y : ℝ) ≤ 0; simp

/-- Between any two finite symmetric generating sets on `G`, the identity map `id : G → G` is an
`(L, 0)`-quasi-isometry for some `L ≥ 1`. -/
private theorem IsFiniteSymmGenSet.exists_isQuasiIsometry_id {G : Type*} [Group G] {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    ∃ L : ℝ, @Metric.IsQuasiIsometry G G hS₁.wordMetricSpace.toPseudoMetricSpace
      hS₂.wordMetricSpace.toPseudoMetricSpace L 0 id :=
  exists_isQuasiIsometry_mulEquiv (MulEquiv.refl G) hS₁ hS₂

private lemma transfer_connected_cutPairFree {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    [Metric.IsRoughlyGeodesic X] [Metric.IsRoughlyGeodesic Y]
    {L C : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometry L C f) (oX : X) (oY : Y) :
    (ConnectedSpace (Metric.GromovBoundary oX) ∧
      ¬ TopologicalSpace.HasCutPair (Metric.GromovBoundary oX)) ↔
    (ConnectedSpace (Metric.GromovBoundary oY) ∧
      ¬ TopologicalSpace.HasCutPair (Metric.GromovBoundary oY)) := by
  let e := Metric.gromovBoundaryHomeomorph hf oX oY
  rw [e.connectedSpace_iff, PaperLib.Homeomorph.hasCutPair_iff e]

/-- Generator independence of `PaperLib.Group.HasConnectedCutPairFreeBoundary`: for any finite
symmetric generating set `S` on `G` with `(G, d_S)` Gromov hyperbolic,
`HasConnectedCutPairFreeBoundary G` holds if and only if the Gromov boundary with respect to `S` is
connected and cut-pair-free. -/
theorem hasConnectedCutPairFreeBoundary_iff_of_isFiniteSymmGenSet {G : Type*} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S)
    (hhyp : @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace) :
    HasConnectedCutPairFreeBoundary G ↔
      let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
      ConnectedSpace (Metric.GromovBoundary (1 : G)) ∧
        ¬ TopologicalSpace.HasCutPair (Metric.GromovBoundary (1 : G)) := by
  refine ⟨fun ⟨S₀, hS₀, hhyp₀, h₀⟩ ↦ ?_, fun h ↦ ⟨S, hS, hhyp, h⟩⟩
  obtain ⟨L, hqi⟩ := IsFiniteSymmGenSet.exists_isQuasiIsometry_id hS₀ hS
  exact (@transfer_connected_cutPairFree G G hS₀.wordMetricSpace.toPseudoMetricSpace
    hS.wordMetricSpace.toPseudoMetricSpace hhyp₀ hhyp hS₀.isRoughlyGeodesic hS.isRoughlyGeodesic
    L 0 id hqi 1 1).mp h₀

/-- Forward generating-set independence: if `HasConnectedCutPairFreeBoundary G` holds, then the
Gromov boundary with respect to every finite symmetric generating set `S` is connected and
cut-pair-free. -/
theorem HasConnectedCutPairFreeBoundary.connectedSpace_and_not_hasCutPair {G : Type*} [Group G]
    (h : HasConnectedCutPairFreeBoundary G) {S : Set G} (hS : IsFiniteSymmGenSet S)
    (hhyp : @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace) :
    let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
    ConnectedSpace (Metric.GromovBoundary (1 : G)) ∧
      ¬ TopologicalSpace.HasCutPair (Metric.GromovBoundary (1 : G)) :=
  (hasConnectedCutPairFreeBoundary_iff_of_isFiniteSymmGenSet hS hhyp).mp h

private lemma hasConnectedCutPairFreeBoundary_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : HasConnectedCutPairFreeBoundary G) :
    HasConnectedCutPairFreeBoundary H := by
  obtain ⟨S, hS, hhyp, hbdry⟩ := hG
  obtain ⟨_, T, hT, hhypT⟩ := e.isWordHyperbolicGroup_iff.mp ⟨hS.fg, S, hS, hhyp⟩
  obtain ⟨L, hqi⟩ := exists_isQuasiIsometry_mulEquiv e hS hT
  exact ⟨T, hT, hhypT, (@transfer_connected_cutPairFree G H
    hS.wordMetricSpace.toPseudoMetricSpace hT.wordMetricSpace.toPseudoMetricSpace
    hhyp hhypT hS.isRoughlyGeodesic hT.isRoughlyGeodesic L 0 e hqi 1 1).mp hbdry⟩

end Group

namespace MulEquiv

/-- Group isomorphisms preserve `PaperLib.Group.HasConnectedCutPairFreeBoundary`. -/
theorem hasConnectedCutPairFreeBoundary_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.HasConnectedCutPairFreeBoundary G ↔ Group.HasConnectedCutPairFreeBoundary H :=
  ⟨Group.hasConnectedCutPairFreeBoundary_of_mulEquiv e,
   Group.hasConnectedCutPairFreeBoundary_of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

private lemma fg_subgroup_iff_fg_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : Group.FG H ↔ Group.FG G := by
  refine ⟨fun hH ↦ ?_, fun _ ↦ Subgroup.fg_of_index_ne_zero H⟩
  obtain ⟨S_H, hSH⟩ := @exists_isFiniteSymmGenSet H _ hH
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  refine Group.fg_iff.mpr ⟨(H.subtype '' S_H) ∪ Set.range (fun q : G ⧸ H ↦ q.out), ?_,
    (hSH.finite.image _).union (Set.finite_range _)⟩
  rw [eq_top_iff]; intro g _; let q : G ⧸ H := g
  have hmap : q.out⁻¹ * g ∈ Subgroup.closure (H.subtype '' S_H) := by
    rw [← MonoidHom.map_closure]
    exact Subgroup.mem_map.mpr ⟨⟨q.out⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩,
      by rw [hSH.closure_eq_top]; trivial, rfl⟩
  rw [show g = q.out * (q.out⁻¹ * g) by group]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨q, rfl⟩))
    (Subgroup.closure_mono Set.subset_union_left hmap)

/-- **Milnor–Švarc quasi-isometry for finite-index subgroups**: for any finite-index subgroup
`H ≤ G` and any finite symmetric generating sets `S_H` of `H` and `S` of `G`, the inclusion
`H.subtype : H → G` is a quasi-isometry between the corresponding word-metric spaces. -/
theorem exists_isQuasiIsometry_subtype_of_finiteIndex {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] {S_H : Set H} {S : Set G}
    (hSH : IsFiniteSymmGenSet S_H) (hS : IsFiniteSymmGenSet S) :
    ∃ L C : ℝ, @Metric.IsQuasiIsometry H G hSH.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C H.subtype := by
  classical
  let rep : G → G := fun g ↦ if g ∈ H then 1 else ((g⁻¹ : G) : G ⧸ H).out⁻¹
  have hrep_mem : ∀ g : G, g * (rep g)⁻¹ ∈ H := fun g ↦ by
    by_cases hg : g ∈ H
    · simp [rep, hg]
    · simp only [rep, hg, ↓reduceIte, inv_inv]
      simpa [mul_inv_rev] using
        H.inv_mem (QuotientGroup.eq.mp (QuotientGroup.out_eq' ((g⁻¹ : G) : G ⧸ H)))
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let Rfin : Finset G := {1} ∪ Finset.univ.image (fun q : G ⧸ H ↦ q.out⁻¹)
  have hrep_Rfin : ∀ g : G, rep g ∈ Rfin := fun g ↦ by
    by_cases hg : g ∈ H
    · simp [rep, hg, Rfin]
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨((g⁻¹ : G) : G ⧸ H), Finset.mem_univ _, by simp [rep, hg]⟩)
  let Tfin : Finset H := (Rfin ×ˢ hS.finite.toFinset ×ˢ Rfin).image
    (fun p ↦ if h : p.1 * p.2.1 * p.2.2⁻¹ ∈ H then ⟨_, h⟩ else 1)
  obtain ⟨M₁, hM₁, hd_up⟩ := monoidHom_cayleyWordDist_bound H.subtype hSH hS
  let M₂ : ℕ := (Tfin.sup fun t ↦ cayleyWordLength S_H t) + 1
  let C₀ : ℕ := (Rfin.sup fun r ↦ cayleyWordLength S r) + 1
  have hdown : ∀ (n : ℕ) (g : G), g ∈ cayleyBall S n →
      cayleyWordLength S_H ⟨g * (rep g)⁻¹, hrep_mem g⟩ ≤ M₂ * n := fun n ↦ by
    induction n with
    | zero =>
      intro g hg; rw [cayleyBall_zero, Set.mem_singleton_iff] at hg; subst hg
      simp only [rep, H.one_mem, ↓reduceIte, inv_one, mul_one]
      change cayleyWordLength S_H (1 : H) ≤ _; rw [cayleyWordLength_one]; exact Nat.zero_le _
    | succ n ih =>
      intro g hg; rw [cayleyBall_succ] at hg; obtain ⟨a, ha, s, hs, rfl⟩ := hg
      let ha_el : H := ⟨a * (rep a)⁻¹, hrep_mem a⟩
      let hg_el : H := ⟨(a * s) * (rep (a * s))⁻¹, hrep_mem (a * s)⟩
      let t_el : H := ha_el⁻¹ * hg_el
      have htc : (t_el : G) = rep a * s * (rep (a * s))⁻¹ := by
        simp only [t_el, ha_el, hg_el, Subgroup.coe_mul, Subgroup.coe_inv]; group
      have htT : t_el ∈ Tfin := Finset.mem_image.mpr
        ⟨(rep a, s, rep (a * s)), Finset.mem_product.mpr ⟨hrep_Rfin a, Finset.mem_product.mpr
          ⟨hS.finite.mem_toFinset.mpr hs, hrep_Rfin (a * s)⟩⟩,
          by simp only [htc ▸ t_el.2, ↓reduceDIte]; exact Subtype.ext htc.symm⟩
      have htl : cayleyWordLength S_H t_el ≤ M₂ :=
        (Finset.le_sup (f := fun t : H ↦ cayleyWordLength S_H t) htT).trans (Nat.le_succ _)
      calc cayleyWordLength S_H hg_el = cayleyWordLength S_H (ha_el * t_el) := by simp [t_el]
        _ ≤ cayleyWordLength S_H ha_el + cayleyWordLength S_H t_el :=
          hSH.cayleyWordLength_mul_le _ _
        _ ≤ M₂ * n + M₂ := add_le_add (ih a ha) htl
        _ = M₂ * (n + 1) := by ring
  let L : ℝ := max (M₁ : ℝ) (M₂ : ℝ)
  have hL1 : 1 ≤ L := le_trans (by exact_mod_cast hM₁) (le_max_left _ _)
  refine ⟨L, (C₀ : ℝ), ⟨hL1, Nat.cast_nonneg C₀, fun h₁ h₂ ↦ ⟨?_, ?_⟩⟩, fun g ↦ ?_⟩
  · have hd := hdown _ _ (hS.mem_cayleyBall_cayleyWordLength ((h₁ : G)⁻¹ * h₂))
    have hm : (h₁ : G)⁻¹ * (h₂ : G) ∈ H := (h₁⁻¹ * h₂).2
    rw [show (⟨((h₁ : G)⁻¹ * h₂) * (rep ((h₁ : G)⁻¹ * h₂))⁻¹, hrep_mem _⟩ : H) = h₁⁻¹ * h₂
      from Subtype.ext (by simp [rep, hm])] at hd
    have hdr : (cayleyWordDist S_H h₁ h₂ : ℝ) ≤
        L * (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ) := by
      rw [cayleyWordDist_def, cayleyWordDist_def]
      exact (Nat.cast_le.mpr hd |>.trans_eq (Nat.cast_mul _ _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    change L⁻¹ * (cayleyWordDist S_H h₁ h₂ : ℝ) - (C₀ : ℝ) ≤
      (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ)
    linarith [(inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one hL1)).mpr hdr]
  · change (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ) ≤
      L * (cayleyWordDist S_H h₁ h₂ : ℝ) + (C₀ : ℝ)
    have hdr := (hd_up h₁ h₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left (M₁ : ℝ) (M₂ : ℝ)) (Nat.cast_nonneg _))
    simp only [Subgroup.coe_subtype] at hdr
    linarith
  · refine ⟨⟨g * (rep g)⁻¹, hrep_mem g⟩, ?_⟩
    change (cayleyWordDist S (g * (rep g)⁻¹) g : ℝ) ≤ (C₀ : ℝ)
    rw [cayleyWordDist_def, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact_mod_cast
      (Finset.le_sup (f := fun r ↦ cayleyWordLength S r) (hrep_Rfin g)).trans (Nat.le_succ _)

/-- **Finite-index subgroup invariance of word-hyperbolicity**: if `H ≤ G` has finite index,
then `H` is word-hyperbolic if and only if `G` is word-hyperbolic. -/
theorem isWordHyperbolicGroup_subgroup_iff {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    TauCeti.IsWordHyperbolicGroup H ↔ TauCeti.IsWordHyperbolicGroup G := by
  by_cases hfg : Group.FG G
  · have hfgH : Group.FG H := (fg_subgroup_iff_fg_of_finiteIndex H).mpr hfg
    obtain ⟨S, hS⟩ := exists_isFiniteSymmGenSet G
    obtain ⟨S_H, hSH⟩ := exists_isFiniteSymmGenSet H
    rw [TauCeti.isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hSH,
      TauCeti.isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hS]
    obtain ⟨L, C, hqi⟩ := exists_isQuasiIsometry_subtype_of_finiteIndex H hSH hS
    exact @Metric.IsQuasiIsometric.isGromovHyperbolic_iff H G
      hSH.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
      hSH.isRoughlyGeodesic hS.isRoughlyGeodesic
      (@Metric.IsQuasiIsometry.isQuasiIsometric H G
        hSH.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
        L C H.subtype hqi)
  · exact ⟨fun hH ↦ absurd ((fg_subgroup_iff_fg_of_finiteIndex H).mp hH.1) hfg,
      fun hG ↦ absurd hG.1 hfg⟩

/-- **Finite-index subgroup invariance of connected cut-pair-free Gromov boundaries**: if
`H ≤ G` has finite index, then `H` has a connected cut-pair-free Gromov boundary if and only if
`G` does. -/
theorem hasConnectedCutPairFreeBoundary_subgroup_iff {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    HasConnectedCutPairFreeBoundary H ↔ HasConnectedCutPairFreeBoundary G := by
  by_cases hG : TauCeti.IsWordHyperbolicGroup G
  · have hH : TauCeti.IsWordHyperbolicGroup H := (isWordHyperbolicGroup_subgroup_iff H).mpr hG
    obtain ⟨_, S, hS, hhypG⟩ := hG
    obtain ⟨_, S_H, hSH, hhypH⟩ := hH
    rw [hasConnectedCutPairFreeBoundary_iff_of_isFiniteSymmGenSet hSH hhypH,
      hasConnectedCutPairFreeBoundary_iff_of_isFiniteSymmGenSet hS hhypG]
    obtain ⟨L, C, hqi⟩ := exists_isQuasiIsometry_subtype_of_finiteIndex H hSH hS
    exact @transfer_connected_cutPairFree H G hSH.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace hhypH hhypG hSH.isRoughlyGeodesic
      hS.isRoughlyGeodesic L C H.subtype hqi 1 1
  · exact ⟨fun hbH ↦ absurd ((isWordHyperbolicGroup_subgroup_iff H).mp
        hbH.isWordHyperbolicGroup) hG,
      fun hbG ↦ absurd hbG.isWordHyperbolicGroup hG⟩

/-- Word-hyperbolicity transfers across any injective homomorphism `i : N →* G` whose range has
finite index in `G`. -/
theorem isWordHyperbolicGroup_of_injective_finiteIndex {N G : Type*} [Group N] [Group G]
    (i : N →* G) (hi : Function.Injective i) [i.range.FiniteIndex] :
    TauCeti.IsWordHyperbolicGroup N ↔ TauCeti.IsWordHyperbolicGroup G :=
  (MonoidHom.ofInjective hi).isWordHyperbolicGroup_iff.trans
    (isWordHyperbolicGroup_subgroup_iff i.range)

/-- Having a connected cut-pair-free Gromov boundary transfers across any injective homomorphism
`i : N →* G` whose range has finite index in `G`. -/
theorem hasConnectedCutPairFreeBoundary_of_injective_finiteIndex {N G : Type*} [Group N] [Group G]
    (i : N →* G) (hi : Function.Injective i) [i.range.FiniteIndex] :
    HasConnectedCutPairFreeBoundary N ↔ HasConnectedCutPairFreeBoundary G :=
  (PaperLib.MulEquiv.hasConnectedCutPairFreeBoundary_iff (MonoidHom.ofInjective hi)).trans
    (hasConnectedCutPairFreeBoundary_subgroup_iff i.range)

/-! ### 3. Paulin–Bowditch–Levitt Megatheorem and Finite-Index Corollaries -/

/-- **Paulin–Bowditch–Levitt Outer Automorphism Finiteness Theorem** (F. Paulin 1991, *Outer
automorphisms of hyperbolic groups and small actions on $\mathbb{R}$-trees*, Arboreal Group
Theory, MSRI Publ. 19, pp. 331–343; B. H. Bowditch 1998, *Cut points and canonical splittings of
hyperbolic groups*, Acta Math. 180(2), 145–186, Theorem 0.1 and Proposition 5.1; G. Levitt 2005,
*Automorphisms of Hyperbolic Groups and Graphs of Groups*, Geom. Dedicata 114(1), 49–70,
Theorem 1.4): every word-hyperbolic group whose Gromov boundary is connected and has no cut pair
has finite outer automorphism group `MulAut.OutAut G`. -/
megatheorem levitt_bowditch_finite_outerAut_of_cutPairFree_boundary
    {G : Type u} [Group G] (hG : TauCeti.IsWordHyperbolicGroup G)
    (hbdry : HasConnectedCutPairFreeBoundary G) :
    Finite (MulAut.OutAut G)

/-- Every finite-index subgroup `H ≤ G` of a word-hyperbolic group `G` with a connected
cut-pair-free Gromov boundary has finite outer automorphism group `MulAut.OutAut H`. -/
@[megatheorem_corollary]
theorem finite_outAut_of_finiteIndex_subgroup {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (hG : TauCeti.IsWordHyperbolicGroup G)
    (hbdry : HasConnectedCutPairFreeBoundary G) :
    Finite (MulAut.OutAut H) :=
  levitt_bowditch_finite_outerAut_of_cutPairFree_boundary
    ((isWordHyperbolicGroup_subgroup_iff H).mpr hG)
    ((hasConnectedCutPairFreeBoundary_subgroup_iff H).mpr hbdry)

/-- Every group `N` admitting an injective homomorphism `i : N →* G` of finite index into a
word-hyperbolic group `G` with a connected cut-pair-free Gromov boundary has finite outer
automorphism group `MulAut.OutAut N`. -/
@[megatheorem_corollary]
theorem finite_outAut_of_injective_finiteIndex {N : Type u} {G : Type v} [Group N] [Group G]
    (i : N →* G) (hi : Function.Injective i) [i.range.FiniteIndex]
    (hG : TauCeti.IsWordHyperbolicGroup G) (hbdry : HasConnectedCutPairFreeBoundary G) :
    Finite (MulAut.OutAut N) :=
  levitt_bowditch_finite_outerAut_of_cutPairFree_boundary
    ((isWordHyperbolicGroup_of_injective_finiteIndex i hi).mpr hG)
    ((hasConnectedCutPairFreeBoundary_of_injective_finiteIndex i hi).mpr hbdry)

/-! ### 4. Base Case and Hypothesis-Sharpness Witnesses (Standard Lean Axioms) -/

/-- No finite group has a connected Gromov boundary (its Gromov boundary is empty). -/
theorem not_hasConnectedCutPairFreeBoundary_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ HasConnectedCutPairFreeBoundary G := by
  rintro ⟨S, hS, hhyp, hconn, _⟩
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨ξ⟩ := hconn.toNonempty
  obtain ⟨u, hu, -⟩ := ξ.exists_rep
  let C : ℝ := (Finset.univ : Finset G).sup' ⟨1, Finset.mem_univ 1⟩ fun g ↦ dist (1 : G) g
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hu.tendsto_dist_atTop (C + 1)
  have hle : dist (1 : G) (u N) ≤ C :=
    Finset.le_sup' (fun g : G ↦ dist (1 : G) g) (Finset.mem_univ (u N))
  linarith [hN N le_rfl]

end Group

namespace MulAut.OutAut

/-- **Base case**: for every finite group `G`, the outer automorphism group `MulAut.OutAut G` is
finite. -/
theorem finite_of_finite (G : Type*) [Group G] [Finite G] : Finite (MulAut.OutAut G) := by
  have _ : Finite (MulAut G) := Finite.of_injective (fun φ : MulAut G ↦ (φ : G → G))
    DFunLike.coe_injective
  exact Finite.of_surjective (MulAut.outAutMk G) (MulAut.outAutMk_surjective G)

end MulAut.OutAut

namespace FreeGroup

private def nielsenTransvection (n : ℕ) : MulAut (FreeGroup (Fin 2)) :=
  let fwd : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then FreeGroup.of 0 * FreeGroup.of 1 ^ n
      else FreeGroup.of 1
  let bwd : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ ^ n
      else FreeGroup.of 1
  have hcomp₁ : bwd.comp fwd = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i; fin_cases i
    · simp [fwd, bwd, mul_assoc, inv_pow]
    · simp [fwd, bwd]
  have hcomp₂ : fwd.comp bwd = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i; fin_cases i
    · simp [fwd, bwd, mul_assoc, inv_pow]
    · simp [fwd, bwd]
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ DFunLike.congr_fun hcomp₁ x
    right_inv := fun x ↦ DFunLike.congr_fun hcomp₂ x
    map_mul' := fwd.map_mul }

/-- The outer automorphism group `MulAut.OutAut (FreeGroup (Fin 2))` of the rank-2 free group is
infinite. -/
theorem infinite_outAut_fin_two : Infinite (MulAut.OutAut (FreeGroup (Fin 2))) := by
  let χ₀ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then 1 else Multiplicative.ofAdd 1
  let χ : Group.Abelianization (FreeGroup (Fin 2)) →* Multiplicative ℤ :=
    Group.Abelianization.lift χ₀
  have hinj : Function.Injective
      (fun n : ℕ ↦ MulAut.outAutMk (FreeGroup (Fin 2)) (nielsenTransvection n)) := by
    intro m n hmn
    dsimp only at hmn
    have heval : ∀ k : ℕ, Multiplicative.toAdd
        (χ (MulAut.OutAut.toAbelianizationAut (FreeGroup (Fin 2))
          (MulAut.outAutMk (FreeGroup (Fin 2)) (nielsenTransvection k))
          (Group.Abelianization.of (FreeGroup.of 0)))) = (k : ℤ) := by
      intro k
      simp [MulAut.outAutMk_apply, nielsenTransvection, χ, χ₀]
    exact Nat.cast_injective (by rw [← heval m, ← heval n, hmn])
  exact Infinite.of_injective _ hinj

/-- **Hypothesis-sharpness counterexample** (dropping connected Gromov boundary): the rank-2 free
group `FreeGroup (Fin 2)` is word-hyperbolic, yet its outer automorphism group
`MulAut.OutAut (FreeGroup (Fin 2))` is infinite. -/
theorem isWordHyperbolic_and_infinite_outAut_fin_two :
    TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)) ∧
      Infinite (MulAut.OutAut (FreeGroup (Fin 2))) :=
  ⟨isNonElementaryWordHyperbolic_freeGroup_fin_two.isWordHyperbolicGroup,
   infinite_outAut_fin_two⟩

end FreeGroup

end PaperLib
