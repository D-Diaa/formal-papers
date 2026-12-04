module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProductAssembly
public import PaperLib.Dynamics.TopologicalAnosovRigidity.HolderAction

/-!
# Stable-Segment Tubes and Orientation-Flipping Tools

This module provides geometric utilities on the universal cover `E` of a codimension-one
topological Anosov homeomorphism:

- `Dynamics.flipPosCharts` and `Dynamics.leafLt_flipPosCharts_iff`: flipping the `ℝ¹` stable
  coordinate of positively oriented local product charts reverses `LeafLt` while preserving all
  chart axioms.
- `Dynamics.exists_stableSegment_tube`: builds a continuous local-product tube `Φ(y, t)` around
  any compact stable segment `[a, b]` (`LeafLt a b`) whose slices `Φ(y, t)` lie in `W^u(Φ(0, t))`
  and `W^s(Φ(y, 0))` and sweep out the exact closed stable segment `[Φ(y, 0), Φ(y, 1)]`.
- `Dynamics.isOpen_stableSaturation_unstableSet` and `Dynamics.isOpen_unstableSaturation_posRay`:
  openness of saturations of leaves and open half-leaves.
- `Dynamics.tendsto_stableSet_of_fixedPt`, `Dynamics.tendsto_unstableSet_of_fixedPt`, and
  `Dynamics.exists_invariant_component_punctured_unstableSet`: dynamical contraction and
  invariant connected component of a punctured unstable leaf `W^u(p) \ {p}` (`1 ≤ u`).
-/

open Filter Topology

namespace Dynamics

@[expose] public section

section FlipCharts

variable {E : Type*} [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
variable {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ : ℝ}

/-- Flipping the `ℝ¹` stable coordinate of every chart in a family `hpos`. -/
def flipPosCharts
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E) :
    E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E :=
  fun a p ↦ hpos a (-p.1, p.2)

omit [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
lemma flipPosCharts_range
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E) (a : E) :
    Set.range (flipPosCharts hpos a) = Set.range (hpos a) := by
  ext z
  constructor
  · rintro ⟨⟨s, y⟩, rfl⟩; exact ⟨(-s, y), rfl⟩
  · rintro ⟨⟨s, y⟩, rfl⟩; exact ⟨(-s, y), by simp [flipPosCharts]⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
lemma isLocalProductChart_flipPosCharts
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsLocalProductChart 1 u F ε h) :
    IsLocalProductChart 1 u F ε (fun p ↦ h (-p.1, p.2)) := by
  let fl : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u)) ≃ₜ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u)) :=
    { toFun := fun p ↦ (-p.1, p.2)
      invFun := fun p ↦ (-p.1, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      continuous_toFun := continuous_fst.neg.prodMk continuous_snd
      continuous_invFun := continuous_fst.neg.prodMk continuous_snd }
  have hrange :
      Set.range (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) ↦ h (-p.1, p.2)) =
        Set.range h :=
    fl.surjective.range_comp h
  refine ⟨hh.1.comp fl.isOpenEmbedding, fun a b ↦ ⟨?_, ?_⟩⟩
  · have himg : (fun p ↦ h (-p.1, p.2)) '' (Set.univ ×ˢ {b}) = h '' (Set.univ ×ˢ {b}) := by
      ext z; constructor
      · rintro ⟨⟨a', b'⟩, ⟨-, hb'⟩, rfl⟩; exact ⟨(-a', b'), ⟨Set.mem_univ _, hb'⟩, rfl⟩
      · rintro ⟨⟨a', b'⟩, ⟨-, hb'⟩, rfl⟩
        exact ⟨(-a', b'), ⟨Set.mem_univ _, hb'⟩, by simp⟩
    rw [himg, hrange]; exact (hh.2 (-a) b).1
  · have himg : (fun p ↦ h (-p.1, p.2)) '' ({a} ×ˢ Set.univ) = h '' ({-a} ×ˢ Set.univ) := by
      ext z; constructor
      · rintro ⟨⟨a', b'⟩, ⟨ha', -⟩, rfl⟩
        simp only [Set.mem_singleton_iff] at ha'
        exact ⟨(-a, b'), ⟨rfl, Set.mem_univ _⟩, by rw [ha']⟩
      · rintro ⟨⟨a', b'⟩, ⟨ha', -⟩, rfl⟩
        simp only [Set.mem_singleton_iff] at ha'
        exact ⟨(a, b'), ⟨rfl, Set.mem_univ _⟩, by rw [ha']⟩
    rw [himg, hrange]; exact (hh.2 (-a) b).2

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
lemma chartCoordS_flipPosCharts
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : Topology.IsOpenEmbedding h)
    (hhf : Topology.IsOpenEmbedding
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) ↦ h (-p.1, p.2)))
    {z : E} (hz : z ∈ Set.range h) :
    chartCoordS (fun p ↦ h (-p.1, p.2)) hhf z = -chartCoordS h hh z := by
  obtain ⟨⟨s, y⟩, rfl⟩ := hz
  have h1 : h (s, y) = (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) ↦
      h (-p.1, p.2)) (-s, y) := by simp
  rw [chartCoordS_apply]
  conv_lhs => rw [h1]
  rw [chartCoordS_apply]
  simp

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
lemma flipPosCharts_spec
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y))) :
    (∀ a : E, IsLocalProductChart 1 u F ε (flipPosCharts hpos a) ∧
      flipPosCharts hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (flipPosCharts hpos a) ∧
      Set.range (flipPosCharts hpos a) ⊆ Metric.ball a (ε / 4)) ∧
    (∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (flipPosCharts hpos a))
      (hb : IsLocalProductChart 1 u F ε (flipPosCharts hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          flipPosCharts hpos a (realEquivEuclideanOne t, y) ∈ Set.range (flipPosCharts hpos b)) →
        chartCoordS (flipPosCharts hpos b) hb.1
            (flipPosCharts hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (flipPosCharts hpos b) hb.1
            (flipPosCharts hpos a (realEquivEuclideanOne t₂, y))) := by
  refine ⟨fun a ↦ ?_, fun a b _ hb y t₁ t₂ hlt hseg ↦ ?_⟩
  · refine ⟨isLocalProductChart_flipPosCharts (hh a).1, ?_, ?_, ?_⟩
    · simp only [flipPosCharts, neg_zero]; exact (hh a).2.1
    · rw [flipPosCharts_range]; exact (hh a).2.2.1
    · rw [flipPosCharts_range]; exact (hh a).2.2.2
  · have hneg_eq : ∀ t : ℝ,
        flipPosCharts hpos a (realEquivEuclideanOne t, y) =
          hpos a (realEquivEuclideanOne (-t), y) := fun t ↦
      congrArg (hpos a) (Prod.ext (realEquivEuclideanOne_neg t).symm rfl)
    have hmem₁ : flipPosCharts hpos a (realEquivEuclideanOne t₁, y) ∈ Set.range (hpos b) := by
      rw [← flipPosCharts_range]; exact hseg t₁ ⟨le_rfl, hlt.le⟩
    have hmem₂ : flipPosCharts hpos a (realEquivEuclideanOne t₂, y) ∈ Set.range (hpos b) := by
      rw [← flipPosCharts_range]; exact hseg t₂ ⟨hlt.le, le_rfl⟩
    have hfl_b : Topology.IsOpenEmbedding
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) ↦ hpos b (-p.1, p.2)) := hb.1
    change chartCoordS (fun p ↦ hpos b (-p.1, p.2)) hfl_b _ <
      chartCoordS (fun p ↦ hpos b (-p.1, p.2)) hfl_b _
    rw [chartCoordS_flipPosCharts (hh b).1.1 hfl_b hmem₁,
      chartCoordS_flipPosCharts (hh b).1.1 hfl_b hmem₂, hneg_eq t₁, hneg_eq t₂, neg_lt_neg_iff]
    refine hinc a b (hh a).1 (hh b).1 y (neg_lt_neg hlt) fun s hs ↦ ?_
    have hneg_s : -s ∈ Set.Icc t₁ t₂ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 := hseg (-s) hneg_s
    rw [flipPosCharts_range, hneg_eq (-s), neg_neg] at h1
    exact h1

theorem leafLt_flipPosCharts_iff
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (a b : E) :
    LeafLt F (flipPosCharts hpos) a b ↔ LeafLt F hpos b a := by
  have hfl := flipPosCharts_spec hpos hh hinc
  have hhalf : ∀ y : E,
      unstableHalfPos F (flipPosCharts hpos) y = unstableHalfNeg F hpos y ∧
      unstableHalfNeg F (flipPosCharts hpos) y = unstableHalfPos F hpos y := fun y ↦ by
    have hsp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
    have hspf := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u
      (flipPosCharts hpos) hfl.1 hfl.2 y
    have hp : flipPosCharts hpos y (realEquivEuclideanOne 1, 0) ∈ unstableHalfNeg F hpos y := by
      have h1 : flipPosCharts hpos y (realEquivEuclideanOne 1, 0) =
          hpos y (realEquivEuclideanOne (-1), 0) :=
        congrArg (hpos y) (Prod.ext (realEquivEuclideanOne_neg 1).symm rfl)
      rw [h1]
      apply (hsp.2.2.2.2.2.2 y (mem_unstableSet_self F y) _ ⟨_, rfl⟩).1
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
    have hn : flipPosCharts hpos y (realEquivEuclideanOne (-1), 0) ∈ unstableHalfPos F hpos y := by
      have h1 : flipPosCharts hpos y (realEquivEuclideanOne (-1), 0) =
          hpos y (realEquivEuclideanOne 1, 0) :=
        congrArg (hpos y) (Prod.ext (by rw [realEquivEuclideanOne_neg, neg_neg]) rfl)
      rw [h1]
      apply (hsp.2.2.2.2.2.2 y (mem_unstableSet_self F y) _ ⟨_, rfl⟩).2
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
    have hEq : ∀ (A B : Set E), IsOpen A → IsOpen B → IsPathConnected A → IsPathConnected B →
        Disjoint A B → A ∪ B = (unstableSet F y)ᶜ →
        ∀ (A' B' : Set E), IsOpen A' → IsOpen B' → IsPathConnected A' → IsPathConnected B' →
        Disjoint A' B' → A' ∪ B' = (unstableSet F y)ᶜ →
        ∀ z ∈ A, z ∈ A' → A = A' := by
      intro A B hAo hBo hApc _ hAB hABu A' B' hA'o hB'o hA'pc _ hA'B' hA'B'u z hzA hzA'
      have hsub1 : A ⊆ A' := by
        intro w hwA
        have hconn := hApc.isConnected.isPreconnected
        have hcov : A ⊆ A' ∪ B' := by rw [hA'B'u, ← hABu]; exact Set.subset_union_left
        rcases hconn.subset_or_subset hA'o hB'o hA'B' hcov with h | h
        · exact h hwA
        · exact False.elim (Set.disjoint_left.mp hA'B' hzA' (h hzA))
      have hsub2 : A' ⊆ A := by
        intro w hwA'
        have hconn := hA'pc.isConnected.isPreconnected
        have hcov : A' ⊆ A ∪ B := by rw [hABu, ← hA'B'u]; exact Set.subset_union_left
        rcases hconn.subset_or_subset hAo hBo hAB hcov with h | h
        · exact h hwA'
        · exact False.elim (Set.disjoint_left.mp hAB hzA (h hzA'))
      exact Set.Subset.antisymm hsub1 hsub2
    have hpf : flipPosCharts hpos y (realEquivEuclideanOne 1, 0) ∈
        unstableHalfPos F (flipPosCharts hpos) y := by
      apply (hspf.2.2.2.2.2.2 y (mem_unstableSet_self F y) _ ⟨_, rfl⟩).2
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
    have hnf : flipPosCharts hpos y (realEquivEuclideanOne (-1), 0) ∈
        unstableHalfNeg F (flipPosCharts hpos) y := by
      apply (hspf.2.2.2.2.2.2 y (mem_unstableSet_self F y) _ ⟨_, rfl⟩).1
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
    refine ⟨hEq _ _ hspf.2.1 hspf.1 hspf.2.2.2.1 hspf.2.2.1 hspf.2.2.2.2.1.symm
      (Set.union_comm _ _ ▸ hspf.2.2.2.2.2.1) _ _ hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1
      hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 _ hpf hp,
      hEq _ _ hspf.1 hspf.2.1 hspf.2.2.1 hspf.2.2.2.1 hspf.2.2.2.2.1 hspf.2.2.2.2.2.1
      _ _ hsp.2.1 hsp.1 hsp.2.2.2.1 hsp.2.2.1 hsp.2.2.2.2.1.symm
      (Set.union_comm _ _ ▸ hsp.2.2.2.2.2.1) _ hnf hn⟩
  rw [leafLt_def, leafLt_def, (hhalf a).1, (hhalf b).2, and_comm]

end FlipCharts

section TubeAndSaturations

variable {E : Type*} [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
variable {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ : ℝ}

/-- Local product tube along a compact stable segment `[a, b]` (`b ∈ W^s(F, a)`, `LeafLt a b`).
The map `Φ y t` (`y ∈ B(0, δ)`, `t ∈ [0, 1]`) is continuous, starts at `Φ y 0 = hpos a (0, y)`,
satisfies `Φ y t ∈ W^u(Φ 0 t) ∩ W^s(Φ y 0)`, is strictly `LeafLt`-increasing in `t`, and maps
`[0, 1]` onto the entire closed stable segment `[Φ y 0, Φ y 1]`. -/
theorem exists_stableSegment_tube
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    {a b : E} (hb_s : b ∈ stableSet F a) (hab : LeafLt F hpos a b) :
    ∃ (δ : ℝ) (_ : 0 < δ) (Φ : EuclideanSpace ℝ (Fin u) → ℝ → E),
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin u) × ℝ ↦ Φ p.1 p.2)
        (Metric.ball 0 δ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      Φ 0 0 = a ∧ Φ 0 1 = b ∧
      (∀ y ∈ Metric.ball 0 δ, Φ y 0 = hpos a (0, y)) ∧
      (∀ y ∈ Metric.ball 0 δ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Φ y t ∈ unstableSet F (Φ 0 t)) ∧
      (∀ y ∈ Metric.ball 0 δ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Φ y t ∈ stableSet F (Φ y 0)) ∧
      (∀ y ∈ Metric.ball 0 δ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        t₁ < t₂ → LeafLt F hpos (Φ y t₁) (Φ y t₂)) ∧
      (∀ y ∈ Metric.ball 0 δ, ∀ w ∈ stableSet F (Φ y 0),
        (w = Φ y 0 ∨ LeafLt F hpos (Φ y 0) w) →
        (w = Φ y 1 ∨ LeafLt F hpos w (Φ y 1)) →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, Φ y t = w) := by
  obtain ⟨e_s, he_zero, he_lt⟩ :=
    exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
  let T : ℝ := e_s.symm ⟨b, hb_s⟩
  have heT : (e_s T : E) = b := congrArg Subtype.val (e_s.apply_symm_apply ⟨b, hb_s⟩)
  have hT_pos : 0 < T := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · have hba : b = a := by rw [← heT, h0, he_zero]
      exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hab (hba ▸ hab)
    · have hlt : LeafLt F hpos b a := by
        simpa only [heT, he_zero] using he_lt hneg
      exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hab hlt
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
    (continuous_subtype_val.comp e_s.continuous).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc r₀ hr₀
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (T / η)
  let N : ℕ := m₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hTN_lt : T / (N : ℝ) < η := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : T < (m₀ : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm₀
    have h2 : (m₀ : ℝ) < (N : ℝ) := by simp [N]
    nlinarith
  let c : ℕ → E := fun i ↦ (e_s ((i : ℝ) * T / (N : ℝ)) : E)
  have hc_zero : c 0 = a := by simp [c, he_zero]
  have hc_N : c N = b := by
    simp only [c, mul_div_cancel_left₀ T hN_pos.ne']; exact heT
  have hc_step : ∀ i < N, dist (c i) (c (i + 1)) < r₀ ∧ LeafLt F hpos (c i) (c (i + 1)) := by
    intro i hi
    have hi_le : (i : ℝ) * T / (N : ℝ) ≤ T := by
      rw [div_le_iff₀ hN_pos]
      have : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi.le
      nlinarith
    have hi1_le : ((i + 1 : ℕ) : ℝ) * T / (N : ℝ) ≤ T := by
      rw [div_le_iff₀ hN_pos]
      have : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
      nlinarith
    have hdist_t : dist ((i : ℝ) * T / (N : ℝ)) (((i + 1 : ℕ) : ℝ) * T / (N : ℝ)) < η := by
      rw [Real.dist_eq]
      have hsub : (i : ℝ) * T / (N : ℝ) - ((i + 1 : ℕ) : ℝ) * T / (N : ℝ) = -(T / (N : ℝ)) := by
        push_cast; ring
      rw [hsub, abs_neg, abs_of_pos (div_pos hT_pos hN_pos)]
      exact hTN_lt
    have hlt_t : (i : ℝ) * T / (N : ℝ) < ((i + 1 : ℕ) : ℝ) * T / (N : ℝ) := by
      apply div_lt_div_of_pos_right _ hN_pos
      exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hT_pos
    exact ⟨hη _ ⟨by positivity, hi_le⟩ _ ⟨by positivity, hi1_le⟩ hdist_t, he_lt hlt_t⟩
  -- Build the tube inductively on `[0, m]` for `0 ≤ m ≤ N`.
  have hbuild : ∀ m : ℕ, m ≤ N →
      ∃ (δ : ℝ) (_ : 0 < δ) (Ψ : EuclideanSpace ℝ (Fin u) → ℝ → E),
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin u) × ℝ ↦ Ψ p.1 p.2)
          (Metric.ball 0 δ ×ˢ Set.Icc (0 : ℝ) (m : ℝ)) ∧
        Ψ 0 0 = a ∧ Ψ 0 (m : ℝ) = c m ∧
        (∀ y ∈ Metric.ball 0 δ, Ψ y 0 = hpos a (0, y)) ∧
        (∀ y ∈ Metric.ball 0 δ, ∀ t ∈ Set.Icc (0 : ℝ) (m : ℝ),
          Ψ y t ∈ unstableSet F (Ψ 0 t)) ∧
        (∀ y ∈ Metric.ball 0 δ, ∀ t ∈ Set.Icc (0 : ℝ) (m : ℝ),
          Ψ y t ∈ stableSet F (Ψ y 0)) ∧
        (∀ y ∈ Metric.ball 0 δ, ∀ t₁ ∈ Set.Icc (0 : ℝ) (m : ℝ),
          ∀ t₂ ∈ Set.Icc (0 : ℝ) (m : ℝ), t₁ < t₂ → LeafLt F hpos (Ψ y t₁) (Ψ y t₂)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, zero_lt_one, fun y _ ↦ hpos a (0, y), ?_, ?_, ?_, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
      · exact ((hh a).1.1.continuous.comp
          (continuous_const.prodMk continuous_fst)).continuousOn
      · exact (hh a).2.1
      · rw [hc_zero]; exact (hh a).2.1
      · intro y _ _ _
        have hloc : hpos a (0, y) ∈ localUnstableSet F ε a := by
          have hm : hpos a (0, y) ∈ hpos a '' ({(0 : EuclideanSpace ℝ (Fin 1))} ×ˢ Set.univ) :=
            ⟨(0, y), ⟨rfl, Set.mem_univ _⟩, rfl⟩
          rw [((hh a).1.2 0 0).2, (hh a).2.1] at hm; exact hm.1
        dsimp only
        rw [(hh a).2.1]
        exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u a hloc
      · intro y _ _ _; exact mem_stableSet_self F _
      · intro _ _ t₁ ht₁ t₂ ht₂ hlt
        simp only [Nat.cast_zero, Set.mem_Icc] at ht₁ ht₂
        linarith
    | succ m ih =>
      intro hmN
      obtain ⟨δm, hδm_pos, Ψm, hΨm_cont, hΨm0, hΨmm, hΨm_init, hΨm_u, hΨm_s, hΨm_lt⟩ :=
        ih (Nat.le_of_succ_le hmN)
      have hstep := hc_step m (Nat.lt_of_succ_le hmN)
      have hcm_in : c (m + 1) ∈ Set.range (hpos (c m)) :=
        (hh (c m)).2.2.1 (by rw [Metric.mem_ball, dist_comm]; exact hstep.1)
      have hcm_s : c (m + 1) ∈ stableSet F (c m) :=
        mem_stableSet_trans (mem_stableSet_comm.mp (e_s _).2) (e_s _).2
      have hcm_u0 : chartCoordU (hpos (c m)) (hh (c m)).1.1 (c (m + 1)) = 0 := by
        have hmem : c (m + 1) ∈ stableSet F (c m) ∩ Set.range (hpos (c m)) := ⟨hcm_s, hcm_in⟩
        rw [stableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_stableSet_self F (c m)) ⟨(0, 0), (hh (c m)).2.1⟩] at hmem
        have hlu := (mem_localStableSet_iff_chartCoordU_eq (hh (c m)).1
          ⟨(0, 0), (hh (c m)).2.1⟩ hcm_in).mp hmem.1
        have h0u : chartCoordU (hpos (c m)) (hh (c m)).1.1 (c m) = 0 := by
          calc chartCoordU (hpos (c m)) (hh (c m)).1.1 (c m)
              = chartCoordU (hpos (c m)) (hh (c m)).1.1 (hpos (c m) (0, 0)) :=
                congrArg _ (hh (c m)).2.1.symm
            _ = 0 := chartCoordU_apply (hh (c m)).1.1 0 0
        rw [h0u] at hlu; exact hlu.symm
      let s₁ : ℝ := chartCoordS (hpos (c m)) (hh (c m)).1.1 (c (m + 1))
      have hs₁_eq : hpos (c m) (realEquivEuclideanOne s₁, 0) = c (m + 1) := by
        rw [← hcm_u0]; exact chart_apply_coords (hh (c m)).1.1 hcm_in
      have hs₁_pos : 0 < s₁ := by
        by_contra hle; push Not at hle
        have h0s : chartCoordS (hpos (c m)) (hh (c m)).1.1 (c m) = 0 := by
          calc chartCoordS (hpos (c m)) (hh (c m)).1.1 (c m)
              = chartCoordS (hpos (c m)) (hh (c m)).1.1 (hpos (c m) (0, 0)) :=
                congrArg _ (hh (c m)).2.1.symm
            _ = 0 := by rw [chartCoordS_apply]; rfl
        rcases eq_or_lt_of_le hle with h0 | hneg
        · have heq : c (m + 1) = c m := by
            rw [← hs₁_eq, h0]
            have : realEquivEuclideanOne 0 = 0 := by exact realEquivEuclideanOne_zero
            rw [this]; exact (hh (c m)).2.1
          exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hstep.2 (heq ▸ hstep.2)
        · have hlt := leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
            hcm_in ⟨(0, 0), (hh (c m)).2.1⟩ (by rwa [h0s])
          exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hstep.2 hlt
      -- Shrink `δm` so `Ψm y m ∈ Metric.ball (c m) r₀`.
      have htop_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin u) ↦ Ψm y (m : ℝ)) 0 := by
        have h1 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin u) ↦ Ψm y (m : ℝ))
            (Metric.ball 0 δm) :=
          hΨm_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun y hy ↦ ⟨hy, ⟨Nat.cast_nonneg m, le_rfl⟩⟩)
        exact h1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδm_pos))
      have hnhds : {y | Ψm y (m : ℝ) ∈ Metric.ball (c m) r₀} ∈
          nhds (0 : EuclideanSpace ℝ (Fin u)) :=
        htop_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by
          rw [hΨmm]; exact Metric.mem_ball_self hr₀))
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hnhds
      let δ' : ℝ := min δm δ₁
      have hδ'_pos : 0 < δ' := lt_min hδm_pos hδ₁_pos
      have hδ'_le_m : δ' ≤ δm := min_le_left _ _
      have htop_in : ∀ y ∈ Metric.ball 0 δ', Ψm y (m : ℝ) ∈ Set.range (hpos (c m)) := fun y hy ↦
        (hh (c m)).2.2.1 (hδ₁ (Metric.ball_subset_ball (min_le_right _ _) hy))
      let ψ : EuclideanSpace ℝ (Fin u) → EuclideanSpace ℝ (Fin u) :=
        fun y ↦ chartCoordU (hpos (c m)) (hh (c m)).1.1 (Ψm y (m : ℝ))
      have hψ_cont : ContinuousOn ψ (Metric.ball 0 δ') :=
        (continuousOn_chartCoordU (hh (c m)).1.1).comp
          (hΨm_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun y hy ↦ ⟨Metric.ball_subset_ball hδ'_le_m hy, ⟨Nat.cast_nonneg m, le_rfl⟩⟩))
          htop_in
      have hψ_eq : ∀ y ∈ Metric.ball 0 δ', hpos (c m) (0, ψ y) = Ψm y (m : ℝ) := fun y hy ↦ by
        have hu_mem : Ψm y (m : ℝ) ∈ unstableSet F (c m) ∩ Set.range (hpos (c m)) :=
          ⟨hΨmm ▸ hΨm_u y (Metric.ball_subset_ball hδ'_le_m hy) m ⟨Nat.cast_nonneg m, le_rfl⟩,
            htop_in y hy⟩
        rw [unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_self F (c m)) ⟨(0, 0), (hh (c m)).2.1⟩] at hu_mem
        have hs0 : chartCoordS (hpos (c m)) (hh (c m)).1.1 (Ψm y (m : ℝ)) = 0 := by
          have h1 := (mem_localUnstableSet_iff_chartCoordS_eq (hh (c m)).1
            ⟨(0, 0), (hh (c m)).2.1⟩ (htop_in y hy)).mp hu_mem.1
          have h0s : chartCoordS (hpos (c m)) (hh (c m)).1.1 (c m) = 0 := by
            calc chartCoordS (hpos (c m)) (hh (c m)).1.1 (c m)
                = chartCoordS (hpos (c m)) (hh (c m)).1.1 (hpos (c m) (0, 0)) :=
                  congrArg _ (hh (c m)).2.1.symm
              _ = 0 := by rw [chartCoordS_apply]; rfl
          rw [h0s] at h1; exact h1.symm
        have hzero : realEquivEuclideanOne 0 = 0 := by exact realEquivEuclideanOne_zero
        rw [← hzero, ← hs0]
        exact chart_apply_coords (hh (c m)).1.1 (htop_in y hy)
      have hψ0 : ψ 0 = 0 := by
        dsimp only [ψ]; rw [hΨmm]
        calc chartCoordU (hpos (c m)) (hh (c m)).1.1 (c m)
            = chartCoordU (hpos (c m)) (hh (c m)).1.1 (hpos (c m) (0, 0)) :=
              congrArg _ (hh (c m)).2.1.symm
          _ = 0 := chartCoordU_apply (hh (c m)).1.1 0 0
      let Ψ' : EuclideanSpace ℝ (Fin u) → ℝ → E := fun y t ↦
        if t ≤ (m : ℝ) then Ψm y t
        else hpos (c m) (realEquivEuclideanOne ((t - (m : ℝ)) * s₁), ψ y)
      have hΨ'_top : ∀ y ∈ Metric.ball 0 δ', ∀ t : ℝ, (m : ℝ) ≤ t →
          Ψ' y t = hpos (c m) (realEquivEuclideanOne ((t - (m : ℝ)) * s₁), ψ y) := by
        intro y hy t ht
        dsimp only [Ψ']
        split_ifs with hle
        · have htm : t = (m : ℝ) := le_antisymm hle ht
          rw [htm, sub_self, zero_mul]
          have hzero : realEquivEuclideanOne 0 = 0 := by exact realEquivEuclideanOne_zero
          rw [hzero, hψ_eq y hy]
        · rfl
      refine ⟨δ', hδ'_pos, Ψ', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- Continuity on `ball 0 δ' ×ˢ Icc 0 (m + 1)`.
        have hS1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin u) × ℝ ↦ Ψ' p.1 p.2)
            (Metric.ball 0 δ' ×ˢ Set.Icc (0 : ℝ) (m : ℝ)) := by
          refine (hΨm_cont.mono (Set.prod_mono (Metric.ball_subset_ball hδ'_le_m)
            Set.Subset.rfl)).congr fun p hp ↦ ?_
          have hle : p.2 ≤ (m : ℝ) := hp.2.2
          simp only [Ψ', hle, ↓reduceIte]
        have hS2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin u) × ℝ ↦ Ψ' p.1 p.2)
            (Metric.ball 0 δ' ×ˢ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
          have hcont2 : ContinuousOn
              (fun p : EuclideanSpace ℝ (Fin u) × ℝ ↦
                hpos (c m) (realEquivEuclideanOne ((p.2 - (m : ℝ)) * s₁), ψ p.1))
              (Metric.ball 0 δ' ×ˢ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
            refine (hh (c m)).1.1.continuous.comp_continuousOn ?_
            exact (realEquivEuclideanOne.continuous.comp
              ((continuous_snd.sub continuous_const).mul continuous_const)).continuousOn.prodMk
              (hψ_cont.comp continuous_fst.continuousOn (fun p hp ↦ hp.1))
          exact hcont2.congr fun p hp ↦ hΨ'_top p.1 hp.1 p.2 hp.2.1
        have hunion :
            Metric.ball (0 : EuclideanSpace ℝ (Fin u)) δ' ×ˢ Set.Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
              (Metric.ball 0 δ' ×ˢ Set.Icc (0 : ℝ) (m : ℝ)) ∪
              (Metric.ball 0 δ' ×ˢ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
          rw [← Set.prod_union,
            Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg m) (by push_cast; linarith)]
        rw [hunion]
        intro p hp
        let U : Set (EuclideanSpace ℝ (Fin u) × ℝ) :=
          Metric.ball 0 δ' ×ˢ Set.Icc (0 : ℝ) (m : ℝ)
        let V : Set (EuclideanSpace ℝ (Fin u) × ℝ) :=
          Metric.ball 0 δ' ×ˢ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)
        have hopen1 : IsOpen {q : EuclideanSpace ℝ (Fin u) × ℝ | q.2 < (m : ℝ)} :=
          isOpen_lt continuous_snd continuous_const
        have hopen2 : IsOpen {q : EuclideanSpace ℝ (Fin u) × ℝ | (m : ℝ) < q.2} :=
          isOpen_lt continuous_const continuous_snd
        rcases lt_trichotomy p.2 (m : ℝ) with hlt | heq | hgt
        · have hpU : p ∈ U := by
            rcases hp with h1 | h2
            · exact h1
            · exact (not_le_of_gt hlt h2.2.1).elim
          have hinter : (U ∪ V) ∩ {q | q.2 < (m : ℝ)} = U ∩ {q | q.2 < (m : ℝ)} := by
            ext q; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, U, V]
            constructor
            · rintro ⟨h1 | h2, hq⟩
              · exact ⟨h1, hq⟩
              · exact (not_le_of_gt hq h2.2.1).elim
            · rintro ⟨h1, hq⟩; exact ⟨Or.inl h1, hq⟩
          rw [← continuousWithinAt_inter (hopen1.mem_nhds hlt), hinter]
          exact (hS1 p hpU).mono Set.inter_subset_left
        · have hp1 : p.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin u)) δ' :=
            hp.elim (fun h ↦ h.1) (fun h ↦ h.1)
          have hpU : p ∈ U := ⟨hp1, ⟨by rw [heq]; exact Nat.cast_nonneg m, heq.le⟩⟩
          have hpV : p ∈ V := ⟨hp1, ⟨heq.ge, by rw [heq]; push_cast; linarith⟩⟩
          exact (hS1 p hpU).union (hS2 p hpV)
        · have hpV : p ∈ V := by
            rcases hp with h1 | h2
            · exact (not_le_of_gt hgt h1.2.2).elim
            · exact h2
          have hinter : (U ∪ V) ∩ {q | (m : ℝ) < q.2} = V ∩ {q | (m : ℝ) < q.2} := by
            ext q; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, U, V]
            constructor
            · rintro ⟨h1 | h2, hq⟩
              · exact (not_le_of_gt hq h1.2.2).elim
              · exact ⟨h2, hq⟩
            · rintro ⟨h2, hq⟩; exact ⟨Or.inr h2, hq⟩
          rw [← continuousWithinAt_inter (hopen2.mem_nhds hgt), hinter]
          exact (hS2 p hpV).mono Set.inter_subset_left
      · have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        simp only [Ψ', h0m, ↓reduceIte]; exact hΨm0
      · rw [hΨ'_top 0 (Metric.mem_ball_self hδ'_pos) ((m + 1 : ℕ) : ℝ) (by push_cast; linarith),
          hψ0]
        have h1 : (((m + 1 : ℕ) : ℝ) - (m : ℝ)) * s₁ = s₁ := by push_cast; ring
        rw [h1, hs₁_eq]
      · intro y hy
        have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        simp only [Ψ', h0m, ↓reduceIte]
        exact hΨm_init y (Metric.ball_subset_ball hδ'_le_m hy)
      · intro y hy t ht
        by_cases hle : t ≤ (m : ℝ)
        · simp only [Ψ', hle, ↓reduceIte]
          exact hΨm_u y (Metric.ball_subset_ball hδ'_le_m hy) t ⟨ht.1, hle⟩
        · push Not at hle
          rw [hΨ'_top y hy t hle.le, hΨ'_top 0 (Metric.mem_ball_self hδ'_pos) t hle.le, hψ0]
          have hloc : hpos (c m) (realEquivEuclideanOne ((t - (m : ℝ)) * s₁), ψ y) ∈
              localUnstableSet F ε
                (hpos (c m) (realEquivEuclideanOne ((t - (m : ℝ)) * s₁), 0)) := by
            rw [mem_localUnstableSet_iff_chartCoordS_eq (hh (c m)).1 ⟨_, rfl⟩ ⟨_, rfl⟩,
              chartCoordS_apply, chartCoordS_apply]
          exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u _ hloc
      · intro y hy t ht
        have hy0 : Ψ' y 0 = Ψm y 0 := by simp [Ψ']
        rw [hy0]
        by_cases hle : t ≤ (m : ℝ)
        · simp only [Ψ', hle, ↓reduceIte]
          exact hΨm_s y (Metric.ball_subset_ball hδ'_le_m hy) t ⟨ht.1, hle⟩
        · push Not at hle
          rw [hΨ'_top y hy t hle.le]
          have hloc : hpos (c m) (realEquivEuclideanOne ((t - (m : ℝ)) * s₁), ψ y) ∈
              localStableSet F ε (Ψm y (m : ℝ)) := by
            rw [mem_localStableSet_iff_chartCoordU_eq (hh (c m)).1 (htop_in y hy) ⟨_, rfl⟩,
              chartCoordU_apply]
          exact mem_stableSet_trans
            (hΨm_s y (Metric.ball_subset_ball hδ'_le_m hy) m ⟨Nat.cast_nonneg m, le_rfl⟩)
            (localStableSet_subset_stableSet_of_exp hlam hcon_s _ hloc)
      · intro y hy t₁ ht₁ t₂ ht₂ hlt
        have hstep_lt : ∀ s a' b' : ℝ, (m : ℝ) ≤ a' → a' < b' →
            LeafLt F hpos (Ψ' y a') (Ψ' y b') := fun _ a' b' ha' hab' ↦ by
          rw [hΨ'_top y hy a' ha', hΨ'_top y hy b' (ha'.trans hab'.le)]
          apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc ⟨_, rfl⟩ ⟨_, rfl⟩
          rw [chartCoordS_apply, chartCoordS_apply, realEquivEuclideanOne_apply,
            realEquivEuclideanOne_apply]
          nlinarith
        by_cases h2 : t₂ ≤ (m : ℝ)
        · have h1le : t₁ ≤ (m : ℝ) := hlt.le.trans h2
          simp only [Ψ', h1le, h2, ↓reduceIte]
          exact hΨm_lt y (Metric.ball_subset_ball hδ'_le_m hy) t₁ ⟨ht₁.1, h1le⟩
            t₂ ⟨ht₂.1, h2⟩ hlt
        · push Not at h2
          by_cases h1 : (m : ℝ) ≤ t₁
          · exact hstep_lt 0 t₁ t₂ h1 hlt
          · push Not at h1
            have hleft : LeafLt F hpos (Ψ' y t₁) (Ψ' y (m : ℝ)) := by
              have h1le : t₁ ≤ (m : ℝ) := h1.le
              simp only [Ψ', h1le, le_rfl, ↓reduceIte]
              exact hΨm_lt y (Metric.ball_subset_ball hδ'_le_m hy) t₁ ⟨ht₁.1, h1le⟩
                m ⟨Nat.cast_nonneg m, le_rfl⟩ h1
            exact leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc hleft
              (hstep_lt 0 (m : ℝ) t₂ le_rfl h2)
  obtain ⟨δ, hδ_pos, Ψ, hΨ_cont, hΨ0, hΨN, hΨ_init, hΨ_u, hΨ_s, hΨ_lt⟩ := hbuild N le_rfl
  let Φ : EuclideanSpace ℝ (Fin u) → ℝ → E := fun y t ↦ Ψ y (t * (N : ℝ))
  have hmul : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * (N : ℝ) ∈ Set.Icc (0 : ℝ) (N : ℝ) := fun t ht ↦
    ⟨mul_nonneg ht.1 hN_pos.le, by nlinarith [ht.2]⟩
  have hΦ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin u) × ℝ ↦ Φ p.1 p.2)
      (Metric.ball 0 δ ×ˢ Set.Icc 0 1) :=
    hΨ_cont.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const)).continuousOn
      (fun p hp ↦ ⟨hp.1, hmul p.2 hp.2⟩)
  refine ⟨δ, hδ_pos, Φ, hΦ_cont, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Φ, zero_mul]; exact hΨ0
  · simp only [Φ, one_mul]; rw [hΨN, hc_N]
  · intro y hy; simp only [Φ, zero_mul]; exact hΨ_init y hy
  · intro y hy t ht; exact hΨ_u y hy (t * (N : ℝ)) (hmul t ht)
  · intro y hy t ht
    have h0 : Φ y 0 = Ψ y 0 := by simp [Φ]
    rw [h0]; exact hΨ_s y hy (t * (N : ℝ)) (hmul t ht)
  · intro y hy t₁ ht₁ t₂ ht₂ hlt
    exact hΨ_lt y hy _ (hmul t₁ ht₁) _ (hmul t₂ ht₂) (mul_lt_mul_of_pos_right hlt hN_pos)
  · -- Surjectivity onto the closed stable segment `[Φ y 0, Φ y 1]` via IVT.
    intro y hy w hw_s hw_lo hw_hi
    obtain ⟨ey, hey_zero, hey_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc (Φ y 0)
    have hey_le : ∀ {p q : ↥(stableSet F (Φ y 0))},
        (p.1 = q.1 ∨ LeafLt F hpos p.1 q.1) → ey.symm p ≤ ey.symm q := by
      intro p q hpq
      by_contra hlt; push Not at hlt
      have hqp : LeafLt F hpos q.1 p.1 := by
        simpa only [ey.apply_symm_apply] using hey_lt hlt
      rcases hpq with heq | hpq'
      · exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hqp (heq ▸ hqp)
      · exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hpq' hqp
    let g : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      ey.symm ⟨Φ y t, by
        have h0 : Φ y 0 = Ψ y 0 := by simp [Φ]
        rw [h0]; exact hΨ_s y hy _ (hmul t ht)⟩ else 0
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
      have hΦy : ContinuousOn (fun t ↦ Φ y t) (Set.Icc (0 : ℝ) 1) :=
        hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht ↦ ⟨hy, ht⟩)
      have hsub_cont : ContinuousOn
          (fun t : Set.Icc (0 : ℝ) 1 ↦
            ey.symm ⟨Φ y t.1, by
              have h0 : Φ y 0 = Ψ y 0 := by simp [Φ]
              rw [h0]; exact hΨ_s y hy _ (hmul t.1 t.2)⟩) Set.univ :=
        (ey.symm.continuous.comp
          ((hΦy.comp_continuous continuous_subtype_val fun t ↦ t.2).subtype_mk _)).continuousOn
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuousOn_univ.mp hsub_cont).congr fun t ↦ ?_
      have ht2 : t.1 ∈ Set.Icc (0 : ℝ) 1 := t.2
      simp only [Set.domRestrict_apply, g, ht2, ↓reduceDIte]
    have hg0 : g 0 = ey.symm ⟨Φ y 0, mem_stableSet_self F (Φ y 0)⟩ := by
      simp [g]
    have hg1 : g 1 = ey.symm ⟨Φ y 1, by
        have h0 : Φ y 0 = Ψ y 0 := by simp [Φ]
        rw [h0]; exact hΨ_s y hy _ (hmul 1 ⟨zero_le_one, le_rfl⟩)⟩ := by
      simp [g]
    have hmem_Icc : ey.symm ⟨w, hw_s⟩ ∈ Set.Icc (g 0) (g 1) := by
      rw [hg0, hg1]
      exact ⟨hey_le (hw_lo.imp Eq.symm id), hey_le hw_hi⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont hmem_Icc
    refine ⟨t, ht, ?_⟩
    simp only [g, ht, ↓reduceDIte] at hgt
    exact congrArg Subtype.val (ey.symm.injective hgt)

omit [LocallyPathConnectedSpace E] in
/-- The `W^s`-saturation of any unstable leaf `W^u(F, z)` is open in `E`. -/
theorem isOpen_stableSaturation_unstableSet
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (z : E) :
    IsOpen {x : E | (unstableSet F z ∩ stableSet F x).Nonempty} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨w, hw_u, hw_s⟩
  have hopen := isOpen_stableSaturation_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc w 1
  have hx_mem : x ∈ {y : E | (hpos w '' ({(0 : EuclideanSpace ℝ (Fin 1))} ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin u)) 1) ∩ stableSet F y).Nonempty} := by
    refine ⟨w, ⟨(0, 0), ⟨rfl, Metric.mem_ball_self zero_lt_one⟩, (hh w).2.1⟩, hw_s⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hx_mem) ?_
  rintro y ⟨q, ⟨⟨s, v⟩, ⟨hs, _⟩, rfl⟩, hqs⟩
  simp only [Set.mem_singleton_iff] at hs
  have hloc : hpos w (s, v) ∈ localUnstableSet F ε w := by
    rw [hs]
    have hm : hpos w (0, v) ∈ hpos w '' ({(0 : EuclideanSpace ℝ (Fin 1))} ×ˢ Set.univ) :=
      ⟨(0, v), ⟨rfl, Set.mem_univ _⟩, rfl⟩
    rw [((hh w).1.2 0 0).2, (hh w).2.1] at hm; exact hm.1
  exact ⟨hpos w (s, v),
    mem_unstableSet_trans hw_u (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u w hloc), hqs⟩

/-- The `W^u`-saturation of the open positive stable ray `{q ∈ W^s(p) | LeafLt p q}` is open. -/
theorem isOpen_unstableSaturation_posRay
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (p : E) :
    IsOpen {x : E | ∃ q ∈ stableSet F p, LeafLt F hpos p q ∧ x ∈ unstableSet F q} := by
  have heq : {x : E | ∃ q ∈ stableSet F p, LeafLt F hpos p q ∧ x ∈ unstableSet F q} =
      {x : E | (stableSet F p ∩ unstableSet F x).Nonempty} ∩ unstableHalfPos F hpos p := by
    ext x; constructor
    · rintro ⟨q, hqs, hlt, hxq⟩
      refine ⟨⟨q, hqs, mem_unstableSet_comm.mp hxq⟩, ?_⟩
      exact (leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F p) hxq hlt).1
    · rintro ⟨⟨q, hqs, hqx⟩, hxpos⟩
      refine ⟨q, hqs, ?_, mem_unstableSet_comm.mp hqx⟩
      have hsp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc p
      have hqpos : q ∈ unstableHalfPos F hpos p :=
        (unstableHalfSpaces_saturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc hqx).2 hxpos
      obtain ⟨es, hes0, heslt⟩ :=
        exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc p
      let t := es.symm ⟨q, hqs⟩
      have het : (es t : E) = q := congrArg Subtype.val (es.apply_symm_apply ⟨q, hqs⟩)
      have ht_pos : 0 < t := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hneg
        · have hqp : q = p := by rw [← het, h0, hes0]
          have hmem : q ∈ (unstableSet F p)ᶜ := hsp.2.2.2.2.2.1 ▸ Or.inr hqpos
          exact hmem (hqp ▸ mem_unstableSet_self F p)
        · have hlt : LeafLt F hpos q p := by simpa only [het, hes0] using heslt hneg
          exact Set.disjoint_left.mp hsp.2.2.2.2.1 hlt.2 hqpos
      simpa only [het, hes0] using heslt ht_pos
  rw [heq]
  exact (isOpen_unstableSaturation_stableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc p).inter
    (unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc p).2.1

end TubeAndSaturations

section FixedPointDynamics

variable {E M : Type*} [MetricSpace E] [TopologicalSpace M]
variable {P : E → M} {f : M ≃ₜ M} {F : E ≃ₜ E}

/-- Positive iterates of a lifted map `H = g • F^k` (`k ≥ 1`) fixing `p` contract every point of
`W^s(F, p)` to `p`. -/
theorem tendsto_stableSet_of_fixedPt
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hsem : ∀ x : E, P (F x) = f (P x))
    {k : ℕ} (hk : 0 < k) (g : deck P) {p : E}
    (hp : g • (F ^ (k : ℤ)) p = p) {x : E} (hx : x ∈ stableSet F p) :
    Tendsto (fun j : ℕ ↦ ((((F ^ (k : ℤ)).trans g.1) ^ (j : ℤ))) x) atTop (nhds p) := by
  let H : E ≃ₜ E := (F ^ (k : ℤ)).trans g.1
  have hH_fix : ∀ j : ℕ, (H ^ (j : ℤ)) p = p := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show ((j + 1 : ℕ) : ℤ) = 1 + (j : ℤ) by omega, zpow_add, zpow_one,
        Homeomorph.mul_apply, ih]; exact hp
  have hH_iter : ∀ j : ℕ, ∃ d : deck P,
      ∀ y : E, (H ^ (j : ℤ)) y = d • (F ^ ((j * k : ℕ) : ℤ)) y := fun j ↦ by
    induction j with
    | zero => exact ⟨1, fun y ↦ by simp⟩
    | succ j ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨d', -, hd'⟩ := exists_deck_conj_zpow hsem (k : ℤ) d
      refine ⟨g * d', fun y ↦ ?_⟩
      rw [show ((j + 1 : ℕ) : ℤ) = 1 + (j : ℤ) by omega, zpow_add, zpow_one,
        Homeomorph.mul_apply]
      change g • (F ^ (k : ℤ)) ((H ^ (j : ℤ)) y) = _
      rw [hd y, hd', mul_smul, ← Homeomorph.mul_apply, ← zpow_add]
      have hexp : (k : ℤ) + ((j * k : ℕ) : ℤ) = (((j + 1) * k : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp]
  rw [tendsto_iff_dist_tendsto_zero]
  have hsub : Tendsto (fun j : ℕ ↦ dist ((F ^ ((j * k : ℕ) : ℤ)) p) ((F ^ ((j * k : ℕ) : ℤ)) x))
      atTop (nhds 0) :=
    hx.comp (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right k hab)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hk⟩)
  refine hsub.congr fun j ↦ ?_
  obtain ⟨d, hd⟩ := hH_iter j
  calc dist ((F ^ ((j * k : ℕ) : ℤ)) p) ((F ^ ((j * k : ℕ) : ℤ)) x)
      = dist ((F ^ ((j * k : ℕ) : ℤ)) x) ((F ^ ((j * k : ℕ) : ℤ)) p) := dist_comm _ _
    _ = dist (d • (F ^ ((j * k : ℕ) : ℤ)) x) (d • (F ^ ((j * k : ℕ) : ℤ)) p) :=
        ((hdeck_iso d).dist_eq _ _).symm
    _ = dist ((H ^ (j : ℤ)) x) ((H ^ (j : ℤ)) p) := by rw [hd x, hd p]
    _ = dist ((H ^ (j : ℤ)) x) p := by rw [hH_fix j]

/-- Negative iterates of a lifted map `H = g • F^k` (`k ≥ 1`) fixing `p` contract every point of
`W^u(F, p)` to `p`. -/
theorem tendsto_unstableSet_of_fixedPt
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hsem : ∀ x : E, P (F x) = f (P x))
    {k : ℕ} (hk : 0 < k) (g : deck P) {p : E}
    (hp : g • (F ^ (k : ℤ)) p = p) {x : E} (hx : x ∈ unstableSet F p) :
    Tendsto (fun j : ℕ ↦ ((((F ^ (k : ℤ)).trans g.1) ^ (-(j : ℤ)))) x) atTop (nhds p) := by
  let H : E ≃ₜ E := (F ^ (k : ℤ)).trans g.1
  have hH_symm_p : H.symm p = p := by
    apply H.injective; rw [H.apply_symm_apply]; exact hp.symm
  have hH_fix : ∀ j : ℕ, (H ^ (-(j : ℤ))) p = p := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show -((j + 1 : ℕ) : ℤ) = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply]
      change H.symm ((H ^ (-(j : ℤ))) p) = p
      rw [ih, hH_symm_p]
  have hH_neg_iter : ∀ j : ℕ, ∃ d : deck P,
      ∀ y : E, (H ^ (-(j : ℤ))) y = d • (F ^ (-((j * k : ℕ) : ℤ))) y := fun j ↦ by
    induction j with
    | zero => exact ⟨1, fun y ↦ by simp⟩
    | succ j ih =>
      obtain ⟨d, hd⟩ := ih
      have hHsymm : ∀ y : E, H.symm y = (F ^ (-(k : ℤ))) (g⁻¹ • y) := fun y ↦ by
        apply H.injective
        rw [H.apply_symm_apply]
        symm
        change g • (F ^ (k : ℤ)) ((F ^ (-(k : ℤ))) (g⁻¹ • y)) = y
        rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
          Homeomorph.one_apply, smul_inv_smul]
      obtain ⟨d', -, hd'⟩ := exists_deck_conj_zpow hsem (-(k : ℤ)) (g⁻¹ * d)
      refine ⟨d', fun y ↦ ?_⟩
      rw [show -((j + 1 : ℕ) : ℤ) = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply]
      change H.symm ((H ^ (-(j : ℤ))) y) = _
      rw [hHsymm, hd y, ← mul_smul, hd', ← Homeomorph.mul_apply, ← zpow_add]
      have hexp : -(k : ℤ) + -((j * k : ℕ) : ℤ) = -(((j + 1) * k : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp]
  rw [tendsto_iff_dist_tendsto_zero]
  have hsub : Tendsto (fun j : ℕ ↦
      dist ((F ^ (-((j * k : ℕ) : ℤ))) p) ((F ^ (-((j * k : ℕ) : ℤ))) x)) atTop (nhds 0) :=
    hx.comp (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right k hab)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hk⟩)
  refine hsub.congr fun j ↦ ?_
  obtain ⟨d, hd⟩ := hH_neg_iter j
  calc dist ((F ^ (-((j * k : ℕ) : ℤ))) p) ((F ^ (-((j * k : ℕ) : ℤ))) x)
      = dist ((F ^ (-((j * k : ℕ) : ℤ))) x) ((F ^ (-((j * k : ℕ) : ℤ))) p) := dist_comm _ _
    _ = dist (d • (F ^ (-((j * k : ℕ) : ℤ))) x) (d • (F ^ (-((j * k : ℕ) : ℤ))) p) :=
        ((hdeck_iso d).dist_eq _ _).symm
    _ = dist ((H ^ (-(j : ℤ))) x) ((H ^ (-(j : ℤ))) p) := by rw [hd x, hd p]
    _ = dist ((H ^ (-(j : ℤ))) x) p := by rw [hH_fix j]

/-- For any `1 ≤ u` and any homeomorphism `H` of `E` fixing `p` and preserving `W^u(F, p)`,
`H ^ 2` leaves invariant a non-empty connected subset `C ⊆ W^u(F, p) \ {p}` which is open in
`W^u(F, p)` and satisfies `p ∈ closure C`. -/
theorem exists_invariant_component_punctured_unstableSet
    [SimplyConnectedSpace E] {u : ℕ} (hu : 1 ≤ u) {lam ε r₀ : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (H : E ≃ₜ E) {p : E} (hp : H p = p)
    (hHu : ∀ x : E, x ∈ unstableSet F p ↔ H x ∈ unstableSet F p) :
    ∃ C : Set E, C ⊆ unstableSet F p \ {p} ∧ C.Nonempty ∧ IsConnected C ∧
      p ∈ closure C ∧
      (∀ x ∈ C, H (H x) ∈ C) ∧ (∀ x ∈ C, H.symm (H.symm x) ∈ C) := by
  obtain ⟨e₀⟩ := exists_unstableSet_homeomorph_euclideanSpace
    hlam hε hr₀ hcon_s hcon_u hpos hh hinc p
  let c₀ : EuclideanSpace ℝ (Fin u) := e₀ ⟨p, mem_unstableSet_self F p⟩
  let e : ↥(unstableSet F p) ≃ₜ EuclideanSpace ℝ (Fin u) :=
    e₀.trans (Homeomorph.addRight (-c₀))
  have hep : e ⟨p, mem_unstableSet_self F p⟩ = 0 := by simp [e, c₀]
  have he_symm0 : (e.symm 0 : E) = p := by
    have : e.symm 0 = ⟨p, mem_unstableSet_self F p⟩ := by
      apply e.injective; rw [e.apply_symm_apply, hep]
    exact congrArg Subtype.val this
  have hHu_symm : ∀ x : E, x ∈ unstableSet F p ↔ H.symm x ∈ unstableSet F p := fun x ↦ by
    have h1 := hHu (H.symm x); rw [H.apply_symm_apply] at h1; exact h1.symm
  have hH_symm_p : H.symm p = p := by apply H.injective; rw [H.apply_symm_apply, hp]
  by_cases hu2 : 2 ≤ u
  · let V : Set (EuclideanSpace ℝ (Fin u)) := {(0 : EuclideanSpace ℝ (Fin u))}ᶜ
    have hV_conn : IsConnected V := by
      have hrank : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin u)) := by
        rw [finrank_euclideanSpace_fin]; omega
      have hcard : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin u)) := by
        rw [← Module.finrank_eq_rank]; exact_mod_cast hrank
      exact isConnected_compl_singleton_of_one_lt_rank hcard 0
    let C : Set E := Subtype.val '' (e.symm '' V)
    have hC_eq : C = unstableSet F p \ {p} := by
      ext x; constructor
      · rintro ⟨y, ⟨v, hv, hy⟩, rfl⟩
        refine ⟨y.2, ?_⟩
        intro hxp
        have h1 : e.symm v = ⟨p, mem_unstableSet_self F p⟩ := hy.trans (Subtype.ext hxp)
        have hv0 : v = 0 := by
          have := congrArg e h1; rwa [e.apply_symm_apply, hep] at this
        exact hv hv0
      · rintro ⟨hx_u, hxp⟩
        refine ⟨⟨x, hx_u⟩, ⟨e ⟨x, hx_u⟩, ?_, e.symm_apply_apply _⟩, rfl⟩
        intro h0
        have : (⟨x, hx_u⟩ : ↥(unstableSet F p)) = ⟨p, mem_unstableSet_self F p⟩ := by
          apply e.injective; rw [h0, hep]
        exact hxp (congrArg Subtype.val this)
    refine ⟨C, hC_eq.subset, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hV_conn.nonempty.image e.symm).image Subtype.val
    · exact (hV_conn.image e.symm e.symm.continuous.continuousOn).image
        Subtype.val continuous_subtype_val.continuousOn
    · rw [Metric.mem_closure_iff]
      intro δ hδ
      have hcont : ContinuousAt (fun t : ℝ ↦ (e.symm (WithLp.toLp 2 fun _ : Fin u ↦ t) : E)) 0 :=
        (continuous_subtype_val.comp e.symm.continuous).continuousAt.comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin u ↦ ℝ)).continuousAt.comp
            (continuous_pi fun _ ↦ continuous_id).continuousAt)
      have hzero : (WithLp.toLp 2 fun _ : Fin u ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin u)) := by
        ext i; simp
      have h0eq : (e.symm (WithLp.toLp 2 fun _ : Fin u ↦ (0 : ℝ)) : E) = p := by
        rw [hzero, he_symm0]
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont δ hδ
      let t : ℝ := η / 2
      have ht_pos : 0 < t := half_pos hη_pos
      let v : EuclideanSpace ℝ (Fin u) := WithLp.toLp 2 fun _ : Fin u ↦ t
      refine ⟨(e.symm v : E), ?_, ?_⟩
      · rw [hC_eq]
        refine ⟨(e.symm v).2, fun hxp ↦ ?_⟩
        have h1 : e.symm v = ⟨p, mem_unstableSet_self F p⟩ := Subtype.ext hxp
        have hv0 : v = 0 := by
          have := congrArg e h1; rwa [e.apply_symm_apply, hep] at this
        have : v ⟨0, by omega⟩ = 0 := congrFun (congrArg WithLp.ofLp hv0) ⟨0, by omega⟩
        simp [v] at this; linarith
      · have hdist := hη (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact half_lt_self hη_pos : dist t 0 < η)
        rw [h0eq, dist_comm] at hdist
        exact hdist
    · intro x hx
      rw [hC_eq] at hx ⊢
      refine ⟨(hHu _).mp ((hHu _).mp hx.1), fun hxp ↦ hx.2 (H.injective (H.injective (by
        rw [hxp, hp, hp])))⟩
    · intro x hx
      rw [hC_eq] at hx ⊢
      refine ⟨(hHu_symm _).mp ((hHu_symm _).mp hx.1), fun hxp ↦ hx.2 (H.symm.injective
        (H.symm.injective (by rw [hxp, hH_symm_p, hH_symm_p])))⟩
  · have hu1 : u = 1 := by omega
    subst hu1
    let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    let Rpos : Set (EuclideanSpace ℝ (Fin 1)) := {v | 0 < v idx0}
    let Rneg : Set (EuclideanSpace ℝ (Fin 1)) := {v | v idx0 < 0}
    have hRpos_conn : IsConnected Rpos := by
      have heq : Rpos = realEquivEuclideanOne '' Set.Ioi (0 : ℝ) := by
        ext v; constructor
        · intro hv; exact ⟨v idx0, hv, by ext i; rw [Fin.eq_zero i]; rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ht
      rw [heq]
      exact isConnected_Ioi.image _ realEquivEuclideanOne.continuous.continuousOn
    have hRneg_conn : IsConnected Rneg := by
      have heq : Rneg = realEquivEuclideanOne '' Set.Iio (0 : ℝ) := by
        ext v; constructor
        · intro hv; exact ⟨v idx0, hv, by ext i; rw [Fin.eq_zero i]; rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ht
      rw [heq]
      exact isConnected_Iio.image _ realEquivEuclideanOne.continuous.continuousOn
    let Cpos : Set E := Subtype.val '' (e.symm '' Rpos)
    let Cneg : Set E := Subtype.val '' (e.symm '' Rneg)
    have hpart : ∀ x ∈ unstableSet F p, x ≠ p → x ∈ Cpos ∨ x ∈ Cneg := fun x hx hxp ↦ by
      have hv : e ⟨x, hx⟩ ≠ 0 := fun h0 ↦ by
        have h1 : (⟨x, hx⟩ : ↥(unstableSet F p)) = ⟨p, mem_unstableSet_self F p⟩ :=
          e.injective (h0.trans hep.symm)
        exact hxp (congrArg Subtype.val h1)
      have hne0 : (e ⟨x, hx⟩) idx0 ≠ 0 := fun h0 ↦ hv (by ext i; rw [Fin.eq_zero i]; exact h0)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr ⟨⟨x, hx⟩, ⟨e ⟨x, hx⟩, hlt, e.symm_apply_apply _⟩, rfl⟩
      · exact Or.inl ⟨⟨x, hx⟩, ⟨e ⟨x, hx⟩, hgt, e.symm_apply_apply _⟩, rfl⟩
    have hdisj : Disjoint Cpos Cneg := by
      rw [Set.disjoint_left]
      rintro x ⟨y₁, ⟨v₁, hv₁, h1⟩, rfl⟩ ⟨y₂, ⟨v₂, hv₂, h2⟩, h12⟩
      have hsub : y₁ = y₂ := Subtype.ext h12.symm
      have hv : v₁ = v₂ := e.symm.injective (h1.trans (hsub.trans h2.symm))
      change 0 < v₁ idx0 at hv₁
      change v₂ idx0 < 0 at hv₂
      rw [hv] at hv₁
      exact (lt_asymm hv₁ hv₂).elim
    have hCpos_conn : IsConnected Cpos :=
      (hRpos_conn.image e.symm e.symm.continuous.continuousOn).image
        Subtype.val continuous_subtype_val.continuousOn
    have hCneg_conn : IsConnected Cneg :=
      (hRneg_conn.image e.symm e.symm.continuous.continuousOn).image
        Subtype.val continuous_subtype_val.continuousOn
    have hCpos_sub : Cpos ⊆ unstableSet F p \ {p} := by
      rintro x ⟨y, ⟨v, hv, h1⟩, rfl⟩
      refine ⟨y.2, fun hxp ↦ ?_⟩
      have h2 : e.symm v = ⟨p, mem_unstableSet_self F p⟩ := h1.trans (Subtype.ext hxp)
      have hv0 : v = 0 := by
        have := congrArg e h2; rwa [e.apply_symm_apply, hep] at this
      rw [hv0] at hv
      exact lt_irrefl (0 : ℝ) hv
    have hCneg_sub : Cneg ⊆ unstableSet F p \ {p} := by
      rintro x ⟨y, ⟨v, hv, h1⟩, rfl⟩
      refine ⟨y.2, fun hxp ↦ ?_⟩
      have h2 : e.symm v = ⟨p, mem_unstableSet_self F p⟩ := h1.trans (Subtype.ext hxp)
      have hv0 : v = 0 := by
        have := congrArg e h2; rwa [e.apply_symm_apply, hep] at this
      rw [hv0] at hv
      exact lt_irrefl (0 : ℝ) hv
    have hmap_ray : ∀ (φ : E ≃ₜ E), φ p = p →
        (∀ x, x ∈ unstableSet F p ↔ φ x ∈ unstableSet F p) →
        ∀ (A : Set E), IsConnected A → A ⊆ unstableSet F p \ {p} →
        φ '' A ⊆ Cpos ∨ φ '' A ⊆ Cneg := by
      intro φ hφp hφu A hA_conn hA_sub
      have himg_conn : IsConnected (φ '' A) := hA_conn.image φ φ.continuous.continuousOn
      have himg_sub : φ '' A ⊆ Cpos ∪ Cneg := by
        rintro _ ⟨x, hxA, rfl⟩
        exact hpart _ ((hφu x).mp (hA_sub hxA).1) fun h0 ↦
          (hA_sub hxA).2 (φ.injective (h0.trans hφp.symm))
      have hopenP : IsOpen (e ⁻¹' Rpos) :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ idx0)).preimage e.continuous
      have hopenN : IsOpen (e ⁻¹' Rneg) :=
        (isOpen_lt (PiLp.continuous_apply 2 _ idx0) continuous_const).preimage e.continuous
      obtain ⟨Up, hUp_o, hUp_eq⟩ := isOpen_induced_iff.mp hopenP
      obtain ⟨Un, hUn_o, hUn_eq⟩ := isOpen_induced_iff.mp hopenN
      have hUp_inter : Up ∩ unstableSet F p = Cpos := by
        ext z; constructor
        · rintro ⟨hzU, hzu⟩
          have hzmem : e ⟨z, hzu⟩ ∈ Rpos := by
            have h1 : (⟨z, hzu⟩ : ↥(unstableSet F p)) ∈ Subtype.val ⁻¹' Up := hzU
            rw [hUp_eq] at h1; exact h1
          exact ⟨⟨z, hzu⟩, ⟨e ⟨z, hzu⟩, hzmem, e.symm_apply_apply _⟩, rfl⟩
        · rintro ⟨y, ⟨v, hv, h1⟩, rfl⟩
          refine ⟨?_, y.2⟩
          have hmem : y ∈ Subtype.val ⁻¹' Up := by
            rw [hUp_eq]; change e y ∈ Rpos; rw [← h1, e.apply_symm_apply]; exact hv
          exact hmem
      have hUn_inter : Un ∩ unstableSet F p = Cneg := by
        ext z; constructor
        · rintro ⟨hzU, hzu⟩
          have hzmem : e ⟨z, hzu⟩ ∈ Rneg := by
            have h1 : (⟨z, hzu⟩ : ↥(unstableSet F p)) ∈ Subtype.val ⁻¹' Un := hzU
            rw [hUn_eq] at h1; exact h1
          exact ⟨⟨z, hzu⟩, ⟨e ⟨z, hzu⟩, hzmem, e.symm_apply_apply _⟩, rfl⟩
        · rintro ⟨y, ⟨v, hv, h1⟩, rfl⟩
          refine ⟨?_, y.2⟩
          have hmem : y ∈ Subtype.val ⁻¹' Un := by
            rw [hUn_eq]; change e y ∈ Rneg; rw [← h1, e.apply_symm_apply]; exact hv
          exact hmem
      have hcov : φ '' A ⊆ Up ∪ Un := by
        intro z hz
        rcases himg_sub hz with h1 | h2
        · exact Or.inl (by rw [← hUp_inter] at h1; exact h1.1)
        · exact Or.inr (by rw [← hUn_inter] at h2; exact h2.1)
      have hdisj_eq : ¬ (φ '' A ∩ (Up ∩ Un)).Nonempty := by
        rintro ⟨z, ⟨x, hxA, rfl⟩, hzp, hzn⟩
        have hzu : φ x ∈ unstableSet F p := (hφu x).mp (hA_sub hxA).1
        exact Set.disjoint_left.mp hdisj
          (by rw [← hUp_inter]; exact ⟨hzp, hzu⟩) (by rw [← hUn_inter]; exact ⟨hzn, hzu⟩)
      by_cases hneP : (φ '' A ∩ Up).Nonempty
      · left
        have hneN : ¬ (φ '' A ∩ Un).Nonempty := fun hN ↦
          hdisj_eq (himg_conn.isPreconnected Up Un hUp_o hUn_o hcov hneP hN)
        intro z hz
        obtain ⟨x, hxA, rfl⟩ := hz
        have hzu : φ x ∈ unstableSet F p := (hφu x).mp (hA_sub hxA).1
        rcases hcov ⟨x, hxA, rfl⟩ with hzp | hzn
        · rw [← hUp_inter]; exact ⟨hzp, hzu⟩
        · exact (hneN ⟨φ x, ⟨x, hxA, rfl⟩, hzn⟩).elim
      · right
        intro z hz
        obtain ⟨x, hxA, rfl⟩ := hz
        have hzu : φ x ∈ unstableSet F p := (hφu x).mp (hA_sub hxA).1
        rcases hcov ⟨x, hxA, rfl⟩ with hzp | hzn
        · exact (hneP ⟨φ x, ⟨x, hxA, rfl⟩, hzp⟩).elim
        · rw [← hUn_inter]; exact ⟨hzn, hzu⟩
    have hH2_pos : ∀ x ∈ Cpos, H (H x) ∈ Cpos := by
      rcases hmap_ray H hp hHu Cpos hCpos_conn hCpos_sub with hpp | hpn
      · exact fun x hx ↦ hpp ⟨H x, hpp ⟨x, hx, rfl⟩, rfl⟩
      · rcases hmap_ray H hp hHu Cneg hCneg_conn hCneg_sub with hnp | hnn
        · exact fun x hx ↦ hnp ⟨H x, hpn ⟨x, hx, rfl⟩, rfl⟩
        · exfalso
          obtain ⟨y, hy⟩ := hCpos_conn.nonempty
          have h1 : H.symm y ∈ unstableSet F p := (hHu_symm y).mp (hCpos_sub hy).1
          have hne : H.symm y ≠ p := fun h0 ↦ (hCpos_sub hy).2 (by
            have := congrArg H h0; rwa [H.apply_symm_apply, hp] at this)
          rcases hpart (H.symm y) h1 hne with hcp | hcn
          · exact Set.disjoint_left.mp hdisj hy
              (by simpa only [H.apply_symm_apply] using hpn ⟨H.symm y, hcp, rfl⟩)
          · exact Set.disjoint_left.mp hdisj hy
              (by simpa only [H.apply_symm_apply] using hnn ⟨H.symm y, hcn, rfl⟩)
    have hH2_symm_pos : ∀ x ∈ Cpos, H.symm (H.symm x) ∈ Cpos := by
      intro x hx
      have h1 : H.symm (H.symm x) ∈ unstableSet F p :=
        (hHu_symm _).mp ((hHu_symm _).mp (hCpos_sub hx).1)
      have hne : H.symm (H.symm x) ≠ p := fun h0 ↦ (hCpos_sub hx).2 (by
        have h2 : H (H (H.symm (H.symm x))) = H (H p) := congrArg (fun z ↦ H (H z)) h0
        simp only [H.apply_symm_apply, hp] at h2
        exact Set.mem_singleton_iff.mpr h2)
      rcases hpart _ h1 hne with hcp | hcn
      · exact hcp
      · exfalso
        rcases hmap_ray H hp hHu Cpos hCpos_conn hCpos_sub with hpp | hpn
        · rcases hmap_ray H hp hHu Cneg hCneg_conn hCneg_sub with hnp | hnn
          · obtain ⟨y, hy⟩ := hCneg_conn.nonempty
            have hy1 : H.symm y ∈ unstableSet F p := (hHu_symm y).mp (hCneg_sub hy).1
            have hyne : H.symm y ≠ p := fun h0 ↦ (hCneg_sub hy).2 (by
              have := congrArg H h0; rwa [H.apply_symm_apply, hp] at this)
            rcases hpart (H.symm y) hy1 hyne with h1' | h2'
            · exact Set.disjoint_left.mp hdisj
                (by simpa only [H.apply_symm_apply] using hpp ⟨H.symm y, h1', rfl⟩) hy
            · exact Set.disjoint_left.mp hdisj
                (by simpa only [H.apply_symm_apply] using hnp ⟨H.symm y, h2', rfl⟩) hy
          · have h2 := hnn ⟨H (H.symm (H.symm x)), hnn ⟨_, hcn, rfl⟩, rfl⟩
            simp only [H.apply_symm_apply] at h2
            exact Set.disjoint_left.mp hdisj hx h2
        · rcases hmap_ray H hp hHu Cneg hCneg_conn hCneg_sub with hnp | hnn
          · have h2 := hpn ⟨H (H.symm (H.symm x)), hnp ⟨_, hcn, rfl⟩, rfl⟩
            simp only [H.apply_symm_apply] at h2
            exact Set.disjoint_left.mp hdisj hx h2
          · obtain ⟨y, hy⟩ := hCpos_conn.nonempty
            have hy1 : H.symm y ∈ unstableSet F p := (hHu_symm y).mp (hCpos_sub hy).1
            have hyne : H.symm y ≠ p := fun h0 ↦ (hCpos_sub hy).2 (by
              have := congrArg H h0; rwa [H.apply_symm_apply, hp] at this)
            rcases hpart (H.symm y) hy1 hyne with h1' | h2'
            · exact Set.disjoint_left.mp hdisj hy
                (by simpa only [H.apply_symm_apply] using hpn ⟨H.symm y, h1', rfl⟩)
            · exact Set.disjoint_left.mp hdisj hy
                (by simpa only [H.apply_symm_apply] using hnn ⟨H.symm y, h2', rfl⟩)
    refine ⟨Cpos, hCpos_sub, hCpos_conn.nonempty, hCpos_conn, ?_, hH2_pos, hH2_symm_pos⟩
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hcont : ContinuousAt (fun t : ℝ ↦ (e.symm (realEquivEuclideanOne t) : E)) 0 :=
      (continuous_subtype_val.comp e.symm.continuous).continuousAt.comp
        realEquivEuclideanOne.continuous.continuousAt
    have hzero : realEquivEuclideanOne 0 = (0 : EuclideanSpace ℝ (Fin 1)) := by
      exact realEquivEuclideanOne_zero
    have h0eq : (e.symm (realEquivEuclideanOne 0) : E) = p := by
      rw [hzero, he_symm0]
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont δ hδ
    refine ⟨(e.symm (realEquivEuclideanOne (η / 2)) : E),
      ⟨_, ⟨realEquivEuclideanOne (η / 2), half_pos hη_pos, rfl⟩, rfl⟩, ?_⟩
    have hdist := hη (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη_pos)]; linarith :
      dist (η / 2) 0 < η)
    rw [h0eq, dist_comm] at hdist
    exact hdist

end FixedPointDynamics

end

end Dynamics
