module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelGraph
public import PaperLib.Geometry.StrebelDessinModuli.StrebelCovering

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Covering Projection from the Strebel Tree onto the Critical Graph

Defines the canonical covering map
`StrebelAtlas.treeProj : TreePt D.strebelMetricGraph v₀ → {x : OnePoint ℂ // x ∈ D.critGraph}`
from the universal cover metric tree of the Strebel critical graph onto the critical graph itself,
and proves:
- `StrebelAtlas.dartArc_eq_dartArc_iff`: interior uniqueness of critical trajectory segments up to
  dart reversal.
- `StrebelAtlas.treeProj_deckAct`: equivariance of `treeProj` under deck transformations.
- `StrebelAtlas.continuous_treeProj`: continuity of `treeProj`.
- `StrebelAtlas.isEvenlyCovered_treeProj`: `treeProj` is an evenly covered map (covering space).
-/

@[expose] public noncomputable section

open Complex Metric Set Filter Topology Function OnePoint
open scoped Real

namespace TauCeti.RiemannSurface

namespace StrebelAtlas

variable {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
  {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)

private theorem extφ_criticalChart_circle_eq {p : P} {u : ℂ} (hu : ‖u‖ = 1)
    {x : OnePoint ℂ} (C : CriticalChart D x) (hx : D.extφ p u = x) :
    ∃ (j : Fin (C.k + 2)) (w : ℝ), C.pole j = p ∧
      Complex.exp (Complex.I * (C.angle j : ℂ)) = u ∧
      0 < w ∧ w < Real.pi / 2 ∧
      ∀ θ : ℝ, |θ| < w → (((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ) ∈ ball (0 : ℂ) C.ρ ∧
        D.extφ p (u * Complex.exp (Complex.I * (θ : ℂ))) =
          C.γ (sectorMap C.k j ((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ))) := by
  subst hx
  exact D.extφ_criticalChart_circle p hu C

private theorem dartArc_eq_of_pole_unit {d₁ d₂ : StrebelDart D} {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₁1 : t₁ < D.dartLen d₁)
    (ht₂0 : 0 < t₂) (ht₂1 : t₂ < D.dartLen d₂)
    (hp : d₁.1 = d₂.1)
    (hu : d₁.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L d₁.1.1 * t₁ : ℝ) : ℂ)) =
      d₂.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L d₂.1.1 * t₂ : ℝ) : ℂ))) :
    d₁ = d₂ ∧ t₁ = t₂ := by
  have hshift : ∀ s : ℝ, D.dartArc d₁ (t₁ + s) = D.dartArc d₂ (t₂ + s) := fun s ↦ by
    change D.extφ d₁.1 _ = D.extφ d₂.1 _
    have hexp : ∀ (d : StrebelDart D) (a b : ℝ),
        d.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L d.1.1 * (a + b) : ℝ) : ℂ)) =
          (d.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L d.1.1 * a : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((2 * Real.pi / L d.1.1 * b : ℝ) : ℂ)) := fun d a b ↦ by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hexp d₁ t₁ s, hexp d₂ t₂ s, hu, hp]
  have ht_eq : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exfalso
      have h0 := hshift (-t₁)
      rw [add_neg_cancel, D.dartArc_zero] at h0
      have hz : D.dartArc d₂ (t₂ + -t₁) ∈ D.zeroSet := h0 ▸ (D.dartSrc d₁).2
      exact D.dartArc_notMem_zeroSet d₂ (by linarith) (by linarith) hz
    · exact heq
    · exfalso
      have h0 := hshift (-t₂)
      rw [add_neg_cancel, D.dartArc_zero] at h0
      have hz : D.dartArc d₁ (t₁ + -t₂) ∈ D.zeroSet := h0.symm ▸ (D.dartSrc d₂).2
      exact D.dartArc_notMem_zeroSet d₁ (by linarith) (by linarith) hz
  subst ht_eq
  rcases d₁ with ⟨p₁, ⟨u₁, hu₁⟩⟩
  rcases d₂ with ⟨p₂, ⟨u₂, hu₂⟩⟩
  dsimp only at hp hu
  subst hp
  have hu_start : u₁ = u₂ := mul_right_cancel₀ (Complex.exp_ne_zero _) hu
  exact ⟨congrArg (Sigma.mk p₁) (Subtype.ext hu_start), rfl⟩

/-- Interior uniqueness of critical trajectory segments: two interior dart points coincide iff
they lie on the same dart at the same parameter or on mutually reversed darts at complementary
parameters. -/
theorem dartArc_eq_dartArc_iff {d₁ d₂ : StrebelDart D} {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₁1 : t₁ < D.dartLen d₁)
    (ht₂0 : 0 < t₂) (ht₂1 : t₂ < D.dartLen d₂) :
    D.dartArc d₁ t₁ = D.dartArc d₂ t₂ ↔
      (d₁ = d₂ ∧ t₁ = t₂) ∨ (d₁ = D.dartRev d₂ ∧ t₁ = D.dartLen d₂ - t₂) := by
  constructor
  · intro heq
    obtain ⟨C⟩ := D.exists_criticalChart (D.dartArc_mem_critGraph d₁ t₁)
    have hk0 : C.k = 0 := by
      by_contra hne
      have hz : D.dartArc d₁ t₁ ∈ D.zeroSet := by
        rw [← C.γ_zero]
        exact (C.mem_zeroSet_iff (mem_ball_self C.hR)).mpr ⟨Nat.pos_of_ne_zero hne, rfl⟩
      exact D.dartArc_notMem_zeroSet d₁ ht₁0 ht₁1 hz
    let u_of : StrebelDart D → ℝ → ℂ := fun d t ↦
      d.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L d.1.1 * t : ℝ) : ℂ))
    have hun : ∀ d t, ‖u_of d t‖ = 1 := fun d t ↦ by
      rw [norm_mul, d.2.2.1, one_mul, norm_exp_I_mul_ofReal]
    have hushift : ∀ d t s, u_of d (t + s) =
        u_of d t * Complex.exp (Complex.I * ((2 * Real.pi / L d.1.1 * s : ℝ) : ℂ)) :=
      fun d t s ↦ by simp only [u_of, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    let t₂' : ℝ := D.dartLen d₂ - t₂
    have ht₂'_0 : 0 < t₂' := sub_pos.mpr ht₂1
    have ht₂'_1 : t₂' < D.dartLen (D.dartRev d₂) := by
      rw [D.dartLen_rev]; linarith
    have heq_rev : D.dartArc (D.dartRev d₂) t₂' = D.dartArc d₁ t₁ := by
      rw [D.dartArc_rev d₂ ⟨ht₂'_0.le, by linarith⟩, show D.dartLen d₂ - t₂' = t₂ by ring]
      exact heq.symm
    obtain ⟨j₁, _, hj₁_p, hj₁_a, _, _, _⟩ := D.extφ_criticalChart_circle d₁.1 (hun d₁ t₁) C
    obtain ⟨j₂, _, hj₂_p, hj₂_a, _, _, _⟩ :=
      D.extφ_criticalChart_circle_eq (hun d₂ t₂) C heq.symm
    obtain ⟨j₂', _, hj₂'_p, hj₂'_a, _, _, _⟩ :=
      D.extφ_criticalChart_circle_eq (hun (D.dartRev d₂) t₂') C heq_rev
    have hj₂'_ne : j₂' ≠ j₂ := by
      intro hjeq
      subst hjeq
      let s : ℝ := min (C.ρ / 2) (min t₂ (D.dartLen d₂ - t₂) / 2)
      have hs_pos : 0 < s := lt_min (half_pos C.hρ_pos) (half_pos (lt_min ht₂0 (sub_pos.mpr ht₂1)))
      have hs_lt : |s| < C.ρ := by
        rw [abs_of_pos hs_pos]
        linarith [min_le_left (C.ρ / 2) (min t₂ (D.dartLen d₂ - t₂) / 2), C.hρ_pos]
      have hs_le1 : s ≤ t₂ / 2 :=
        le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
      have hs_le2 : s ≤ (D.dartLen d₂ - t₂) / 2 :=
        le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
      have h1 := D.extφ_criticalChart_real_interval C j₂' (s := -s) (by rwa [abs_neg])
      have h2 := D.extφ_criticalChart_real_interval C j₂' (s := s) hs_lt
      rw [hj₂'_p, hj₂'_a, ← hushift (D.dartRev d₂) t₂' (-s),
        show t₂' + -s = t₂' - s by ring] at h1
      rw [hj₂_p, hj₂_a, ← hushift d₂ t₂ s] at h2
      have h_eq : D.dartArc (D.dartRev d₂) (t₂' - s) = D.dartArc d₂ (t₂ + s) := by
        rw [D.dartArc_rev d₂ ⟨by linarith, by linarith⟩]
        congr 1; simp only [t₂']; ring
      have hγ_eq :
          C.γ (sectorMap C.k j₂' ((-s : ℝ) : ℂ)) = C.γ (sectorMap C.k j₂' (s : ℂ)) := by
        rw [← h1, ← h2]; exact h_eq
      have hm1 := sectorMap_mapsTo_ball j₂' C.hR C.hρ
        (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hs_lt)
      have hm2 := sectorMap_mapsTo_ball j₂' C.hR C.hρ
        (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs_lt)
      have hsec_eq : sectorMap C.k j₂' ((-s : ℝ) : ℂ) = sectorMap C.k j₂' (s : ℂ) := by
        rw [← C.leftInvOn hm1, ← C.leftInvOn hm2, hγ_eq]
      rw [sectorMap_of_k_eq_zero hk0 j₂', sectorMap_of_k_eq_zero hk0 j₂'] at hsec_eq
      split_ifs at hsec_eq
      · have := congrArg Complex.re hsec_eq; simp at this; linarith
      · have := congrArg Complex.re hsec_eq; simp at this; linarith
    have hcase : j₁ = j₂ ∨ j₁ = j₂' := by
      have h1 : j₁.1 < 2 := by omega
      have h2 : j₂.1 < 2 := by omega
      have h3 : j₂'.1 < 2 := by omega
      have hne : j₂'.1 ≠ j₂.1 := fun h ↦ hj₂'_ne (Fin.ext h)
      by_cases h12 : j₁.1 = j₂.1
      · left; exact Fin.ext h12
      · right; exact Fin.ext (by omega)
    rcases hcase with rfl | rfl
    · left
      exact D.dartArc_eq_of_pole_unit ht₁0 ht₁1 ht₂0 ht₂1
        (hj₁_p.symm.trans hj₂_p) (hj₁_a.symm.trans hj₂_a)
    · right
      exact D.dartArc_eq_of_pole_unit ht₁0 ht₁1 ht₂'_0 ht₂'_1
        (hj₁_p.symm.trans hj₂'_p) (hj₁_a.symm.trans hj₂'_a)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [D.dartArc_rev d₂ ⟨(sub_pos.mpr ht₂1).le, by linarith⟩, sub_sub_cancel]

/-! ### 1. Universal Covering Projection `treeProj` -/

/-- The canonical projection from the universal cover tree `TreePt D.strebelMetricGraph v₀`
onto the critical graph `{x : OnePoint ℂ // x ∈ D.critGraph}`. -/
def treeProj (v₀ : D.strebelMetricGraph.V) :
    TreePt D.strebelMetricGraph v₀ → {x : OnePoint ℂ // x ∈ D.critGraph}
  | TreePt.vtx w => ⟨w.tgt.1, D.zeroSet_subset_critGraph w.tgt.2⟩
  | TreePt.edge _ d _ _ t _ _ => ⟨D.dartArc d t, D.dartArc_mem_critGraph d t⟩

/-- `D.treeProj v₀` on a vertex. -/
@[simp] theorem treeProj_vtx (v₀ : D.strebelMetricGraph.V)
    (w : ReducedWalk D.strebelMetricGraph v₀) :
    (D.treeProj v₀ (TreePt.vtx w)).1 = w.tgt.1 := rfl

/-- `D.treeProj v₀` on an interior edge point. -/
@[simp] theorem treeProj_edge (v₀ : D.strebelMetricGraph.V)
    (w : ReducedWalk D.strebelMetricGraph v₀) (d : StrebelDart D)
    (hsrc : D.dartSrc d = w.tgt)
    (hred : D.strebelMetricGraph.IsReduced (w.darts ++ [d]))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < D.dartLen d) :
    (D.treeProj v₀ (TreePt.edge w d hsrc hred t ht0 ht1)).1 = D.dartArc d t := rfl

/-- `D.treeProj v₀` is invariant under every deck transformation `TreePt.deckAct`. -/
theorem treeProj_deckAct (v₀ : D.strebelMetricGraph.V)
    (g : List (StrebelDart D)) (hg_w : D.strebelMetricGraph.IsWalkFrom v₀ g)
    (hg_c : D.strebelMetricGraph.walkTgt v₀ g = v₀)
    (x : TreePt D.strebelMetricGraph v₀) :
    D.treeProj v₀ (x.deckAct g hg_w hg_c) = D.treeProj v₀ x := by
  apply Subtype.ext
  cases x with
  | vtx w =>
    rw [TreePt.deckAct_vtx, treeProj_vtx, treeProj_vtx, ReducedWalk.tgt_deckVtx]
  | edge w d hsrc hred t ht0 ht1 =>
    rcases TreePt.deckAct_edge_cases g hg_w hg_c w d hsrc hred t ht0 ht1 with
      ⟨w', hs', hr', heq⟩ | ⟨w', hs', hr', h0', h1', heq⟩
    · rw [heq, treeProj_edge, treeProj_edge]
    · rw [heq, treeProj_edge, treeProj_edge]
      have ht_le : D.dartLen d - t ≤ D.dartLen d := by linarith
      rw [D.dartArc_rev d ⟨h0'.le, ht_le⟩, sub_sub_cancel]

/-! ### 2. Local Structure Around Vertices and Continuity of `treeProj` -/

private theorem rho_le_vdist_of_ne {v₀ : D.strebelMetricGraph.V}
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet) (C : CriticalChart D x₀)
    {w₀ w' : ReducedWalk D.strebelMetricGraph v₀} (hw₀ : w₀.tgt = ⟨x₀, hx₀⟩)
    (hne : w' ≠ w₀) :
    C.ρ ≤ ReducedWalk.vdist w₀ w' := by
  let G := D.strebelMetricGraph
  have hrev := G.isWalkFrom_revWalk w₀.walk
  have htgt : G.walkTgt v₀ w₀.darts = w₀.tgt := w₀.tgt_def.symm
  have hconcat : G.IsWalkFrom w₀.tgt (G.revWalk w₀.darts ++ w'.darts) :=
    G.isWalkFrom_append.mpr ⟨htgt ▸ hrev.1, by rw [← htgt, hrev.2]; exact w'.walk⟩
  have hred_w := (G.isWalkFrom_reduce hconcat).1
  have hne_red : G.reduce (G.revWalk w₀.darts ++ w'.darts) ≠ [] := by
    intro h0
    have hvd0 : ReducedWalk.vdist w₀ w' = 0 := by
      rw [ReducedWalk.vdist_def, h0, MetricGraph.walkLen_nil]
    exact hne ((ReducedWalk.vdist_eq_zero_iff w₀ w').mp hvd0).symm
  cases hr : G.reduce (G.revWalk w₀.darts ++ w'.darts) with
  | nil => exact absurd hr hne_red
  | cons d₁ ds₁ =>
    rw [hr, G.isWalkFrom_cons] at hred_w
    have hsrc : D.dartSrc d₁ = ⟨x₀, hx₀⟩ := hred_w.1.trans hw₀
    obtain ⟨j, hj, _⟩ := D.existsUnique_outDart hx₀ C hsrc
    have hlen_ge : C.ρ ≤ D.dartLen d₁ := hj ▸ D.rho_le_dartLen_outDart hx₀ C j
    rw [ReducedWalk.vdist_def, hr, MetricGraph.walkLen_cons]
    linarith [G.walkLen_nonneg ds₁]

private def zeroSheetMap (v₀ : D.strebelMetricGraph.V)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet) (C : CriticalChart D x₀)
    (w₀ : ReducedWalk D.strebelMetricGraph v₀) (hw₀ : w₀.tgt = ⟨x₀, hx₀⟩)
    (j : Fin (C.k + 2)) {t : ℝ} (ht0 : 0 < t) (htρ : t < C.ρ) :
    TreePt D.strebelMetricGraph v₀ := by
  classical
  let e := D.outDart hx₀ C j
  have hlen : C.ρ ≤ D.dartLen e := D.rho_le_dartLen_outDart hx₀ C j
  exact if ha : w₀.darts.getLast? ≠ Option.some (D.dartRev e) then
    TreePt.edge w₀ e (by change D.dartSrc e = w₀.tgt; rw [D.dartSrc_outDart, hw₀])
      ((D.strebelMetricGraph.isReduced_append_singleton_iff w₀.reduced).mpr ha)
      t ht0 (lt_of_lt_of_le htρ hlen)
  else
    have hlast : w₀.darts.getLast? = Option.some (D.dartRev e) := not_not.mp ha
    have hne_nil : w₀.darts ≠ [] := by intro h; rw [h] at hlast; simp at hlast
    have hdrop : w₀.darts.dropLast ++ [D.dartRev e] = w₀.darts := by
      have h1 := List.dropLast_append_getLast hne_nil
      have h2 : w₀.darts.getLast hne_nil = D.dartRev e :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne_nil).symm.trans hlast)
      rwa [h2] at h1
    let wPrev : ReducedWalk D.strebelMetricGraph v₀ :=
      ⟨w₀.darts.dropLast,
        (D.strebelMetricGraph.isWalkFrom_append.mp (hdrop.symm ▸ w₀.walk)).1,
        D.strebelMetricGraph.isReduced_append_left (hdrop.symm ▸ w₀.reduced)⟩
    have hsrc' : D.dartSrc (D.dartRev e) = wPrev.tgt := by
      have hw2 := (D.strebelMetricGraph.isWalkFrom_append.mp (hdrop.symm ▸ w₀.walk)).2
      rw [ReducedWalk.tgt_def]
      exact ((D.strebelMetricGraph.isWalkFrom_cons _ _ _).mp hw2).1
    TreePt.edge wPrev (D.dartRev e) hsrc' (hdrop.symm ▸ w₀.reduced)
      (D.dartLen e - t) (by linarith)
      (by change D.dartLen e - t < D.dartLen (D.dartRev e); rw [D.dartLen_rev]; linarith)

private theorem dist_zeroSheetMap_vtx (v₀ : D.strebelMetricGraph.V)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet) (C : CriticalChart D x₀)
    (w₀ : ReducedWalk D.strebelMetricGraph v₀) (hw₀ : w₀.tgt = ⟨x₀, hx₀⟩)
    (j : Fin (C.k + 2)) {t : ℝ} (ht0 : 0 < t) (htρ : t < C.ρ) :
    dist (D.zeroSheetMap v₀ hx₀ C w₀ hw₀ j ht0 htρ) (TreePt.vtx w₀) = t := by
  let e := D.outDart hx₀ C j
  simp only [zeroSheetMap]
  split_ifs with ha
  · exact TreePt.dist_edge_vtx_left _ _ _ _ ht0 _
  · have hlast : w₀.darts.getLast? = Option.some (D.dartRev e) := not_not.mp ha
    have hne_nil : w₀.darts ≠ [] := by intro h; rw [h] at hlast; simp at hlast
    have hdrop : w₀.darts.dropLast ++ [D.dartRev e] = w₀.darts := by
      have h1 := List.dropLast_append_getLast hne_nil
      have h2 : w₀.darts.getLast hne_nil = D.dartRev e :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne_nil).symm.trans hlast)
      rwa [h2] at h1
    generalize_proofs hp1 hp2 hp3 hp4 hp5 hp6
    have hsnoc : ReducedWalk.snoc ⟨w₀.darts.dropLast, hp1, hp2⟩ (D.dartRev e) hp3 hp4 = w₀ :=
      ReducedWalk.ext (by rw [ReducedWalk.snoc_darts]; exact hdrop)
    have hdist := TreePt.dist_edge_vtx_right ⟨w₀.darts.dropLast, hp1, hp2⟩ (D.dartRev e)
      hp3 hp4 hp5 hp6
    rw [hsnoc] at hdist
    rw [hdist]
    change D.dartLen (D.dartRev e) - (D.dartLen e - t) = t
    rw [D.dartLen_rev]; ring

private theorem dist_zeroSheetMap_same (v₀ : D.strebelMetricGraph.V)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet) (C : CriticalChart D x₀)
    (w₀ : ReducedWalk D.strebelMetricGraph v₀) (hw₀ : w₀.tgt = ⟨x₀, hx₀⟩)
    (j : Fin (C.k + 2)) {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁ρ : t₁ < C.ρ)
    (ht₂0 : 0 < t₂) (ht₂ρ : t₂ < C.ρ) :
    dist (D.zeroSheetMap v₀ hx₀ C w₀ hw₀ j ht₁0 ht₁ρ)
      (D.zeroSheetMap v₀ hx₀ C w₀ hw₀ j ht₂0 ht₂ρ) = |t₁ - t₂| := by
  let e := D.outDart hx₀ C j
  simp only [zeroSheetMap]
  split_ifs with ha
  · exact TreePt.dist_edge_same _ _ _ _ ht₁0 _ ht₂0 _
  · rw [TreePt.dist_edge_same]
    rw [show (D.dartLen e - t₁) - (D.dartLen e - t₂) = -(t₁ - t₂) by ring, abs_neg]

private theorem treeProj_zeroSheetMap (v₀ : D.strebelMetricGraph.V)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet) (C : CriticalChart D x₀)
    (w₀ : ReducedWalk D.strebelMetricGraph v₀) (hw₀ : w₀.tgt = ⟨x₀, hx₀⟩)
    (j : Fin (C.k + 2)) {t : ℝ} (ht0 : 0 < t) (htρ : t < C.ρ) :
    (D.treeProj v₀ (D.zeroSheetMap v₀ hx₀ C w₀ hw₀ j ht0 htρ)).1 =
      C.γ (C.ray j (((((C.k + 2 : ℕ) : ℝ) / 2) * t) ^ (2 / ((C.k + 2 : ℕ) : ℝ)))) := by
  let e := D.outDart hx₀ C j
  have hlen : C.ρ ≤ D.dartLen e := D.rho_le_dartLen_outDart hx₀ C j
  simp only [zeroSheetMap]
  split_ifs with ha
  · rw [treeProj_edge]
    exact D.dartArc_outDart_eq_ray hx₀ C j ht0 htρ
  · rw [treeProj_edge, D.dartArc_rev e ⟨by linarith, by linarith⟩, sub_sub_cancel]
    exact D.dartArc_outDart_eq_ray hx₀ C j ht0 htρ

private theorem mem_ball_vtx_classify (v₀ : D.strebelMetricGraph.V)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet) (C : CriticalChart D x₀)
    (w₀ : ReducedWalk D.strebelMetricGraph v₀) (hw₀ : w₀.tgt = ⟨x₀, hx₀⟩)
    {rCut : ℝ} (hrCut_le : rCut ≤ C.ρ)
    {x : TreePt D.strebelMetricGraph v₀} (hx : x ∈ Metric.ball (TreePt.vtx w₀) rCut) :
    x = TreePt.vtx w₀ ∨
      ∃ (j : Fin (C.k + 2)) (t : ℝ) (ht0 : 0 < t) (htρ : t < C.ρ),
        t < rCut ∧ x = D.zeroSheetMap v₀ hx₀ C w₀ hw₀ j ht0 htρ := by
  rw [Metric.mem_ball] at hx
  cases x with
  | vtx w' =>
    left
    by_contra hne
    have hw_ne : w' ≠ w₀ := fun h ↦ hne (congrArg TreePt.vtx h)
    have hge : C.ρ ≤ ReducedWalk.vdist w₀ w' := D.rho_le_vdist_of_ne hx₀ C hw₀ hw_ne
    have hd : dist (TreePt.vtx w') (TreePt.vtx w₀) = ReducedWalk.vdist w₀ w' := by
      rw [TreePt.dist_vtx_vtx, ReducedWalk.vdist_symm]
    linarith
  | edge w d hsrc hred t ht0 ht1 =>
    right
    have hd : dist (TreePt.edge w d hsrc hred t ht0 ht1) (TreePt.vtx w₀) =
        min (t + ReducedWalk.vdist w w₀)
          ((D.dartLen d - t) + ReducedWalk.vdist (w.snoc d hsrc hred) w₀) :=
      TreePt.dist_edge_vtx w d hsrc hred ht0 ht1 w₀
    rw [hd, min_lt_iff] at hx
    rcases hx with hL | hR
    · have hw_eq : w = w₀ := by
        by_contra hne
        have := D.rho_le_vdist_of_ne hx₀ C hw₀ hne
        rw [ReducedWalk.vdist_symm] at this
        linarith
      subst hw_eq
      have hsrc' : D.dartSrc d = ⟨x₀, hx₀⟩ := hsrc.trans hw₀
      obtain ⟨j, hj, _⟩ := D.existsUnique_outDart hx₀ C hsrc'
      have ht_lt : t < rCut := by rw [ReducedWalk.vdist_self, add_zero] at hL; exact hL
      have htρ : t < C.ρ := lt_of_lt_of_le ht_lt hrCut_le
      refine ⟨j, t, ht0, htρ, ht_lt, ?_⟩
      subst hj
      have ha : w.darts.getLast? ≠ Option.some (D.dartRev (D.outDart hx₀ C j)) :=
        (D.strebelMetricGraph.isReduced_append_singleton_iff w.reduced).mp hred
      simp only [zeroSheetMap, dite_eq_left ha]
    · have hsnoc_eq : w.snoc d hsrc hred = w₀ := by
        by_contra hne
        have := D.rho_le_vdist_of_ne hx₀ C hw₀ hne
        rw [ReducedWalk.vdist_symm] at this
        linarith [show 0 < D.dartLen d - t by linarith]
      have hsrc_rev : D.dartSrc (D.dartRev d) = ⟨x₀, hx₀⟩ := by
        rw [D.dartSrc_rev]
        have : (w.snoc d hsrc hred).tgt = D.dartTgt d := ReducedWalk.snoc_tgt w d hsrc hred
        rw [← this, hsnoc_eq, hw₀]
      obtain ⟨j, hj, _⟩ := D.existsUnique_outDart hx₀ C hsrc_rev
      let s : ℝ := D.dartLen d - t
      have hs0 : 0 < s := sub_pos.mpr ht1
      have hs_lt : s < rCut := by rw [hsnoc_eq, ReducedWalk.vdist_self, add_zero] at hR; exact hR
      have hsρ : s < C.ρ := lt_of_lt_of_le hs_lt hrCut_le
      refine ⟨j, s, hs0, hsρ, hs_lt, ?_⟩
      have hd_eq : d = D.dartRev (D.outDart hx₀ C j) := by rw [hj, D.dartRev_rev]
      have hw0_darts : w₀.darts = w.darts ++ [d] := by rw [← hsnoc_eq, ReducedWalk.snoc_darts]
      have hlast : w₀.darts.getLast? = Option.some d := by
        rw [hw0_darts, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      have ha : ¬ (w₀.darts.getLast? ≠ Option.some (D.dartRev (D.outDart hx₀ C j))) := by
        rw [not_not, hlast, hd_eq]
      simp only [zeroSheetMap, dite_eq_right ha]
      have hdrop_eq : w.darts = w₀.darts.dropLast := by
        rw [hw0_darts, List.dropLast_concat]
      have ht_eq : D.dartLen (D.outDart hx₀ C j) - s = t := by
        simp only [s, hd_eq, D.dartLen_rev]; ring
      generalize_proofs hp1 hp2 hp3 hp4 hp5 hp6
      have hw_eq' : w = ⟨w₀.darts.dropLast, hp1, hp2⟩ := ReducedWalk.ext hdrop_eq
      subst hw_eq'
      subst hd_eq
      simp only [ht_eq]

private theorem ray_radius_lt_R_aux {x₀ : OnePoint ℂ} (C : CriticalChart D x₀)
    {t : ℝ} (ht0 : 0 < t) (htρ : t < C.ρ) :
    (((((C.k + 2 : ℕ) : ℝ) / 2) * t) ^ (2 / ((C.k + 2 : ℕ) : ℝ))) < C.R := by
  have h1 : (((C.k + 2 : ℕ) : ℝ) / 2) * t < (((C.k + 2 : ℕ) : ℝ) / 2) * C.ρ :=
    mul_lt_mul_of_pos_left htρ (by positivity)
  have h2 : (((C.k + 2 : ℕ) : ℝ) / 2) * C.ρ = C.R ^ (((C.k + 2 : ℕ) : ℝ) / 2) := by
    rw [C.hρ]; field_simp
  rw [h2] at h1
  have hpow := Real.rpow_lt_rpow (by positivity) h1
    (by positivity : (0 : ℝ) < 2 / ((C.k + 2 : ℕ) : ℝ))
  have hcan : (C.R ^ (((C.k + 2 : ℕ) : ℝ) / 2)) ^ (2 / ((C.k + 2 : ℕ) : ℝ)) = C.R := by
    rw [← Real.rpow_mul C.hR.le]
    have : (((C.k + 2 : ℕ) : ℝ) / 2) * (2 / ((C.k + 2 : ℕ) : ℝ)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rwa [hcan] at hpow

/-- Continuity of the universal covering projection `D.treeProj v₀`. -/
theorem continuous_treeProj (v₀ : D.strebelMetricGraph.V) :
    Continuous (D.treeProj v₀) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | edge w d hsrc hred t ht0 ht1 =>
    let E : Set (TreePt D.strebelMetricGraph v₀) :=
      {y | ∃ s h0 h1, y = TreePt.edge w d hsrc hred s h0 h1}
    have hE_open : IsOpen E := TreePt.isOpen_openEdge w d hsrc hred
    have hxE : TreePt.edge w d hsrc hred t ht0 ht1 ∈ E := ⟨t, ht0, ht1, rfl⟩
    let f : TreePt D.strebelMetricGraph v₀ → {z : OnePoint ℂ // z ∈ D.critGraph} :=
      fun y ↦ ⟨D.dartArc d (dist y (TreePt.vtx w)), D.dartArc_mem_critGraph d _⟩
    have hf_cont : Continuous f :=
      ((D.continuous_dartArc d).comp (continuous_id.dist continuous_const)).subtype_mk _
    have hev : D.treeProj v₀ =ᶠ[𝓝 (TreePt.edge w d hsrc hred t ht0 ht1)] f := by
      refine Filter.eventually_of_mem (hE_open.mem_nhds hxE) ?_
      rintro y ⟨s, h0, h1, rfl⟩
      apply Subtype.ext
      simp only [f, treeProj_edge, TreePt.dist_edge_vtx_left]
    exact hf_cont.continuousAt.congr hev.symm
  | vtx w₀ =>
    let x₀ : OnePoint ℂ := w₀.tgt.1
    have hx₀ : x₀ ∈ D.zeroSet := w₀.tgt.2
    obtain ⟨C⟩ := D.exists_criticalChart (D.zeroSet_subset_critGraph hx₀)
    have hcont_val : ContinuousAt (fun y ↦ (D.treeProj v₀ y).1) (TreePt.vtx w₀) := by
      rw [continuousAt_def]
      intro W hW
      rw [Metric.mem_nhds_iff]
      have hγ_cont : ContinuousAt C.γ 0 :=
        (C.mdiff_γ.continuousOn).continuousAt (isOpen_ball.mem_nhds (mem_ball_self C.hR))
      have hpre : C.γ ⁻¹' W ∈ 𝓝 (0 : ℂ) := hγ_cont (by simpa [C.γ_zero] using hW)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
      let δ' : ℝ := min δ (C.R / 2)
      have hδ'_pos : 0 < δ' := lt_min hδ_pos (half_pos C.hR)
      let η : ℝ := min (C.ρ / 2) ((2 / ((C.k + 2 : ℕ) : ℝ)) * δ' ^ (((C.k + 2 : ℕ) : ℝ) / 2))
      have hη_pos : 0 < η := lt_min (half_pos C.hρ_pos) (by positivity)
      have hη_le : η ≤ C.ρ := le_trans (min_le_left _ _) (half_le_self C.hρ_pos.le)
      refine ⟨η, hη_pos, fun y hy ↦ ?_⟩
      rcases D.mem_ball_vtx_classify v₀ hx₀ C w₀ rfl hη_le hy with
        rfl | ⟨j, t, ht0, htρ, ht_lt, rfl⟩
      · rw [mem_preimage]; exact mem_of_mem_nhds hW
      · rw [mem_preimage, D.treeProj_zeroSheetMap v₀ hx₀ C w₀ rfl j ht0 htρ]
        apply hδ_sub
        rw [mem_ball_zero_iff, CriticalChart.ray_def, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_exp_I_mul_ofReal, mul_one, abs_of_pos (by positivity)]
        have ht_le_rhs : t < (2 / ((C.k + 2 : ℕ) : ℝ)) * δ' ^ (((C.k + 2 : ℕ) : ℝ) / 2) :=
          lt_of_lt_of_le ht_lt (min_le_right _ _)
        have hmul : (((C.k + 2 : ℕ) : ℝ) / 2) * t < δ' ^ (((C.k + 2 : ℕ) : ℝ) / 2) := by
          have h1 := mul_lt_mul_of_pos_left ht_le_rhs
            (by positivity : (0 : ℝ) < ((C.k + 2 : ℕ) : ℝ) / 2)
          have hcan : (((C.k + 2 : ℕ) : ℝ) / 2) * ((2 / ((C.k + 2 : ℕ) : ℝ)) *
              δ' ^ (((C.k + 2 : ℕ) : ℝ) / 2)) = δ' ^ (((C.k + 2 : ℕ) : ℝ) / 2) := by
            field_simp
          rwa [hcan] at h1
        have hpow := Real.rpow_lt_rpow (by positivity) hmul
          (by positivity : (0 : ℝ) < 2 / ((C.k + 2 : ℕ) : ℝ))
        have hcan2 : (δ' ^ (((C.k + 2 : ℕ) : ℝ) / 2)) ^ (2 / ((C.k + 2 : ℕ) : ℝ)) = δ' := by
          rw [← Real.rpow_mul hδ'_pos.le]
          have : (((C.k + 2 : ℕ) : ℝ) / 2) * (2 / ((C.k + 2 : ℕ) : ℝ)) = 1 := by field_simp
          rw [this, Real.rpow_one]
        rw [hcan2] at hpow
        exact lt_of_lt_of_le hpow (min_le_left _ _)
    exact tendsto_subtype_rng.mpr hcont_val

/-! ### 3. Evenly Covered Property of `treeProj` -/

private theorem regular_chart_pole_unit_ne {y₀ : OnePoint ℂ} (C : CriticalChart D y₀)
    (hk0 : C.k = 0) {s₀ : ℝ} (hs₀ : |s₀| < C.R) :
    let j0 : Fin (C.k + 2) := ⟨0, by omega⟩
    let j1 : Fin (C.k + 2) := ⟨1, by omega⟩
    let u0 := Complex.exp (Complex.I * (C.angle j0 : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi / L (C.pole j0).1 * s₀ : ℝ) : ℂ))
    let u1 := Complex.exp (Complex.I * (C.angle j1 : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi / L (C.pole j1).1 * (-s₀) : ℝ) : ℂ))
    (C.pole j0, u0) ≠ (C.pole j1, u1) := by
  intro j0 j1 u0 u1 heq
  have hp_eq : C.pole j0 = C.pole j1 := congrArg Prod.fst heq
  have hu_eq : u0 = u1 := congrArg Prod.snd heq
  have hρR : C.ρ = C.R := by rw [C.hρ, hk0]; norm_num
  let η : ℝ := (C.R - |s₀|) / 2
  have hη_pos : 0 < η := half_pos (sub_pos.mpr hs₀)
  let w0 : ℂ := (s₀ : ℂ) + (η : ℂ) * Complex.I
  let w1 : ℂ := (-s₀ : ℂ) + (η : ℂ) * Complex.I
  have hw0_ball : w0 ∈ ball (0 : ℂ) C.ρ := by
    rw [hρR, mem_ball_zero_iff]
    calc ‖w0‖ ≤ ‖(s₀ : ℂ)‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |s₀| + η := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos hη_pos]
      _ < C.R := by dsimp only [η]; linarith
  have hw1_ball : w1 ∈ ball (0 : ℂ) C.ρ := by
    rw [hρR, mem_ball_zero_iff]
    calc ‖w1‖ ≤ ‖((-s₀ : ℝ) : ℂ)‖ + ‖(η : ℂ) * Complex.I‖ := by
          simpa [w1] using norm_add_le ((-s₀ : ℝ) : ℂ) ((η : ℂ) * Complex.I)
      _ = |s₀| + η := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos hη_pos]
      _ < C.R := by dsimp only [η]; linarith
  have hw0_im : 0 < w0.im := by simp [w0, hη_pos]
  have hw1_im : 0 < w1.im := by simp [w1, hη_pos]
  have hf0 := C.sector_formula j0 w0 hw0_ball hw0_im
  have hf1 := C.sector_formula j1 w1 hw1_ball hw1_im
  have hsec0 : sectorMap C.k j0 w0 = w0 := by
    rw [sectorMap_of_k_eq_zero hk0 j0]; simp [j0]
  have hsec1 : sectorMap C.k j1 w1 = -w1 := by
    rw [sectorMap_of_k_eq_zero hk0 j1]; simp [j1]
  rw [hsec0] at hf0
  rw [hsec1] at hf1
  have hsplit : ∀ (j : Fin (C.k + 2)) (s : ℝ),
      Complex.exp (Complex.I * (C.angle j : ℂ) +
        Complex.I * ((2 * Real.pi / L (C.pole j).1 : ℝ) : ℂ) *
          ((s : ℂ) + (η : ℂ) * Complex.I)) =
      (Complex.exp (Complex.I * (C.angle j : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / L (C.pole j).1 * s : ℝ) : ℂ))) *
        Complex.exp (-(2 * Real.pi / L (C.pole j).1 * η : ℝ)) := fun j s ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hψ0 : D.ψ (C.pole j0) (C.γ w0) =
      u0 * Complex.exp (-(2 * Real.pi / L (C.pole j0).1 * η : ℝ)) := by
    rw [hf0.2]; exact hsplit j0 s₀
  have hψ1 : D.ψ (C.pole j1) (C.γ (-w1)) =
      u1 * Complex.exp (-(2 * Real.pi / L (C.pole j1).1 * η : ℝ)) := by
    rw [hf1.2]
    have h1 := hsplit j1 (-s₀)
    simpa [w1, u1] using h1
  have hψ_eq : D.ψ (C.pole j0) (C.γ w0) = D.ψ (C.pole j0) (C.γ (-w1)) := by
    rw [hψ0, show D.ψ (C.pole j0) (C.γ (-w1)) = D.ψ (C.pole j1) (C.γ (-w1)) by rw [hp_eq],
      hψ1, hp_eq, hu_eq]
  have hγ_eq : C.γ w0 = C.γ (-w1) := by
    have h1 := D.rightInvOn (C.pole j0) hf0.1
    have h2 := D.rightInvOn (C.pole j0) (hp_eq ▸ hf1.1)
    rw [← h1, ← h2, hψ_eq]
  have hw0_R : w0 ∈ ball (0 : ℂ) C.R := hρR ▸ hw0_ball
  have hmw1_R : -w1 ∈ ball (0 : ℂ) C.R := by
    rw [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff, ← hρR]
    exact hw1_ball
  have hw_eq : w0 = -w1 := by
    rw [← C.leftInvOn hw0_R, ← C.leftInvOn hmw1_R, hγ_eq]
  have him := congrArg Complex.im hw_eq
  simp [w0, w1] at him
  linarith

private theorem regular_sheet_exists (v₀ : D.strebelMetricGraph.V)
    {y₀ : {z : OnePoint ℂ // z ∈ D.critGraph}} (hreg : y₀.1 ∉ D.zeroSet) :
    ∃ U : Set {z : OnePoint ℂ // z ∈ D.critGraph}, IsOpen U ∧ y₀ ∈ U ∧
      ∀ x : TreePt D.strebelMetricGraph v₀, D.treeProj v₀ x ∈ U →
        ∃ (S : Set (TreePt D.strebelMetricGraph v₀))
          (σ : {z : OnePoint ℂ // z ∈ D.critGraph} → TreePt D.strebelMetricGraph v₀),
          IsOpen S ∧ x ∈ S ∧ ContinuousOn σ U ∧ MapsTo σ U S ∧
          (∀ y ∈ U, D.treeProj v₀ (σ y) = y) ∧ (∀ x' ∈ S, σ (D.treeProj v₀ x') = x') := by
  obtain ⟨C⟩ := D.exists_criticalChart y₀.2
  have hk0 : C.k = 0 := by
    by_contra hne
    have hz : y₀.1 ∈ D.zeroSet := by
      rw [← C.γ_zero]
      exact (C.mem_zeroSet_iff (mem_ball_self C.hR)).mpr ⟨Nat.pos_of_ne_zero hne, rfl⟩
    exact hreg hz
  have hρR : C.ρ = C.R := by rw [C.hρ, hk0]; norm_num
  have hV_no_zero : ∀ z ∈ C.V, z ∉ D.zeroSet := fun z hz hzero ↦ by
    have hζ := C.mapsTo_inv hz
    rw [← C.rightInvOn hz] at hzero
    have := ((C.mem_zeroSet_iff hζ).mp hzero).1
    omega
  let U : Set {z : OnePoint ℂ // z ∈ D.critGraph} := {y | y.1 ∈ C.V}
  have hU_open : IsOpen U := C.isOpen_V.preimage continuous_subtype_val
  have hy₀U : y₀ ∈ U := C.mem_V
  have hU_real : ∀ y ∈ U, (C.ζInv y.1).im = 0 ∧ |(C.ζInv y.1).re| < C.R := fun y hy ↦ by
    have hζ : C.ζInv y.1 ∈ ball (0 : ℂ) C.R := C.mapsTo_inv hy
    have hcrit : C.γ (C.ζInv y.1) ∈ D.critGraph := by rw [C.rightInvOn hy]; exact y.2
    obtain ⟨j, r, hr0, hrR, hray⟩ := (C.mem_critGraph_iff y₀.2 hζ).mp hcrit
    rw [C.ray_of_k_eq_zero hk0 j r] at hray
    split_ifs at hray
    · rw [hray]; simp [abs_of_nonneg hr0, hrR]
    · rw [hray]; simp [abs_of_nonneg hr0, hrR]
  refine ⟨U, hU_open, hy₀U, fun x hxU ↦ ?_⟩
  cases x with
  | vtx w => exact absurd w.tgt.2 (hV_no_zero w.tgt.1 hxU)
  | edge w d hsrc hred t₀ ht₀0 ht₀1 =>
    have hmem₀ : D.dartArc d t₀ ∈ C.V := hxU
    have hreal₀ := hU_real _ hxU
    rw [treeProj_edge] at hreal₀
    let s₀ : ℝ := (C.ζInv (D.dartArc d t₀)).re
    have hζ₀_re : (s₀ : ℂ) = C.ζInv (D.dartArc d t₀) := by
      apply Complex.ext
      · rfl
      · simp [hreal₀.1]
    have hs₀_lt : |s₀| < C.R := hreal₀.2
    have hγs₀ : C.γ (s₀ : ℂ) = D.dartArc d t₀ := by
      rw [hζ₀_re, C.rightInvOn hmem₀]
    let j0 : Fin (C.k + 2) := ⟨0, by omega⟩
    let j1 : Fin (C.k + 2) := ⟨1, by omega⟩
    let u0 : ℂ := Complex.exp (Complex.I * (C.angle j0 : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi / L (C.pole j0).1 * s₀ : ℝ) : ℂ))
    let u1 : ℂ := Complex.exp (Complex.I * (C.angle j1 : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi / L (C.pole j1).1 * (-s₀) : ℝ) : ℂ))
    have hu0_norm : ‖u0‖ = 1 := by
      rw [norm_mul, norm_exp_I_mul_ofReal, norm_exp_I_mul_ofReal, mul_one]
    have hu1_norm : ‖u1‖ = 1 := by
      rw [norm_mul, norm_exp_I_mul_ofReal, norm_exp_I_mul_ofReal, mul_one]
    have h0_eq : D.extφ (C.pole j0) u0 = D.dartArc d t₀ := by
      have h := D.extφ_criticalChart_real_interval C j0 (s := s₀) (by rwa [hρR])
      rw [sectorMap_of_k_eq_zero hk0 j0] at h
      simpa [j0, u0, hγs₀] using h
    have h1_eq : D.extφ (C.pole j1) u1 = D.dartArc d t₀ := by
      have h := D.extφ_criticalChart_real_interval C j1 (s := -s₀) (by rwa [abs_neg, hρR])
      rw [sectorMap_of_k_eq_zero hk0 j1] at h
      simpa [j1, u1, hγs₀] using h
    obtain ⟨C₁⟩ := D.exists_criticalChart (D.dartArc_mem_critGraph d t₀)
    have hk₁0 : C₁.k = 0 := by
      by_contra hne
      have hz : D.dartArc d t₀ ∈ D.zeroSet := by
        rw [← C₁.γ_zero]
        exact (C₁.mem_zeroSet_iff (mem_ball_self C₁.hR)).mpr ⟨Nat.pos_of_ne_zero hne, rfl⟩
      exact D.dartArc_notMem_zeroSet d ht₀0 ht₀1 hz
    let ud : ℂ := d.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L d.1.1 * t₀ : ℝ) : ℂ))
    have hud_norm : ‖ud‖ = 1 := by rw [norm_mul, d.2.2.1, one_mul, norm_exp_I_mul_ofReal]
    obtain ⟨id, _, hid_p, hid_a, _, _, _⟩ := D.extφ_criticalChart_circle d.1 hud_norm C₁
    obtain ⟨i0, _, hi0_p, hi0_a, _, _, _⟩ := D.extφ_criticalChart_circle_eq hu0_norm C₁ h0_eq
    obtain ⟨i1, _, hi1_p, hi1_a, _, _, _⟩ := D.extφ_criticalChart_circle_eq hu1_norm C₁ h1_eq
    have hi0_ne : i0 ≠ i1 := by
      intro h; subst h
      exact D.regular_chart_pole_unit_ne C hk0 hs₀_lt
        (Prod.ext (hi0_p.symm.trans hi1_p) (hi0_a.symm.trans hi1_a))
    have hmatch : (d.1 = C.pole j0 ∧ ud = u0) ∨ (d.1 = C.pole j1 ∧ ud = u1) := by
      have h1 : id.1 < 2 := by omega
      have h2 : i0.1 < 2 := by omega
      have h3 : i1.1 < 2 := by omega
      have hne : i0.1 ≠ i1.1 := fun h ↦ hi0_ne (Fin.ext h)
      by_cases hdi : id.1 = i0.1
      · have : id = i0 := Fin.ext hdi
        subst this
        exact Or.inl ⟨hid_p.symm.trans hi0_p, hid_a.symm.trans hi0_a⟩
      · have : id = i1 := Fin.ext (by omega)
        subst this
        exact Or.inr ⟨hid_p.symm.trans hi1_p, hid_a.symm.trans hi1_a⟩
    have hdir : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ s : ℝ, |s| < C.R → D.dartArc d (t₀ + ε * (s - s₀)) = C.γ (s : ℂ) := by
      rcases hmatch with ⟨hp, hu⟩ | ⟨hp, hu⟩
      · refine ⟨1, Or.inl rfl, fun s hs ↦ ?_⟩
        have h := D.extφ_criticalChart_real_interval C j0 (s := s) (by rwa [hρR])
        rw [sectorMap_of_k_eq_zero hk0 j0] at h
        simp only [j0, ↓reduceIte] at h
        rw [← h]
        have hL_eq : L d.1.1 = L (C.pole j0).1 := by rw [hp]
        have harg : d.2.1 * Complex.exp (Complex.I *
            ((2 * Real.pi / L d.1.1 * (t₀ + 1 * (s - s₀)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (C.angle j0 : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi / L (C.pole j0).1 * s : ℝ) : ℂ)) := by
          have h1 : d.2.1 * Complex.exp (Complex.I *
              ((2 * Real.pi / L d.1.1 * (t₀ + 1 * (s - s₀)) : ℝ) : ℂ)) =
            ud * Complex.exp (Complex.I *
              ((2 * Real.pi / L (C.pole j0).1 * (s - s₀) : ℝ) : ℂ)) := by
            simp only [ud, hL_eq, mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [h1, hu]
          dsimp only [u0]
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        change D.extφ d.1 _ = _
        rw [harg, hp]
      · refine ⟨-1, Or.inr rfl, fun s hs ↦ ?_⟩
        have h := D.extφ_criticalChart_real_interval C j1 (s := -s) (by rwa [abs_neg, hρR])
        rw [sectorMap_of_k_eq_zero hk0 j1] at h
        simp only [j1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
          Complex.ofReal_neg, neg_neg] at h
        rw [← h]
        have hL_eq : L d.1.1 = L (C.pole j1).1 := by rw [hp]
        have harg : d.2.1 * Complex.exp (Complex.I *
            ((2 * Real.pi / L d.1.1 * (t₀ + -1 * (s - s₀)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (C.angle j1 : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi / L (C.pole j1).1 * (-s) : ℝ) : ℂ)) := by
          have h1 : d.2.1 * Complex.exp (Complex.I *
              ((2 * Real.pi / L d.1.1 * (t₀ + -1 * (s - s₀)) : ℝ) : ℂ)) =
            ud * Complex.exp (Complex.I *
              ((2 * Real.pi / L (C.pole j1).1 * (-(s - s₀)) : ℝ) : ℂ)) := by
            simp only [ud, hL_eq, mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [h1, hu]
          dsimp only [u1]
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        change D.extφ d.1 _ = _
        rw [harg, hp]
    obtain ⟨ε, hε, hparam⟩ := hdir
    have hbounds : ∀ s : ℝ, |s| < C.R →
        0 < t₀ + ε * (s - s₀) ∧ t₀ + ε * (s - s₀) < D.dartLen d := by
      intro s hs
      have hno0 : ∀ s' : ℝ, |s'| < C.R → t₀ + ε * (s' - s₀) ≠ 0 := fun s' hs' h0 ↦ by
        have hz : C.γ (s' : ℂ) ∈ D.zeroSet := by
          rw [← hparam s' hs', h0, D.dartArc_zero]; exact (D.dartSrc d).2
        exact hV_no_zero _ (C.mapsTo_γ (by simpa [mem_ball_zero_iff] using hs')) hz
      have hnoL : ∀ s' : ℝ, |s'| < C.R → t₀ + ε * (s' - s₀) ≠ D.dartLen d :=
        fun s' hs' hL ↦ by
          have hz : C.γ (s' : ℂ) ∈ D.zeroSet := by
            rw [← hparam s' hs', hL, D.dartArc_len]; exact (D.dartTgt d).2
          exact hV_no_zero _ (C.mapsTo_γ (by simpa [mem_ball_zero_iff] using hs')) hz
      have habs_s := abs_lt.mp hs
      have habs_s₀ := abs_lt.mp hs₀_lt
      constructor
      · by_contra hle; push Not at hle
        let s' : ℝ := s₀ - ε * t₀
        have hs'_eq : t₀ + ε * (s' - s₀) = 0 := by
          rcases hε with rfl | rfl <;> dsimp only [s'] <;> ring
        have hs'_abs : |s'| < C.R := by
          rw [abs_lt]
          rcases hε with rfl | rfl <;> dsimp only [s'] at hle ⊢ <;> constructor <;> linarith
        exact hno0 s' hs'_abs hs'_eq
      · by_contra hge; push Not at hge
        let s' : ℝ := s₀ + ε * (D.dartLen d - t₀)
        have hs'_eq : t₀ + ε * (s' - s₀) = D.dartLen d := by
          rcases hε with rfl | rfl <;> dsimp only [s'] <;> ring
        have hs'_abs : |s'| < C.R := by
          rw [abs_lt]
          rcases hε with rfl | rfl <;> dsimp only [s'] at hge ⊢ <;> constructor <;> linarith
        exact hnoL s' hs'_abs hs'_eq
    let aLo : ℝ := min (t₀ + ε * (-C.R - s₀)) (t₀ + ε * (C.R - s₀))
    let aHi : ℝ := max (t₀ + ε * (-C.R - s₀)) (t₀ + ε * (C.R - s₀))
    have ht_in : ∀ s : ℝ, |s| < C.R →
        aLo < t₀ + ε * (s - s₀) ∧ t₀ + ε * (s - s₀) < aHi := by
      intro s hs
      have habs := abs_lt.mp hs
      rcases hε with rfl | rfl
      · simp only [aLo, aHi, one_mul,
          min_eq_left (by linarith [C.hR] : t₀ + (-C.R - s₀) ≤ t₀ + (C.R - s₀)),
          max_eq_right (by linarith [C.hR] : t₀ + (-C.R - s₀) ≤ t₀ + (C.R - s₀))]
        constructor <;> linarith
      · simp only [aLo, aHi, neg_one_mul,
          min_eq_right (by linarith [C.hR] : t₀ + -(C.R - s₀) ≤ t₀ + -(-C.R - s₀)),
          max_eq_left (by linarith [C.hR] : t₀ + -(C.R - s₀) ≤ t₀ + -(-C.R - s₀))]
        constructor <;> linarith
    have hs_of_t : ∀ t : ℝ, aLo < t → t < aHi →
        |s₀ + ε * (t - t₀)| < C.R ∧ t₀ + ε * ((s₀ + ε * (t - t₀)) - s₀) = t := by
      intro t h1 h2
      rcases hε with rfl | rfl
      · simp only [aLo, aHi, one_mul,
          min_eq_left (by linarith [C.hR] : t₀ + (-C.R - s₀) ≤ t₀ + (C.R - s₀)),
          max_eq_right (by linarith [C.hR] : t₀ + (-C.R - s₀) ≤ t₀ + (C.R - s₀))] at h1 h2
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by ring⟩
      · simp only [aLo, aHi, neg_one_mul,
          min_eq_right (by linarith [C.hR] : t₀ + -(C.R - s₀) ≤ t₀ + -(-C.R - s₀)),
          max_eq_left (by linarith [C.hR] : t₀ + -(C.R - s₀) ≤ t₀ + -(-C.R - s₀))] at h1 h2
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by ring⟩
    let S : Set (TreePt D.strebelMetricGraph v₀) :=
      {x' | ∃ t ht0 ht1, x' = TreePt.edge w d hsrc hred t ht0 ht1 ∧ aLo < t ∧ t < aHi}
    have hS_open : IsOpen S := by
      rw [Metric.isOpen_iff]
      rintro x' ⟨t, ht0, ht1, rfl, hlo, hhi⟩
      let E : Set (TreePt D.strebelMetricGraph v₀) :=
        {y | ∃ s h0 h1, y = TreePt.edge w d hsrc hred s h0 h1}
      obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
        Metric.isOpen_iff.mp (TreePt.isOpen_openEdge w d hsrc hred) _ ⟨t, ht0, ht1, rfl⟩
      let r : ℝ := min r₁ (min (t - aLo) (aHi - t))
      refine ⟨r, lt_min hr₁ (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)), fun z hz ↦ ?_⟩
      have hzE : z ∈ E := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
      rcases hzE with ⟨s, h0, h1, rfl⟩
      rw [Metric.mem_ball, TreePt.dist_edge_same] at hz
      have hdist := abs_lt.mp (lt_of_lt_of_le hz (min_le_right _ _))
      exact ⟨s, h0, h1, rfl, by linarith [min_le_left (t - aLo) (aHi - t)],
        by linarith [min_le_right (t - aLo) (aHi - t)]⟩
    have hxS : TreePt.edge w d hsrc hred t₀ ht₀0 ht₀1 ∈ S := by
      have h0 := ht_in s₀ hs₀_lt
      have hsub : t₀ + ε * (s₀ - s₀) = t₀ := by ring
      exact ⟨t₀, ht₀0, ht₀1, rfl, hsub ▸ h0.1, hsub ▸ h0.2⟩
    classical
    let σ : {z : OnePoint ℂ // z ∈ D.critGraph} → TreePt D.strebelMetricGraph v₀ :=
      fun y ↦
        if hy : y ∈ U then
          let s := (C.ζInv y.1).re
          let hs := (hU_real y hy).2
          TreePt.edge w d hsrc hred (t₀ + ε * (s - s₀)) (hbounds s hs).1 (hbounds s hs).2
        else TreePt.edge w d hsrc hred t₀ ht₀0 ht₀1
    have hσ_maps : MapsTo σ U S := fun y hy ↦ by
      simp only [σ, hy, ↓reduceDIte]
      have hs := (hU_real y hy).2
      exact ⟨_, _, _, rfl, (ht_in _ hs).1, (ht_in _ hs).2⟩
    have hσ_cont : ContinuousOn σ U := by
      intro y hy
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro η hη
      have hre_cont : ContinuousWithinAt (fun z : {z : OnePoint ℂ // z ∈ D.critGraph} ↦
          (C.ζInv z.1).re) U y :=
        Complex.continuous_re.continuousAt.comp_continuousWithinAt
          ((C.mdiff_inv.continuousOn y.1 hy).comp continuous_subtype_val.continuousWithinAt
            (fun _ h ↦ h))
      have hnhds : {z | dist (C.ζInv z.1).re (C.ζInv y.1).re < η} ∈ 𝓝[U] y :=
        hre_cont (Metric.ball_mem_nhds _ hη)
      filter_upwards [self_mem_nhdsWithin, hnhds] with z hz hdist
      simp only [σ, hy, hz, ↓reduceDIte]
      rw [TreePt.dist_edge_same]
      rw [Real.dist_eq] at hdist
      rcases hε with rfl | rfl
      · simpa [show (t₀ + 1 * ((C.ζInv z.1).re - s₀)) - (t₀ + 1 * ((C.ζInv y.1).re - s₀)) =
          (C.ζInv z.1).re - (C.ζInv y.1).re by ring] using hdist
      · simpa [show (t₀ + -1 * ((C.ζInv z.1).re - s₀)) - (t₀ + -1 * ((C.ζInv y.1).re - s₀)) =
          (C.ζInv y.1).re - (C.ζInv z.1).re by ring, abs_sub_comm] using hdist
    have hπσ : ∀ y ∈ U, D.treeProj v₀ (σ y) = y := fun y hy ↦ by
      apply Subtype.ext
      simp only [σ, hy, ↓reduceDIte, treeProj_edge]
      rw [hparam _ (hU_real y hy).2]
      have hζ_eq : (((C.ζInv y.1).re : ℝ) : ℂ) = C.ζInv y.1 := by
        apply Complex.ext
        · simp
        · simp [(hU_real y hy).1]
      rw [hζ_eq, C.rightInvOn hy]
    have hσπ : ∀ x' ∈ S, σ (D.treeProj v₀ x') = x' := by
      rintro x' ⟨t, ht0, ht1, rfl, hlo, hhi⟩
      obtain ⟨hs_lt, ht_rec⟩ := hs_of_t t hlo hhi
      let s := s₀ + ε * (t - t₀)
      have hproj_eq : D.dartArc d t = C.γ (s : ℂ) := by
        rw [← hparam s hs_lt, ht_rec]
      have hmemU : D.treeProj v₀ (TreePt.edge w d hsrc hred t ht0 ht1) ∈ U := by
        change D.dartArc d t ∈ C.V
        rw [hproj_eq]
        exact C.mapsTo_γ (by simpa [mem_ball_zero_iff] using hs_lt)
      have hζ_eq : C.ζInv (D.dartArc d t) = (s : ℂ) := by
        rw [hproj_eq, C.leftInvOn (by simpa [mem_ball_zero_iff] using hs_lt)]
      simp only [σ, hmemU, ↓reduceDIte, treeProj_edge, hζ_eq, Complex.ofReal_re]
      congr 1
    exact ⟨S, σ, hS_open, hxS, hσ_cont, hσ_maps, hπσ, hσπ⟩

private theorem zero_sheet_exists (v₀ : D.strebelMetricGraph.V)
    {y₀ : {z : OnePoint ℂ // z ∈ D.critGraph}} (hz₀ : y₀.1 ∈ D.zeroSet) :
    ∃ U : Set {z : OnePoint ℂ // z ∈ D.critGraph}, IsOpen U ∧ y₀ ∈ U ∧
      ∀ x : TreePt D.strebelMetricGraph v₀, D.treeProj v₀ x ∈ U →
        ∃ (S : Set (TreePt D.strebelMetricGraph v₀))
          (σ : {z : OnePoint ℂ // z ∈ D.critGraph} → TreePt D.strebelMetricGraph v₀),
          IsOpen S ∧ x ∈ S ∧ ContinuousOn σ U ∧ MapsTo σ U S ∧
          (∀ y ∈ U, D.treeProj v₀ (σ y) = y) ∧ (∀ x' ∈ S, σ (D.treeProj v₀ x') = x') := by
  let x₀ : OnePoint ℂ := y₀.1
  obtain ⟨C⟩ := D.exists_criticalChart y₀.2
  let rCut : ℝ := C.ρ / 2
  have hrCut_pos : 0 < rCut := half_pos C.hρ_pos
  have hrCut_lt : rCut < C.ρ := half_lt_self C.hρ_pos
  let RCut : ℝ := ((((C.k + 2 : ℕ) : ℝ) / 2) * rCut) ^ (2 / ((C.k + 2 : ℕ) : ℝ))
  have hRCut_pos : 0 < RCut := by positivity
  have hRCut_lt : RCut < C.R := D.ray_radius_lt_R_aux C hrCut_pos hrCut_lt
  let toT : ℝ → ℝ := fun r ↦ (2 / ((C.k + 2 : ℕ) : ℝ)) * r ^ (((C.k + 2 : ℕ) : ℝ) / 2)
  let toR : ℝ → ℝ := fun t ↦ ((((C.k + 2 : ℕ) : ℝ) / 2) * t) ^ (2 / ((C.k + 2 : ℕ) : ℝ))
  have htoR_toT : ∀ r : ℝ, 0 ≤ r → toR (toT r) = r := fun r hr ↦ by
    simp only [toR, toT]
    have hmul : (((C.k + 2 : ℕ) : ℝ) / 2) *
        ((2 / ((C.k + 2 : ℕ) : ℝ)) * r ^ (((C.k + 2 : ℕ) : ℝ) / 2)) =
        r ^ (((C.k + 2 : ℕ) : ℝ) / 2) := by field_simp
    rw [hmul, ← Real.rpow_mul hr]
    have hexp : (((C.k + 2 : ℕ) : ℝ) / 2) * (2 / ((C.k + 2 : ℕ) : ℝ)) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  have htoT_toR : ∀ t : ℝ, 0 ≤ t → toT (toR t) = t := fun t ht ↦ by
    simp only [toT, toR]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : (2 / ((C.k + 2 : ℕ) : ℝ)) * (((C.k + 2 : ℕ) : ℝ) / 2) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
    field_simp
  have htoT_lt : ∀ r : ℝ, 0 < r → r < RCut → toT r < rCut := fun r hr0 hrR ↦ by
    have hpow := Real.rpow_lt_rpow hr0.le hrR (by positivity : (0 : ℝ) < ((C.k + 2 : ℕ) : ℝ) / 2)
    have h1 : toT r < toT RCut := mul_lt_mul_of_pos_left hpow (by positivity)
    rwa [show toT RCut = rCut from htoT_toR rCut hrCut_pos.le] at h1
  let U : Set {z : OnePoint ℂ // z ∈ D.critGraph} :=
    {y | y.1 ∈ C.V ∧ ‖C.ζInv y.1‖ < RCut}
  have hU_open : IsOpen U := by
    let U' : Set (OnePoint ℂ) := C.V ∩ C.ζInv ⁻¹' Metric.ball (0 : ℂ) RCut
    have hU'_open : IsOpen U' :=
      C.mdiff_inv.continuousOn.isOpen_inter_preimage C.isOpen_V isOpen_ball
    have hU_eq : U = Subtype.val ⁻¹' U' := by
      ext y; simp [U, U']
    rw [hU_eq]
    exact hU'_open.preimage continuous_subtype_val
  have hζ_x0 : C.ζInv x₀ = 0 := by
    have h := C.leftInvOn (mem_ball_self C.hR)
    rwa [C.γ_zero] at h
  have hy₀U : y₀ ∈ U := by
    refine ⟨C.mem_V, ?_⟩
    simpa [x₀, hζ_x0] using hRCut_pos
  have hU_ray : ∀ y ∈ U, y.1 ≠ x₀ →
      ∃ j : Fin (C.k + 2), 0 < ‖C.ζInv y.1‖ ∧ ‖C.ζInv y.1‖ < RCut ∧
        C.ζInv y.1 = C.ray j ‖C.ζInv y.1‖ := fun y hy hne ↦ by
    have hζ : C.ζInv y.1 ∈ ball (0 : ℂ) C.R := C.mapsTo_inv hy.1
    have hcrit : C.γ (C.ζInv y.1) ∈ D.critGraph := by rw [C.rightInvOn hy.1]; exact y.2
    obtain ⟨j, r, hr0, _, hray⟩ := (C.mem_critGraph_iff y₀.2 hζ).mp hcrit
    have hr_eq : ‖C.ζInv y.1‖ = r := by
      rw [hray, CriticalChart.ray_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr0, norm_exp_I_mul_ofReal, mul_one]
    have hr_pos : 0 < r := by
      rcases hr0.eq_or_lt with rfl | hpos
      · exfalso; apply hne
        rw [← C.rightInvOn hy.1, hray, CriticalChart.ray_zero, C.γ_zero]
      · exact hpos
    exact ⟨j, hr_eq.symm ▸ hr_pos, hy.2, hr_eq.symm ▸ hray⟩
  refine ⟨U, hU_open, hy₀U, fun x hxU ↦ ?_⟩
  -- Step 1: Locate the unique vertex `w₀` above `x₀` such that `x ∈ ball (vtx w₀) rCut`.
  have hw₀_ex : ∃ w₀ : ReducedWalk D.strebelMetricGraph v₀,
      w₀.tgt = ⟨x₀, hz₀⟩ ∧ x ∈ Metric.ball (TreePt.vtx w₀) rCut := by
    cases x with
    | vtx w =>
      have hmem : w.tgt.1 ∈ C.V := hxU.1
      have hζ := C.mapsTo_inv hmem
      have hw_zero : C.γ (C.ζInv w.tgt.1) ∈ D.zeroSet := by
        rw [C.rightInvOn hmem]; exact w.tgt.2
      have hζ0 : C.ζInv w.tgt.1 = 0 := ((C.mem_zeroSet_iff hζ).mp hw_zero).2
      have hw_eq : w.tgt = ⟨x₀, hz₀⟩ := by
        apply Subtype.ext
        rw [← C.rightInvOn hmem, hζ0, C.γ_zero]
      exact ⟨w, hw_eq, Metric.mem_ball_self hrCut_pos⟩
    | edge w d hsrc hred t ht0 ht1 =>
      have hmem : D.dartArc d t ∈ C.V := hxU.1
      have hne : D.dartArc d t ≠ x₀ := fun h ↦
        D.dartArc_notMem_zeroSet d ht0 ht1 (h.symm ▸ hz₀)
      obtain ⟨j, hr0, hrR, hray⟩ := hU_ray _ hxU hne
      rw [treeProj_edge] at hr0 hrR hray
      let tRay : ℝ := toT ‖C.ζInv (D.dartArc d t)‖
      have htRay_pos : 0 < tRay :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos hr0 _)
      have htRay_lt : tRay < rCut := htoT_lt _ hr0 hrR
      have htRay_ρ : tRay < C.ρ := lt_trans htRay_lt hrCut_lt
      have htRay_len : tRay < D.dartLen (D.outDart hz₀ C j) :=
        lt_of_lt_of_le htRay_ρ (D.rho_le_dartLen_outDart hz₀ C j)
      have harc_eq : D.dartArc d t = D.dartArc (D.outDart hz₀ C j) tRay := by
        rw [D.dartArc_outDart_eq_ray hz₀ C j htRay_pos htRay_ρ,
          show (((((C.k + 2 : ℕ) : ℝ) / 2) * tRay) ^ (2 / ((C.k + 2 : ℕ) : ℝ))) =
            ‖C.ζInv (D.dartArc d t)‖ from htoR_toT _ hr0.le,
          ← hray, C.rightInvOn hmem]
      rcases (D.dartArc_eq_dartArc_iff ht0 ht1 htRay_pos htRay_len).mp harc_eq with
        ⟨hd_eq, ht_eq⟩ | ⟨hd_eq, ht_eq⟩
      · refine ⟨w, ?_, ?_⟩
        · have : D.dartSrc d = w.tgt := hsrc
          rw [← this, hd_eq, D.dartSrc_outDart]
        · rw [Metric.mem_ball, TreePt.dist_edge_vtx_left, ht_eq]
          exact htRay_lt
      · refine ⟨w.snoc d hsrc hred, ?_, ?_⟩
        · rw [ReducedWalk.snoc_tgt, hd_eq]
          exact (D.dartTgt_rev _).trans (D.dartSrc_outDart hz₀ C j)
        · rw [Metric.mem_ball, TreePt.dist_edge_vtx_right]
          change D.dartLen d - t < rCut
          rw [hd_eq, ht_eq, D.dartLen_rev]
          linarith
  obtain ⟨w₀, hw₀, hx_ball⟩ := hw₀_ex
  let S : Set (TreePt D.strebelMetricGraph v₀) := Metric.ball (TreePt.vtx w₀) rCut
  have htoT_pos : ∀ r : ℝ, 0 < r → 0 < toT r := fun r hr ↦
    mul_pos (by positivity) (Real.rpow_pos_of_pos hr _)
  have htoT_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ toT r := fun r hr ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg hr _)
  classical
  let σ : {z : OnePoint ℂ // z ∈ D.critGraph} → TreePt D.strebelMetricGraph v₀ := fun y ↦
    if hy : y ∈ U then
      if hne : y.1 ≠ x₀ then
        let j := (hU_ray y hy hne).choose
        have hr0 : 0 < ‖C.ζInv y.1‖ := (hU_ray y hy hne).choose_spec.1
        have hrR : ‖C.ζInv y.1‖ < RCut := (hU_ray y hy hne).choose_spec.2.1
        D.zeroSheetMap v₀ hz₀ C w₀ hw₀ j (htoT_pos _ hr0)
          (lt_trans (htoT_lt _ hr0 hrR) hrCut_lt)
      else TreePt.vtx w₀
    else TreePt.vtx w₀
  have hσ_spec : ∀ (y : {z : OnePoint ℂ // z ∈ D.critGraph}) (hy : y ∈ U)
      (j : Fin (C.k + 2)) (r : ℝ) (hr0 : 0 < r) (hrR : r < RCut),
      C.ζInv y.1 = C.ray j r →
      σ y = D.zeroSheetMap v₀ hz₀ C w₀ hw₀ j (htoT_pos r hr0)
        (lt_trans (htoT_lt r hr0 hrR) hrCut_lt) := by
    intro y hy j r hr0 hrR hray
    have hne : y.1 ≠ x₀ := by
      intro heq
      have h0 : C.ζInv y.1 = 0 := by rw [heq, hζ_x0]
      have hnorm := congrArg norm (h0.symm.trans hray)
      simp only [norm_zero, CriticalChart.ray_def, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr0, norm_exp_I_mul_ofReal, mul_one] at hnorm
      linarith
    simp only [σ, dite_eq_left hy, dite_eq_left hne]
    have hspec := (hU_ray y hy hne).choose_spec
    have hj_eq : (hU_ray y hy hne).choose = j ∧ ‖C.ζInv y.1‖ = r :=
      (C.ray_eq_iff hspec.1 hr0).mp (hspec.2.2.symm.trans hray)
    rcases hj_eq with ⟨hj_eq, hr_eq⟩
    generalize_proofs hp1 hp2
    have heq1 : (hU_ray y hy hne).choose = j := hj_eq
    have heq2 : toT ‖C.ζInv y.1‖ = toT r := congrArg toT hr_eq
    simp only [heq1, heq2]
  have hσ_x0 : σ y₀ = TreePt.vtx w₀ := by
    have hnot : ¬ (y₀.1 ≠ x₀) := not_not.mpr rfl
    simp only [σ, dite_eq_left hy₀U, dite_eq_right hnot]
  have hσ_maps : MapsTo σ U S := fun y hy ↦ by
    by_cases hne : y.1 ≠ x₀
    · obtain ⟨j, hr0, hrR, hray⟩ := hU_ray y hy hne
      rw [hσ_spec y hy j _ hr0 hrR hray]
      change dist _ (TreePt.vtx w₀) < rCut
      rw [D.dist_zeroSheetMap_vtx]
      exact htoT_lt _ hr0 hrR
    · simp only [σ, dite_eq_left hy, dite_eq_right hne]
      exact Metric.mem_ball_self hrCut_pos
  have hπσ : ∀ y ∈ U, D.treeProj v₀ (σ y) = y := fun y hy ↦ by
    apply Subtype.ext
    by_cases hne : y.1 ≠ x₀
    · obtain ⟨j, hr0, hrR, hray⟩ := hU_ray y hy hne
      rw [hσ_spec y hy j _ hr0 hrR hray, D.treeProj_zeroSheetMap]
      rw [show (((((C.k + 2 : ℕ) : ℝ) / 2) * toT ‖C.ζInv y.1‖) ^ (2 / ((C.k + 2 : ℕ) : ℝ))) =
          ‖C.ζInv y.1‖ from htoR_toT _ hr0.le, ← hray, C.rightInvOn hy.1]
    · simp only [σ, dite_eq_left hy, dite_eq_right hne, treeProj_vtx, hw₀]
      exact (not_not.mp hne).symm
  have hσπ : ∀ x' ∈ S, σ (D.treeProj v₀ x') = x' := fun x' hx' ↦ by
    rcases D.mem_ball_vtx_classify v₀ hz₀ C w₀ hw₀ hrCut_lt.le hx' with
      rfl | ⟨j, t, ht0, htρ, ht_lt, rfl⟩
    · have hproj : D.treeProj v₀ (TreePt.vtx w₀) = y₀ := by
        apply Subtype.ext; simp [hw₀, x₀]
      rw [hproj, hσ_x0]
    · let r : ℝ := toR t
      have hr0 : 0 < r := Real.rpow_pos_of_pos (by positivity) _
      have hrR : r < RCut := by
        have h1 : (((C.k + 2 : ℕ) : ℝ) / 2) * t < (((C.k + 2 : ℕ) : ℝ) / 2) * rCut :=
          mul_lt_mul_of_pos_left ht_lt (by positivity)
        exact Real.rpow_lt_rpow (by positivity) h1 (by positivity)
      have hproj_val : (D.treeProj v₀ (D.zeroSheetMap v₀ hz₀ C w₀ hw₀ j ht0 htρ)).1 =
          C.γ (C.ray j r) := D.treeProj_zeroSheetMap v₀ hz₀ C w₀ hw₀ j ht0 htρ
      have hball : C.ray j r ∈ ball (0 : ℂ) C.R := by
        rw [mem_ball_zero_iff, CriticalChart.ray_def, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr0, norm_exp_I_mul_ofReal, mul_one]
        exact lt_trans hrR hRCut_lt
      have hζ_eq : C.ζInv (D.treeProj v₀ (D.zeroSheetMap v₀ hz₀ C w₀ hw₀ j ht0 htρ)).1 =
          C.ray j r := by
        rw [hproj_val, C.leftInvOn hball]
      have hmemU : D.treeProj v₀ (D.zeroSheetMap v₀ hz₀ C w₀ hw₀ j ht0 htρ) ∈ U := by
        refine ⟨hproj_val ▸ C.mapsTo_γ hball, ?_⟩
        rw [hζ_eq, CriticalChart.ray_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr0, norm_exp_I_mul_ofReal, mul_one]
        exact hrR
      rw [hσ_spec _ hmemU j r hr0 hrR hζ_eq]
      have htr : toT r = t := htoT_toR t ht0.le
      simp only [htr]
  have hσ_cont : ContinuousOn σ U := by
    intro y hy
    have hζ_cont : ContinuousWithinAt (fun z : {z : OnePoint ℂ // z ∈ D.critGraph} ↦
        C.ζInv z.1) U y :=
      (C.mdiff_inv.continuousOn y.1 hy.1).comp continuous_subtype_val.continuousWithinAt
        (fun _ h ↦ h.1)
    have htoT_cont : ContinuousWithinAt (fun z : {z : OnePoint ℂ // z ∈ D.critGraph} ↦
        toT ‖C.ζInv z.1‖) U y := by
      have h1 : Continuous (fun w : ℂ ↦ toT ‖w‖) :=
        continuous_const.mul (continuous_norm.rpow_const (fun _ ↦ Or.inr (by positivity)))
      exact h1.continuousAt.comp_continuousWithinAt hζ_cont
    by_cases hne : y.1 ≠ x₀
    · obtain ⟨j, hr0, hrR, hray⟩ := hU_ray y hy hne
      -- Separate the `j`-th ray from all other rays `j' ≠ j` and from `0`.
      have hsep : ∃ δ > 0, ∀ (j' : Fin (C.k + 2)) (r' : ℝ), 0 ≤ r' →
          ‖C.ray j' r' - C.ray j ‖C.ζInv y.1‖‖ < δ → j' = j ∧ 0 < r' := by
        let otherRays : Set ℂ :=
          {0} ∪ ⋃ (j' : Fin (C.k + 2)) (_ : j' ≠ j), (fun r' : ℝ ↦ C.ray j' r') '' Ici 0
        have hclosed_ray : ∀ j' : Fin (C.k + 2),
            IsClosed ((fun r' : ℝ ↦ C.ray j' r') '' Ici (0 : ℝ)) := fun j' ↦ by
          let u : ℂ := Complex.exp
            (Complex.I * ((2 * Real.pi * (j'.1 : ℝ) / ((C.k + 2 : ℕ) : ℝ) : ℝ) : ℂ))
          have hu_norm : ‖u‖ = 1 := norm_exp_I_mul_ofReal _
          have hiso : Isometry (fun r' : ℝ ↦ C.ray j' r') := by
            intro a b
            rw [edist_dist, edist_dist, Complex.dist_eq, Real.dist_eq]
            congr 1
            have : C.ray j' a - C.ray j' b = ((a - b : ℝ) : ℂ) * u := by
              simp only [CriticalChart.ray_def, u]; push_cast; ring
            rw [this, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hiso.isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Ici
        have hclosed : IsClosed otherRays :=
          isClosed_singleton.union (isClosed_iUnion_of_finite fun j' ↦
            isClosed_iUnion_of_finite fun _ ↦ hclosed_ray j')
        have hnotMem : C.ray j ‖C.ζInv y.1‖ ∉ otherRays := by
          rintro (h0 | hU')
          · have hnorm := congrArg norm h0
            simp only [CriticalChart.ray_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hr0, norm_exp_I_mul_ofReal, mul_one, norm_zero] at hnorm
            linarith
          · simp only [mem_iUnion, mem_image, mem_Ici] at hU'
            rcases hU' with ⟨j', hne', r', hr'0, hr'eq⟩
            rcases hr'0.eq_or_lt with rfl | hr'pos
            · rw [CriticalChart.ray_zero] at hr'eq
              have hnorm := congrArg norm hr'eq.symm
              simp only [CriticalChart.ray_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hr0, norm_exp_I_mul_ofReal, mul_one, norm_zero] at hnorm
              linarith
            · exact hne' ((C.ray_eq_iff hr'pos hr0).mp hr'eq).1
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl _ hnotMem
        refine ⟨δ, hδ_pos, fun j' r' hr'0 hlt ↦ ?_⟩
        have hnot : C.ray j' r' ∉ otherRays :=
          hδ_ball (by simpa [mem_ball, Complex.dist_eq] using hlt)
        have hr'pos : 0 < r' := by
          rcases hr'0.eq_or_lt with rfl | hpos
          · exfalso; exact hnot (Or.inl (CriticalChart.ray_zero C j'))
          · exact hpos
        refine ⟨?_, hr'pos⟩
        by_contra hne'
        exact hnot (Or.inr (mem_iUnion.mpr ⟨j', mem_iUnion.mpr ⟨hne', ⟨r', hr'0, rfl⟩⟩⟩))
      obtain ⟨δ, hδ_pos, hsep⟩ := hsep
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have hnhds1 : {z | dist (C.ζInv z.1) (C.ζInv y.1) < δ} ∈ 𝓝[U] y :=
        hζ_cont (Metric.ball_mem_nhds _ hδ_pos)
      have hnhds2 : {z | dist (toT ‖C.ζInv z.1‖) (toT ‖C.ζInv y.1‖) < ε} ∈ 𝓝[U] y :=
        htoT_cont (Metric.ball_mem_nhds _ hε)
      filter_upwards [self_mem_nhdsWithin, hnhds1, hnhds2] with z hz hball1 hball2
      rw [Complex.dist_eq, hray] at hball1
      rw [Real.dist_eq] at hball2
      have hz_ne : z.1 ≠ x₀ := by
        intro h0
        have hζ0 : C.ζInv z.1 = 0 := by rw [h0, hζ_x0]
        rw [hζ0, ← CriticalChart.ray_zero C j] at hball1
        exact (hsep j 0 le_rfl hball1).2.ne' rfl
      obtain ⟨j', hr'0, hr'R, hray'⟩ := hU_ray z hz hz_ne
      rw [hray'] at hball1
      have hj'_eq : j' = j := (hsep j' _ hr'0.le hball1).1
      subst hj'_eq
      rw [hσ_spec z hz j' _ hr'0 hr'R hray', hσ_spec y hy j' _ hr0 hrR hray,
        D.dist_zeroSheetMap_same]
      exact hball2
    · have hy_eq : y = y₀ := Subtype.ext (not_not.mp hne)
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have h0 : toT ‖C.ζInv y.1‖ = 0 := by
        rw [hy_eq]
        change (2 / ((C.k + 2 : ℕ) : ℝ)) * ‖C.ζInv x₀‖ ^ (((C.k + 2 : ℕ) : ℝ) / 2) = 0
        rw [hζ_x0, norm_zero, Real.zero_rpow (by positivity), mul_zero]
      have hnhds : {z | dist (toT ‖C.ζInv z.1‖) (toT ‖C.ζInv y.1‖) < ε} ∈ 𝓝[U] y :=
        htoT_cont (Metric.ball_mem_nhds _ hε)
      filter_upwards [self_mem_nhdsWithin, hnhds] with z hz hball
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (htoT_nn _ (norm_nonneg _))] at hball
      rw [hy_eq, hσ_x0]
      by_cases hzne : z.1 ≠ x₀
      · obtain ⟨j, hr0, hrR, hray⟩ := hU_ray z hz hzne
        rw [hσ_spec z hz j _ hr0 hrR hray, D.dist_zeroSheetMap_vtx]
        exact hball
      · simp only [σ, dite_eq_left hz, dite_eq_right hzne, dist_self]
        exact hε
  exact ⟨S, σ, Metric.isOpen_ball, hx_ball, hσ_cont, hσ_maps, hπσ, hσπ⟩

/-- The projection `D.treeProj v₀ : TreePt D.strebelMetricGraph v₀ → {x // x ∈ D.critGraph}`
is evenly covered (a covering space map). -/
theorem isEvenlyCovered_treeProj (v₀ : D.strebelMetricGraph.V) :
    IsEvenlyCovered (D.treeProj v₀) := by
  refine ⟨D.continuous_treeProj v₀, fun y₀ ↦ ?_⟩
  by_cases hz₀ : y₀.1 ∈ D.zeroSet
  · exact D.zero_sheet_exists v₀ hz₀
  · exact D.regular_sheet_exists v₀ hz₀

end StrebelAtlas

end TauCeti.RiemannSurface
