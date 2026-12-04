/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Surface.LambdaStaircaseSurface
public import PaperLib.Topology.Surface.NoncompactClassification
import all PaperLib.Topology.Surface.NoncompactClassification
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.Circle.FreeLoop
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Connected.Ends.Basic
import TauCeti.Topology.Homotopy.Isotopy.Basic

/-!
# Loch Ness Monster Topology of the Infinite `λ`-Staircase Surface

This module establishes the topological classification of `InfiniteStaircaseRegular` and of every
Hooper `λ`-staircase realization `lambdaStaircaseSurface lam hlam` (`2 ≤ lam`) under standard
Lean axioms (`{propext, Classical.choice, Quot.sound}`):

1. **Monotone compact exhaustion and local compactness**: using the quotient-invariant distance to
   the removed vertex set, we construct compact subsets `staircaseCompactK m` with open collars
   `staircaseCompactK m ⊆ staircaseOpenU m ⊆ staircaseCompactK (m + 1)` covering
   `InfiniteStaircaseRegular`, yielding `WeaklyLocallyCompactSpace` and `SigmaCompactSpace`.
2. **Vertical core multicurve and infinite genus**: the pairwise disjoint embedded simple loops
   `verticalCoreLoop k` (`k : ℤ`) traversing steps `2k` and `2k + 1` are pairwise non-isotopic
   (distinguished by circle degree of the quotient projection `stepCircleProj k`), and their union
   has path-connected complement, giving `noncompactSurfaceGenus InfiniteStaircaseRegular = ⊤`.
3. **Unique non-planar end (`IsLochNessMonster`)**: every `(staircaseCompactK m)ᶜ` is nonempty and
   path-connected (with negative and positive steps linked through punctured vertex neighborhoods),
   yielding `Unique (TauCeti.EndComponents InfiniteStaircaseRegular)`; every end neighborhood
   contains a nonseparating loop `verticalCoreLoop (m + 2)`, giving
   `nonPlanarEnds InfiniteStaircaseRegular = Set.univ`.
4. **Transport to `lambdaStaircaseSurface lam hlam`**: transporting along
   `LambdaStaircaseCarrier.homeoRegular lam hlam` proves
   `TopologicalSpace.IsLochNessMonster (lambdaStaircaseSurface lam hlam).Carrier`.

## References

- W. P. Hooper, *The invariant measures of some infinite interval exchange maps*, *Geom. Topol.*
  **19** (2015), no. 4, 1895–2038, §2.2; DOI `10.2140/gt.2015.19.1895`.
- P. Hubert, W. P. Hooper, and B. Weiss, *Dynamics on the infinite staircase*, *Discrete Contin.
  Dyn. Syst.* **33** (2013), no. 9, 4341–4347; DOI `10.3934/dcds.2013.33.4341`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped unitInterval

namespace PaperLib.Dynamics

private abbrev Spt := ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1
private lemma spt_ext {p q : Spt} (h1 : p.1 = q.1) (hx : p.2.1.1 = q.2.1.1)
    (hy : p.2.2.1 = q.2.2.1) : p = q := Prod.ext h1 (Prod.ext (Subtype.ext hx) (Subtype.ext hy))
private lemma regPt_cont_fst : Continuous (fun p : StaircaseRegPt ↦ p.1.1) :=
  continuous_fst.comp continuous_subtype_val
private lemma regPt_cont_x : Continuous (fun p : StaircaseRegPt ↦ p.1.2.1.1) :=
  continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
private lemma regPt_cont_y : Continuous (fun p : StaircaseRegPt ↦ p.1.2.2.1) :=
  continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

private lemma mk_rel_reg {p q : StaircaseRegPt}
    (h : (p.1.1 = q.1.1 ∧ p.1.2.1.1 = 0 ∧ q.1.2.1.1 = 2 ∧ p.1.2.2 = q.1.2.2) ∨
      (p.1.2.2.1 = 1 ∧ q.1.2.2.1 = 0 ∧ p.1.2.1.1 ≤ 1 ∧ q.1.1 = p.1.1 + 1 ∧
        q.1.2.1.1 = p.1.2.1.1 + 1) ∨
      (p.1.2.2.1 = 1 ∧ q.1.2.2.1 = 0 ∧ 1 ≤ p.1.2.1.1 ∧ q.1.1 = p.1.1 - 1 ∧
        q.1.2.1.1 = p.1.2.1.1 - 1)) :
    staircaseRegMk p = staircaseRegMk q :=
  staircaseRegMk_eq_iff.mpr (Or.inr (Or.inl (generalizedStaircaseRel_iff.mpr h)))

/-! ### 1. Vertex Distance and Monotone Compact Exhaustion -/

/-- `L^∞` distance from `(n, x, y)` to the removed vertex set `{0, 1, 2} × {0, 1}` in step `n`. -/
private def vertDist (p : Spt) : ℝ :=
  max (min (min |p.2.1.1| |p.2.1.1 - 1|) |p.2.1.1 - 2|) (min |p.2.2.1| |p.2.2.1 - 1|)

private lemma continuous_vertDist : Continuous vertDist := by
  unfold vertDist
  have hx : Continuous (fun p : Spt ↦ p.2.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hy : Continuous (fun p : Spt ↦ p.2.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact ((hx.abs.min (hx.sub continuous_const).abs).min
    (hx.sub continuous_const).abs).max (hy.abs.min (hy.sub continuous_const).abs)

private lemma vertDist_pos_iff (p : Spt) : 0 < vertDist p ↔ ¬ isStaircaseVertexPt p := by
  unfold vertDist; rw [isStaircaseVertexPt_iff]
  have h1 : 0 < min (min |p.2.1.1| |p.2.1.1 - 1|) |p.2.1.1 - 2| ↔
      ¬ (p.2.1.1 = 0 ∨ p.2.1.1 = 1 ∨ p.2.1.1 = 2) := by
    simp only [lt_min_iff, abs_pos, sub_ne_zero, not_or]
    tauto
  have h2 : 0 < min |p.2.2.1| |p.2.2.1 - 1| ↔ ¬ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) := by
    simp only [lt_min_iff, abs_pos, sub_ne_zero, not_or]
  rw [lt_max_iff, h1, h2, not_and_or]

private lemma vertDist_eq_of_rel {p q : Spt} (h : generalizedStaircaseRel p q) :
    vertDist p = vertDist q := by
  unfold vertDist
  rcases generalizedStaircaseRel_iff.mp h with
      ⟨_, hp0, hq2, hy⟩ | ⟨hp1, hq0, hple, _, hqx⟩ | ⟨hp1, hq0, hple, _, hqx⟩
  · rw [hp0, hq2, hy]; norm_num
  · rw [hp1, hq0, hqx]
    have h0 : 0 ≤ p.2.1.1 := p.2.1.2.1
    have h1 : p.2.1.1 ≤ 1 := hple
    have ha : min (min |p.2.1.1| |p.2.1.1 - 1|) |p.2.1.1 - 2| = min p.2.1.1 (1 - p.2.1.1) := by
      rw [abs_of_nonneg h0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      simp only [neg_sub]
      exact min_eq_left ((min_le_right _ _).trans (by linarith))
    have hb : min (min |p.2.1.1 + 1| |p.2.1.1 + 1 - 1|) |p.2.1.1 + 1 - 2| =
        min p.2.1.1 (1 - p.2.1.1) := by
      rw [abs_of_nonneg (by linarith), show p.2.1.1 + 1 - 1 = p.2.1.1 by ring, abs_of_nonneg h0,
        show p.2.1.1 + 1 - 2 = p.2.1.1 - 1 by ring, abs_of_nonpos (by linarith), neg_sub]
      rw [min_eq_right (by linarith : p.2.1.1 ≤ p.2.1.1 + 1)]
    rw [ha, hb]; norm_num
  · rw [hp1, hq0, hqx]
    have h1 : 1 ≤ p.2.1.1 := hple
    have h2 : p.2.1.1 ≤ 2 := p.2.1.2.2
    have ha : min (min |p.2.1.1| |p.2.1.1 - 1|) |p.2.1.1 - 2| =
        min (p.2.1.1 - 1) (2 - p.2.1.1) := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith), neg_sub, min_eq_right (by linarith : p.2.1.1 - 1 ≤ p.2.1.1)]
    have hb : min (min |p.2.1.1 - 1| |p.2.1.1 - 1 - 1|) |p.2.1.1 - 1 - 2| =
        min (p.2.1.1 - 1) (2 - p.2.1.1) := by
      rw [abs_of_nonneg (by linarith), show p.2.1.1 - 1 - 1 = p.2.1.1 - 2 by ring,
        abs_of_nonpos (by linarith), show p.2.1.1 - 1 - 2 = p.2.1.1 - 3 by ring,
        abs_of_nonpos (by linarith), neg_sub, neg_sub]
      exact min_eq_left ((min_le_right _ _).trans (by linarith))
    rw [ha, hb]; norm_num

private lemma vertDist_eq_of_mk_eq {p q : StaircaseRegPt}
    (h : staircaseRegMk p = staircaseRegMk q) : vertDist p.1 = vertDist q.1 := by
  rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
  · rw [heq]
  · exact vertDist_eq_of_rel hr
  · exact (vertDist_eq_of_rel hr).symm

private def exhaustDelta (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) + 2))

private lemma exhaustDelta_pos (m : ℕ) : 0 < exhaustDelta m := by
  unfold exhaustDelta; positivity

private lemma exhaustDelta_le (m : ℕ) : exhaustDelta m ≤ 1 / 8 := by
  unfold exhaustDelta; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

private lemma exhaustDelta_antitone : Antitone exhaustDelta := fun m n hmn ↦ by
  unfold exhaustDelta; have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private lemma exhaustDelta_strictAnti (m : ℕ) : exhaustDelta (m + 1) < exhaustDelta m := by
  unfold exhaustDelta; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact one_div_lt_one_div_of_lt (by linarith) (by push_cast; linarith)

/-- Compact exhaustion set `K m`: points represented in steps `|n| ≤ m` at vertex distance
`≥ 1 / (4 (m + 2))`. -/
private def staircaseCompactK (m : ℕ) : Set InfiniteStaircaseRegular :=
  staircaseRegMk '' {p : StaircaseRegPt | |p.1.1| ≤ (m : ℤ) ∧ exhaustDelta m ≤ vertDist p.1}

private lemma staircaseCompactK_monotone : Monotone staircaseCompactK := by
  rintro m n hmn q ⟨p, ⟨hp1, hp2⟩, rfl⟩
  exact ⟨p, ⟨hp1.trans (Int.ofNat_le.mpr hmn), (exhaustDelta_antitone hmn).trans hp2⟩, rfl⟩

private lemma isCompact_staircaseCompactK (m : ℕ) : IsCompact (staircaseCompactK m) := by
  let B : Set Spt :=
    ({n : ℤ | |n| ≤ (m : ℤ)} ×ˢ (Set.univ ×ˢ Set.univ)) ∩ {p : Spt | exhaustDelta m ≤ vertDist p}
  have hBcomp : IsCompact B :=
    (((Set.finite_Icc (-(m : ℤ)) (m : ℤ)).subset fun _ h ↦ abs_le.mp h).isCompact.prod
      (isCompact_univ.prod isCompact_univ)).inter_right
      (isClosed_le continuous_const continuous_vertDist)
  have hBsub : ∀ p ∈ B, ¬ isStaircaseVertexPt p := fun p hp ↦
    (vertDist_pos_iff p).mp ((exhaustDelta_pos m).trans_le hp.2)
  let f : B → InfiniteStaircaseRegular := fun p ↦ staircaseRegMk ⟨p.1, hBsub p.1 p.2⟩
  have hf_cont : Continuous f :=
    isQuotientMap_staircaseRegMk.continuous.comp (continuous_subtype_val.subtype_mk _)
  have himg : staircaseCompactK m = f '' Set.univ := by
    rw [Set.image_univ]; ext q; constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨p.1, ⟨⟨h1, trivial, trivial⟩, h2⟩⟩, rfl⟩
    · rintro ⟨⟨p, ⟨⟨h1, _, _⟩, h2⟩⟩, rfl⟩
      exact ⟨⟨p, hBsub p ⟨⟨h1, trivial, trivial⟩, h2⟩⟩, ⟨h1, h2⟩, rfl⟩
  rw [himg]; exact (isCompact_iff_isCompact_univ.mp hBcomp).image hf_cont

/-- Open collar `U m` sandwiched strictly between `K m` and `K (m + 1)`. -/
private def staircaseOpenU (m : ℕ) : Set InfiniteStaircaseRegular :=
  {q | ∀ p : StaircaseRegPt, staircaseRegMk p = q →
    |p.1.1| ≤ (m : ℤ) + 1 ∧ exhaustDelta (m + 1) < vertDist p.1}

private lemma isOpen_staircaseOpenU (m : ℕ) : IsOpen (staircaseOpenU m) := by
  rw [← isQuotientMap_staircaseRegMk.isOpen_preimage]
  let A : Set StaircaseRegPt :=
    {p | (|p.1.1| ≤ (m : ℤ)) ∨
      (p.1.1 = (m : ℤ) + 1 ∧ (p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∨ p.1.2.1.1 > 1)) ∨
      (p.1.1 = -((m : ℤ) + 1) ∧ (p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∨ p.1.2.1.1 < 1))}
  have hpre : staircaseRegMk ⁻¹' staircaseOpenU m =
      A ∩ {p : StaircaseRegPt | exhaustDelta (m + 1) < vertDist p.1} := by
    ext p; constructor
    · intro hp; have hself := hp p rfl; refine ⟨?_, hself.2⟩
      by_cases hle : |p.1.1| ≤ (m : ℤ)
      · exact Or.inl hle
      · have hpm : p.1.1 = (m : ℤ) + 1 ∨ p.1.1 = -((m : ℤ) + 1) := by
          have := abs_le.mp hself.1
          have : ¬ (-(m : ℤ) ≤ p.1.1 ∧ p.1.1 ≤ (m : ℤ)) := fun h ↦ hle (abs_le.mpr h)
          omega
        have hnoty : ¬ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 →
            (p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1) ∧ p.1.2.1.1 ≠ 0 ∧ p.1.2.1.1 ≠ 1 ∧ p.1.2.1.1 ≠ 2 :=
          fun hy ↦ by
            have hy01 : p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1 := by
              by_contra h; push Not at h
              exact hy ⟨lt_of_le_of_ne p.1.2.2.2.1 h.1.symm, lt_of_le_of_ne p.1.2.2.2.2 h.2⟩
            exact ⟨hy01, fun h ↦ p.2 ⟨.inl h, hy01⟩, fun h ↦ p.2 ⟨.inr (.inl h), hy01⟩,
              fun h ↦ p.2 ⟨.inr (.inr h), hy01⟩⟩
        rcases hpm with hpos | hneg
        · refine Or.inr (Or.inl ⟨hpos, ?_⟩)
          by_cases hy : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1
          · exact Or.inl hy
          · refine Or.inr (by_contra fun hle1 ↦ ?_); push Not at hle1
            obtain ⟨hy01, hx0, hx1, _⟩ := hnoty hy
            have hx01 : p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_ne p.1.2.1.2.1 hx0.symm, lt_of_le_of_ne hle1 hx1⟩
            rcases hy01 with hy0 | hy1
            · let q : StaircaseRegPt := ⟨(p.1.1 + 1, ⟨p.1.2.1.1 + 1, by linarith [hx01.1],
                  by linarith [hx01.2]⟩, ⟨1, by norm_num, by norm_num⟩),
                  fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> linarith [hx01.1, hx01.2]⟩
              have habs := abs_le.mp (hp q (mk_rel_reg (Or.inr (Or.inr ⟨rfl, hy0,
                by linarith [hx01.1], by dsimp [q]; omega, by simp [q]⟩)))).1
              dsimp [q] at habs; omega
            · let q : StaircaseRegPt := ⟨(p.1.1 + 1, ⟨p.1.2.1.1 + 1, by linarith [hx01.1],
                  by linarith [hx01.2]⟩, ⟨0, by norm_num, by norm_num⟩),
                  fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> linarith [hx01.1, hx01.2]⟩
              have habs := abs_le.mp (hp q (mk_rel_reg (Or.inr (Or.inl ⟨hy1, rfl,
                hx01.2.le, rfl, rfl⟩))).symm).1
              dsimp [q] at habs; omega
        · refine Or.inr (Or.inr ⟨hneg, ?_⟩)
          by_cases hy : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1
          · exact Or.inl hy
          · refine Or.inr (by_contra fun hge1 ↦ ?_); push Not at hge1
            obtain ⟨hy01, _, hx1, hx2⟩ := hnoty hy
            have hx12 : p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 :=
              ⟨lt_of_le_of_ne hge1 hx1.symm, lt_of_le_of_ne p.1.2.1.2.2 hx2⟩
            rcases hy01 with hy0 | hy1
            · let q : StaircaseRegPt := ⟨(p.1.1 - 1, ⟨p.1.2.1.1 - 1, by linarith [hx12.1],
                  by linarith [hx12.2]⟩, ⟨1, by norm_num, by norm_num⟩),
                  fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> linarith [hx12.1, hx12.2]⟩
              have habs := abs_le.mp (hp q (mk_rel_reg (Or.inr (Or.inl ⟨rfl, hy0,
                by linarith [hx12.2], by dsimp [q]; omega, by simp [q]⟩)))).1
              dsimp [q] at habs; omega
            · let q : StaircaseRegPt := ⟨(p.1.1 - 1, ⟨p.1.2.1.1 - 1, by linarith [hx12.1],
                  by linarith [hx12.2]⟩, ⟨0, by norm_num, by norm_num⟩),
                  fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> linarith [hx12.1, hx12.2]⟩
              have habs := abs_le.mp (hp q (mk_rel_reg (Or.inr (Or.inr ⟨hy1, rfl,
                hx12.1.le, rfl, rfl⟩))).symm).1
              dsimp [q] at habs; omega
    · rintro ⟨hA, hdist⟩ q hqp
      refine ⟨?_, (vertDist_eq_of_mk_eq hqp).symm ▸ hdist⟩
      have hA_le : |p.1.1| ≤ (m : ℤ) + 1 := by
        rcases hA with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h.trans (by omega)
        · rw [h]; exact abs_le.mpr ⟨by omega, by omega⟩
        · rw [h]; exact abs_le.mpr ⟨by omega, by omega⟩
      rcases staircaseRegMk_eq_iff.mp hqp with heq | hr | hr
      · rwa [heq]
      · rcases generalizedStaircaseRel_iff.mp hr with
            ⟨h1, _, _, _⟩ | ⟨_, hp0, _, h1, hpx⟩ | ⟨_, hp0, _, h1, hpx⟩
        · rwa [h1]
        · rcases hA with h | ⟨h, _⟩ | ⟨h, hy | hx⟩
          · have := abs_le.mp h; exact abs_le.mpr ⟨by omega, by omega⟩
          · exact abs_le.mpr ⟨by omega, by omega⟩
          · linarith [hy.1]
          · linarith [q.1.2.1.2.1]
        · rcases hA with h | ⟨h, hy | hx⟩ | ⟨h, _⟩
          · have := abs_le.mp h; exact abs_le.mpr ⟨by omega, by omega⟩
          · linarith [hy.1]
          · linarith [q.1.2.1.2.2]
          · exact abs_le.mpr ⟨by omega, by omega⟩
      · rcases generalizedStaircaseRel_iff.mp hr with
            ⟨h1, _, _, _⟩ | ⟨hp1, _, hpx, h1, _⟩ | ⟨hp1, _, hpx, h1, _⟩
        · rwa [← h1]
        · rcases hA with h | ⟨h, hy | hx⟩ | ⟨h, _⟩
          · have := abs_le.mp h; exact abs_le.mpr ⟨by omega, by omega⟩
          · linarith [hy.2]
          · linarith
          · exact abs_le.mpr ⟨by omega, by omega⟩
        · rcases hA with h | ⟨h, _⟩ | ⟨h, hy | hx⟩
          · have := abs_le.mp h; exact abs_le.mpr ⟨by omega, by omega⟩
          · exact abs_le.mpr ⟨by omega, by omega⟩
          · linarith [hy.2]
          · linarith
  rw [hpre]
  exact (((isOpen_discrete {n : ℤ | |n| ≤ (m : ℤ)}).preimage regPt_cont_fst).union
    ((((isOpen_discrete {((m : ℤ) + 1)}).preimage regPt_cont_fst).inter
      ((isOpen_Ioo.preimage regPt_cont_y).union (isOpen_Ioi.preimage regPt_cont_x))).union
    (((isOpen_discrete {-((m : ℤ) + 1)}).preimage regPt_cont_fst).inter
      ((isOpen_Ioo.preimage regPt_cont_y).union (isOpen_Iio.preimage regPt_cont_x))))).inter
    (isOpen_lt continuous_const (continuous_vertDist.comp continuous_subtype_val))

private lemma staircaseCompactK_subset_openU (m : ℕ) :
    staircaseCompactK m ⊆ staircaseOpenU m := by
  rintro q ⟨p₀, ⟨h1, h2⟩, rfl⟩ p hp
  refine ⟨?_, (exhaustDelta_strictAnti m).trans_le (h2.trans_eq (vertDist_eq_of_mk_eq hp).symm)⟩
  have habs := abs_le.mp h1
  rcases staircaseRegMk_eq_iff.mp hp with heq | hr | hr
  · rw [heq]; exact abs_le.mpr ⟨by omega, by omega⟩
  · rcases generalizedStaircaseRel_iff.mp hr with ⟨h, _, _, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
      <;> exact abs_le.mpr ⟨by omega, by omega⟩
  · rcases generalizedStaircaseRel_iff.mp hr with ⟨h, _, _, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
      <;> exact abs_le.mpr ⟨by omega, by omega⟩

private lemma staircaseOpenU_subset_compactK (m : ℕ) :
    staircaseOpenU m ⊆ staircaseCompactK (m + 1) := fun q hq ↦ by
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  have hp := hq p rfl; exact ⟨p, ⟨by exact_mod_cast hp.1, hp.2.le⟩, rfl⟩

private lemma staircaseOpenU_monotone : Monotone staircaseOpenU := fun _ _ hmn _ hq p hp ↦
  let h1 := hq p hp
  ⟨h1.1.trans (by omega), (exhaustDelta_antitone (Nat.add_le_add_right hmn 1)).trans_lt h1.2⟩

private lemma iUnion_staircaseCompactK : ⋃ m : ℕ, staircaseCompactK m = Set.univ := by
  ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  have hpos : 0 < vertDist p.1 := (vertDist_pos_iff p.1).mpr p.2
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * vertDist p.1))
  let m := max p.1.1.natAbs N
  refine ⟨m, p, ⟨?_, ?_⟩, rfl⟩
  · have hle : (p.1.1.natAbs : ℤ) ≤ m := Int.ofNat_le.mpr (le_max_left _ _)
    rwa [Int.natCast_natAbs] at hle
  · unfold exhaustDelta
    have hmN : (N : ℝ) ≤ m := Nat.cast_le.mpr (le_max_right _ _)
    have h4 : 1 / (4 * vertDist p.1) < (m : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h4; rw [div_le_iff₀ (by positivity)]; linarith

private lemma exists_subset_staircaseCompactK {L : Set InfiniteStaircaseRegular}
    (hL : IsCompact L) : ∃ m : ℕ, L ⊆ staircaseCompactK m := by
  have hcov : L ⊆ ⋃ m : ℕ, staircaseOpenU m := fun q _ ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (iUnion_staircaseCompactK ▸ Set.mem_univ q)
    exact Set.mem_iUnion.mpr ⟨m, staircaseCompactK_subset_openU m hm⟩
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover staircaseOpenU isOpen_staircaseOpenU hcov
  refine ⟨t.sup id + 1, fun q hq ↦ ?_⟩
  obtain ⟨m, hmt, hqm⟩ := Set.mem_iUnion₂.mp (ht hq)
  exact staircaseOpenU_subset_compactK _ (staircaseOpenU_monotone (Finset.le_sup (f := id) hmt) hqm)

/-- `InfiniteStaircaseRegular` is weakly locally compact. -/
instance instWeaklyLocallyCompactSpaceInfiniteStaircaseRegular :
    WeaklyLocallyCompactSpace InfiniteStaircaseRegular where
  exists_compact_mem_nhds q := by
    have hmem : q ∈ ⋃ m : ℕ, staircaseCompactK m := by rw [iUnion_staircaseCompactK]; trivial
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
    exact ⟨staircaseCompactK (m + 1), isCompact_staircaseCompactK (m + 1),
      Filter.mem_of_superset ((isOpen_staircaseOpenU m).mem_nhds
        (staircaseCompactK_subset_openU m hm)) (staircaseOpenU_subset_compactK m)⟩

/-- `InfiniteStaircaseRegular` is `σ`-compact. -/
instance instSigmaCompactSpaceInfiniteStaircaseRegular :
    SigmaCompactSpace InfiniteStaircaseRegular where
  isSigmaCompact_univ := ⟨staircaseCompactK, isCompact_staircaseCompactK, iUnion_staircaseCompactK⟩

/-! ### 2. Vertical Core Loops, Circle Degree, and Infinite Genus -/

private lemma not_vert_of_x_half (n : ℤ) (y : Set.Icc (0 : ℝ) 1) :
    ¬ isStaircaseVertexPt (n, ⟨1 / 2, by norm_num, by norm_num⟩, y) :=
  fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> norm_num at h

private lemma not_vert_of_x_three_halves (n : ℤ) (y : Set.Icc (0 : ℝ) 1) :
    ¬ isStaircaseVertexPt (n, ⟨3 / 2, by norm_num, by norm_num⟩, y) :=
  fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> norm_num at h

/-- Basepoint `π(2k, 1/2, 0)` of the `k`-th vertical core loop. -/
private def verticalLoopBase (k : ℤ) : InfiniteStaircaseRegular :=
  staircaseRegMk ⟨(2 * k, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩),
    not_vert_of_x_half (2 * k) _⟩

/-- Closed path traversing `(2k, 1/2, 2t)` on `[0, 1/2]` and `(2k + 1, 3/2, 2t - 1)` on
`[1/2, 1]`. -/
private def verticalCorePath (k : ℤ) : Path (verticalLoopBase k) (verticalLoopBase k) where
  toFun t :=
    if (t : ℝ) ≤ 1 / 2 then
      staircaseRegMk ⟨(2 * k, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) (by norm_num), min_le_right _ _⟩),
        not_vert_of_x_half (2 * k) _⟩
    else
      staircaseRegMk ⟨(2 * k + 1, ⟨3 / 2, by norm_num, by norm_num⟩,
        ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) (by norm_num)⟩),
        not_vert_of_x_three_halves (2 * k + 1) _⟩
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
    · refine isQuotientMap_staircaseRegMk.continuous.comp (Continuous.subtype_mk ?_ _)
      exact continuous_const.prodMk (continuous_const.prodMk
        ((continuous_const.mul continuous_subtype_val).min continuous_const |>.subtype_mk _))
    · refine isQuotientMap_staircaseRegMk.continuous.comp (Continuous.subtype_mk ?_ _)
      exact continuous_const.prodMk (continuous_const.prodMk
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
          continuous_const |>.subtype_mk _))
    · intro t ht
      refine mk_rel_reg (Or.inr (Or.inl ⟨?_, ?_, by norm_num, rfl, by norm_num⟩))
      · dsimp only; rw [ht]; norm_num
      · dsimp only; rw [ht]; norm_num
  source' := by
    rw [ite_eq_left (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2)]
    congr 1; apply Subtype.ext; exact spt_ext rfl rfl (by norm_num)
  target' := by
    rw [ite_eq_right (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2)]
    exact mk_rel_reg (Or.inr (Or.inr ⟨by norm_num, rfl, by norm_num, by dsimp only; omega,
      by norm_num⟩))

private lemma verticalCorePath_apply_le (k : ℤ) {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    verticalCorePath k t = staircaseRegMk ⟨(2 * k, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) (by norm_num), min_le_right _ _⟩),
      not_vert_of_x_half (2 * k) _⟩ :=
  ite_eq_left ht

private lemma verticalCorePath_apply_gt (k : ℤ) {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    verticalCorePath k t = staircaseRegMk ⟨(2 * k + 1, ⟨3 / 2, by norm_num, by norm_num⟩,
      ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) (by norm_num)⟩),
      not_vert_of_x_three_halves (2 * k + 1) _⟩ :=
  ite_eq_right ht

private lemma verticalCorePath_mem_iff (k : ℤ) (t : I) :
    (∃ y : Set.Icc (0 : ℝ) 1, verticalCorePath k t =
      staircaseRegMk ⟨(2 * k, ⟨1 / 2, by norm_num, by norm_num⟩, y),
        not_vert_of_x_half (2 * k) y⟩) ∨
    (∃ y : Set.Icc (0 : ℝ) 1, verticalCorePath k t =
      staircaseRegMk ⟨(2 * k + 1, ⟨3 / 2, by norm_num, by norm_num⟩, y),
        not_vert_of_x_three_halves (2 * k + 1) y⟩) := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · exact Or.inl ⟨_, verticalCorePath_apply_le k ht⟩
  · exact Or.inr ⟨_, verticalCorePath_apply_gt k ht⟩

/-- Embedded simple loop `γ_k : Circle ↪ InfiniteStaircaseRegular` along steps `2k` and `2k + 1`. -/
private def verticalCoreLoop (k : ℤ) :
    TopologicalSpace.EmbeddedSimpleLoop InfiniteStaircaseRegular where
  toContinuousMap := (verticalCorePath k).toCircle
  isEmbedding := by
    have hinj : Function.Injective (verticalCorePath k).toCircle := by
      intro z₁ z₂ h
      obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective z₁
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z₂
      rw [Path.toCircle_unitToCircle, Path.toCircle_unitToCircle] at h
      have hst : s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
        by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [verticalCorePath_apply_le k hs, verticalCorePath_apply_le k ht] at h
          rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
          · have hy := congrArg (fun p : Spt ↦ p.2.2.1) heq
            simp only [min_eq_left (by linarith [hs] : 2 * (s : ℝ) ≤ 1),
              min_eq_left (by linarith [ht] : 2 * (t : ℝ) ≤ 1)] at hy
            exact Or.inl (Subtype.ext (by linarith))
          · rcases generalizedStaircaseRel_iff.mp hr with ⟨_, h0, _, _⟩ | ⟨_, _, _, h1, _⟩ |
              ⟨_, _, _, h1, _⟩ <;> first | (norm_num at h0) | (dsimp only at h1; omega)
          · rcases generalizedStaircaseRel_iff.mp hr with ⟨_, h0, _, _⟩ | ⟨_, _, _, h1, _⟩ |
              ⟨_, _, _, h1, _⟩ <;> first | (norm_num at h0) | (dsimp only at h1; omega)
        · rw [verticalCorePath_apply_le k hs, verticalCorePath_apply_gt k ht] at h
          rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
          · have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
          · rcases generalizedStaircaseRel_iff.mp hr with ⟨h1, _, _, _⟩ | ⟨hy1, hy0, _, _, _⟩ |
              ⟨_, _, _, h1, _⟩
            · dsimp only at h1; omega
            · dsimp only at hy1 hy0
              rw [min_eq_left (by linarith [hs])] at hy1
              rw [max_eq_left (by linarith [ht])] at hy0; linarith
            · dsimp only at h1; omega
          · rcases generalizedStaircaseRel_iff.mp hr with ⟨h1, _, _, _⟩ | ⟨_, _, _, h1, _⟩ |
              ⟨hy1, hy0, _, _, _⟩
            · dsimp only at h1; omega
            · dsimp only at h1; omega
            · dsimp only at hy1 hy0
              rw [min_eq_left (by linarith [hs])] at hy0
              rw [max_eq_left (by linarith [ht])] at hy1
              exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
                Subtype.ext (show (t : ℝ) = 1 by linarith)⟩)
        · rw [verticalCorePath_apply_gt k hs, verticalCorePath_apply_le k ht] at h
          rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
          · have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
          · rcases generalizedStaircaseRel_iff.mp hr with ⟨h1, _, _, _⟩ | ⟨_, _, _, h1, _⟩ |
              ⟨hy1, hy0, _, _, _⟩
            · dsimp only at h1; omega
            · dsimp only at h1; omega
            · dsimp only at hy1 hy0
              rw [min_eq_left (by linarith [ht])] at hy0
              rw [max_eq_left (by linarith [hs])] at hy1
              exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith),
                Subtype.ext (show (t : ℝ) = 0 by linarith)⟩)
          · rcases generalizedStaircaseRel_iff.mp hr with ⟨h1, _, _, _⟩ | ⟨hy1, hy0, _, _, _⟩ |
              ⟨_, _, _, h1, _⟩
            · dsimp only at h1; omega
            · dsimp only at hy1 hy0
              rw [min_eq_left (by linarith [ht])] at hy1
              rw [max_eq_left (by linarith [hs])] at hy0; linarith
            · dsimp only at h1; omega
        · rw [verticalCorePath_apply_gt k hs, verticalCorePath_apply_gt k ht] at h
          rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
          · have hy := congrArg (fun p : Spt ↦ p.2.2.1) heq
            simp only [max_eq_left (by linarith [hs] : 0 ≤ 2 * (s : ℝ) - 1),
              max_eq_left (by linarith [ht] : 0 ≤ 2 * (t : ℝ) - 1)] at hy
            exact Or.inl (Subtype.ext (by linarith))
          · rcases generalizedStaircaseRel_iff.mp hr with ⟨_, h0, _, _⟩ | ⟨_, _, _, h1, _⟩ |
              ⟨_, _, _, h1, _⟩ <;> first | (norm_num at h0) | (dsimp only at h1; omega)
          · rcases generalizedStaircaseRel_iff.mp hr with ⟨_, h0, _, _⟩ | ⟨_, _, _, h1, _⟩ |
              ⟨_, _, _, h1, _⟩ <;> first | (norm_num at h0) | (dsimp only at h1; omega)
      rcases hst with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [TauCeti.unitToCircle_zero, TauCeti.unitToCircle_one]
      · rw [TauCeti.unitToCircle_one, TauCeti.unitToCircle_zero]
    exact ((verticalCorePath k).toCircle.continuous.isClosedEmbedding hinj).isEmbedding

private lemma verticalCoreLoop_disjoint {j k : ℤ} (hjk : j ≠ k) :
    Disjoint (verticalCoreLoop j).image (verticalCoreLoop k).image := by
  refine Set.disjoint_left.mpr fun q hj hk ↦ ?_
  obtain ⟨z₁, hz₁⟩ := hj; obtain ⟨z₂, hz₂⟩ := hk
  obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective z₁
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z₂
  change (verticalCorePath j).toCircle (TauCeti.unitToCircle s) = q at hz₁
  change (verticalCorePath k).toCircle (TauCeti.unitToCircle t) = q at hz₂
  rw [Path.toCircle_unitToCircle] at hz₁ hz₂
  have heq : verticalCorePath j s = verticalCorePath k t := hz₁.trans hz₂.symm
  have hrel : ∀ {a b : ℤ} (_ : a ≠ b) {p₁ p₂ : StaircaseRegPt},
      (p₁.1.1 = 2 * a ∧ p₁.1.2.1.1 = 1 / 2 ∨ p₁.1.1 = 2 * a + 1 ∧ p₁.1.2.1.1 = 3 / 2) →
      (p₂.1.1 = 2 * b ∧ p₂.1.2.1.1 = 1 / 2 ∨ p₂.1.1 = 2 * b + 1 ∧ p₂.1.2.1.1 = 3 / 2) →
      ¬ generalizedStaircaseRel p₁.1 p₂.1 := by
    intro a b hab p₁ p₂ h₁ h₂ hr
    rcases generalizedStaircaseRel_iff.mp hr with ⟨_, h0, _, _⟩ | ⟨_, _, hle, hn, _⟩ |
      ⟨_, _, hle, hn, _⟩
    · rcases h₁ with ⟨_, hx⟩ | ⟨_, hx⟩ <;> linarith
    · rcases h₁ with ⟨hn₁, hx₁⟩ | ⟨hn₁, hx₁⟩ <;> rcases h₂ with ⟨hn₂, _⟩ | ⟨hn₂, _⟩ <;>
        first | omega | linarith
    · rcases h₁ with ⟨hn₁, hx₁⟩ | ⟨hn₁, hx₁⟩ <;> rcases h₂ with ⟨hn₂, _⟩ | ⟨hn₂, _⟩ <;>
        first | omega | linarith
  rcases verticalCorePath_mem_iff j s with ⟨y₁, hy₁⟩ | ⟨y₁, hy₁⟩ <;>
    rcases verticalCorePath_mem_iff k t with ⟨y₂, hy₂⟩ | ⟨y₂, hy₂⟩ <;>
    rw [hy₁, hy₂] at heq <;>
    rcases staircaseRegMk_eq_iff.mp heq with h | hr | hr
  all_goals first
    | (have h1 := congrArg Prod.fst h; dsimp only at h1; omega)
    | exact hrel hjk (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hr
    | exact hrel hjk (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hr
    | exact hrel hjk (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hr
    | exact hrel hjk (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hr
    | exact hrel hjk.symm (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hr
    | exact hrel hjk.symm (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hr
    | exact hrel hjk.symm (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hr
    | exact hrel hjk.symm (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hr

/-- Circle-valued projection collapsing every step except `2k` to `1` and sending `(2k, x, y)` to
`Circle.exp (2π y)`. -/
private def stepCircleProjRaw (k : ℤ) (p : StaircaseRegPt) : Circle :=
  if p.1.1 = 2 * k then Circle.exp (2 * Real.pi * p.1.2.2.1) else 1

private lemma stepCircleProjRaw_eq_of_mk_eq (k : ℤ) {p q : StaircaseRegPt}
    (h : staircaseRegMk p = staircaseRegMk q) :
    stepCircleProjRaw k p = stepCircleProjRaw k q := by
  unfold stepCircleProjRaw
  rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
  · rw [heq]
  · rcases generalizedStaircaseRel_iff.mp hr with
        ⟨h1, _, _, hy⟩ | ⟨hp1, hq0, _, _, _⟩ | ⟨hp1, hq0, _, _, _⟩
    · rw [h1, hy]
    · simp only [hp1, hq0, mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero, ite_self]
    · simp only [hp1, hq0, mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero, ite_self]
  · rcases generalizedStaircaseRel_iff.mp hr with
        ⟨h1, _, _, hy⟩ | ⟨hq1, hp0, _, _, _⟩ | ⟨hq1, hp0, _, _, _⟩
    · rw [h1, hy]
    · simp only [hq1, hp0, mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero, ite_self]
    · simp only [hq1, hp0, mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero, ite_self]

private def stepCircleProj (k : ℤ) : C(InfiniteStaircaseRegular, Circle) where
  toFun q := stepCircleProjRaw k (staircaseRegMk_surjective q).choose
  continuous_toFun := by
    rw [isQuotientMap_staircaseRegMk.continuous_iff]
    have hcomp : ((fun q ↦ stepCircleProjRaw k (staircaseRegMk_surjective q).choose) ∘
        staircaseRegMk) = stepCircleProjRaw k :=
      funext fun p ↦ stepCircleProjRaw_eq_of_mk_eq k
        (staircaseRegMk_surjective (staircaseRegMk p)).choose_spec
    rw [hcomp]
    have hclopen : IsClopen {p : StaircaseRegPt | p.1.1 = 2 * k} :=
      (isClopen_discrete {2 * k}).preimage regPt_cont_fst
    exact Continuous.if (fun p hp ↦ (hclopen.frontier_eq ▸ hp).elim)
      (Circle.exp.continuous.comp (continuous_const.mul regPt_cont_y)) continuous_const

private lemma stepCircleProj_apply_mk (k : ℤ) (p : StaircaseRegPt) :
    stepCircleProj k (staircaseRegMk p) = stepCircleProjRaw k p :=
  stepCircleProjRaw_eq_of_mk_eq k (staircaseRegMk_surjective (staircaseRegMk p)).choose_spec

private lemma verticalCoreLoop_not_isotopic {j k : ℤ} (hjk : j ≠ k) :
    ¬ (verticalCoreLoop j).Isotopic (verticalCoreLoop k) := by
  intro hiso; obtain ⟨H⟩ := TauCeti.Isotopic.homotopic hiso
  have hhom : ContinuousMap.Homotopic
      ((stepCircleProj k).comp (verticalCoreLoop j).toContinuousMap)
      ((stepCircleProj k).comp (verticalCoreLoop k).toContinuousMap) :=
    ⟨{ toFun := fun p ↦ stepCircleProj k (H p)
       continuous_toFun := (stepCircleProj k).continuous.comp H.continuous
       map_zero_left := fun z ↦ congrArg (stepCircleProj k) (H.map_zero_left z)
       map_one_left := fun z ↦ congrArg (stepCircleProj k) (H.map_one_left z) }⟩
  have hdeg := hhom.circleDegree_eq
  have h0 : ((stepCircleProj k).comp (verticalCoreLoop j).toContinuousMap).circleDegree = 0 := by
    have hconst : (stepCircleProj k).comp (verticalCoreLoop j).toContinuousMap =
        ContinuousMap.const Circle 1 := by
      apply ContinuousMap.ext_unitToCircle; intro t
      change stepCircleProj k ((verticalCorePath j).toCircle (TauCeti.unitToCircle t)) = 1
      rw [Path.toCircle_unitToCircle]
      rcases verticalCorePath_mem_iff j t with ⟨y, hy⟩ | ⟨y, hy⟩ <;>
        rw [hy, stepCircleProj_apply_mk]
      · exact ite_eq_right (by omega : 2 * j ≠ 2 * k)
      · exact ite_eq_right (by omega : 2 * j + 1 ≠ 2 * k)
    rw [hconst, ContinuousMap.circleDegree_const]
  have h1 : ((stepCircleProj k).comp (verticalCoreLoop k).toContinuousMap).circleDegree = 1 := by
    let f := (stepCircleProj k).comp (verticalCoreLoop k).toContinuousMap
    let θ : I → ℝ := fun t ↦ 2 * Real.pi * min (2 * (t : ℝ)) 1
    have hθ_cont : Continuous θ :=
      continuous_const.mul ((continuous_const.mul continuous_subtype_val).min continuous_const)
    have hθ_eq : ∀ t : I, Circle.exp (θ t) = f (TauCeti.unitToCircle t) := fun t ↦ by
      change Circle.exp (2 * Real.pi * min (2 * (t : ℝ)) 1) =
        stepCircleProj k ((verticalCorePath k).toCircle (TauCeti.unitToCircle t))
      rw [Path.toCircle_unitToCircle]
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [verticalCorePath_apply_le k ht, stepCircleProj_apply_mk]
        unfold stepCircleProjRaw; simp
      · rw [verticalCorePath_apply_gt k ht, stepCircleProj_apply_mk]
        unfold stepCircleProjRaw
        rw [ite_eq_right (by omega : 2 * k + 1 ≠ 2 * k),
          min_eq_right (by linarith : (1 : ℝ) ≤ 2 * (t : ℝ)), mul_one, Circle.exp_two_pi]
    have hmul := ContinuousMap.sub_eq_circleDegree_mul f hθ_cont hθ_eq
    have hval : θ 1 - θ 0 = 2 * Real.pi := by dsimp only [θ]; norm_num
    rw [hval] at hmul
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast (mul_right_cancel₀ hpi (by linarith) : (f.circleDegree : ℝ) = 1)
  omega

private lemma mem_iUnion_verticalCoreLoop_iff (p : StaircaseRegPt) :
    staircaseRegMk p ∈ ⋃ k : ℤ, (verticalCoreLoop k).image ↔
      (Even p.1.1 ∧ p.1.2.1.1 = 1 / 2) ∨ (Odd p.1.1 ∧ p.1.2.1.1 = 3 / 2) := by
  constructor
  · intro hp
    obtain ⟨_, ⟨k, rfl⟩, z, hz⟩ := hp
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    change (verticalCorePath k).toCircle (TauCeti.unitToCircle t) = staircaseRegMk p at hz
    rw [Path.toCircle_unitToCircle] at hz
    rcases verticalCorePath_mem_iff k t with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [hy] at hz
      rcases staircaseRegMk_eq_iff.mp hz with heq | hr | hr
      · have h1 := congrArg Prod.fst heq; have hx := congrArg (fun q : Spt ↦ q.2.1.1) heq
        dsimp only at h1 hx; exact Or.inl ⟨⟨k, by omega⟩, hx.symm⟩
      · rcases generalizedStaircaseRel_iff.mp hr with
            ⟨_, h0, _, _⟩ | ⟨_, _, _, h1, hx⟩ | ⟨_, _, hle, _, _⟩
        · norm_num at h0
        · exact Or.inr ⟨⟨k, by dsimp only at h1; omega⟩, by linarith⟩
        · norm_num at hle
      · rcases generalizedStaircaseRel_iff.mp hr with
            ⟨_, _, h2, _⟩ | ⟨_, _, _, _, hx⟩ | ⟨_, _, _, h1, hx⟩
        · norm_num at h2
        · linarith [p.1.2.1.2.1]
        · exact Or.inr ⟨⟨k, by dsimp only at h1; omega⟩, by linarith⟩
    · rw [hy] at hz
      rcases staircaseRegMk_eq_iff.mp hz with heq | hr | hr
      · have h1 := congrArg Prod.fst heq; have hx := congrArg (fun q : Spt ↦ q.2.1.1) heq
        dsimp only at h1 hx; exact Or.inr ⟨⟨k, by omega⟩, hx.symm⟩
      · rcases generalizedStaircaseRel_iff.mp hr with
            ⟨_, h0, _, _⟩ | ⟨_, _, hle, _, _⟩ | ⟨_, _, _, h1, hx⟩
        · norm_num at h0
        · norm_num at hle
        · exact Or.inl ⟨⟨k, by dsimp only at h1; omega⟩, by linarith⟩
      · rcases generalizedStaircaseRel_iff.mp hr with
            ⟨_, _, h2, _⟩ | ⟨_, _, _, h1, hx⟩ | ⟨_, _, _, _, hx⟩
        · norm_num at h2
        · exact Or.inl ⟨⟨k, by dsimp only at h1; omega⟩, by linarith⟩
        · linarith [p.1.2.1.2.2]
  · rintro (⟨⟨k, hk⟩, hx⟩ | ⟨⟨k, hk⟩, hx⟩)
    · refine Set.mem_iUnion.mpr ⟨k, TauCeti.unitToCircle ⟨p.1.2.2.1 / 2,
        by linarith [p.1.2.2.2.1], by linarith [p.1.2.2.2.2]⟩, ?_⟩
      change (verticalCorePath k).toCircle _ = _
      rw [Path.toCircle_unitToCircle,
        verticalCorePath_apply_le k (by linarith [p.1.2.2.2.2] : p.1.2.2.1 / 2 ≤ 1 / 2)]
      congr 1; apply Subtype.ext
      refine spt_ext (by dsimp only; omega) (by linarith) ?_
      dsimp only; rw [min_eq_left (by linarith [p.1.2.2.2.2])]; ring
    · refine Set.mem_iUnion.mpr ⟨k, TauCeti.unitToCircle ⟨(p.1.2.2.1 + 1) / 2,
        by linarith [p.1.2.2.2.1], by linarith [p.1.2.2.2.2]⟩, ?_⟩
      change (verticalCorePath k).toCircle _ = _
      rw [Path.toCircle_unitToCircle]
      by_cases hy0 : p.1.2.2.1 = 0
      · rw [verticalCorePath_apply_le k (by linarith : (p.1.2.2.1 + 1) / 2 ≤ 1 / 2)]
        exact mk_rel_reg (Or.inr (Or.inl ⟨by dsimp only; rw [hy0]; norm_num, hy0, by norm_num,
          by dsimp only; omega, by linarith⟩))
      · have hgt : ¬ (p.1.2.2.1 + 1) / 2 ≤ 1 / 2 := by
          have := lt_of_le_of_ne p.1.2.2.2.1 (Ne.symm hy0); linarith
        rw [verticalCorePath_apply_gt k hgt]
        congr 1; apply Subtype.ext
        refine spt_ext (by dsimp only; omega) (by linarith) ?_
        dsimp only; rw [max_eq_left (by linarith [p.1.2.2.2.1])]; ring

private lemma vertDist_ge_half_of_mem_loops {p : StaircaseRegPt}
    (hp : staircaseRegMk p ∈ ⋃ k : ℤ, (verticalCoreLoop k).image) :
    (1 / 2 : ℝ) ≤ vertDist p.1 := by
  unfold vertDist
  refine le_max_of_le_left ?_
  rcases (mem_iUnion_verticalCoreLoop_iff p).mp hp with ⟨_, hx⟩ | ⟨_, hx⟩ <;>
    rw [hx] <;> norm_num

/-! ### 3. Path-Connectedness of Complements Avoiding All Vertical Core Loops -/

/-- All points of `InfiniteStaircaseRegular` outside the union of all vertical core loops. -/
private def loopCompl : Set InfiniteStaircaseRegular :=
  (⋃ k : ℤ, (verticalCoreLoop k).image)ᶜ

private lemma mem_loopCompl_iff (p : StaircaseRegPt) :
    staircaseRegMk p ∈ loopCompl ↔
      ¬ (Even p.1.1 ∧ p.1.2.1.1 = 1 / 2) ∧ ¬ (Odd p.1.1 ∧ p.1.2.1.1 = 3 / 2) := by
  simp only [loopCompl, Set.mem_compl_iff, mem_iUnion_verticalCoreLoop_iff, not_or]

private lemma convex_mem_Icc {a b x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hx₁ : x₁ ∈ Set.Icc a b)
    (t : I) : (1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁ ∈ Set.Icc a b :=
  ⟨by nlinarith [t.2.1, t.2.2, hx₀.1, hx₁.1], by nlinarith [t.2.1, t.2.2, hx₀.2, hx₁.2]⟩

/-- Helper: straight-line path inside step `n` staying in a set `S ⊆ InfiniteStaircaseRegular`. -/
private lemma joinedIn_step_seg {S : Set InfiniteStaircaseRegular} (n : ℤ)
    {x₀ x₁ y₀ y₁ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 2) (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 2)
    (hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1) (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hnv : ∀ t : I, ¬ isStaircaseVertexPt
      (n, ⟨(1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁, convex_mem_Icc hx₀ hx₁ t⟩,
        ⟨(1 - (t : ℝ)) * y₀ + (t : ℝ) * y₁, convex_mem_Icc hy₀ hy₁ t⟩))
    (hS : ∀ t : I, staircaseRegMk ⟨(n,
        ⟨(1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁, convex_mem_Icc hx₀ hx₁ t⟩,
        ⟨(1 - (t : ℝ)) * y₀ + (t : ℝ) * y₁, convex_mem_Icc hy₀ hy₁ t⟩),
      hnv t⟩ ∈ S)
    (hp₀ : ¬ isStaircaseVertexPt (n, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩))
    (hp₁ : ¬ isStaircaseVertexPt (n, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩)) :
    JoinedIn S (staircaseRegMk ⟨(n, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩), hp₀⟩)
      (staircaseRegMk ⟨(n, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩), hp₁⟩) := by
  let g : I → StaircaseRegPt := fun t ↦
    ⟨(n, ⟨(1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁, convex_mem_Icc hx₀ hx₁ t⟩,
      ⟨(1 - (t : ℝ)) * y₀ + (t : ℝ) * y₁, convex_mem_Icc hy₀ hy₁ t⟩), hnv t⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk (continuous_const.prodMk (Continuous.prodMk ?_ ?_)) _
    · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
        (continuous_subtype_val.mul continuous_const)).subtype_mk _
    · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
        (continuous_subtype_val.mul continuous_const)).subtype_mk _
  refine ⟨⟨⟨fun t ↦ staircaseRegMk (g t), isQuotientMap_staircaseRegMk.continuous.comp hg_cont⟩,
    ?_, ?_⟩, fun t ↦ hS t⟩
  · change staircaseRegMk (g 0) = _
    congr 1; apply Subtype.ext; exact spt_ext rfl (by simp [g]) (by simp [g])
  · change staircaseRegMk (g 1) = _
    congr 1; apply Subtype.ext; exact spt_ext rfl (by simp [g]) (by simp [g])

private def stepCenter (n : ℤ) : InfiniteStaircaseRegular :=
  staircaseRegMk ⟨(n, ⟨1, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩),
    fun ⟨_, h⟩ ↦ by rcases h with h | h <;> norm_num at h⟩

private lemma stepCenter_mem_loopCompl (n : ℤ) : stepCenter n ∈ loopCompl := by
  rw [stepCenter, mem_loopCompl_iff]
  constructor <;> rintro ⟨_, h⟩ <;> norm_num at h

/-- Any point in step `n` outside the vertical core loops joins `stepCenter n` inside the interior
and seams of step `n` (within `loopCompl`). -/
private lemma joinedIn_step_to_center {S : Set InfiniteStaircaseRegular} (n : ℤ)
    (hS : ∀ p : StaircaseRegPt, p.1.1 = n → p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 →
      staircaseRegMk p ∈ loopCompl → staircaseRegMk p ∈ S)
    {p : StaircaseRegPt} (hp1 : p.1.1 = n) (hpl : staircaseRegMk p ∈ loopCompl)
    (hpS : staircaseRegMk p ∈ S) :
    JoinedIn S (staircaseRegMk p) (stepCenter n) := by
  have hnv_mid : ∀ x : ℝ, (hx : x ∈ Set.Icc (0 : ℝ) 2) →
      ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨1 / 2, by norm_num, by norm_num⟩) :=
    fun x hx ⟨_, h⟩ ↦ by rcases h with h | h <;> norm_num at h
  have hseg_yhalf : ∀ x₀ x₁ : ℝ, (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 2) → (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 2) →
      (∀ t : I, ¬ (Even n ∧ (1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁ = 1 / 2) ∧
        ¬ (Odd n ∧ (1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁ = 3 / 2)) →
      JoinedIn S (staircaseRegMk ⟨(n, ⟨x₀, hx₀⟩, ⟨1 / 2, by norm_num, by norm_num⟩),
          hnv_mid x₀ hx₀⟩)
        (staircaseRegMk ⟨(n, ⟨x₁, hx₁⟩, ⟨1 / 2, by norm_num, by norm_num⟩),
          hnv_mid x₁ hx₁⟩) := fun x₀ x₁ hx₀ hx₁ havoid ↦
    joinedIn_step_seg n hx₀ hx₁ (by norm_num) (by norm_num)
      (fun t ⟨_, h⟩ ↦ by rcases h with h | h <;> nlinarith [t.2.1, t.2.2])
      (fun t ↦ hS _ rfl ⟨by dsimp only; linarith, by dsimp only; linarith⟩
        ((mem_loopCompl_iff _).mpr (havoid t)))
      (hnv_mid x₀ hx₀) (hnv_mid x₁ hx₁)
  -- First move vertically from `(n, x, y)` to `(n, x, 1/2)`.
  have hto_half : JoinedIn S (staircaseRegMk p)
      (staircaseRegMk ⟨(n, p.1.2.1, ⟨1 / 2, by norm_num, by norm_num⟩),
        hnv_mid p.1.2.1.1 p.1.2.1.2⟩) := by
    have hpeq : p = ⟨(n, p.1.2.1, p.1.2.2), hp1 ▸ p.2⟩ := Subtype.ext (spt_ext hp1 rfl rfl)
    rw [hpeq]
    have hx_av : ¬ (Even n ∧ p.1.2.1.1 = 1 / 2) ∧ ¬ (Odd n ∧ p.1.2.1.1 = 3 / 2) := by
      have := (mem_loopCompl_iff p).mp hpl; rwa [hp1] at this
    refine joinedIn_step_seg n p.1.2.1.2 p.1.2.1.2 p.1.2.2.2 (by norm_num)
      (fun t hvt ↦ ?_) (fun t ↦ ?_) (hp1 ▸ p.2) (hnv_mid p.1.2.1.1 p.1.2.1.2)
    · rcases hvt with ⟨hx, hy⟩
      have hxeq : (1 - (t : ℝ)) * p.1.2.1.1 + (t : ℝ) * p.1.2.1.1 = p.1.2.1.1 := by ring
      have hy01 : p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1 := by
        rcases hy with h | h
        · dsimp only at h
          have ht0 : (t : ℝ) = 0 := by nlinarith [t.2.1, t.2.2, p.1.2.2.2.1]
          left; nlinarith
        · dsimp only at h
          have ht0 : (t : ℝ) = 0 := by nlinarith [t.2.1, t.2.2, p.1.2.2.2.2]
          right; nlinarith
      exact p.2 ⟨by dsimp only at hx; rw [hxeq] at hx; exact hx, hy01⟩
    · by_cases ht0 : (t : ℝ) = 0
      · have hpt : ∀ q : StaircaseRegPt, q.1 = p.1 → staircaseRegMk q ∈ S :=
          fun q hq ↦ (congrArg staircaseRegMk (Subtype.ext hq)).symm ▸ hpS
        have hxeq : (1 - (t : ℝ)) * p.1.2.1.1 + (t : ℝ) * p.1.2.1.1 = p.1.2.1.1 := by ring
        have hyeq : (1 - (t : ℝ)) * p.1.2.2.1 + (t : ℝ) * (1 / 2) = p.1.2.2.1 := by rw [ht0]; ring
        exact hpt _ (spt_ext hp1.symm hxeq hyeq)
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        refine hS _ rfl ⟨by dsimp only; nlinarith [p.1.2.2.2.1, t.2.2],
          by dsimp only; nlinarith [p.1.2.2.2.2, t.2.2]⟩ ?_
        rw [mem_loopCompl_iff]
        have hxeq : (1 - (t : ℝ)) * p.1.2.1.1 + (t : ℝ) * p.1.2.1.1 = p.1.2.1.1 := by ring
        simpa [hxeq] using hx_av
  have hconv_lt : ∀ {a b c : ℝ} (t : I), a < c → b < c → (1 - (t : ℝ)) * a + (t : ℝ) * b < c := by
    intro a b c t ha hb
    by_cases ht : (t : ℝ) = 0
    · rw [ht]; linarith
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      nlinarith [t.2.2]
  have hconv_gt : ∀ {a b c : ℝ} (t : I), c < a → c < b → c < (1 - (t : ℝ)) * a + (t : ℝ) * b := by
    intro a b c t ha hb
    by_cases ht : (t : ℝ) = 0
    · rw [ht]; linarith
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      nlinarith [t.2.2]
  have hhoriz : JoinedIn S
      (staircaseRegMk ⟨(n, p.1.2.1, ⟨1 / 2, by norm_num, by norm_num⟩),
        hnv_mid p.1.2.1.1 p.1.2.1.2⟩) (stepCenter n) := by
    have hx_av : ¬ (Even n ∧ p.1.2.1.1 = 1 / 2) ∧ ¬ (Odd n ∧ p.1.2.1.1 = 3 / 2) := by
      have := (mem_loopCompl_iff p).mp hpl; rwa [hp1] at this
    rcases Int.even_or_odd n with hev | hodd
    · have hne : p.1.2.1.1 ≠ 1 / 2 := fun h ↦ hx_av.1 ⟨hev, h⟩
      have hnotodd : ¬ Odd n := Int.not_odd_iff_even.mpr hev
      by_cases hgt : 1 / 2 < p.1.2.1.1
      · exact hseg_yhalf p.1.2.1.1 1 p.1.2.1.2 (by norm_num) fun t ↦
          ⟨fun ⟨_, h⟩ ↦ ne_of_gt (hconv_gt t hgt (by norm_num)) h, fun ⟨ho, _⟩ ↦ hnotodd ho⟩
      · have hlt : p.1.2.1.1 < 1 / 2 := lt_of_le_of_ne (not_lt.mp hgt) hne
        have j1 := hseg_yhalf p.1.2.1.1 0 p.1.2.1.2 (by norm_num) fun t ↦
          ⟨fun ⟨_, h⟩ ↦ ne_of_lt (hconv_lt t hlt (by norm_num)) h, fun ⟨ho, _⟩ ↦ hnotodd ho⟩
        have h02 : staircaseRegMk ⟨(n, ⟨0, by norm_num, by norm_num⟩,
            ⟨1 / 2, by norm_num, by norm_num⟩), hnv_mid 0 (by norm_num)⟩ =
          staircaseRegMk ⟨(n, ⟨2, by norm_num, by norm_num⟩,
            ⟨1 / 2, by norm_num, by norm_num⟩), hnv_mid 2 (by norm_num)⟩ :=
          mk_rel_reg (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        have j2 := hseg_yhalf 2 1 (by norm_num) (by norm_num) fun t ↦
          ⟨fun ⟨_, h⟩ ↦ ne_of_gt (hconv_gt t (by norm_num) (by norm_num)) h,
            fun ⟨ho, _⟩ ↦ hnotodd ho⟩
        exact j1.trans (h02 ▸ j2)
    · have hne : p.1.2.1.1 ≠ 3 / 2 := fun h ↦ hx_av.2 ⟨hodd, h⟩
      have hnotev : ¬ Even n := Int.not_even_iff_odd.mpr hodd
      by_cases hlt : p.1.2.1.1 < 3 / 2
      · exact hseg_yhalf p.1.2.1.1 1 p.1.2.1.2 (by norm_num) fun t ↦
          ⟨fun ⟨he, _⟩ ↦ hnotev he, fun ⟨_, h⟩ ↦ ne_of_lt (hconv_lt t hlt (by norm_num)) h⟩
      · have hgt : 3 / 2 < p.1.2.1.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have j1 := hseg_yhalf p.1.2.1.1 2 p.1.2.1.2 (by norm_num) fun t ↦
          ⟨fun ⟨he, _⟩ ↦ hnotev he, fun ⟨_, h⟩ ↦ ne_of_gt (hconv_gt t hgt (by norm_num)) h⟩
        have h20 : staircaseRegMk ⟨(n, ⟨2, by norm_num, by norm_num⟩,
            ⟨1 / 2, by norm_num, by norm_num⟩), hnv_mid 2 (by norm_num)⟩ =
          staircaseRegMk ⟨(n, ⟨0, by norm_num, by norm_num⟩,
            ⟨1 / 2, by norm_num, by norm_num⟩), hnv_mid 0 (by norm_num)⟩ := by
          symm; exact mk_rel_reg (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        have j2 := hseg_yhalf 0 1 (by norm_num) (by norm_num) fun t ↦
          ⟨fun ⟨he, _⟩ ↦ hnotev he,
            fun ⟨_, h⟩ ↦ ne_of_lt (hconv_lt t (by norm_num) (by norm_num)) h⟩
        exact j1.trans (h20 ▸ j2)
  exact hto_half.trans hhoriz

/-- Connect `stepCenter n` to `stepCenter (n + 1)` via `x = 3/4` on step `n` and `x = 7/4` on
step `n + 1`, staying entirely in `loopCompl` and in steps `n` and `n + 1`. -/
private lemma joinedIn_stepCenter_succ {S : Set InfiniteStaircaseRegular} (n : ℤ)
    (hSn : ∀ p : StaircaseRegPt, p.1.1 = n → p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 →
      staircaseRegMk p ∈ loopCompl → staircaseRegMk p ∈ S)
    (hSn1 : ∀ p : StaircaseRegPt, p.1.1 = n + 1 → p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 →
      staircaseRegMk p ∈ loopCompl → staircaseRegMk p ∈ S)
    (hseam : staircaseRegMk ⟨(n, ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩),
      fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> norm_num at h⟩ ∈ S) :
    JoinedIn S (stepCenter n) (stepCenter (n + 1)) := by
  have hnv1 : ¬ isStaircaseVertexPt
      (n, ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩) :=
    fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> norm_num at h
  have hnv2 : ¬ isStaircaseVertexPt
      (n + 1, ⟨7 / 4, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩) :=
    fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> norm_num at h
  have h1 : JoinedIn S (staircaseRegMk ⟨(n, ⟨3 / 4, by norm_num, by norm_num⟩,
      ⟨1, by norm_num, by norm_num⟩), hnv1⟩) (stepCenter n) :=
    joinedIn_step_to_center n hSn rfl
      ((mem_loopCompl_iff _).mpr ⟨fun ⟨_, h⟩ ↦ by norm_num at h, fun ⟨_, h⟩ ↦ by norm_num at h⟩)
      hseam
  have heq : staircaseRegMk ⟨(n, ⟨3 / 4, by norm_num, by norm_num⟩,
      ⟨1, by norm_num, by norm_num⟩), hnv1⟩ =
    staircaseRegMk ⟨(n + 1, ⟨7 / 4, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩), hnv2⟩ :=
    mk_rel_reg (Or.inr (Or.inl ⟨rfl, rfl, by norm_num, rfl, by norm_num⟩))
  have h2 : JoinedIn S (staircaseRegMk ⟨(n + 1, ⟨7 / 4, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩), hnv2⟩) (stepCenter (n + 1)) :=
    joinedIn_step_to_center (n + 1) hSn1 rfl
      ((mem_loopCompl_iff _).mpr ⟨fun ⟨_, h⟩ ↦ by norm_num at h, fun ⟨_, h⟩ ↦ by norm_num at h⟩)
      (heq ▸ hseam)
  exact h1.symm.trans (heq ▸ h2)

private lemma isPathConnected_loopCompl : IsPathConnected loopCompl := by
  refine ⟨stepCenter 0, stepCenter_mem_loopCompl 0, fun q hq ↦ ?_⟩
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  have hto : JoinedIn loopCompl (staircaseRegMk p) (stepCenter p.1.1) :=
    joinedIn_step_to_center p.1.1 (fun _ _ _ h ↦ h) rfl hq hq
  have hstep : ∀ n : ℤ, JoinedIn loopCompl (stepCenter n) (stepCenter (n + 1)) := fun n ↦
    joinedIn_stepCenter_succ n (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h)
      ((mem_loopCompl_iff _).mpr ⟨fun ⟨_, h⟩ ↦ by norm_num at h, fun ⟨_, h⟩ ↦ by norm_num at h⟩)
  have hchain : ∀ n : ℤ, JoinedIn loopCompl (stepCenter 0) (stepCenter n) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => exact JoinedIn.refl (stepCenter_mem_loopCompl 0)
    | succ k ih => exact ih.trans (hstep k)
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at h
      exact ih.trans h.symm
  exact (hchain p.1.1).trans hto.symm

/-- `loopCompl` is dense in `InfiniteStaircaseRegular`. -/
private lemma dense_loopCompl : Dense loopCompl := by
  intro q
  by_cases hq : q ∈ loopCompl
  · exact subset_closure hq
  · obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
    have hloop : staircaseRegMk p ∈ ⋃ k : ℤ, (verticalCoreLoop k).image := by
      simpa [loopCompl] using hq
    have hx_val : p.1.2.1.1 = 1 / 2 ∨ p.1.2.1.1 = 3 / 2 := by
      rcases (mem_iUnion_verticalCoreLoop_iff p).mp hloop with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    rw [mem_closure_iff_nhds]
    intro U hU
    have hle5 : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 5) ≤ 1 / 5 := fun n ↦
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    let f : ℕ → StaircaseRegPt := fun n ↦
      ⟨(p.1.1, ⟨p.1.2.1.1 + 1 / ((n : ℝ) + 5),
        ⟨by rcases hx_val with h | h <;> positivity,
          by have := hle5 n; rcases hx_val with h | h <;> linarith⟩⟩, p.1.2.2),
        fun ⟨hx, _⟩ ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
          have := hle5 n
          rcases hx_val with h | h <;> rcases hx with hx | hx | hx <;> linarith⟩
    have hf_tend : Tendsto (fun n ↦ staircaseRegMk (f n)) atTop (𝓝 (staircaseRegMk p)) := by
      refine isQuotientMap_staircaseRegMk.continuous.continuousAt.tendsto.comp ?_
      rw [tendsto_subtype_rng]
      have hxt : Tendsto (fun n : ℕ ↦ (f n).1.2.1.1) atTop (𝓝 p.1.2.1.1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 4)
          refine this.congr fun n ↦ ?_; dsimp only [Function.comp_apply]; push_cast; ring_nf
        simpa [f] using tendsto_const_nhds.add h0
      have hxt' : Tendsto (fun n : ℕ ↦ (f n).1.2.1) atTop (𝓝 p.1.2.1) := by
        rw [tendsto_subtype_rng]; exact hxt
      exact tendsto_const_nhds.prodMk_nhds (hxt'.prodMk_nhds tendsto_const_nhds)
    obtain ⟨N, hN⟩ := (hf_tend.eventually hU).exists
    refine ⟨staircaseRegMk (f N), hN, (mem_loopCompl_iff (f N)).mpr ?_⟩
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 5) := by positivity
    have := hle5 N
    constructor <;> rintro ⟨_, hx⟩ <;> dsimp [f] at hx <;> rcases hx_val with h | h <;> linarith

private lemma noncompactSurfaceGenus_infiniteStaircaseRegular :
    TopologicalSpace.noncompactSurfaceGenus InfiniteStaircaseRegular = ⊤ := by
  rw [TopologicalSpace.noncompactSurfaceGenus_def, eq_top_iff]
  refine le_of_forall_lt fun r hr ↦ ?_; lift r to ℕ using hr.ne_top
  refine lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self r))
    (le_iSup₂ (f := fun (n : ℕ) (_ : ∃ γ : Fin n →
      TopologicalSpace.EmbeddedSimpleLoop InfiniteStaircaseRegular,
      TopologicalSpace.IsNonseparatingLoopFamily γ) ↦ (n : ℕ∞)) (r + 1) ?_)
  refine ⟨fun i : Fin (r + 1) ↦ verticalCoreLoop (i : ℤ), ⟨fun i j hij ↦ ?_, ?_⟩⟩
  · have hne : (i : ℤ) ≠ (j : ℤ) := fun h ↦ hij (Fin.ext (by omega))
    exact ⟨verticalCoreLoop_disjoint hne, verticalCoreLoop_not_isotopic hne⟩
  · refine isPathConnected_loopCompl.isConnected.isPreconnected.subset_closure ?_
      (fun q _ ↦ dense_loopCompl q)
    intro q hq hmem; obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hmem
    exact hq (Set.mem_iUnion.mpr ⟨(i : ℤ), hi⟩)

/-! ### 4. Path-Connectedness of `(staircaseCompactK m)ᶜ ∩ loopCompl` and Unique Non-Planar End -/

private lemma mem_compl_compactK_and_loopCompl_of_vertDist_lt (m : ℕ) {p : StaircaseRegPt}
    (h : vertDist p.1 < exhaustDelta m) :
    staircaseRegMk p ∈ (staircaseCompactK m)ᶜ ∩ loopCompl := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p', ⟨_, hge⟩, hp'⟩; have := vertDist_eq_of_mk_eq hp'; linarith
  · intro hloop; have := vertDist_ge_half_of_mem_loops hloop; have := exhaustDelta_le m; linarith

private lemma vertDist_lt_of_corner_box {δ : ℝ} (n : ℤ)
    {vx vy x y : ℝ} (hvx : vx = 0 ∨ vx = 1 ∨ vx = 2) (hvy : vy = 0 ∨ vy = 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hdx : |x - vx| < δ) (hdy : |y - vy| < δ) :
    vertDist (n, ⟨x, hx⟩, ⟨y, hy⟩) < δ := by
  unfold vertDist
  have h1 : min (min |x| |x - 1|) |x - 2| < δ := by
    rcases hvx with rfl | rfl | rfl
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by simpa using hdx)
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) hdx
    · exact lt_of_le_of_lt (min_le_right _ _) hdx
  have h2 : min |y| |y - 1| < δ := by
    rcases hvy with rfl | rfl
    · exact lt_of_le_of_lt (min_le_left _ _) (by simpa using hdy)
    · exact lt_of_le_of_lt (min_le_right _ _) hdy
  exact max_lt h1 h2

private lemma not_vert_of_corner_box {δ : ℝ} (hδ : δ ≤ 1 / 8) (n : ℤ)
    {vx vy x y : ℝ} (hvx : vx = 0 ∨ vx = 1 ∨ vx = 2) (hvy : vy = 0 ∨ vy = 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hdx : |x - vx| < δ) (hdy : |y - vy| < δ) (hne : x ≠ vx ∨ y ≠ vy) :
    ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨y, hy⟩) := by
  rintro ⟨hx012, hy01⟩
  have hxeq : x = vx := by
    rw [abs_lt] at hdx
    rcases hvx with rfl | rfl | rfl <;> rcases hx012 with h | h | h <;> linarith
  have hyeq : y = vy := by
    rw [abs_lt] at hdy
    rcases hvy with rfl | rfl <;> rcases hy01 with h | h <;> linarith
  rcases hne with h | h <;> exact h (by assumption)

/-- Any two non-vertex points in the same `δ`-corner box `(vx, vy)` of step `n` are joined by a
path staying strictly inside `{q | vertDist q < δ} ⊆ (staircaseCompactK m)ᶜ ∩ loopCompl`. -/
private lemma joinedIn_corner_box (m : ℕ) (n : ℤ) {vx vy : ℝ}
    (hvx : vx = 0 ∨ vx = 1 ∨ vx = 2) (hvy : vy = 0 ∨ vy = 1)
    (x₀ y₀ x₁ y₁ : ℝ) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 2) (hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 2) (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hdx₀ : |x₀ - vx| < exhaustDelta m) (hdy₀ : |y₀ - vy| < exhaustDelta m)
    (hdx₁ : |x₁ - vx| < exhaustDelta m) (hdy₁ : |y₁ - vy| < exhaustDelta m)
    (hp₀ : ¬ isStaircaseVertexPt (n, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩))
    (hp₁ : ¬ isStaircaseVertexPt (n, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩)) :
    JoinedIn ((staircaseCompactK m)ᶜ ∩ loopCompl)
      (staircaseRegMk ⟨(n, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩), hp₀⟩)
      (staircaseRegMk ⟨(n, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩), hp₁⟩) := by
  set δ := exhaustDelta m
  have hδpos : 0 < δ := exhaustDelta_pos m
  have hδle : δ ≤ 1 / 8 := exhaustDelta_le m
  set ε := δ / 2 with hε_def
  have hεpos : 0 < ε := by linarith
  have hεlt : ε < δ := by linarith
  let xw : ℝ := if vx = 2 then 2 - ε else vx + ε
  let yw : ℝ := if vy = 1 then 1 - ε else ε
  have hxw_mem : xw ∈ Set.Icc (0 : ℝ) 2 := by
    rcases hvx with rfl | rfl | rfl <;> simp only [xw] <;> norm_num <;> constructor <;> linarith
  have hyw_mem : yw ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hvy with rfl | rfl <;> simp only [yw] <;> norm_num <;> constructor <;> linarith
  have hxw_dist : |xw - vx| < δ := by
    rcases hvx with rfl | rfl | rfl <;> simp only [xw] <;> norm_num <;>
      rw [abs_lt] <;> constructor <;> linarith
  have hyw_dist : |yw - vy| < δ := by
    rcases hvy with rfl | rfl <;> simp only [yw] <;> norm_num <;>
      rw [abs_lt] <;> constructor <;> linarith
  have hxw_ne : xw ≠ vx := by
    rcases hvx with rfl | rfl | rfl <;> simp only [xw] <;> norm_num <;> linarith
  have hyw_ne : yw ≠ vy := by
    rcases hvy with rfl | rfl <;> simp only [yw] <;> norm_num <;> linarith
  have hnw : ¬ isStaircaseVertexPt (n, ⟨xw, hxw_mem⟩, ⟨yw, hyw_mem⟩) :=
    not_vert_of_corner_box hδle n hvx hvy hxw_mem hyw_mem hxw_dist hyw_dist (Or.inl hxw_ne)
  have hconv_abs : ∀ v a b : ℝ, |a - v| < δ → |b - v| < δ → ∀ t : I,
      |(1 - (t : ℝ)) * a + (t : ℝ) * b - v| < δ := fun v a b ha hb t ↦ by
    rw [abs_lt] at ha hb ⊢
    by_cases ht : (t : ℝ) = 0
    · rw [ht]; constructor <;> linarith
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      constructor <;> nlinarith [t.2.2]
  have hto_w : ∀ x y : ℝ, (hx : x ∈ Set.Icc (0 : ℝ) 2) → (hy : y ∈ Set.Icc (0 : ℝ) 1) →
      |x - vx| < δ → |y - vy| < δ →
      (hp : ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨y, hy⟩)) →
      JoinedIn ((staircaseCompactK m)ᶜ ∩ loopCompl)
        (staircaseRegMk ⟨(n, ⟨x, hx⟩, ⟨y, hy⟩), hp⟩)
        (staircaseRegMk ⟨(n, ⟨xw, hxw_mem⟩, ⟨yw, hyw_mem⟩), hnw⟩) := fun x y hx hy hdx hdy hp ↦ by
    by_cases hxv : x ≠ vx
    · have hmid_nv : ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨yw, hyw_mem⟩) :=
        not_vert_of_corner_box hδle n hvx hvy hx hyw_mem hdx hyw_dist (Or.inl hxv)
      have s1 := joinedIn_step_seg n hx hx hy hyw_mem
        (fun t ↦ not_vert_of_corner_box hδle n hvx hvy _ _ (hconv_abs vx x x hdx hdx t)
          (hconv_abs vy y yw hdy hyw_dist t) (Or.inl (by ring_nf; exact hxv)))
        (fun t ↦ mem_compl_compactK_and_loopCompl_of_vertDist_lt m
          (vertDist_lt_of_corner_box n hvx hvy _ _ (hconv_abs vx x x hdx hdx t)
            (hconv_abs vy y yw hdy hyw_dist t))) hp hmid_nv
      have s2 := joinedIn_step_seg n hx hxw_mem hyw_mem hyw_mem
        (fun t ↦ not_vert_of_corner_box hδle n hvx hvy _ _ (hconv_abs vx x xw hdx hxw_dist t)
          (hconv_abs vy yw yw hyw_dist hyw_dist t) (Or.inr (by ring_nf; exact hyw_ne)))
        (fun t ↦ mem_compl_compactK_and_loopCompl_of_vertDist_lt m
          (vertDist_lt_of_corner_box n hvx hvy _ _ (hconv_abs vx x xw hdx hxw_dist t)
            (hconv_abs vy yw yw hyw_dist hyw_dist t))) hmid_nv hnw
      exact s1.trans s2
    · push Not at hxv
      have hyv : y ≠ vy := fun hy' ↦ hp ⟨hxv ▸ hvx, hy' ▸ hvy⟩
      have hmid_nv : ¬ isStaircaseVertexPt (n, ⟨xw, hxw_mem⟩, ⟨y, hy⟩) :=
        not_vert_of_corner_box hδle n hvx hvy hxw_mem hy hxw_dist hdy (Or.inl hxw_ne)
      have s1 := joinedIn_step_seg n hx hxw_mem hy hy
        (fun t ↦ not_vert_of_corner_box hδle n hvx hvy _ _ (hconv_abs vx x xw hdx hxw_dist t)
          (hconv_abs vy y y hdy hdy t) (Or.inr (by ring_nf; exact hyv)))
        (fun t ↦ mem_compl_compactK_and_loopCompl_of_vertDist_lt m
          (vertDist_lt_of_corner_box n hvx hvy _ _ (hconv_abs vx x xw hdx hxw_dist t)
            (hconv_abs vy y y hdy hdy t))) hp hmid_nv
      have s2 := joinedIn_step_seg n hxw_mem hxw_mem hy hyw_mem
        (fun t ↦ not_vert_of_corner_box hδle n hvx hvy _ _ (hconv_abs vx xw xw hxw_dist hxw_dist t)
          (hconv_abs vy y yw hdy hyw_dist t) (Or.inl (by ring_nf; exact hxw_ne)))
        (fun t ↦ mem_compl_compactK_and_loopCompl_of_vertDist_lt m
          (vertDist_lt_of_corner_box n hvx hvy _ _ (hconv_abs vx xw xw hxw_dist hxw_dist t)
            (hconv_abs vy y yw hdy hyw_dist t))) hmid_nv hnw
      exact s1.trans s2
  exact (hto_w x₀ y₀ hx₀ hy₀ hdx₀ hdy₀ hp₀).trans (hto_w x₁ y₁ hx₁ hy₁ hdx₁ hdy₁ hp₁).symm

/-- Every point of step `n` with `|n| ≥ m + 2` lies outside `staircaseCompactK m`. -/
private lemma mem_compl_compactK_of_step_ge (m : ℕ) {p : StaircaseRegPt}
    (hn : (m : ℤ) + 2 ≤ |p.1.1|) :
    staircaseRegMk p ∈ (staircaseCompactK m)ᶜ := by
  rintro ⟨p', ⟨hp'1, _⟩, hmk⟩
  have h1 := abs_le.mp hp'1
  rcases staircaseRegMk_eq_iff.mp hmk with heq | hr | hr
  · rw [heq] at h1; have := abs_le.mpr h1; omega
  · rcases generalizedStaircaseRel_iff.mp hr with
        ⟨h, _, _, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;>
      (have : |p.1.1| ≤ (m : ℤ) + 1 := abs_le.mpr ⟨by omega, by omega⟩; omega)
  · rcases generalizedStaircaseRel_iff.mp hr with
        ⟨h, _, _, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;>
      (have : |p.1.1| ≤ (m : ℤ) + 1 := abs_le.mpr ⟨by omega, by omega⟩; omega)

/-- `(staircaseCompactK m)ᶜ ∩ loopCompl` is path-connected for every `m : ℕ`. -/
private lemma isPathConnected_compl_compactK_inter_loopCompl (m : ℕ) :
    IsPathConnected ((staircaseCompactK m)ᶜ ∩ loopCompl) := by
  set S := (staircaseCompactK m)ᶜ ∩ loopCompl
  set δ := exhaustDelta m
  have hδpos : 0 < δ := exhaustDelta_pos m
  have hδle : δ ≤ 1 / 8 := exhaustDelta_le m
  set ε := δ / 2 with hε_def
  have hεpos : 0 < ε := by linarith
  have hεlt : ε < δ := by linarith
  have hεa : |ε| < δ := by rw [abs_of_pos hεpos]; exact hεlt
  have hεn : |-ε| < δ := by simpa [abs_neg] using hεa
  have h0δ : |(0 : ℝ)| < δ := by simpa using hδpos
  have hbase_mem : stepCenter ((m : ℤ) + 2) ∈ S :=
    ⟨mem_compl_compactK_of_step_ge m (by dsimp only; rw [abs_of_nonneg (by omega)]),
      stepCenter_mem_loopCompl _⟩
  have hstep_ge_join : ∀ n : ℤ, (m : ℤ) + 2 ≤ n →
      JoinedIn S (stepCenter n) (stepCenter ((m : ℤ) + 2)) := fun n hn ↦ by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    have hnk : n = (m : ℤ) + 2 + k := by omega
    subst hnk; clear hn hk
    induction k with
    | zero => simpa using JoinedIn.refl hbase_mem
    | succ k ih =>
      have hsucc : JoinedIn S (stepCenter ((m : ℤ) + 2 + k))
          (stepCenter ((m : ℤ) + 2 + k + 1)) :=
        joinedIn_stepCenter_succ ((m : ℤ) + 2 + k)
          (fun p hp1 _ hpl ↦ ⟨mem_compl_compactK_of_step_ge m (by
            rw [hp1, abs_of_nonneg (by omega)]; omega), hpl⟩)
          (fun p hp1 _ hpl ↦ ⟨mem_compl_compactK_of_step_ge m (by
            rw [hp1, abs_of_nonneg (by omega)]; omega), hpl⟩)
          ⟨mem_compl_compactK_of_step_ge m (by dsimp only; rw [abs_of_nonneg (by omega)]; omega),
            (mem_loopCompl_iff _).mpr
              ⟨fun ⟨_, h⟩ ↦ by norm_num at h, fun ⟨_, h⟩ ↦ by norm_num at h⟩⟩
      rw [show (m : ℤ) + 2 + ↑(k + 1) = (m : ℤ) + 2 + k + 1 by push_cast; ring]
      exact hsucc.symm.trans ih
  have hpt_ge_join : ∀ p : StaircaseRegPt, (m : ℤ) + 2 ≤ p.1.1 → staircaseRegMk p ∈ loopCompl →
      JoinedIn S (staircaseRegMk p) (stepCenter ((m : ℤ) + 2)) := fun p hn hpl ↦
    (joinedIn_step_to_center (S := S) p.1.1
      (fun p' hp1 _ hpl' ↦ ⟨mem_compl_compactK_of_step_ge m (by
        rw [hp1, abs_of_nonneg (by omega)]; omega), hpl'⟩)
      rfl hpl
      ⟨mem_compl_compactK_of_step_ge m (by rw [abs_of_nonneg (by omega)]; omega), hpl⟩).trans
      (hstep_ge_join p.1.1 hn)
  have nvE : ∀ n : ℤ, ∀ (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 2) (hy : y ∈ Set.Icc (0 : ℝ) 1),
      (x = ε ∨ x = 1 + ε ∨ x = 1 - ε ∨ x = 2 - ε ∨ y = ε ∨ y = 1 - ε) →
      ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨y, hy⟩) := fun _ x y _ _ h ⟨h1, h2⟩ ↦ by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (rcases h1 with h | h | h <;> linarith) | (rcases h2 with h | h <;> linarith)
  have h00 : ∀ n, ¬ isStaircaseVertexPt
      (n, ⟨ε, by linarith, by linarith⟩, ⟨0, by norm_num, by norm_num⟩) :=
    fun n ↦ nvE n _ _ _ _ (Or.inl rfl)
  have h01 : ∀ n, ¬ isStaircaseVertexPt
      (n, ⟨ε, by linarith, by linarith⟩, ⟨1, by norm_num, by norm_num⟩) :=
    fun n ↦ nvE n _ _ _ _ (Or.inl rfl)
  let pt00 : ℤ → InfiniteStaircaseRegular := fun n ↦
    staircaseRegMk ⟨(n, ⟨ε, by linarith, by linarith⟩, ⟨0, by norm_num, by norm_num⟩), h00 n⟩
  let pt01 : ℤ → InfiniteStaircaseRegular := fun n ↦
    staircaseRegMk ⟨(n, ⟨ε, by linarith, by linarith⟩, ⟨1, by norm_num, by norm_num⟩), h01 n⟩
  have hcb := joinedIn_corner_box m
  let h0 : ∀ n x y hx hy, x = ε → ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨y, hy⟩) :=
    fun n x y hx hy h ↦ nvE n x y hx hy (Or.inl h)
  let h1p : ∀ n x y hx hy, x = 1 + ε → ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨y, hy⟩) :=
    fun n x y hx hy h ↦ nvE n x y hx hy (Or.inr (Or.inl h))
  let h1m : ∀ n x y hx hy, x = 1 - ε → ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨y, hy⟩) :=
    fun n x y hx hy h ↦ nvE n x y hx hy (Or.inr (Or.inr (Or.inl h)))
  let h2m : ∀ n x y hx hy, x = 2 - ε → ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨y, hy⟩) :=
    fun n x y hx hy h ↦ nvE n x y hx hy (Or.inr (Or.inr (Or.inr (Or.inl h))))
  let hy0 : ∀ n x y hx hy, y = ε → ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨y, hy⟩) :=
    fun n x y hx hy h ↦ nvE n x y hx hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  let hy1 : ∀ n x y hx hy, y = 1 - ε → ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨y, hy⟩) :=
    fun n x y hx hy h ↦ nvE n x y hx hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hpt00_step : ∀ n : ℤ, JoinedIn S (pt00 n) (pt00 (n + 2)) := fun n ↦ by
    have e1 : pt00 n = staircaseRegMk ⟨(n + 1, ⟨1 + ε, by linarith, by linarith⟩,
        ⟨1, by norm_num, by norm_num⟩), h1p _ _ _ _ _ rfl⟩ :=
      (mk_rel_reg (Or.inr (Or.inr ⟨rfl, rfl, by linarith, by dsimp only; omega, by ring⟩))).symm
    have j1 := hcb (n + 1) (Or.inr (Or.inl rfl)) (Or.inr rfl) (1 + ε) 1 (1 - ε) 1
      ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by simpa using hεa) (by simpa using h0δ)
      (by simpa using hεn) (by simpa using h0δ) (h1p _ _ _ _ _ rfl) (h1m _ _ _ _ _ rfl)
    have e2 : staircaseRegMk ⟨(n + 1, ⟨1 - ε, by linarith, by linarith⟩,
        ⟨1, by norm_num, by norm_num⟩), h1m _ _ _ _ _ rfl⟩ = staircaseRegMk
      ⟨(n + 2, ⟨2 - ε, by linarith, by linarith⟩, ⟨0, by norm_num, by norm_num⟩),
        h2m _ _ _ _ _ rfl⟩ :=
      mk_rel_reg (Or.inr (Or.inl ⟨rfl, rfl, by linarith, by dsimp only; omega, by ring⟩))
    have j2 := hcb (n + 2) (Or.inr (Or.inr rfl)) (Or.inl rfl) (2 - ε) 0 2 ε
      ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by simpa using hεn) (by simpa using h0δ)
      (by simpa using h0δ) (by simpa using hεa) (h2m _ _ _ _ _ rfl) (hy0 _ _ _ _ _ rfl)
    have e3 : staircaseRegMk ⟨(n + 2, ⟨2, by norm_num, by norm_num⟩,
        ⟨ε, by linarith, by linarith⟩), hy0 _ _ _ _ _ rfl⟩ = staircaseRegMk
      ⟨(n + 2, ⟨0, by norm_num, by norm_num⟩, ⟨ε, by linarith, by linarith⟩),
        hy0 _ _ _ _ _ rfl⟩ := by symm; exact mk_rel_reg (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    have j3 := hcb (n + 2) (Or.inl rfl) (Or.inl rfl) 0 ε ε 0
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by simpa using h0δ) (by simpa using hεa)
      (by simpa using hεa) (by simpa using h0δ) (hy0 _ _ _ _ _ rfl) (h00 (n + 2))
    exact ((e1 ▸ j1).trans (e2 ▸ j2)).trans (e3 ▸ j3)
  have hpt01_step : ∀ n : ℤ, JoinedIn S (pt01 n) (pt01 (n + 2)) := fun n ↦ by
    have e1 : pt01 n = staircaseRegMk ⟨(n + 1, ⟨1 + ε, by linarith, by linarith⟩,
        ⟨0, by norm_num, by norm_num⟩), h1p _ _ _ _ _ rfl⟩ :=
      mk_rel_reg (Or.inr (Or.inl ⟨rfl, rfl, by linarith, rfl, by ring⟩))
    have j1 := hcb (n + 1) (Or.inr (Or.inl rfl)) (Or.inl rfl) (1 + ε) 0 (1 - ε) 0
      ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by simpa using hεa) (by simpa using h0δ)
      (by simpa using hεn) (by simpa using h0δ) (h1p _ _ _ _ _ rfl) (h1m _ _ _ _ _ rfl)
    have e2 : staircaseRegMk ⟨(n + 1, ⟨1 - ε, by linarith, by linarith⟩,
        ⟨0, by norm_num, by norm_num⟩), h1m _ _ _ _ _ rfl⟩ = staircaseRegMk
      ⟨(n + 2, ⟨2 - ε, by linarith, by linarith⟩, ⟨1, by norm_num, by norm_num⟩),
        h2m _ _ _ _ _ rfl⟩ :=
      (mk_rel_reg (Or.inr (Or.inr ⟨rfl, rfl, by linarith, by dsimp only; omega, by ring⟩))).symm
    have j2 := hcb (n + 2) (Or.inr (Or.inr rfl)) (Or.inr rfl) (2 - ε) 1 2 (1 - ε)
      ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by simpa using hεn) (by simpa using h0δ)
      (by simpa using h0δ) (by simpa using hεn) (h2m _ _ _ _ _ rfl) (hy1 _ _ _ _ _ rfl)
    have e3 : staircaseRegMk ⟨(n + 2, ⟨2, by norm_num, by norm_num⟩,
        ⟨1 - ε, by linarith, by linarith⟩), hy1 _ _ _ _ _ rfl⟩ = staircaseRegMk
      ⟨(n + 2, ⟨0, by norm_num, by norm_num⟩, ⟨1 - ε, by linarith, by linarith⟩),
        hy1 _ _ _ _ _ rfl⟩ := by symm; exact mk_rel_reg (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    have j3 := hcb (n + 2) (Or.inl rfl) (Or.inr rfl) 0 (1 - ε) ε 1
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by simpa using h0δ) (by simpa using hεn) (by simpa using hεa)
      (by simpa using h0δ) (hy1 _ _ _ _ _ rfl) (h01 (n + 2))
    exact ((e1 ▸ j1).trans (e2 ▸ j2)).trans (e3 ▸ j3)
  have hspiral : ∀ (f : ℤ → InfiniteStaircaseRegular),
      (∀ n, f n ∈ S) → (∀ n, JoinedIn S (f n) (f (n + 2))) →
      (∀ n, (m : ℤ) + 2 ≤ n → JoinedIn S (f n) (stepCenter ((m : ℤ) + 2))) →
      ∀ n, JoinedIn S (f n) (stepCenter ((m : ℤ) + 2)) := fun f hf hst hge n ↦ by
    have hsh : ∀ k : ℕ, JoinedIn S (f n) (f (n + 2 * k)) := fun k ↦ by
      induction k with
      | zero => simpa using JoinedIn.refl (hf n)
      | succ k ih =>
        rw [show n + 2 * ↑(k + 1) = (n + 2 * k) + 2 by push_cast; ring]
        exact ih.trans (hst (n + 2 * k))
    let k : ℕ := ((m : ℤ) + 2 - n).toNat
    exact (hsh k).trans (hge (n + 2 * k) (by omega))
  have hpt00_mem : ∀ n, pt00 n ∈ S := fun n ↦ mem_compl_compactK_and_loopCompl_of_vertDist_lt m
    (vertDist_lt_of_corner_box n (Or.inl rfl) (Or.inl rfl) _ _ (by simpa using hεa)
      (by simpa using h0δ))
  have hpt01_mem : ∀ n, pt01 n ∈ S := fun n ↦ mem_compl_compactK_and_loopCompl_of_vertDist_lt m
    (vertDist_lt_of_corner_box n (Or.inl rfl) (Or.inr rfl) _ _ (by simpa using hεa)
      (by simpa using h0δ))
  have hpt00_join := hspiral pt00 hpt00_mem hpt00_step fun n hn ↦ hpt_ge_join _ hn
    ((mem_loopCompl_iff _).mpr ⟨fun ⟨_, h⟩ ↦ by linarith, fun ⟨_, h⟩ ↦ by linarith⟩)
  have hpt01_join := hspiral pt01 hpt01_mem hpt01_step fun n hn ↦ hpt_ge_join _ hn
    ((mem_loopCompl_iff _).mpr ⟨fun ⟨_, h⟩ ↦ by linarith, fun ⟨_, h⟩ ↦ by linarith⟩)
  have hdist_join : ∀ p : StaircaseRegPt, vertDist p.1 < δ →
      JoinedIn S (staircaseRegMk p) (stepCenter ((m : ℤ) + 2)) := fun p hdist ↦ by
    unfold vertDist at hdist
    have hx_lt := lt_of_le_of_lt (le_max_left _ _) hdist
    have hy_lt := lt_of_le_of_lt (le_max_right _ _) hdist
    simp only [min_lt_iff] at hx_lt hy_lt
    have hvx : |p.1.2.1.1 - 0| < δ ∨ |p.1.2.1.1 - 1| < δ ∨ |p.1.2.1.1 - 2| < δ := by
      rcases hx_lt with (h | h) | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hvy : |p.1.2.2.1 - 0| < δ ∨ |p.1.2.2.1 - 1| < δ :=
      hy_lt.imp (fun h ↦ by simpa using h) id
    let n := p.1.1
    rw [show p = ⟨(n, p.1.2.1, p.1.2.2), p.2⟩ from Subtype.ext (spt_ext rfl rfl rfl)]
    rcases hvx with hx0 | hx1 | hx2 <;> rcases hvy with hy0' | hy1'
    · exact (hcb n (Or.inl rfl) (Or.inl rfl) _ _ ε 0 _ _ _ _ hx0 hy0' (by simpa using hεa)
        (by simpa using h0δ) p.2 (h00 n)).trans (hpt00_join n)
    · exact (hcb n (Or.inl rfl) (Or.inr rfl) _ _ ε 1 _ _ _ _ hx0 hy1' (by simpa using hεa)
        (by simpa using h0δ) p.2 (h01 n)).trans (hpt01_join n)
    · have heq : staircaseRegMk ⟨(n, ⟨1 + ε, by linarith, by linarith⟩,
          ⟨0, by norm_num, by norm_num⟩), h1p _ _ _ _ _ rfl⟩ = pt01 (n - 1) :=
        (mk_rel_reg (Or.inr (Or.inl ⟨rfl, rfl, by linarith, by dsimp only; omega, by ring⟩))).symm
      exact (hcb n (Or.inr (Or.inl rfl)) (Or.inl rfl) _ _ (1 + ε) 0 _ _ _ _ hx1 hy0'
        (by simpa using hεa) (by simpa using h0δ) p.2 _).trans (heq ▸ hpt01_join (n - 1))
    · have heq : staircaseRegMk ⟨(n, ⟨1 + ε, by linarith, by linarith⟩,
          ⟨1, by norm_num, by norm_num⟩), h1p _ _ _ _ _ rfl⟩ = pt00 (n - 1) :=
        mk_rel_reg (Or.inr (Or.inr ⟨rfl, rfl, by linarith, rfl, by ring⟩))
      exact (hcb n (Or.inr (Or.inl rfl)) (Or.inr rfl) _ _ (1 + ε) 1 _ _ _ _ hx1 hy1'
        (by simpa using hεa) (by simpa using h0δ) p.2 _).trans (heq ▸ hpt00_join (n - 1))
    · have heq : staircaseRegMk ⟨(n, ⟨2, by norm_num, by norm_num⟩, ⟨ε, by linarith, by linarith⟩),
          hy0 _ _ _ _ _ rfl⟩ = staircaseRegMk ⟨(n, ⟨0, by norm_num, by norm_num⟩,
          ⟨ε, by linarith, by linarith⟩), hy0 _ _ _ _ _ rfl⟩ := by
        symm; exact mk_rel_reg (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      have j0 := (hcb n (Or.inl rfl) (Or.inl rfl) 0 ε ε 0 ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
        (by simpa using h0δ) (by simpa using hεa) (by simpa using hεa) (by simpa using h0δ)
        (hy0 _ _ _ _ _ rfl) (h00 n)).trans (hpt00_join n)
      exact (hcb n (Or.inr (Or.inr rfl)) (Or.inl rfl) _ _ 2 ε _ _ _ _ hx2 hy0'
        (by simpa using h0δ) (by simpa using hεa) p.2 _).trans (heq ▸ j0)
    · have heq : staircaseRegMk ⟨(n, ⟨2, by norm_num, by norm_num⟩,
          ⟨1 - ε, by linarith, by linarith⟩), hy1 _ _ _ _ _ rfl⟩ = staircaseRegMk
        ⟨(n, ⟨0, by norm_num, by norm_num⟩, ⟨1 - ε, by linarith, by linarith⟩),
          hy1 _ _ _ _ _ rfl⟩ := by symm; exact mk_rel_reg (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      have j0 := (hcb n (Or.inl rfl) (Or.inr rfl) 0 (1 - ε) ε 1 ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
        (by simpa using h0δ) (by simpa using hεn) (by simpa using hεa) (by simpa using h0δ)
        (hy1 _ _ _ _ _ rfl) (h01 n)).trans (hpt01_join n)
      exact (hcb n (Or.inr (Or.inr rfl)) (Or.inr rfl) _ _ 2 (1 - ε) _ _ _ _ hx2 hy1'
        (by simpa using h0δ) (by simpa using hεn) p.2 _).trans (heq ▸ j0)
  refine ⟨stepCenter ((m : ℤ) + 2), hbase_mem, fun q hq ↦ ?_⟩
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  by_cases hdist : vertDist p.1 < δ
  · exact (hdist_join p hdist).symm
  · push Not at hdist
    have hgt : (m : ℤ) < |p.1.1| := by
      by_contra hle; push Not at hle; exact hq.1 ⟨p, ⟨hle, hdist⟩, rfl⟩
    have hstepS : ∀ p' : StaircaseRegPt, p'.1.1 = p.1.1 → p'.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 →
        staircaseRegMk p' ∈ loopCompl → staircaseRegMk p' ∈ S := fun p' hp1 hyIoo hpl ↦ by
      refine ⟨fun ⟨p'', ⟨hp''1, _⟩, hmk⟩ ↦ ?_, hpl⟩
      rcases staircaseRegMk_eq_iff.mp hmk with heq | hr | hr
      · have h1 := congrArg Prod.fst heq; rw [h1, hp1] at hp''1; omega
      · rcases generalizedStaircaseRel_iff.mp hr with
            ⟨h1, _, _, _⟩ | ⟨_, hy0', _, _, _⟩ | ⟨_, hy0', _, _, _⟩ <;>
          first | (rw [h1, hp1] at hp''1; omega) | linarith [hyIoo.1]
      · rcases generalizedStaircaseRel_iff.mp hr with
            ⟨h1, _, _, _⟩ | ⟨hy1', _, _, _, _⟩ | ⟨hy1', _, _, _, _⟩ <;>
          first | (rw [← h1, hp1] at hp''1; omega) | linarith [hyIoo.2]
    let p0 : StaircaseRegPt :=
      ⟨(p.1.1, ⟨ε, by linarith, by linarith⟩, ⟨0, by norm_num, by norm_num⟩), h00 p.1.1⟩
    have j1 := joinedIn_step_to_center p.1.1 hstepS rfl hq.2 hq
    have j2 := joinedIn_step_to_center (p := p0) p.1.1 hstepS rfl
      ((mem_loopCompl_iff p0).mpr ⟨fun ⟨_, h⟩ ↦ by dsimp [p0] at h; linarith,
        fun ⟨_, h⟩ ↦ by dsimp [p0] at h; linarith⟩) (hpt00_mem p.1.1)
    exact ((j1.trans j2.symm).trans (hpt00_join p.1.1)).symm

private lemma isPreconnected_compl_compactK_diff {m : ℕ} {C : Set InfiniteStaircaseRegular}
    (hC : C ⊆ ⋃ k : ℤ, (verticalCoreLoop k).image) :
    IsPreconnected ((staircaseCompactK m)ᶜ \ C) := by
  have hsub : (staircaseCompactK m)ᶜ ∩ loopCompl ⊆ (staircaseCompactK m)ᶜ \ C :=
    fun q ⟨hqK, hql⟩ ↦ ⟨hqK, fun hqC ↦ hql (hC hqC)⟩
  have hopen : IsOpen (staircaseCompactK m)ᶜ :=
    (isCompact_staircaseCompactK m).isClosed.isOpen_compl
  have hcl : (staircaseCompactK m)ᶜ \ C ⊆ closure ((staircaseCompactK m)ᶜ ∩ loopCompl) := by
    intro q ⟨hqK, _⟩; rw [mem_closure_iff_nhds]; intro U hU
    obtain ⟨y, hyU, hyl⟩ := mem_closure_iff_nhds.mp (dense_loopCompl q)
      (U ∩ (staircaseCompactK m)ᶜ) (Filter.inter_mem hU (hopen.mem_nhds hqK))
    exact ⟨y, hyU.1, hyU.2, hyl⟩
  exact (isPathConnected_compl_compactK_inter_loopCompl m).isConnected.isPreconnected.subset_closure
    hsub hcl

private lemma isPreconnected_compl_staircaseCompactK (m : ℕ) :
    IsPreconnected (staircaseCompactK m)ᶜ := by
  simpa using isPreconnected_compl_compactK_diff (m := m) (Set.empty_subset _)

private lemma unique_endComponents_infiniteStaircaseRegular :
    Nonempty (Unique (TauCeti.EndComponents InfiniteStaircaseRegular)) := by
  have hsub : Subsingleton (TauCeti.EndComponents InfiniteStaircaseRegular) :=
    TopologicalSpace.subsingleton_endComponents_of_cofinal_compl fun L hL ↦ by
      obtain ⟨m, hm⟩ := exists_subset_staircaseCompactK hL
      exact ⟨staircaseCompactK m, isCompact_staircaseCompactK m, hm,
        isPreconnected_compl_staircaseCompactK m⟩
  let seq : TauCeti.EndSequence InfiniteStaircaseRegular :=
    { toFun := fun m ↦ (staircaseCompactK m)ᶜ
      exists_eq_connectedComponentIn' := fun m ↦ by
        have hmem : stepCenter ((m : ℤ) + 2) ∈ (staircaseCompactK m)ᶜ :=
          mem_compl_compactK_of_step_ge m (by dsimp only; rw [abs_of_nonneg (by omega)])
        refine ⟨staircaseCompactK m, isCompact_staircaseCompactK m,
          stepCenter ((m : ℤ) + 2), hmem, Set.Subset.antisymm
            ((isPreconnected_compl_staircaseCompactK m).subset_connectedComponentIn hmem
              (Set.Subset.refl _)) (connectedComponentIn_subset _ _)⟩
      antitone' := fun _ _ hmn ↦ Set.compl_subset_compl.mpr (staircaseCompactK_monotone hmn)
      eventually_disjoint' := fun L hL ↦ by
        obtain ⟨m, hm⟩ := exists_subset_staircaseCompactK hL
        exact Filter.eventually_atTop.mpr ⟨m, fun n hn ↦
          Disjoint.mono_right (hm.trans (staircaseCompactK_monotone hn)) disjoint_compl_left⟩ }
  exact ⟨{ default := TauCeti.EndComponents.mk seq, uniq := fun e ↦ hsub.elim e _ }⟩

/-- Pure point-set lemma: if `U` is preconnected, `V ⊆ U` is open, `C ⊆ V` is closed, and `V \ C`
is preconnected, then `U \ C` is preconnected. -/
private lemma isPreconnected_diff_of_open_subset {X : Type*} [TopologicalSpace X]
    {U V C : Set X} (hU : IsPreconnected U) (hVU : V ⊆ U) (hVo : IsOpen V)
    (hCc : IsClosed C) (hCV : C ⊆ V) (hVC : IsPreconnected (V \ C)) :
    IsPreconnected (U \ C) := by
  intro W₁ W₂ hW₁ hW₂ hcov hne₁ hne₂; by_contra hempty
  have hdisj : (U \ C) ∩ (W₁ ∩ W₂) = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
  have hsym : ∀ A B : Set X, IsOpen A → IsOpen B → U \ C ⊆ A ∪ B →
      ((U \ C) ∩ A).Nonempty → ((U \ C) ∩ B).Nonempty → (U \ C) ∩ (A ∩ B) = ∅ →
      (V \ C) ∩ B = ∅ → False := fun A B hA hB hc h1 h2 hd hB0 ↦ by
    obtain ⟨x, hxU, hx12⟩ := hU (A ∪ V) (B ∩ Cᶜ) (hA.union hVo) (hB.inter hCc.isOpen_compl)
      (fun y hy ↦ by
        by_cases hyC : y ∈ C
        · exact Or.inl (Or.inr (hCV hyC))
        · rcases hc ⟨hy, hyC⟩ with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨h, hyC⟩)
      (let ⟨y, hy, hy1⟩ := h1; ⟨y, hy.1, Or.inl hy1⟩)
      (let ⟨y, hy, hy2⟩ := h2; ⟨y, hy.1, hy2, hy.2⟩)
    rcases hx12.1 with hxA | hxV
    · have : x ∈ (U \ C) ∩ (A ∩ B) := ⟨⟨hxU, hx12.2.2⟩, hxA, hx12.2.1⟩; rw [hd] at this; exact this
    · have : x ∈ (V \ C) ∩ B := ⟨⟨hxV, hx12.2.2⟩, hx12.2.1⟩; rw [hB0] at this; exact this
  by_cases h1 : ((V \ C) ∩ W₁).Nonempty
  · exact hsym W₁ W₂ hW₁ hW₂ hcov hne₁ hne₂ hdisj
      (Set.not_nonempty_iff_eq_empty.mp fun h2 ↦ by
        obtain ⟨x, hxVC, hx12⟩ := hVC W₁ W₂ hW₁ hW₂ (fun x hx ↦ hcov ⟨hVU hx.1, hx.2⟩) h1 h2
        have : x ∈ (U \ C) ∩ (W₁ ∩ W₂) := ⟨⟨hVU hxVC.1, hxVC.2⟩, hx12⟩
        rw [hdisj] at this; exact this)
  · exact hsym W₂ W₁ hW₂ hW₁ (by rw [Set.union_comm]; exact hcov) hne₂ hne₁
      (by rw [Set.inter_comm W₂]; exact hdisj) (Set.not_nonempty_iff_eq_empty.mp h1)

private lemma nonPlanarEnds_infiniteStaircaseRegular :
    TopologicalSpace.nonPlanarEnds InfiniteStaircaseRegular = Set.univ := by
  ext e; simp only [TopologicalSpace.mem_nonPlanarEnds_iff, Set.mem_univ, iff_true]
  rintro ⟨L, hL, hgen⟩
  obtain ⟨m, hm⟩ := exists_subset_staircaseCompactK hL
  let V : Set InfiniteStaircaseRegular := (staircaseCompactK m)ᶜ
  let U : Set InfiniteStaircaseRegular := e.componentSet hL
  have hKm : IsCompact (staircaseCompactK m) := isCompact_staircaseCompactK m
  have hVU : V ⊆ U := by
    have hsub := e.componentSet_anti hL hKm hm
    have heqV : e.componentSet hKm = V := by
      obtain ⟨x, hx⟩ := e.componentSet_nonempty hKm
      have hxV : x ∈ V := Set.disjoint_left.mp (e.disjoint_componentSet hKm) hx
      rw [e.componentSet_eq_connectedComponentIn hKm hx]
      exact Set.Subset.antisymm (connectedComponentIn_subset _ _)
        ((isPreconnected_compl_staircaseCompactK m).subset_connectedComponentIn hxV
          (Set.Subset.refl _))
    rwa [heqV] at hsub
  let k : ℤ := (m : ℤ) + 2
  have hloopV : (verticalCoreLoop k).image ⊆ V := by
    rintro q ⟨z, rfl⟩; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    change (verticalCorePath k).toCircle (TauCeti.unitToCircle t) ∈ V
    rw [Path.toCircle_unitToCircle]
    rcases verticalCorePath_mem_iff k t with ⟨y, hy⟩ | ⟨y, hy⟩ <;> rw [hy] <;>
      exact mem_compl_compactK_of_step_ge m (by dsimp only; rw [abs_of_nonneg (by omega)]; omega)
  let γU : TopologicalSpace.EmbeddedSimpleLoop U :=
    { toContinuousMap := ⟨fun z ↦ ⟨(verticalCoreLoop k).toContinuousMap z, hVU (hloopV ⟨z, rfl⟩)⟩,
        (verticalCoreLoop k).toContinuousMap.continuous.subtype_mk _⟩
      isEmbedding := (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp
        (verticalCoreLoop k).isEmbedding }
  have hpre_diff : IsPreconnected (U \ (verticalCoreLoop k).image) :=
    isPreconnected_diff_of_open_subset (e.isPreconnected_componentSet hL) hVU
      hKm.isClosed.isOpen_compl (verticalCoreLoop k).isCompact_image.isClosed hloopV
      (isPreconnected_compl_compactK_diff (fun _ h ↦ Set.mem_iUnion.mpr ⟨k, h⟩))
  have hpre_sub : IsPreconnected (⋃ _ : Fin 1, γU.image)ᶜ := by
    have himg : ((Subtype.val : U → InfiniteStaircaseRegular) '' (⋃ _ : Fin 1, γU.image)ᶜ) =
        U \ (verticalCoreLoop k).image := by
      ext q; constructor
      · rintro ⟨⟨q', hq'U⟩, hq'c, rfl⟩
        exact ⟨hq'U, fun ⟨z, hz⟩ ↦ hq'c (Set.mem_iUnion.mpr ⟨0, ⟨z, Subtype.ext hz⟩⟩)⟩
      · rintro ⟨hqU, hqnot⟩
        refine ⟨⟨q, hqU⟩, fun hmem ↦ ?_, rfl⟩
        obtain ⟨_, ⟨_, rfl⟩, z, hz⟩ := hmem; exact hqnot ⟨z, congrArg Subtype.val hz⟩
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (himg ▸ hpre_diff)
  have h1le : (1 : ℕ∞) ≤ TopologicalSpace.noncompactSurfaceGenus U := by
    rw [TopologicalSpace.noncompactSurfaceGenus_def]
    exact le_iSup₂ (f := fun (n : ℕ) (_ : ∃ γ : Fin n →
      TopologicalSpace.EmbeddedSimpleLoop U,
      TopologicalSpace.IsNonseparatingLoopFamily γ) ↦ (n : ℕ∞)) 1
      ⟨fun _ ↦ γU, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, hpre_sub⟩
  rw [hgen] at h1le; exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) h1le

/-! ### 5. Loch Ness Monster Theorem for `InfiniteStaircaseRegular` and `lambdaStaircaseSurface` -/

/-- `InfiniteStaircaseRegular` is a Loch Ness monster surface. -/
theorem isLochNessMonster_infiniteStaircaseRegular :
    TopologicalSpace.IsLochNessMonster InfiniteStaircaseRegular := by
  exact ⟨noncompactSurfaceGenus_infiniteStaircaseRegular,
    unique_endComponents_infiniteStaircaseRegular, nonPlanarEnds_infiniteStaircaseRegular⟩

/-- Transport `IsLochNessMonster` along any homeomorphism to `InfiniteStaircaseRegular`. -/
theorem isLochNessMonster_of_homeo_infiniteStaircaseRegular.{u} {X : Type u} [TopologicalSpace X]
    (h : X ≃ₜ InfiniteStaircaseRegular) :
    TopologicalSpace.IsLochNessMonster X := by
  let _ : WeaklyLocallyCompactSpace X := ⟨fun x ↦
    let ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds (h x)
    ⟨h ⁻¹' K, h.isCompact_preimage.mpr hKc, h.continuous.continuousAt.preimage_mem_nhds hKn⟩⟩
  let _ : SigmaCompactSpace X := ⟨⟨fun n ↦ h ⁻¹' compactCovering InfiniteStaircaseRegular n,
    fun n ↦ h.isCompact_preimage.mpr (isCompact_compactCovering _ n), by
      rw [← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ]⟩⟩
  have hLNM := isLochNessMonster_infiniteStaircaseRegular
  let eEnd := h.endComponentsHomeomorph
  refine ⟨h.noncompactSurfaceGenus_eq.trans hLNM.1, ?_, ?_⟩
  · obtain ⟨u⟩ := hLNM.2.1
    exact ⟨{ default := eEnd.symm u.default,
             uniq := fun e ↦ eEnd.injective (u.uniq (eEnd e) |>.trans (by simp [eEnd])) }⟩
  · have himg := h.symm.image_nonPlanarEnds_eq
    rw [hLNM.2.2, Set.image_univ, h.symm.endComponentsHomeomorph.surjective.range_eq] at himg
    exact himg.symm
/-- Every `lambdaStaircaseSurface lam hlam` (`2 ≤ lam`) is a Loch Ness monster surface. -/
theorem isLochNessMonster_lambdaStaircaseSurface {lam : ℝ} (hlam : 2 ≤ lam) :
    TopologicalSpace.IsLochNessMonster (lambdaStaircaseSurface lam hlam).Carrier :=
  isLochNessMonster_of_homeo_infiniteStaircaseRegular (LambdaStaircaseCarrier.homeoRegular lam hlam)
/-- Every universe-lifted `lambdaStaircaseSurfaceULift.{u} lam hlam` is a Loch Ness monster. -/
theorem isLochNessMonster_lambdaStaircaseSurfaceULift.{u} {lam : ℝ} (hlam : 2 ≤ lam) :
    TopologicalSpace.IsLochNessMonster (lambdaStaircaseSurfaceULift.{u} lam hlam).Carrier :=
  isLochNessMonster_of_homeo_infiniteStaircaseRegular
    ((LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam).trans
      (LambdaStaircaseCarrier.homeoRegular lam hlam))
end PaperLib.Dynamics
