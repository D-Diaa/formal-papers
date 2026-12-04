module

public import PaperLib.Combinatorics.SimpleGraph.RadioLabeling.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Radio Labeling Lower Bounds and Benchmark Graph Radio Numbers

General vertex-potential telescoping lower bounds, geodesic hub lower bounds, consecutive-triple
two-step excess refinements, and exact radio numbers of benchmark graph families (complete graphs,
star graphs, and small path graphs) on canonical Mathlib `SimpleGraph` carriers.

Given a subset `s` of a simple graph `G` with finite extended diameter (`G.ediam ≠ ⊤`, automatic on
finite connected graphs) and a vertex potential `φ : V → ℕ` bounding pairwise distances on `s` via
`G.dist u v ≤ φ u + φ v` for distinct `u, v ∈ s`, summing the single-step radio separation
inequalities along the strictly `f`-increasing enumeration `PaperLib.SimpleGraph.radioOrderEquiv`
telescopes `finsetLabelingSpan s f` against `2 * ∑ x ∈ s, φ x` while retaining the endpoint
potentials `φ u_min + φ u_max`. Specializing `φ x := G.dist x o` for a hub `o : V` yields the
geodesic hub lower bound on labeling spans and ambient/global radio numbers, and replacing two
adjacent single steps `(v_r, v_{r + 1})` and `(v_{r + 1}, v_{r + 2})` by the direct two-step jump
`(v_r, v_{r + 2})` captures the consecutive-triple two-step excess.

## Main results

- **Double-sum endpoint decomposition & vertex-potential lower bounds**:
  `PaperLib.SimpleGraph.two_mul_sum_eq_add_sum_radioOrderEquiv`,
  `PaperLib.SimpleGraph.finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add`,
  `PaperLib.SimpleGraph.finsetLabelingSpan_add_two_mul_sum_ge_of_connected`,
  `PaperLib.SimpleGraph.exists_endpoints_finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add`,
  `PaperLib.SimpleGraph.setLabelingSpan_add_two_mul_sum_ge_of_dist_le_add`,
  `PaperLib.SimpleGraph.exists_endpoints_setLabelingSpan_add_two_mul_sum_ge_of_dist_le_add`,
  `PaperLib.SimpleGraph.labelingSpan_add_two_mul_sum_ge_of_dist_le_add`,
  `PaperLib.SimpleGraph.exists_endpoints_labelingSpan_add_two_mul_sum_ge_of_dist_le_add`,
  `PaperLib.SimpleGraph.subsetRadioNumber_add_two_mul_sum_ge_of_dist_le_add`,
  `PaperLib.SimpleGraph.subgraphAmbientRadioNumber_add_two_mul_sum_ge_of_dist_le_add`,
  `PaperLib.SimpleGraph.diamRadioNumber_add_two_mul_sum_ge_of_dist_le_add`.
- **Geodesic hub lower bounds**:
  `PaperLib.SimpleGraph.finsetLabelingSpan_add_two_mul_sum_dist_ge`,
  `PaperLib.SimpleGraph.setLabelingSpan_add_two_mul_sum_dist_ge`,
  `PaperLib.SimpleGraph.exists_endpoints_setLabelingSpan_add_two_mul_sum_dist_ge`,
  `PaperLib.SimpleGraph.labelingSpan_add_two_mul_sum_dist_ge`,
  `PaperLib.SimpleGraph.one_le_dist_add_dist_of_ne`,
  `PaperLib.SimpleGraph.subsetRadioNumber_add_two_mul_sum_dist_ge_of_le_dist_add`,
  `PaperLib.SimpleGraph.subsetRadioNumber_add_two_mul_sum_dist_ge`,
  `PaperLib.SimpleGraph.subsetRadioNumber_add_two_mul_sum_dist_ge_of_notMem`,
  `PaperLib.SimpleGraph.subgraphAmbientRadioNumber_add_two_mul_sum_dist_ge_of_le_dist_add`,
  `PaperLib.SimpleGraph.subgraphAmbientRadioNumber_add_two_mul_sum_dist_ge`,
  `PaperLib.SimpleGraph.subgraphAmbientRadioNumber_add_two_mul_sum_dist_ge_of_notMem`,
  `PaperLib.SimpleGraph.diamRadioNumber_add_two_mul_sum_dist_ge`.
- **Consecutive-triple two-step excess refinements**:
  `PaperLib.SimpleGraph.radioOrderEquiv_two_step_max_le`,
  `PaperLib.SimpleGraph.finsetLabelingSpan_add_two_mul_sum_add_dist_two_step_ge`,
  `PaperLib.SimpleGraph.setLabelingSpan_add_two_mul_sum_add_dist_two_step_ge`,
  `PaperLib.SimpleGraph.finsetLabelingSpan_add_two_mul_sum_ge_add_two_step_excess`,
  `PaperLib.SimpleGraph.setLabelingSpan_add_two_mul_sum_ge_add_two_step_excess`,
  `PaperLib.SimpleGraph.labelingSpan_add_two_mul_sum_ge_add_two_step_excess`.
- **Benchmark graph families & sharpness witnesses**:
  `PaperLib.SimpleGraph.diamRadioNumber_top_fin`,
  `PaperLib.SimpleGraph.diamRadioNumber_top`,
  `PaperLib.SimpleGraph.diam_starGraph_of_three_le_card`,
  `PaperLib.SimpleGraph.diamRadioNumber_starGraph`,
  `PaperLib.SimpleGraph.diamRadioNumber_starGraph_fin`,
  `PaperLib.SimpleGraph.diamRadioNumber_starGraph_fin_two`,
  `PaperLib.SimpleGraph.diamRadioNumber_starGraph_fin_one`,
  `PaperLib.SimpleGraph.diamRadioNumber_pathGraph_three`,
  `PaperLib.SimpleGraph.diamRadioNumber_pathGraph_four`,
  `PaperLib.SimpleGraph.diamRadioNumber_pathGraph_five`.

## References

- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  DOI: 10.1201/9780429438868.
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics, Springer, 2001,
  DOI: 10.1007/978-1-4613-0163-9.
- J. R. Griggs and R. K. Yeh, *Labelling graphs with a condition at distance 2*,
  SIAM J. Discrete Math. 5 (1992), 586–595, DOI: 10.1137/0405048.
- J. van den Heuvel, R. A. Leese, and M. A. Shepherd, *Graph labeling and radio channel
  assignment*, J. Graph Theory 29 (1998), 263–283,
  DOI: 10.1002/(SICI)1097-0118(199812)29:4<263::AID-JGT5>3.0.CO;2-V.
- D. D.-F. Liu, *Radio number for trees*, Discrete Math. 308 (2008), 1153–1164,
  DOI: 10.1016/j.disc.2007.03.066.
- D. D.-F. Liu and X. Zhu, *Multilevel distance labelings for paths and cycles*,
  SIAM J. Discrete Math. 19 (2005), 610–621, DOI: 10.1137/S0895480102417635.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Vertex-Potential Telescoping Lower Bound -/

section PotentialLowerBound

variable {V : Type*}

/-- **Double-sum endpoint decomposition**: for any `Finset` `s` with `2 ≤ s.card`, any map
`f : V → ℕ` injective on `s`, and any potential `φ : V → ℕ`, twice `∑ x ∈ s, φ x` splits into the
potentials at the initial and final vertices of `radioOrderEquiv s f hinj` plus the sum of
consecutive pair potentials along `radioOrderEquiv s f hinj`. -/
theorem two_mul_sum_eq_add_sum_radioOrderEquiv {s : Finset V} (hs : 2 ≤ s.card) (f : V → ℕ)
    (hinj : Set.InjOn f ↑s) (φ : V → ℕ) :
    2 * ∑ x ∈ s, φ x =
      φ (radioOrderEquiv s f hinj ⟨0, by omega⟩) +
        φ (radioOrderEquiv s f hinj ⟨s.card - 1, by omega⟩) +
        ∑ r : Fin (s.card - 1),
          (φ (radioOrderEquiv s f hinj ⟨r.val, by omega⟩) +
            φ (radioOrderEquiv s f hinj ⟨r.val + 1, by omega⟩)) := by
  let ψ : ℕ → ℕ := fun i ↦ if hi : i < s.card then φ (radioOrderEquiv s f hinj ⟨i, hi⟩) else 0
  have hsum_eq : ∑ x ∈ s, φ x = ∑ i ∈ Finset.range s.card, ψ i := by
    rw [← Finset.sum_coe_sort s φ,
      ← Equiv.sum_comp (radioOrderEquiv s f hinj) (fun x : {x // x ∈ s} ↦ φ x.1),
      ← Fin.sum_univ_eq_sum_range ψ s.card]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ψ, i.isLt, ↓reduceDIte]
  have hk : s.card = (s.card - 1) + 1 := by omega
  have h1 : ∑ i ∈ Finset.range s.card, ψ i =
      (∑ i ∈ Finset.range (s.card - 1), ψ i) + ψ (s.card - 1) := by
    conv_lhs => rw [hk]
    exact Finset.sum_range_succ ψ (s.card - 1)
  have h2 : ∑ i ∈ Finset.range s.card, ψ i =
      (∑ i ∈ Finset.range (s.card - 1), ψ (i + 1)) + ψ 0 := by
    conv_lhs => rw [hk]
    exact Finset.sum_range_succ' ψ (s.card - 1)
  have hpair : ∑ r : Fin (s.card - 1),
        (φ (radioOrderEquiv s f hinj ⟨r.val, by omega⟩) +
          φ (radioOrderEquiv s f hinj ⟨r.val + 1, by omega⟩)) =
      (∑ i ∈ Finset.range (s.card - 1), ψ i) +
        ∑ i ∈ Finset.range (s.card - 1), ψ (i + 1) := by
    rw [← Finset.sum_add_distrib,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ ψ i + ψ (i + 1)) (s.card - 1)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr0 : r.val < s.card := by omega
    have hr1 : r.val + 1 < s.card := by omega
    simp only [ψ, hr0, hr1, ↓reduceDIte]
  have h0 : ψ 0 = φ (radioOrderEquiv s f hinj ⟨0, by omega⟩) := by
    have hlt : 0 < s.card := by omega
    simp only [ψ, hlt, ↓reduceDIte]
  have hlast : ψ (s.card - 1) = φ (radioOrderEquiv s f hinj ⟨s.card - 1, by omega⟩) := by
    have hlt : s.card - 1 < s.card := by omega
    simp only [ψ, hlt, ↓reduceDIte]
  rw [hsum_eq, hpair, two_mul]
  conv_lhs =>
    lhs
    rw [h1]
  conv_lhs =>
    rhs
    rw [h2]
  rw [h0, hlast]
  omega

/-- Exact identity expressing `finsetLabelingSpan s f + 2 * ∑ x ∈ s, φ x` as the endpoint potentials
plus the sum of consecutive step-and-potential increments along `radioOrderEquiv`. -/
private lemma finsetLabelingSpan_add_two_mul_sum_eq {s : Finset V} (hs : 2 ≤ s.card) (f : V → ℕ)
    (hinj : Set.InjOn f ↑s) (φ : V → ℕ) :
    finsetLabelingSpan s f + 2 * ∑ x ∈ s, φ x =
      φ (radioOrderEquiv s f hinj ⟨0, by omega⟩) +
        φ (radioOrderEquiv s f hinj ⟨s.card - 1, by omega⟩) +
        ∑ r : Fin (s.card - 1),
          ((f (radioOrderEquiv s f hinj ⟨r.val + 1, by omega⟩) -
              f (radioOrderEquiv s f hinj ⟨r.val, by omega⟩)) +
            (φ (radioOrderEquiv s f hinj ⟨r.val, by omega⟩) +
              φ (radioOrderEquiv s f hinj ⟨r.val + 1, by omega⟩))) := by
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  rw [finsetLabelingSpan_eq_sum_radioOrderEquiv_sub hsne f hinj,
    two_mul_sum_eq_add_sum_radioOrderEquiv hs f hinj φ]
  conv_rhs => rw [Finset.sum_add_distrib]
  omega

/-- Single-step potential inequality: when `G.ediam ≠ ⊤` and `G.dist u v ≤ φ u + φ v` on distinct
elements of `s`, each consecutive step along `radioOrderEquiv` satisfies
`G.diam + 1 ≤ (f v_{r + 1} - f v_r) + (φ v_r + φ v_{r + 1})`. -/
private lemma diam_add_one_le_step_add_potential {G : SimpleGraph V} (hediam : G.ediam ≠ ⊤)
    {s : Finset V} {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G (s : Set V) f) (hinj : Set.InjOn f ↑s) {r : ℕ}
    (hr : r + 1 < s.card) :
    G.diam + 1 ≤
      (f (radioOrderEquiv s f hinj ⟨r + 1, hr⟩) -
          f (radioOrderEquiv s f hinj ⟨r, by omega⟩)) +
        (φ (radioOrderEquiv s f hinj ⟨r, by omega⟩) +
          φ (radioOrderEquiv s f hinj ⟨r + 1, hr⟩)) := by
  let u : {x // x ∈ s} := radioOrderEquiv s f hinj ⟨r, by omega⟩
  let w : {x // x ∈ s} := radioOrderEquiv s f hinj ⟨r + 1, hr⟩
  have hstep : G.diam + 1 - G.dist u.1 w.1 ≤ f w.1 - f u.1 :=
    radioOrderEquiv_step hf hinj hr
  have hdist_diam : G.dist u.1 w.1 ≤ G.diam := G.dist_le_diam hediam
  have hne_idx : (⟨r, by omega⟩ : Fin s.card) ≠ ⟨r + 1, hr⟩ := by simp [Fin.ext_iff]
  have hne : u.1 ≠ w.1 :=
    Subtype.coe_ne_coe.mpr ((radioOrderEquiv s f hinj).injective.ne hne_idx)
  have hpot : G.dist u.1 w.1 ≤ φ u.1 + φ w.1 := hφ u.2 w.2 hne
  dsimp only [u, w] at hstep hdist_diam hpot
  omega

/-- **Vertex-potential telescoping lower bound (`Finset` form)**: for any simple graph `G` with
`G.ediam ≠ ⊤`, any `s : Finset V` with `2 ≤ s.card`, any potential `φ : V → ℕ` satisfying
`G.dist u v ≤ φ u + φ v` for all distinct `u, v ∈ s`, and any ambient radio labeling `f` of `G` on
`s`, the span of `f` on `s` plus twice `∑ x ∈ s, φ x` is at least `(s.card - 1) * (G.diam + 1)` plus
the potentials at the minimum-labeled and maximum-labeled vertices of `s`. -/
theorem finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add {G : SimpleGraph V}
    (hediam : G.ediam ≠ ⊤) {s : Finset V} (hs : 2 ≤ s.card) {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G (s : Set V) f) :
    (s.card - 1) * (G.diam + 1) +
        φ (radioOrderEquiv s f (hf.injOn hediam) ⟨0, by omega⟩) +
        φ (radioOrderEquiv s f (hf.injOn hediam) ⟨s.card - 1, by omega⟩) ≤
      finsetLabelingSpan s f + 2 * ∑ x ∈ s, φ x := by
  let hinj : Set.InjOn f ↑s := hf.injOn hediam
  rw [finsetLabelingSpan_add_two_mul_sum_eq hs f hinj φ]
  have hsum : (s.card - 1) * (G.diam + 1) ≤
      ∑ r : Fin (s.card - 1),
        ((f (radioOrderEquiv s f hinj ⟨r.val + 1, by omega⟩) -
            f (radioOrderEquiv s f hinj ⟨r.val, by omega⟩)) +
          (φ (radioOrderEquiv s f hinj ⟨r.val, by omega⟩) +
            φ (radioOrderEquiv s f hinj ⟨r.val + 1, by omega⟩))) := by
    calc (s.card - 1) * (G.diam + 1)
      _ = ∑ _r : Fin (s.card - 1), (G.diam + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦
          diam_add_one_le_step_add_potential hediam hφ hf hinj (by omega)
  omega

/-- Existential-endpoint `Finset` form of the vertex-potential telescoping lower bound, avoiding
explicit mention of `radioOrderEquiv` in downstream callers. -/
theorem exists_endpoints_finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add {G : SimpleGraph V}
    (hediam : G.ediam ≠ ⊤) {s : Finset V} (hs : 2 ≤ s.card) {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G (s : Set V) f) :
    ∃ u_min ∈ s, ∃ u_max ∈ s, u_min ≠ u_max ∧
      f u_min = finsetLabelingMin s f ∧ f u_max = finsetLabelingMax s f ∧
      (s.card - 1) * (G.diam + 1) + φ u_min + φ u_max ≤
        finsetLabelingSpan s f + 2 * ∑ x ∈ s, φ x := by
  let hinj : Set.InjOn f ↑s := hf.injOn hediam
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  let u0 := radioOrderEquiv s f hinj ⟨0, Finset.card_pos.mpr hsne⟩
  let u1 := radioOrderEquiv s f hinj
    ⟨s.card - 1, Nat.sub_lt (Finset.card_pos.mpr hsne) Nat.zero_lt_one⟩
  have hne_idx : (⟨0, Finset.card_pos.mpr hsne⟩ : Fin s.card) ≠
      ⟨s.card - 1, Nat.sub_lt (Finset.card_pos.mpr hsne) Nat.zero_lt_one⟩ := by
    simp only [ne_eq, Fin.ext_iff]
    omega
  refine ⟨u0.1, u0.2, u1.1, u1.2,
    Subtype.coe_ne_coe.mpr ((radioOrderEquiv s f hinj).injective.ne hne_idx),
    f_radioOrderEquiv_zero_eq_finsetLabelingMin hsne f hinj,
    f_radioOrderEquiv_last_eq_finsetLabelingMax hsne f hinj,
    finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add hediam hs hφ hf⟩

private lemma ediam_ne_top_of_connected [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.ediam ≠ ⊤ := by
  have := hG.nonempty
  exact G.connected_iff_ediam_ne_top.mp hG

private lemma isRadioLabelingOn_toFinset [Finite V] {G : SimpleGraph V} {s : Set V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) : IsRadioLabelingOn G (s.toFinite.toFinset : Set V) f := by
  simpa only [Set.Finite.coe_toFinset] using hf

private lemma dist_le_add_toFinset [Finite V] {G : SimpleGraph V} {s : Set V} {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) :
    ∀ ⦃u⦄, u ∈ s.toFinite.toFinset → ∀ ⦃v⦄, v ∈ s.toFinite.toFinset → u ≠ v →
      G.dist u v ≤ φ u + φ v :=
  fun _ hu _ hv hne ↦ hφ (s.toFinite.mem_toFinset.mp hu) (s.toFinite.mem_toFinset.mp hv) hne

/-- Finite connected `Finset` form of the vertex-potential telescoping lower bound. -/
theorem finsetLabelingSpan_add_two_mul_sum_ge_of_connected [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s : Finset V} (hs : 2 ≤ s.card) {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G (s : Set V) f) :
    (s.card - 1) * (G.diam + 1) +
        φ (radioOrderEquiv s f (hf.injOn_of_connected hG) ⟨0, by omega⟩) +
        φ (radioOrderEquiv s f (hf.injOn_of_connected hG) ⟨s.card - 1, by omega⟩) ≤
      finsetLabelingSpan s f + 2 * ∑ x ∈ s, φ x :=
  finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add (ediam_ne_top_of_connected hG) hs hφ hf

/-- **Vertex-potential telescoping lower bound (`Set` form)**: for a finite connected graph `G`, a
subset `s : Set V` with `2 ≤ s.ncard`, a potential `φ : V → ℕ` satisfying `G.dist u v ≤ φ u + φ v`
for distinct `u, v ∈ s`, and an ambient radio labeling `f` of `G` on `s`,
`(s.ncard - 1) * (G.diam + 1) + φ u_min + φ u_max ≤ setLabelingSpan s f + 2 * ∑ x ∈ s, φ x`. -/
theorem setLabelingSpan_add_two_mul_sum_ge_of_dist_le_add [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s : Set V} (hs : 2 ≤ s.ncard) {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) :
    have hcard : s.toFinite.toFinset.card = s.ncard :=
      (Set.ncard_eq_toFinset_card s s.toFinite).symm
    have hinj : Set.InjOn f ↑s.toFinite.toFinset := by
      simpa only [Set.Finite.coe_toFinset] using hf.injOn_of_connected hG
    (s.ncard - 1) * (G.diam + 1) +
        φ (radioOrderEquiv s.toFinite.toFinset f hinj ⟨0, by omega⟩) +
        φ (radioOrderEquiv s.toFinite.toFinset f hinj
            ⟨s.toFinite.toFinset.card - 1, by omega⟩) ≤
      setLabelingSpan s f + 2 * ∑ x ∈ s.toFinite.toFinset, φ x := by
  intro hcard _
  rw [← hcard, setLabelingSpan_eq_finsetLabelingSpan_toFinset]
  exact finsetLabelingSpan_add_two_mul_sum_ge_of_connected hG (by omega)
    (dist_le_add_toFinset hφ) (isRadioLabelingOn_toFinset hf)

/-- Existential-endpoint `Set` form of the vertex-potential telescoping lower bound on a finite
connected graph. -/
theorem exists_endpoints_setLabelingSpan_add_two_mul_sum_ge_of_dist_le_add [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {s : Set V} (hs : 2 ≤ s.ncard) {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) :
    ∃ u_min ∈ s, ∃ u_max ∈ s, u_min ≠ u_max ∧
      f u_min = setLabelingMin s f ∧ f u_max = setLabelingMax s f ∧
      (s.ncard - 1) * (G.diam + 1) + φ u_min + φ u_max ≤
        setLabelingSpan s f + 2 * ∑ x ∈ s.toFinite.toFinset, φ x := by
  have hcard : s.toFinite.toFinset.card = s.ncard :=
    (Set.ncard_eq_toFinset_card s s.toFinite).symm
  obtain ⟨u_min, humin, u_max, humax, hne, hfmin, hfmax, hbound⟩ :=
    exists_endpoints_finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add
      (ediam_ne_top_of_connected hG) (by omega) (dist_le_add_toFinset hφ)
      (isRadioLabelingOn_toFinset hf)
  have hmin_eq : finsetLabelingMin s.toFinite.toFinset f = setLabelingMin s f := by
    rw [← setLabelingMin_coe_finset, Set.Finite.coe_toFinset]
  have hmax_eq : finsetLabelingMax s.toFinite.toFinset f = setLabelingMax s f := by
    rw [← setLabelingMax_coe_finset, Set.Finite.coe_toFinset]
  have hspan_eq : finsetLabelingSpan s.toFinite.toFinset f = setLabelingSpan s f := by
    rw [← setLabelingSpan_coe_finset, Set.Finite.coe_toFinset]
  rw [hcard, hspan_eq] at hbound
  rw [hmin_eq] at hfmin
  rw [hmax_eq] at hfmax
  exact ⟨u_min, s.toFinite.mem_toFinset.mp humin, u_max, s.toFinite.mem_toFinset.mp humax, hne,
    hfmin, hfmax, hbound⟩

/-- Global `Fintype` form of the vertex-potential telescoping lower bound along `radioOrderEquiv` on
`Finset.univ`. -/
theorem labelingSpan_add_two_mul_sum_ge_of_dist_le_add [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {φ : V → ℕ}
    (hφ : ∀ ⦃u v : V⦄, u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) :
    have hinj : Set.InjOn f ↑(Finset.univ : Finset V) :=
      (hf.isRadioLabelingOn _).injOn_of_connected hG
    (Fintype.card V - 1) * (G.diam + 1) +
        φ (radioOrderEquiv (Finset.univ : Finset V) f hinj ⟨0, by simp; omega⟩) +
        φ (radioOrderEquiv (Finset.univ : Finset V) f hinj
            ⟨(Finset.univ : Finset V).card - 1, by simp; omega⟩) ≤
      labelingSpan f + 2 * ∑ x : V, φ x := by
  intro hinj
  have hs : 2 ≤ (Finset.univ : Finset V).card := by simpa using hV
  have hmain := finsetLabelingSpan_add_two_mul_sum_ge_of_connected hG hs
    (fun u _ v _ hne ↦ hφ hne) (hf.isRadioLabelingOn _)
  simpa only [Finset.card_univ, finsetLabelingSpan_univ] using hmain

/-- Existential-endpoint global `Fintype` form of the vertex-potential telescoping lower bound. -/
theorem exists_endpoints_labelingSpan_add_two_mul_sum_ge_of_dist_le_add [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {φ : V → ℕ}
    (hφ : ∀ ⦃u v : V⦄, u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) :
    ∃ u_min u_max : V, u_min ≠ u_max ∧
      f u_min = labelingMin f ∧ f u_max = labelingMax f ∧
      (Fintype.card V - 1) * (G.diam + 1) + φ u_min + φ u_max ≤
        labelingSpan f + 2 * ∑ x : V, φ x := by
  have := hG.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have hs : 2 ≤ (Finset.univ : Finset V).card := by simpa using hV
  obtain ⟨u_min, -, u_max, -, hne, hfmin, hfmax, hbound⟩ :=
    exists_endpoints_finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add hediam hs
      (fun u _ v _ hne ↦ hφ hne) (hf.isRadioLabelingOn _)
  rw [finsetLabelingMin_univ] at hfmin
  rw [finsetLabelingMax_univ] at hfmax
  rw [Finset.card_univ, finsetLabelingSpan_univ] at hbound
  exact ⟨u_min, u_max, hne, hfmin, hfmax, hbound⟩

/-- Subset ambient radio number lower bound from a vertex potential `φ` with pairwise lower bound
`b ≤ φ u + φ v` across distinct `u, v ∈ s`. -/
theorem subsetRadioNumber_add_two_mul_sum_ge_of_dist_le_add [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s : Set V} (hs : 2 ≤ s.ncard) {φ : V → ℕ} {b : ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v)
    (hb : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → b ≤ φ u + φ v) :
    (s.ncard - 1) * (G.diam + 1) + b ≤
      subsetRadioNumber G s + 2 * ∑ x ∈ s.toFinite.toFinset, φ x := by
  obtain ⟨f, hf, hspan, -, -⟩ := exists_isRadioLabelingOn_eq_subsetRadioNumber G s
  obtain ⟨u_min, humin, u_max, humax, hne, -, -, hbound⟩ :=
    exists_endpoints_setLabelingSpan_add_two_mul_sum_ge_of_dist_le_add hG hs hφ hf
  have hble : b ≤ φ u_min + φ u_max := hb humin humax hne
  rw [hspan] at hbound
  omega

/-- Subgraph ambient radio number lower bound from a vertex potential `φ` with pairwise lower bound
`b ≤ φ u + φ v` across distinct `u, v ∈ H.verts`. -/
theorem subgraphAmbientRadioNumber_add_two_mul_sum_ge_of_dist_le_add [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {H : G.Subgraph} (hH : 2 ≤ H.verts.ncard) {φ : V → ℕ}
    {b : ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ H.verts → ∀ ⦃v⦄, v ∈ H.verts → u ≠ v → G.dist u v ≤ φ u + φ v)
    (hb : ∀ ⦃u⦄, u ∈ H.verts → ∀ ⦃v⦄, v ∈ H.verts → u ≠ v → b ≤ φ u + φ v) :
    (H.verts.ncard - 1) * (G.diam + 1) + b ≤
      subgraphAmbientRadioNumber G H + 2 * ∑ x ∈ H.verts.toFinite.toFinset, φ x := by
  rw [subgraphAmbientRadioNumber_def]
  exact subsetRadioNumber_add_two_mul_sum_ge_of_dist_le_add hG hH hφ hb

/-- Global radio number lower bound from a vertex potential `φ` with pairwise lower bound
`b ≤ φ u + φ v` across distinct `u, v : V`. -/
theorem diamRadioNumber_add_two_mul_sum_ge_of_dist_le_add [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {φ : V → ℕ} {b : ℕ}
    (hφ : ∀ ⦃u v : V⦄, u ≠ v → G.dist u v ≤ φ u + φ v)
    (hb : ∀ ⦃u v : V⦄, u ≠ v → b ≤ φ u + φ v) :
    (Fintype.card V - 1) * (G.diam + 1) + b ≤ diamRadioNumber G + 2 * ∑ x : V, φ x := by
  obtain ⟨f, hf, hspan, -, -⟩ := exists_isDiamRadioLabeling_eq_diamRadioNumber G
  obtain ⟨u_min, u_max, hne, -, -, hbound⟩ :=
    exists_endpoints_labelingSpan_add_two_mul_sum_ge_of_dist_le_add hG hV hφ hf
  have hble : b ≤ φ u_min + φ u_max := hb hne
  rw [hspan] at hbound
  omega

end PotentialLowerBound

/-! ### 2. Geodesic Hub Lower Bound -/

section HubLowerBound

variable {V : Type*}

/-- On a connected simple graph `G`, any two distinct vertices `u ≠ v` and any hub `o : V` satisfy
`1 ≤ G.dist u o + G.dist v o`, since `u` and `v` cannot both coincide with `o`. -/
theorem one_le_dist_add_dist_of_ne {G : SimpleGraph V} (hG : G.Connected) {u v : V} (hne : u ≠ v)
    (o : V) : 1 ≤ G.dist u o + G.dist v o := by
  by_cases huo : u = o
  · subst huo
    have hvo : v ≠ u := hne.symm
    have hpos : 0 < G.dist v u := hG.pos_dist_of_ne hvo
    omega
  · have hpos : 0 < G.dist u o := hG.pos_dist_of_ne huo
    omega

private lemma dist_le_dist_add_dist {G : SimpleGraph V} (hG : G.Connected) (o u v : V) :
    G.dist u v ≤ G.dist u o + G.dist v o := by
  calc G.dist u v
    _ ≤ G.dist u o + G.dist o v := hG.dist_triangle
    _ = G.dist u o + G.dist v o := by rw [G.dist_comm (u := o) (v := v)]

/-- **Geodesic hub lower bound (`Finset` form)**: for any simple graph `G` with `G.ediam ≠ ⊤`, any
`s : Finset V` with `2 ≤ s.card`, any hub `o : V`, and any ambient radio labeling `f` of `G` on `s`,
`(s.card - 1) * (G.diam + 1) + G.dist u_min o + G.dist u_max o ≤ finsetLabelingSpan s f +
2 * ∑ x ∈ s, G.dist x o`. -/
theorem finsetLabelingSpan_add_two_mul_sum_dist_ge {G : SimpleGraph V} (hediam : G.ediam ≠ ⊤)
    {s : Finset V} (hs : 2 ≤ s.card) (o : V) {f : V → ℕ}
    (hf : IsRadioLabelingOn G (s : Set V) f) :
    (s.card - 1) * (G.diam + 1) +
        G.dist (radioOrderEquiv s f (hf.injOn hediam) ⟨0, by omega⟩) o +
        G.dist (radioOrderEquiv s f (hf.injOn hediam) ⟨s.card - 1, by omega⟩) o ≤
      finsetLabelingSpan s f + 2 * ∑ x ∈ s, G.dist x o := by
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  have : Nonempty V := hsne.to_subtype.elim fun x ↦ ⟨x.1⟩
  exact finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add (φ := fun x ↦ G.dist x o) hediam hs
    (fun u _ v _ _ ↦ dist_le_dist_add_dist (G.connected_of_ediam_ne_top hediam) o u v) hf

/-- **Geodesic hub lower bound (`Set` form)**: for a finite connected graph `G`, a subset
`s : Set V` with `2 ≤ s.ncard`, any hub `o : V`, and an ambient radio labeling `f` of `G` on `s`,
`(s.ncard - 1) * (G.diam + 1) + G.dist u_min o + G.dist u_max o ≤ setLabelingSpan s f +
2 * ∑ x ∈ s, G.dist x o`. -/
theorem setLabelingSpan_add_two_mul_sum_dist_ge [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {s : Set V} (hs : 2 ≤ s.ncard) (o : V) {f : V → ℕ} (hf : IsRadioLabelingOn G s f) :
    have hcard : s.toFinite.toFinset.card = s.ncard :=
      (Set.ncard_eq_toFinset_card s s.toFinite).symm
    have hinj : Set.InjOn f ↑s.toFinite.toFinset := by
      simpa only [Set.Finite.coe_toFinset] using hf.injOn_of_connected hG
    (s.ncard - 1) * (G.diam + 1) +
        G.dist (radioOrderEquiv s.toFinite.toFinset f hinj ⟨0, by omega⟩) o +
        G.dist (radioOrderEquiv s.toFinite.toFinset f hinj
            ⟨s.toFinite.toFinset.card - 1, by omega⟩) o ≤
      setLabelingSpan s f + 2 * ∑ x ∈ s.toFinite.toFinset, G.dist x o :=
  setLabelingSpan_add_two_mul_sum_ge_of_dist_le_add (φ := fun x ↦ G.dist x o) hG hs
    (fun u _ v _ _ ↦ dist_le_dist_add_dist hG o u v) hf

/-- Existential-endpoint `Set` form of the geodesic hub lower bound on a finite connected graph. -/
theorem exists_endpoints_setLabelingSpan_add_two_mul_sum_dist_ge [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s : Set V} (hs : 2 ≤ s.ncard) (o : V) {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) :
    ∃ u_min ∈ s, ∃ u_max ∈ s, u_min ≠ u_max ∧
      f u_min = setLabelingMin s f ∧ f u_max = setLabelingMax s f ∧
      (s.ncard - 1) * (G.diam + 1) + G.dist u_min o + G.dist u_max o ≤
        setLabelingSpan s f + 2 * ∑ x ∈ s.toFinite.toFinset, G.dist x o :=
  exists_endpoints_setLabelingSpan_add_two_mul_sum_ge_of_dist_le_add (φ := fun x ↦ G.dist x o) hG hs
    (fun u _ v _ _ ↦ dist_le_dist_add_dist hG o u v) hf

/-- Global `Fintype` geodesic hub lower bound on `labelingSpan f`. -/
theorem labelingSpan_add_two_mul_sum_dist_ge [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) (o : V) {f : V → ℕ} (hf : IsDiamRadioLabeling G f) :
    have hinj : Set.InjOn f ↑(Finset.univ : Finset V) :=
      (hf.isRadioLabelingOn _).injOn_of_connected hG
    (Fintype.card V - 1) * (G.diam + 1) +
        G.dist (radioOrderEquiv (Finset.univ : Finset V) f hinj ⟨0, by simp; omega⟩) o +
        G.dist (radioOrderEquiv (Finset.univ : Finset V) f hinj
            ⟨(Finset.univ : Finset V).card - 1, by simp; omega⟩) o ≤
      labelingSpan f + 2 * ∑ x : V, G.dist x o :=
  labelingSpan_add_two_mul_sum_ge_of_dist_le_add (φ := fun x ↦ G.dist x o) hG hV
    (fun u v _ ↦ dist_le_dist_add_dist hG o u v) hf

/-- **Sharpened subset geodesic hub lower bound**: if every pair of distinct vertices in `s` has
combined distance at least `b` to a hub `o : V`, then
`(s.ncard - 1) * (G.diam + 1) + b ≤ subsetRadioNumber G s + 2 * ∑ x ∈ s, G.dist x o`. -/
theorem subsetRadioNumber_add_two_mul_sum_dist_ge_of_le_dist_add [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s : Set V} (hs : 2 ≤ s.ncard) (o : V) {b : ℕ}
    (hb : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → b ≤ G.dist u o + G.dist v o) :
    (s.ncard - 1) * (G.diam + 1) + b ≤
      subsetRadioNumber G s + 2 * ∑ x ∈ s.toFinite.toFinset, G.dist x o :=
  subsetRadioNumber_add_two_mul_sum_ge_of_dist_le_add (φ := fun x ↦ G.dist x o) hG hs
    (fun u _ v _ _ ↦ dist_le_dist_add_dist hG o u v) hb

/-- **Subset geodesic hub lower bound**: for any finite connected graph `G`, any subset `s : Set V`
with `2 ≤ s.ncard`, and any hub `o : V`,
`(s.ncard - 1) * (G.diam + 1) + 1 ≤ subsetRadioNumber G s + 2 * ∑ x ∈ s, G.dist x o`. -/
theorem subsetRadioNumber_add_two_mul_sum_dist_ge [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s : Set V} (hs : 2 ≤ s.ncard) (o : V) :
    (s.ncard - 1) * (G.diam + 1) + 1 ≤
      subsetRadioNumber G s + 2 * ∑ x ∈ s.toFinite.toFinset, G.dist x o :=
  subsetRadioNumber_add_two_mul_sum_dist_ge_of_le_dist_add hG hs o
    fun _ _ _ _ hne ↦ one_le_dist_add_dist_of_ne hG hne o

/-- Off-subset hub refinement: when the hub `o` lies outside `s`, every vertex of `s` has positive
distance to `o`, improving the additive constant from `+ 1` to `+ 2`. -/
theorem subsetRadioNumber_add_two_mul_sum_dist_ge_of_notMem [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s : Set V} (hs : 2 ≤ s.ncard) {o : V} (ho : o ∉ s) :
    (s.ncard - 1) * (G.diam + 1) + 2 ≤
      subsetRadioNumber G s + 2 * ∑ x ∈ s.toFinite.toFinset, G.dist x o := by
  refine subsetRadioNumber_add_two_mul_sum_dist_ge_of_le_dist_add hG hs o fun u hu v hv _ ↦ ?_
  have h1 : 0 < G.dist u o := hG.pos_dist_of_ne fun h ↦ ho (h ▸ hu)
  have h2 : 0 < G.dist v o := hG.pos_dist_of_ne fun h ↦ ho (h ▸ hv)
  omega

/-- Sharpened subgraph ambient radio number geodesic hub lower bound with pairwise hub-distance sum
at least `b`. -/
theorem subgraphAmbientRadioNumber_add_two_mul_sum_dist_ge_of_le_dist_add [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {H : G.Subgraph} (hH : 2 ≤ H.verts.ncard) (o : V)
    {b : ℕ}
    (hb : ∀ ⦃u⦄, u ∈ H.verts → ∀ ⦃v⦄, v ∈ H.verts → u ≠ v → b ≤ G.dist u o + G.dist v o) :
    (H.verts.ncard - 1) * (G.diam + 1) + b ≤
      subgraphAmbientRadioNumber G H + 2 * ∑ x ∈ H.verts.toFinite.toFinset, G.dist x o := by
  rw [subgraphAmbientRadioNumber_def]
  exact subsetRadioNumber_add_two_mul_sum_dist_ge_of_le_dist_add hG hH o hb

/-- **Subgraph geodesic hub lower bound**: for any finite connected graph `G`, any subgraph `H`
with `2 ≤ H.verts.ncard`, and any hub `o : V`,
`(H.verts.ncard - 1) * (G.diam + 1) + 1 ≤ subgraphAmbientRadioNumber G H +
2 * ∑ x ∈ H.verts, G.dist x o`. -/
theorem subgraphAmbientRadioNumber_add_two_mul_sum_dist_ge [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {H : G.Subgraph} (hH : 2 ≤ H.verts.ncard) (o : V) :
    (H.verts.ncard - 1) * (G.diam + 1) + 1 ≤
      subgraphAmbientRadioNumber G H + 2 * ∑ x ∈ H.verts.toFinite.toFinset, G.dist x o := by
  rw [subgraphAmbientRadioNumber_def]
  exact subsetRadioNumber_add_two_mul_sum_dist_ge hG hH o

/-- Off-subgraph hub refinement: when `o ∉ H.verts`, the additive constant improves to `+ 2`. -/
theorem subgraphAmbientRadioNumber_add_two_mul_sum_dist_ge_of_notMem [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {H : G.Subgraph} (hH : 2 ≤ H.verts.ncard) {o : V}
    (ho : o ∉ H.verts) :
    (H.verts.ncard - 1) * (G.diam + 1) + 2 ≤
      subgraphAmbientRadioNumber G H + 2 * ∑ x ∈ H.verts.toFinite.toFinset, G.dist x o := by
  rw [subgraphAmbientRadioNumber_def]
  exact subsetRadioNumber_add_two_mul_sum_dist_ge_of_notMem hG hH ho

/-- **Global geodesic hub lower bound**: for any finite connected graph `G` on `2 ≤ Fintype.card V`
vertices and any hub `o : V`,
`(Fintype.card V - 1) * (G.diam + 1) + 1 ≤ diamRadioNumber G + 2 * ∑ x : V, G.dist x o`. -/
theorem diamRadioNumber_add_two_mul_sum_dist_ge [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) (o : V) :
    (Fintype.card V - 1) * (G.diam + 1) + 1 ≤ diamRadioNumber G + 2 * ∑ x : V, G.dist x o :=
  diamRadioNumber_add_two_mul_sum_ge_of_dist_le_add (φ := fun x ↦ G.dist x o) hG hV
    (fun u v _ ↦ dist_le_dist_add_dist hG o u v)
    (fun _ _ hne ↦ one_le_dist_add_dist_of_ne hG hne o)

end HubLowerBound

/-! ### 3. Consecutive-Triple Two-Step Excess Refinement -/

section ConsecutiveTriple

variable {V : Type*}

/-- **Local two-step jump bound**: for any ambient radio labeling `f` injective on `s : Finset V`
and any `r + 2 < s.card`, the two-step label jump `f v_{r + 2} - f v_r` along
`radioOrderEquiv s f hinj` is bounded below by the maximum of the sum of the two single-step bounds
and the direct two-step radio bound. -/
theorem radioOrderEquiv_two_step_max_le {G : SimpleGraph V} {s : Finset V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G (s : Set V) f) (hinj : Set.InjOn f ↑s) {r : ℕ}
    (hr : r + 2 < s.card) :
    max
        ((G.diam + 1 -
            G.dist (radioOrderEquiv s f hinj ⟨r, by omega⟩)
              (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩)) +
          (G.diam + 1 -
            G.dist (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩)
              (radioOrderEquiv s f hinj ⟨r + 2, hr⟩)))
        (G.diam + 1 -
          G.dist (radioOrderEquiv s f hinj ⟨r, by omega⟩)
            (radioOrderEquiv s f hinj ⟨r + 2, hr⟩)) ≤
      f (radioOrderEquiv s f hinj ⟨r + 2, hr⟩) -
        f (radioOrderEquiv s f hinj ⟨r, by omega⟩) := by
  have hlt01 : f (radioOrderEquiv s f hinj ⟨r, by omega⟩) <
      f (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩) :=
    strictMono_radioOrderEquiv s f hinj (Fin.mk_lt_mk.mpr (by omega))
  have hlt12 : f (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩) <
      f (radioOrderEquiv s f hinj ⟨r + 2, hr⟩) :=
    strictMono_radioOrderEquiv s f hinj (Fin.mk_lt_mk.mpr (by omega))
  have hstep1 : G.diam + 1 - G.dist (radioOrderEquiv s f hinj ⟨r, by omega⟩)
        (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩) ≤
      f (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩) -
        f (radioOrderEquiv s f hinj ⟨r, by omega⟩) :=
    radioOrderEquiv_step hf hinj (r := r) (by omega)
  have hstep2 : G.diam + 1 - G.dist (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩)
        (radioOrderEquiv s f hinj ⟨r + 2, hr⟩) ≤
      f (radioOrderEquiv s f hinj ⟨r + 2, hr⟩) -
        f (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩) :=
    radioOrderEquiv_step hf hinj (r := r + 1) hr
  have htwo := radioOrderEquiv_two_step hf hinj hr
  exact max_le (by omega) htwo

/-- **Subtraction-free global two-step bound (`Finset` form)**: replacing the two single-step
estimates at `r` and `r + 1` by the direct two-step separation between `v_r` and `v_{r + 2}` yields
`(s.card - 2) * (G.diam + 1) + φ u_min + φ u_max + φ v_r + 2 * φ v_{r + 1} + φ v_{r + 2} ≤
finsetLabelingSpan s f + 2 * (∑ x ∈ s, φ x) + G.dist v_r v_{r + 2}`. -/
theorem finsetLabelingSpan_add_two_mul_sum_add_dist_two_step_ge {G : SimpleGraph V}
    (hediam : G.ediam ≠ ⊤) {s : Finset V} {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G (s : Set V) f) {r : ℕ} (hr : r + 2 < s.card) :
    (s.card - 2) * (G.diam + 1) +
        φ (radioOrderEquiv s f (hf.injOn hediam) ⟨0, by omega⟩) +
        φ (radioOrderEquiv s f (hf.injOn hediam) ⟨s.card - 1, by omega⟩) +
        φ (radioOrderEquiv s f (hf.injOn hediam) ⟨r, by omega⟩) +
        2 * φ (radioOrderEquiv s f (hf.injOn hediam) ⟨r + 1, by omega⟩) +
        φ (radioOrderEquiv s f (hf.injOn hediam) ⟨r + 2, hr⟩) ≤
      finsetLabelingSpan s f + 2 * (∑ x ∈ s, φ x) +
        G.dist (radioOrderEquiv s f (hf.injOn hediam) ⟨r, by omega⟩)
          (radioOrderEquiv s f (hf.injOn hediam) ⟨r + 2, hr⟩) := by
  let hinj : Set.InjOn f ↑s := hf.injOn hediam
  have hs2 : 2 ≤ s.card := by omega
  let term : Fin (s.card - 1) → ℕ := fun i ↦
    (f (radioOrderEquiv s f hinj ⟨i.val + 1, by omega⟩) -
        f (radioOrderEquiv s f hinj ⟨i.val, by omega⟩)) +
      (φ (radioOrderEquiv s f hinj ⟨i.val, by omega⟩) +
        φ (radioOrderEquiv s f hinj ⟨i.val + 1, by omega⟩))
  have hspan_eq : finsetLabelingSpan s f + 2 * ∑ x ∈ s, φ x =
      φ (radioOrderEquiv s f hinj ⟨0, by omega⟩) +
        φ (radioOrderEquiv s f hinj ⟨s.card - 1, by omega⟩) +
        ∑ i : Fin (s.card - 1), term i :=
    finsetLabelingSpan_add_two_mul_sum_eq hs2 f hinj φ
  let i0 : Fin (s.card - 1) := ⟨r, by omega⟩
  let i1 : Fin (s.card - 1) := ⟨r + 1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let rest : Finset (Fin (s.card - 1)) := (Finset.univ.erase i1).erase i0
  have hi0_mem : i0 ∈ (Finset.univ : Finset (Fin (s.card - 1))).erase i1 :=
    Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩
  have hsum_split : ∑ i : Fin (s.card - 1), term i = term i0 + term i1 + ∑ i ∈ rest, term i := by
    have h1 := (Finset.add_sum_erase (Finset.univ : Finset (Fin (s.card - 1))) term
      (Finset.mem_univ i1)).symm
    have h0 := (Finset.add_sum_erase ((Finset.univ : Finset (Fin (s.card - 1))).erase i1) term
      hi0_mem).symm
    dsimp only [rest]
    omega
  have hcard_rest : rest.card = s.card - 3 := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem hi0_mem, Finset.card_erase_of_mem (Finset.mem_univ i1),
      Finset.card_fin]
    omega
  have hrest_lb : (s.card - 3) * (G.diam + 1) ≤ ∑ i ∈ rest, term i := by
    calc (s.card - 3) * (G.diam + 1)
      _ = ∑ _i ∈ rest, (G.diam + 1) := by simp [hcard_rest]
      _ ≤ ∑ i ∈ rest, term i := Finset.sum_le_sum fun i _ ↦
          diam_add_one_le_step_add_potential hediam hφ hf hinj (by omega)
  have hlt01 : f (radioOrderEquiv s f hinj ⟨r, by omega⟩) <
      f (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩) :=
    strictMono_radioOrderEquiv s f hinj (Fin.mk_lt_mk.mpr (by omega))
  have hlt12 : f (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩) <
      f (radioOrderEquiv s f hinj ⟨r + 2, hr⟩) :=
    strictMono_radioOrderEquiv s f hinj (Fin.mk_lt_mk.mpr (by omega))
  have htwo := radioOrderEquiv_two_step hf hinj hr
  have hdist_diam : G.dist (radioOrderEquiv s f hinj ⟨r, by omega⟩)
      (radioOrderEquiv s f hinj ⟨r + 2, hr⟩) ≤ G.diam := G.dist_le_diam hediam
  have hterm0 : term i0 =
      (f (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩) -
          f (radioOrderEquiv s f hinj ⟨r, by omega⟩)) +
        (φ (radioOrderEquiv s f hinj ⟨r, by omega⟩) +
          φ (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩)) := rfl
  have hterm1 : term i1 =
      (f (radioOrderEquiv s f hinj ⟨r + 2, hr⟩) -
          f (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩)) +
        (φ (radioOrderEquiv s f hinj ⟨r + 1, by omega⟩) +
          φ (radioOrderEquiv s f hinj ⟨r + 2, hr⟩)) := rfl
  have hmul : (s.card - 2) * (G.diam + 1) = (s.card - 3) * (G.diam + 1) + (G.diam + 1) := by
    rw [show s.card - 2 = (s.card - 3) + 1 by omega, Nat.add_one_mul]
  omega

/-- **Subtraction-free global two-step bound (`Set` form)** on a finite connected graph. -/
theorem setLabelingSpan_add_two_mul_sum_add_dist_two_step_ge [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s : Set V} {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) {r : ℕ} (hr : r + 2 < s.ncard) :
    have hcard : s.toFinite.toFinset.card = s.ncard :=
      (Set.ncard_eq_toFinset_card s s.toFinite).symm
    have hinj : Set.InjOn f ↑s.toFinite.toFinset := by
      simpa only [Set.Finite.coe_toFinset] using hf.injOn_of_connected hG
    (s.ncard - 2) * (G.diam + 1) +
        φ (radioOrderEquiv s.toFinite.toFinset f hinj ⟨0, by omega⟩) +
        φ (radioOrderEquiv s.toFinite.toFinset f hinj
            ⟨s.toFinite.toFinset.card - 1, by omega⟩) +
        φ (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r, by omega⟩) +
        2 * φ (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r + 1, by omega⟩) +
        φ (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r + 2, by omega⟩) ≤
      setLabelingSpan s f + 2 * (∑ x ∈ s.toFinite.toFinset, φ x) +
        G.dist (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r, by omega⟩)
          (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r + 2, by omega⟩) := by
  intro hcard _
  rw [← hcard, setLabelingSpan_eq_finsetLabelingSpan_toFinset]
  exact finsetLabelingSpan_add_two_mul_sum_add_dist_two_step_ge (ediam_ne_top_of_connected hG)
    (dist_le_add_toFinset hφ) (isRadioLabelingOn_toFinset hf) (by omega)

/-- **Explicit two-step excess refinement (`Finset` form)**: for any `r + 2 < s.card`, the
vertex-potential lower bound improves additively by the truncated natural-number two-step excess
`(φ v_r + 2 * φ v_{r + 1} + φ v_{r + 2}) - (G.diam + 1 + G.dist v_r v_{r + 2})`. -/
theorem finsetLabelingSpan_add_two_mul_sum_ge_add_two_step_excess {G : SimpleGraph V}
    (hediam : G.ediam ≠ ⊤) {s : Finset V} {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G (s : Set V) f) {r : ℕ} (hr : r + 2 < s.card) :
    (s.card - 1) * (G.diam + 1) +
        φ (radioOrderEquiv s f (hf.injOn hediam) ⟨0, by omega⟩) +
        φ (radioOrderEquiv s f (hf.injOn hediam) ⟨s.card - 1, by omega⟩) +
        ((φ (radioOrderEquiv s f (hf.injOn hediam) ⟨r, by omega⟩) +
            2 * φ (radioOrderEquiv s f (hf.injOn hediam) ⟨r + 1, by omega⟩) +
            φ (radioOrderEquiv s f (hf.injOn hediam) ⟨r + 2, hr⟩)) -
          (G.diam + 1 +
            G.dist (radioOrderEquiv s f (hf.injOn hediam) ⟨r, by omega⟩)
              (radioOrderEquiv s f (hf.injOn hediam) ⟨r + 2, hr⟩))) ≤
      finsetLabelingSpan s f + 2 * ∑ x ∈ s, φ x := by
  have hbase := finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add hediam (by omega) hφ hf
  have htwo := finsetLabelingSpan_add_two_mul_sum_add_dist_two_step_ge hediam hφ hf hr
  have hmul : (s.card - 1) * (G.diam + 1) = (s.card - 2) * (G.diam + 1) + (G.diam + 1) := by
    rw [show s.card - 1 = (s.card - 2) + 1 by omega, Nat.add_one_mul]
  omega

/-- **Explicit two-step excess refinement (`Set` form)** on a finite connected graph. -/
theorem setLabelingSpan_add_two_mul_sum_ge_add_two_step_excess [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s : Set V} {φ : V → ℕ}
    (hφ : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) {r : ℕ} (hr : r + 2 < s.ncard) :
    have hcard : s.toFinite.toFinset.card = s.ncard :=
      (Set.ncard_eq_toFinset_card s s.toFinite).symm
    have hinj : Set.InjOn f ↑s.toFinite.toFinset := by
      simpa only [Set.Finite.coe_toFinset] using hf.injOn_of_connected hG
    (s.ncard - 1) * (G.diam + 1) +
        φ (radioOrderEquiv s.toFinite.toFinset f hinj ⟨0, by omega⟩) +
        φ (radioOrderEquiv s.toFinite.toFinset f hinj
            ⟨s.toFinite.toFinset.card - 1, by omega⟩) +
        ((φ (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r, by omega⟩) +
            2 * φ (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r + 1, by omega⟩) +
            φ (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r + 2, by omega⟩)) -
          (G.diam + 1 +
            G.dist (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r, by omega⟩)
              (radioOrderEquiv s.toFinite.toFinset f hinj ⟨r + 2, by omega⟩))) ≤
      setLabelingSpan s f + 2 * ∑ x ∈ s.toFinite.toFinset, φ x := by
  intro hcard _
  rw [← hcard, setLabelingSpan_eq_finsetLabelingSpan_toFinset]
  exact finsetLabelingSpan_add_two_mul_sum_ge_add_two_step_excess (ediam_ne_top_of_connected hG)
    (dist_le_add_toFinset hφ) (isRadioLabelingOn_toFinset hf) (by omega)

/-- Global `Fintype` form of the explicit two-step excess refinement. -/
theorem labelingSpan_add_two_mul_sum_ge_add_two_step_excess [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {φ : V → ℕ}
    (hφ : ∀ ⦃u v : V⦄, u ≠ v → G.dist u v ≤ φ u + φ v) {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) {r : ℕ} (hr : r + 2 < Fintype.card V) :
    have hinj : Set.InjOn f ↑(Finset.univ : Finset V) :=
      (hf.isRadioLabelingOn _).injOn_of_connected hG
    (Fintype.card V - 1) * (G.diam + 1) +
        φ (radioOrderEquiv (Finset.univ : Finset V) f hinj ⟨0, by simp; omega⟩) +
        φ (radioOrderEquiv (Finset.univ : Finset V) f hinj
            ⟨(Finset.univ : Finset V).card - 1, by simp; omega⟩) +
        ((φ (radioOrderEquiv (Finset.univ : Finset V) f hinj ⟨r, by simp; omega⟩) +
            2 * φ (radioOrderEquiv (Finset.univ : Finset V) f hinj ⟨r + 1, by simp; omega⟩) +
            φ (radioOrderEquiv (Finset.univ : Finset V) f hinj ⟨r + 2, by simp; omega⟩)) -
          (G.diam + 1 +
            G.dist (radioOrderEquiv (Finset.univ : Finset V) f hinj ⟨r, by simp; omega⟩)
              (radioOrderEquiv (Finset.univ : Finset V) f hinj ⟨r + 2, by simp; omega⟩))) ≤
      labelingSpan f + 2 * ∑ x : V, φ x := by
  intro hinj
  have := hG.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have hr' : r + 2 < (Finset.univ : Finset V).card := by simpa using hr
  have hmain := finsetLabelingSpan_add_two_mul_sum_ge_add_two_step_excess hediam
    (fun u _ v _ hne ↦ hφ hne) (hf.isRadioLabelingOn _) hr'
  simpa only [Finset.card_univ, finsetLabelingSpan_univ] using hmain

end ConsecutiveTriple

/-! ### 4. Exact Radio Numbers of Benchmark Graph Families -/

section Benchmarks

variable {V : Type*}

/-- **Radio number of complete graphs on `Fin n`**:
`diamRadioNumber (⊤ : SimpleGraph (Fin n)) = n - 1` for every `n : ℕ` (with `0 - 1 = 0` and
`1 - 1 = 0`). -/
theorem diamRadioNumber_top_fin (n : ℕ) : diamRadioNumber (⊤ : SimpleGraph (Fin n)) = n - 1 := by
  rcases le_or_gt n 1 with hn | hn
  · have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    rw [diamRadioNumber_of_subsingleton]
    omega
  · have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    apply le_antisymm
    · have hf : IsDiamRadioLabeling (⊤ : SimpleGraph (Fin n)) Fin.val := by
        refine isDiamRadioLabeling_iff_le.mpr fun u v hne hle ↦ ?_
        rw [diam_top, dist_top_of_ne hne]
        have huv : u.val ≠ v.val := Fin.val_ne_of_ne hne
        omega
      refine (diamRadioNumber_le_labelingSpan hf).trans ?_
      have hmax : labelingMax (Fin.val : Fin n → ℕ) ≤ n - 1 := by
        rw [labelingMax_def, finsetLabelingMax_eq_sup' Finset.univ_nonempty]
        exact Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ by omega
      rw [labelingSpan_def]
      omega
    · refine le_diamRadioNumber_iff.mpr fun f hf ↦ ?_
      have hediam : (⊤ : SimpleGraph (Fin n)).ediam ≠ ⊤ := by simp [ediam_top]
      let hinj : Set.InjOn f ↑(Finset.univ : Finset (Fin n)) :=
        (hf.isRadioLabelingOn _).injOn hediam
      rw [← finsetLabelingSpan_univ,
        finsetLabelingSpan_eq_sum_radioOrderEquiv_sub Finset.univ_nonempty f hinj]
      calc n - 1
        _ = ∑ _r : Fin ((Finset.univ : Finset (Fin n)).card - 1), 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin, Finset.card_univ,
              Fintype.card_fin]
        _ ≤ _ := Finset.sum_le_sum fun r _ ↦ by
            have hlt : f (radioOrderEquiv (Finset.univ : Finset (Fin n)) f hinj
                  ⟨r.val, by omega⟩) <
                f (radioOrderEquiv (Finset.univ : Finset (Fin n)) f hinj
                  ⟨r.val + 1, by omega⟩) :=
              strictMono_radioOrderEquiv (Finset.univ : Finset (Fin n)) f hinj
                (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val))
            omega

/-- **Radio number of complete graphs**: for any finite vertex type `V`,
`diamRadioNumber (⊤ : SimpleGraph V) = Fintype.card V - 1`. -/
@[simp]
theorem diamRadioNumber_top [Fintype V] :
    diamRadioNumber (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := Fintype.equivFin V
      map_rel_iff' := by simp }
  rw [Iso.diamRadioNumber_eq e, diamRadioNumber_top_fin]

/-- Any star graph on a finite vertex set of cardinality at least `3` has diameter `2`. -/
theorem diam_starGraph_of_three_le_card [Fintype V] {r : V} (hm : 3 ≤ Fintype.card V) :
    (starGraph r).diam = 2 := by
  classical
  have hcard : 1 < (Finset.univ.erase r).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    omega
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hcard
  exact diam_starGraph_eq_two r
    ⟨u, v, Finset.ne_of_mem_erase hu, Finset.ne_of_mem_erase hv, huv⟩

/-- **Radio number of star graphs**: for any finite vertex type `V` with `3 ≤ Fintype.card V` and
any center vertex `r : V`, `diamRadioNumber (starGraph r) = Fintype.card V`. -/
theorem diamRadioNumber_starGraph [Fintype V] {r : V} (hm : 3 ≤ Fintype.card V) :
    diamRadioNumber (starGraph r) = Fintype.card V := by
  classical
  have hdiam : (starGraph r).diam = 2 := diam_starGraph_of_three_le_card hm
  apply le_antisymm
  · let leaves : Finset V := Finset.univ.erase r
    have hleaves_card : leaves.card = Fintype.card V - 1 := by
      dsimp only [leaves]
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    let σ : {x // x ∈ leaves} ≃ Fin (Fintype.card V - 1) :=
      (Fintype.equivFin {x // x ∈ leaves}).trans
        (finCongr ((Fintype.card_coe leaves).trans hleaves_card))
    let f : V → ℕ := fun x ↦ if hx : x ∈ leaves then (σ ⟨x, hx⟩).val + 2 else 0
    have hf : IsDiamRadioLabeling (starGraph r) f := by
      refine isDiamRadioLabeling_iff_le.mpr fun u v hne hle ↦ ?_
      rw [hdiam, dist_starGraph]
      by_cases hur : u = r
      · subst hur
        have hv : v ∈ leaves := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
        have hfu : f u = 0 := by simp [f, leaves]
        have hfv : f v = (σ ⟨v, hv⟩).val + 2 := by simp [f, hv]
        simp only [hne, ↓reduceIte, true_or]
        omega
      · have hu : u ∈ leaves := Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩
        have hfu : f u = (σ ⟨u, hu⟩).val + 2 := by simp [f, hu]
        by_cases hvr : v = r
        · subst hvr
          have hfv : f v = 0 := by simp [f, leaves]
          omega
        · have hv : v ∈ leaves := Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩
          have hfv : f v = (σ ⟨v, hv⟩).val + 2 := by simp [f, hv]
          have hσne : (σ ⟨u, hu⟩).val ≠ (σ ⟨v, hv⟩).val := by
            intro heq
            have hsub := σ.injective (Fin.ext heq)
            exact hne (congrArg Subtype.val hsub)
          simp only [hne, hur, hvr, or_self, ↓reduceIte]
          omega
    refine (diamRadioNumber_le_labelingSpan hf).trans ?_
    have hne_univ : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    have hmax : labelingMax f ≤ Fintype.card V := by
      rw [labelingMax_def, finsetLabelingMax_eq_sup' hne_univ]
      refine Finset.sup'_le hne_univ f fun x _ ↦ ?_
      by_cases hx : x ∈ leaves
      · have hlt : (σ ⟨x, hx⟩).val < Fintype.card V - 1 := (σ ⟨x, hx⟩).isLt
        simp only [f, hx, ↓reduceDIte]
        omega
      · simp only [f, hx, ↓reduceDIte]
        omega
    rw [labelingSpan_def]
    omega
  · have hhub := diamRadioNumber_add_two_mul_sum_dist_ge (connected_starGraph r) (by omega) r
    have hsum : ∑ x : V, (starGraph r).dist x r = Fintype.card V - 1 := by
      have hcongr : ∑ x : V, (starGraph r).dist x r =
          ∑ x ∈ Finset.univ.erase r, 1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun x ↦ (starGraph r).dist x r)
          (Finset.mem_univ r)]
        simp only [dist_self, zero_add]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxr : x ≠ r := Finset.ne_of_mem_erase hx
        rw [dist_starGraph]
        simp [hxr]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    rw [hdiam, hsum] at hhub
    omega

/-- **Radio number of `starGraph (0 : Fin m)`** for `3 ≤ m`: equals `m`. -/
theorem diamRadioNumber_starGraph_fin {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    diamRadioNumber (starGraph (0 : Fin m)) = m :=
  (diamRadioNumber_starGraph (by simpa using hm)).trans (Fintype.card_fin m)

/-- **Sharpness at `m = 2`**: on two vertices, `starGraph (0 : Fin 2)` is isomorphic (equal) to
`K_2` of diameter `1` rather than `2`, so its radio number is `1` rather than `2`. -/
@[simp]
theorem diamRadioNumber_starGraph_fin_two : diamRadioNumber (starGraph (0 : Fin 2)) = 1 := by
  have heq : starGraph (0 : Fin 2) = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v
    fin_cases u <;> fin_cases v <;> decide
  rw [heq, diamRadioNumber_top_fin_two]

/-- **Degenerate base case `m = 1`**: on `Fin 1`, `starGraph (0 : Fin 1)` has radio number `0`. -/
theorem diamRadioNumber_starGraph_fin_one : diamRadioNumber (starGraph (0 : Fin 1)) = 0 :=
  diamRadioNumber_of_subsingleton _

/-- **Radio number of $P_3$**: `diamRadioNumber (pathGraph 3) = 3`. -/
@[simp]
theorem diamRadioNumber_pathGraph_three : diamRadioNumber (pathGraph 3) = 3 := by
  have heq : pathGraph 3 = starGraph (1 : Fin 3) := by
    ext u v
    fin_cases u <;> fin_cases v <;> decide
  rw [heq, diamRadioNumber_starGraph (by decide : 3 ≤ Fintype.card (Fin 3)), Fintype.card_fin]

/-- **Radio number of $P_4$**: `diamRadioNumber (pathGraph 4) = 5`, matching the geodesic hub lower
bound at `o = 1` via the optimal labeling `![3, 0, 5, 2]`. -/
@[simp]
theorem diamRadioNumber_pathGraph_four : diamRadioNumber (pathGraph 4) = 5 := by
  apply le_antisymm
  · let f : Fin 4 → ℕ := ![3, 0, 5, 2]
    have hf : IsDiamRadioLabeling (pathGraph 4) f := by
      rw [isDiamRadioLabeling_iff]
      intro u v hne
      rw [diam_pathGraph, dist_pathGraph]
      fin_cases u <;> fin_cases v <;> simp_all [f]
    refine (diamRadioNumber_le_labelingSpan hf).trans ?_
    have hmax : labelingMax f ≤ 5 := by
      rw [labelingMax_def, finsetLabelingMax_eq_sup' Finset.univ_nonempty]
      refine Finset.sup'_le Finset.univ_nonempty f fun x _ ↦ ?_
      fin_cases x <;> decide
    rw [labelingSpan_def]
    omega
  · have hconn : (pathGraph 4).Connected :=
      connected_of_ediam_ne_top (by simp [ediam_pathGraph])
    have hhub := diamRadioNumber_add_two_mul_sum_dist_ge hconn (by decide) (1 : Fin 4)
    have hsum : ∑ x : Fin 4, (pathGraph 4).dist x 1 = 4 := by
      simp [Fin.sum_univ_four, dist_pathGraph]
    rw [diam_pathGraph, Fintype.card_fin, hsum] at hhub
    omega

/-- Three-vertex middle-triple excess helper on `pathGraph 5`: whenever `a, b, c : Fin 5` have
total distance `5` from the center `2` and both `(a, b)` and `(b, c)` alternate across `2`, `b`
must be one of the two leaves `0` or `4` while `a` and `c` are adjacent on the opposite branch,
producing a positive two-step excess
`(dist a 2 + 2 * dist b 2 + dist c 2) - (5 + dist a c) ≥ 1`. -/
private lemma one_le_middle_triple_excess_pathGraph_five {a b c : Fin 5}
    (hsum : (pathGraph 5).dist a 2 + (pathGraph 5).dist b 2 + (pathGraph 5).dist c 2 = 5)
    (ht1 : (pathGraph 5).dist a b = (pathGraph 5).dist a 2 + (pathGraph 5).dist b 2)
    (ht2 : (pathGraph 5).dist b c = (pathGraph 5).dist b 2 + (pathGraph 5).dist c 2) :
    1 ≤ ((pathGraph 5).dist a 2 + 2 * (pathGraph 5).dist b 2 + (pathGraph 5).dist c 2) -
      (5 + (pathGraph 5).dist a c) := by
  simp only [dist_pathGraph] at hsum ht1 ht2 ⊢
  omega

/-- **Radio number of $P_5$**: `diamRadioNumber (pathGraph 5) = 10`, where the single-step geodesic
hub lower bound gives `9` and the consecutive-triple two-step excess refinement at `r = 1` raises
the lower bound to `10`, matched by `![3, 7, 0, 10, 4]`. -/
@[simp]
theorem diamRadioNumber_pathGraph_five : diamRadioNumber (pathGraph 5) = 10 := by
  apply le_antisymm
  · let f : Fin 5 → ℕ := ![3, 7, 0, 10, 4]
    have hf : IsDiamRadioLabeling (pathGraph 5) f := by
      rw [isDiamRadioLabeling_iff]
      intro u v hne
      rw [diam_pathGraph, dist_pathGraph]
      fin_cases u <;> fin_cases v <;> simp_all [f]
    refine (diamRadioNumber_le_labelingSpan hf).trans ?_
    have hmax : labelingMax f ≤ 10 := by
      rw [labelingMax_def, finsetLabelingMax_eq_sup' Finset.univ_nonempty]
      refine Finset.sup'_le Finset.univ_nonempty f fun x _ ↦ ?_
      fin_cases x <;> decide
    rw [labelingSpan_def]
    omega
  · refine le_diamRadioNumber_iff.mpr fun f hf ↦ ?_
    have hediam : (pathGraph 5).ediam ≠ ⊤ := by simp [ediam_pathGraph]
    have hconn : (pathGraph 5).Connected := connected_of_ediam_ne_top hediam
    let s : Finset (Fin 5) := Finset.univ
    let hinj : Set.InjOn f ↑s := (hf.isRadioLabelingOn _).injOn hediam
    let v := radioOrderEquiv s f hinj
    let φ : Fin 5 → ℕ := fun x ↦ (pathGraph 5).dist x 2
    have hφ_tri : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → (pathGraph 5).dist x y ≤ φ x + φ y := by
      intro x _ y _ _
      calc (pathGraph 5).dist x y
        _ ≤ (pathGraph 5).dist x 2 + (pathGraph 5).dist 2 y := hconn.dist_triangle
        _ = φ x + φ y := by dsimp only [φ]; rw [(pathGraph 5).dist_comm (u := 2) (v := y)]
    have hsum_φ : ∑ x ∈ s, φ x = 6 := by
      dsimp only [s, φ]
      simp [Fin.sum_univ_five, dist_pathGraph]
    let u0 : Fin 5 := (v ⟨0, by simp [s]⟩).1
    let u1 : Fin 5 := (v ⟨1, by simp [s]⟩).1
    let u2 : Fin 5 := (v ⟨2, by simp [s]⟩).1
    let u3 : Fin 5 := (v ⟨3, by simp [s]⟩).1
    let u4 : Fin 5 := (v ⟨4, by simp [s]⟩).1
    have hhub := finsetLabelingSpan_add_two_mul_sum_ge_of_dist_le_add hediam
      (s := s) (by simp [s]) hφ_tri (hf.isRadioLabelingOn _)
    have hexcess := finsetLabelingSpan_add_two_mul_sum_ge_add_two_step_excess hediam
      (s := s) hφ_tri (hf.isRadioLabelingOn _) (r := 1) (by simp [s])
    have hcard_s : s.card = 5 := by simp [s]
    have hspan_s : finsetLabelingSpan s f = labelingSpan f := finsetLabelingSpan_univ f
    have hhub' : 20 + φ u0 + φ u4 ≤ labelingSpan f + 12 := by
      rw [diam_pathGraph, hsum_φ, hspan_s] at hhub
      change (s.card - 1) * (5 - 1 + 1) + φ u0 + φ u4 ≤ labelingSpan f + 2 * 6 at hhub
      rw [hcard_s] at hhub
      omega
    have hexcess' :
        20 + φ u0 + φ u4 + ((φ u1 + 2 * φ u2 + φ u3) - (5 + (pathGraph 5).dist u1 u3)) ≤
          labelingSpan f + 12 := by
      rw [diam_pathGraph, hsum_φ, hspan_s] at hexcess
      change (s.card - 1) * (5 - 1 + 1) + φ u0 + φ u4 +
          ((φ u1 + 2 * φ u2 + φ u3) - (5 - 1 + 1 + (pathGraph 5).dist u1 u3)) ≤
        labelingSpan f + 2 * 6 at hexcess
      rw [hcard_s] at hexcess
      exact hexcess
    by_cases h2 : 2 ≤ φ u0 + φ u4
    · omega
    · have hne04 : u0 ≠ u4 :=
        Subtype.coe_ne_coe.mpr (v.injective.ne (by decide))
      have hpos04 : 1 ≤ φ u0 + φ u4 := one_le_dist_add_dist_of_ne hconn hne04 2
      have hsum_u : φ u0 + φ u1 + φ u2 + φ u3 + φ u4 = 6 := by
        let g : ℕ → ℕ := fun i ↦ if hi : i < s.card then φ (v ⟨i, hi⟩).1 else 0
        have hcomp : ∑ i ∈ Finset.range s.card, g i = ∑ x ∈ s, φ x := by
          rw [← Fin.sum_univ_eq_sum_range g s.card,
            ← Finset.sum_coe_sort s φ,
            ← Equiv.sum_comp v (fun x : {x // x ∈ s} ↦ φ x.1)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [g, i.isLt, ↓reduceDIte]
        rw [hcard_s, hsum_φ] at hcomp
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hcomp
        simp only [g, show 0 < s.card by simp [s], show 1 < s.card by simp [s],
          show 2 < s.card by simp [s], show 3 < s.card by simp [s],
          show 4 < s.card by simp [s], ↓reduceDIte] at hcomp
        exact hcomp
      have hs0 := radioOrderEquiv_step (hf.isRadioLabelingOn _) hinj (r := 0) (by simp [s])
      have hs1 := radioOrderEquiv_step (hf.isRadioLabelingOn _) hinj (r := 1) (by simp [s])
      have hs2 := radioOrderEquiv_step (hf.isRadioLabelingOn _) hinj (r := 2) (by simp [s])
      have hs3 := radioOrderEquiv_step (hf.isRadioLabelingOn _) hinj (r := 3) (by simp [s])
      rw [diam_pathGraph] at hs0 hs1 hs2 hs3
      change 5 - (pathGraph 5).dist u0 u1 ≤ f u1 - f u0 at hs0
      change 5 - (pathGraph 5).dist u1 u2 ≤ f u2 - f u1 at hs1
      change 5 - (pathGraph 5).dist u2 u3 ≤ f u3 - f u2 at hs2
      change 5 - (pathGraph 5).dist u3 u4 ≤ f u4 - f u3 at hs3
      have hf0 : f u0 = labelingMin f := by
        rw [← finsetLabelingMin_univ]
        exact f_radioOrderEquiv_zero_eq_finsetLabelingMin Finset.univ_nonempty f hinj
      have hf4 : f u4 = labelingMax f := by
        rw [← finsetLabelingMax_univ]
        exact f_radioOrderEquiv_last_eq_finsetLabelingMax Finset.univ_nonempty f hinj
      have hlt01 : f u0 < f u1 :=
        strictMono_radioOrderEquiv s f hinj (Fin.mk_lt_mk.mpr (by decide))
      have hlt12 : f u1 < f u2 :=
        strictMono_radioOrderEquiv s f hinj (Fin.mk_lt_mk.mpr (by decide))
      have hlt23 : f u2 < f u3 :=
        strictMono_radioOrderEquiv s f hinj (Fin.mk_lt_mk.mpr (by decide))
      have hlt34 : f u3 < f u4 :=
        strictMono_radioOrderEquiv s f hinj (Fin.mk_lt_mk.mpr (by decide))
      have hspan_def : labelingSpan f = labelingMax f - labelingMin f := labelingSpan_def f
      have hd01 : (pathGraph 5).dist u0 u1 ≤ φ u0 + φ u1 :=
        hφ_tri (Finset.mem_univ _) (Finset.mem_univ _)
          (Subtype.coe_ne_coe.mpr (v.injective.ne (by decide)))
      have hd12 : (pathGraph 5).dist u1 u2 ≤ φ u1 + φ u2 :=
        hφ_tri (Finset.mem_univ _) (Finset.mem_univ _)
          (Subtype.coe_ne_coe.mpr (v.injective.ne (by decide)))
      have hd23 : (pathGraph 5).dist u2 u3 ≤ φ u2 + φ u3 :=
        hφ_tri (Finset.mem_univ _) (Finset.mem_univ _)
          (Subtype.coe_ne_coe.mpr (v.injective.ne (by decide)))
      have hd34 : (pathGraph 5).dist u3 u4 ≤ φ u3 + φ u4 :=
        hφ_tri (Finset.mem_univ _) (Finset.mem_univ _)
          (Subtype.coe_ne_coe.mpr (v.injective.ne (by decide)))
      by_cases hspan10 : 10 ≤ labelingSpan f
      · exact hspan10
      · have htight12 : (pathGraph 5).dist u1 u2 = φ u1 + φ u2 := by omega
        have htight23 : (pathGraph 5).dist u2 u3 = φ u2 + φ u3 := by omega
        have hsum123 : φ u1 + φ u2 + φ u3 = 5 := by omega
        have hex1 : 1 ≤ (φ u1 + 2 * φ u2 + φ u3) - (5 + (pathGraph 5).dist u1 u3) :=
          one_le_middle_triple_excess_pathGraph_five (a := u1) (b := u2) (c := u3)
            hsum123 htight12 htight23
        omega

end Benchmarks

end PaperLib.SimpleGraph
