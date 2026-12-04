module

public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Harper's Logarithmic Edge-Isoperimetric Inequality on the Binary Hypercube

This module proves Harper's (1964) / Bernstein–Hart–Lindsey logarithmic edge-isoperimetric
inequality for the $d$-dimensional binary hypercube graph $Q_d$: every subset
$C \subseteq \{0, 1\}^d$ satisfies
\[
  |C| \log_2 \frac{2^d}{|C|} \le |\partial_E C|,
\]
where $|\partial_E C|$ is the number of edges (equivalently outgoing cut arcs) crossing
between $C$ and its complement.

The proof proceeds by induction on the dimension $d$ using coordinate slicing along coordinate $0$
and convexity of the auxiliary function
\[
  G(x) = (1 - x) \ln(1 - x) + (1 + x) \ln(1 + x) - 2 (\ln 2) x
\]
on $[0, 1]$, deduced from $G(0) = G(1) = 0$ and $G''(x) = \frac{2}{1 - x^2} > 0$ on $(0, 1)$.

## Main results

- `PaperLib.SimpleGraph.card_mul_log_le_log_two_mul_outCutArcCount_hypercubeGraph`:
  natural-logarithm form `|C| * Real.log (2 ^ d / |C|) ≤ Real.log 2 * outCutArcCount C`.
- `PaperLib.SimpleGraph.card_mul_logb_two_le_outCutArcCount_hypercubeGraph`: base-2 logarithm form
  `|C| * Real.logb 2 (2 ^ d / |C|) ≤ outCutArcCount C`.
- `PaperLib.SimpleGraph.card_mul_logb_two_le_edgeCutCount_hypercubeGraph`:
  `SimpleGraph.edgeCutCount` form on `hypercubeGraph d`.
- Equality and sharpness witnesses (using `PaperLib.Subcube.vertexSlice` for half-cubes):
  `PaperLib.SimpleGraph.card_mul_logb_two_eq_outCutArcCount_halfCube`,
  `PaperLib.SimpleGraph.card_mul_logb_two_eq_edgeCutCount_halfCube`,
  `PaperLib.SimpleGraph.card_mul_logb_two_eq_outCutArcCount_empty`,
  `PaperLib.SimpleGraph.card_mul_logb_two_eq_outCutArcCount_univ`,
  `PaperLib.SimpleGraph.card_mul_logb_two_eq_outCutArcCount_zero_dim`,
  `PaperLib.SimpleGraph.card_mul_logb_two_eq_outCutArcCount_singleton`,
  `PaperLib.SimpleGraph.card_mul_logb_two_eq_outCutArcCount_singleton_one`, and
  `PaperLib.SimpleGraph.card_mul_logb_two_eq_outCutArcCount_singleton_two`.

## References

- L. H. Harper, *Optimal Assignments of Numbers to Vertices*, J. Soc. Indust. Appl. Math. 12(1)
  (1964), 131–135. DOI: `10.1137/0112012`.
- J. H. Lindsey, *Assignment of Numbers to Vertices*, Amer. Math. Monthly 71(5) (1964), 508–516.
  DOI: `10.1080/00029890.1964.11992272`.
- A. J. Bernstein, *Maximally Connected Arrays on the n-Cube*, SIAM J. Appl. Math. 15(6) (1967),
  1485–1489. DOI: `10.1137/0115129`.
- S. Hart, *A note on the edges of the n-cube*, Discrete Math. 14(2) (1976), 157–163.
  DOI: `10.1016/0012-365x(76)90058-3`.
- B. Bollobás and I. Leader, *Edge-isoperimetric inequalities in the grid*, Combinatorica 11(4)
  (1991), 299–314. DOI: `10.1007/bf01275667`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
- S. Jukna, *Extremal Combinatorics*, Springer, 2011. DOI: `10.1007/978-3-642-17364-6`.
-/

public section

open Finset Function SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Convexity of the binary entropy difference `G(x)` on `[0, 1]` -/

section AnalyticAux

private noncomputable def harperAux (x : ℝ) : ℝ :=
  (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) - 2 * Real.log 2 * x

private lemma harperAux_zero : harperAux 0 = 0 := by
  simp [harperAux]

private lemma harperAux_one : harperAux 1 = 0 := by
  simp only [harperAux, sub_self, zero_mul, zero_add, one_add_one_eq_two, mul_one, sub_self]

private lemma continuous_harperAux : Continuous harperAux := by
  have h1 : Continuous fun x : ℝ ↦ (1 - x) * Real.log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have h2 : Continuous fun x : ℝ ↦ (1 + x) * Real.log (1 + x) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have h3 : Continuous fun x : ℝ ↦ 2 * Real.log 2 * x :=
    continuous_const.mul continuous_id
  exact (h1.add h2).sub h3

private lemma hasDerivAt_harperAux {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    HasDerivAt harperAux (Real.log (1 + x) - Real.log (1 - x) - 2 * Real.log 2) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
      ((Real.log (1 - x) + 1) * (-1)) x :=
    (Real.hasDerivAt_mul_log (by linarith : 1 - x ≠ 0)).comp x hsub
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
      ((Real.log (1 + x) + 1) * 1) x :=
    (Real.hasDerivAt_mul_log (by linarith : 1 + x ≠ 0)).comp x hadd
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.log 2 * t) (2 * Real.log 2) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.log 2)
  change HasDerivAt (fun t : ℝ ↦
    (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) - 2 * Real.log 2 * t)
    (Real.log (1 + x) - Real.log (1 - x) - 2 * Real.log 2) x
  exact ((h1.add h2).sub h3).congr_deriv (by ring)

private lemma hasDerivAt_harperAuxDeriv {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * Real.log 2)
      (2 / (1 - x ^ 2)) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hl1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x :=
    (Real.hasDerivAt_log (by linarith : 1 + x ≠ 0)).comp x hadd
  have hl2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log (by linarith : 1 - x ≠ 0)).comp x hsub
  change HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * Real.log 2)
    (2 / (1 - x ^ 2)) x
  refine ((hl1.sub hl2).sub (hasDerivAt_const x (2 * Real.log 2))).congr_deriv ?_
  have h1mx : 1 - x ≠ 0 := by linarith
  have h1px : 1 + x ≠ 0 := by linarith
  have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith
  field_simp [h1mx, h1px, hsq]
  ring

private lemma convexOn_harperAux : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) harperAux := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * Real.log 2)
    (f'' := fun t ↦ 2 / (1 - t ^ 2))
    continuous_harperAux.continuousOn
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Icc] at hx
    exact (hasDerivAt_harperAux hx.1 hx.2).hasDerivWithinAt
  · rw [interior_Icc] at hx
    exact (hasDerivAt_harperAuxDeriv hx.1 hx.2).hasDerivWithinAt
  · rw [interior_Icc] at hx
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    positivity

private lemma harperAux_nonpos {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : harperAux x ≤ 0 := by
  have hx_eq : (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x := by simp
  have hconv := convexOn_harperAux.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr hx₁) hx₀ (sub_add_cancel 1 x)
  rwa [hx_eq, smul_eq_mul, smul_eq_mul, harperAux_zero, harperAux_one, mul_zero, mul_zero,
    add_zero] at hconv

private lemma harper_step_ineq (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * Real.log ((2 ^ (d + 1) : ℝ) / (a + b)) ≤
      a * Real.log ((2 ^ d : ℝ) / a) + b * Real.log ((2 ^ d : ℝ) / b) + |a - b| * Real.log 2 := by
  wlog hba : b ≤ a generalizing a b
  · have hab : a ≤ b := le_of_not_ge hba
    simpa [add_comm, abs_sub_comm] using this hb ha hab
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero, sub_zero, abs_of_nonneg ha, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rw [pow_succ, mul_div_right_comm,
        Real.log_mul (div_ne_zero (by positivity) ha_pos.ne') two_ne_zero]
      ring_nf; rfl
  · have ha_pos : 0 < a := lt_of_lt_of_le hb_pos hba
    have hab_pos : 0 < a + b := by linarith
    set m : ℝ := (a + b) / 2
    set x : ℝ := (a - b) / (a + b)
    have hm_pos : 0 < m := by positivity
    have hx₀ : 0 ≤ x := div_nonneg (sub_nonneg.mpr hba) hab_pos.le
    have hx₁ : x ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have h1mx : 0 < 1 - x := by
      have : x < 1 := (div_lt_one hab_pos).mpr (by linarith)
      linarith
    have h1px : 0 < 1 + x := by linarith
    have ha_eq : a = m * (1 + x) := by
      dsimp only [m, x]; field_simp [hab_pos.ne']; ring
    have hb_eq : b = m * (1 - x) := by
      dsimp only [m, x]; field_simp [hab_pos.ne']; ring
    have hdiff_eq : |a - b| = 2 * m * x := by
      rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      dsimp only [m, x]; field_simp [hab_pos.ne']
    have hsum_eq : a + b = 2 * m := by dsimp only [m]; ring
    have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
    have h2d1 : (2 ^ (d + 1) : ℝ) ≠ 0 := by positivity
    have hlog_lhs : Real.log ((2 ^ (d + 1) : ℝ) / (a + b)) =
        (d + 1) * Real.log 2 - (Real.log 2 + Real.log m) := by
      rw [Real.log_div h2d1 hab_pos.ne', Real.log_pow, hsum_eq,
        Real.log_mul two_ne_zero hm_pos.ne', Nat.cast_add, Nat.cast_one]
    have hlog_a : Real.log ((2 ^ d : ℝ) / a) =
        d * Real.log 2 - (Real.log m + Real.log (1 + x)) := by
      rw [Real.log_div h2d ha_pos.ne', Real.log_pow, ha_eq,
        Real.log_mul hm_pos.ne' h1px.ne']
    have hlog_b : Real.log ((2 ^ d : ℝ) / b) =
        d * Real.log 2 - (Real.log m + Real.log (1 - x)) := by
      rw [Real.log_div h2d hb_pos.ne', Real.log_pow, hb_eq,
        Real.log_mul hm_pos.ne' h1mx.ne']
    have hgap : a * Real.log ((2 ^ d : ℝ) / a) + b * Real.log ((2 ^ d : ℝ) / b) +
        |a - b| * Real.log 2 - (a + b) * Real.log ((2 ^ (d + 1) : ℝ) / (a + b)) =
        -m * harperAux x := by
      rw [hlog_lhs, hlog_a, hlog_b, hdiff_eq, hsum_eq, ha_eq, hb_eq]
      dsimp only [harperAux]
      ring
    have hnonneg : 0 ≤ -m * harperAux x :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (harperAux_nonpos hx₀ hx₁)
    linarith

end AnalyticAux

/-! ### Coordinate slicing in `Q_d` -/

section SliceInduction

private def sliceProj {d : ℕ} (b : Bool) (C : Finset (Fin (d + 1) → Bool)) :
    Finset (Fin d → Bool) :=
  Finset.univ.filter fun y ↦ (0 : Fin (d + 1)).insertNth b y ∈ C

private lemma mem_sliceProj {d : ℕ} {b : Bool} {C : Finset (Fin (d + 1) → Bool)}
    {y : Fin d → Bool} :
    y ∈ sliceProj b C ↔ (0 : Fin (d + 1)).insertNth b y ∈ C := by
  simp [sliceProj]

private lemma insertNth_succAbove_zero {d : ℕ} (x : Fin (d + 1) → Bool) :
    (0 : Fin (d + 1)).insertNth (x 0) (fun j ↦ x ((0 : Fin (d + 1)).succAbove j)) = x :=
  funext fun i ↦ by
    rcases Fin.eq_self_or_eq_succAbove (0 : Fin (d + 1)) i with rfl | ⟨j, rfl⟩ <;> simp

private lemma insertNth_zero_injective {d : ℕ} (b : Bool) :
    Function.Injective ((0 : Fin (d + 1)).insertNth (α := fun _ ↦ Bool) b) := fun _ _ h ↦
  funext fun j ↦ by simpa using congrFun h ((0 : Fin (d + 1)).succAbove j)

private lemma card_sliceProj_add {d : ℕ} (C : Finset (Fin (d + 1) → Bool)) :
    (sliceProj false C).card + (sliceProj true C).card = C.card := by
  have hbij : ∀ b : Bool, (Subcube.vertexSlice C 0 b).card = (sliceProj b C).card := fun b ↦
    (Finset.card_bij (fun y _ ↦ (0 : Fin (d + 1)).insertNth b y)
      (fun y hy ↦ Subcube.mem_vertexSlice_iff.mpr ⟨mem_sliceProj.mp hy, by simp⟩)
      (fun _ _ _ _ h ↦ insertNth_zero_injective b h)
      (fun x hx ↦ by
        obtain ⟨hxC, hx0⟩ := Subcube.mem_vertexSlice_iff.mp hx
        have hxeq := insertNth_succAbove_zero x
        rw [hx0] at hxeq
        exact ⟨fun j ↦ x ((0 : Fin (d + 1)).succAbove j),
          mem_sliceProj.mpr (by rwa [hxeq]), hxeq⟩)).symm
  rw [← hbij false, ← hbij true]
  exact Subcube.card_vertexSlice_add_not C 0 false

private lemma adj_insertNth_same_iff {d : ℕ} (b : Bool) (y₁ y₂ : Fin d → Bool) :
    (hypercubeGraph (d + 1)).Adj ((0 : Fin (d + 1)).insertNth b y₁)
        ((0 : Fin (d + 1)).insertNth b y₂) ↔
      (hypercubeGraph d).Adj y₁ y₂ := by
  simp only [hypercubeGraph_adj]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ?_, fun ⟨j, hne, heq⟩ ↦
    ⟨(0 : Fin (d + 1)).succAbove j, by simpa using hne, fun i hi ↦ by
      rcases Fin.eq_self_or_eq_succAbove (0 : Fin (d + 1)) i with rfl | ⟨j', rfl⟩
      · simp
      · simpa using heq j' (fun h ↦ hi (congrArg (0 : Fin (d + 1)).succAbove h))⟩⟩
  rcases Fin.eq_self_or_eq_succAbove (0 : Fin (d + 1)) i with rfl | ⟨j, rfl⟩
  · simp at hne
  · exact ⟨j, by simpa using hne, fun j' hj' ↦ by
      simpa using heq ((0 : Fin (d + 1)).succAbove j')
        (fun h' ↦ hj' (Fin.succAbove_right_injective h'))⟩

private lemma adj_insertNth_not {d : ℕ} (b : Bool) (y : Fin d → Bool) :
    (hypercubeGraph (d + 1)).Adj ((0 : Fin (d + 1)).insertNth b y)
      ((0 : Fin (d + 1)).insertNth (!b) y) :=
  hypercubeGraph_adj.mpr ⟨0, by cases b <;> simp, fun i hi ↦ by
    rcases Fin.eq_self_or_eq_succAbove (0 : Fin (d + 1)) i with rfl | ⟨j, rfl⟩
    · exact (hi rfl).elim
    · simp⟩

private lemma outCutArcCount_hypercubeGraph_succ_ge {d : ℕ} (C : Finset (Fin (d + 1) → Bool)) :
    (hypercubeGraph d).toDigraph.outCutArcCount (sliceProj false C) +
      (hypercubeGraph d).toDigraph.outCutArcCount (sliceProj true C) +
      (sliceProj false C \ sliceProj true C).card +
      (sliceProj true C \ sliceProj false C).card ≤
      (hypercubeGraph (d + 1)).toDigraph.outCutArcCount C := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter, Digraph.outCutArcCount_eq_card_filter,
    Digraph.outCutArcCount_eq_card_filter]
  let E := Finset.univ.filter fun p : (Fin (d + 1) → Bool) × (Fin (d + 1) → Bool) ↦
    p.1 ∈ C ∧ p.2 ∉ C ∧ (hypercubeGraph (d + 1)).Adj p.1 p.2
  let Ep (b₁ b₂ : Bool) := E.filter fun p ↦ p.1 0 = b₁ ∧ p.2 0 = b₂
  have hd : ∀ b₁ b₂ c₁ c₂, (b₁, b₂) ≠ (c₁, c₂) → Disjoint (Ep b₁ b₂) (Ep c₁ c₂) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hsum : (Ep false false).card + (Ep true true).card +
      (Ep false true).card + (Ep true false).card ≤ E.card := by
    have hcard := Finset.card_le_card (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _) :
      ((Ep false false ∪ Ep true true) ∪ Ep false true) ∪ Ep true false ⊆ E)
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd _ _ _ _ (by decide), hd _ _ _ _ (by decide)⟩,
          hd _ _ _ _ (by decide)⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hd _ _ _ _ (by decide), hd _ _ _ _ (by decide)⟩),
      Finset.card_union_of_disjoint (hd _ _ _ _ (by decide))] at hcard
  have hsame : ∀ b : Bool, (Finset.univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) ↦
      p.1 ∈ sliceProj b C ∧ p.2 ∉ sliceProj b C ∧ (hypercubeGraph d).Adj p.1 p.2).card ≤
      (Ep b b).card := fun b ↦
    Finset.card_le_card_of_injOn
      (fun p ↦ ((0 : Fin (d + 1)).insertNth b p.1, (0 : Fin (d + 1)).insertNth b p.2))
      (fun p hp ↦ by
        simp only [Finset.mem_coe, Ep, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨mem_sliceProj.mp hp.1, fun h ↦ hp.2.1 (mem_sliceProj.mpr h),
          (adj_insertNth_same_iff b p.1 p.2).mpr hp.2.2⟩, by simp, by simp⟩)
      (fun _ _ _ _ h ↦ Prod.ext (insertNth_zero_injective b (congrArg Prod.fst h))
        (insertNth_zero_injective b (congrArg Prod.snd h)))
  have hcross : ∀ b : Bool, (sliceProj b C \ sliceProj (!b) C).card ≤ (Ep b (!b)).card :=
    fun b ↦ Finset.card_le_card_of_injOn
      (fun y ↦ ((0 : Fin (d + 1)).insertNth b y, (0 : Fin (d + 1)).insertNth (!b) y))
      (fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)
        simp only [Finset.mem_coe, Ep, E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨mem_sliceProj.mp hy1, fun h ↦ hy2 (mem_sliceProj.mpr h),
          adj_insertNth_not b y⟩, by simp, by simp⟩)
      (fun _ _ _ _ h ↦ insertNth_zero_injective b (congrArg Prod.fst h))
  have hc0 := hsame false; have hc1 := hsame true
  have hx0 := hcross false; have hx1 := hcross true
  have hE : E.card = #(Finset.univ.filter fun p : (Fin (d + 1) → Bool) × (Fin (d + 1) → Bool) ↦
      p.1 ∈ C ∧ p.2 ∉ C ∧ (hypercubeGraph (d + 1)).toDigraph.Adj p.1 p.2) := by
    simp only [E, toDigraph_adj]
  simp only [toDigraph_adj, Bool.not_false, Bool.not_true] at *; omega

private lemma abs_card_sub_le_sdiff_add {α : Type*} [DecidableEq α] (A₀ A₁ : Finset α) :
    |(A₀.card : ℝ) - (A₁.card : ℝ)| ≤ ((A₀ \ A₁).card + (A₁ \ A₀).card : ℝ) := by
  have hd₀ : A₀.card ≤ (A₀ \ A₁).card + A₁.card := by
    have := Finset.card_sdiff_add_card_inter A₀ A₁
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A₀) (s₂ := A₁)); omega
  have hd₁ : A₁.card ≤ (A₁ \ A₀).card + A₀.card := by
    have := Finset.card_sdiff_add_card_inter A₁ A₀
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A₁) (s₂ := A₀)); omega
  have hd₀' : (A₀.card : ℝ) - (A₁.card : ℝ) ≤ ((A₀ \ A₁).card + (A₁ \ A₀).card : ℝ) := by
    exact_mod_cast (by omega : (A₀.card : ℤ) - A₁.card ≤ (A₀ \ A₁).card + (A₁ \ A₀).card)
  have hd₁' : -((A₀ \ A₁).card + (A₁ \ A₀).card : ℝ) ≤ (A₀.card : ℝ) - (A₁.card : ℝ) := by
    exact_mod_cast (by omega : -((A₀ \ A₁).card + (A₁ \ A₀).card : ℤ) ≤ A₀.card - A₁.card)
  exact abs_le.mpr ⟨hd₁', hd₀'⟩

private lemma edgeCutCount_eq_outCutArcCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    G.edgeCutCount W = G.toDigraph.outCutArcCount W := by
  classical
  rw [edgeCutCount_eq_card_filter, Digraph.outCutArcCount_eq_card_filter]
  congr 1
  ext p
  simp [toDigraph_adj]

end SliceInduction

/-! ### Harper's logarithmic edge-isoperimetric inequality -/

section MainInequality

/-- **Harper's edge-isoperimetric inequality** (natural logarithm form): for every dimension `d`
and every subset `C` of the binary `d`-cube `Q_d`,
`|C| * Real.log (2 ^ d / |C|) ≤ Real.log 2 * outCutArcCount C`. -/
theorem card_mul_log_le_log_two_mul_outCutArcCount_hypercubeGraph (d : ℕ)
    (C : Finset (Fin d → Bool)) :
    (C.card : ℝ) * Real.log ((2 ^ d : ℝ) / (C.card : ℝ)) ≤
      Real.log 2 * ((hypercubeGraph d).toDigraph.outCutArcCount C : ℝ) := by
  induction d with
  | zero =>
    have hcard : C.card ≤ 1 := by simpa using Finset.card_le_univ C
    have hcut_nonneg : (0 : ℝ) ≤
        Real.log 2 * ((hypercubeGraph 0).toDigraph.outCutArcCount C : ℝ) :=
      mul_nonneg (Real.log_pos one_lt_two).le (Nat.cast_nonneg _)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · simpa [h0] using hcut_nonneg
    · simpa [h1] using hcut_nonneg
  | succ d ih =>
    let C₀ := sliceProj false C
    let C₁ := sliceProj true C
    have hcard : C₀.card + C₁.card = C.card := card_sliceProj_add C
    have hcardR : (C.card : ℝ) = (C₀.card : ℝ) + (C₁.card : ℝ) := by exact_mod_cast hcard.symm
    have ih₀ := ih C₀
    have ih₁ := ih C₁
    have hstep := harper_step_ineq d (Nat.cast_nonneg C₀.card) (Nat.cast_nonneg C₁.card)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have habs : |(C₀.card : ℝ) - (C₁.card : ℝ)| ≤
        ((C₀ \ C₁).card + (C₁ \ C₀).card : ℝ) := abs_card_sub_le_sdiff_add C₀ C₁
    have hcut_nat :
        (hypercubeGraph d).toDigraph.outCutArcCount C₀ +
          (hypercubeGraph d).toDigraph.outCutArcCount C₁ +
          (C₀ \ C₁).card + (C₁ \ C₀).card ≤
          (hypercubeGraph (d + 1)).toDigraph.outCutArcCount C :=
      outCutArcCount_hypercubeGraph_succ_ge C
    have hcutR :
        ((hypercubeGraph d).toDigraph.outCutArcCount C₀ : ℝ) +
          ((hypercubeGraph d).toDigraph.outCutArcCount C₁ : ℝ) +
          ((C₀ \ C₁).card + (C₁ \ C₀).card : ℝ) ≤
          ((hypercubeGraph (d + 1)).toDigraph.outCutArcCount C : ℝ) := by
      exact_mod_cast (by omega :
        (hypercubeGraph d).toDigraph.outCutArcCount C₀ +
          (hypercubeGraph d).toDigraph.outCutArcCount C₁ +
          ((C₀ \ C₁).card + (C₁ \ C₀).card) ≤
          (hypercubeGraph (d + 1)).toDigraph.outCutArcCount C)
    calc (C.card : ℝ) * Real.log ((2 ^ (d + 1) : ℝ) / (C.card : ℝ))
        = ((C₀.card : ℝ) + (C₁.card : ℝ)) *
            Real.log ((2 ^ (d + 1) : ℝ) / ((C₀.card : ℝ) + (C₁.card : ℝ))) := by rw [hcardR]
      _ ≤ (C₀.card : ℝ) * Real.log ((2 ^ d : ℝ) / (C₀.card : ℝ)) +
            (C₁.card : ℝ) * Real.log ((2 ^ d : ℝ) / (C₁.card : ℝ)) +
            |(C₀.card : ℝ) - (C₁.card : ℝ)| * Real.log 2 := hstep
      _ ≤ Real.log 2 * ((hypercubeGraph d).toDigraph.outCutArcCount C₀ : ℝ) +
            Real.log 2 * ((hypercubeGraph d).toDigraph.outCutArcCount C₁ : ℝ) +
            ((C₀ \ C₁).card + (C₁ \ C₀).card : ℝ) * Real.log 2 := by
          have := mul_le_mul_of_nonneg_right habs hlog2.le
          linarith
      _ = Real.log 2 * (((hypercubeGraph d).toDigraph.outCutArcCount C₀ : ℝ) +
            ((hypercubeGraph d).toDigraph.outCutArcCount C₁ : ℝ) +
            ((C₀ \ C₁).card + (C₁ \ C₀).card : ℝ)) := by ring
      _ ≤ Real.log 2 * ((hypercubeGraph (d + 1)).toDigraph.outCutArcCount C : ℝ) :=
          mul_le_mul_of_nonneg_left hcutR hlog2.le

/-- **Harper's edge-isoperimetric inequality** (base-2 logarithm form): for every dimension `d`
and every subset `C` of the binary `d`-cube `Q_d`,
`|C| * Real.logb 2 (2 ^ d / |C|) ≤ outCutArcCount C`. -/
theorem card_mul_logb_two_le_outCutArcCount_hypercubeGraph (d : ℕ)
    (C : Finset (Fin d → Bool)) :
    (C.card : ℝ) * Real.logb 2 ((2 ^ d : ℝ) / (C.card : ℝ)) ≤
      ((hypercubeGraph d).toDigraph.outCutArcCount C : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← Real.log_div_log, ← mul_div_assoc, div_le_iff₀ hlog2, mul_comm _ (Real.log 2)]
  exact card_mul_log_le_log_two_mul_outCutArcCount_hypercubeGraph d C

/-- **Harper's edge-isoperimetric inequality** for `SimpleGraph.edgeCutCount`: for every
dimension `d` and every subset `C` of `Q_d`,
`|C| * Real.logb 2 (2 ^ d / |C|) ≤ edgeCutCount C`. -/
theorem card_mul_logb_two_le_edgeCutCount_hypercubeGraph (d : ℕ)
    (C : Finset (Fin d → Bool)) [DecidableRel (hypercubeGraph d).Adj] :
    (C.card : ℝ) * Real.logb 2 ((2 ^ d : ℝ) / (C.card : ℝ)) ≤
      ((hypercubeGraph d).edgeCutCount C : ℝ) := by
  rw [edgeCutCount_eq_outCutArcCount]
  exact card_mul_logb_two_le_outCutArcCount_hypercubeGraph d C

end MainInequality

/-! ### Sharpness and equality witnesses -/

section SharpnessWitnesses

private lemma card_halfCube (d : ℕ) :
    (Subcube.vertexSlice (Finset.univ : Finset (Fin (d + 1) → Bool)) 0 false).card = 2 ^ d := by
  have hu : sliceProj false (Finset.univ : Finset (Fin (d + 1) → Bool)) = Finset.univ := by
    ext y; simp [mem_sliceProj]
  have hbij :
      (Subcube.vertexSlice (Finset.univ : Finset (Fin (d + 1) → Bool)) 0 false).card =
        (sliceProj false (Finset.univ : Finset (Fin (d + 1) → Bool))).card :=
    (Finset.card_bij (fun y _ ↦ (0 : Fin (d + 1)).insertNth false y)
      (fun y hy ↦ Subcube.mem_vertexSlice_iff.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun _ _ _ _ h ↦ insertNth_zero_injective false h)
      (fun x hx ↦ by
        obtain ⟨_, hx0⟩ := Subcube.mem_vertexSlice_iff.mp hx
        have hxeq := insertNth_succAbove_zero x
        rw [hx0] at hxeq
        exact ⟨fun j ↦ x ((0 : Fin (d + 1)).succAbove j),
          mem_sliceProj.mpr (Finset.mem_univ _), hxeq⟩)).symm
  rw [hbij, hu, Finset.card_univ, Fintype.card_pi]
  simp

private lemma outCutArcCount_halfCube (d : ℕ) :
    (hypercubeGraph (d + 1)).toDigraph.outCutArcCount
        (Subcube.vertexSlice (Finset.univ : Finset (Fin (d + 1) → Bool)) 0 false) =
      2 ^ d := by
  classical
  let H : Finset (Fin (d + 1) → Bool) := Subcube.vertexSlice Finset.univ 0 false
  have hcard : H.card = 2 ^ d := card_halfCube d
  rw [← hcard, Digraph.outCutArcCount_eq_card_filter]
  have huniq : ∀ p : (Fin (d + 1) → Bool) × (Fin (d + 1) → Bool),
      p.1 ∈ H ∧ p.2 ∉ H ∧ (hypercubeGraph (d + 1)).Adj p.1 p.2 →
      p.2 = Function.update p.1 0 true := fun p ⟨hp1, hp2, hadj⟩ ↦ by
    obtain ⟨j, _, heq⟩ := hypercubeGraph_adj.mp hadj
    have h10 : p.1 0 = false := (Subcube.mem_vertexSlice_iff.mp hp1).2
    have h20 : p.2 0 = true := by
      cases h : p.2 0
      · exact (hp2 (Subcube.mem_vertexSlice_iff.mpr ⟨Finset.mem_univ _, h⟩)).elim
      · rfl
    have hj0 : j = 0 := by
      by_contra hj0
      have := heq 0 (Ne.symm hj0)
      rw [h10, h20] at this
      simp at this
    subst hj0
    ext r
    by_cases hr : r = 0
    · subst hr; simp [h20]
    · simp [hr, (heq r hr).symm]
  exact Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
    (fun p₁ hp₁ p₂ hp₂ hfst ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toDigraph_adj] at hp₁ hp₂
      exact Prod.ext hfst (by rw [huniq p₁ hp₁, huniq p₂ hp₂, hfst]))
    (fun u hu ↦ ⟨(u, Function.update u 0 true), by
      have hu0 : u 0 = false := (Subcube.mem_vertexSlice_iff.mp hu).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toDigraph_adj]
      exact ⟨hu, fun h ↦ by
          have := (Subcube.mem_vertexSlice_iff.mp h).2; simp at this,
        adj_hypercubeGraph_update u 0 (by simp [hu0])⟩, rfl⟩)

/-- **Half-cube equality witness**: the half-cube `Subcube.vertexSlice Finset.univ 0 false` in
`Q_{d+1}` attains equality in Harper's logarithmic edge-isoperimetric inequality. -/
theorem card_mul_logb_two_eq_outCutArcCount_halfCube (d : ℕ) :
    ((Subcube.vertexSlice (Finset.univ : Finset (Fin (d + 1) → Bool)) 0 false).card : ℝ) *
        Real.logb 2 ((2 ^ (d + 1) : ℝ) /
          ((Subcube.vertexSlice (Finset.univ : Finset (Fin (d + 1) → Bool)) 0 false).card : ℝ)) =
      ((hypercubeGraph (d + 1)).toDigraph.outCutArcCount
        (Subcube.vertexSlice (Finset.univ : Finset (Fin (d + 1) → Bool)) 0 false) : ℝ) := by
  rw [card_halfCube, outCutArcCount_halfCube]
  push_cast
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [pow_succ, mul_div_cancel_left₀ _ h2d, Real.logb_self_eq_one one_lt_two, mul_one]

/-- **Half-cube equality witness** for `SimpleGraph.edgeCutCount`: the half-cube
`Subcube.vertexSlice Finset.univ 0 false` in `Q_{d+1}` attains equality in
`card_mul_logb_two_le_edgeCutCount_hypercubeGraph`. -/
theorem card_mul_logb_two_eq_edgeCutCount_halfCube (d : ℕ)
    [DecidableRel (hypercubeGraph (d + 1)).Adj] :
    ((Subcube.vertexSlice (Finset.univ : Finset (Fin (d + 1) → Bool)) 0 false).card : ℝ) *
        Real.logb 2 ((2 ^ (d + 1) : ℝ) /
          ((Subcube.vertexSlice (Finset.univ : Finset (Fin (d + 1) → Bool)) 0 false).card : ℝ)) =
      ((hypercubeGraph (d + 1)).edgeCutCount
        (Subcube.vertexSlice (Finset.univ : Finset (Fin (d + 1) → Bool)) 0 false) : ℝ) := by
  rw [edgeCutCount_eq_outCutArcCount]
  exact card_mul_logb_two_eq_outCutArcCount_halfCube d

/-- **Empty-set boundary witness**: the empty subset `∅` attains equality (`0 = 0`) in Harper's
logarithmic edge-isoperimetric inequality. -/
theorem card_mul_logb_two_eq_outCutArcCount_empty (d : ℕ) :
    ((∅ : Finset (Fin d → Bool)).card : ℝ) *
        Real.logb 2 ((2 ^ d : ℝ) / ((∅ : Finset (Fin d → Bool)).card : ℝ)) =
      ((hypercubeGraph d).toDigraph.outCutArcCount ∅ : ℝ) := by
  simp

/-- **Full-cube boundary witness**: `Finset.univ` attains equality (`0 = 0`) in Harper's
logarithmic edge-isoperimetric inequality. -/
theorem card_mul_logb_two_eq_outCutArcCount_univ (d : ℕ) :
    ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) *
        Real.logb 2 ((2 ^ d : ℝ) / ((Finset.univ : Finset (Fin d → Bool)).card : ℝ)) =
      ((hypercubeGraph d).toDigraph.outCutArcCount Finset.univ : ℝ) := by
  have hu : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by simp [Fintype.card_pi]
  rw [hu, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity), Real.logb_one, mul_zero,
    Digraph.outCutArcCount_univ, Nat.cast_zero]

/-- **Zero-dimensional boundary witness**: in `Q_0`, every subset `C` attains equality (`0 = 0`)
in Harper's logarithmic edge-isoperimetric inequality. -/
theorem card_mul_logb_two_eq_outCutArcCount_zero_dim (C : Finset (Fin 0 → Bool)) :
    (C.card : ℝ) * Real.logb 2 ((2 ^ 0 : ℝ) / (C.card : ℝ)) =
      ((hypercubeGraph 0).toDigraph.outCutArcCount C : ℝ) := by
  have hle : C.card ≤ 1 := by simpa using Finset.card_le_univ C
  have hbot : (hypercubeGraph 0).toDigraph = ⊥ := by
    ext u v
    simp [toDigraph_adj, hypercubeGraph_adj]
  rw [hbot, Digraph.outCutArcCount_bot, Nat.cast_zero]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Singleton sharpness witness**: every singleton `{x}` in `Q_d` attains equality (`d = d`)
in Harper's logarithmic edge-isoperimetric inequality. -/
theorem card_mul_logb_two_eq_outCutArcCount_singleton (d : ℕ) (x : Fin d → Bool) :
    (({x} : Finset (Fin d → Bool)).card : ℝ) *
        Real.logb 2 ((2 ^ d : ℝ) / (({x} : Finset (Fin d → Bool)).card : ℝ)) =
      ((hypercubeGraph d).toDigraph.outCutArcCount {x} : ℝ) := by
  classical
  have hcut : (hypercubeGraph d).toDigraph.outCutArcCount {x} = d := by
    rw [Digraph.outCutArcCount_eq_card_filter]
    have hbij :
        (Finset.univ : Finset (Fin d)).card =
          #(Finset.univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) ↦
            p.1 ∈ ({x} : Finset (Fin d → Bool)) ∧
              p.2 ∉ ({x} : Finset (Fin d → Bool)) ∧
              (hypercubeGraph d).toDigraph.Adj p.1 p.2) :=
      Finset.card_bij (fun i _ ↦ (x, Function.update x i (!x i)))
        (fun i _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and,
            toDigraph_adj]
          refine ⟨fun h ↦ ?_, adj_hypercubeGraph_update x i (by simp)⟩
          have h0 := congrFun h i
          simp at h0)
        (fun i₁ _ i₂ _ heq ↦ by
          by_contra hne
          have h0 := congrFun (congrArg Prod.snd heq) i₁
          simp [hne] at h0)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and,
            toDigraph_adj] at hp
          rcases hp with ⟨rfl, _, hadj⟩
          obtain ⟨i, hi⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
          exact ⟨i, Finset.mem_univ _, Prod.ext rfl hi.symm⟩)
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcut, Finset.card_singleton, Nat.cast_one, one_mul, div_one,
    show (2 ^ d : ℝ) = (2 : ℝ) ^ (d : ℝ) from by norm_cast,
    Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]

/-- **1-cube singleton witness**: `{fun _ ↦ false}` in `Q_1` attains equality (`1 = 1`). -/
theorem card_mul_logb_two_eq_outCutArcCount_singleton_one :
    (({fun _ : Fin 1 ↦ false} : Finset (Fin 1 → Bool)).card : ℝ) *
        Real.logb 2 ((2 ^ 1 : ℝ) /
          (({fun _ : Fin 1 ↦ false} : Finset (Fin 1 → Bool)).card : ℝ)) =
      ((hypercubeGraph 1).toDigraph.outCutArcCount {fun _ : Fin 1 ↦ false} : ℝ) :=
  card_mul_logb_two_eq_outCutArcCount_singleton 1 (fun _ ↦ false)

/-- **2-cube singleton witness**: `{fun _ ↦ false}` in `Q_2` attains equality (`2 = 2`). -/
theorem card_mul_logb_two_eq_outCutArcCount_singleton_two :
    (({fun _ : Fin 2 ↦ false} : Finset (Fin 2 → Bool)).card : ℝ) *
        Real.logb 2 ((2 ^ 2 : ℝ) /
          (({fun _ : Fin 2 ↦ false} : Finset (Fin 2 → Bool)).card : ℝ)) =
      ((hypercubeGraph 2).toDigraph.outCutArcCount {fun _ : Fin 2 ↦ false} : ℝ) :=
  card_mul_logb_two_eq_outCutArcCount_singleton 2 (fun _ ↦ false)

end SharpnessWitnesses

end PaperLib.SimpleGraph
