module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationCell
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.Path

import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationNorm
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Homotopy.PuncturedStarConvex

/-!
# Cell-Peeling Loop Compression for Finite Simplicial Sets

This module proves that peeling a maximal nondegenerate cell of dimension $d \ge 2$ from a finite
simplicial set $B$ (`SSet.MaxCellPeel B (k + 2)`) induces a surjection on $\pi_1$: every loop in
$|B|$ based at a point in the subcomplex $|P.\mathrm{sub}|$ is homotopic rel endpoints to a loop
entirely contained in $|P.\mathrm{sub}|$.

The proof combines:
1. Simple connectedness of the open simplex interior $\Delta^{d\circ} = \Delta^d \setminus \partial
   \Delta^d$ and path-connectedness of the punctured interior $\Delta^{d\circ} \setminus \{b_d\}$
   for $d \ge 2$ (via `StarConvex.pathConnectedSpace_diff_singleton`).
2. Van Kampen cover excision (`Path.exists_range_subset_homotopic`) to deform the loop off the
   barycenter of the top cell.
3. Radial deformation retraction of $|B| \setminus \{\text{barycenter}\}$ onto $|P.\mathrm{sub}|$
   using `SSet.simplexRadialRetract`.

## Main declarations

- `SSet.simplexInt`: open interior of `StdSimplex ℝ (Fin (m + 2))`.
- `SSet.mem_simplexInt_iff`: characterization via nonvanishing barycentric coordinates.
- `SSet.isSimplyConnected_simplexInt`, `SSet.isPathConnected_simplexInt_sdiff`.
- `SSet.MaxCellPeel.exists_loop_in_sub`: loop compression into `|P.sub|` for `d = k + 2 ≥ 2`.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial SSet Convexity Topology
open scoped unitInterval

universe u

namespace SSet

/-- The open interior of the standard `(m + 1)`-simplex: the complement of `SSet.simplexBdry m`. -/
def simplexInt (m : ℕ) : Set (StdSimplex ℝ (Fin (m + 2))) := (SSet.simplexBdry m)ᶜ

/-- Definitional expansion of `SSet.simplexInt`. -/
lemma simplexInt_def (m : ℕ) : simplexInt m = (SSet.simplexBdry m)ᶜ := rfl

/-- A point lies in `SSet.simplexInt m` iff all of its barycentric coordinates are nonzero. -/
lemma mem_simplexInt_iff {m : ℕ} {w : StdSimplex ℝ (Fin (m + 2))} :
    w ∈ simplexInt m ↔ ∀ i : Fin (m + 2), w.weights i ≠ 0 := by
  refine ⟨fun h i hi ↦ h ((SSet.minWeight_eq_zero_iff m w).1
    (le_antisymm ((SSet.minWeight_le_weight m w i).trans hi.le) (SSet.minWeight_nonneg m w))),
    fun hw hb ↦ ?_⟩
  have := SSet.finite_nonDegenerate_stdSimplex.{0} (m + 1)
  let s0 : (Δ[m + 1] : SSet.{0}) _⦋m + 1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌)
  have hs_nd : s0 ∈ (Δ[m + 1] : SSet.{0}).nonDegenerate (m + 1) :=
    (stdSimplex.mem_nonDegenerate_iff_mono _).2 (by
      change Mono (stdSimplex.objEquiv (stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌)))
      rw [Equiv.apply_symm_apply]; infer_instance)
  have : Nonempty (Σ n : ℕ, (Δ[m + 1] : SSet.{0}).nonDegenerate n) :=
    ⟨⟨m + 1, ⟨s0, hs_nd⟩⟩⟩
  rcases SSet.peelMaxCell (Δ[m + 1] : SSet.{0}) with ⟨d, P⟩
  have hd : d = m + 1 := le_antisymm
    (by have := (stdSimplex.mem_nonDegenerate_iff_mono _).1 P.simplex.2
        exact SimplexCategory.len_le_of_mono (stdSimplex.objEquiv P.simplex.1))
    (P.max_dim (m + 1) ⟨s0, hs_nd⟩)
  subst hd
  have hmem := (P.toTopObjMk_simplex_mem_range_iff_succ w).2 hb
  rw [SSet.mem_range_toTop_subcomplex_iff,
    SSet.toTopNormalForm_toTopObjMk_nonDegenerate (Δ[m + 1] : SSet.{0}) P.simplex w hw] at hmem
  exact P.simplex_notMem_sub hmem

/-- Straight-line convex combination in `StdSimplex ℝ (Fin (m + 2))`. -/
private noncomputable def simplexSegment {m : ℕ}
    (u v : StdSimplex ℝ (Fin (m + 2))) (t : I) : StdSimplex ℝ (Fin (m + 2)) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    (1 - (t : ℝ)) * u.weights i + (t : ℝ) * v.weights i
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (u.nonneg i))
    (mul_nonneg t.2.1 (v.nonneg i))
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ i, ((1 - (t : ℝ)) * u.weights i + (t : ℝ) * v.weights i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      u.total_of_fintype, v.total_of_fintype]; ring

private lemma simplexSegment_mem_int {m : ℕ} {u v : StdSimplex ℝ (Fin (m + 2))}
    (hu : u ∈ simplexInt m) (hv : v ∈ simplexInt m) (t : I) :
    simplexSegment u v t ∈ simplexInt m := by
  rw [mem_simplexInt_iff] at hu hv ⊢; intro i hi
  change (1 - (t : ℝ)) * u.weights i + (t : ℝ) * v.weights i = 0 at hi
  have hui : 0 < u.weights i := lt_of_le_of_ne (u.nonneg i) (Ne.symm (hu i))
  have hvi : 0 < v.weights i := lt_of_le_of_ne (v.nonneg i) (Ne.symm (hv i))
  by_cases h : (t : ℝ) = 0
  · rw [h] at hi; linarith
  · linarith [add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hui.le)
      (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm h)) hvi)]

/-- The open interior `SSet.simplexInt m` of `Δ^{m+1}` is simply connected. -/
theorem isSimplyConnected_simplexInt (m : ℕ) : IsSimplyConnected (simplexInt m) := by
  have hconv :
      Convex ℝ ((fun w : StdSimplex ℝ (Fin (m + 2)) ↦ ⇑w.weights) '' simplexInt m) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨simplexSegment u v ⟨b, hb, by linarith⟩, simplexSegment_mem_int hu hv _, ?_⟩
    ext i; change (1 - b) * u.weights i + b * v.weights i = a * u.weights i + b * v.weights i
    rw [show 1 - b = a by linarith]
  exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).isSimplyConnected_image.1
    (hconv.isSimplyConnected
      ⟨_, ⟨SSet.simplexBary m, SSet.simplexBary_notMem_simplexBdry m, rfl⟩⟩)

/-- For dimension `d = k + 2 ≥ 2`, the punctured open simplex `simplexInt (k + 1) \ {b}` is
path-connected. -/
theorem isPathConnected_simplexInt_sdiff (k : ℕ) {b : StdSimplex ℝ (Fin (k + 3))}
    (hb : b ∈ simplexInt (k + 1)) : IsPathConnected (simplexInt (k + 1) \ {b}) := by
  let E := Fin (k + 2) → ℝ
  let p : E := fun i ↦ b.weights i.castSucc
  let U : Set E := {v | (∀ i, 0 < v i) ∧ ∑ i, v i < 1}
  have hU_conv : Convex ℝ U := fun x hx y hy a b₀ ha hb₀ hab ↦
    ⟨fun i ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp_all [hy.1]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.1 i)) (mul_nonneg hb₀ (hy.1 i).le),
     by change ∑ i, (a * x i + b₀ * y i) < 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · rw [show b₀ = 1 by linarith]; linarith [hy.2]
        · nlinarith [hx.2, hy.2]⟩
  have hU_open : IsOpen U := by
    have h1 : IsOpen (⋂ i : Fin (k + 2), Set.ofPred fun v : E ↦ 0 < v i) :=
      isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
    convert h1.inter (isOpen_lt (show Continuous (fun v : E ↦ ∑ i, v i) by fun_prop)
      (continuous_const (y := (1 : ℝ)))) using 1; ext v; simp [U]
  have hpos {w : StdSimplex ℝ (Fin (k + 3))} (hw : w ∈ simplexInt (k + 1)) (j : Fin (k + 3)) :
      0 < w.weights j := lt_of_le_of_ne (w.nonneg j) (Ne.symm (mem_simplexInt_iff.1 hw j))
  have hmemU {w : StdSimplex ℝ (Fin (k + 3))} (hw : w ∈ simplexInt (k + 1)) :
      (fun i : Fin (k + 2) ↦ w.weights i.castSucc) ∈ U :=
    ⟨fun i ↦ hpos hw _, by
      have hsum := w.total_of_fintype; rw [Fin.sum_univ_castSucc] at hsum
      linarith [hpos hw (Fin.last (k + 2))]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU_open p (hmemU hb)
  have hdim : 1 < Module.rank ℝ E := by
    rw [rank_fun', Fintype.card_fin]; exact_mod_cast (by omega : 1 < k + 2)
  have : PathConnectedSpace ↥(U \ {p}) :=
    (hU_conv.starConvex (hmemU hb)).pathConnectedSpace_diff_singleton hdim (half_pos hr)
      ((Metric.sphere_subset_ball (half_lt_self hr)).trans hball)
  let mkS (v : U) : StdSimplex ℝ (Fin (k + 3)) :=
    { weights := Finsupp.equivFunOnFinite.symm (Fin.snoc v.1 (1 - ∑ i, v.1 i))
      nonneg := fun j ↦ Fin.lastCases (by simp [sub_nonneg.2 v.2.2.le])
        (fun i ↦ by simp [(v.2.1 i).le]) j
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        change ∑ j : Fin (k + 3), Fin.snoc v.1 (1 - ∑ i, v.1 i) j = 1
        rw [Fin.sum_univ_castSucc]; simp }
  have hmk_last (v : U) : (mkS v).weights (Fin.last (k + 2)) = 1 - ∑ i, v.1 i :=
    Fin.snoc_last (α := fun _ ↦ ℝ) (1 - ∑ i, v.1 i) v.1
  have hmk_cast (v : U) (i : Fin (k + 2)) : (mkS v).weights i.castSucc = v.1 i :=
    Fin.snoc_castSucc (α := fun _ ↦ ℝ) (1 - ∑ i, v.1 i) v.1 i
  have hcont : Continuous (fun v : ↥(U \ {p}) ↦ mkS ⟨v.1, v.2.1⟩) := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 3))).continuous_iff,
      continuous_pi_iff]
    intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp_rw [Function.comp_apply, hmk_last]
      exact (show Continuous (fun v : E ↦ 1 - ∑ i, v i) by fun_prop).comp continuous_subtype_val
    · simp_rw [Function.comp_apply, hmk_cast]
      exact (continuous_apply i).comp continuous_subtype_val
  have hrange :
      Set.range (fun v : ↥(U \ {p}) ↦ mkS ⟨v.1, v.2.1⟩) = simplexInt (k + 1) \ {b} := by
    ext w; refine ⟨?_, fun ⟨hw, hwb⟩ ↦ ?_⟩
    · rintro ⟨⟨v, hvU, hvp⟩, rfl⟩
      refine ⟨mem_simplexInt_iff.2 fun j ↦ Fin.lastCases
        (by rw [hmk_last]; linarith [hvU.2]) (fun i ↦ by rw [hmk_cast]; exact (hvU.1 i).ne') j,
        fun hEq ↦ hvp (funext fun i ↦ by
          simpa [hmk_cast, p] using congrArg (fun s ↦ s.weights i.castSucc) hEq)⟩
    · refine ⟨⟨fun i ↦ w.weights i.castSucc, hmemU hw, fun h ↦
        hwb (StdSimplex.weights_inj.1 (by
          ext j; refine Fin.lastCases ?_ (fun i ↦ congrFun h i) j
          have h1 := w.total_of_fintype; have h2 := b.total_of_fintype
          rw [Fin.sum_univ_castSucc] at h1 h2
          have hs : ∑ i : Fin (k + 2), w.weights i.castSucc =
              ∑ i : Fin (k + 2), b.weights i.castSucc :=
            Finset.sum_congr rfl fun i _ ↦ congrFun h i
          linarith))⟩,
        StdSimplex.weights_inj.1 (by
          ext j; refine Fin.lastCases ?_ (fun i ↦ hmk_cast _ i) j
          rw [hmk_last]
          have hsum := w.total_of_fintype; rw [Fin.sum_univ_castSucc] at hsum; linarith)⟩
  rw [← hrange]; exact isPathConnected_range hcont

/-- Peeling a maximal nondegenerate cell of dimension `d = k + 2 ≥ 2` from a finite simplicial set
`B` preserves surjectivity on `π₁`: every loop in `|B|` based at a point in `|P.sub|` is homotopic
rel endpoints to a loop in `|P.sub|`. -/
theorem MaxCellPeel.exists_loop_in_sub {B : SSet.{u}} [Finite (Σ n : ℕ, B.nonDegenerate n)]
    {k : ℕ} (P : SSet.MaxCellPeel B (k + 2)) (a₀ : |P.sub|)
    (γ : _root_.Path (SSet.toTop.map P.sub.ι a₀) (SSet.toTop.map P.sub.ι a₀)) :
    ∃ ε : _root_.Path a₀ a₀, γ.Homotopic (ε.map (SSet.toTop.map P.sub.ι).hom.continuous) := by
  let m := k + 1
  let center : |B| := SSet.toTopObjMk P.simplex.1 (SSet.simplexBary m)
  let V : Set |B| := {center}ᶜ; let W : Set |B| := (Set.range (SSet.toTop.map P.sub.ι))ᶜ
  have : T2Space |B| := SSet.t2Space_toTop_of_finite B
  have hV_open : IsOpen V := isClosed_singleton.isOpen_compl
  have hW_open : IsOpen W :=
    (SSet.isClosedEmbedding_toTop_subcomplex P.sub).isClosed_range.isOpen_compl
  have hmem_W (w : StdSimplex ℝ (Fin (m + 2))) :
      SSet.toTopObjMk P.simplex.1 w ∈ W ↔ w ∈ simplexInt m :=
    not_congr (P.toTopObjMk_simplex_mem_range_iff_succ w)
  have hcW : center ∈ W := (hmem_W _).2 (SSet.simplexBary_notMem_simplexBdry m)
  have ha₀V : SSet.toTop.map P.sub.ι a₀ ∈ V := fun h ↦ hcW ⟨a₀, h⟩
  have hW_eq : W = SSet.toTopObjMk P.simplex.1 '' simplexInt m := by
    ext z; refine ⟨fun hz ↦ ?_, fun ⟨w, hw, hEq⟩ ↦ hEq ▸ (hmem_W w).2 hw⟩
    obtain ⟨w, hw, -⟩ := P.exists_unique_of_notMem_range hz
    exact ⟨w, (hmem_W w).1 (hw.symm ▸ hz), hw⟩
  have hopen_int : IsOpen (simplexInt m) := (SSet.isClosed_simplexBdry m).isOpen_compl
  have hemb_W : Topology.IsOpenEmbedding
      (fun w : simplexInt m ↦ SSet.toTopObjMk P.simplex.1 w.1) := by
    refine .of_continuous_injective_isOpenMap
      ((SSet.continuous_toTopObjMk P.simplex.1).comp continuous_subtype_val)
      (fun w₁ w₂ h ↦ Subtype.ext (P.toTopObjMk_simplex_injOn ((hmem_W _).2 w₁.2)
        ((hmem_W _).2 w₂.2) h)) fun U hU ↦ ?_
    rw [P.isOpen_iff_peel]; refine ⟨?_, ?_⟩
    · convert isOpen_empty; ext a
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      exact fun w _ hw ↦ ((hmem_W w.1).2 w.2) ⟨a, hw.symm⟩
    · convert hopen_int.isOpenMap_subtype_val U hU using 1
      ext w; simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
      refine ⟨fun ⟨w', hw', hU', hEq⟩ ↦ ?_,
        fun ⟨w', hw', hU', hEq⟩ ↦ ⟨w', hw', hU', hEq ▸ rfl⟩⟩
      have hw'_W : SSet.toTopObjMk P.simplex.1 w' ∈ W := (hmem_W w').2 hw'
      have hw_W : SSet.toTopObjMk P.simplex.1 w ∈ W := hEq ▸ hw'_W
      exact ⟨w', hw', hU', P.toTopObjMk_simplex_injOn hw'_W hw_W hEq⟩
  have hW_sc : IsSimplyConnected W := by
    have hrange : (fun w : simplexInt m ↦ SSet.toTopObjMk P.simplex.1 w.1) '' Set.univ = W := by
      rw [hW_eq]; ext z
      exact ⟨fun ⟨w, _, hw⟩ ↦ ⟨w.1, w.2, hw⟩,
        fun ⟨w, hw, hEq⟩ ↦ ⟨⟨w, hw⟩, trivial, hEq⟩⟩
    rw [← hrange, hemb_W.isEmbedding.isSimplyConnected_image]
    exact Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.1
      ((Set.image_univ.trans Subtype.range_coe).symm ▸ isSimplyConnected_simplexInt m)
  have hWV_pc : IsPathConnected (W ∩ V) := by
    have hEq : W ∩ V = SSet.toTopObjMk P.simplex.1 '' (simplexInt m \ {SSet.simplexBary m}) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hzW, hzV⟩ ↦ ?_, fun ⟨w, ⟨hw, hne⟩, hEq⟩ ↦
        ⟨hEq ▸ hW_eq ▸ ⟨w, hw, rfl⟩,
          fun hC ↦ hne (P.toTopObjMk_simplex_injOn ((hmem_W _).2 hw) hcW (hEq.trans hC))⟩⟩
      rw [hW_eq] at hzW; obtain ⟨w, hw, rfl⟩ := hzW
      exact ⟨w, ⟨hw, fun h ↦ hzV (by rw [h]; rfl)⟩, rfl⟩
    rw [hEq]
    exact (isPathConnected_simplexInt_sdiff k (SSet.simplexBary_notMem_simplexBdry m)).image
      (SSet.continuous_toTopObjMk P.simplex.1)
  obtain ⟨δ, hδV, hγδ⟩ := Path.exists_range_subset_homotopic (ι := Unit) (W := fun _ ↦ W)
    (fun z ↦ by
      by_cases hz : z ∈ V
      · exact Or.inl (hV_open.mem_nhds hz)
      · exact Or.inr ⟨(), hW_open.mem_nhds ((by simpa [V] using hz : z = center) ▸ hcW)⟩)
    (fun _ ↦ hW_sc) (fun _ ↦ hWV_pc) (fun _ _ h ↦ absurd rfl h) ha₀V ha₀V γ
  classical
  let defS (t : I) (w : StdSimplex ℝ (Fin (m + 2))) : StdSimplex ℝ (Fin (m + 2)) :=
    if h : w = SSet.simplexBary m then w
    else simplexSegment w (SSet.simplexRadialRetract m ⟨w, h⟩).1 t
  let deform (t : I) (z : |B|) : |B| :=
    if hz : z ∈ Set.range (SSet.toTop.map P.sub.ι) then z
    else SSet.toTopObjMk P.simplex.1
      (defS t (Classical.choose (P.exists_unique_of_notMem_range hz).exists))
  have hdef_sub (t : I) (a : |P.sub|) :
      deform t (SSet.toTop.map P.sub.ι a) = SSet.toTop.map P.sub.ι a := by simp [deform]
  have hdef_simp (t : I) (w : StdSimplex ℝ (Fin (m + 2))) :
      deform t (SSet.toTopObjMk P.simplex.1 w) = SSet.toTopObjMk P.simplex.1 (defS t w) := by
    by_cases hmem : SSet.toTopObjMk P.simplex.1 w ∈ Set.range (SSet.toTop.map P.sub.ι)
    · have hb : w ∈ SSet.simplexBdry m := (P.toTopObjMk_simplex_mem_range_iff_succ w).1 hmem
      have hne : w ≠ SSet.simplexBary m :=
        fun h ↦ SSet.simplexBary_notMem_simplexBdry m (h ▸ hb)
      have hself : simplexSegment w w t = w :=
        StdSimplex.weights_inj.1 (by ext i; change (1 - (t : ℝ)) * _ + (t : ℝ) * _ = _; ring)
      simp only [deform, hmem, ↓reduceDIte, defS, hne,
        SSet.simplexRadialRetract_eq_self m ⟨w, hne⟩ hb, hself]
    · simp only [deform, hmem, ↓reduceDIte]; congr 2
      exact (P.exists_unique_of_notMem_range hmem).unique
        (Classical.choose_spec (P.exists_unique_of_notMem_range hmem).exists) rfl
  have hdef_zero (z : |B|) : deform 0 z = z := by
    by_cases hz : z ∈ Set.range (SSet.toTop.map P.sub.ι)
    · obtain ⟨a, rfl⟩ := hz; exact hdef_sub 0 a
    · obtain ⟨w, hw, -⟩ := P.exists_unique_of_notMem_range hz; rw [← hw, hdef_simp]
      by_cases hne : w = SSet.simplexBary m
      · simp [defS, hne]
      · simp only [defS, hne, ↓reduceDIte]
        exact congrArg (SSet.toTopObjMk P.simplex.1)
          (StdSimplex.weights_inj.1 (by ext i; change (1 - (0 : ℝ)) * _ + (0 : ℝ) * _ = _; ring))
  have hdef_one (z : |B|) (hzV : z ∈ V) : deform 1 z ∈ Set.range (SSet.toTop.map P.sub.ι) := by
    by_cases hz : z ∈ Set.range (SSet.toTop.map P.sub.ι)
    · obtain ⟨a, rfl⟩ := hz; rw [hdef_sub]; exact ⟨a, rfl⟩
    · obtain ⟨w, hw, -⟩ := P.exists_unique_of_notMem_range hz
      have hne : w ≠ SSet.simplexBary m := fun h ↦ hzV (hw.symm.trans (by rw [h]))
      have h1 : defS 1 w = (SSet.simplexRadialRetract m ⟨w, hne⟩).1 := by
        simp only [defS, hne, ↓reduceDIte]
        exact StdSimplex.weights_inj.1
          (by ext i; change (1 - (1 : ℝ)) * _ + (1 : ℝ) * _ = _; ring)
      rw [← hw, hdef_simp, h1]
      exact (P.toTopObjMk_simplex_mem_range_iff_succ _).2
        (SSet.simplexRadialRetract m ⟨w, hne⟩).2
  have hcont_def : Continuous (fun p : I × V ↦ deform p.1 p.2.1) := by
    let q : |P.sub| ⊕ StdSimplex ℝ (Fin (m + 2)) → |B| :=
      Sum.elim (SSet.toTop.map P.sub.ι) (SSet.toTopObjMk P.simplex.1)
    have hq : Topology.IsQuotientMap q := by
      rw [Topology.isQuotientMap_iff_isClosed]
      refine ⟨fun z ↦ ?_, fun S ↦ by rw [P.isClosed_iff_peel, isClosed_sum_iff]; rfl⟩
      by_cases hz : z ∈ Set.range (SSet.toTop.map P.sub.ι)
      · obtain ⟨a, rfl⟩ := hz; exact ⟨Sum.inl a, rfl⟩
      · obtain ⟨w, hw, -⟩ := P.exists_unique_of_notMem_range hz; exact ⟨Sum.inr w, hw⟩
    refine (hq.restrictPreimage_isOpen hV_open).continuous_lift_prod_right ?_
    have hcontOn : ContinuousOn (fun p : I × (|P.sub| ⊕ StdSimplex ℝ (Fin (m + 2))) ↦
        deform p.1 (q p.2)) ((Set.univ : Set I) ×ˢ (q ⁻¹' V)) := by
      refine (isOpen_univ.prod (hV_open.preimage hq.continuous)).continuousOn_iff.2 ?_
      rintro ⟨t, a | w⟩ ⟨-, ha⟩
      · refine ((Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inl).continuousAt_iff
          (x := (t, a))).1 ?_
        have hfun : (fun p : I × |P.sub| ↦ deform p.1 (q (Sum.inl p.2))) =
            fun p : I × |P.sub| ↦ SSet.toTop.map P.sub.ι p.2 :=
          funext fun p ↦ hdef_sub p.1 p.2
        change ContinuousAt (fun p : I × |P.sub| ↦ deform p.1 (q (Sum.inl p.2))) (t, a)
        rw [hfun]; exact ((SSet.toTop.map P.sub.ι).hom.continuous.comp continuous_snd).continuousAt
      · refine ((Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inr).continuousAt_iff
          (x := (t, w))).1 ?_
        have hw_ne : w ≠ SSet.simplexBary m := fun h ↦ ha (by simp [q, center, h])
        have hfun : (fun p : I × StdSimplex ℝ (Fin (m + 2)) ↦ deform p.1 (q (Sum.inr p.2))) =
            fun p ↦ SSet.toTopObjMk P.simplex.1 (defS p.1 p.2) :=
          funext fun p ↦ hdef_simp p.1 p.2
        change ContinuousAt (fun p ↦ deform p.1 (q (Sum.inr p.2))) (t, w); rw [hfun]
        let Usub : Set (I × StdSimplex ℝ (Fin (m + 2))) := {p | p.2 ≠ SSet.simplexBary m}
        have hsub : Continuous (fun p : Usub ↦ defS p.1.1 p.1.2) := by
          rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).continuous_iff,
            continuous_pi_iff]
          intro i
          have hpi : (fun a : Usub ↦ ((fun s : StdSimplex ℝ (Fin (m + 2)) ↦ ⇑s.weights) ∘
              fun p : Usub ↦ defS p.1.1 p.1.2) a i) = fun p : Usub ↦ (1 - (p.1.1 : ℝ)) *
                p.1.2.weights i + (p.1.1 : ℝ) *
                  (SSet.simplexRadialRetract m ⟨p.1.2, p.2⟩).1.weights i := by
            funext p; change (defS p.1.1 p.1.2).weights i = _
            have hp2 : p.1.2 ≠ SSet.simplexBary m := p.2
            simp only [defS, hp2, ↓reduceDIte]; rfl
          rw [hpi]
          have hret : Continuous (fun p : Usub ↦
              (SSet.simplexRadialRetract m ⟨p.1.2, p.2⟩).1.weights i) :=
            (StdSimplex.continuous_weights_apply ℝ i).comp (continuous_subtype_val.comp
              ((SSet.continuous_simplexRadialRetract m).comp
                ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2)))
          have hpt : Continuous (fun p : Usub ↦ p.1.2.weights i) :=
            (StdSimplex.continuous_weights_apply ℝ i).comp
              (continuous_snd.comp continuous_subtype_val)
          have ht : Continuous (fun p : Usub ↦ (p.1.1 : ℝ)) :=
            continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
          exact ((continuous_const.sub ht).mul hpt).add (ht.mul hret)
        have hcont_sub : ContinuousOn (fun p : I × StdSimplex ℝ (Fin (m + 2)) ↦
            SSet.toTopObjMk P.simplex.1 (defS p.1 p.2)) Usub :=
          continuousOn_iff_continuous_domRestrict.2
            ((SSet.continuous_toTopObjMk P.simplex.1).comp hsub)
        exact hcont_sub.continuousAt
          ((((isClosed_singleton (x := SSet.simplexBary m)).isOpen_compl).preimage
            continuous_snd).mem_nhds hw_ne)
    exact hcontOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p ↦ ⟨trivial, p.2.2⟩
  let retPair := SSet.liftIntoSubcomplex P.sub (fun t : I ↦ deform 1 (δ t))
    (hcont_def.comp (continuous_const.prodMk
      (δ.continuous.subtype_mk fun t ↦ hδV ⟨t, rfl⟩)))
    (fun t ↦ hdef_one (δ t) (hδV ⟨t, rfl⟩))
  refine ⟨⟨retPair.1,
    SSet.toTop_map_ι_injective P.sub ((retPair.2 0).trans (by rw [δ.source, hdef_sub])),
    SSet.toTop_map_ι_injective P.sub ((retPair.2 1).trans (by rw [δ.target, hdef_sub]))⟩,
    hγδ.trans (Path.homotopic_of_continuous_square (fun q : I × I ↦ deform q.1 (δ q.2))
      (hcont_def.comp (continuous_fst.prodMk
        ((δ.continuous.comp continuous_snd).subtype_mk fun q ↦ hδV ⟨q.2, rfl⟩)))
      (fun t ↦ hdef_zero (δ t)) (fun t ↦ (retPair.2 t).symm)
      (fun t ↦ by rw [δ.source, hdef_sub]) (fun t ↦ by rw [δ.target, hdef_sub]))⟩

end SSet
