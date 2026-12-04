module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.CellPeelLoop
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

import PaperLib.AlgebraicTopology.FundamentalGroup.Subdivision
import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationCell
import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationNorm
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Topology.CompactOpen
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Spanning-Star Edge Generation of Fundamental Groups of Category Nerves

For any small category $D$ equipped with a base object $x_0 \in D$ and a chosen spanning star of
morphisms $t_X : x_0 \to X$ satisfying $t_{x_0} = \mathrm{id}_{x_0}$, every morphism $u : X \to Y$
in $D$ determines a canonical based loop class
\[
  \gamma_t(u) = [t_X] \gg [u] \gg [t_Y]^{-1} \in \pi_1\bigl(|N(D)|, x_0\bigr).
\]
This module proves that the elements $\gamma_t(u)$ ($u \in \mathrm{Mor}(D)$) generate the entire
fundamental group $\pi_1(|N(D)|, x_0)$, together with the 2-simplex multiplicativity relation
$\gamma_t(u) \gg \gamma_t(v) = \gamma_t(u \gg v)$ in `FundamentalGroupoid` (equivalently
$\gamma_t(u \gg v) = \gamma_t(v) * \gamma_t(u)$ for the `FundamentalGroup` multiplication
$g * f = f \gg g$) and triviality on spanning-star rays $\gamma_t(t_X) = 1$.

The proof combines:
1. Convexity of standard simplices (`stdSimplex_path_homotopic`) to deduce the 2-simplex relation
   `fromPath_nerveEdgePath_comp`.
2. A global continuous piecewise-linear vertex-clamping deformation `clampToTop` and continuous
   barycentric tent coordinates (`edgeTent`, `edgeTentWeight1`) on finite 1-dimensional
   subcomplexes of `nerve D`, together with uniform Lebesgue path subdivision
   (`Path.exists_uniformPartition_mem_of_nhds`).
3. Inductive cell peeling (`SSet.MaxCellPeel.exists_loop_in_sub`) over finite subcomplexes carrying
   compact loop images (`SSet.exists_finite_subcomplex_of_isCompact`).

## Main declarations

- `CategoryTheory.NerveSpanningStar.nerveVertexPt`,
  `CategoryTheory.NerveSpanningStar.nerveEdgePath`,
  `CategoryTheory.NerveSpanningStar.fromPath_nerveEdgePath_comp`: vertices, directed edge paths,
  and 2-simplex path composition in `|nerve D|`.
- `CategoryTheory.NerveSpanningStar.starEdgeLoop`,
  `CategoryTheory.NerveSpanningStar.starEdgeLoop_id`,
  `CategoryTheory.NerveSpanningStar.starEdgeLoop_star`,
  `CategoryTheory.NerveSpanningStar.starEdgeLoop_comp_hom`,
  `CategoryTheory.NerveSpanningStar.starEdgeLoop_mul`,
  `CategoryTheory.NerveSpanningStar.starEdgeSubgroup`: spanning-star edge loops and their generated
  subgroup.
- `CategoryTheory.NerveSpanningStar.starEdgeSubgroup_eq_top`: full generation of
  `FundamentalGroup |nerve D| (nerveVertexPt x₀)` by spanning-star edge loops.
-/

public section

noncomputable section

open CategoryTheory Opposite Simplicial Convexity Topology
open scoped unitInterval Topology.Homotopy

namespace CategoryTheory.NerveSpanningStar

universe u

/-! ### 1. Standard Simplex Straight-Line Homotopy and Nerve Edge Paths -/

private lemma homeomorphI_symm_zero_eq_δ₁ :
    StdSimplex.homeomorphI.symm (0 : I) = StdSimplex.map (SimplexCategory.δ (1 : Fin 2)) default :=
  StdSimplex.homeomorphI.injective <| by
    rw [Homeomorph.apply_symm_apply]; exact (StdSimplex.homeomorphI_map_succAbove_one _).symm

private lemma homeomorphI_symm_one_eq_δ₀ :
    StdSimplex.homeomorphI.symm (1 : I) = StdSimplex.map (SimplexCategory.δ (0 : Fin 2)) default :=
  StdSimplex.homeomorphI.injective <| by
    rw [Homeomorph.apply_symm_apply]; exact (StdSimplex.homeomorphI_map_succAbove_zero _).symm

private def stdSimplexSeg {n : ℕ} (s : I) (u v : StdSimplex ℝ (Fin n)) : StdSimplex ℝ (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    (1 - (s : ℝ)) * u.weights i + (s : ℝ) * v.weights i
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) (u.nonneg i))
    (mul_nonneg s.2.1 (v.nonneg i))
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ i, ((1 - (s : ℝ)) * u.weights i + (s : ℝ) * v.weights i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      u.total_of_fintype, v.total_of_fintype]; ring

private lemma stdSimplexSeg_weights {n : ℕ} (s : I) (u v : StdSimplex ℝ (Fin n)) (i : Fin n) :
    (stdSimplexSeg s u v).weights i = (1 - (s : ℝ)) * u.weights i + (s : ℝ) * v.weights i := rfl

/-- Any two paths with the same endpoints in `StdSimplex ℝ (Fin n)` are straight-line homotopic. -/
theorem stdSimplex_path_homotopic {n : ℕ} {a b : StdSimplex ℝ (Fin n)}
    (γ₁ γ₂ : Path a b) : γ₁.Homotopic γ₂ := by
  have hcont : Continuous (fun p : I × I ↦ stdSimplexSeg p.1 (γ₁ p.2) (γ₂ p.2)) := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous_iff, continuous_pi_iff]
    intro i
    change Continuous fun p : I × I ↦ (1 - (p.1 : ℝ)) * (γ₁ p.2).weights i +
      (p.1 : ℝ) * (γ₂ p.2).weights i
    have hc1 : Continuous (fun p : I × I ↦ (γ₁ p.2).weights i) :=
      (continuous_apply i).comp
        (((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous_iff.mp
          γ₁.continuous).comp continuous_snd)
    have hc2 : Continuous (fun p : I × I ↦ (γ₂ p.2).weights i) :=
      (continuous_apply i).comp
        (((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous_iff.mp
          γ₂.continuous).comp continuous_snd)
    have hs : Continuous (fun p : I × I ↦ (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hs).mul hc1).add (hs.mul hc2)
  refine ⟨{ toFun := fun p ↦ stdSimplexSeg p.1 (γ₁ p.2) (γ₂ p.2)
            continuous_toFun := hcont
            map_zero_left := fun t ↦ StdSimplex.weights_inj.1 <| Finsupp.ext fun i ↦ by
              change (stdSimplexSeg 0 (γ₁ t) (γ₂ t)).weights i = (γ₁ t).weights i
              rw [stdSimplexSeg_weights, Set.Icc.coe_zero]; ring
            map_one_left := fun t ↦ StdSimplex.weights_inj.1 <| Finsupp.ext fun i ↦ by
              change (stdSimplexSeg 1 (γ₁ t) (γ₂ t)).weights i = (γ₂ t).weights i
              rw [stdSimplexSeg_weights, Set.Icc.coe_one]; ring
            prop' := fun s x hx ↦ by
              rcases hx with rfl | rfl <;> refine StdSimplex.weights_inj.1 (Finsupp.ext fun i ↦ ?_)
              · change (stdSimplexSeg s (γ₁ 0) (γ₂ 0)).weights i = (γ₁ 0).weights i
                rw [stdSimplexSeg_weights, γ₁.source, γ₂.source]; ring
              · change (stdSimplexSeg s (γ₁ 1) (γ₂ 1)).weights i = (γ₁ 1).weights i
                rw [stdSimplexSeg_weights, γ₁.target, γ₂.target]; ring }⟩

/-- The `0`-simplex of `nerve D` corresponding to an object `X : D`. -/
@[expose]
def nerveVertexSimplex {D : Type u} [SmallCategory D] (X : D) : (nerve D) _⦋0⦌ :=
  nerveEquiv.symm X

/-- Vertex point in `|nerve D|` corresponding to an object `X : D`. -/
@[expose]
def nerveVertexPt {D : Type u} [SmallCategory D] (X : D) : |nerve D| :=
  SSet.toTopObjMk (X := nerve D) (nerveVertexSimplex X) default

/-- Definitional expansion of `nerveVertexPt`. -/
theorem nerveVertexPt_def {D : Type u} [SmallCategory D] (X : D) :
    nerveVertexPt X = SSet.toTopObjMk (X := nerve D) (nerveEquiv.symm X) default := rfl

/-- The `1`-simplex of `nerve D` corresponding to a morphism `u : X ⟶ Y` in `D`. -/
@[expose]
def nerveEdgeSimplex {D : Type u} [SmallCategory D] {X Y : D} (u : X ⟶ Y) : (nerve D) _⦋1⦌ :=
  ComposableArrows.mk₁ u

/-- Directed path in `|nerve D|` traced by a morphism `u : X ⟶ Y` in `D`. -/
@[expose]
def nerveEdgePath {D : Type u} [SmallCategory D] {X Y : D} (u : X ⟶ Y) :
    Path (nerveVertexPt X) (nerveVertexPt Y) where
  toFun t := SSet.toTopObjMk (X := nerve D) (nerveEdgeSimplex u)
    (StdSimplex.homeomorphI.symm t)
  continuous_toFun :=
    (SSet.continuous_toTopObjMk (X := nerve D) (nerveEdgeSimplex u)).comp
      StdSimplex.homeomorphI.symm.continuous
  source' := by
    let e : (nerve D) _⦋1⦌ := ComposableArrows.mk₁ u
    change SSet.toTopObjMk e (StdSimplex.homeomorphI.symm 0) = _
    rw [homeomorphI_symm_zero_eq_δ₁, ← SSet.toTopObjMk_map]
    exact congrArg (fun x ↦ SSet.toTopObjMk x default) (nerveEquiv.injective rfl)
  target' := by
    let e : (nerve D) _⦋1⦌ := ComposableArrows.mk₁ u
    change SSet.toTopObjMk e (StdSimplex.homeomorphI.symm 1) = _
    rw [homeomorphI_symm_one_eq_δ₀, ← SSet.toTopObjMk_map]
    exact congrArg (fun x ↦ SSet.toTopObjMk x default) (nerveEquiv.injective rfl)

/-- The edge path of an identity morphism `𝟙 X` is the constant path `Path.refl`. -/
@[simp]
theorem nerveEdgePath_id {D : Type u} [SmallCategory D] (X : D) :
    nerveEdgePath (𝟙 X) = Path.refl (nerveVertexPt X) := by
  ext t
  let e : ComposableArrows D 1 := ComposableArrows.mk₁ (𝟙 X)
  let v₀ : (nerve D) _⦋0⦌ := nerveVertexSimplex X
  have hdeg : (e : (nerve D) _⦋1⦌) =
      (nerve D).σ (0 : Fin 1) ((nerve D).δ (0 : Fin 2) e) :=
    (CategoryTheory.nerve.σ_δ_castSucc_eq_self e (i := 0) (h := rfl) (by simp [e])).symm
  have hv : ((nerve D).δ (0 : Fin 2) e : (nerve D) _⦋0⦌) = v₀ :=
    nerveEquiv.injective rfl
  change SSet.toTopObjMk (X := nerve D) (e : (nerve D) _⦋1⦌) (StdSimplex.homeomorphI.symm t) =
    SSet.toTopObjMk v₀ default
  rw [hdeg, hv]
  exact (SSet.toTopObjMk_map (X := nerve D) (SimplexCategory.σ (0 : Fin 1)) v₀ _).trans
    (congrArg (SSet.toTopObjMk v₀) (Subsingleton.elim _ _))

/-- Functorial action of `|nerveMap F|` on vertex points `nerveVertexPt X`. -/
@[simp]
theorem toTop_nerveMap_nerveVertexPt {D D' : Type u} [SmallCategory D] [SmallCategory D']
    (F : D ⥤ D') (X : D) :
    SSet.toTop.map (nerveMap F) (nerveVertexPt X) = nerveVertexPt (F.obj X) := by
  change SSet.toTop.map (nerveMap F) (SSet.toTopObjMk (nerveVertexSimplex X) default) =
    SSet.toTopObjMk (nerveVertexSimplex (F.obj X)) default
  rw [SSet.toTop_map_toTopObjMk]
  exact congrArg (fun v ↦ SSet.toTopObjMk v default) (nerveEquiv.injective rfl)

/-- Functorial action of `|nerveMap F|` on directed edge paths `nerveEdgePath u`. -/
@[simp]
theorem toTop_nerveMap_nerveEdgePath {D D' : Type u} [SmallCategory D] [SmallCategory D']
    (F : D ⥤ D') {X Y : D} (u : X ⟶ Y) (r : I) :
    SSet.toTop.map (nerveMap F) (nerveEdgePath u r) = nerveEdgePath (F.map u) r := by
  change SSet.toTop.map (nerveMap F)
      (SSet.toTopObjMk (nerveEdgeSimplex u) (StdSimplex.homeomorphI.symm r)) =
    SSet.toTopObjMk (nerveEdgeSimplex (F.map u)) (StdSimplex.homeomorphI.symm r)
  rw [SSet.toTop_map_toTopObjMk]
  have hm : ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ u) : ComposableArrows D' 1) =
      ComposableArrows.mk₁ (F.map u) :=
    ComposableArrows.ext₁ rfl rfl (by simp)
  exact congrArg (fun e : (nerve D') _⦋1⦌ ↦ SSet.toTopObjMk e _) hm

/-- Simplicial nerve map induced by a functor `F : D ⥤ SingleObj M` into a monoid category
(specializing `CategoryTheory.nerveMap F`). -/
@[expose]
def nerveSingleObjMap {D : Type u} [SmallCategory D] {M : Type u} [Monoid M]
    (F : D ⥤ SingleObj M) : nerve D ⟶ nerve (SingleObj M) where
  app _ := TypeCat.ofHom fun X ↦ (F.mapComposableArrows _).obj X

private lemma quotient_cast_rfl {X : Type*} [TopologicalSpace X] {a b : X}
    (q : Path.Homotopic.Quotient a b) : q.cast rfl rfl = q :=
  _root_.Quotient.inductionOn q fun _ ↦ congrArg Path.Homotopic.Quotient.mk (by ext; rfl)

/-- A `2`-simplex `mk₂ u v` in `nerve D` witnesses `[nerveEdgePath u] ≫ [nerveEdgePath v] =
[nerveEdgePath (u ≫ v)]` in `FundamentalGroupoid |nerve D|`. -/
theorem fromPath_nerveEdgePath_comp {D : Type u} [SmallCategory D] {X Y Z : D}
    (u : X ⟶ Y) (v : Y ⟶ Z) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath u)) ≫
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath v)) =
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath (u ≫ v))) := by
  let mkFace (i : Fin 3) (a b : Fin 3)
      (ha : (SimplexCategory.δ i) 0 = a) (hb : (SimplexCategory.δ i) 1 = b) :
      Path (StdSimplex.single (R := ℝ) a) (StdSimplex.single (R := ℝ) b) :=
    { toFun := fun t ↦ StdSimplex.map (SimplexCategory.δ i) (StdSimplex.homeomorphI.symm t)
      continuous_toFun :=
        (StdSimplex.continuous_map (R := ℝ) (SimplexCategory.δ i)).comp
          StdSimplex.homeomorphI.symm.continuous
      source' := by rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single, ha]
      target' := by rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single, hb] }
  let fp2 := mkFace 2 0 1 rfl rfl
  let fp0 := mkFace 0 1 2 rfl rfl
  let fp1 := mkFace 1 0 2 rfl rfl
  let s₂ : (nerve D) _⦋2⦌ := ComposableArrows.mk₂ u v
  have hvPt (j : Fin 3) :
      SSet.toTopObjMk (X := nerve D) s₂ (StdSimplex.single (R := ℝ) j) =
        nerveVertexPt ((ComposableArrows.mk₂ u v).obj j) := by
    let φ : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ j
    have hsingle : (StdSimplex.single (R := ℝ) j : StdSimplex ℝ (Fin 3)) =
        StdSimplex.map φ (default : StdSimplex ℝ (Fin 1)) := by
      rw [show (default : StdSimplex ℝ (Fin 1)) = StdSimplex.single (R := ℝ) 0 from
        Subsingleton.elim _ _, StdSimplex.map_single]; rfl
    rw [hsingle, ← SSet.toTopObjMk_map]
    exact congrArg (fun x ↦ SSet.toTopObjMk x default) (nerveEquiv.injective rfl)
  have htri := (stdSimplex_path_homotopic (fp2.trans fp0) fp1).map
    ⟨SSet.toTopObjMk (X := nerve D) s₂, SSet.continuous_toTopObjMk s₂⟩
  have hmap (i a b : Fin 3) (ha : (SimplexCategory.δ i) 0 = a) (hb : (SimplexCategory.δ i) 1 = b)
      {A B : D} (w : A ⟶ B) (hδ : (nerve D).δ i s₂ = ComposableArrows.mk₁ w)
      (hA : (ComposableArrows.mk₂ u v).obj a = A) (hB : (ComposableArrows.mk₂ u v).obj b = B) :
      (mkFace i a b ha hb).map (SSet.continuous_toTopObjMk (X := nerve D) s₂) =
        (nerveEdgePath w).cast
          ((hvPt a).trans (congrArg nerveVertexPt hA))
          ((hvPt b).trans (congrArg nerveVertexPt hB)) := by
    ext t; change SSet.toTopObjMk s₂ (StdSimplex.map (SimplexCategory.δ i) _) = _
    rw [← SSet.toTopObjMk_map]; exact congrArg (fun x ↦ SSet.toTopObjMk x _) hδ
  rw [FundamentalGroupoid.comp_eq]
  change Path.Homotopic.Quotient.mk ((nerveEdgePath u).trans (nerveEdgePath v)) = _
  have hvPt0 : SSet.toTopObjMk (X := nerve D) s₂ (StdSimplex.single (R := ℝ) 0) =
      nerveVertexPt X := hvPt 0
  have hvPt2 : SSet.toTopObjMk (X := nerve D) s₂ (StdSimplex.single (R := ℝ) 2) =
      nerveVertexPt Z := hvPt 2
  have hL : (fp2.trans fp0).map (SSet.continuous_toTopObjMk (X := nerve D) s₂) =
      ((nerveEdgePath u).trans (nerveEdgePath v)).cast hvPt0 hvPt2 := by
    ext t; change SSet.toTopObjMk s₂ ((fp2.trans fp0) t) =
      ((nerveEdgePath u).trans (nerveEdgePath v)) t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · let t' : I := ⟨2 * t.1, by linarith [t.2.1], by linarith⟩
      rw [Path.trans_apply_of_eq_two_mul fp2 fp0 t' rfl,
        Path.trans_apply_of_eq_two_mul (nerveEdgePath u) (nerveEdgePath v) t' rfl]
      exact congrArg (fun p : Path _ _ ↦ p t')
        (hmap 2 0 1 rfl rfl u (CategoryTheory.nerve.δ₂_mk₂_eq u v) rfl rfl)
    · push Not at ht
      let t' : I := ⟨2 * t.1 - 1, by linarith, by linarith [t.2.2]⟩
      rw [Path.trans_apply_of_eq_two_mul_sub_one fp2 fp0 t' rfl,
        Path.trans_apply_of_eq_two_mul_sub_one (nerveEdgePath u) (nerveEdgePath v) t' rfl]
      exact congrArg (fun p : Path _ _ ↦ p t')
        (hmap 0 1 2 rfl rfl v (CategoryTheory.nerve.δ₀_mk₂_eq u v) rfl rfl)
  have hR : fp1.map (SSet.continuous_toTopObjMk (X := nerve D) s₂) =
      (nerveEdgePath (u ≫ v)).cast hvPt0 hvPt2 :=
    hmap 1 0 2 rfl rfl (u ≫ v) (CategoryTheory.nerve.δ₁_mk₂_eq u v) rfl rfl
  have hmk : Path.Homotopic.Quotient.mk
      ((fp2.trans fp0).map (SSet.continuous_toTopObjMk (X := nerve D) s₂)) =
      Path.Homotopic.Quotient.mk
        (fp1.map (SSet.continuous_toTopObjMk (X := nerve D) s₂)) :=
    _root_.Quotient.sound (s := Path.Homotopic.setoid _ _) htri
  rw [hL, hR, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast] at hmk
  have huncast := congrArg (fun q ↦ q.cast hvPt0.symm hvPt2.symm) hmk
  rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast,
    quotient_cast_rfl, quotient_cast_rfl] at huncast
  exact huncast

/-! ### 2. 1-Skeleton Tent Cover and Vertex-Clamping Deformation -/

private lemma stdSimplex_fin2_bdry {w : StdSimplex ℝ (Fin 2)}
    (h : ¬ ∀ j : Fin 2, w.weights j ≠ 0) :
    w = StdSimplex.homeomorphI.symm 0 ∨ w = StdSimplex.homeomorphI.symm 1 := by
  push Not at h; obtain ⟨j, hj⟩ := h
  have htot := w.total_of_fintype; rw [Fin.sum_univ_two] at htot
  fin_cases j
  · dsimp at hj
    refine Or.inr (StdSimplex.weights_inj.1 ?_); ext k
    have h1 : (StdSimplex.homeomorphI.symm (1 : I)).weights 1 = 1 := by
      have := congrArg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply 1)
      rwa [StdSimplex.homeomorphI_apply_eq_mk] at this
    have ht1 := (StdSimplex.homeomorphI.symm (1 : I)).total_of_fintype
    rw [Fin.sum_univ_two, h1] at ht1
    fin_cases k <;> dsimp <;> linarith
  · dsimp at hj
    refine Or.inl (StdSimplex.weights_inj.1 ?_); ext k
    have h0 : (StdSimplex.homeomorphI.symm (0 : I)).weights 1 = 0 := by
      have := congrArg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply 0)
      rwa [StdSimplex.homeomorphI_apply_eq_mk] at this
    have ht0 := (StdSimplex.homeomorphI.symm (0 : I)).total_of_fintype
    rw [Fin.sum_univ_two, h0] at ht0
    fin_cases k <;> dsimp <;> linarith

/-- Piecewise-linear vertex-clamping homotopy on `[0, 1]`. -/
private def clampUnit (s u : I) : I :=
  ⟨(1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * max 0 (min 1 (3 * (u : ℝ) - 1)),
    add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) u.2.1) (mul_nonneg s.2.1 (le_max_left 0 _)),
    by have hm : max (0 : ℝ) (min 1 (3 * (u : ℝ) - 1)) ≤ 1 :=
         max_le (by norm_num) (min_le_left 1 _)
       nlinarith [s.2.1, s.2.2, u.2.2, hm]⟩

private lemma continuous_clampUnit : Continuous (fun p : I × I ↦ clampUnit p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hc1 : Continuous (fun p : I × I ↦ (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hc2 : Continuous (fun p : I × I ↦ (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub hc1).mul hc2).add
    (hc1.mul (continuous_const.max (continuous_const.min ((continuous_const.mul hc2).sub
      continuous_const))))

private lemma clampUnit_zero_left (u : I) : clampUnit 0 u = u := Subtype.ext (by simp [clampUnit])

private lemma clampUnit_zero_right (s : I) : clampUnit s 0 = 0 :=
  Subtype.ext <| by
    change (1 - (s : ℝ)) * 0 + (s : ℝ) * max 0 (min 1 (3 * 0 - 1)) = 0
    have hm : max (0 : ℝ) (min 1 (3 * 0 - 1)) = 0 := by norm_num
    rw [hm]; ring

private lemma clampUnit_one_right (s : I) : clampUnit s 1 = 1 :=
  Subtype.ext <| by
    change (1 - (s : ℝ)) * 1 + (s : ℝ) * max 0 (min 1 (3 * 1 - 1)) = 1
    rw [min_eq_left (by norm_num : (1 : ℝ) ≤ 3 * 1 - 1),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]; ring

private lemma clampUnit_one_of_le {u : I} (hu : (u : ℝ) ≤ 1 / 3) : clampUnit 1 u = 0 :=
  Subtype.ext <| by
    change (1 - 1) * (u : ℝ) + 1 * max 0 (min 1 (3 * (u : ℝ) - 1)) = 0
    rw [sub_self, zero_mul, one_mul, zero_add]
    exact max_eq_left (min_le_of_right_le (by linarith))

private lemma clampUnit_one_of_ge {u : I} (hu : 2 / 3 ≤ (u : ℝ)) : clampUnit 1 u = 1 :=
  Subtype.ext <| by
    change (1 - 1) * (u : ℝ) + 1 * max 0 (min 1 (3 * (u : ℝ) - 1)) = 1
    rw [sub_self, zero_mul, one_mul, zero_add,
      min_eq_left (by linarith : (1 : ℝ) ≤ 3 * (u : ℝ) - 1)]
    exact max_eq_right (by norm_num)

private def edgeBdryFun {K : SSet.{u}} (φ : StdSimplex ℝ (Fin 2) → ℝ)
    (e : K.nonDegenerate 1) (z : |K|) : ℝ :=
  match SSet.toTopNormalForm K z with
  | ⟨1, y, w, _⟩ => @ite _ (y = e) (Classical.propDecidable _) (φ w) 0
  | _ => 0

private lemma edgeBdryFun_toTopObjMk_zero {K : SSet.{u}} (φ : StdSimplex ℝ (Fin 2) → ℝ)
    (e : K.nonDegenerate 1) (v : K _⦋0⦌) (w : StdSimplex ℝ (Fin 1)) :
    edgeBdryFun φ e (SSet.toTopObjMk v w) = 0 := by
  have hv : v ∈ K.nonDegenerate 0 := by rw [SSet.nonDegenerate_zero]; trivial
  have hw : ∀ j : Fin 1, w.weights j ≠ 0 := fun j ↦ by
    rw [StdSimplex.weights_apply_eq_one w j]; exact one_ne_zero
  dsimp only [edgeBdryFun]; rw [SSet.toTopNormalForm_toTopObjMk_nonDegenerate K ⟨v, hv⟩ w hw]; rfl

private lemma edgeBdryFun_toTopObjMk_one {K : SSet.{u}} {φ : StdSimplex ℝ (Fin 2) → ℝ}
    (hφ0 : φ (StdSimplex.homeomorphI.symm 0) = 0) (hφ1 : φ (StdSimplex.homeomorphI.symm 1) = 0)
    (e y : K.nonDegenerate 1) [Decidable (y = e)] (w : StdSimplex ℝ (Fin 2)) :
    edgeBdryFun φ e (SSet.toTopObjMk y.1 w) = if y = e then φ w else 0 := by
  by_cases hw : ∀ j : Fin 2, w.weights j ≠ 0
  · dsimp only [edgeBdryFun]; rw [SSet.toTopNormalForm_toTopObjMk_nonDegenerate K y w hw]
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rcases stdSimplex_fin2_bdry hw with rfl | rfl
    · rw [hφ0, ite_self, homeomorphI_symm_zero_eq_δ₁, ← SSet.toTopObjMk_map,
        edgeBdryFun_toTopObjMk_zero]
    · rw [hφ1, ite_self, homeomorphI_symm_one_eq_δ₀, ← SSet.toTopObjMk_map,
        edgeBdryFun_toTopObjMk_zero]

private lemma continuous_edgeBdryFun {K : SSet.{u}} (hdim : ∀ n : ℕ, K.nonDegenerate n → n ≤ 1)
    {φ : StdSimplex ℝ (Fin 2) → ℝ} (hcont : Continuous φ)
    (hφ0 : φ (StdSimplex.homeomorphI.symm 0) = 0) (hφ1 : φ (StdSimplex.homeomorphI.symm 1) = 0)
    (e : K.nonDegenerate 1) : Continuous (edgeBdryFun φ e) := by
  classical
  rw [SSet.continuous_from_toTop_iff]; intro n x
  obtain ⟨m, f, _, y, rfl⟩ := SSet.exists_nonDegenerate K x
  rw [show edgeBdryFun φ e ∘ SSet.toTopObjMk (K.map f.op y.1) =
    (edgeBdryFun φ e ∘ SSet.toTopObjMk y.1) ∘ StdSimplex.map f by
      ext w; simp [SSet.toTopObjMk_map]]
  refine Continuous.comp ?_ (StdSimplex.continuous_map (R := ℝ) f)
  have hm := hdim m y
  match m with
  | 0 =>
    rw [show edgeBdryFun φ e ∘ SSet.toTopObjMk y.1 = fun _ ↦ 0 from
      funext (edgeBdryFun_toTopObjMk_zero φ e y.1)]; exact continuous_const
  | 1 =>
    rw [show edgeBdryFun φ e ∘ SSet.toTopObjMk y.1 = fun w ↦ if y = e then φ w else 0 from
      funext (edgeBdryFun_toTopObjMk_one hφ0 hφ1 e y)]
    by_cases hye : y = e
    · simp only [hye, ↓reduceIte]; exact hcont
    · simp only [hye, ↓reduceIte]; exact continuous_const
  | m + 2 => omega

private def edgeTent {K : SSet.{u}} (e : K.nonDegenerate 1) : |K| → ℝ :=
  edgeBdryFun (fun w ↦ min (w.weights 0) (w.weights 1)) e

private def edgeTentWeight1 {K : SSet.{u}} (e : K.nonDegenerate 1) : |K| → ℝ :=
  edgeBdryFun (fun w ↦ min (w.weights 0) (w.weights 1) * w.weights 1) e

private lemma min_weights_homeomorphI_symm_zero :
    min ((StdSimplex.homeomorphI.symm (0 : I)).weights 0)
        ((StdSimplex.homeomorphI.symm (0 : I)).weights 1) = 0 := by
  have h0 : (StdSimplex.homeomorphI.symm (0 : I)).weights 1 = 0 := by
    have := congrArg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply 0)
    rwa [StdSimplex.homeomorphI_apply_eq_mk] at this
  exact le_antisymm (by rw [h0]; exact min_le_right _ _)
    (le_min (StdSimplex.nonneg _ 0) (StdSimplex.nonneg _ 1))

private lemma min_weights_homeomorphI_symm_one :
    min ((StdSimplex.homeomorphI.symm (1 : I)).weights 0)
        ((StdSimplex.homeomorphI.symm (1 : I)).weights 1) = 0 := by
  have h1 : (StdSimplex.homeomorphI.symm (1 : I)).weights 1 = 1 := by
    have := congrArg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply 1)
    rwa [StdSimplex.homeomorphI_apply_eq_mk] at this
  have htot := (StdSimplex.homeomorphI.symm (1 : I)).total_of_fintype
  rw [Fin.sum_univ_two, h1] at htot
  have h0 : (StdSimplex.homeomorphI.symm (1 : I)).weights 0 = 0 := by linarith
  exact le_antisymm (by rw [h0]; exact min_le_left _ _)
    (le_min (StdSimplex.nonneg _ 0) (StdSimplex.nonneg _ 1))

private lemma continuous_edgeTent {K : SSet.{u}}
    (hdim : ∀ n : ℕ, K.nonDegenerate n → n ≤ 1) (e : K.nonDegenerate 1) :
    Continuous (edgeTent e) := by
  have hc (j : Fin 2) : Continuous (fun w : StdSimplex ℝ (Fin 2) ↦ w.weights j) :=
    (continuous_apply j).comp
      ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff.mp continuous_id)
  exact continuous_edgeBdryFun hdim ((hc 0).min (hc 1))
    min_weights_homeomorphI_symm_zero min_weights_homeomorphI_symm_one e

private lemma continuous_edgeTentWeight1 {K : SSet.{u}}
    (hdim : ∀ n : ℕ, K.nonDegenerate n → n ≤ 1) (e : K.nonDegenerate 1) :
    Continuous (edgeTentWeight1 e) := by
  have hc (j : Fin 2) : Continuous (fun w : StdSimplex ℝ (Fin 2) ↦ w.weights j) :=
    (continuous_apply j).comp
      ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff.mp continuous_id)
  exact continuous_edgeBdryFun hdim (((hc 0).min (hc 1)).mul (hc 1))
    (by dsimp only [Pi.mul_apply]; rw [min_weights_homeomorphI_symm_zero, zero_mul])
    (by dsimp only [Pi.mul_apply]; rw [min_weights_homeomorphI_symm_one, zero_mul]) e

private def clampToTop {K : SSet.{u}} (_ : ∀ n : ℕ, K.nonDegenerate n → n ≤ 1)
    (z : |K|) (s : I) : |K| :=
  match SSet.toTopNormalForm K z with
  | ⟨1, y, w, _⟩ =>
    SSet.toTopObjMk y.1
      (StdSimplex.homeomorphI.symm (clampUnit s (StdSimplex.homeomorphI w)))
  | _ => z

private lemma clampToTop_toTopObjMk_zero {K : SSet.{u}}
    (hdim : ∀ n : ℕ, K.nonDegenerate n → n ≤ 1)
    (v : K _⦋0⦌) (w : StdSimplex ℝ (Fin 1)) (s : I) :
    clampToTop hdim (SSet.toTopObjMk v w) s = SSet.toTopObjMk v w := by
  have hv : v ∈ K.nonDegenerate 0 := by rw [SSet.nonDegenerate_zero]; trivial
  have hw : ∀ j : Fin 1, w.weights j ≠ 0 := fun j ↦ by
    rw [StdSimplex.weights_apply_eq_one w j]; exact one_ne_zero
  dsimp only [clampToTop]; rw [SSet.toTopNormalForm_toTopObjMk_nonDegenerate K ⟨v, hv⟩ w hw]; rfl

private lemma clampToTop_toTopObjMk_one {K : SSet.{u}}
    (hdim : ∀ n : ℕ, K.nonDegenerate n → n ≤ 1)
    (y : K.nonDegenerate 1) (w : StdSimplex ℝ (Fin 2)) (s : I) :
    clampToTop hdim (SSet.toTopObjMk y.1 w) s =
      SSet.toTopObjMk y.1
        (StdSimplex.homeomorphI.symm (clampUnit s (StdSimplex.homeomorphI w))) := by
  by_cases hw : ∀ j : Fin 2, w.weights j ≠ 0
  · dsimp only [clampToTop]; rw [SSet.toTopNormalForm_toTopObjMk_nonDegenerate K y w hw]; rfl
  · rcases stdSimplex_fin2_bdry hw with rfl | rfl
    · rw [Homeomorph.apply_symm_apply, clampUnit_zero_right, homeomorphI_symm_zero_eq_δ₁,
        ← SSet.toTopObjMk_map, clampToTop_toTopObjMk_zero]
    · rw [Homeomorph.apply_symm_apply, clampUnit_one_right, homeomorphI_symm_one_eq_δ₀,
        ← SSet.toTopObjMk_map, clampToTop_toTopObjMk_zero]

private lemma clampToTop_zero {K : SSet.{u}} (hdim : ∀ n : ℕ, K.nonDegenerate n → n ≤ 1)
    (z : |K|) : clampToTop hdim z 0 = z := by
  obtain ⟨n, x, w, rfl⟩ := SSet.toTopObjMk_surjective K z
  obtain ⟨m, f, _, y, rfl⟩ := SSet.exists_nonDegenerate K x
  rw [SSet.toTopObjMk_map]; have hm := hdim m y
  match m with
  | 0 => exact clampToTop_toTopObjMk_zero hdim y.1 _ 0
  | 1 => rw [clampToTop_toTopObjMk_one, clampUnit_zero_left, Homeomorph.symm_apply_apply]
  | m + 2 => omega

private lemma continuous_clampToTop_uncurry {K : SSet.{u}}
    (hdim : ∀ n : ℕ, K.nonDegenerate n → n ≤ 1) :
    Continuous (fun p : |K| × I ↦ clampToTop hdim p.1 p.2) := by
  have hcur (z : |K|) : Continuous (clampToTop hdim z) := by
    obtain ⟨n, x, w, rfl⟩ := SSet.toTopObjMk_surjective K z
    obtain ⟨m, f, _, y, rfl⟩ := SSet.exists_nonDegenerate K x
    rw [SSet.toTopObjMk_map]; have hm := hdim m y
    match m with
    | 0 =>
      rw [show clampToTop hdim (SSet.toTopObjMk y.1 (StdSimplex.map f w)) =
        fun _ ↦ SSet.toTopObjMk y.1 (StdSimplex.map f w) from
        funext (clampToTop_toTopObjMk_zero hdim y.1 _)]; exact continuous_const
    | 1 =>
      rw [show clampToTop hdim (SSet.toTopObjMk y.1 (StdSimplex.map f w)) =
        fun s ↦ SSet.toTopObjMk y.1 (StdSimplex.homeomorphI.symm
          (clampUnit s (StdSimplex.homeomorphI (StdSimplex.map f w)))) from
        funext (clampToTop_toTopObjMk_one hdim y _)]
      exact (SSet.continuous_toTopObjMk y.1).comp
        (StdSimplex.homeomorphI.symm.continuous.comp
          (continuous_clampUnit.comp (continuous_id.prodMk continuous_const)))
    | m + 2 => omega
  let F : |K| → C(I, |K|) := fun z ↦ ⟨clampToTop hdim z, hcur z⟩
  have hF : Continuous F := by
    rw [SSet.continuous_from_toTop_iff]; intro n x
    obtain ⟨m, f, _, y, rfl⟩ := SSet.exists_nonDegenerate K x
    rw [show F ∘ SSet.toTopObjMk (K.map f.op y.1) =
      (F ∘ SSet.toTopObjMk y.1) ∘ StdSimplex.map f by ext w s; simp [F, SSet.toTopObjMk_map]]
    refine Continuous.comp (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
      (StdSimplex.continuous_map (R := ℝ) f)
    have hm := hdim m y
    match m with
    | 0 =>
      refine Continuous.congr ((SSet.continuous_toTopObjMk y.1).comp continuous_fst) ?_
      rintro ⟨w, s⟩; exact (clampToTop_toTopObjMk_zero hdim y.1 w s).symm
    | 1 =>
      refine Continuous.congr
        ((SSet.continuous_toTopObjMk y.1).comp
          (StdSimplex.homeomorphI.symm.continuous.comp (continuous_clampUnit.comp
            (continuous_snd.prodMk (StdSimplex.homeomorphI.continuous.comp continuous_fst))))) ?_
      rintro ⟨w, s⟩; exact (clampToTop_toTopObjMk_one hdim y w s).symm
    | m + 2 => omega
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩

private lemma clampToTop_one_mem_vertices {K : SSet.{u}}
    (hdim : ∀ n : ℕ, K.nonDegenerate n → n ≤ 1) {z : |K|}
    (hz : ∀ e : K.nonDegenerate 1, edgeTent e z < 1 / 3) :
    ∃ v : K _⦋0⦌, clampToTop hdim z 1 = SSet.toTopObjMk v default := by
  classical
  rcases hnf : SSet.toTopNormalForm K z with ⟨n, y, ⟨w, hw⟩⟩
  have hz_eq : z = SSet.toTopObjMk y.1 w := by
    rw [← (SSet.toTopNormalForm K).symm_apply_apply z, hnf, SSet.toTopNormalForm_symm_apply]
  have hn := hdim n y
  match n with
  | 0 => refine ⟨y.1, ?_⟩; rw [hz_eq, clampToTop_toTopObjMk_zero, Subsingleton.elim w default]
  | 1 =>
    have htent := hz y
    rw [hz_eq, edgeTent, edgeBdryFun_toTopObjMk_one min_weights_homeomorphI_symm_zero
      min_weights_homeomorphI_symm_one] at htent
    simp only [↓reduceIte] at htent
    rw [hz_eq, clampToTop_toTopObjMk_one]
    have hu_val : ((StdSimplex.homeomorphI w : I) : ℝ) = w.weights 1 :=
      StdSimplex.homeomorphI_apply_coe w
    have htot := w.total_of_fintype; rw [Fin.sum_univ_two, ← hu_val] at htot
    rcases min_lt_iff.mp htent with h0 | h1
    · rw [clampUnit_one_of_ge (by linarith), homeomorphI_symm_one_eq_δ₀, ← SSet.toTopObjMk_map]
      exact ⟨_, rfl⟩
    · rw [clampUnit_one_of_le (by linarith), homeomorphI_symm_zero_eq_δ₁, ← SSet.toTopObjMk_map]
      exact ⟨_, rfl⟩
  | n + 2 => omega

/-! ### 3. Spanning-Star Edge Loops, Anchors, and Full $\pi_1$ Generation -/

/-- Based loop class `[t X ⋆ u ⋆ (t Y)⁻¹]` in `FundamentalGroup |nerve D| (nerveVertexPt x₀)`
associated to a morphism `u : X ⟶ Y` relative to a spanning star `t : ∀ X, x₀ ⟶ X`. -/
@[expose]
def starEdgeLoop {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) {X Y : D} (u : X ⟶ Y) :
    FundamentalGroup |nerve D| (nerveVertexPt x₀) :=
  CategoryTheory.End.of
    (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath (t X))) ≫
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath u)) ≫
      CategoryTheory.Groupoid.inv
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath (t Y)))))

/-- Definitional expansion of `starEdgeLoop`. -/
theorem starEdgeLoop_def {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) {X Y : D} (u : X ⟶ Y) :
    starEdgeLoop t u =
      CategoryTheory.End.of
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath (t X))) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath u)) ≫
          CategoryTheory.Groupoid.inv
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath (t Y))))) :=
  rfl

@[simp]
theorem starEdgeLoop_id {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) (X : D) : starEdgeLoop t (𝟙 X) = 1 := by
  refine CategoryTheory.End.ext ?_
  change _ ≫ _ ≫ _ = 𝟙 _; rw [nerveEdgePath_id X]
  have hid : FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (Path.refl (nerveVertexPt X))) = 𝟙 _ := rfl
  rw [hid, Category.id_comp, CategoryTheory.Groupoid.comp_inv]

/-- When `t x₀ = 𝟙 x₀`, every spanning-star ray `t X : x₀ ⟶ X` yields the trivial loop. -/
theorem starEdgeLoop_star {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) (ht₀ : t x₀ = 𝟙 x₀) (X : D) :
    starEdgeLoop t (t X) = 1 := by
  refine CategoryTheory.End.ext ?_
  change _ ≫ _ ≫ _ = 𝟙 _
  rw [ht₀, nerveEdgePath_id x₀]
  have hid : FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (Path.refl (nerveVertexPt x₀))) = 𝟙 _ := rfl
  rw [hid, Category.id_comp, CategoryTheory.Groupoid.comp_inv]

/-- Categorical composition of spanning-star edge loops in `FundamentalGroupoid |nerve D|`. -/
theorem starEdgeLoop_comp_hom {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) {X Y Z : D} (u : X ⟶ Y) (v : Y ⟶ Z) :
    (starEdgeLoop t u).asHom ≫ (starEdgeLoop t v).asHom = (starEdgeLoop t (u ≫ v)).asHom := by
  dsimp [starEdgeLoop]
  rw [Category.assoc, Category.assoc, ← Category.assoc (CategoryTheory.Groupoid.inv _),
    CategoryTheory.Groupoid.inv_comp, Category.id_comp,
    ← Category.assoc (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath u))),
    fromPath_nerveEdgePath_comp u v]

/-- Group multiplication law `starEdgeLoop t (u ≫ v) = starEdgeLoop t v * starEdgeLoop t u`.
Note that in Mathlib, `FundamentalGroup` is `CategoryTheory.End`, whose multiplication reverses
categorical composition (`g * f = f ≫ g`). -/
theorem starEdgeLoop_mul {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) {X Y Z : D} (u : X ⟶ Y) (v : Y ⟶ Z) :
    starEdgeLoop t (u ≫ v) = starEdgeLoop t v * starEdgeLoop t u :=
  CategoryTheory.End.ext (starEdgeLoop_comp_hom t u v).symm

/-- Subgroup of `FundamentalGroup |nerve D| (nerveVertexPt x₀)` generated by all
`starEdgeLoop t u`. -/
@[expose]
def starEdgeSubgroup {D : Type u} [SmallCategory D] {x₀ : D} (t : ∀ X : D, x₀ ⟶ X) :
    Subgroup (FundamentalGroup |nerve D| (nerveVertexPt x₀)) :=
  Subgroup.closure (Set.range fun p : Σ X Y : D, (X ⟶ Y) ↦ starEdgeLoop t p.2.2)

/-- Every `starEdgeLoop t u` belongs to `starEdgeSubgroup t`. -/
theorem starEdgeLoop_mem {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) {X Y : D} (u : X ⟶ Y) : starEdgeLoop t u ∈ starEdgeSubgroup t :=
  Subgroup.subset_closure ⟨⟨X, Y, u⟩, rfl⟩

private lemma fromPath_cast_left {X : Type*} [TopologicalSpace X] {a a' b : X}
    (γ : Path a b) (ha : a' = a) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.cast ha rfl)) =
      eqToHom (congrArg FundamentalGroupoid.mk ha) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) := by
  subst ha; simp

private lemma fromPath_cast_right {X : Type*} [TopologicalSpace X] {a b b' : X}
    (γ : Path a b) (hb : b' = b) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.cast rfl hb)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
        eqToHom (congrArg FundamentalGroupoid.mk hb.symm) := by
  subst hb; simp

private lemma fromPath_cast_both {X : Type*} [TopologicalSpace X] {a a' b b' : X}
    (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.cast ha hb)) =
      eqToHom (congrArg FundamentalGroupoid.mk ha) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
        eqToHom (congrArg FundamentalGroupoid.mk hb.symm) := by
  subst ha; subst hb; simp

private lemma groupoid_inv_eqToHom {G : Type*} [Groupoid G] {X Y : G} (h : X = Y) :
    CategoryTheory.Groupoid.inv (eqToHom h) = eqToHom h.symm := by
  subst h; simp

private lemma inv_eqToHom_eq {G : Type*} [Groupoid G] {X Y : G} (h : X = Y) :
    inv (eqToHom h) = eqToHom h.symm := by
  subst h; simp

private abbrev nerveObjOfZero {D : Type u} [SmallCategory D] (x : (nerve D) _⦋0⦌) : D :=
  nerveEquiv (x : ComposableArrows D 0)

private abbrev nerveEdgeSrc {D : Type u} [SmallCategory D] (x : (nerve D) _⦋1⦌) : D :=
  (x : ComposableArrows D 1).obj 0

private abbrev nerveEdgeTgt {D : Type u} [SmallCategory D] (x : (nerve D) _⦋1⦌) : D :=
  (x : ComposableArrows D 1).obj 1

private abbrev nerveEdgeHom {D : Type u} [SmallCategory D] (x : (nerve D) _⦋1⦌) :
    nerveEdgeSrc x ⟶ nerveEdgeTgt x :=
  (x : ComposableArrows D 1).map' 0 1

private lemma mk₁_nerveEdgeHom {D : Type u} [SmallCategory D] (x : (nerve D) _⦋1⦌) :
    nerveEdgeSimplex (nerveEdgeHom x) = x := by
  change (ComposableArrows.mk₁ (nerveEdgeHom x) : ComposableArrows D 1) =
    (x : ComposableArrows D 1)
  exact ComposableArrows.ext₁ rfl rfl (by simp)

private lemma nerveEdgePath_apply_eq_map_ι {D : Type u} [SmallCategory D]
    {B : (nerve D).Subcomplex} (y : (B : SSet.{u}).nonDegenerate 1) (q : I) :
    (nerveEdgePath (nerveEdgeHom y.1.1)) q =
      SSet.toTop.map B.ι (SSet.toTopObjMk y.1 (StdSimplex.homeomorphI.symm q)) := by
  rw [SSet.toTop_map_toTopObjMk]
  change SSet.toTopObjMk (nerveEdgeSimplex (nerveEdgeHom y.1.1)) _ =
    SSet.toTopObjMk y.1.1 _
  exact congrArg (fun x : (nerve D) _⦋1⦌ ↦ SSet.toTopObjMk x _) (mk₁_nerveEdgeHom y.1.1)

private lemma subpath_cast_congr_right {X : Type*} [TopologicalSpace X] {a a' b : X}
    (γ : Path a b) (ha : a' = γ 0) {q₁ q₂ : I} (hq : q₁ = q₂) {pt : X} {hpt₁ : γ q₁ = pt} :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ((γ.subpath 0 q₁).cast ha rfl)) ≫
        eqToHom (congrArg FundamentalGroupoid.mk hpt₁) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ((γ.subpath 0 q₂).cast ha rfl)) ≫
        eqToHom (congrArg FundamentalGroupoid.mk ((congrArg γ hq.symm).trans hpt₁)) := by
  subst hq; rfl

private def starAnchorMorAux {D : Type u} [SmallCategory D] {x₀ : D} (t : ∀ X : D, x₀ ⟶ X)
    {B : (nerve D).Subcomplex} {pt : |nerve D|}
    (nf : (B : SSet.{u}).NormalForm) (hn : nf.1 ≤ 1)
    (hz : pt = SSet.toTopObjMk (X := nerve D) nf.2.1.1.1 nf.2.2.1) :
    FundamentalGroupoid.mk (nerveVertexPt x₀) ⟶ FundamentalGroupoid.mk pt :=
  match nf, hn, hz with
  | ⟨0, y, ⟨w, _⟩⟩, _, hz =>
    FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (nerveEdgePath (t (nerveObjOfZero y.1.1)))) ≫
      eqToHom (congrArg FundamentalGroupoid.mk
        (show nerveVertexPt (nerveObjOfZero y.1.1) = pt by
          rw [hz, nerveVertexPt_def, Subsingleton.elim default w]
          exact congrArg (fun x ↦ SSet.toTopObjMk x w) (Equiv.symm_apply_apply nerveEquiv _)))
  | ⟨1, y, ⟨w, _⟩⟩, _, hz =>
    let q : I := StdSimplex.homeomorphI w
    let uMor := nerveEdgeHom y.1.1
    FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (nerveEdgePath (t (nerveEdgeSrc y.1.1)))) ≫
      FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk
          (((nerveEdgePath uMor).subpath 0 q).cast (nerveEdgePath uMor).source.symm rfl)) ≫
      eqToHom (congrArg FundamentalGroupoid.mk (show (nerveEdgePath uMor) q = pt by
        change SSet.toTopObjMk (X := nerve D) (nerveEdgeSimplex uMor)
          (StdSimplex.homeomorphI.symm q) = pt
        rw [hz]; dsimp only [q, uMor]; rw [Homeomorph.symm_apply_apply]
        exact congrArg (fun x : (nerve D) _⦋1⦌ ↦ SSet.toTopObjMk x w) (mk₁_nerveEdgeHom y.1.1)))
  | ⟨k + 2, _, _⟩, hn, _ =>
    False.elim (Nat.not_succ_le_self 1
      (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) hn))

private lemma starAnchorMorAux_congr_nf {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) {B : (nerve D).Subcomplex} {pt : |nerve D|}
    {nf₁ nf₂ : (B : SSet.{u}).NormalForm} (hnf : nf₁ = nf₂) (hn₁ : nf₁.1 ≤ 1)
    (hz₁ : pt = SSet.toTopObjMk (X := nerve D) nf₁.2.1.1.1 nf₁.2.2.1) :
    starAnchorMorAux t nf₁ hn₁ hz₁ =
      starAnchorMorAux t nf₂ (hnf ▸ hn₁) (hnf ▸ hz₁) := by
  subst hnf; rfl

private def starAnchorMor {D : Type u} [SmallCategory D] {x₀ : D} (t : ∀ X : D, x₀ ⟶ X)
    {B : (nerve D).Subcomplex} (hdim : ∀ n : ℕ, (B : SSet.{u}).nonDegenerate n → n ≤ 1)
    (z : |B|) :
    FundamentalGroupoid.mk (nerveVertexPt x₀) ⟶
      FundamentalGroupoid.mk (SSet.toTop.map B.ι z) :=
  let nf := SSet.toTopNormalForm (B : SSet.{u}) z
  starAnchorMorAux t nf (hdim nf.1 nf.2.1) (by
    conv_lhs => rw [← (SSet.toTopNormalForm (B : SSet.{u})).symm_apply_apply z]
    rw [SSet.toTopNormalForm_symm_apply, SSet.toTop_map_toTopObjMk]; rfl)

private lemma starAnchorMor_congr {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) {B : (nerve D).Subcomplex}
    (hdim : ∀ n : ℕ, (B : SSet.{u}).nonDegenerate n → n ≤ 1)
    {z₁ z₂ : |B|} (h : z₁ = z₂) :
    starAnchorMor t hdim z₁ = starAnchorMor t hdim z₂ ≫
      eqToHom (congrArg FundamentalGroupoid.mk (congrArg (SSet.toTop.map B.ι) h.symm)) := by
  subst h; simp

private lemma starAnchorMor_vertex {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) {B : (nerve D).Subcomplex}
    (hdim : ∀ n : ℕ, (B : SSet.{u}).nonDegenerate n → n ≤ 1) (v : (B : SSet.{u}) _⦋0⦌) :
    starAnchorMor t hdim (SSet.toTopObjMk v default) =
      FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (nerveEdgePath (t (nerveObjOfZero v.1)))) ≫
      eqToHom (congrArg FundamentalGroupoid.mk
        (show nerveVertexPt (nerveObjOfZero v.1) =
            SSet.toTop.map B.ι (SSet.toTopObjMk v default) by
          rw [nerveVertexPt_def, SSet.toTop_map_toTopObjMk]
          exact congrArg (fun x ↦ SSet.toTopObjMk x default)
            (Equiv.symm_apply_apply nerveEquiv _))) := by
  have hv : v ∈ (B : SSet.{u}).nonDegenerate 0 := by rw [SSet.nonDegenerate_zero]; trivial
  have hw : ∀ j : Fin 1, (default : StdSimplex ℝ (Fin 1)).weights j ≠ 0 := fun j ↦ by
    rw [StdSimplex.weights_apply_eq_one]; exact one_ne_zero
  dsimp only [starAnchorMor]
  rw [starAnchorMorAux_congr_nf t
    (SSet.toTopNormalForm_toTopObjMk_nonDegenerate (B : SSet.{u}) ⟨v, hv⟩ default hw)]
  rfl

private lemma starAnchorMor_vertex_of_eq {D : Type u} [SmallCategory D] {x₀ X' : D}
    (t : ∀ X : D, x₀ ⟶ X) {B : (nerve D).Subcomplex}
    (hdim : ∀ n : ℕ, (B : SSet.{u}).nonDegenerate n → n ≤ 1) (v : (B : SSet.{u}) _⦋0⦌)
    (hX : nerveObjOfZero v.1 = X') :
    starAnchorMor t hdim (SSet.toTopObjMk v default) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath (t X'))) ≫
      eqToHom (congrArg FundamentalGroupoid.mk
        (show nerveVertexPt X' = SSet.toTop.map B.ι (SSet.toTopObjMk v default) by
          rw [← hX, nerveVertexPt_def, SSet.toTop_map_toTopObjMk]
          exact congrArg (fun x ↦ SSet.toTopObjMk x default)
            (Equiv.symm_apply_apply nerveEquiv _))) := by
  subst hX; exact starAnchorMor_vertex t hdim v

private lemma starAnchorMor_edge_point {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) {B : (nerve D).Subcomplex}
    (hdim : ∀ n : ℕ, (B : SSet.{u}).nonDegenerate n → n ≤ 1)
    (y : (B : SSet.{u}).nonDegenerate 1) (q : I) :
    ∃ g ∈ starEdgeSubgroup t,
      starAnchorMor t hdim (SSet.toTopObjMk y.1 (StdSimplex.homeomorphI.symm q)) =
        g.asHom ≫
          FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk (nerveEdgePath (t (nerveEdgeSrc y.1.1)))) ≫
          FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk
              (((nerveEdgePath (nerveEdgeHom y.1.1)).subpath 0 q).cast
                (nerveEdgePath (nerveEdgeHom y.1.1)).source.symm rfl)) ≫
          eqToHom (congrArg FundamentalGroupoid.mk (nerveEdgePath_apply_eq_map_ι y q)) := by
  let uMor := nerveEdgeHom y.1.1
  by_cases hq : q = 0 ∨ q = 1
  · rcases hq with rfl | rfl
    · refine ⟨1, Subgroup.one_mem _, ?_⟩
      rw [CategoryTheory.End.one_asHom, Category.id_comp]
      have hpt_eq : SSet.toTopObjMk y.1 (StdSimplex.homeomorphI.symm 0) =
          SSet.toTopObjMk ((B : SSet.{u}).δ (1 : Fin 2) y.1) default := by
        rw [homeomorphI_symm_zero_eq_δ₁, ← SSet.toTopObjMk_map]; rfl
      have hcongr := starAnchorMor_congr t hdim hpt_eq
      have hv_eq : nerveObjOfZero (((B : SSet.{u}).δ (1 : Fin 2) y.1).1) =
          nerveEdgeSrc y.1.1 := rfl
      have hsub0 : ((nerveEdgePath uMor).subpath 0 0).cast (nerveEdgePath uMor).source.symm rfl =
          (Path.refl (nerveVertexPt (nerveEdgeSrc y.1.1))).cast rfl
            (nerveEdgePath uMor).source := by
        ext r; rw [Path.cast_coe, Path.subpath_self]; exact (nerveEdgePath uMor).source
      rw [hcongr, starAnchorMor_vertex_of_eq t hdim _ hv_eq, hsub0, fromPath_cast_right]
      have hrefl : FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (Path.refl (nerveVertexPt (nerveEdgeSrc y.1.1)))) = 𝟙 _ := rfl
      rw [hrefl, Category.id_comp]
      simp only [Category.assoc, eqToHom_trans]
    · refine ⟨(starEdgeLoop t uMor)⁻¹, Subgroup.inv_mem _ (starEdgeLoop_mem t uMor), ?_⟩
      have hinv_eq : ((starEdgeLoop t uMor)⁻¹).asHom =
          CategoryTheory.Groupoid.inv (starEdgeLoop t uMor).asHom := by
        have hm : ((starEdgeLoop t uMor)⁻¹ * starEdgeLoop t uMor).asHom = 𝟙 _ := by
          rw [inv_mul_cancel]; rfl
        rw [CategoryTheory.End.mul_asHom] at hm
        exact (IsIso.eq_inv_of_hom_inv_id hm).trans (CategoryTheory.Groupoid.inv_eq_inv _).symm
      rw [hinv_eq]
      have hpt_eq : SSet.toTopObjMk y.1 (StdSimplex.homeomorphI.symm 1) =
          SSet.toTopObjMk ((B : SSet.{u}).δ (0 : Fin 2) y.1) default := by
        rw [homeomorphI_symm_one_eq_δ₀, ← SSet.toTopObjMk_map]; rfl
      have hcongr := starAnchorMor_congr t hdim hpt_eq
      have hv_eq : nerveObjOfZero (((B : SSet.{u}).δ (0 : Fin 2) y.1).1) =
          nerveEdgeTgt y.1.1 := rfl
      have hsub1 : ((nerveEdgePath uMor).subpath 0 1).cast (nerveEdgePath uMor).source.symm rfl =
          (nerveEdgePath uMor).cast rfl (nerveEdgePath uMor).target := by
        ext r; rw [Path.cast_coe, Path.subpath_zero_one]; rfl
      rw [hcongr, starAnchorMor_vertex_of_eq t hdim _ hv_eq, hsub1, fromPath_cast_right]
      dsimp only [starEdgeLoop]
      let p₀ := FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (nerveEdgePath (t (nerveEdgeSrc y.1.1))))
      let pᵤ := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (nerveEdgePath uMor))
      let p₁ := FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (nerveEdgePath (t (nerveEdgeTgt y.1.1))))
      have hinv : CategoryTheory.Groupoid.inv (p₀ ≫ pᵤ ≫ CategoryTheory.Groupoid.inv p₁) ≫
          p₀ ≫ pᵤ = p₁ := by
        rw [CategoryTheory.Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_comp,
          CategoryTheory.Groupoid.inv_eq_inv, IsIso.inv_inv]
        simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
        show (CategoryTheory.Groupoid.inv _ ≫ p₀) ≫ pᵤ =
          CategoryTheory.Groupoid.inv _ ≫ (p₀ ≫ pᵤ) from Category.assoc _ _ _, hinv]
      dsimp only [p₁]
      simp only [Category.assoc, eqToHom_trans]
  · push Not at hq; refine ⟨1, Subgroup.one_mem _, ?_⟩
    rw [CategoryTheory.End.one_asHom, Category.id_comp]
    have hw : ∀ j : Fin 2, (StdSimplex.homeomorphI.symm q).weights j ≠ 0 := fun j hj ↦ by
      rcases stdSimplex_fin2_bdry (by push Not; exact ⟨j, hj⟩) with h0 | h1
      · exact hq.1 (StdSimplex.homeomorphI.symm.injective h0)
      · exact hq.2 (StdSimplex.homeomorphI.symm.injective h1)
    dsimp only [starAnchorMor]
    rw [starAnchorMorAux_congr_nf t
      (SSet.toTopNormalForm_toTopObjMk_nonDegenerate (B : SSet.{u}) y _ hw)]
    dsimp only [starAnchorMorAux]
    rw [subpath_cast_congr_right _ _ (Homeomorph.apply_symm_apply _ q) (hpt₁ := by
      rw [Homeomorph.apply_symm_apply]; exact nerveEdgePath_apply_eq_map_ι y q)]

private lemma loop_mem_starEdgeSubgroup_of_dim_le_one {D : Type u} [SmallCategory D]
    {x₀ : D} (t : ∀ X : D, x₀ ⟶ X) (ht₀ : t x₀ = 𝟙 x₀)
    (B : (nerve D).Subcomplex) [Finite (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n)]
    (hdim : ∀ n : ℕ, (B : SSet.{u}).nonDegenerate n → n ≤ 1)
    (hv₀ : nerveVertexSimplex x₀ ∈ B.obj (op ⦋0⦌))
    (γ : Path (SSet.toTopObjMk (X := B) ⟨nerveVertexSimplex x₀, hv₀⟩ default)
              (SSet.toTopObjMk (X := B) ⟨nerveVertexSimplex x₀, hv₀⟩ default))
    (hxB : SSet.toTop.map B.ι
      (SSet.toTopObjMk (X := B) ⟨nerveVertexSimplex x₀, hv₀⟩ default) =
        nerveVertexPt x₀) :
    FundamentalGroup.mapOfEq (SSet.toTop.map B.ι).hom hxB
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∈ starEdgeSubgroup t := by
  classical
  let vB : (B : SSet.{u}) _⦋0⦌ := ⟨nerveVertexSimplex x₀, hv₀⟩
  let xB : |B| := SSet.toTopObjMk vB default
  let pt₀ : |nerve D| := nerveVertexPt x₀
  let snap : C(|B|, |B|) :=
    ⟨fun z ↦ clampToTop hdim z 1,
      (continuous_clampToTop_uncurry hdim).comp (continuous_id.prodMk continuous_const)⟩
  let γ' : Path xB xB :=
    (γ.map snap.continuous).cast (clampToTop_toTopObjMk_zero hdim vB default 1).symm
      (clampToTop_toTopObjMk_zero hdim vB default 1).symm
  have hγγ' : γ.Homotopic γ' :=
    ⟨{ toFun := fun p ↦ clampToTop hdim (γ p.2) p.1
       continuous_toFun := (continuous_clampToTop_uncurry hdim).comp
         ((γ.continuous.comp continuous_snd).prodMk continuous_fst)
       map_zero_left := fun r ↦ clampToTop_zero hdim (γ r)
       map_one_left := fun _ ↦ rfl
       prop' := fun s _ hx ↦ by
         rcases hx with rfl | rfl
         · change clampToTop hdim (γ 0) s = γ 0
           rw [γ.source]; exact clampToTop_toTopObjMk_zero hdim vB default s
         · change clampToTop hdim (γ 1) s = γ 1
           rw [γ.target]; exact clampToTop_toTopObjMk_zero hdim vB default s }⟩
  have : Finite ((B : SSet.{u}).nonDegenerate 1) :=
    Finite.of_injective (fun e ↦ (⟨1, e⟩ : Σ n, (B : SSet.{u}).nonDegenerate n))
      (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
  have : Finite ((B : SSet.{u}) _⦋0⦌) :=
    Finite.of_injective (fun v ↦ (⟨0, ⟨v, by rw [SSet.nonDegenerate_zero]; trivial⟩⟩ :
      Σ n, (B : SSet.{u}).nonDegenerate n))
      (fun _ _ h ↦ congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2))
  have : T2Space |B| := SSet.t2Space_toTop_of_finite (B : SSet.{u})
  let U : Unit ⊕ (B : SSet.{u}).nonDegenerate 1 → Set |B| := fun i ↦
    match i with
    | .inl () => ⋂ e : (B : SSet.{u}).nonDegenerate 1, {z | edgeTent e z < 1 / 3}
    | .inr e => {z | 1 / 4 < edgeTent e z}
  have hU_open (i) : IsOpen (U i) := by
    cases i with
    | inl _ =>
      exact isOpen_iInter_of_finite fun e ↦ isOpen_lt (continuous_edgeTent hdim e) continuous_const
    | inr e => exact isOpen_lt continuous_const (continuous_edgeTent hdim e)
  have hU_nhds (z : |B|) : ∃ i, U i ∈ 𝓝 z := by
    by_cases hall : ∀ e : (B : SSet.{u}).nonDegenerate 1, edgeTent e z < 1 / 3
    · exact ⟨.inl (), (hU_open (.inl ())).mem_nhds (Set.mem_iInter.mpr hall)⟩
    · push Not at hall; obtain ⟨e, he⟩ := hall
      exact ⟨.inr e, (hU_open (.inr e)).mem_nhds (by dsimp [U]; linarith)⟩
  obtain ⟨N, hN, hpart0⟩ := Path.exists_uniformPartition_mem_of_nhds hU_nhds γ
  have hpart := hpart0 N le_rfl
  let δ : Path pt₀ pt₀ := (γ'.map (SSet.toTop.map B.ι).hom.continuous).cast hxB.symm hxB.symm
  have hmap_eq : FundamentalGroup.mapOfEq (SSet.toTop.map B.ι).hom hxB
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) := by
    rw [show Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk γ' from
      _root_.Quotient.sound (s := Path.Homotopic.setoid _ _) hγγ']
    refine CategoryTheory.End.ext ?_
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.fromPath]
    change ((Path.Homotopic.Quotient.mk γ').map (SSet.toTop.map B.ι).hom).cast _ _ = _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rw [hmap_eq]
  let aMor (k : ℕ) : FundamentalGroupoid.mk pt₀ ⟶
      FundamentalGroupoid.mk (δ (unitInterval.uniformPartitionPt N k)) :=
    starAnchorMor t hdim (γ' (unitInterval.uniformPartitionPt N k))
  let stepLoop (k : ℕ) : FundamentalGroup |nerve D| pt₀ :=
    CategoryTheory.End.of (aMor k ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
      (δ.subpath (unitInterval.uniformPartitionPt N k)
        (unitInterval.uniformPartitionPt N (k + 1)))) ≫
      CategoryTheory.Groupoid.inv (aMor (k + 1)))
  have hstep_mem (k : ℕ) (hk : k < N) : stepLoop k ∈ starEdgeSubgroup t := by
    obtain ⟨i, hi⟩ := hpart k hk
    let tk := unitInterval.uniformPartitionPt N k
    let tk1 := unitInterval.uniformPartitionPt N (k + 1)
    have hle : tk ≤ tk1 := unitInterval.monotone_uniformPartitionPt N (Nat.le_succ k)
    cases i with
    | inl _ =>
      let Vset : Set |B| := Set.range fun v : (B : SSet.{u}) _⦋0⦌ ↦ SSet.toTopObjMk v default
      have hsub (r : I) : (γ'.subpath tk tk1) r ∈ Vset := by
        obtain ⟨v, hv⟩ := clampToTop_one_mem_vertices hdim
          (Set.mem_iInter.mp (Path.subpath_apply_mem hi ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ r))
        exact ⟨v, hv.symm⟩
      have : Finite Vset := Set.finite_range _
      have : DiscreteTopology Vset := Finite.instDiscreteTopology
      have hconst (r : I) : (γ'.subpath tk tk1) r = γ' tk := by
        let fV : I → Vset := fun s ↦ ⟨(γ'.subpath tk tk1) s, hsub s⟩
        have hc := isPreconnected_univ.constant
          ((γ'.subpath tk tk1).continuous.subtype_mk hsub).continuousOn
          (x := (0 : I)) trivial (y := r) trivial
        simpa [fV] using congrArg Subtype.val hc.symm
      have heq_tk1 : γ' tk1 = γ' tk := by simpa using hconst 1
      have hδ_tk1 : δ tk1 = δ tk := by
        change SSet.toTop.map B.ι (γ' tk1) = SSet.toTop.map B.ι (γ' tk)
        exact congrArg (SSet.toTop.map B.ι) heq_tk1
      have hδ_refl : δ.subpath tk tk1 = (Path.refl (δ tk)).cast rfl hδ_tk1 := by
        ext r; change SSet.toTop.map B.ι ((γ'.subpath tk tk1) r) = SSet.toTop.map B.ι (γ' tk)
        exact congrArg (SSet.toTop.map B.ι) (hconst r)
      have ha_eq : aMor (k + 1) = aMor k ≫ eqToHom (congrArg FundamentalGroupoid.mk hδ_tk1.symm) :=
        starAnchorMor_congr t hdim heq_tk1
      have hrefl : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.refl (δ tk))) =
          𝟙 _ := rfl
      have hstep_one : stepLoop k = 1 := by
        refine CategoryTheory.End.ext ?_; dsimp only [stepLoop]
        rw [hδ_refl, fromPath_cast_right, hrefl, Category.id_comp, ha_eq,
          CategoryTheory.Groupoid.inv_eq_inv, IsIso.inv_comp, inv_eqToHom_eq,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, IsIso.hom_inv_id]
        rfl
      rw [hstep_one]; exact Subgroup.one_mem _
    | inr e =>
      have hpos_r (r : I) : 0 < edgeTent e ((γ.subpath tk tk1) r) := by
        have hmem := Path.subpath_apply_mem hi ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ r
        change 1 / 4 < edgeTent e ((γ.subpath tk tk1) r) at hmem; linarith
      let rawU (r : I) : ℝ :=
        edgeTentWeight1 e ((γ.subpath tk tk1) r) / edgeTent e ((γ.subpath tk tk1) r)
      have hraw_cont : Continuous rawU :=
        ((continuous_edgeTentWeight1 hdim e).comp (γ.subpath tk tk1).continuous).div
          ((continuous_edgeTent hdim e).comp (γ.subpath tk tk1).continuous)
          (fun r ↦ (hpos_r r).ne')
      let uFun (r : I) : I := Set.projIcc 0 1 zero_le_one (rawU r)
      have hu_cont : Continuous uFun := continuous_projIcc.comp hraw_cont
      have hγ_edge (r : I) :
          (γ.subpath tk tk1) r = SSet.toTopObjMk e.1 (StdSimplex.homeomorphI.symm (uFun r)) := by
        have hp := hpos_r r
        rcases hnf : SSet.toTopNormalForm (B : SSet.{u}) ((γ.subpath tk tk1) r) with ⟨n, y, ⟨w, _⟩⟩
        have hz_eq : (γ.subpath tk tk1) r = SSet.toTopObjMk y.1 w := by
          rw [← (SSet.toTopNormalForm (B : SSet.{u})).symm_apply_apply ((γ.subpath tk tk1) r),
            hnf, SSet.toTopNormalForm_symm_apply]
        have hn := hdim n y
        match n with
        | 0 => rw [hz_eq, edgeTent, edgeBdryFun_toTopObjMk_zero] at hp; linarith
        | 1 =>
          rw [hz_eq, edgeTent, edgeBdryFun_toTopObjMk_one min_weights_homeomorphI_symm_zero
            min_weights_homeomorphI_symm_one] at hp
          by_cases hye : y = e
          · subst hye; simp only [↓reduceIte] at hp
            have hraw_eq : rawU r = w.weights 1 := by
              dsimp only [rawU, edgeTentWeight1, edgeTent]
              rw [hz_eq, edgeBdryFun_toTopObjMk_one
                  (by rw [min_weights_homeomorphI_symm_zero, zero_mul])
                  (by rw [min_weights_homeomorphI_symm_one, zero_mul]),
                edgeBdryFun_toTopObjMk_one min_weights_homeomorphI_symm_zero
                  min_weights_homeomorphI_symm_one]
              simp only [↓reduceIte]
              exact mul_div_cancel_left₀ _ hp.ne'
            have hw1_mem : w.weights 1 ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨w.weights_nonneg 1, by
                have ht := w.total_of_fintype; rw [Fin.sum_univ_two] at ht
                have h0 := w.weights_nonneg 0; linarith⟩
            have hu_eq : uFun r = StdSimplex.homeomorphI w :=
              Subtype.ext <| by
                dsimp [uFun]; rw [hraw_eq, Set.projIcc_of_mem zero_le_one hw1_mem,
                  StdSimplex.homeomorphI_apply_coe]
            rw [hz_eq, hu_eq, Homeomorph.symm_apply_apply]
          · simp only [hye, ↓reduceIte] at hp; linarith
        | n + 2 => omega
      let cFun (r : I) : I := clampUnit 1 (uFun r)
      have hc_cont : Continuous cFun := continuous_clampUnit.comp (continuous_const.prodMk hu_cont)
      have hγ'_edge (r : I) : (γ'.subpath tk tk1) r =
          SSet.toTopObjMk e.1 (StdSimplex.homeomorphI.symm (cFun r)) := by
        change clampToTop hdim ((γ.subpath tk tk1) r) 1 = _
        rw [hγ_edge r, clampToTop_toTopObjMk_one, Homeomorph.apply_symm_apply]
      let q₀ : I := cFun 0
      let q₁ : I := cFun 1
      have htk_eq : γ' tk = SSet.toTopObjMk e.1 (StdSimplex.homeomorphI.symm q₀) := by
        simpa [q₀] using hγ'_edge 0
      have htk1_eq : γ' tk1 = SSet.toTopObjMk e.1 (StdSimplex.homeomorphI.symm q₁) := by
        simpa [q₁] using hγ'_edge 1
      let cPath : Path q₀ q₁ := ⟨⟨cFun, hc_cont⟩, rfl, rfl⟩
      let subI : Path q₀ q₁ := (Path.id.subpath q₀ q₁).cast rfl rfl
      have hc_hom : cPath.Homotopic subI :=
        ⟨{ toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) * (cPath p.2 : ℝ) + (p.1 : ℝ) * (subI p.2 : ℝ),
             add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) (cPath p.2).2.1)
               (mul_nonneg p.1.2.1 (subI p.2).2.1),
             by nlinarith [p.1.2.1, p.1.2.2, (cPath p.2).2.2, (subI p.2).2.2]⟩
           continuous_toFun := by
             refine Continuous.subtype_mk ?_ _
             exact ((continuous_const.sub continuous_subtype_val.fst').mul
               (continuous_subtype_val.comp (cPath.continuous.comp continuous_snd))).add
               (continuous_subtype_val.fst'.mul
                 (continuous_subtype_val.comp (subI.continuous.comp continuous_snd)))
           map_zero_left := fun r ↦ Subtype.ext (by simp)
           map_one_left := fun r ↦ Subtype.ext (by simp)
           prop' := fun s _ hx ↦ by
             rcases hx with rfl | rfl
             · exact Subtype.ext (by dsimp; rw [cPath.source, subI.source]; ring)
             · exact Subtype.ext (by dsimp; rw [cPath.target, subI.target]; ring) }⟩
      have hp_hom := hc_hom.map
        ⟨nerveEdgePath (nerveEdgeHom e.1.1), (nerveEdgePath (nerveEdgeHom e.1.1)).continuous⟩
      have hδ_tk_def : SSet.toTop.map B.ι (γ' tk) = δ tk := rfl
      have hδ_tk1_def : SSet.toTop.map B.ι (γ' tk1) = δ tk1 := rfl
      have hδ_q₀ : δ tk = (nerveEdgePath (nerveEdgeHom e.1.1)) q₀ :=
        hδ_tk_def.symm.trans
          ((congrArg (SSet.toTop.map B.ι) htk_eq).trans (nerveEdgePath_apply_eq_map_ι e q₀).symm)
      have hδ_q₁ : δ tk1 = (nerveEdgePath (nerveEdgeHom e.1.1)) q₁ :=
        hδ_tk1_def.symm.trans
          ((congrArg (SSet.toTop.map B.ι) htk1_eq).trans (nerveEdgePath_apply_eq_map_ι e q₁).symm)
      have hδ_hom : FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk (δ.subpath tk tk1)) =
          eqToHom (congrArg FundamentalGroupoid.mk hδ_q₀) ≫
          FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk ((nerveEdgePath (nerveEdgeHom e.1.1)).subpath q₀ q₁)) ≫
          eqToHom (congrArg FundamentalGroupoid.mk hδ_q₁.symm) := by
        have h1 : cPath.map (nerveEdgePath (nerveEdgeHom e.1.1)).continuous =
            (δ.subpath tk tk1).cast hδ_q₀.symm hδ_q₁.symm := by
          ext r; rw [Path.map_coe, Path.cast_coe]
          exact (nerveEdgePath_apply_eq_map_ι e (cFun r)).trans
            (congrArg (SSet.toTop.map B.ι) (hγ'_edge r).symm)
        have h2 : subI.map (nerveEdgePath (nerveEdgeHom e.1.1)).continuous =
            (nerveEdgePath (nerveEdgeHom e.1.1)).subpath q₀ q₁ := by ext r; rfl
        have hq : Path.Homotopic.Quotient.mk
              (cPath.map (nerveEdgePath (nerveEdgeHom e.1.1)).continuous) =
            Path.Homotopic.Quotient.mk
              (subI.map (nerveEdgePath (nerveEdgeHom e.1.1)).continuous) :=
          _root_.Quotient.sound (s := Path.Homotopic.setoid _ _) hp_hom
        rw [h1, h2] at hq
        have hboth := fromPath_cast_both (δ.subpath tk tk1) hδ_q₀.symm hδ_q₁.symm
        rw [hq] at hboth
        rw [hboth]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      obtain ⟨g₀, hg₀, ha₀⟩ := starAnchorMor_edge_point t hdim e q₀
      obtain ⟨g₁, hg₁, ha₁⟩ := starAnchorMor_edge_point t hdim e q₁
      have haMor_k : (aMor k : FundamentalGroupoid.mk (nerveVertexPt x₀) ⟶
            FundamentalGroupoid.mk (δ tk)) =
          starAnchorMor t hdim (SSet.toTopObjMk e.1 (StdSimplex.homeomorphI.symm q₀)) ≫
            eqToHom (congrArg FundamentalGroupoid.mk
              ((congrArg (SSet.toTop.map B.ι) htk_eq.symm).trans hδ_tk_def)) := by
        dsimp only [aMor, pt₀, tk]
        rw [starAnchorMor_congr t hdim htk_eq]
        rfl
      have haMor_k1 : (aMor (k + 1) : FundamentalGroupoid.mk (nerveVertexPt x₀) ⟶
            FundamentalGroupoid.mk (δ tk1)) =
          starAnchorMor t hdim (SSet.toTopObjMk e.1 (StdSimplex.homeomorphI.symm q₁)) ≫
            eqToHom (congrArg FundamentalGroupoid.mk
              ((congrArg (SSet.toTop.map B.ι) htk1_eq.symm).trans hδ_tk1_def)) := by
        dsimp only [aMor, pt₀, tk1]
        rw [starAnchorMor_congr t hdim htk1_eq]
        rfl
      let sub0q₀ := FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk ((nerveEdgePath (nerveEdgeHom e.1.1)).subpath 0 q₀))
      have hstep_eq : stepLoop k = g₁⁻¹ * g₀ := by
        have hinv_g₁ : (g₁⁻¹).asHom = CategoryTheory.Groupoid.inv g₁.asHom := by
          have hm : (g₁⁻¹ * g₁).asHom = 𝟙 _ := by rw [inv_mul_cancel]; rfl
          rw [CategoryTheory.End.mul_asHom] at hm
          exact (IsIso.eq_inv_of_hom_inv_id hm).trans (CategoryTheory.Groupoid.inv_eq_inv _).symm
        refine CategoryTheory.End.ext ?_
        rw [CategoryTheory.End.mul_asHom, hinv_g₁]
        change (aMor k : FundamentalGroupoid.mk (nerveVertexPt x₀) ⟶
            FundamentalGroupoid.mk (δ tk)) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (δ.subpath tk tk1)) ≫
          CategoryTheory.Groupoid.inv
            (aMor (k + 1) : FundamentalGroupoid.mk (nerveVertexPt x₀) ⟶
              FundamentalGroupoid.mk (δ tk1)) = _
        rw [haMor_k, haMor_k1, ha₀, ha₁, fromPath_cast_left, fromPath_cast_left, hδ_hom]
        simp only [CategoryTheory.Groupoid.inv_eq_inv, IsIso.inv_comp, inv_eqToHom_eq,
          Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc sub0q₀,
          FundamentalGroupoid.mk_subpath_comp (nerveEdgePath (nerveEdgeHom e.1.1)) 0 q₀ q₁]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, IsIso.hom_inv_id_assoc]
      rw [hstep_eq]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hg₁) hg₀
  let seqStep (k : ℕ) := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
    (δ.subpath (unitInterval.uniformPartitionPt N k)
      (unitInterval.uniformPartitionPt N (k + 1))))
  have htele (m : ℕ) (hm : m ≤ N) :
      CategoryTheory.End.of (aMor 0 ≫ Functor.OfSequence.map seqStep 0 m (Nat.zero_le m) ≫
        CategoryTheory.Groupoid.inv (aMor m)) ∈ starEdgeSubgroup t := by
    induction m with
    | zero =>
      rw [Functor.OfSequence.map_id, Category.id_comp, CategoryTheory.Groupoid.comp_inv]
      exact Subgroup.one_mem _
    | succ m ih =>
      have hm_lt : m < N := hm
      have prev := ih hm_lt.le
      have cur := hstep_mem m hm_lt
      have hsplit : CategoryTheory.End.of (aMor 0 ≫
            Functor.OfSequence.map seqStep 0 (m + 1) (Nat.zero_le (m + 1)) ≫
            CategoryTheory.Groupoid.inv (aMor (m + 1))) =
          stepLoop m * CategoryTheory.End.of (aMor 0 ≫
            Functor.OfSequence.map seqStep 0 m (Nat.zero_le m) ≫
            CategoryTheory.Groupoid.inv (aMor m)) := by
        refine CategoryTheory.End.ext ?_
        rw [CategoryTheory.End.mul_asHom]; dsimp only [stepLoop]
        rw [Functor.OfSequence.map_comp seqStep 0 m (m + 1) (Nat.zero_le m) m.le_succ,
          Functor.OfSequence.map_le_succ]; dsimp only [seqStep]
        simp only [Category.assoc, CategoryTheory.Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]
      rw [hsplit]; exact Subgroup.mul_mem _ cur prev
  have hN_mem := htele N le_rfl
  have ha0 : aMor 0 = eqToHom (congrArg FundamentalGroupoid.mk (by
      rw [unitInterval.uniformPartitionPt_zero, δ.source])) := by
    have hγ'0 : γ' (unitInterval.uniformPartitionPt N 0) = SSet.toTopObjMk vB default := by
      rw [unitInterval.uniformPartitionPt_zero, γ'.source]
    have hcongr := starAnchorMor_congr t hdim hγ'0
    have hv0_eq : nerveObjOfZero vB.1 = x₀ := Equiv.apply_symm_apply nerveEquiv x₀
    dsimp only [aMor]
    rw [hcongr, starAnchorMor_vertex_of_eq t hdim _ hv0_eq, ht₀, nerveEdgePath_id]
    have hrefl : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.refl pt₀)) =
        𝟙 _ := rfl
    rw [hrefl, Category.id_comp, eqToHom_trans]; rfl
  have haN : CategoryTheory.Groupoid.inv (aMor N) = eqToHom (congrArg FundamentalGroupoid.mk (by
      rw [unitInterval.uniformPartitionPt_self (Nat.one_le_iff_ne_zero.mp hN), δ.target])) := by
    have hγ'N : γ' (unitInterval.uniformPartitionPt N N) = SSet.toTopObjMk vB default := by
      rw [unitInterval.uniformPartitionPt_self (Nat.one_le_iff_ne_zero.mp hN), γ'.target]
    have hcongr := starAnchorMor_congr t hdim hγ'N
    have hv0_eq : nerveObjOfZero vB.1 = x₀ := Equiv.apply_symm_apply nerveEquiv x₀
    have haN' : aMor N = eqToHom (congrArg FundamentalGroupoid.mk (by
        rw [unitInterval.uniformPartitionPt_self (Nat.one_le_iff_ne_zero.mp hN), δ.target])) := by
      dsimp only [aMor]
      rw [hcongr, starAnchorMor_vertex_of_eq t hdim _ hv0_eq, ht₀, nerveEdgePath_id]
      have hrefl : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.refl pt₀)) =
          𝟙 _ := rfl
      rw [hrefl, Category.id_comp, eqToHom_trans]; rfl
    rw [haN', groupoid_inv_eqToHom]
  dsimp only [seqStep] at hN_mem
  rw [ha0, haN, FundamentalGroupoid.ofSequence_map_mk_subpath_uniformPartitionPt_eq_mk δ hN]
    at hN_mem
  exact hN_mem

private lemma loop_in_finite_subcomplex_mem_starEdgeSubgroup {D : Type u} [SmallCategory D]
    {x₀ : D} (t : ∀ X : D, x₀ ⟶ X) (ht₀ : t x₀ = 𝟙 x₀) :
    ∀ (N : ℕ) (B : (nerve D).Subcomplex) [Finite (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n)],
      Nat.card (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n) = N →
      (hv₀ : nerveVertexSimplex x₀ ∈ B.obj (op ⦋0⦌)) →
      ∀ (γ : Path (SSet.toTopObjMk (X := B) ⟨nerveVertexSimplex x₀, hv₀⟩ default)
          (SSet.toTopObjMk (X := B) ⟨nerveVertexSimplex x₀, hv₀⟩ default))
        (hxB : SSet.toTop.map B.ι
          (SSet.toTopObjMk (X := B) ⟨nerveVertexSimplex x₀, hv₀⟩ default) =
            nerveVertexPt x₀),
      FundamentalGroup.mapOfEq (SSet.toTop.map B.ι).hom hxB
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∈ starEdgeSubgroup t := by
  intro N; induction N with
  | zero =>
    intro B _ hcard hv₀
    have : Nonempty (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n) :=
      ⟨⟨0, ⟨⟨_, hv₀⟩, by rw [SSet.nonDegenerate_zero]; trivial⟩⟩⟩
    have := Nat.card_pos (α := Σ n : ℕ, (B : SSet.{u}).nonDegenerate n); omega
  | succ k ih =>
    intro B _ hcard hv₀ γ hxB
    have : Nonempty (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n) :=
      ⟨⟨0, ⟨⟨_, hv₀⟩, by rw [SSet.nonDegenerate_zero]; trivial⟩⟩⟩
    rcases SSet.peelMaxCell (B : SSet.{u}) with ⟨d, P⟩
    match d with
    | 0 =>
      exact loop_mem_starEdgeSubgroup_of_dim_le_one t ht₀ B
        (fun n y ↦ (P.max_dim n y).trans (by omega)) hv₀ γ hxB
    | 1 =>
      exact loop_mem_starEdgeSubgroup_of_dim_le_one t ht₀ B (fun n y ↦ P.max_dim n y) hv₀ γ hxB
    | r + 2 =>
      let v₀ : (nerve D) _⦋0⦌ := nerveVertexSimplex x₀
      have hv₀_sub : (⟨v₀, hv₀⟩ : (B : SSet.{u}) _⦋0⦌) ∈ P.sub.obj (op ⦋0⦌) := by
        rw [P.mem_sub_iff]; intro f hf _
        have hle := @SimplexCategory.len_le_of_epi _ _ f hf; dsimp at hle; omega
      let a₀ : |P.sub| := SSet.toTopObjMk (X := P.sub) ⟨⟨v₀, hv₀⟩, hv₀_sub⟩ default
      have ha₀ : SSet.toTop.map P.sub.ι a₀ = SSet.toTopObjMk (X := B) ⟨v₀, hv₀⟩ default := by
        rw [SSet.toTop_map_toTopObjMk]; rfl
      let γ' : Path (SSet.toTop.map P.sub.ι a₀) (SSet.toTop.map P.sub.ι a₀) := γ.cast ha₀ ha₀
      obtain ⟨ε, hγε⟩ := P.exists_loop_in_sub a₀ γ'
      let B' : (nerve D).Subcomplex :=
        { obj := fun n ↦ {x | ∃ hx : x ∈ B.obj n, ⟨x, hx⟩ ∈ P.sub.obj n}
          map := fun f x ⟨hx, hxs⟩ ↦ ⟨B.map f hx, P.sub.map f hxs⟩ }
      let homP : (P.sub : SSet.{u}) ⟶ (B' : SSet.{u}) :=
        { app := fun _ ↦ TypeCat.ofHom fun y ↦ ⟨y.1.1, ⟨y.1.2, y.2⟩⟩
          naturality := fun _ _ _ ↦ rfl }
      have := P.finite_nonDegenerate_sub
      let eND : (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) ≃
          (Σ n : ℕ, (B' : SSet.{u}).nonDegenerate n) :=
        { toFun := fun c ↦ ⟨c.1, ⟨⟨c.2.1.1.1, ⟨c.2.1.1.2, c.2.1.2⟩⟩,
            (SSet.mem_nonDegenerate_subcomplex_iff B' _).2
              ((SSet.mem_nonDegenerate_subcomplex_iff B _).1
                ((SSet.mem_nonDegenerate_subcomplex_iff P.sub _).1 c.2.2))⟩⟩
          invFun := fun c ↦ ⟨c.1, ⟨⟨⟨c.2.1.1, c.2.1.2.1⟩, c.2.1.2.2⟩,
            (SSet.mem_nonDegenerate_subcomplex_iff P.sub _).2
              ((SSet.mem_nonDegenerate_subcomplex_iff B _).2
                ((SSet.mem_nonDegenerate_subcomplex_iff B' _).1 c.2.2))⟩⟩
          left_inv := fun ⟨_, ⟨⟨⟨_, _⟩, _⟩, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨⟨_, ⟨_, _⟩⟩, _⟩⟩ ↦ rfl }
      have hfin_B' : Finite (Σ n : ℕ, (B' : SSet.{u}).nonDegenerate n) := Finite.of_equiv _ eND
      have hcard_B' : Nat.card (Σ n : ℕ, (B' : SSet.{u}).nonDegenerate n) = k := by
        rw [← Nat.card_congr eND]; have := P.natCard_sub_add_one; omega
      have hv₀_B' : v₀ ∈ B'.obj (op ⦋0⦌) := ⟨hv₀, hv₀_sub⟩
      have hxB' : SSet.toTop.map B'.ι (SSet.toTopObjMk (X := B') ⟨v₀, hv₀_B'⟩ default) =
          nerveVertexPt x₀ := by rw [SSet.toTop_map_toTopObjMk]; rfl
      let ε' : Path (SSet.toTopObjMk (X := B') ⟨v₀, hv₀_B'⟩ default)
          (SSet.toTopObjMk (X := B') ⟨v₀, hv₀_B'⟩ default) :=
        (ε.map (SSet.toTop.map homP).hom.continuous).cast
          (by rw [SSet.toTop_map_toTopObjMk]; rfl) (by rw [SSet.toTop_map_toTopObjMk]; rfl)
      have heq_img :
          FundamentalGroup.mapOfEq (SSet.toTop.map B.ι).hom hxB
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
            FundamentalGroup.mapOfEq (SSet.toTop.map B'.ι).hom hxB'
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ε')) := by
        refine CategoryTheory.End.ext ?_
        rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
        change ((Path.Homotopic.Quotient.mk γ).map (SSet.toTop.map B.ι).hom).cast _ _ =
          ((Path.Homotopic.Quotient.mk ε').map (SSet.toTop.map B'.ι).hom).cast _ _
        have hba : SSet.toTop.map B.ι (SSet.toTop.map P.sub.ι a₀) = nerveVertexPt x₀ := ha₀ ▸ hxB
        have hq2 : Path.Homotopic.Quotient.mk (γ'.map (SSet.toTop.map B.ι).hom.continuous) =
            Path.Homotopic.Quotient.mk ((ε.map (SSet.toTop.map P.sub.ι).hom.continuous).map
              (SSet.toTop.map B.ι).hom.continuous) :=
          _root_.Quotient.sound (s := Path.Homotopic.setoid _ _)
            (hγε.map (SSet.toTop.map B.ι).hom)
        have hcast : Path.Homotopic.Quotient.mk
              ((γ'.map (SSet.toTop.map B.ι).hom.continuous).cast hba.symm hba.symm) =
            Path.Homotopic.Quotient.mk
              (((ε.map (SSet.toTop.map P.sub.ι).hom.continuous).map
                (SSet.toTop.map B.ι).hom.continuous).cast hba.symm hba.symm) := by
          rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast, hq2]
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
          ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        have hmap : SSet.toTop.map P.sub.ι ≫ SSet.toTop.map B.ι =
            SSet.toTop.map homP ≫ SSet.toTop.map B'.ι := by
          rw [← Functor.map_comp, ← Functor.map_comp]; rfl
        have h1 : (γ.map (SSet.toTop.map B.ι).hom.continuous).cast hxB.symm hxB.symm =
            (γ'.map (SSet.toTop.map B.ι).hom.continuous).cast hba.symm hba.symm := by ext r; rfl
        have h3 : ((ε.map (SSet.toTop.map P.sub.ι).hom.continuous).map
            (SSet.toTop.map B.ι).hom.continuous).cast hba.symm hba.symm =
            (ε'.map (SSet.toTop.map B'.ι).hom.continuous).cast hxB'.symm hxB'.symm := by
          ext r; exact ConcreteCategory.congr_hom hmap (ε r)
        rw [h1, ← h3]; exact hcast
      rw [heq_img]; exact @ih B' hfin_B' hcard_B' hv₀_B' ε' hxB'

/-- **Spanning-Star Generation of $\pi_1(|N(D)|, x_0)$**: for any small category `D` with base
object `x₀` and morphisms `t X : x₀ ⟶ X` satisfying `t x₀ = 𝟙 x₀`, the based loops
`starEdgeLoop t u` (`u : X ⟶ Y` in `D`) generate `FundamentalGroup |nerve D| (nerveVertexPt x₀)`. -/
theorem starEdgeSubgroup_eq_top {D : Type u} [SmallCategory D] {x₀ : D}
    (t : ∀ X : D, x₀ ⟶ X) (ht₀ : t x₀ = 𝟙 x₀) : starEdgeSubgroup t = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro g
  let pt₀ : |nerve D| := nerveVertexPt x₀
  obtain ⟨γ, rfl⟩ : ∃ γ : Path pt₀ pt₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    ⟨_root_.Quotient.out (FundamentalGroup.toPath g), FundamentalGroup.fromPath_mk_out g⟩
  obtain ⟨A, hA_fin, hA_sub⟩ :=
    SSet.exists_finite_subcomplex_of_isCompact (nerve D) (isCompact_range γ.continuous)
  have hv₀_mem : nerveVertexSimplex x₀ ∈ A.obj (op ⦋0⦌) := by
    have hx₀_mem : pt₀ ∈ Set.range (SSet.toTop.map A.ι) := hA_sub ⟨0, γ.source⟩
    rw [SSet.mem_range_toTop_subcomplex_iff] at hx₀_mem
    have hv : nerveVertexSimplex x₀ ∈ (nerve D).nonDegenerate 0 := by
      rw [SSet.nonDegenerate_zero]; trivial
    have hw : ∀ j : Fin 1, (default : StdSimplex ℝ (Fin 1)).weights j ≠ 0 := fun j ↦ by
      rw [StdSimplex.weights_apply_eq_one]; exact one_ne_zero
    have hnf : (nerve D).toTopNormalForm pt₀ =
        ⟨0, ⟨⟨nerveVertexSimplex x₀, hv⟩, ⟨default, hw⟩⟩⟩ :=
      SSet.toTopNormalForm_toTopObjMk_nonDegenerate (nerve D) ⟨_, hv⟩ default hw
    generalize (nerve D).toTopNormalForm pt₀ = nf at hnf hx₀_mem
    subst hnf; exact hx₀_mem
  let liftPair := SSet.liftIntoSubcomplex A γ γ.continuous (fun r ↦ hA_sub ⟨r, rfl⟩)
  let xA : |A| := SSet.toTopObjMk (X := A) ⟨nerveVertexSimplex x₀, hv₀_mem⟩ default
  have hxA : SSet.toTop.map A.ι xA = pt₀ := by rw [SSet.toTop_map_toTopObjMk]; rfl
  let γA : Path xA xA :=
    ⟨liftPair.1,
      SSet.toTop_map_ι_injective A ((liftPair.2 0).trans (γ.source.trans hxA.symm)),
      SSet.toTop_map_ι_injective A ((liftPair.2 1).trans (γ.target.trans hxA.symm))⟩
  have hmem := @loop_in_finite_subcomplex_mem_starEdgeSubgroup D _ x₀ t ht₀
    (Nat.card (Σ n : ℕ, (A : SSet.{u}).nonDegenerate n)) A hA_fin rfl hv₀_mem γA hxA
  have hmap_eq : FundamentalGroup.mapOfEq (SSet.toTop.map A.ι).hom hxA
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γA)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
    refine CategoryTheory.End.ext ?_; rw [FundamentalGroup.mapOfEq_apply]
    change ((Path.Homotopic.Quotient.mk γA).map (SSet.toTop.map A.ι).hom).cast _ _ = _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (by ext r; exact liftPair.2 r)
  rwa [hmap_eq] at hmem

end CategoryTheory.NerveSpanningStar
