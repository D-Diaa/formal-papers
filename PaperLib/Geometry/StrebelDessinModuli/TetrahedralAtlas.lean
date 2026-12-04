module

public import PaperLib.Geometry.StrebelDessinModuli.FourPoleModuli
public import PaperLib.Geometry.StrebelDessinModuli.GluedStrebel
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.CanonicalModels

import PaperLib.Geometry.StrebelDessinModuli.ComplexCompactness

/-!
# Tetrahedral Glued Ribbon Atlas and Chart-Compatibility Helpers

Provides the tetrahedral glued ribbon surface `tetraGluedRibbon x` (`x : openSimplex3`), uniform
chart domains `tetraChartDom x₀ δ₀` covering `GluedSurface (tetraGluedRibbon x₀)` and contained in
`chartDom (tetraGluedRibbon (x n))` along sequences `x n → x₀`, Montel extraction for finite lists
of chart domains, and overlap compatibility for normal-family limits on the tetrahedral atlas.
-/

@[expose] public noncomputable section

open Complex Filter IsManifold Metric OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

open GluedSurface

section TetraGluedRibbon

/-- Glued ribbon surface data on `tetrahedralRibbonGraph` with edge lengths
`openSimplex3Weight x`. -/
abbrev tetraGluedRibbon (x : openSimplex3) : GluedRibbon where
  G := tetrahedralRibbonGraph
  w := openSimplex3Weight x
  hconn := isConnected_tetrahedralRibbonGraph
  hw := isMetric_openSimplex3Weight x
  hdeg := fun v ↦ by
    have h3 : tetrahedralRibbonGraph.vertexDegree v = 3 :=
      tetrahedralRibbonGraph.isTrivalent_iff.mp isTrivalent_tetrahedralRibbonGraph v
    omega

/-- Underlying ribbon graph of `tetraGluedRibbon x`. -/
theorem tetraGluedRibbon_G (x : openSimplex3) :
    (tetraGluedRibbon x).G = tetrahedralRibbonGraph := rfl

/-- Edge-weight function of `tetraGluedRibbon x`. -/
theorem tetraGluedRibbon_w (x : openSimplex3) :
    (tetraGluedRibbon x).w = openSimplex3Weight x := rfl

/-- Every face of `tetraGluedRibbon x` has unit perimeter. -/
@[simp] theorem tetraGluedRibbon_facePerim (x : openSimplex3)
    (f : tetrahedralRibbonGraph.Face) :
    (tetraGluedRibbon x).facePerim f = 1 := by
  rw [GluedRibbon.facePerim_def]
  change tetrahedralRibbonGraph.facePerimeterLinearMap (openSimplex3Weight x) f = 1
  rw [openSimplex3Weight_def, facePerimeterLinearMap_tetrahedralWeight, x.2.2]

/-- Canonical edge dart of `tetraGluedRibbon` is independent of the simplex parameter. -/
theorem tetra_edgeCanonDart_eq (x y : openSimplex3) (ed : tetrahedralRibbonGraph.Edge) :
    (tetraGluedRibbon x).edgeCanonDart ed = (tetraGluedRibbon y).edgeCanonDart ed := rfl

/-- Cyclic vertex dart of `tetraGluedRibbon` is independent of the simplex parameter. -/
theorem tetra_vertDart_eq (x y : openSimplex3) (v : tetrahedralRibbonGraph.Vertex)
    (j : Fin (tetrahedralRibbonGraph.vertexDegree v)) :
    (tetraGluedRibbon x).vertDart v j = (tetraGluedRibbon y).vertDart v j := rfl

/-- A biholomorphism `e : GluedSurface D ≃ₘ OnePoint ℂ` pulling back `fourPoleQuadDiff w μ`
to `gluedStrebelDiff D` maps `GluedSurface.polesFinset D` bijectively onto `fourPoleSet w`. -/
theorem poles_iff_pullback_fourPole (D : GluedRibbon) {w μ : ℂ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (e : GluedSurface D ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he_pb : (fourPoleQuadDiff w μ).pullback e = gluedStrebelDiff D)
    (x : GluedSurface D) :
    e x ∈ fourPoleSet w ↔ x ∈ GluedSurface.polesFinset D := by
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have he_ev : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y := Filter.Eventually.of_forall he_md
  have hm : localMultiplicity e x = 1 :=
    (localMultiplicity_eq_one_iff he_ev).mpr ⟨Set.univ, Filter.univ_mem, e.injective.injOn⟩
  have hnc : ¬ EventuallyConst e (𝓝 x) :=
    (localMultiplicity_pos_iff he_ev).mp (by rw [hm]; exact Nat.one_pos)
  have hord_pb : ∀ (_ : (fourPoleQuadDiff w μ).MeromorphicAt (e x)),
      (gluedStrebelDiff D).order x = (fourPoleQuadDiff w μ).order (e x) := fun hm' ↦ by
    rw [← he_pb, QuadraticDifferential.order_pullback hm' he_ev hnc, hm]
    simp
  constructor
  · intro hp
    by_contra hnot
    have hmer : (fourPoleQuadDiff w μ).MeromorphicAt (e x) :=
      (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp).2.1
    have hord_ge : (0 : WithTop ℤ) ≤ (gluedStrebelDiff D).order x :=
      (GluedSurface.holomorphicAt_gluedStrebelDiff D hnot).order_nonneg
    rw [hord_pb hmer, (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp).2.2.1] at hord_ge
    exact absurd hord_ge (by decide)
  · intro hp
    rw [GluedSurface.mem_polesFinset_iff] at hp
    obtain ⟨f, rfl⟩ := hp
    by_contra hnot
    have hhol : (fourPoleQuadDiff w μ).HolomorphicAt (e (GluedSurface.polePoint D f)) :=
      holomorphicAt_fourPoleQuadDiff_of_notMem w μ hnot
    have hord_ge : (0 : WithTop ℤ) ≤ (gluedStrebelDiff D).order (GluedSurface.polePoint D f) := by
      rw [hord_pb hhol.meromorphicAt]
      exact hhol.order_nonneg
    rw [(GluedSurface.isStrebelRingPole_gluedStrebelDiff D f).2.2.1] at hord_ge
    exact absurd hord_ge (by decide)

end TetraGluedRibbon

section EmbedAndMontel

private theorem vertEmbed_eq_vertex_of_val_zero (D : GluedRibbon) {v : D.G.Vertex}
    {z : chartDom D (.vert v)} (hz0 : z.1 = 0) :
    vertEmbed D v z = GluedSurface.vertex v := by
  have hz : z = ⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩ := Subtype.ext hz0
  rw [hz]; exact vertEmbed_zero D v

private theorem vertEmbed_eq_ray_of_val (D : GluedRibbon) {v : D.G.Vertex}
    {z : chartDom D (.vert v)} (j : Fin (D.G.vertexDegree v)) {t : ℝ}
    (ht : 0 < t ∧ t < D.flatRad)
    (hzt : z.1 = sectorCoord (D.G.vertexDegree v) j (t : ℂ)) :
    vertEmbed D v z = dartEdgePoint D (D.vertDart v j)
      ⟨ht.1, lt_of_lt_of_le ht.2 (D.flatRad_le_w _)⟩ := by
  have hz_mem : sectorCoord (D.G.vertexDegree v) j (t : ℂ) ∈ chartDom D (.vert v) := hzt ▸ z.2
  have hz : z = ⟨sectorCoord (D.G.vertexDegree v) j (t : ℂ), hz_mem⟩ := Subtype.ext hzt
  rw [hz]; exact vertEmbed_ray D v j ht hz_mem

private theorem vertEmbed_eq_sector_of_val (D : GluedRibbon) {v : D.G.Vertex}
    {z : chartDom D (.vert v)} (j : Fin (D.G.vertexDegree v)) {ζ : ℂ}
    (hζ : ζ ∈ upperHalfDisk D.flatRad)
    (hzζ : z.1 = sectorCoord (D.G.vertexDegree v) j ζ) :
    vertEmbed D v z = GluedSurface.face (D.G.faceOf (D.vertDart v j))
      (D.faceCoord (D.vertDart v j) ζ) (D.norm_faceCoord_lt_one _ hζ.2) := by
  have hz_mem : sectorCoord (D.G.vertexDegree v) j ζ ∈ chartDom D (.vert v) := hzζ ▸ z.2
  have hz : z = ⟨sectorCoord (D.G.vertexDegree v) j ζ, hz_mem⟩ := Subtype.ext hzζ
  rw [hz]; exact vertEmbed_sector D v j hζ hz_mem

private theorem tetra_exists_vert_decomp (y : openSimplex3) (v : tetrahedralRibbonGraph.Vertex)
    {z : ℂ} (hz : z ∈ chartDom (tetraGluedRibbon y) (.vert v)) :
    z = 0 ∨
      (∃ (j : Fin (tetrahedralRibbonGraph.vertexDegree v)) (t : ℝ),
        (0 < t ∧ t < (tetraGluedRibbon y).flatRad) ∧
        z = sectorCoord (tetrahedralRibbonGraph.vertexDegree v) j (t : ℂ)) ∨
      (∃ (j : Fin (tetrahedralRibbonGraph.vertexDegree v)) (ζ : ℂ),
        ζ ∈ upperHalfDisk (tetraGluedRibbon y).flatRad ∧
        z = sectorCoord (tetrahedralRibbonGraph.vertexDegree v) j ζ) :=
  GluedSurface.exists_vert_decomp (tetraGluedRibbon y) v ⟨z, hz⟩

private theorem tetra_vertEmbed_eq_ray (y : openSimplex3) {v : tetrahedralRibbonGraph.Vertex}
    {z : ℂ} (hz : z ∈ chartDom (tetraGluedRibbon y) (.vert v))
    (j : Fin (tetrahedralRibbonGraph.vertexDegree v)) {t : ℝ}
    (ht : 0 < t ∧ t < (tetraGluedRibbon y).flatRad)
    (hzt : z = sectorCoord (tetrahedralRibbonGraph.vertexDegree v) j (t : ℂ)) :
    vertEmbed (tetraGluedRibbon y) v ⟨z, hz⟩ =
      dartEdgePoint (tetraGluedRibbon y) ((tetraGluedRibbon y).vertDart v j)
        ⟨ht.1, lt_of_lt_of_le ht.2 ((tetraGluedRibbon y).flatRad_le_w _)⟩ :=
  vertEmbed_eq_ray_of_val (tetraGluedRibbon y) (z := ⟨z, hz⟩) j ht hzt

private theorem tetra_vertEmbed_eq_sector (y : openSimplex3) {v : tetrahedralRibbonGraph.Vertex}
    {z : ℂ} (hz : z ∈ chartDom (tetraGluedRibbon y) (.vert v))
    (j : Fin (tetrahedralRibbonGraph.vertexDegree v)) {ζ : ℂ}
    (hζ : ζ ∈ upperHalfDisk (tetraGluedRibbon y).flatRad)
    (hzζ : z = sectorCoord (tetrahedralRibbonGraph.vertexDegree v) j ζ) :
    vertEmbed (tetraGluedRibbon y) v ⟨z, hz⟩ =
      GluedSurface.face (tetrahedralRibbonGraph.faceOf ((tetraGluedRibbon y).vertDart v j))
        ((tetraGluedRibbon y).faceCoord ((tetraGluedRibbon y).vertDart v j) ζ)
        ((tetraGluedRibbon y).norm_faceCoord_lt_one _ hζ.2) :=
  vertEmbed_eq_sector_of_val (tetraGluedRibbon y) (z := ⟨z, hz⟩) j hζ hzζ

private theorem dartEdgePoint_ne_face (D : GluedRibbon) (d : D.G.D) {t : ℝ}
    (ht : 0 < t ∧ t < D.w (D.G.edgeOf d)) (f : D.G.Face) (u : ℂ) (hu : ‖u‖ < 1) :
    dartEdgePoint D d ht ≠ GluedSurface.face f u hu := by
  by_cases hd : d = D.edgeCanonDart (D.G.edgeOf d)
  · rw [dartEdgePoint_of_eq D hd]; intro h; cases h
  · rw [dartEdgePoint_of_ne D hd]; intro h; cases h

private theorem edge_congr (D : GluedRibbon) {e₁ e₂ : D.G.Edge} {t₁ t₂ : ℝ}
    {ht₁ : 0 < t₁ ∧ t₁ < D.w e₁} {ht₂ : 0 < t₂ ∧ t₂ < D.w e₂}
    (he : e₁ = e₂) (ht : t₁ = t₂) :
    GluedSurface.edge e₁ t₁ ht₁ = GluedSurface.edge e₂ t₂ ht₂ := by
  subst he; subst ht; rfl

/-- Restricting a locally uniformly convergent sequence to a strictly increasing subsequence. -/
theorem tendstoLocallyUniformlyOn_comp_strictMono {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} {τ : ℕ → ℕ} (hF : TendstoLocallyUniformlyOn F g atTop U)
    (hτ : StrictMono τ) :
    TendstoLocallyUniformlyOn (fun n ↦ F (τ n)) g atTop U := by
  intro u hu x hx
  obtain ⟨t, ht, htu⟩ := hF u hu x hx
  exact ⟨t, ht, hτ.tendsto_atTop.eventually htu⟩

/-- Simultaneous Montel extraction for a finite list of uniformly bounded holomorphic sequences. -/
theorem exists_subseq_montel_list {ι : Type*}
    (L : List ι) (U : ι → Set ℂ) (f : ι → ℕ → ℂ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hU : ∀ i ∈ L, IsOpen (U i))
    (hf : ∀ i ∈ L, ∀ n, DifferentiableOn ℂ (f i n) (U i))
    (hbdd : ∀ i ∈ L, ∀ n, ∀ z ∈ U i, ‖f i n z‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (g : ι → ℂ → ℂ), StrictMono σ ∧
      (∀ i ∈ L, DifferentiableOn ℂ (g i) (U i)) ∧
      (∀ i ∈ L, TendstoLocallyUniformlyOn (fun n ↦ f i (σ n)) (g i) atTop (U i)) := by
  classical
  induction L with
  | nil => exact ⟨id, fun _ _ ↦ 0, strictMono_id, by simp, by simp⟩
  | cons a t ih =>
    obtain ⟨σ₁, g₁, hσ₁, hg₁_diff, hg₁_tend⟩ := ih
      (fun i hi ↦ hU i (List.mem_cons_of_mem a hi))
      (fun i hi n ↦ hf i (List.mem_cons_of_mem a hi) n)
      (fun i hi n z hz ↦ hbdd i (List.mem_cons_of_mem a hi) n z hz)
    obtain ⟨τ, ga, hτ, hga_diff, hga_tend⟩ := montel_tendstoLocallyUniformlyOn
      (hU a (List.mem_cons_self ..)) hM
      (fun n ↦ hf a (List.mem_cons_self ..) (σ₁ n))
      (fun n z hz ↦ hbdd a (List.mem_cons_self ..) (σ₁ n) z hz)
    refine ⟨σ₁ ∘ τ, fun i ↦ if i = a then ga else g₁ i, hσ₁.comp hτ, ?_, ?_⟩
    · intro i hi
      by_cases hia : i = a
      · subst hia; simp only [↓reduceIte]; exact hga_diff
      · simp only [hia, ↓reduceIte]
        exact hg₁_diff i ((List.mem_cons.mp hi).resolve_left hia)
    · intro i hi
      by_cases hia : i = a
      · subst hia; simp only [↓reduceIte]; exact hga_tend
      · simp only [hia, ↓reduceIte]
        exact tendstoLocallyUniformlyOn_comp_strictMono (F := fun n ↦ f i (σ₁ n))
          (hg₁_tend i ((List.mem_cons.mp hi).resolve_left hia)) hτ

/-- Evaluation of a locally uniformly convergent sequence along a convergent sequence of points. -/
theorem tendsto_apply_of_tendstoLocallyUniformlyOn {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} {z : ℕ → ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hF : TendstoLocallyUniformlyOn F g atTop U)
    (hg : ContinuousOn g U)
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ F n (z n)) atTop (𝓝 (g z₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hcl_sub : Metric.closedBall z₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have ht_unif : TendstoUniformlyOn F g atTop (Metric.closedBall z₀ (r / 2)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hF _ hcl_sub
      (isCompact_closedBall z₀ (r / 2))
  have h1 : ∀ᶠ n in atTop, z n ∈ Metric.closedBall z₀ (r / 2) :=
    hz.eventually (Metric.closedBall_mem_nhds z₀ (half_pos hr))
  have h2 : ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall z₀ (r / 2), dist (g u) (F n u) < ε / 2 :=
    Metric.tendstoUniformlyOn_iff.mp ht_unif (ε / 2) (half_pos hε)
  have h3 : ∀ᶠ n in atTop, dist (g (z n)) (g z₀) < ε / 2 :=
    ((hg.continuousAt (hU.mem_nhds hz₀)).tendsto.comp hz).eventually
      (Metric.ball_mem_nhds (g z₀) (half_pos hε))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hzt, hdu, hdg⟩
  have h1' : dist (F n (z n)) (g (z n)) < ε / 2 := by
    rw [dist_comm]; exact hdu (z n) hzt
  calc dist (F n (z n)) (g z₀)
      ≤ dist (F n (z n)) (g (z n)) + dist (g (z n)) (g z₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1' hdg
    _ = ε := add_halves ε

/-- Edge lengths of `tetraGluedRibbon (x n)` converge along `x n → x₀`. -/
theorem tendsto_tetra_w {x : ℕ → openSimplex3} {x₀ : openSimplex3}
    (hx : Tendsto (fun n ↦ (x n).1) atTop (𝓝 x₀.1)) (ed : tetrahedralRibbonGraph.Edge) :
    Tendsto (fun n ↦ (tetraGluedRibbon (x n)).w ed) atTop
      (𝓝 ((tetraGluedRibbon x₀).w ed)) := by
  obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective ed
  let d' : Fin 12 := d
  let c : Fin 3 := tetrahedralDartClass d'
  have hval : ∀ y : openSimplex3, (tetraGluedRibbon y).w (tetrahedralRibbonGraph.edgeOf d) =
      y.1 c := fun y ↦ by
    change openSimplex3Weight y (tetrahedralRibbonGraph.edgeOf d') = y.1 c
    rw [openSimplex3Weight_def, tetrahedralWeight_edgeOf]
    change (![y.1 0, y.1 1, y.1 2] : Fin 3 → ℝ) (tetrahedralDartClass d') =
      y.1 (tetrahedralDartClass d')
    generalize tetrahedralDartClass d' = c'
    fin_cases c' <;> rfl
  rw [hval x₀]
  exact ((continuous_apply c).continuousAt.tendsto.comp hx).congr fun n ↦ (hval (x n)).symm

/-- Face coordinates of `tetraGluedRibbon (x n)` converge jointly along `x n → x₀`, `ζ n → ζ₀`. -/
theorem tendsto_tetra_faceCoord {x : ℕ → openSimplex3} {x₀ : openSimplex3}
    (hx : Tendsto (fun n ↦ (x n).1) atTop (𝓝 x₀.1))
    (d : tetrahedralRibbonGraph.D) {ζ : ℕ → ℂ} {ζ₀ : ℂ}
    (hζ : Tendsto ζ atTop (𝓝 ζ₀)) :
    Tendsto (fun n ↦ (tetraGluedRibbon (x n)).faceCoord d (ζ n)) atTop
      (𝓝 ((tetraGluedRibbon x₀).faceCoord d ζ₀)) := by
  have hsum : ∀ (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ),
      (∀ j ∈ S, Tendsto (fun n ↦ f j n) atTop (𝓝 (g j))) →
      Tendsto (fun n ↦ ∑ j ∈ S, f j n) atTop (𝓝 (∑ j ∈ S, g j)) := by
    classical
    intro S f g hf
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hoff : Tendsto (fun n ↦ (tetraGluedRibbon (x n)).dartOffset d) atTop
      (𝓝 ((tetraGluedRibbon x₀).dartOffset d)) :=
    hsum _ _ _ fun j _ ↦ tendsto_tetra_w hx _
  have hphase_eq : ∀ y : openSimplex3, (tetraGluedRibbon y).dartPhase d =
      Complex.exp (Complex.I * ((2 * Real.pi * (tetraGluedRibbon y).dartOffset d : ℝ) : ℂ)) :=
    fun y ↦ by rw [GluedSurface.dartPhase_eq, tetraGluedRibbon_facePerim, div_one]
  have hphase : Tendsto (fun n ↦ (tetraGluedRibbon (x n)).dartPhase d) atTop
      (𝓝 ((tetraGluedRibbon x₀).dartPhase d)) := by
    simp_rw [hphase_eq]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hoff)))
  have hfc_eq : ∀ (y : openSimplex3) (u : ℂ), (tetraGluedRibbon y).faceCoord d u =
      (tetraGluedRibbon y).dartPhase d * Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * u) :=
    fun y u ↦ by rw [GluedSurface.faceCoord_eq, tetraGluedRibbon_facePerim, div_one]
  simp_rw [hfc_eq]
  exact hphase.mul (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hζ))

end EmbedAndMontel

section TetraChartDom

/-- Uniform shrunken chart domains covering `GluedSurface (tetraGluedRibbon x₀)` for a parameter
`δ₀ > 0`. -/
abbrev tetraChartDom (x₀ : openSimplex3) (δ₀ : ℝ) :
    GluedChartIdx tetrahedralRibbonGraph → Set ℂ
  | .face _ => Metric.ball (0 : ℂ) 1
  | .edge ed => {ζ : ℂ | δ₀ < ζ.re ∧ ζ.re < (tetraGluedRibbon x₀).w ed - δ₀ ∧ |ζ.im| < δ₀}
  | .vert _ => Metric.ball (0 : ℂ) ((3 * δ₀ / 2) ^ ((2 : ℝ) / 3))

/-- Every chart domain `tetraChartDom x₀ δ₀ idx` is open in `ℂ`. -/
theorem tetraChartDom_isOpen (x₀ : openSimplex3) (δ₀ : ℝ)
    (idx : GluedChartIdx tetrahedralRibbonGraph) : IsOpen (tetraChartDom x₀ δ₀ idx) := by
  cases idx with
  | face _ => exact Metric.isOpen_ball
  | edge _ =>
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  | vert _ => exact Metric.isOpen_ball

/-- `tetraChartDom x₀ δ₀ idx` is contained in `chartDom (tetraGluedRibbon x₀) idx`. -/
theorem tetraChartDom_subset_chartDom {x₀ : openSimplex3} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_flat : 2 * δ₀ ≤ (tetraGluedRibbon x₀).flatRad)
    (idx : GluedChartIdx tetrahedralRibbonGraph) :
    tetraChartDom x₀ δ₀ idx ⊆ (chartDom (tetraGluedRibbon x₀) idx : Set ℂ) := fun z hz ↦ by
  have htriv : ∀ v : tetrahedralRibbonGraph.Vertex, tetrahedralRibbonGraph.vertexDegree v = 3 :=
    tetrahedralRibbonGraph.isTrivalent_iff.mp isTrivalent_tetrahedralRibbonGraph
  cases idx with
  | face _ => exact hz
  | edge ed =>
    change 0 < z.re ∧ z.re < (tetraGluedRibbon x₀).w ed
    exact ⟨hδ₀_pos.trans hz.1, by linarith [hz.2.1]⟩
  | vert v =>
    change z ∈ Metric.ball (0 : ℂ) ((tetraGluedRibbon x₀).vertRad v)
    rw [GluedSurface.vertRad_eq, htriv v]
    exact Metric.ball_subset_ball
      (Real.rpow_le_rpow (by positivity) (by linarith [hδ₀_flat]) (by positivity)) hz

/-- `tetraChartDom x₀ δ₀ idx` is contained in `chartDom (tetraGluedRibbon y) idx` whenever `y`
satisfies the edge-length and flat-radius lower bounds. -/
theorem tetraChartDom_subset_chartDom_of_lt {x₀ y : openSimplex3} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀)
    (hw : ∀ ed : tetrahedralRibbonGraph.Edge,
      (tetraGluedRibbon x₀).w ed - δ₀ < (tetraGluedRibbon y).w ed)
    (hflat : 3 * δ₀ / 2 < (tetraGluedRibbon y).flatRad)
    (idx : GluedChartIdx tetrahedralRibbonGraph) :
    tetraChartDom x₀ δ₀ idx ⊆ (chartDom (tetraGluedRibbon y) idx : Set ℂ) := fun z hz ↦ by
  have htriv : ∀ v : tetrahedralRibbonGraph.Vertex, tetrahedralRibbonGraph.vertexDegree v = 3 :=
    tetrahedralRibbonGraph.isTrivalent_iff.mp isTrivalent_tetrahedralRibbonGraph
  cases idx with
  | face _ => exact hz
  | edge ed =>
    change 0 < z.re ∧ z.re < (tetraGluedRibbon y).w ed
    exact ⟨hδ₀_pos.trans hz.1, hz.2.1.trans (hw ed)⟩
  | vert v =>
    change z ∈ Metric.ball (0 : ℂ) ((tetraGluedRibbon y).vertRad v)
    rw [GluedSurface.vertRad_eq, htriv v]
    exact Metric.ball_subset_ball (Real.rpow_le_rpow (by positivity) hflat.le (by positivity)) hz

/-- Sector-coordinate norm bound on the shrunken vertex ball `tetraChartDom x₀ δ₀ (.vert v)`. -/
theorem norm_lt_of_mem_tetraChartDom_vert {x₀ : openSimplex3} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (v : tetrahedralRibbonGraph.Vertex)
    (j : Fin (tetrahedralRibbonGraph.vertexDegree v)) {z ζ : ℂ}
    (hz : z ∈ tetraChartDom x₀ δ₀ (.vert v)) (hslit : ζ ∈ Complex.slitPlane)
    (hzζ : z = sectorCoord (tetrahedralRibbonGraph.vertexDegree v) j ζ) :
    ‖ζ‖ < 3 * δ₀ / 2 := by
  have htriv : tetrahedralRibbonGraph.vertexDegree v = 3 :=
    tetrahedralRibbonGraph.isTrivalent_iff.mp isTrivalent_tetrahedralRibbonGraph v
  have hz_lt : ‖z‖ < (3 * δ₀ / 2) ^ ((2 : ℝ) / 3) := mem_ball_zero_iff.mp hz
  rw [hzζ, norm_sectorCoord_of_slitPlane j hslit, htriv] at hz_lt
  have hpow := Real.rpow_lt_rpow (by positivity) hz_lt (by positivity : (0 : ℝ) < 3 / 2)
  rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (by positivity)] at hpow
  norm_num at hpow
  exact hpow

/-- The images of `tetraChartDom x₀ δ₀ idx` under `(gluedChart (tetraGluedRibbon x₀) idx).symm`
cover `GluedSurface (tetraGluedRibbon x₀)`. -/
theorem tetraChartDom_cover {x₀ : openSimplex3} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_flat : 2 * δ₀ ≤ (tetraGluedRibbon x₀).flatRad)
    (p : GluedSurface (tetraGluedRibbon x₀)) :
    ∃ (idx : GluedChartIdx tetrahedralRibbonGraph) (z : ℂ),
      z ∈ tetraChartDom x₀ δ₀ idx ∧ (gluedChart (tetraGluedRibbon x₀) idx).symm z = p := by
  let D₀ := tetraGluedRibbon x₀
  have htriv : ∀ v : tetrahedralRibbonGraph.Vertex, tetrahedralRibbonGraph.vertexDegree v = 3 :=
    tetrahedralRibbonGraph.isTrivalent_iff.mp isTrivalent_tetrahedralRibbonGraph
  have hsub := tetraChartDom_subset_chartDom hδ₀_pos hδ₀_flat
  have hsec_mem : ∀ (v : tetrahedralRibbonGraph.Vertex)
      (j : Fin (tetrahedralRibbonGraph.vertexDegree v)) {s : ℝ},
      0 < s → s < 3 * δ₀ / 2 →
      sectorCoord (tetrahedralRibbonGraph.vertexDegree v) j (s : ℂ) ∈
        tetraChartDom x₀ δ₀ (.vert v) := by
    intro v j s hs0 hs_lt
    change _ ∈ Metric.ball (0 : ℂ) ((3 * δ₀ / 2) ^ ((2 : ℝ) / 3))
    rw [mem_ball_zero_iff, norm_sectorCoord_of_slitPlane j
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hs0))),
      Complex.norm_real, Real.norm_of_nonneg hs0.le, htriv v]
    exact Real.rpow_lt_rpow hs0.le hs_lt (by positivity)
  cases p with
  | face f z hz =>
    refine ⟨.face f, z, mem_ball_zero_iff.mpr hz, ?_⟩
    rw [GluedSurface.gluedChart_symm_apply D₀ (.face f) (mem_ball_zero_iff.mpr hz)]; rfl
  | vertex v =>
    have h0 : (0 : ℂ) ∈ tetraChartDom x₀ δ₀ (.vert v) :=
      Metric.mem_ball_self (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨.vert v, 0, h0, ?_⟩
    rw [GluedSurface.gluedChart_symm_apply D₀ (.vert v) (hsub (.vert v) h0)]
    exact GluedSurface.vertEmbed_zero D₀ v
  | edge ed t ht =>
    by_cases ht1 : t < 3 * δ₀ / 2
    · let d := D₀.edgeCanonDart ed
      obtain ⟨j, hj, _⟩ := D₀.existsUnique_vertDart d
      have hz_mem := hsec_mem (tetrahedralRibbonGraph.vertexOf d) j ht.1 ht1
      refine ⟨.vert _, _, hz_mem, ?_⟩
      rw [GluedSurface.gluedChart_symm_apply D₀ (.vert _) (hsub (.vert _) hz_mem),
        GluedSurface.gluedEmbed_vert,
        vertEmbed_eq_ray_of_val D₀ j ⟨ht.1, by linarith [hδ₀_flat]⟩ rfl,
        hj, GluedSurface.dartEdgePoint_of_eq D₀ (by rw [D₀.edgeOf_edgeCanonDart])]
      exact edge_congr D₀ (D₀.edgeOf_edgeCanonDart ed) rfl
    · by_cases ht2 : D₀.w ed - 3 * δ₀ / 2 < t
      · let d := tetrahedralRibbonGraph.edgeRev (D₀.edgeCanonDart ed)
        obtain ⟨j, hj, _⟩ := D₀.existsUnique_vertDart d
        have hz_mem := hsec_mem (tetrahedralRibbonGraph.vertexOf d) j (sub_pos.mpr ht.2)
          (by linarith)
        have hd_ed : tetrahedralRibbonGraph.edgeOf d = ed := by
          rw [tetrahedralRibbonGraph.edgeOf_edgeRev, D₀.edgeOf_edgeCanonDart]
        have hd_ne : d ≠ D₀.edgeCanonDart (tetrahedralRibbonGraph.edgeOf d) := by
          rw [hd_ed]; exact tetrahedralRibbonGraph.edgeRev_ne _
        refine ⟨.vert _, _, hz_mem, ?_⟩
        rw [GluedSurface.gluedChart_symm_apply D₀ (.vert _) (hsub (.vert _) hz_mem),
          GluedSurface.gluedEmbed_vert,
          vertEmbed_eq_ray_of_val D₀ j ⟨sub_pos.mpr ht.2, by linarith [hδ₀_flat]⟩ rfl,
          hj, GluedSurface.dartEdgePoint_of_ne D₀ hd_ne]
        exact edge_congr D₀ hd_ed (by rw [hd_ed]; ring)
      · have hz_mem : (t : ℂ) ∈ tetraChartDom x₀ δ₀ (.edge ed) :=
          ⟨by simpa using (by linarith : δ₀ < t),
            by simpa using (by linarith : t < D₀.w ed - δ₀), by simpa using hδ₀_pos⟩
        refine ⟨.edge ed, (t : ℂ), hz_mem, ?_⟩
        rw [GluedSurface.gluedChart_symm_apply D₀ (.edge ed) (hsub (.edge ed) hz_mem),
          GluedSurface.gluedEmbed_edge,
          GluedSurface.edgeEmbed_of_im_zero D₀ ed ⟨(t : ℂ), hsub (.edge ed) hz_mem⟩ rfl]
        rfl

/-- Every chart domain `tetraChartDom x₀ δ₀ idx` with `idx ≠ .face f` avoids the half-radius face
disk around pole `f` in `GluedSurface (tetraGluedRibbon y)`. -/
theorem tetraChartDom_disjoint_face_halfBall {x₀ y : openSimplex3} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_log : δ₀ ≤ Real.log 2 / (4 * Real.pi))
    (hsub : ∀ idx, tetraChartDom x₀ δ₀ idx ⊆ (chartDom (tetraGluedRibbon y) idx : Set ℂ))
    {f : tetrahedralRibbonGraph.Face} {idx : GluedChartIdx tetrahedralRibbonGraph}
    (hne : idx ≠ .face f) {z : ℂ} (hz : z ∈ tetraChartDom x₀ δ₀ idx) :
    (gluedChart (tetraGluedRibbon y) idx).symm z ∉
      (gluedChart (tetraGluedRibbon y) (.face f)).symm '' Metric.ball 0 (1 / 2) := by
  let Dy := tetraGluedRibbon y
  have hgt_half : ∀ (d : tetrahedralRibbonGraph.D) {ζ : ℂ},
      |ζ.im| < 3 * δ₀ / 2 → 1 / 2 < ‖Dy.faceCoord d ζ‖ := by
    intro d ζ hζ
    rw [GluedSurface.faceCoord_eq, GluedSurface.dartPhase_eq, tetraGluedRibbon_facePerim, div_one,
      norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp]
    have hre : (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ζ).re = -(2 * Real.pi * ζ.im) := by
      simp [Complex.mul_re]
    rw [hre]
    have hlt : 2 * Real.pi * ζ.im < Real.log 2 := by
      have him : ζ.im < 3 * δ₀ / 2 := (abs_lt.mp hζ).2
      have h1 : 2 * Real.pi * ζ.im < 3 * Real.pi * δ₀ := by nlinarith [Real.pi_pos]
      have h2 : 3 * Real.pi * δ₀ ≤ 3 * Real.pi * (Real.log 2 / (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hδ₀_log (by positivity)
      have h3 : 3 * Real.pi * (Real.log 2 / (4 * Real.pi)) = 3 / 4 * Real.log 2 := by
        field_simp [Real.pi_pos.ne']
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      _ < Real.exp (-(2 * Real.pi * ζ.im)) := Real.exp_lt_exp.mpr (by linarith)
  rintro ⟨u, hu, heq⟩
  have hu_dom : u ∈ chartDom Dy (.face f) := Metric.ball_subset_ball (by norm_num) hu
  rw [GluedSurface.gluedChart_symm_apply Dy idx (hsub idx hz),
    GluedSurface.gluedChart_symm_apply Dy (.face f) hu_dom,
    GluedSurface.gluedEmbed_face, GluedSurface.faceEmbed_apply] at heq
  cases idx with
  | face g => exact hne (congrArg GluedChartIdx.face (GluedSurface.face.inj heq).1.symm)
  | edge ed =>
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · rw [GluedSurface.gluedEmbed_edge,
        GluedSurface.edgeEmbed_of_im_neg Dy ed ⟨z, hsub (.edge ed) hz⟩ hneg] at heq
      have hu_eq := (GluedSurface.face.inj heq).2
      have him : |((Dy.w ed : ℂ) - z).im| < 3 * δ₀ / 2 := by
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
        linarith [hz.2.2, hδ₀_pos]
      have hgt := hgt_half (Dy.G.edgeRev (Dy.edgeCanonDart ed)) him
      rw [← hu_eq] at hgt
      linarith [mem_ball_zero_iff.mp hu]
    · rw [GluedSurface.gluedEmbed_edge,
        GluedSurface.edgeEmbed_of_im_zero Dy ed ⟨z, hsub (.edge ed) hz⟩ hzero] at heq
      cases heq
    · rw [GluedSurface.gluedEmbed_edge,
        GluedSurface.edgeEmbed_of_im_pos Dy ed ⟨z, hsub (.edge ed) hz⟩ hpos] at heq
      have hu_eq := (GluedSurface.face.inj heq).2
      have hgt := hgt_half (Dy.edgeCanonDart ed) (ζ := z) (by linarith [hz.2.2, hδ₀_pos])
      rw [← hu_eq] at hgt
      linarith [mem_ball_zero_iff.mp hu]
  | vert v =>
    rcases tetra_exists_vert_decomp y v (hsub (.vert v) hz) with
      hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ, hζ, hzζ⟩
    · rw [GluedSurface.gluedEmbed_vert, vertEmbed_eq_vertex_of_val_zero Dy hz0] at heq
      cases heq
    · rw [GluedSurface.gluedEmbed_vert, tetra_vertEmbed_eq_ray y (hsub (.vert v) hz) j ht hzt]
        at heq
      exact dartEdgePoint_ne_face Dy _ _ _ _ _ heq.symm
    · rw [GluedSurface.gluedEmbed_vert, tetra_vertEmbed_eq_sector y (hsub (.vert v) hz) j hζ hzζ]
        at heq
      have hu_eq := (GluedSurface.face.inj heq).2
      have hζ_norm := norm_lt_of_mem_tetraChartDom_vert hδ₀_pos v j hz
        (Complex.mem_slitPlane_iff.mpr (Or.inr hζ.2.ne')) hzζ
      have hgt := hgt_half (Dy.vertDart v j) ((Complex.abs_im_le_norm ζ).trans_lt hζ_norm)
      rw [← hu_eq] at hgt
      linarith [mem_ball_zero_iff.mp hu]

private theorem tetra_compat_edge_face {x'' : ℕ → openSimplex3} {x₀ : openSimplex3} {δ₀ : ℝ}
    (hx'' : Tendsto (fun n ↦ (x'' n).1) atTop (𝓝 x₀.1))
    (hδ₀_pos : 0 < δ₀) (hδ₀_flat : 2 * δ₀ ≤ (tetraGluedRibbon x₀).flatRad)
    (hsub_n : ∀ n idx,
      tetraChartDom x₀ δ₀ idx ⊆ (chartDom (tetraGluedRibbon (x'' n)) idx : Set ℂ))
    {Ψ : GluedChartIdx tetrahedralRibbonGraph → ℂ → OnePoint ℂ}
    (hoverlap : ∀ {idx₁ idx₂ : GluedChartIdx tetrahedralRibbonGraph}
      {z₁ z₂ : ℕ → ℂ} {a₁ a₂ : ℂ},
      a₁ ∈ tetraChartDom x₀ δ₀ idx₁ → a₂ ∈ tetraChartDom x₀ δ₀ idx₂ →
      Tendsto z₁ atTop (𝓝 a₁) → Tendsto z₂ atTop (𝓝 a₂) →
      (∀ᶠ n in atTop,
        (gluedChart (tetraGluedRibbon (x'' n)) idx₁).symm (z₁ n) =
          (gluedChart (tetraGluedRibbon (x'' n)) idx₂).symm (z₂ n)) →
      Ψ idx₁ a₁ = Ψ idx₂ a₂)
    (ed : tetrahedralRibbonGraph.Edge) (ζ : ℂ) (hζ : ζ ∈ tetraChartDom x₀ δ₀ (.edge ed))
    (f : tetrahedralRibbonGraph.Face) (u : ℂ) (hu : u ∈ tetraChartDom x₀ δ₀ (.face f))
    (heq : (gluedChart (tetraGluedRibbon x₀) (.edge ed)).symm ζ =
      (gluedChart (tetraGluedRibbon x₀) (.face f)).symm u) :
    Ψ (.edge ed) ζ = Ψ (.face f) u := by
  have hsub₀ := tetraChartDom_subset_chartDom hδ₀_pos hδ₀_flat
  rw [GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) (.edge ed) (hsub₀ (.edge ed) hζ),
    GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) (.face f) (hsub₀ (.face f) hu),
    GluedSurface.gluedEmbed_edge, GluedSurface.gluedEmbed_face,
    GluedSurface.faceEmbed_apply] at heq
  rcases lt_trichotomy ζ.im 0 with hneg | hzero | hpos
  · rw [GluedSurface.edgeEmbed_of_im_neg (tetraGluedRibbon x₀) ed
      ⟨ζ, hsub₀ (.edge ed) hζ⟩ hneg] at heq
    obtain ⟨rfl, rfl⟩ := GluedSurface.face.inj heq
    let d₁ := tetrahedralRibbonGraph.edgeRev ((tetraGluedRibbon x₀).edgeCanonDart ed)
    let f₁ := tetrahedralRibbonGraph.faceOf d₁
    have hsub_tend : Tendsto (fun n ↦ ((tetraGluedRibbon (x'' n)).w ed : ℂ) - ζ) atTop
        (𝓝 (((tetraGluedRibbon x₀).w ed : ℂ) - ζ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_tetra_w hx'' ed)).sub tendsto_const_nhds
    refine hoverlap hζ hu tendsto_const_nhds (tendsto_tetra_faceCoord hx'' d₁ hsub_tend)
      (Eventually.of_forall fun n ↦ ?_)
    have hdom : (tetraGluedRibbon (x'' n)).faceCoord d₁
        (((tetraGluedRibbon (x'' n)).w ed : ℂ) - ζ) ∈
        chartDom (tetraGluedRibbon (x'' n)) (.face f₁) :=
      mem_ball_zero_iff.mpr ((tetraGluedRibbon (x'' n)).norm_faceCoord_lt_one d₁ (by simp [hneg]))
    change (gluedChart (tetraGluedRibbon (x'' n)) (.edge ed)).symm ζ =
      (gluedChart (tetraGluedRibbon (x'' n)) (.face f₁)).symm
        ((tetraGluedRibbon (x'' n)).faceCoord d₁ (((tetraGluedRibbon (x'' n)).w ed : ℂ) - ζ))
    rw [GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n)) (.edge ed)
        (hsub_n n (.edge ed) hζ),
      GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n)) (.face f₁) hdom,
      GluedSurface.gluedEmbed_edge, GluedSurface.gluedEmbed_face, GluedSurface.faceEmbed_apply,
      GluedSurface.edgeEmbed_of_im_neg (tetraGluedRibbon (x'' n)) ed
        ⟨ζ, hsub_n n (.edge ed) hζ⟩ hneg,
      tetra_edgeCanonDart_eq (x'' n) x₀ ed]
  · rw [GluedSurface.edgeEmbed_of_im_zero (tetraGluedRibbon x₀) ed
      ⟨ζ, hsub₀ (.edge ed) hζ⟩ hzero] at heq
    cases heq
  · rw [GluedSurface.edgeEmbed_of_im_pos (tetraGluedRibbon x₀) ed
      ⟨ζ, hsub₀ (.edge ed) hζ⟩ hpos] at heq
    obtain ⟨rfl, rfl⟩ := GluedSurface.face.inj heq
    let d₁ := (tetraGluedRibbon x₀).edgeCanonDart ed
    let f₁ := tetrahedralRibbonGraph.faceOf d₁
    refine hoverlap hζ hu tendsto_const_nhds
      (tendsto_tetra_faceCoord hx'' d₁ tendsto_const_nhds) (Eventually.of_forall fun n ↦ ?_)
    have hdom : (tetraGluedRibbon (x'' n)).faceCoord d₁ ζ ∈
        chartDom (tetraGluedRibbon (x'' n)) (.face f₁) :=
      mem_ball_zero_iff.mpr ((tetraGluedRibbon (x'' n)).norm_faceCoord_lt_one d₁ hpos)
    change (gluedChart (tetraGluedRibbon (x'' n)) (.edge ed)).symm ζ =
      (gluedChart (tetraGluedRibbon (x'' n)) (.face f₁)).symm
        ((tetraGluedRibbon (x'' n)).faceCoord d₁ ζ)
    rw [GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n)) (.edge ed)
        (hsub_n n (.edge ed) hζ),
      GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n)) (.face f₁) hdom,
      GluedSurface.gluedEmbed_edge, GluedSurface.gluedEmbed_face, GluedSurface.faceEmbed_apply,
      GluedSurface.edgeEmbed_of_im_pos (tetraGluedRibbon (x'' n)) ed
        ⟨ζ, hsub_n n (.edge ed) hζ⟩ hpos,
      tetra_edgeCanonDart_eq (x'' n) x₀ ed]

private theorem tetra_compat_vert_face {x'' : ℕ → openSimplex3} {x₀ : openSimplex3} {δ₀ : ℝ}
    (hx'' : Tendsto (fun n ↦ (x'' n).1) atTop (𝓝 x₀.1))
    (hδ₀_pos : 0 < δ₀) (hδ₀_flat : 2 * δ₀ ≤ (tetraGluedRibbon x₀).flatRad)
    (hflat_n : ∀ n, 3 * δ₀ / 2 < (tetraGluedRibbon (x'' n)).flatRad)
    (hsub_n : ∀ n idx,
      tetraChartDom x₀ δ₀ idx ⊆ (chartDom (tetraGluedRibbon (x'' n)) idx : Set ℂ))
    {Ψ : GluedChartIdx tetrahedralRibbonGraph → ℂ → OnePoint ℂ}
    (hoverlap : ∀ {idx₁ idx₂ : GluedChartIdx tetrahedralRibbonGraph}
      {z₁ z₂ : ℕ → ℂ} {a₁ a₂ : ℂ},
      a₁ ∈ tetraChartDom x₀ δ₀ idx₁ → a₂ ∈ tetraChartDom x₀ δ₀ idx₂ →
      Tendsto z₁ atTop (𝓝 a₁) → Tendsto z₂ atTop (𝓝 a₂) →
      (∀ᶠ n in atTop,
        (gluedChart (tetraGluedRibbon (x'' n)) idx₁).symm (z₁ n) =
          (gluedChart (tetraGluedRibbon (x'' n)) idx₂).symm (z₂ n)) →
      Ψ idx₁ a₁ = Ψ idx₂ a₂)
    (v : tetrahedralRibbonGraph.Vertex) (z : ℂ) (hz : z ∈ tetraChartDom x₀ δ₀ (.vert v))
    (f : tetrahedralRibbonGraph.Face) (u : ℂ) (hu : u ∈ tetraChartDom x₀ δ₀ (.face f))
    (heq : (gluedChart (tetraGluedRibbon x₀) (.vert v)).symm z =
      (gluedChart (tetraGluedRibbon x₀) (.face f)).symm u) :
    Ψ (.vert v) z = Ψ (.face f) u := by
  have hsub₀ := tetraChartDom_subset_chartDom hδ₀_pos hδ₀_flat
  rw [GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) (.vert v) (hsub₀ (.vert v) hz),
    GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) (.face f) (hsub₀ (.face f) hu),
    GluedSurface.gluedEmbed_vert, GluedSurface.gluedEmbed_face,
    GluedSurface.faceEmbed_apply] at heq
  rcases tetra_exists_vert_decomp x₀ v (hsub₀ (.vert v) hz) with
    hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ, hζ, hzζ⟩
  · rw [vertEmbed_eq_vertex_of_val_zero (tetraGluedRibbon x₀) hz0] at heq; cases heq
  · rw [tetra_vertEmbed_eq_ray x₀ (hsub₀ (.vert v) hz) j ht hzt] at heq
    exact absurd heq (dartEdgePoint_ne_face (tetraGluedRibbon x₀) _ _ _ _ _)
  · rw [tetra_vertEmbed_eq_sector x₀ (hsub₀ (.vert v) hz) j hζ hzζ] at heq
    obtain ⟨rfl, rfl⟩ := GluedSurface.face.inj heq
    have hζ_lt := norm_lt_of_mem_tetraChartDom_vert hδ₀_pos v j hz
      (Complex.mem_slitPlane_iff.mpr (Or.inr hζ.2.ne')) hzζ
    let d₁ := (tetraGluedRibbon x₀).vertDart v j
    let f₁ := tetrahedralRibbonGraph.faceOf d₁
    refine hoverlap hz hu tendsto_const_nhds
      (tendsto_tetra_faceCoord hx'' d₁ tendsto_const_nhds) (Eventually.of_forall fun n ↦ ?_)
    have hζ_n : ζ ∈ upperHalfDisk (tetraGluedRibbon (x'' n)).flatRad :=
      ⟨hζ_lt.trans (hflat_n n), hζ.2⟩
    have hdom : (tetraGluedRibbon (x'' n)).faceCoord d₁ ζ ∈
        chartDom (tetraGluedRibbon (x'' n)) (.face f₁) :=
      mem_ball_zero_iff.mpr ((tetraGluedRibbon (x'' n)).norm_faceCoord_lt_one d₁ hζ.2)
    change (gluedChart (tetraGluedRibbon (x'' n)) (.vert v)).symm z =
      (gluedChart (tetraGluedRibbon (x'' n)) (.face f₁)).symm
        ((tetraGluedRibbon (x'' n)).faceCoord d₁ ζ)
    rw [GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n)) (.vert v)
        (hsub_n n (.vert v) hz),
      GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n)) (.face f₁) hdom,
      GluedSurface.gluedEmbed_vert, GluedSurface.gluedEmbed_face, GluedSurface.faceEmbed_apply,
      tetra_vertEmbed_eq_sector (x'' n) (hsub_n n (.vert v) hz) j hζ_n hzζ,
      tetra_vertDart_eq (x'' n) x₀ v j]

private theorem tetra_compat_edge_vert {x'' : ℕ → openSimplex3} {x₀ : openSimplex3} {δ₀ : ℝ}
    (hx'' : Tendsto (fun n ↦ (x'' n).1) atTop (𝓝 x₀.1))
    (hδ₀_pos : 0 < δ₀) (hδ₀_flat : 2 * δ₀ ≤ (tetraGluedRibbon x₀).flatRad)
    (hw_bd : ∀ n (ed : tetrahedralRibbonGraph.Edge),
      (tetraGluedRibbon x₀).w ed - δ₀ < (tetraGluedRibbon (x'' n)).w ed ∧
      6 * δ₀ < (tetraGluedRibbon (x'' n)).w ed)
    (hflat_n : ∀ n, 3 * δ₀ / 2 < (tetraGluedRibbon (x'' n)).flatRad)
    (hsub_n : ∀ n idx,
      tetraChartDom x₀ δ₀ idx ⊆ (chartDom (tetraGluedRibbon (x'' n)) idx : Set ℂ))
    {Ψ : GluedChartIdx tetrahedralRibbonGraph → ℂ → OnePoint ℂ}
    (hoverlap : ∀ {idx₁ idx₂ : GluedChartIdx tetrahedralRibbonGraph}
      {z₁ z₂ : ℕ → ℂ} {a₁ a₂ : ℂ},
      a₁ ∈ tetraChartDom x₀ δ₀ idx₁ → a₂ ∈ tetraChartDom x₀ δ₀ idx₂ →
      Tendsto z₁ atTop (𝓝 a₁) → Tendsto z₂ atTop (𝓝 a₂) →
      (∀ᶠ n in atTop,
        (gluedChart (tetraGluedRibbon (x'' n)) idx₁).symm (z₁ n) =
          (gluedChart (tetraGluedRibbon (x'' n)) idx₂).symm (z₂ n)) →
      Ψ idx₁ a₁ = Ψ idx₂ a₂)
    (ed : tetrahedralRibbonGraph.Edge) (z₁ : ℂ) (hz₁ : z₁ ∈ tetraChartDom x₀ δ₀ (.edge ed))
    (v : tetrahedralRibbonGraph.Vertex) (z₂ : ℂ) (hz₂ : z₂ ∈ tetraChartDom x₀ δ₀ (.vert v))
    (heq : (gluedChart (tetraGluedRibbon x₀) (.edge ed)).symm z₁ =
      (gluedChart (tetraGluedRibbon x₀) (.vert v)).symm z₂) :
    Ψ (.edge ed) z₁ = Ψ (.vert v) z₂ := by
  have hsub₀ := tetraChartDom_subset_chartDom hδ₀_pos hδ₀_flat
  have h1 := GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) (.edge ed)
    (hsub₀ (.edge ed) hz₁)
  have h2 := GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) (.vert v)
    (hsub₀ (.vert v) hz₂)
  rcases lt_trichotomy z₁.im 0 with hneg | hzero | hpos
  · let d' := tetrahedralRibbonGraph.edgeRev ((tetraGluedRibbon x₀).edgeCanonDart ed)
    let f := tetrahedralRibbonGraph.faceOf d'
    let u := (tetraGluedRibbon x₀).faceCoord d' (((tetraGluedRibbon x₀).w ed : ℂ) - z₁)
    have hu : u ∈ tetraChartDom x₀ δ₀ (.face f) :=
      mem_ball_zero_iff.mpr ((tetraGluedRibbon x₀).norm_faceCoord_lt_one d' (by simp [hneg]))
    have hfu : (gluedChart (tetraGluedRibbon x₀) (.edge ed)).symm z₁ =
        (gluedChart (tetraGluedRibbon x₀) (.face f)).symm u := by
      rw [h1, GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) (.face f) hu,
        GluedSurface.gluedEmbed_edge, GluedSurface.gluedEmbed_face, GluedSurface.faceEmbed_apply]
      exact GluedSurface.edgeEmbed_of_im_neg (tetraGluedRibbon x₀) ed
        ⟨z₁, hsub₀ (.edge ed) hz₁⟩ hneg
    exact (tetra_compat_edge_face hx'' hδ₀_pos hδ₀_flat hsub_n hoverlap ed z₁ hz₁ f u hu hfu).trans
      (tetra_compat_vert_face hx'' hδ₀_pos hδ₀_flat hflat_n hsub_n hoverlap
        v z₂ hz₂ f u hu (heq.symm.trans hfu)).symm
  · rw [h1, h2, GluedSurface.gluedEmbed_edge, GluedSurface.gluedEmbed_vert,
      GluedSurface.edgeEmbed_of_im_zero (tetraGluedRibbon x₀) ed
        ⟨z₁, hsub₀ (.edge ed) hz₁⟩ hzero] at heq
    rcases tetra_exists_vert_decomp x₀ v (hsub₀ (.vert v) hz₂) with
      hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ, hζ, hzζ⟩
    · rw [vertEmbed_eq_vertex_of_val_zero (tetraGluedRibbon x₀) hz0] at heq; cases heq
    · rw [tetra_vertEmbed_eq_ray x₀ (hsub₀ (.vert v) hz₂) j ht hzt] at heq
      have ht_lt : t < 3 * δ₀ / 2 := by
        have h := norm_lt_of_mem_tetraChartDom_vert hδ₀_pos v j hz₂
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht.1))) hzt
        simpa [Complex.norm_real, Real.norm_of_nonneg ht.1.le] using h
      let d := (tetraGluedRibbon x₀).vertDart v j
      have hz1_re : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simp [hzero])
      by_cases hd : d = (tetraGluedRibbon x₀).edgeCanonDart (tetrahedralRibbonGraph.edgeOf d)
      · rw [GluedSurface.dartEdgePoint_of_eq (tetraGluedRibbon x₀) hd] at heq
        obtain ⟨hed_eq, ht_eq⟩ := GluedSurface.edge.inj heq
        subst hed_eq
        have hz1_eq_t : z₁ = (t : ℂ) := by rw [hz1_re, ht_eq]
        refine hoverlap hz₁ hz₂ tendsto_const_nhds tendsto_const_nhds
          (Eventually.of_forall fun n ↦ ?_)
        have hd_n : (tetraGluedRibbon (x'' n)).vertDart v j =
            (tetraGluedRibbon (x'' n)).edgeCanonDart
              (tetrahedralRibbonGraph.edgeOf ((tetraGluedRibbon (x'' n)).vertDart v j)) := by
          rw [tetra_vertDart_eq (x'' n) x₀ v j, tetra_edgeCanonDart_eq (x'' n) x₀]; exact hd
        rw [GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n))
            (.edge (tetrahedralRibbonGraph.edgeOf d))
            (hsub_n n (.edge (tetrahedralRibbonGraph.edgeOf d)) hz₁),
          GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n)) (.vert v)
            (hsub_n n (.vert v) hz₂),
          GluedSurface.gluedEmbed_edge, GluedSurface.gluedEmbed_vert,
          GluedSurface.edgeEmbed_of_im_zero (tetraGluedRibbon (x'' n))
            (tetrahedralRibbonGraph.edgeOf d)
            ⟨z₁, hsub_n n (.edge (tetrahedralRibbonGraph.edgeOf d)) hz₁⟩ hzero,
          tetra_vertEmbed_eq_ray (x'' n) (hsub_n n (.vert v) hz₂) j
            ⟨ht.1, ht_lt.trans (hflat_n n)⟩ hzt,
          GluedSurface.dartEdgePoint_of_eq (tetraGluedRibbon (x'' n)) hd_n]
        exact edge_congr (tetraGluedRibbon (x'' n)) (congrArg tetrahedralRibbonGraph.edgeOf
          (tetra_vertDart_eq (x'' n) x₀ v j)).symm (by simp [hz1_eq_t])
      · rw [GluedSurface.dartEdgePoint_of_ne (tetraGluedRibbon x₀) hd] at heq
        obtain ⟨hed_eq, ht_eq⟩ := GluedSurface.edge.inj heq
        subst hed_eq
        have hz1_eq : z₁ = (((tetraGluedRibbon x₀).w (tetrahedralRibbonGraph.edgeOf d) - t : ℝ) :
            ℂ) := by rw [hz1_re, ht_eq]
        have hztend : Tendsto
            (fun n ↦ (((tetraGluedRibbon (x'' n)).w (tetrahedralRibbonGraph.edgeOf d) - t : ℝ) :
              ℂ)) atTop (𝓝 z₁) := by
          rw [hz1_eq]
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((tendsto_tetra_w hx'' _).sub tendsto_const_nhds)
        refine hoverlap hz₁ hz₂ hztend tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
        have hz_n_mem :
            (((tetraGluedRibbon (x'' n)).w (tetrahedralRibbonGraph.edgeOf d) - t : ℝ) : ℂ) ∈
              chartDom (tetraGluedRibbon (x'' n)) (.edge (tetrahedralRibbonGraph.edgeOf d)) := by
          change 0 < (tetraGluedRibbon (x'' n)).w _ - t ∧
            (tetraGluedRibbon (x'' n)).w _ - t < (tetraGluedRibbon (x'' n)).w _
          exact ⟨by linarith [(hw_bd n (tetrahedralRibbonGraph.edgeOf d)).2, ht_lt],
            by linarith [ht.1]⟩
        have hd_n : (tetraGluedRibbon (x'' n)).vertDart v j ≠
            (tetraGluedRibbon (x'' n)).edgeCanonDart
              (tetrahedralRibbonGraph.edgeOf ((tetraGluedRibbon (x'' n)).vertDart v j)) := by
          rw [tetra_vertDart_eq (x'' n) x₀ v j, tetra_edgeCanonDart_eq (x'' n) x₀]; exact hd
        rw [GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n))
            (.edge (tetrahedralRibbonGraph.edgeOf d)) hz_n_mem,
          GluedSurface.gluedChart_symm_apply (tetraGluedRibbon (x'' n)) (.vert v)
            (hsub_n n (.vert v) hz₂),
          GluedSurface.gluedEmbed_edge, GluedSurface.gluedEmbed_vert,
          GluedSurface.edgeEmbed_of_im_zero (tetraGluedRibbon (x'' n))
            (tetrahedralRibbonGraph.edgeOf d) ⟨_, hz_n_mem⟩ (Complex.ofReal_im _),
          tetra_vertEmbed_eq_ray (x'' n) (hsub_n n (.vert v) hz₂) j
            ⟨ht.1, ht_lt.trans (hflat_n n)⟩ hzt,
          GluedSurface.dartEdgePoint_of_ne (tetraGluedRibbon (x'' n)) hd_n]
        exact edge_congr (tetraGluedRibbon (x'' n)) (congrArg tetrahedralRibbonGraph.edgeOf
          (tetra_vertDart_eq (x'' n) x₀ v j)).symm
          (by rw [tetra_vertDart_eq (x'' n) x₀ v j]; rfl)
    · rw [tetra_vertEmbed_eq_sector x₀ (hsub₀ (.vert v) hz₂) j hζ hzζ] at heq; cases heq
  · let d := (tetraGluedRibbon x₀).edgeCanonDart ed
    let f := tetrahedralRibbonGraph.faceOf d
    let u := (tetraGluedRibbon x₀).faceCoord d z₁
    have hu : u ∈ tetraChartDom x₀ δ₀ (.face f) :=
      mem_ball_zero_iff.mpr ((tetraGluedRibbon x₀).norm_faceCoord_lt_one d hpos)
    have hfu : (gluedChart (tetraGluedRibbon x₀) (.edge ed)).symm z₁ =
        (gluedChart (tetraGluedRibbon x₀) (.face f)).symm u := by
      rw [h1, GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) (.face f) hu,
        GluedSurface.gluedEmbed_edge, GluedSurface.gluedEmbed_face, GluedSurface.faceEmbed_apply]
      exact GluedSurface.edgeEmbed_of_im_pos (tetraGluedRibbon x₀) ed
        ⟨z₁, hsub₀ (.edge ed) hz₁⟩ hpos
    exact (tetra_compat_edge_face hx'' hδ₀_pos hδ₀_flat hsub_n hoverlap ed z₁ hz₁ f u hu hfu).trans
      (tetra_compat_vert_face hx'' hδ₀_pos hδ₀_flat hflat_n hsub_n hoverlap
        v z₂ hz₂ f u hu (heq.symm.trans hfu)).symm

/-- Pairwise chart-overlap compatibility on `GluedSurface (tetraGluedRibbon x₀)` deduced from
asymptotic overlap compatibility along a convergent sequence `x'' n → x₀`. -/
theorem tetra_chart_compat {x'' : ℕ → openSimplex3} {x₀ : openSimplex3} {δ₀ : ℝ}
    (hx'' : Tendsto (fun n ↦ (x'' n).1) atTop (𝓝 x₀.1))
    (hδ₀_pos : 0 < δ₀) (hδ₀_flat : 2 * δ₀ ≤ (tetraGluedRibbon x₀).flatRad)
    (hw_bd : ∀ n (ed : tetrahedralRibbonGraph.Edge),
      (tetraGluedRibbon x₀).w ed - δ₀ < (tetraGluedRibbon (x'' n)).w ed ∧
      6 * δ₀ < (tetraGluedRibbon (x'' n)).w ed)
    (hflat_n : ∀ n, 3 * δ₀ / 2 < (tetraGluedRibbon (x'' n)).flatRad)
    {Ψ : GluedChartIdx tetrahedralRibbonGraph → ℂ → OnePoint ℂ}
    (hoverlap : ∀ {idx₁ idx₂ : GluedChartIdx tetrahedralRibbonGraph}
      {z₁ z₂ : ℕ → ℂ} {a₁ a₂ : ℂ},
      a₁ ∈ tetraChartDom x₀ δ₀ idx₁ → a₂ ∈ tetraChartDom x₀ δ₀ idx₂ →
      Tendsto z₁ atTop (𝓝 a₁) → Tendsto z₂ atTop (𝓝 a₂) →
      (∀ᶠ n in atTop,
        (gluedChart (tetraGluedRibbon (x'' n)) idx₁).symm (z₁ n) =
          (gluedChart (tetraGluedRibbon (x'' n)) idx₂).symm (z₂ n)) →
      Ψ idx₁ a₁ = Ψ idx₂ a₂) :
    ∀ (idx₁ idx₂ : GluedChartIdx tetrahedralRibbonGraph) (z₁ z₂ : ℂ),
      z₁ ∈ tetraChartDom x₀ δ₀ idx₁ → z₂ ∈ tetraChartDom x₀ δ₀ idx₂ →
      (gluedChart (tetraGluedRibbon x₀) idx₁).symm z₁ =
        (gluedChart (tetraGluedRibbon x₀) idx₂).symm z₂ →
      Ψ idx₁ z₁ = Ψ idx₂ z₂ := by
  have hsub₀ := tetraChartDom_subset_chartDom hδ₀_pos hδ₀_flat
  have hsub_n : ∀ n idx,
      tetraChartDom x₀ δ₀ idx ⊆ (chartDom (tetraGluedRibbon (x'' n)) idx : Set ℂ) :=
    fun n ↦ tetraChartDom_subset_chartDom_of_lt hδ₀_pos (fun ed ↦ (hw_bd n ed).1) (hflat_n n)
  intro idx₁ idx₂ z₁ z₂ hz₁ hz₂ heq
  have h1 := GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) idx₁ (hsub₀ idx₁ hz₁)
  have h2 := GluedSurface.gluedChart_symm_apply (tetraGluedRibbon x₀) idx₂ (hsub₀ idx₂ hz₂)
  cases idx₁ with
  | face f₁ =>
    cases idx₂ with
    | face f₂ =>
      rw [h1, h2, GluedSurface.gluedEmbed_face, GluedSurface.gluedEmbed_face,
        GluedSurface.faceEmbed_apply, GluedSurface.faceEmbed_apply] at heq
      obtain ⟨rfl, rfl⟩ := GluedSurface.face.inj heq; rfl
    | edge ed₂ =>
      exact (tetra_compat_edge_face hx'' hδ₀_pos hδ₀_flat hsub_n hoverlap
        ed₂ z₂ hz₂ f₁ z₁ hz₁ heq.symm).symm
    | vert v₂ =>
      exact (tetra_compat_vert_face hx'' hδ₀_pos hδ₀_flat hflat_n hsub_n hoverlap
        v₂ z₂ hz₂ f₁ z₁ hz₁ heq.symm).symm
  | edge ed₁ =>
    cases idx₂ with
    | face f₂ =>
      exact tetra_compat_edge_face hx'' hδ₀_pos hδ₀_flat hsub_n hoverlap ed₁ z₁ hz₁ f₂ z₂ hz₂ heq
    | edge ed₂ =>
      rw [h1, h2, GluedSurface.gluedEmbed_edge, GluedSurface.gluedEmbed_edge] at heq
      by_cases hed : ed₁ = ed₂
      · subst hed
        exact congrArg (Ψ _)
          (congrArg Subtype.val (GluedSurface.edgeEmbed_injective (tetraGluedRibbon x₀) ed₁ heq))
      · exact absurd ⟨⟨z₂, hsub₀ _ hz₂⟩, heq.symm⟩
          (Set.disjoint_left.mp (GluedSurface.disjoint_range_edgeEmbed (tetraGluedRibbon x₀) hed)
            ⟨⟨z₁, hsub₀ _ hz₁⟩, rfl⟩)
    | vert v₂ =>
      exact tetra_compat_edge_vert hx'' hδ₀_pos hδ₀_flat hw_bd hflat_n hsub_n hoverlap
        ed₁ z₁ hz₁ v₂ z₂ hz₂ heq
  | vert v₁ =>
    cases idx₂ with
    | face f₂ =>
      exact tetra_compat_vert_face hx'' hδ₀_pos hδ₀_flat hflat_n hsub_n hoverlap
        v₁ z₁ hz₁ f₂ z₂ hz₂ heq
    | edge ed₂ =>
      exact (tetra_compat_edge_vert hx'' hδ₀_pos hδ₀_flat hw_bd hflat_n hsub_n hoverlap
        ed₂ z₂ hz₂ v₁ z₁ hz₁ heq.symm).symm
    | vert v₂ =>
      rw [h1, h2, GluedSurface.gluedEmbed_vert, GluedSurface.gluedEmbed_vert] at heq
      by_cases hv : v₁ = v₂
      · subst hv
        exact congrArg (Ψ _)
          (congrArg Subtype.val (GluedSurface.vertEmbed_injective (tetraGluedRibbon x₀) v₁ heq))
      · exact absurd ⟨⟨z₂, hsub₀ _ hz₂⟩, heq.symm⟩
          (Set.disjoint_left.mp (GluedSurface.disjoint_range_vertEmbed (tetraGluedRibbon x₀) hv)
            ⟨⟨z₁, hsub₀ _ hz₁⟩, rfl⟩)

end TetraChartDom

end TauCeti.RiemannSurface
