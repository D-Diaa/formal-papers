module

public import PaperLib.Dynamics.Surface.GeometricOrigami.Basic

/-!
# Unit-Square Parametrization and Canonical Circle Projections of Origamis

Constructs the continuous unit-square parametrizations `O.squareMap hconn s : C(I × I,
O.Surface hconn)` of a connected finite combinatorial origami `O : Dynamics.Origami Sq`,
establishes their boundary gluing identities across `(σa, σb)`, face-center and corner
evaluations, surjectivity, quotient topology criterion, joint injectivity on interiors and
horizontal/vertical half-open bands, and the canonical horizontal and vertical circle projections
`O.horizCircleProj hconn` and `O.vertCircleProj hconn`.

## Main declarations

- `Dynamics.Origami.squareMap`, `Dynamics.Origami.squareMap_one_right`,
  `Dynamics.Origami.squareMap_top`, `Dynamics.Origami.squareMap_half_half`,
  `Dynamics.Origami.squareMap_zero_zero`, `Dynamics.Origami.squareMap_one_zero`,
  `Dynamics.Origami.squareMap_one_one`, `Dynamics.Origami.squareMap_zero_one`,
  `Dynamics.Origami.squareMap_surjective`, `Dynamics.Origami.isOpen_surface_iff_preimage_squareMap`,
  `Dynamics.Origami.squareMap_eq_of_mem_interior`, `Dynamics.Origami.squareMap_injOn_interior`,
  `Dynamics.Origami.squareMap_eq_of_mem_horizBand`,
  `Dynamics.Origami.squareMap_eq_of_mem_vertBand`: unit-square coordinate maps, quotient-topology
  characterization, and interior/band injectivity.
- `Dynamics.Origami.horizCircleProj`, `Dynamics.Origami.vertCircleProj`,
  `Dynamics.Origami.horizCircleProj_squareMap`, `Dynamics.Origami.vertCircleProj_squareMap`:
  canonical horizontal and vertical circle projections.
-/

public section

noncomputable section

open Complex Real Set Topology
open scoped unitInterval

namespace Dynamics
namespace Origami

/-! ### 1. Barycentric Triangle Coordinates and Origami Quotient Bridge -/

section SquareMapAndCircleProjs

private def origamiQuotMk {Sq : Type} [Fintype Sq] [DecidableEq Sq]
    (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (i : Fin 4)
    (z : TopologicalSpace.stdTriangle) : O.Surface hconn :=
  TauCeti.equilateralQuotMk (hconn := O.toRibbonGraph_isConnected hconn) (s, i) z

private lemma continuous_origamiQuotMk {Sq : Type} [Fintype Sq] [DecidableEq Sq]
    (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (i : Fin 4) :
    Continuous (origamiQuotMk O hconn s i) :=
  TauCeti.continuous_equilateralQuotMk (hconn := O.toRibbonGraph_isConnected hconn) (s, i)

private lemma origamiQuotMk_eq_iff {Sq : Type} [Fintype Sq] [DecidableEq Sq]
    (O : Origami Sq) (hconn : O.IsConnected) {s₁ s₂ : Sq} {i₁ i₂ : Fin 4}
    {z₁ z₂ : TopologicalSpace.stdTriangle} :
    origamiQuotMk O hconn s₁ i₁ z₁ = origamiQuotMk O hconn s₂ i₂ z₂ ↔
      TauCeti.baryEqv O.toRibbonGraph ((s₁, i₁), z₁) ((s₂, i₂), z₂) :=
  TauCeti.equilateralQuotMk_eq_iff

private lemma origamiQuotMk_surjective {Sq : Type} [Fintype Sq] [DecidableEq Sq]
    (O : Origami Sq) (hconn : O.IsConnected) (p : O.Surface hconn) :
    ∃ (s : Sq) (i : Fin 4) (z : TopologicalSpace.stdTriangle),
      origamiQuotMk O hconn s i z = p := by
  obtain ⟨⟨s, i⟩, z, hz⟩ :=
    TauCeti.equilateralQuotMk_surjective (hconn := O.toRibbonGraph_isConnected hconn) p
  exact ⟨s, i, z, hz⟩

private lemma origamiQuotMk_side0 {Sq : Type} [Fintype Sq] [DecidableEq Sq]
    (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (i : Fin 4) (t : I) :
    origamiQuotMk O hconn s i ⟨TopologicalSpace.regularPolyParam 3 0 t,
        TopologicalSpace.regularPolyParam_mem_regularPolygon 3 0 t⟩ =
      origamiQuotMk O hconn (O.toRibbonGraph.edgeRev (s, i)).1
        (O.toRibbonGraph.edgeRev (s, i)).2
        ⟨TopologicalSpace.regularPolyParam 3 0 (unitInterval.symm t),
          TopologicalSpace.regularPolyParam_mem_regularPolygon 3 0 _⟩ :=
  TauCeti.equilateralQuotMk_side0 (hconn := O.toRibbonGraph_isConnected hconn) (s, i) t

private lemma origamiQuotMk_side1 {Sq : Type} [Fintype Sq] [DecidableEq Sq]
    (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (i : Fin 4) (t : I) :
    origamiQuotMk O hconn s i ⟨TopologicalSpace.regularPolyParam 3 1 t,
        TopologicalSpace.regularPolyParam_mem_regularPolygon 3 1 t⟩ =
      origamiQuotMk O hconn (O.toRibbonGraph.facePerm (s, i)).1
        (O.toRibbonGraph.facePerm (s, i)).2
        ⟨TopologicalSpace.regularPolyParam 3 2 (unitInterval.symm t),
          TopologicalSpace.regularPolyParam_mem_regularPolygon 3 2 _⟩ :=
  TauCeti.equilateralQuotMk_side1 (hconn := O.toRibbonGraph_isConnected hconn) (s, i) t

private def stdTriOfBary (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : TopologicalSpace.stdTriangle :=
  ⟨a • TopologicalSpace.regularPolyVertex 3 0 + b • TopologicalSpace.regularPolyVertex 3 1 +
      c • TopologicalSpace.regularPolyVertex 3 2,
    (TopologicalSpace.mem_stdTriangle_iff _).mpr fun j ↦ by
      have h := TopologicalSpace.stdTriBary_comb 0 hsum
      rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at h
      fin_cases j
      · change 0 ≤ TopologicalSpace.stdTriBary 0 _; rw [h.1]; exact ha
      · change 0 ≤ TopologicalSpace.stdTriBary 1 _; rw [h.2.1]; exact hb
      · change 0 ≤ TopologicalSpace.stdTriBary 2 _; rw [h.2.2]; exact hc⟩

private lemma stdTriBary_stdTriOfBary (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    TopologicalSpace.stdTriBary 0 (stdTriOfBary a b c ha hb hc hsum).1 = a ∧
    TopologicalSpace.stdTriBary 1 (stdTriOfBary a b c ha hb hc hsum).1 = b ∧
    TopologicalSpace.stdTriBary 2 (stdTriOfBary a b c ha hb hc hsum).1 = c := by
  have h := TopologicalSpace.stdTriBary_comb 0 hsum
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at h
  exact h

private lemma stdTriOfBary_eq_of_bary {a b c : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} {hc : 0 ≤ c}
    {hsum : a + b + c = 1} {z : TopologicalSpace.stdTriangle}
    (h0 : a = TopologicalSpace.stdTriBary 0 z.1) (h1 : b = TopologicalSpace.stdTriBary 1 z.1)
    (h2 : c = TopologicalSpace.stdTriBary 2 z.1) : stdTriOfBary a b c ha hb hc hsum = z := by
  have hbary := stdTriBary_stdTriOfBary a b c ha hb hc hsum
  exact TauCeti.stdTriangle_ext_bary (hbary.1.trans h0) (hbary.2.1.trans h1) (hbary.2.2.trans h2)

private lemma stdTriOfBary_eq_regularPolyParam_side1 {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) (t : I)
    (ha0 : a = 0) (hb1 : b = 1 - (t : ℝ)) (hc2 : c = (t : ℝ)) :
    stdTriOfBary a b c ha hb hc hsum = ⟨TopologicalSpace.regularPolyParam 3 1 t,
      TopologicalSpace.regularPolyParam_mem_regularPolygon 3 1 t⟩ := by
  have hp := TopologicalSpace.stdTriBary_regularPolyParam_three 1 t
  rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at hp
  exact stdTriOfBary_eq_of_bary (ha0.trans hp.2.2.symm) (hb1.trans hp.1.symm)
    (hc2.trans hp.2.1.symm)

private lemma stdTriOfBary_eq_regularPolyParam_side2 {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) (t : I)
    (ha0 : a = 1 - (t : ℝ)) (hb1 : b = 0) (hc2 : c = (t : ℝ)) :
    stdTriOfBary a b c ha hb hc hsum = ⟨TopologicalSpace.regularPolyParam 3 2 (unitInterval.symm t),
      TopologicalSpace.regularPolyParam_mem_regularPolygon 3 2 _⟩ := by
  have hp := TopologicalSpace.stdTriBary_regularPolyParam_three 2 (unitInterval.symm t)
  rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    unitInterval.coe_symm_eq] at hp
  exact stdTriOfBary_eq_of_bary (ha0.trans (by linarith [hp.2.1]))
    (hb1.trans hp.2.2.symm) (hc2.trans (by linarith [hp.1]))

private lemma stdTriOfBary_eq_regularPolyParam_side0 {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) (t : I)
    (ha0 : a = 1 - (t : ℝ)) (hb1 : b = (t : ℝ)) (hc2 : c = 0) :
    stdTriOfBary a b c ha hb hc hsum = ⟨TopologicalSpace.regularPolyParam 3 0 t,
      TopologicalSpace.regularPolyParam_mem_regularPolygon 3 0 t⟩ := by
  have hp := TopologicalSpace.stdTriBary_regularPolyParam_three 0 t
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at hp
  exact stdTriOfBary_eq_of_bary (ha0.trans hp.1.symm) (hb1.trans hp.2.1.symm)
    (hc2.trans hp.2.2.symm)

private def dartHorizCoordFun {Sq : Type} (p : (Sq × Fin 4) × TopologicalSpace.stdTriangle) : ℝ :=
  match p.1.2 with
  | 0 => TopologicalSpace.stdTriBary 1 p.2.1 + TopologicalSpace.stdTriBary 2 p.2.1 / 2
  | 1 => 1 - TopologicalSpace.stdTriBary 2 p.2.1 / 2
  | 2 => TopologicalSpace.stdTriBary 0 p.2.1 + TopologicalSpace.stdTriBary 2 p.2.1 / 2
  | 3 => TopologicalSpace.stdTriBary 2 p.2.1 / 2

private def dartVertCoordFun {Sq : Type} (p : (Sq × Fin 4) × TopologicalSpace.stdTriangle) : ℝ :=
  match p.1.2 with
  | 0 => TopologicalSpace.stdTriBary 2 p.2.1 / 2
  | 1 => TopologicalSpace.stdTriBary 1 p.2.1 + TopologicalSpace.stdTriBary 2 p.2.1 / 2
  | 2 => 1 - TopologicalSpace.stdTriBary 2 p.2.1 / 2
  | 3 => TopologicalSpace.stdTriBary 0 p.2.1 + TopologicalSpace.stdTriBary 2 p.2.1 / 2

private lemma dartCoordFun_bounds {Sq : Type} (p : (Sq × Fin 4) × TopologicalSpace.stdTriangle) :
    (0 ≤ dartHorizCoordFun p ∧ dartHorizCoordFun p ≤ 1) ∧
    (0 ≤ dartVertCoordFun p ∧ dartVertCoordFun p ≤ 1) := by
  have hp := (TopologicalSpace.mem_stdTriangle_iff p.2.1).mp p.2.2
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  have hsum := TopologicalSpace.stdTriBary_sum p.2.1
  rcases p with ⟨⟨s, i⟩, z⟩
  fin_cases i <;> dsimp only [dartHorizCoordFun, dartVertCoordFun] <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma dartCoords_center {Sq : Type} {z : TopologicalSpace.stdTriangle}
    (hc : TopologicalSpace.stdTriBary 2 z.1 = 1) (s : Sq) (i : Fin 4) :
    dartHorizCoordFun ((s, i), z) = 1 / 2 ∧ dartVertCoordFun ((s, i), z) = 1 / 2 := by
  have hz := (TopologicalSpace.mem_stdTriangle_iff z.1).mp z.2
  have hs := TopologicalSpace.stdTriBary_sum z.1
  have ha : TopologicalSpace.stdTriBary 0 z.1 = 0 := by linarith [hz 0, hz 1]
  have hb : TopologicalSpace.stdTriBary 1 z.1 = 0 := by linarith [hz 0, hz 1]
  fin_cases i <;> simp [dartHorizCoordFun, dartVertCoordFun, ha, hb, hc] <;> norm_num

private lemma dartCoords_vertex_exp {Sq : Type} {z : TopologicalSpace.stdTriangle}
    (hc : TopologicalSpace.stdTriBary 2 z.1 = 0)
    (hab : TopologicalSpace.stdTriBary 0 z.1 = 1 ∨ TopologicalSpace.stdTriBary 1 z.1 = 1)
    (s : Sq) (i : Fin 4) :
    Circle.exp (2 * Real.pi * dartHorizCoordFun ((s, i), z)) = 1 ∧
    Circle.exp (2 * Real.pi * dartVertCoordFun ((s, i), z)) = 1 := by
  have hz := (TopologicalSpace.mem_stdTriangle_iff z.1).mp z.2
  have hs := TopologicalSpace.stdTriBary_sum z.1
  rcases hab with ha | hb
  · have hb0 : TopologicalSpace.stdTriBary 1 z.1 = 0 := by linarith [hz 1]
    fin_cases i <;>
      simp [dartHorizCoordFun, dartVertCoordFun, ha, hb0, hc, Circle.exp_two_pi]
  · have ha0 : TopologicalSpace.stdTriBary 0 z.1 = 0 := by linarith [hz 0]
    fin_cases i <;>
      simp [dartHorizCoordFun, dartVertCoordFun, ha0, hb, hc, Circle.exp_two_pi]

private lemma continuous_circleExp_dartCoord {D : Type}
    (f : D × TopologicalSpace.stdTriangle → ℝ)
    (hf : ∀ d : D, Continuous fun z : TopologicalSpace.stdTriangle ↦ f (d, z)) :
    let _ : TopologicalSpace (D × TopologicalSpace.stdTriangle) :=
      @instTopologicalSpaceProd D _ ⊥ inferInstance
    Continuous fun p ↦ Circle.exp (2 * Real.pi * f p) := by
  let _ : TopologicalSpace D := ⊥; have _ : DiscreteTopology D := ⟨rfl⟩
  refine Circle.exp.continuous.comp (continuous_const.mul (continuous_iff_continuousAt.mpr ?_))
  rintro ⟨d, z⟩
  have hc : ContinuousAt (fun p : D × TopologicalSpace.stdTriangle ↦ f (d, p.2)) (d, z) :=
    ((hf d).comp continuous_snd).continuousAt
  refine hc.congr ?_
  filter_upwards [(isOpen_discrete {d} |>.prod isOpen_univ).mem_nhds ⟨rfl, Set.mem_univ _⟩]
    with q hq
  exact congrArg (fun x ↦ f (x, q.2)) (hq.1 : q.1 = d).symm

private lemma circle_exp_two_pi_eq_of_abs_lt_one {x y : ℝ}
    (h1 : -1 < x - y) (h2 : x - y < 1)
    (h : Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y)) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h; have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm0 : m = 0 := by
    have hlo : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith : (-1 : ℝ) < m)
    have hhi : m < (1 : ℤ) := by exact_mod_cast (by nlinarith : (m : ℝ) < 1)
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm; exact mul_left_cancel₀ hpi.ne' hm

/-! ### 2. Unit-Square Parametrization `Origami.squareMap` -/

variable {Sq : Type} [Fintype Sq] [DecidableEq Sq]

private def squareMapBottom (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (u v : ℝ) (h1 : 0 ≤ 1 - u - v) (h2 : 0 ≤ u - v) (h3 : 0 ≤ 2 * v) : O.Surface hconn :=
  origamiQuotMk O hconn s 0 (stdTriOfBary (1 - u - v) (u - v) (2 * v) h1 h2 h3 (by ring))

private def squareMapRight (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (u v : ℝ) (h1 : 0 ≤ u - v) (h2 : 0 ≤ u + v - 1) (h3 : 0 ≤ 2 * (1 - u)) : O.Surface hconn :=
  origamiQuotMk O hconn s 1 (stdTriOfBary (u - v) (u + v - 1) (2 * (1 - u)) h1 h2 h3 (by ring))

private def squareMapTop (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (u v : ℝ) (h1 : 0 ≤ u + v - 1) (h2 : 0 ≤ v - u) (h3 : 0 ≤ 2 * (1 - v)) : O.Surface hconn :=
  origamiQuotMk O hconn s 2 (stdTriOfBary (u + v - 1) (v - u) (2 * (1 - v)) h1 h2 h3 (by ring))

private def squareMapLeft (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (u v : ℝ) (h1 : 0 ≤ v - u) (h2 : 0 ≤ 1 - u - v) (h3 : 0 ≤ 2 * u) : O.Surface hconn :=
  origamiQuotMk O hconn s 3 (stdTriOfBary (v - u) (1 - u - v) (2 * u) h1 h2 h3 (by ring))

private lemma squareMapBottom_eq_right (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {u v : ℝ} (hvu : v ≤ u) (hu1 : u ≤ 1) (hsum : u + v = 1)
    (h1 : 0 ≤ 1 - u - v) (h2 : 0 ≤ u - v) (h3 : 0 ≤ 2 * v)
    (k1 : 0 ≤ u - v) (k2 : 0 ≤ u + v - 1) (k3 : 0 ≤ 2 * (1 - u)) :
    squareMapBottom O hconn s u v h1 h2 h3 = squareMapRight O hconn s u v k1 k2 k3 := by
  let t : I := ⟨2 * (1 - u), by linarith, by linarith⟩
  dsimp only [squareMapBottom, squareMapRight]
  rw [stdTriOfBary_eq_regularPolyParam_side1 _ _ _ _ t (by linarith)
      (by dsimp [t]; linarith) (by dsimp [t]; linarith),
    stdTriOfBary_eq_regularPolyParam_side2 _ _ _ _ t (by dsimp [t]; linarith) (by linarith) rfl]
  have h := origamiQuotMk_side1 O hconn s 0 t
  rwa [facePerm_toRibbonGraph_apply] at h

private lemma squareMapRight_eq_top (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {u v : ℝ} (huv : u = v) (hsum : 1 ≤ u + v) (hu1 : u ≤ 1)
    (h1 : 0 ≤ u - v) (h2 : 0 ≤ u + v - 1) (h3 : 0 ≤ 2 * (1 - u))
    (k1 : 0 ≤ u + v - 1) (k2 : 0 ≤ v - u) (k3 : 0 ≤ 2 * (1 - v)) :
    squareMapRight O hconn s u v h1 h2 h3 = squareMapTop O hconn s u v k1 k2 k3 := by
  let t : I := ⟨2 * (1 - u), by linarith, by linarith⟩
  dsimp only [squareMapRight, squareMapTop]
  rw [stdTriOfBary_eq_regularPolyParam_side1 _ _ _ _ t (by linarith)
      (by dsimp [t]; linarith) rfl,
    stdTriOfBary_eq_regularPolyParam_side2 _ _ _ _ t (by dsimp [t]; linarith)
      (by linarith) (by dsimp [t]; linarith)]
  have h := origamiQuotMk_side1 O hconn s 1 t
  rwa [facePerm_toRibbonGraph_apply] at h

private lemma squareMapTop_eq_left (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {u v : ℝ} (huv : u ≤ v) (hu0 : 0 ≤ u) (hsum : u + v = 1)
    (h1 : 0 ≤ u + v - 1) (h2 : 0 ≤ v - u) (h3 : 0 ≤ 2 * (1 - v))
    (k1 : 0 ≤ v - u) (k2 : 0 ≤ 1 - u - v) (k3 : 0 ≤ 2 * u) :
    squareMapTop O hconn s u v h1 h2 h3 = squareMapLeft O hconn s u v k1 k2 k3 := by
  let t : I := ⟨2 * u, by linarith, by linarith⟩
  dsimp only [squareMapTop, squareMapLeft]
  rw [stdTriOfBary_eq_regularPolyParam_side1 _ _ _ _ t (by linarith)
      (by dsimp [t]; linarith) (by dsimp [t]; linarith),
    stdTriOfBary_eq_regularPolyParam_side2 _ _ _ _ t (by dsimp [t]; linarith) (by linarith) rfl]
  have h := origamiQuotMk_side1 O hconn s 2 t
  rwa [facePerm_toRibbonGraph_apply] at h

private lemma squareMapLeft_eq_bottom (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {u v : ℝ} (huv : u = v) (hsum : u + v ≤ 1) (hu0 : 0 ≤ u)
    (h1 : 0 ≤ v - u) (h2 : 0 ≤ 1 - u - v) (h3 : 0 ≤ 2 * u)
    (k1 : 0 ≤ 1 - u - v) (k2 : 0 ≤ u - v) (k3 : 0 ≤ 2 * v) :
    squareMapLeft O hconn s u v h1 h2 h3 = squareMapBottom O hconn s u v k1 k2 k3 := by
  let t : I := ⟨2 * u, by linarith, by linarith⟩
  dsimp only [squareMapLeft, squareMapBottom]
  rw [stdTriOfBary_eq_regularPolyParam_side1 _ _ _ _ t (by linarith)
      (by dsimp [t]; linarith) rfl,
    stdTriOfBary_eq_regularPolyParam_side2 _ _ _ _ t (by dsimp [t]; linarith)
      (by linarith) (by dsimp [t]; linarith)]
  have h := origamiQuotMk_side1 O hconn s 3 t
  rwa [facePerm_toRibbonGraph_apply] at h

private def squareMapFun (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (p : I × I) :
    O.Surface hconn :=
  let u : ℝ := p.1; let v : ℝ := p.2
  if hvu : v ≤ u then
    if hsum : u + v ≤ 1 then
      squareMapBottom O hconn s u v (by linarith) (by linarith) (by linarith [p.2.2.1])
    else
      squareMapRight O hconn s u v (by linarith) (by linarith) (by linarith [p.1.2.2])
  else
    if hsum : u + v ≤ 1 then
      squareMapLeft O hconn s u v (by linarith) (by linarith) (by linarith [p.1.2.1])
    else
      squareMapTop O hconn s u v (by linarith) (by linarith) (by linarith [p.2.2.2])

private lemma continuousOn_squareMap_piece {f1 f2 f3 : I × I → ℝ} {S : Set (I × I)}
    (hf1 : ContinuousOn f1 S) (hf2 : ContinuousOn f2 S) (hf3 : ContinuousOn f3 S)
    (h1 : ∀ p ∈ S, 0 ≤ f1 p) (h2 : ∀ p ∈ S, 0 ≤ f2 p) (h3 : ∀ p ∈ S, 0 ≤ f3 p)
    (hsum : ∀ p ∈ S, f1 p + f2 p + f3 p = 1) (O : Origami Sq) (hconn : O.IsConnected)
    (s : Sq) (i : Fin 4) (φ : I × I → O.Surface hconn)
    (hφ : ∀ p (hp : p ∈ S), φ p = origamiQuotMk O hconn s i
      (stdTriOfBary (f1 p) (f2 p) (f3 p) (h1 p hp) (h2 p hp) (h3 p hp) (hsum p hp))) :
    ContinuousOn φ S := by
  let g : S → TopologicalSpace.stdTriangle := fun p ↦
    stdTriOfBary (f1 p.1) (f2 p.1) (f3 p.1) (h1 p.1 p.2) (h2 p.1 p.2) (h3 p.1 p.2) (hsum p.1 p.2)
  have hg : Continuous g := Continuous.subtype_mk
    ((((continuousOn_iff_continuous_domRestrict.mp hf1).smul continuous_const).add
      ((continuousOn_iff_continuous_domRestrict.mp hf2).smul continuous_const)).add
      ((continuousOn_iff_continuous_domRestrict.mp hf3).smul continuous_const)) _
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((continuous_origamiQuotMk O hconn s i).comp hg).congr fun ⟨p, hp⟩ ↦ (hφ p hp).symm

private lemma continuous_squareMapFun (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Continuous (squareMapFun O hconn s) := by
  let S_le : Set (I × I) := {p | (p.2 : ℝ) ≤ p.1}
  let S_ge : Set (I × I) := {p | (p.1 : ℝ) ≤ p.2}
  let S_sle : Set (I × I) := {p | (p.1 : ℝ) + p.2 ≤ 1}
  let S_sge : Set (I × I) := {p | 1 ≤ (p.1 : ℝ) + p.2}
  have h_le : IsClosed S_le := isClosed_le (continuous_subtype_val.comp continuous_snd)
    (continuous_subtype_val.comp continuous_fst)
  have h_ge : IsClosed S_ge := isClosed_le (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)
  have h_sle : IsClosed S_sle := isClosed_le ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)) continuous_const
  have h_sge : IsClosed S_sge := isClosed_le continuous_const
    ((continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have hc1 : ContinuousOn (squareMapFun O hconn s) (S_le ∩ S_sle) :=
    continuousOn_squareMap_piece
      (f1 := fun p ↦ 1 - p.1 - p.2) (f2 := fun p ↦ p.1 - p.2) (f3 := fun p ↦ 2 * p.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun p hp ↦ by
        simp only [S_le, S_sle, mem_inter_iff, mem_ofPred_eq] at hp; linarith [hp.1, hp.2])
      (fun p hp ↦ by
        simp only [S_le, S_sle, mem_inter_iff, mem_ofPred_eq] at hp; linarith [hp.1, hp.2])
      (fun p _ ↦ by linarith [p.2.2.1]) (fun p _ ↦ by ring) O hconn s 0 _
      (fun ⟨u, v⟩ hp ↦ by
        simp only [S_le, S_sle, mem_inter_iff, mem_ofPred_eq] at hp
        have hvu : (v : ℝ) ≤ u := hp.1; have hsum : (u : ℝ) + v ≤ 1 := hp.2
        dsimp only [squareMapFun, squareMapBottom]; simp only [hvu, hsum, ↓reduceDIte])
  have hc2 : ContinuousOn (squareMapFun O hconn s) (S_le ∩ S_sge) :=
    continuousOn_squareMap_piece
      (f1 := fun p ↦ p.1 - p.2) (f2 := fun p ↦ p.1 + p.2 - 1) (f3 := fun p ↦ 2 * (1 - p.1))
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun p hp ↦ by
        simp only [S_le, S_sge, mem_inter_iff, mem_ofPred_eq] at hp; linarith [hp.1, hp.2])
      (fun p hp ↦ by
        simp only [S_le, S_sge, mem_inter_iff, mem_ofPred_eq] at hp; linarith [hp.1, hp.2])
      (fun p _ ↦ by linarith [p.1.2.2]) (fun p _ ↦ by ring) O hconn s 1 _
      (fun ⟨u, v⟩ hp ↦ by
        simp only [S_le, S_sge, mem_inter_iff, mem_ofPred_eq] at hp
        have hvu : (v : ℝ) ≤ u := hp.1; have hsum : 1 ≤ (u : ℝ) + v := hp.2
        dsimp only [squareMapFun]; simp only [hvu, ↓reduceDIte]
        by_cases hsum' : (u : ℝ) + v ≤ 1
        · simp only [hsum', ↓reduceDIte]
          exact squareMapBottom_eq_right O hconn s hvu u.2.2 (le_antisymm hsum' hsum) _ _ _ _ _ _
        · simp only [hsum', ↓reduceDIte, squareMapRight])
  have hc3 : ContinuousOn (squareMapFun O hconn s) (S_ge ∩ S_sge) :=
    continuousOn_squareMap_piece
      (f1 := fun p ↦ p.1 + p.2 - 1) (f2 := fun p ↦ p.2 - p.1) (f3 := fun p ↦ 2 * (1 - p.2))
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun p hp ↦ by
        simp only [S_ge, S_sge, mem_inter_iff, mem_ofPred_eq] at hp; linarith [hp.1, hp.2])
      (fun p hp ↦ by
        simp only [S_ge, S_sge, mem_inter_iff, mem_ofPred_eq] at hp; linarith [hp.1, hp.2])
      (fun p _ ↦ by linarith [p.2.2.2]) (fun p _ ↦ by ring) O hconn s 2 _
      (fun ⟨u, v⟩ hp ↦ by
        simp only [S_ge, S_sge, mem_inter_iff, mem_ofPred_eq] at hp
        have huv : (u : ℝ) ≤ v := hp.1; have hsum : 1 ≤ (u : ℝ) + v := hp.2
        dsimp only [squareMapFun]
        by_cases hvu : (v : ℝ) ≤ u
        · have huv_eq : (u : ℝ) = v := le_antisymm huv hvu
          by_cases hsum' : (u : ℝ) + v ≤ 1
          · simp only [hvu, hsum', ↓reduceDIte]
            calc squareMapBottom O hconn s u v (by linarith) (by linarith) (by linarith [v.2.1])
                = squareMapRight O hconn s u v (by linarith) (by linarith) (by linarith [u.2.2]) :=
                  squareMapBottom_eq_right O hconn s hvu u.2.2 (le_antisymm hsum' hsum) _ _ _ _ _ _
              _ = _ := squareMapRight_eq_top O hconn s huv_eq hsum u.2.2 _ _ _ _ _ _
          · simp only [hvu, hsum', ↓reduceDIte]
            exact squareMapRight_eq_top O hconn s huv_eq hsum u.2.2 _ _ _ _ _ _
        · by_cases hsum' : (u : ℝ) + v ≤ 1
          · simp only [hvu, hsum', ↓reduceDIte]
            exact (squareMapTop_eq_left O hconn s huv u.2.1
              (le_antisymm hsum' hsum) _ _ _ _ _ _).symm
          · simp only [hvu, hsum', ↓reduceDIte, squareMapTop])
  have hc4 : ContinuousOn (squareMapFun O hconn s) (S_ge ∩ S_sle) :=
    continuousOn_squareMap_piece
      (f1 := fun p ↦ p.2 - p.1) (f2 := fun p ↦ 1 - p.1 - p.2) (f3 := fun p ↦ 2 * p.1)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun p hp ↦ by
        simp only [S_ge, S_sle, mem_inter_iff, mem_ofPred_eq] at hp; linarith [hp.1, hp.2])
      (fun p hp ↦ by
        simp only [S_ge, S_sle, mem_inter_iff, mem_ofPred_eq] at hp; linarith [hp.1, hp.2])
      (fun p _ ↦ by linarith [p.1.2.1]) (fun p _ ↦ by ring) O hconn s 3 _
      (fun ⟨u, v⟩ hp ↦ by
        simp only [S_ge, S_sle, mem_inter_iff, mem_ofPred_eq] at hp
        have huv : (u : ℝ) ≤ v := hp.1; have hsum : (u : ℝ) + v ≤ 1 := hp.2
        dsimp only [squareMapFun]
        by_cases hvu : (v : ℝ) ≤ u
        · simp only [hvu, hsum, ↓reduceDIte]
          exact (squareMapLeft_eq_bottom O hconn s (le_antisymm huv hvu) hsum
            u.2.1 _ _ _ _ _ _).symm
        · simp only [hvu, hsum, ↓reduceDIte, squareMapLeft])
  have hcov_le : (S_le ∩ S_sle) ∪ (S_le ∩ S_sge) = S_le := by
    ext p; simp only [mem_union, mem_inter_iff, S_le, S_sle, S_sge, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_total ((p.1 : ℝ) + p.2) 1).imp (fun hs ↦ ⟨h, hs⟩) (fun hs ↦ ⟨h, hs⟩)⟩
  have hcov_ge : (S_ge ∩ S_sge) ∪ (S_ge ∩ S_sle) = S_ge := by
    ext p; simp only [mem_union, mem_inter_iff, S_ge, S_sle, S_sge, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_total 1 ((p.1 : ℝ) + p.2)).imp (fun hs ↦ ⟨h, hs⟩) (fun hs ↦ ⟨h, hs⟩)⟩
  have hcov_all : S_le ∪ S_ge = Set.univ := by
    ext p; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true, S_le, S_ge]; exact le_total _ _
  exact continuousOn_univ.mp (hcov_all ▸
    (hcov_le ▸ hc1.union_of_isClosed hc2 (h_le.inter h_sle) (h_le.inter h_sge)).union_of_isClosed
    (hcov_ge ▸ hc3.union_of_isClosed hc4 (h_ge.inter h_sge) (h_ge.inter h_sle)) h_le h_ge)

/-- Canonical continuous unit-square parametrization `I × I → O.Surface hconn` of square `s`. -/
def squareMap (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) : C(I × I, O.Surface hconn) :=
  ⟨squareMapFun O hconn s, continuous_squareMapFun O hconn s⟩

private lemma squareMap_of_bottom (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) {u v : I}
    (hvu : (v : ℝ) ≤ u) (hsum : (u : ℝ) + v ≤ 1) :
    O.squareMap hconn s (u, v) = origamiQuotMk O hconn s 0
      (stdTriOfBary (1 - (u : ℝ) - v) ((u : ℝ) - v) (2 * v)
        (by linarith) (by linarith) (by linarith [v.2.1]) (by ring)) := by
  change squareMapFun O hconn s (u, v) = _; simp only [squareMapFun, hvu, hsum, ↓reduceDIte]; rfl

private lemma squareMap_of_right (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) {u v : I}
    (hvu : (v : ℝ) ≤ u) (hsum : 1 ≤ (u : ℝ) + v) :
    O.squareMap hconn s (u, v) = origamiQuotMk O hconn s 1
      (stdTriOfBary ((u : ℝ) - v) ((u : ℝ) + v - 1) (2 * (1 - u))
        (by linarith) (by linarith) (by linarith [u.2.2]) (by ring)) := by
  change squareMapFun O hconn s (u, v) = _
  by_cases hsum' : (u : ℝ) + v ≤ 1
  · simp only [squareMapFun, hvu, hsum', ↓reduceDIte]
    exact squareMapBottom_eq_right O hconn s hvu u.2.2 (le_antisymm hsum' hsum) _ _ _ _ _ _
  · simp only [squareMapFun, hvu, hsum', ↓reduceDIte]; rfl

private lemma squareMap_of_top (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) {u v : I}
    (huv : (u : ℝ) ≤ v) (hsum : 1 ≤ (u : ℝ) + v) :
    O.squareMap hconn s (u, v) = origamiQuotMk O hconn s 2
      (stdTriOfBary ((u : ℝ) + v - 1) ((v : ℝ) - u) (2 * (1 - v))
        (by linarith) (by linarith) (by linarith [v.2.2]) (by ring)) := by
  change squareMapFun O hconn s (u, v) = _
  by_cases hvu : (v : ℝ) ≤ u
  · have huv_eq : (u : ℝ) = v := le_antisymm huv hvu
    by_cases hsum' : (u : ℝ) + v ≤ 1
    · simp only [squareMapFun, hvu, hsum', ↓reduceDIte]
      calc squareMapBottom O hconn s u v (by linarith) (by linarith) (by linarith [v.2.1])
          = squareMapRight O hconn s u v (by linarith) (by linarith) (by linarith [u.2.2]) :=
            squareMapBottom_eq_right O hconn s hvu u.2.2 (le_antisymm hsum' hsum) _ _ _ _ _ _
        _ = _ := squareMapRight_eq_top O hconn s huv_eq hsum u.2.2 _ _ _ _ _ _
    · simp only [squareMapFun, hvu, hsum', ↓reduceDIte]
      exact squareMapRight_eq_top O hconn s huv_eq hsum u.2.2 _ _ _ _ _ _
  · by_cases hsum' : (u : ℝ) + v ≤ 1
    · simp only [squareMapFun, hvu, hsum', ↓reduceDIte]
      exact (squareMapTop_eq_left O hconn s huv u.2.1 (le_antisymm hsum' hsum) _ _ _ _ _ _).symm
    · simp only [squareMapFun, hvu, hsum', ↓reduceDIte]; rfl

private lemma squareMap_of_left (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) {u v : I}
    (huv : (u : ℝ) ≤ v) (hsum : (u : ℝ) + v ≤ 1) :
    O.squareMap hconn s (u, v) = origamiQuotMk O hconn s 3
      (stdTriOfBary ((v : ℝ) - u) (1 - (u : ℝ) - v) (2 * u)
        (by linarith) (by linarith) (by linarith [u.2.1]) (by ring)) := by
  change squareMapFun O hconn s (u, v) = _
  by_cases hvu : (v : ℝ) ≤ u
  · simp only [squareMapFun, hvu, hsum, ↓reduceDIte]
    exact (squareMapLeft_eq_bottom O hconn s (le_antisymm huv hvu) hsum u.2.1 _ _ _ _ _ _).symm
  · simp only [squareMapFun, hvu, hsum, ↓reduceDIte]; rfl

/-- Right-edge gluing identity `squareMap s (1, v) = squareMap (O.σa s) (0, v)`. -/
@[simp, grind =]
lemma squareMap_one_right (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (v : I) :
    O.squareMap hconn s (1, v) = O.squareMap hconn (O.σa s) (0, v) := by
  rw [O.squareMap_of_right hconn s (by exact v.2.2) (by simp [v.2.1]),
    O.squareMap_of_left hconn (O.σa s) (by exact v.2.1) (by simp [v.2.2]),
    stdTriOfBary_eq_regularPolyParam_side0 _ _ _ _ v (by simp) (by simp) (by simp),
    stdTriOfBary_eq_regularPolyParam_side0 _ _ _ _ (unitInterval.symm v)
      (by simp [unitInterval.coe_symm_eq]) (by simp [unitInterval.coe_symm_eq]) (by simp)]
  have h := origamiQuotMk_side0 O hconn s 1 v
  rwa [edgeRev_toRibbonGraph_apply] at h

/-- Top-edge gluing identity `squareMap s (u, 1) = squareMap (O.σb s) (u, 0)`. -/
@[simp, grind =]
lemma squareMap_top (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (u : I) :
    O.squareMap hconn s (u, 1) = O.squareMap hconn (O.σb s) (u, 0) := by
  rw [O.squareMap_of_top hconn s (by exact u.2.2) (by simp [u.2.1]),
    O.squareMap_of_bottom hconn (O.σb s) (by exact u.2.1) (by simp [u.2.2]),
    stdTriOfBary_eq_regularPolyParam_side0 _ _ _ _ (unitInterval.symm u)
      (by simp [unitInterval.coe_symm_eq]) (by simp [unitInterval.coe_symm_eq]) (by simp),
    stdTriOfBary_eq_regularPolyParam_side0 _ _ _ _ u (by simp) (by simp) (by simp)]
  have h := origamiQuotMk_side0 O hconn s 2 (unitInterval.symm u)
  rwa [edgeRev_toRibbonGraph_apply, unitInterval.symm_symm] at h

/-- Evaluating `O.squareMap hconn s` at `(1/2, 1/2)` gives `O.surfaceFaceCenter hconn s`. -/
lemma squareMap_half_half (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    O.squareMap hconn s (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
      O.surfaceFaceCenter hconn s := by
  rw [O.squareMap_of_bottom hconn s le_rfl (by norm_num), surfaceFaceCenter_def,
    toRibbonGraphFaceEquiv_symm_apply]
  rw [TauCeti.faceCenter_faceOf]
  exact congrArg (origamiQuotMk O hconn s 0) (stdTriOfBary_eq_of_bary
    (by norm_num [TauCeti.stdTriBary_v2.1]) (by norm_num [TauCeti.stdTriBary_v2.2.1])
    (by norm_num [TauCeti.stdTriBary_v2.2.2]))

/-- Corner `(0, 0)` of square `s` maps to `O.surfaceVertexPoint (O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s)))`.
-/
@[simp]
lemma squareMap_zero_zero (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    O.squareMap hconn s (0, 0) = O.surfaceVertexPoint hconn (O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s))) := by
  rw [O.squareMap_of_bottom hconn s le_rfl (by norm_num), surfaceVertexPoint_def,
    ← toRibbonGraph_vertexOf_zero]
  rw [TauCeti.vertexPoint_vertexOf]
  exact congrArg (origamiQuotMk O hconn s 0) (stdTriOfBary_eq_of_bary
    (by norm_num [TauCeti.stdTriBary_v0.1]) (by norm_num [TauCeti.stdTriBary_v0.2.1])
    (by norm_num [TauCeti.stdTriBary_v0.2.2]))

/-- Corner `(1, 0)` of square `s` maps to `O.surfaceVertexPoint (O.vertexMk (O.σb⁻¹ s))`. -/
lemma squareMap_one_zero (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    O.squareMap hconn s (1, 0) = O.surfaceVertexPoint hconn (O.vertexMk (O.σb⁻¹ s)) := by
  have h := O.squareMap_zero_zero hconn (O.σa s)
  rw [← O.squareMap_one_right hconn s 0] at h
  change _ = O.surfaceVertexPoint hconn (O.vertexMk (O.σb⁻¹ ((O.σa⁻¹ * O.σa) s))) at h
  rw [inv_mul_cancel, Equiv.Perm.one_apply] at h; exact h

/-- Top-right corner `(1, 1)` of square `s` maps to `O.surfaceVertexPoint (O.vertexMk s)`. -/
lemma squareMap_one_one (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    O.squareMap hconn s (1, 1) = O.surfaceVertexPoint hconn (O.vertexMk s) := by
  rw [O.squareMap_of_top hconn s le_rfl (by norm_num), surfaceVertexPoint_def,
    toRibbonGraphVertexEquiv_symm_vertexMk]
  rw [TauCeti.vertexPoint_vertexOf]
  exact congrArg (origamiQuotMk O hconn s 2) (stdTriOfBary_eq_of_bary
    (by norm_num [TauCeti.stdTriBary_v0.1]) (by norm_num [TauCeti.stdTriBary_v0.2.1])
    (by norm_num [TauCeti.stdTriBary_v0.2.2]))

/-- Corner `(0, 1)` of square `s` maps to `O.surfaceVertexPoint (O.vertexMk (O.σa⁻¹ s))`. -/
lemma squareMap_zero_one (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    O.squareMap hconn s (0, 1) = O.surfaceVertexPoint hconn (O.vertexMk (O.σa⁻¹ s)) := by
  have h := O.squareMap_one_one hconn (O.σa⁻¹ s)
  rw [O.squareMap_one_right hconn (O.σa⁻¹ s) 1] at h
  change O.squareMap hconn ((O.σa * O.σa⁻¹) s) (0, 1) = _ at h
  rw [mul_inv_cancel, Equiv.Perm.one_apply] at h; exact h

private lemma squareMap_dartCoords (O : Origami Sq) (hconn : O.IsConnected)
    (s : Sq) (i : Fin 4) (z : TopologicalSpace.stdTriangle) :
    O.squareMap hconn s
      (⟨dartHorizCoordFun ((s, i), z), (dartCoordFun_bounds ((s, i), z)).1⟩,
       ⟨dartVertCoordFun ((s, i), z), (dartCoordFun_bounds ((s, i), z)).2⟩) =
      origamiQuotMk O hconn s i z := by
  have hz := (TopologicalSpace.mem_stdTriangle_iff z.1).mp z.2
  set a := TopologicalSpace.stdTriBary 0 z.1; set b := TopologicalSpace.stdTriBary 1 z.1
  set c := TopologicalSpace.stdTriBary 2 z.1
  have h0 : 0 ≤ a := hz 0; have h1 : 0 ≤ b := hz 1; have h2 : 0 ≤ c := hz 2
  have hsum : a + b + c = 1 := TopologicalSpace.stdTriBary_sum z.1
  fin_cases i
  · rw [O.squareMap_of_bottom hconn s (by change c / 2 ≤ b + c / 2; linarith)
      (by change b + c / 2 + c / 2 ≤ 1; linarith)]
    exact congrArg (origamiQuotMk O hconn s 0) (stdTriOfBary_eq_of_bary
      (by change 1 - (b + c / 2) - c / 2 = a; linarith)
      (by change b + c / 2 - c / 2 = b; linarith) (by change 2 * (c / 2) = c; ring))
  · rw [O.squareMap_of_right hconn s (by change b + c / 2 ≤ 1 - c / 2; linarith)
      (by change 1 ≤ 1 - c / 2 + (b + c / 2); linarith)]
    exact congrArg (origamiQuotMk O hconn s 1) (stdTriOfBary_eq_of_bary
      (by change 1 - c / 2 - (b + c / 2) = a; linarith)
      (by change 1 - c / 2 + (b + c / 2) - 1 = b; linarith)
      (by change 2 * (1 - (1 - c / 2)) = c; ring))
  · rw [O.squareMap_of_top hconn s (by change a + c / 2 ≤ 1 - c / 2; linarith)
      (by change 1 ≤ a + c / 2 + (1 - c / 2); linarith)]
    exact congrArg (origamiQuotMk O hconn s 2) (stdTriOfBary_eq_of_bary
      (by change a + c / 2 + (1 - c / 2) - 1 = a; linarith)
      (by change 1 - c / 2 - (a + c / 2) = b; linarith)
      (by change 2 * (1 - (1 - c / 2)) = c; ring))
  · rw [O.squareMap_of_left hconn s (by change c / 2 ≤ a + c / 2; linarith)
      (by change c / 2 + (a + c / 2) ≤ 1; linarith)]
    exact congrArg (origamiQuotMk O hconn s 3) (stdTriOfBary_eq_of_bary
      (by change a + c / 2 - c / 2 = a; linarith)
      (by change 1 - c / 2 - (a + c / 2) = b; linarith) (by change 2 * (c / 2) = c; ring))

/-- Every point of `O.Surface hconn` lies in the image of `O.squareMap hconn s` for some `s`. -/
lemma squareMap_surjective (O : Origami Sq) (hconn : O.IsConnected) (p : O.Surface hconn) :
    ∃ (s : Sq) (uv : I × I), O.squareMap hconn s uv = p := by
  obtain ⟨s, i, z, rfl⟩ := origamiQuotMk_surjective O hconn p
  exact ⟨s, _, squareMap_dartCoords O hconn s i z⟩

/-- Open-set criterion on `O.Surface hconn`: a subset `U` is open iff its preimage under every
`O.squareMap hconn s` is open in `I × I`. -/
lemma isOpen_surface_iff_preimage_squareMap (O : Origami Sq) (hconn : O.IsConnected)
    (U : Set (O.Surface hconn)) :
    IsOpen U ↔ ∀ s : Sq, IsOpen (O.squareMap hconn s ⁻¹' U) := by
  constructor
  · exact fun hU s ↦ hU.preimage (O.squareMap hconn s).continuous
  · intro hU
    let _ : TopologicalSpace Sq := ⊥; have _ : DiscreteTopology Sq := ⟨rfl⟩
    let Φ : Sq × (I × I) → O.Surface hconn := fun p ↦ O.squareMap hconn p.1 p.2
    have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun ⟨s, uv⟩ ↦ by
      have hc : ContinuousAt (fun p : Sq × (I × I) ↦ O.squareMap hconn s p.2) (s, uv) :=
        ((O.squareMap hconn s).continuous.comp continuous_snd).continuousAt
      refine hc.congr ?_
      filter_upwards [(isOpen_discrete {s} |>.prod isOpen_univ).mem_nhds ⟨rfl, Set.mem_univ _⟩]
        with q hq
      have hqs : q.1 = s := hq.1; rw [← hqs]
    have hΦ_surj : Function.Surjective Φ := fun p ↦ by
      obtain ⟨s, uv, rfl⟩ := O.squareMap_surjective hconn p; exact ⟨(s, uv), rfl⟩
    have hΦ_quot : Topology.IsQuotientMap Φ :=
      (hΦ_cont.isClosedMap).isQuotientMap hΦ_cont hΦ_surj
    rw [← hΦ_quot.isOpen_preimage, isOpen_iff_forall_mem_open]
    rintro ⟨s, uv⟩ huv
    refine ⟨{s} ×ˢ (O.squareMap hconn s ⁻¹' U), ?_, (isOpen_discrete {s}).prod (hU s), ⟨rfl, huv⟩⟩
    rintro ⟨s', uv'⟩ ⟨hs', huv'⟩
    obtain rfl : s' = s := hs'
    exact huv'

/-! ### 3. Circle Projections and Interior / Band Injectivity -/

private lemma circle_exp_two_pi_dartCoords_eq {O : Origami Sq} {hconn : O.IsConnected}
    {s₁ s₂ : Sq} {i₁ i₂ : Fin 4} {z₁ z₂ : TopologicalSpace.stdTriangle}
    (hxy : origamiQuotMk O hconn s₁ i₁ z₁ = origamiQuotMk O hconn s₂ i₂ z₂) :
    Circle.exp (2 * Real.pi * dartHorizCoordFun ((s₁, i₁), z₁)) =
      Circle.exp (2 * Real.pi * dartHorizCoordFun ((s₂, i₂), z₂)) ∧
    Circle.exp (2 * Real.pi * dartVertCoordFun ((s₁, i₁), z₁)) =
      Circle.exp (2 * Real.pi * dartVertCoordFun ((s₂, i₂), z₂)) := by
  have hxy' := (origamiQuotMk_eq_iff O hconn).mp hxy
  have hs₁ := TopologicalSpace.stdTriBary_sum z₁.1
  have hs₂ := TopologicalSpace.stdTriBary_sum z₂.1
  rcases hxy' with ⟨hc1, hc2, _⟩ | ⟨hc1, hc2, hv⟩ | ⟨hc1, hc2, _, _, he⟩ |
      ⟨_, _, hceq, hs⟩ | ⟨_, _, _, heq⟩
  · have h1 := dartCoords_center hc1 s₁ i₁; have h2 := dartCoords_center hc2 s₂ i₂
    rw [h1.1, h2.1, h1.2, h2.2]; exact ⟨rfl, rfl⟩
  · have hv' : (TopologicalSpace.stdTriBary 0 z₁.1 = 1 ∨ TopologicalSpace.stdTriBary 1 z₁.1 = 1) ∧
        (TopologicalSpace.stdTriBary 0 z₂.1 = 1 ∨ TopologicalSpace.stdTriBary 1 z₂.1 = 1) := by
      rcases hv with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact ⟨Or.inl h1, Or.inl h2⟩
      · exact ⟨Or.inl h1, Or.inr h2⟩
      · exact ⟨Or.inr h1, Or.inl h2⟩
      · exact ⟨Or.inr h1, Or.inr h2⟩
    have a1 := dartCoords_vertex_exp hc1 hv'.1 s₁ i₁
    have a2 := dartCoords_vertex_exp hc2 hv'.2 s₂ i₂
    exact ⟨a1.1.trans a2.1.symm, a1.2.trans a2.2.symm⟩
  · rcases he with ⟨hd, hz⟩ | ⟨hd, ha, hb⟩
    · have hs' : s₁ = s₂ := congrArg Prod.fst hd; have hi' : i₁ = i₂ := congrArg Prod.snd hd
      have hz' : z₁ = z₂ := hz; subst hs'; subst hi'; subst hz'; exact ⟨rfl, rfl⟩
    · have hi₂ : i₂ = (O.toRibbonGraph.edgeRev (s₁, i₁)).2 := congrArg Prod.snd hd
      subst hi₂; rw [edgeRev_toRibbonGraph_apply]
      have hc1' : TopologicalSpace.stdTriBary 2 z₁.1 = 0 := hc1
      have hc2' : TopologicalSpace.stdTriBary 2 z₂.1 = 0 := hc2
      have ha' : TopologicalSpace.stdTriBary 0 z₂.1 = TopologicalSpace.stdTriBary 1 z₁.1 := ha
      have hb' : TopologicalSpace.stdTriBary 1 z₂.1 = TopologicalSpace.stdTriBary 0 z₁.1 := hb
      have h01 : TopologicalSpace.stdTriBary 0 z₁.1 + TopologicalSpace.stdTriBary 1 z₁.1 = 1 := by
        linarith
      fin_cases i₁
      · refine ⟨congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartHorizCoordFun]; linarith), ?_⟩
        simp [dartVertCoordFun, hc1', hc2', Circle.exp_two_pi]
      · refine ⟨?_, congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartVertCoordFun]; linarith)⟩
        simp [dartHorizCoordFun, hc1', hc2', Circle.exp_two_pi]
      · refine ⟨congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartHorizCoordFun]; linarith), ?_⟩
        simp [dartVertCoordFun, hc1', hc2', Circle.exp_two_pi]
      · refine ⟨?_, congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartVertCoordFun]; linarith)⟩
        simp [dartHorizCoordFun, hc1', hc2', Circle.exp_two_pi]
  · rcases hs with ⟨ha1, ha2, hd⟩ | ⟨hb1, hb2, hd⟩ | ⟨ha1, hb2, hd⟩ | ⟨hb1, ha2, hd⟩
    · obtain rfl : i₁ = i₂ := congrArg Prod.snd hd
      have ha1' : TopologicalSpace.stdTriBary 0 z₁.1 = 0 := ha1
      have ha2' : TopologicalSpace.stdTriBary 0 z₂.1 = 0 := ha2
      have hceq' : TopologicalSpace.stdTriBary 2 z₂.1 = TopologicalSpace.stdTriBary 2 z₁.1 := hceq
      fin_cases i₁ <;>
        exact ⟨congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartHorizCoordFun]; linarith),
          congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartVertCoordFun]; linarith)⟩
    · obtain rfl : i₁ = i₂ := congrArg Prod.snd hd
      have hb1' : TopologicalSpace.stdTriBary 1 z₁.1 = 0 := hb1
      have hb2' : TopologicalSpace.stdTriBary 1 z₂.1 = 0 := hb2
      have hceq' : TopologicalSpace.stdTriBary 2 z₂.1 = TopologicalSpace.stdTriBary 2 z₁.1 := hceq
      fin_cases i₁ <;>
        exact ⟨congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartHorizCoordFun]; linarith),
          congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartVertCoordFun]; linarith)⟩
    · rw [facePerm_toRibbonGraph_apply] at hd
      have hi₂ : i₂ = i₁ + 1 := congrArg Prod.snd hd
      have ha1' : TopologicalSpace.stdTriBary 0 z₁.1 = 0 := ha1
      have hb2' : TopologicalSpace.stdTriBary 1 z₂.1 = 0 := hb2
      have hceq' : TopologicalSpace.stdTriBary 2 z₂.1 = TopologicalSpace.stdTriBary 2 z₁.1 := hceq
      have hstep := (by decide : ∀ j : Fin 4, (j = 0 ∧ j + 1 = 1) ∨ (j = 1 ∧ j + 1 = 2) ∨
          (j = 2 ∧ j + 1 = 3) ∨ (j = 3 ∧ j + 1 = 0)) i₁
      rw [← hi₂] at hstep
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartHorizCoordFun]; linarith),
          congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartVertCoordFun]; linarith)⟩
    · rw [facePerm_toRibbonGraph_apply] at hd
      have hi₁ : i₁ = i₂ + 1 := congrArg Prod.snd hd
      have hb1' : TopologicalSpace.stdTriBary 1 z₁.1 = 0 := hb1
      have ha2' : TopologicalSpace.stdTriBary 0 z₂.1 = 0 := ha2
      have hceq' : TopologicalSpace.stdTriBary 2 z₂.1 = TopologicalSpace.stdTriBary 2 z₁.1 := hceq
      have hstep := (by decide : ∀ j : Fin 4, (j = 0 ∧ j + 1 = 1) ∨ (j = 1 ∧ j + 1 = 2) ∨
          (j = 2 ∧ j + 1 = 3) ∨ (j = 3 ∧ j + 1 = 0)) i₂
      rw [← hi₁] at hstep
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartHorizCoordFun]; linarith),
          congrArg (fun r ↦ Circle.exp (2 * Real.pi * r))
            (by dsimp only [dartVertCoordFun]; linarith)⟩
  · have hs' : s₁ = s₂ := congrArg (fun p ↦ p.1.1) heq
    have hi' : i₁ = i₂ := congrArg (fun p ↦ p.1.2) heq
    have hz' : z₁ = z₂ := congrArg Prod.snd heq; subst hs'; subst hi'; subst hz'; exact ⟨rfl, rfl⟩

private lemma continuous_stdTriBary_coe (k : Fin 3) :
    Continuous fun z : TopologicalSpace.stdTriangle ↦ TopologicalSpace.stdTriBary k z.1 :=
  (TopologicalSpace.continuous_stdTriBary k).comp continuous_subtype_val

private lemma horizCircleProj_wellDefined (O : Origami Sq) (hconn : O.IsConnected)
    (a b : O.toRibbonGraph.D × TopologicalSpace.stdTriangle)
    (hab : (TopologicalSpace.triangulationSetoid (TauCeti.barycentricOrientedTriangulation
      O.toRibbonGraph (O.toRibbonGraph_isConnected hconn))) a b) :
    Circle.exp (2 * Real.pi * dartHorizCoordFun a) =
      Circle.exp (2 * Real.pi * dartHorizCoordFun b) := by
  rcases a with ⟨⟨s₁, i₁⟩, z₁⟩; rcases b with ⟨⟨s₂, i₂⟩, z₂⟩
  exact (circle_exp_two_pi_dartCoords_eq (hconn := hconn)
    (@Quotient.sound _ (TopologicalSpace.triangulationSetoid _) ((s₁, i₁), z₁) ((s₂, i₂), z₂)
      hab)).1

private lemma vertCircleProj_wellDefined (O : Origami Sq) (hconn : O.IsConnected)
    (a b : O.toRibbonGraph.D × TopologicalSpace.stdTriangle)
    (hab : (TopologicalSpace.triangulationSetoid (TauCeti.barycentricOrientedTriangulation
      O.toRibbonGraph (O.toRibbonGraph_isConnected hconn))) a b) :
    Circle.exp (2 * Real.pi * dartVertCoordFun a) =
      Circle.exp (2 * Real.pi * dartVertCoordFun b) := by
  rcases a with ⟨⟨s₁, i₁⟩, z₁⟩; rcases b with ⟨⟨s₂, i₂⟩, z₂⟩
  exact (circle_exp_two_pi_dartCoords_eq (hconn := hconn)
    (@Quotient.sound _ (TopologicalSpace.triangulationSetoid _) ((s₁, i₁), z₁) ((s₂, i₂), z₂)
      hab)).2

/-- Canonical horizontal circle projection `O.Surface hconn → Circle`, sending
`O.squareMap s (u, v)` to `Circle.exp (2 * π * u)`. -/
def horizCircleProj (O : Origami Sq) (hconn : O.IsConnected) : C(O.Surface hconn, Circle) where
  toFun := @Quotient.lift _ _ (TopologicalSpace.triangulationSetoid
    (TauCeti.barycentricOrientedTriangulation O.toRibbonGraph (O.toRibbonGraph_isConnected hconn)))
    (fun p ↦ Circle.exp (2 * Real.pi * dartHorizCoordFun p)) (O.horizCircleProj_wellDefined hconn)
  continuous_toFun := by
    let _ : TopologicalSpace O.toRibbonGraph.D := ⊥
    have _ : DiscreteTopology O.toRibbonGraph.D := ⟨rfl⟩
    refine Continuous.quotient_lift
      (continuous_circleExp_dartCoord (D := O.toRibbonGraph.D) dartHorizCoordFun fun ⟨s, i⟩ ↦ ?_)
      (O.horizCircleProj_wellDefined hconn)
    have hc0 := continuous_stdTriBary_coe 0; have hc1 := continuous_stdTriBary_coe 1
    have hc2 := continuous_stdTriBary_coe 2
    fin_cases i <;> (dsimp only [dartHorizCoordFun]; fun_prop)

/-- Canonical vertical circle projection `O.Surface hconn → Circle`, sending
`O.squareMap s (u, v)` to `Circle.exp (2 * π * v)`. -/
def vertCircleProj (O : Origami Sq) (hconn : O.IsConnected) : C(O.Surface hconn, Circle) where
  toFun := @Quotient.lift _ _ (TopologicalSpace.triangulationSetoid
    (TauCeti.barycentricOrientedTriangulation O.toRibbonGraph (O.toRibbonGraph_isConnected hconn)))
    (fun p ↦ Circle.exp (2 * Real.pi * dartVertCoordFun p)) (O.vertCircleProj_wellDefined hconn)
  continuous_toFun := by
    let _ : TopologicalSpace O.toRibbonGraph.D := ⊥
    have _ : DiscreteTopology O.toRibbonGraph.D := ⟨rfl⟩
    refine Continuous.quotient_lift
      (continuous_circleExp_dartCoord (D := O.toRibbonGraph.D) dartVertCoordFun fun ⟨s, i⟩ ↦ ?_)
      (O.vertCircleProj_wellDefined hconn)
    have hc0 := continuous_stdTriBary_coe 0; have hc1 := continuous_stdTriBary_coe 1
    have hc2 := continuous_stdTriBary_coe 2
    fin_cases i <;> (dsimp only [dartVertCoordFun]; fun_prop)

private lemma circleProj_squareMap_aux (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (u v : I)
    (f : (Sq × Fin 4) × TopologicalSpace.stdTriangle → ℝ) (coord : I)
    (πc : O.Surface hconn → Circle)
    (hlift : ∀ (i : Fin 4) (z : TopologicalSpace.stdTriangle),
      πc (origamiQuotMk O hconn s i z) = Circle.exp (2 * Real.pi * f ((s, i), z)))
    (hf0 : ∀ z a b c, TopologicalSpace.stdTriBary 0 z.1 = a →
      TopologicalSpace.stdTriBary 1 z.1 = b → TopologicalSpace.stdTriBary 2 z.1 = c →
      a = 1 - (u : ℝ) - v → b = (u : ℝ) - v → c = 2 * v → f ((s, 0), z) = coord)
    (hf1 : ∀ z a b c, TopologicalSpace.stdTriBary 0 z.1 = a →
      TopologicalSpace.stdTriBary 1 z.1 = b → TopologicalSpace.stdTriBary 2 z.1 = c →
      a = (u : ℝ) - v → b = (u : ℝ) + v - 1 → c = 2 * (1 - u) → f ((s, 1), z) = coord)
    (hf2 : ∀ z a b c, TopologicalSpace.stdTriBary 0 z.1 = a →
      TopologicalSpace.stdTriBary 1 z.1 = b → TopologicalSpace.stdTriBary 2 z.1 = c →
      a = (u : ℝ) + v - 1 → b = (v : ℝ) - u → c = 2 * (1 - v) → f ((s, 2), z) = coord)
    (hf3 : ∀ z a b c, TopologicalSpace.stdTriBary 0 z.1 = a →
      TopologicalSpace.stdTriBary 1 z.1 = b → TopologicalSpace.stdTriBary 2 z.1 = c →
      a = (v : ℝ) - u → b = 1 - (u : ℝ) - v → c = 2 * u → f ((s, 3), z) = coord) :
    πc (O.squareMap hconn s (u, v)) = Circle.exp (2 * Real.pi * (coord : ℝ)) := by
  rcases le_total (v : ℝ) u with hvu | huv <;> rcases le_total ((u : ℝ) + v) 1 with hsum | hsum
  · rw [O.squareMap_of_bottom hconn s hvu hsum, hlift]; congr 2
    have hb := stdTriBary_stdTriOfBary (1 - (u : ℝ) - v) ((u : ℝ) - v) (2 * v)
      (by linarith) (by linarith) (by linarith [v.2.1]) (by ring)
    exact hf0 _ _ _ _ hb.1 hb.2.1 hb.2.2 rfl rfl rfl
  · rw [O.squareMap_of_right hconn s hvu hsum, hlift]; congr 2
    have hb := stdTriBary_stdTriOfBary ((u : ℝ) - v) ((u : ℝ) + v - 1) (2 * (1 - u))
      (by linarith) (by linarith) (by linarith [u.2.2]) (by ring)
    exact hf1 _ _ _ _ hb.1 hb.2.1 hb.2.2 rfl rfl rfl
  · rw [O.squareMap_of_left hconn s huv hsum, hlift]; congr 2
    have hb := stdTriBary_stdTriOfBary ((v : ℝ) - u) (1 - (u : ℝ) - v) (2 * u)
      (by linarith) (by linarith) (by linarith [u.2.1]) (by ring)
    exact hf3 _ _ _ _ hb.1 hb.2.1 hb.2.2 rfl rfl rfl
  · rw [O.squareMap_of_top hconn s huv hsum, hlift]; congr 2
    have hb := stdTriBary_stdTriOfBary ((u : ℝ) + v - 1) ((v : ℝ) - u) (2 * (1 - v))
      (by linarith) (by linarith) (by linarith [v.2.2]) (by ring)
    exact hf2 _ _ _ _ hb.1 hb.2.1 hb.2.2 rfl rfl rfl

/-- Evaluating `O.horizCircleProj hconn` on `O.squareMap hconn s (u, v)` gives
`Circle.exp (2 * π * u)`. -/
@[simp, grind =]
lemma horizCircleProj_squareMap (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (u v : I) :
    O.horizCircleProj hconn (O.squareMap hconn s (u, v)) = Circle.exp (2 * Real.pi * (u : ℝ)) :=
  circleProj_squareMap_aux O hconn s u v dartHorizCoordFun u (O.horizCircleProj hconn)
    (fun _ _ ↦ rfl)
    (fun z _ _ _ _ h1 h2 _ ha hb ↦ by dsimp only [dartHorizCoordFun]; rw [h1, h2, ha, hb]; ring)
    (fun z _ _ _ _ _ h2 _ _ hc ↦ by dsimp only [dartHorizCoordFun]; rw [h2, hc]; ring)
    (fun z _ _ _ h0 _ h2 ha _ hc ↦ by dsimp only [dartHorizCoordFun]; rw [h0, h2, ha, hc]; ring)
    (fun z _ _ _ _ _ h2 _ _ hc ↦ by dsimp only [dartHorizCoordFun]; rw [h2, hc]; ring)

/-- Evaluating `O.vertCircleProj hconn` on `O.squareMap hconn s (u, v)` gives
`Circle.exp (2 * π * v)`. -/
@[simp, grind =]
lemma vertCircleProj_squareMap (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (u v : I) :
    O.vertCircleProj hconn (O.squareMap hconn s (u, v)) = Circle.exp (2 * Real.pi * (v : ℝ)) :=
  circleProj_squareMap_aux O hconn s u v dartVertCoordFun v (O.vertCircleProj hconn)
    (fun _ _ ↦ rfl)
    (fun z _ _ _ _ _ h2 _ _ hc ↦ by dsimp only [dartVertCoordFun]; rw [h2, hc]; ring)
    (fun z _ _ _ _ h1 h2 _ hb hc ↦ by dsimp only [dartVertCoordFun]; rw [h1, h2, hb, hc]; ring)
    (fun z _ _ _ _ _ h2 _ _ hc ↦ by dsimp only [dartVertCoordFun]; rw [h2, hc]; ring)
    (fun z _ _ _ h0 _ h2 ha _ hc ↦ by dsimp only [dartVertCoordFun]; rw [h0, h2, ha, hc]; ring)

private lemma squareMap_interior_bary_pos (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {u v : I} (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1) (hv : 0 < (v : ℝ) ∧ (v : ℝ) < 1) :
    ∃ (i : Fin 4) (z : TopologicalSpace.stdTriangle),
      0 < TopologicalSpace.stdTriBary 2 z.1 ∧
      O.squareMap hconn s (u, v) = origamiQuotMk O hconn s i z := by
  by_cases hvu : (v : ℝ) ≤ u <;> by_cases hsum : (u : ℝ) + v ≤ 1
  · let z := stdTriOfBary (1 - (u : ℝ) - v) ((u : ℝ) - v) (2 * v) (by linarith) (by linarith)
      (by linarith [v.2.1]) (by ring)
    refine ⟨0, z, ?_, O.squareMap_of_bottom hconn s hvu hsum⟩
    rw [(stdTriBary_stdTriOfBary (1 - (u : ℝ) - v) ((u : ℝ) - v) (2 * v)
      (by linarith) (by linarith) (by linarith [v.2.1]) (by ring)).2.2]
    linarith [hv.1]
  · let z := stdTriOfBary ((u : ℝ) - v) ((u : ℝ) + v - 1) (2 * (1 - u)) (by linarith)
      (by linarith [not_le.mp hsum]) (by linarith [u.2.2]) (by ring)
    refine ⟨1, z, ?_, O.squareMap_of_right hconn s hvu (le_of_not_ge hsum)⟩
    rw [(stdTriBary_stdTriOfBary ((u : ℝ) - v) ((u : ℝ) + v - 1) (2 * (1 - u))
      (by linarith) (by linarith [not_le.mp hsum]) (by linarith [u.2.2]) (by ring)).2.2]
    linarith [hu.2]
  · let z := stdTriOfBary ((v : ℝ) - u) (1 - (u : ℝ) - v) (2 * u) (by linarith [not_le.mp hvu])
      (by linarith) (by linarith [u.2.1]) (by ring)
    refine ⟨3, z, ?_, O.squareMap_of_left hconn s (le_of_not_ge hvu) hsum⟩
    rw [(stdTriBary_stdTriOfBary ((v : ℝ) - u) (1 - (u : ℝ) - v) (2 * u)
      (by linarith [not_le.mp hvu]) (by linarith) (by linarith [u.2.1]) (by ring)).2.2]
    linarith [hu.1]
  · let z := stdTriOfBary ((u : ℝ) + v - 1) ((v : ℝ) - u) (2 * (1 - v))
      (by linarith [not_le.mp hsum]) (by linarith [not_le.mp hvu]) (by linarith [v.2.2]) (by ring)
    refine ⟨2, z, ?_, O.squareMap_of_top hconn s (le_of_not_ge hvu) (le_of_not_ge hsum)⟩
    rw [(stdTriBary_stdTriOfBary ((u : ℝ) + v - 1) ((v : ℝ) - u) (2 * (1 - v))
      (by linarith [not_le.mp hsum]) (by linarith [not_le.mp hvu])
      (by linarith [v.2.2]) (by ring)).2.2]
    linarith [hv.2]

private lemma squareMap_coords_eq_of_lt (O : Origami Sq) (hconn : O.IsConnected)
    {s₁ s₂ : Sq} {u₁ v₁ u₂ v₂ : I}
    (hu₁ : 0 ≤ (u₁ : ℝ) ∧ (u₁ : ℝ) < 1) (hv₁ : 0 ≤ (v₁ : ℝ) ∧ (v₁ : ℝ) < 1)
    (hu₂ : 0 ≤ (u₂ : ℝ) ∧ (u₂ : ℝ) < 1) (hv₂ : 0 ≤ (v₂ : ℝ) ∧ (v₂ : ℝ) < 1)
    (heq : O.squareMap hconn s₁ (u₁, v₁) = O.squareMap hconn s₂ (u₂, v₂)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hu : Circle.exp (2 * Real.pi * (u₁ : ℝ)) = Circle.exp (2 * Real.pi * (u₂ : ℝ)) := by
    simpa [O.horizCircleProj_squareMap] using congrArg (O.horizCircleProj hconn) heq
  have hv : Circle.exp (2 * Real.pi * (v₁ : ℝ)) = Circle.exp (2 * Real.pi * (v₂ : ℝ)) := by
    simpa [O.vertCircleProj_squareMap] using congrArg (O.vertCircleProj hconn) heq
  exact ⟨Subtype.ext (circle_exp_two_pi_eq_of_abs_lt_one
      (by linarith [hu₁.1, hu₂.2]) (by linarith [hu₁.2, hu₂.1]) hu),
    Subtype.ext (circle_exp_two_pi_eq_of_abs_lt_one
      (by linarith [hv₁.1, hv₂.2]) (by linarith [hv₁.2, hv₂.1]) hv)⟩

/-- Joint interior injectivity of `O.squareMap hconn`: distinct `(s, u, v)` with `u, v ∈ (0, 1)`
map to distinct points of `O.Surface hconn`. -/
theorem squareMap_eq_of_mem_interior (O : Origami Sq) (hconn : O.IsConnected)
    {s₁ s₂ : Sq} {u₁ v₁ u₂ v₂ : I}
    (hu₁ : 0 < (u₁ : ℝ) ∧ (u₁ : ℝ) < 1) (hv₁ : 0 < (v₁ : ℝ) ∧ (v₁ : ℝ) < 1)
    (hu₂ : 0 < (u₂ : ℝ) ∧ (u₂ : ℝ) < 1) (hv₂ : 0 < (v₂ : ℝ) ∧ (v₂ : ℝ) < 1)
    (heq : O.squareMap hconn s₁ (u₁, v₁) = O.squareMap hconn s₂ (u₂, v₂)) :
    s₁ = s₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨rfl, rfl⟩ := squareMap_coords_eq_of_lt O hconn ⟨hu₁.1.le, hu₁.2⟩ ⟨hv₁.1.le, hv₁.2⟩
    ⟨hu₂.1.le, hu₂.2⟩ ⟨hv₂.1.le, hv₂.2⟩ heq
  obtain ⟨i₁, z₁, hz₁, hq₁⟩ := squareMap_interior_bary_pos O hconn s₁ hu₁ hv₁
  obtain ⟨i₂, z₂, hz₂, hq₂⟩ := squareMap_interior_bary_pos O hconn s₂ hu₁ hv₁
  rw [hq₁, hq₂, origamiQuotMk_eq_iff] at heq
  rcases heq with ⟨_, _, h⟩ | ⟨hc1, _, _⟩ | ⟨hc1, _, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, he⟩
  · exact ⟨(O.faceOf_toRibbonGraph_eq_iff s₁ s₂ i₁ i₂).mp h, rfl, rfl⟩
  · linarith
  · linarith
  · rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact ⟨congrArg Prod.fst h, rfl, rfl⟩
    · exact ⟨congrArg Prod.fst h, rfl, rfl⟩
    · rw [facePerm_toRibbonGraph_apply] at h; exact ⟨(congrArg Prod.fst h).symm, rfl, rfl⟩
    · rw [facePerm_toRibbonGraph_apply] at h; exact ⟨congrArg Prod.fst h, rfl, rfl⟩
  · exact ⟨congrArg (fun p ↦ p.1.1) he, rfl, rfl⟩

/-- `Set.InjOn` formulation of interior injectivity of `O.squareMap hconn`. -/
lemma squareMap_injOn_interior (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Set.InjOn (O.squareMap hconn s)
      ({u : I | 0 < (u : ℝ) ∧ (u : ℝ) < 1} ×ˢ {v : I | 0 < (v : ℝ) ∧ (v : ℝ) < 1}) :=
  fun _ h₁ _ h₂ heq ↦ let r := O.squareMap_eq_of_mem_interior hconn h₁.1 h₁.2 h₂.1 h₂.2 heq
    Prod.ext r.2.1 r.2.2

private lemma squareMap_edge_zero_fst (O : Origami Sq) (hconn : O.IsConnected)
    {s₁ s₂ : Sq} {i : Fin 4} (hne : ∀ s' : Sq, (O.toRibbonGraph.edgeRev (s', i)).2 ≠ i)
    {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hsum : a + b = 1)
    (heq : origamiQuotMk O hconn s₁ i
        (stdTriOfBary a b 0 ha.1.le hb.1.le le_rfl (by linarith)) =
      origamiQuotMk O hconn s₂ i
        (stdTriOfBary a b 0 ha.1.le hb.1.le le_rfl (by linarith))) : s₁ = s₂ := by
  rw [origamiQuotMk_eq_iff] at heq
  have hba := stdTriBary_stdTriOfBary a b 0 ha.1.le hb.1.le le_rfl (by linarith)
  rcases heq with ⟨hc, _, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, h⟩
  · linarith [hba.2.2]
  · rcases hv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> linarith [hba.1, hba.2.1]
  · rcases he with ⟨hd, _⟩ | ⟨hd, _, _⟩
    · exact congrArg Prod.fst hd
    · exact absurd (congrArg Prod.snd hd).symm (hne s₁)
  · rcases hs with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> linarith [hba.1, hba.2.1]
  · exact congrArg (fun p ↦ p.1.1) h

/-- Joint injectivity of `O.squareMap hconn` on `Sq × [0, 1) × (0, 1)`. -/
theorem squareMap_eq_of_mem_horizBand (O : Origami Sq) (hconn : O.IsConnected)
    {s₁ s₂ : Sq} {u₁ v₁ u₂ v₂ : I}
    (hu₁ : 0 ≤ (u₁ : ℝ) ∧ (u₁ : ℝ) < 1) (hv₁ : 0 < (v₁ : ℝ) ∧ (v₁ : ℝ) < 1)
    (hu₂ : 0 ≤ (u₂ : ℝ) ∧ (u₂ : ℝ) < 1) (hv₂ : 0 < (v₂ : ℝ) ∧ (v₂ : ℝ) < 1)
    (heq : O.squareMap hconn s₁ (u₁, v₁) = O.squareMap hconn s₂ (u₂, v₂)) :
    s₁ = s₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨rfl, rfl⟩ := squareMap_coords_eq_of_lt O hconn hu₁ ⟨hv₁.1.le, hv₁.2⟩
    hu₂ ⟨hv₂.1.le, hv₂.2⟩ heq
  rcases eq_or_lt_of_le hu₁.1 with hu0 | hu_pos
  · have hu0' : u₁ = 0 := Subtype.ext hu0.symm; subst hu0'
    rw [O.squareMap_of_left hconn s₁ (by linarith [hv₁.1]) (by linarith [hv₁.2]),
      O.squareMap_of_left hconn s₂ (by linarith [hv₁.1]) (by linarith [hv₁.2])] at heq
    have hne : ∀ s' : Sq, (O.toRibbonGraph.edgeRev (s', 3)).2 ≠ 3 :=
      fun s' ↦ by rw [edgeRev_toRibbonGraph_apply]; simp
    refine ⟨squareMap_edge_zero_fst O hconn (i := 3) hne (a := (v₁ : ℝ)) (b := 1 - (v₁ : ℝ))
      ⟨hv₁.1, hv₁.2⟩ ⟨by linarith [hv₁.2], by linarith [hv₁.1]⟩ (by ring) ?_, rfl, rfl⟩
    have heq' := heq; simp only [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, mul_zero] at heq'
    exact heq'
  · exact O.squareMap_eq_of_mem_interior hconn ⟨hu_pos, hu₁.2⟩ hv₁ ⟨hu_pos, hu₁.2⟩ hv₁ heq

/-- Joint injectivity of `O.squareMap hconn` on `Sq × (0, 1) × [0, 1)`. -/
theorem squareMap_eq_of_mem_vertBand (O : Origami Sq) (hconn : O.IsConnected)
    {s₁ s₂ : Sq} {u₁ v₁ u₂ v₂ : I}
    (hu₁ : 0 < (u₁ : ℝ) ∧ (u₁ : ℝ) < 1) (hv₁ : 0 ≤ (v₁ : ℝ) ∧ (v₁ : ℝ) < 1)
    (hu₂ : 0 < (u₂ : ℝ) ∧ (u₂ : ℝ) < 1) (hv₂ : 0 ≤ (v₂ : ℝ) ∧ (v₂ : ℝ) < 1)
    (heq : O.squareMap hconn s₁ (u₁, v₁) = O.squareMap hconn s₂ (u₂, v₂)) :
    s₁ = s₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨rfl, rfl⟩ := squareMap_coords_eq_of_lt O hconn ⟨hu₁.1.le, hu₁.2⟩ hv₁
    ⟨hu₂.1.le, hu₂.2⟩ hv₂ heq
  rcases eq_or_lt_of_le hv₁.1 with hv0 | hv_pos
  · have hv0' : v₁ = 0 := Subtype.ext hv0.symm; subst hv0'
    rw [O.squareMap_of_bottom hconn s₁ (by linarith [hu₁.1]) (by linarith [hu₁.2]),
      O.squareMap_of_bottom hconn s₂ (by linarith [hu₁.1]) (by linarith [hu₁.2])] at heq
    have hne : ∀ s' : Sq, (O.toRibbonGraph.edgeRev (s', 0)).2 ≠ 0 :=
      fun s' ↦ by rw [edgeRev_toRibbonGraph_apply]; simp
    refine ⟨squareMap_edge_zero_fst O hconn (i := 0) hne (a := 1 - (u₁ : ℝ)) (b := (u₁ : ℝ))
      ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩ ⟨hu₁.1, hu₁.2⟩ (by ring) ?_, rfl, rfl⟩
    have heq' := heq; simp only [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, mul_zero] at heq'
    exact heq'
  · exact O.squareMap_eq_of_mem_interior hconn hu₁ ⟨hv_pos, hv₁.2⟩ hu₁ ⟨hv_pos, hv₁.2⟩ heq

end SquareMapAndCircleProjs

end Origami
end Dynamics

end
