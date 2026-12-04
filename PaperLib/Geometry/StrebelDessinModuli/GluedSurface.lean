module
public import PaperLib.Geometry.StrebelDessinModuli.FlatChartOps
public import PaperLib.Geometry.StrebelDessinModuli.MetricRibbon.Equivariance
public import PaperLib.Geometry.StrebelDessinModuli.MetricRibbon.ModuliCone
public import TauCeti.Geometry.Manifold.Gluing.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Glued Riemann Surface of a Metric Ribbon Graph

Constructs the compact connected Hausdorff Riemann surface associated to a connected metric ribbon
graph `(G, w)` with all vertex degrees at least `2`.

This module sets up the combinatorial flat-coordinate data (`GluedRibbon`, dart offsets along
each face cycle, unimodular boundary phases, cyclic interval disjointness), the three-stratum point
set `GluedSurface D` (`face`, `edge`, `vertex`), and the three families of explicit local chart
embeddings (`faceEmbed`, `edgeEmbed`, `vertEmbed`) together with their injectivity and pairwise
overlap characterizations.

## Main declarations

* `TauCeti.RiemannSurface.GluedRibbon`: bundled connected metric ribbon graph with minimum
  vertex degree `≥ 2`.
* `TauCeti.RiemannSurface.GluedRibbon.facePerim`,
  `TauCeti.RiemannSurface.GluedRibbon.dartOffset`,
  `TauCeti.RiemannSurface.GluedRibbon.dartPhase`,
  `TauCeti.RiemannSurface.GluedRibbon.flatRad`,
  `TauCeti.RiemannSurface.GluedRibbon.vertRad`: flat metric parameters and boundary phases.
* `TauCeti.RiemannSurface.GluedSurface`: explicit three-stratum carrier (`face | edge | vertex`).
* `TauCeti.RiemannSurface.GluedChartIdx`, `TauCeti.RiemannSurface.gluedDom`,
  `TauCeti.RiemannSurface.gluedEmbed`: explicit chart domains and embeddings into `GluedSurface D`.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface
open PaperLib

/-! ### 1. Combinatorial Flat-Coordinate Data on a Metric Ribbon Graph -/

/-- A connected metric ribbon graph `(G, w)` whose vertices all have degree at least `2`. -/
structure GluedRibbon where
  /-- Underlying uncolored ribbon graph. -/
  G : RibbonGraph.{0}
  /-- Strictly positive edge lengths. -/
  w : G.Edge → ℝ
  /-- Connectedness of the ribbon graph. -/
  hconn : G.IsConnected
  /-- Positivity of every edge length. -/
  hw : G.IsMetric w
  /-- Every vertex has degree at least `2`. -/
  hdeg : ∀ v : G.Vertex, 2 ≤ G.vertexDegree v

namespace GluedRibbon

variable (D : GluedRibbon)

/-- Nonemptiness of the dart type of `D.G`. -/
theorem nonemptyD : Nonempty D.G.D :=
  (D.G.isConnected_iff.mp D.hconn).1

/-- Nonemptiness of the edge type of `D.G`. -/
theorem nonemptyEdge : Nonempty D.G.Edge :=
  let ⟨d⟩ := D.nonemptyD
  ⟨D.G.edgeOf d⟩

/-- Strict positivity of every edge weight. -/
theorem w_pos (e : D.G.Edge) : 0 < D.w e :=
  (D.G.isMetric_iff D.w).mp D.hw e

/-- Face perimeter `L(f) = ∑_{d ∈ f} w(edgeOf d)`. -/
def facePerim (f : D.G.Face) : ℝ :=
  D.G.facePerimeterLinearMap D.w f

/-- Definitional formula for `facePerim`. -/
theorem facePerim_def (f : D.G.Face) :
    D.facePerim f = D.G.facePerimeterLinearMap D.w f := rfl

/-- Every face perimeter is strictly positive. -/
theorem facePerim_pos (f : D.G.Face) : 0 < D.facePerim f :=
  D.hw.facePerimeter_pos f

/-- Minimum edge length across all edges of `D.G`. -/
def minEdgeLen : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr D.nonemptyEdge) D.w

/-- `minEdgeLen` is strictly positive. -/
theorem minEdgeLen_pos : 0 < D.minEdgeLen := by
  rw [minEdgeLen, Finset.lt_inf'_iff]
  intro e _
  exact D.w_pos e

/-- Every edge length is at least `minEdgeLen`. -/
theorem minEdgeLen_le (e : D.G.Edge) : D.minEdgeLen ≤ D.w e :=
  Finset.inf'_le D.w (Finset.mem_univ e)

/-- Uniform flat vertex-disk radius `ρ = minEdgeLen / 4`. -/
def flatRad : ℝ := D.minEdgeLen / 4

/-- `flatRad` is strictly positive. -/
theorem flatRad_pos : 0 < D.flatRad := by
  rw [flatRad]; linarith [D.minEdgeLen_pos]

/-- `4 * flatRad ≤ w e` for every edge `e`. -/
theorem four_mul_flatRad_le (e : D.G.Edge) : 4 * D.flatRad ≤ D.w e := by
  rw [flatRad]; linarith [D.minEdgeLen_le e]

/-- `flatRad ≤ w e` for every edge `e`. -/
theorem flatRad_le_w (e : D.G.Edge) : D.flatRad ≤ D.w e := by
  linarith [D.four_mul_flatRad_le e, D.flatRad_pos]

/-- Vertex chart radius `r_v = ρ ^ (2 / k)` in the `k`-prong local coordinate at `v`. -/
def vertRad (v : D.G.Vertex) : ℝ :=
  D.flatRad ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ))

/-- Every vertex chart radius is strictly positive. -/
theorem vertRad_pos (v : D.G.Vertex) : 0 < D.vertRad v :=
  Real.rpow_pos_of_pos D.flatRad_pos _

/-- `vertRad v ^ (k / 2) = flatRad`. -/
@[simp]
theorem vertRad_rpow_half_deg (v : D.G.Vertex) :
    D.vertRad v ^ ((D.G.vertexDegree v : ℝ) / 2) = D.flatRad := by
  have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by
    exact_mod_cast D.G.vertexDegree_pos v
  rw [vertRad, ← Real.rpow_mul D.flatRad_pos.le]
  have h1 : (2 : ℝ) / (D.G.vertexDegree v : ℝ) * ((D.G.vertexDegree v : ℝ) / 2) = 1 := by
    field_simp [hkpos.ne']
  rw [h1, Real.rpow_one]

/-- Chosen canonical orientation dart `e₀(e)` for each edge `e`. -/
def edgeCanonDart (e : D.G.Edge) : D.G.D :=
  (D.G.edgeOf_surjective e).choose

/-- `edgeOf (edgeCanonDart e) = e`. -/
@[simp]
theorem edgeOf_edgeCanonDart (e : D.G.Edge) : D.G.edgeOf (D.edgeCanonDart e) = e :=
  (D.G.edgeOf_surjective e).choose_spec

/-- Every dart `d` is either `edgeCanonDart (edgeOf d)` or its reversal. -/
theorem eq_edgeCanonDart_or_edgeRev (d : D.G.D) :
    d = D.edgeCanonDart (D.G.edgeOf d) ∨ d = D.G.edgeRev (D.edgeCanonDart (D.G.edgeOf d)) := by
  have h : D.G.edgeOf d = D.G.edgeOf (D.edgeCanonDart (D.G.edgeOf d)) := by simp
  exact D.G.edgeOf_eq_edgeOf_iff.mp h

/-- Chosen base dart `d_v` incident to each vertex `v`. -/
def vertCanonDart (v : D.G.Vertex) : D.G.D :=
  (D.G.vertexOf_surjective v).choose

/-- `vertexOf (vertCanonDart v) = v`. -/
@[simp]
theorem vertexOf_vertCanonDart (v : D.G.Vertex) : D.G.vertexOf (D.vertCanonDart v) = v :=
  (D.G.vertexOf_surjective v).choose_spec

/-- The `j`-th dart around vertex `v` in cyclic `rot` order. -/
def vertDart (v : D.G.Vertex) (j : Fin (D.G.vertexDegree v)) : D.G.D :=
  (D.G.rot ^ j.1) (D.vertCanonDart v)

private theorem vertexOf_rot_pow (n : ℕ) (d : D.G.D) :
    D.G.vertexOf ((D.G.rot ^ n) d) = D.G.vertexOf d := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, D.G.vertexOf_rot, ih]

/-- `vertexOf (vertDart v j) = v`. -/
@[simp]
theorem vertexOf_vertDart (v : D.G.Vertex) (j : Fin (D.G.vertexDegree v)) :
    D.G.vertexOf (D.vertDart v j) = v := by
  rw [vertDart, D.vertexOf_rot_pow, D.vertexOf_vertCanonDart]

private theorem finRotate_val {k : ℕ} (hk : 0 < k) (j : Fin k) :
    (finRotate k j).1 = if j.1 + 1 < k then j.1 + 1 else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  split_ifs with h
  · have hlt : j.1 < n := by omega
    have hj : j = ⟨j.1, Nat.lt_succ_of_lt hlt⟩ := rfl
    rw [hj, finRotate_of_lt hlt]
  · have hj : j = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hj, finRotate_last]; rfl

private theorem exists_nat_lt_minimalPeriod_of_sameCycle {α : Type*}
    {σ : Equiv.Perm α} {x y : α} (hp : 0 < Function.minimalPeriod σ x) (hsc : σ.SameCycle x y) :
    ∃ m < Function.minimalPeriod σ x, (σ ^ m) x = y := by
  obtain ⟨i, rfl⟩ := hsc
  set p := Function.minimalPeriod σ x
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  set r : ℤ := i % (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg i hpZ.ne'
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos i hpZ
  have h1 : (σ ^ (p : ℤ)) x = x := by
    rw [zpow_natCast]; exact Function.iterate_minimalPeriod
  have hinv : (σ ^ (-(p : ℤ))) x = x := by
    rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq]; exact h1.symm
  have hper_zpow : ∀ q : ℤ, (σ ^ ((p : ℤ) * q)) x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, h1, ih]
    | pred n ih =>
      rw [mul_sub, mul_one, sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, hinv, ih]
  refine ⟨r.toNat, by omega, ?_⟩
  have hdiv : i = r + (p : ℤ) * (i / (p : ℤ)) := by
    linarith [Int.mul_ediv_add_emod i (p : ℤ)]
  conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hper_zpow]
  rw [← zpow_natCast, Int.toNat_of_nonneg hr0]

/-- The `rot` step on `vertDart v` shifts the index by `finRotate`. -/
theorem rot_vertDart (v : D.G.Vertex) (j : Fin (D.G.vertexDegree v)) :
    D.G.rot (D.vertDart v j) = D.vertDart v (finRotate (D.G.vertexDegree v) j) := by
  have hper : Function.minimalPeriod D.G.rot (D.vertCanonDart v) = D.G.vertexDegree v := by
    rw [← D.G.vertexDegree_vertexOf_eq_minimalPeriod, D.vertexOf_vertCanonDart]
  have hdeg_pos : 0 < D.G.vertexDegree v := D.G.vertexDegree_pos v
  rw [vertDart, vertDart, ← Equiv.Perm.mul_apply, ← pow_succ', finRotate_val hdeg_pos]
  split_ifs with hlt
  · rfl
  · have hj_last : j.1 + 1 = D.G.vertexDegree v := by omega
    rw [pow_zero, Equiv.Perm.one_apply, hj_last, ← hper]
    exact Function.iterate_minimalPeriod

/-- `vertDart v` is injective on `Fin (vertexDegree v)`. -/
theorem vertDart_injective (v : D.G.Vertex) : Function.Injective (D.vertDart v) := by
  intro j₁ j₂ h
  have hper : Function.minimalPeriod D.G.rot (D.vertCanonDart v) = D.G.vertexDegree v := by
    rw [← D.G.vertexDegree_vertexOf_eq_minimalPeriod, D.vertexOf_vertCanonDart]
  have hiter : D.G.rot^[j₁.1] (D.vertCanonDart v) = D.G.rot^[j₂.1] (D.vertCanonDart v) := by
    simpa only [vertDart, Equiv.Perm.coe_pow] using h
  exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (hper.symm ▸ j₁.2) (hper.symm ▸ j₂.2)).mp hiter)

/-- Every dart at vertex `v` is `vertDart v j` for a unique `j`. -/
theorem existsUnique_vertDart (d : D.G.D) :
    ∃! j : Fin (D.G.vertexDegree (D.G.vertexOf d)), D.vertDart (D.G.vertexOf d) j = d := by
  set v := D.G.vertexOf d
  have hsc : D.G.rot.SameCycle (D.vertCanonDart v) d := by
    rw [← D.G.vertexOf_eq_vertexOf_iff, D.vertexOf_vertCanonDart]
  have hper : Function.minimalPeriod D.G.rot (D.vertCanonDart v) = D.G.vertexDegree v := by
    rw [← D.G.vertexDegree_vertexOf_eq_minimalPeriod, D.vertexOf_vertCanonDart]
  have hp : 0 < Function.minimalPeriod D.G.rot (D.vertCanonDart v) :=
    hper.symm ▸ D.G.vertexDegree_pos v
  obtain ⟨m, hm_lt, hm_eq⟩ := exists_nat_lt_minimalPeriod_of_sameCycle hp hsc
  refine ⟨⟨m, hper ▸ hm_lt⟩, hm_eq, fun j hj ↦ D.vertDart_injective v (hj.trans hm_eq.symm)⟩

/-- Chosen base dart `d₀(f)` on the boundary of each face `f`. -/
def faceCanonDart (f : D.G.Face) : D.G.D :=
  (D.G.faceOf_surjective f).choose

/-- `faceOf (faceCanonDart f) = f`. -/
@[simp]
theorem faceOf_faceCanonDart (f : D.G.Face) : D.G.faceOf (D.faceCanonDart f) = f :=
  (D.G.faceOf_surjective f).choose_spec

private theorem faceOf_facePerm_pow (n : ℕ) (d : D.G.D) :
    D.G.faceOf ((D.G.facePerm ^ n) d) = D.G.faceOf d := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, D.G.faceOf_facePerm, ih]

/-- Every dart `d` is obtained by iterating `facePerm` strictly fewer than `faceDegree (faceOf d)`
times from `faceCanonDart (faceOf d)`. -/
theorem exists_dartIdx (d : D.G.D) :
    ∃ m < D.G.faceDegree (D.G.faceOf d),
      (D.G.facePerm ^ m) (D.faceCanonDart (D.G.faceOf d)) = d := by
  have hsc : D.G.facePerm.SameCycle (D.faceCanonDart (D.G.faceOf d)) d := by
    rw [← D.G.faceOf_eq_faceOf_iff, D.faceOf_faceCanonDart]
  have hper : Function.minimalPeriod D.G.facePerm (D.faceCanonDart (D.G.faceOf d)) =
      D.G.faceDegree (D.G.faceOf d) := by
    rw [← D.G.faceDegree_faceOf_eq_minimalPeriod, D.faceOf_faceCanonDart]
  have hp : 0 < Function.minimalPeriod D.G.facePerm (D.faceCanonDart (D.G.faceOf d)) :=
    hper.symm ▸ D.G.faceDegree_pos _
  obtain ⟨m, hm_lt, hm_eq⟩ := exists_nat_lt_minimalPeriod_of_sameCycle hp hsc
  exact ⟨m, hper ▸ hm_lt, hm_eq⟩

/-- Unique index `n < faceDegree (faceOf d)` such that `facePerm^n (faceCanonDart f) = d`. -/
def dartIdx (d : D.G.D) : ℕ :=
  (D.exists_dartIdx d).choose

/-- `dartIdx d < faceDegree (faceOf d)`. -/
theorem dartIdx_lt (d : D.G.D) : D.dartIdx d < D.G.faceDegree (D.G.faceOf d) :=
  (D.exists_dartIdx d).choose_spec.1

/-- Iterating `facePerm` by `dartIdx d` from `faceCanonDart (faceOf d)` gives `d`. -/
theorem facePerm_pow_dartIdx (d : D.G.D) :
    (D.G.facePerm ^ D.dartIdx d) (D.faceCanonDart (D.G.faceOf d)) = d :=
  (D.exists_dartIdx d).choose_spec.2

/-- If `facePerm^n (faceCanonDart f) = d` with `n < faceDegree f`, then `dartIdx d = n`. -/
theorem dartIdx_eq_of_facePerm_pow {f : D.G.Face} {d : D.G.D} (hf : D.G.faceOf d = f)
    {n : ℕ} (hn : n < D.G.faceDegree f) (hpow : (D.G.facePerm ^ n) (D.faceCanonDart f) = d) :
    D.dartIdx d = n := by
  subst hf
  have hper : Function.minimalPeriod D.G.facePerm (D.faceCanonDart (D.G.faceOf d)) =
      D.G.faceDegree (D.G.faceOf d) := by
    rw [← D.G.faceDegree_faceOf_eq_minimalPeriod, D.faceOf_faceCanonDart]
  have hiter : D.G.facePerm^[D.dartIdx d] (D.faceCanonDart (D.G.faceOf d)) =
      D.G.facePerm^[n] (D.faceCanonDart (D.G.faceOf d)) := by
    simpa only [Equiv.Perm.coe_pow] using (D.facePerm_pow_dartIdx d).trans hpow.symm
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (hper.symm ▸ D.dartIdx_lt d) (hper.symm ▸ hn)).mp hiter

/-- The face perimeter equals the sum of edge lengths around the `facePerm` cycle. -/
theorem facePerim_eq_sum_range (f : D.G.Face) :
    D.facePerim f =
      ∑ j ∈ Finset.range (D.G.faceDegree f),
        D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart f))) := by
  rw [facePerim_def, D.G.facePerimeterLinearMap_apply]
  refine (Finset.sum_bij
    (fun (d : D.G.D) (_ : d ∈ Finset.univ.filter (fun x ↦ D.G.faceOf x = f)) ↦ D.dartIdx d)
    (fun d hd ↦ by
      have hf : D.G.faceOf d = f := (Finset.mem_filter.mp hd).2
      rw [Finset.mem_range, ← hf]; exact D.dartIdx_lt d)
    (fun d₁ hd₁ d₂ hd₂ heq ↦ by
      have hf₁ : D.G.faceOf d₁ = f := (Finset.mem_filter.mp hd₁).2
      have hf₂ : D.G.faceOf d₂ = f := (Finset.mem_filter.mp hd₂).2
      have h1 := D.facePerm_pow_dartIdx d₁
      have h2 := D.facePerm_pow_dartIdx d₂
      rw [hf₁, heq] at h1; rw [hf₂] at h2; exact h1.symm.trans h2)
    (fun j hj ↦ by
      refine ⟨(D.G.facePerm ^ j) (D.faceCanonDart f), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [D.faceOf_facePerm_pow, D.faceOf_faceCanonDart]
      · exact D.dartIdx_eq_of_facePerm_pow
          (by rw [D.faceOf_facePerm_pow, D.faceOf_faceCanonDart]) (Finset.mem_range.mp hj) rfl)
    (fun d hd ↦ by
      have hf : D.G.faceOf d = f := (Finset.mem_filter.mp hd).2
      rw [D.G.dartWeight_def]
      have h1 := D.facePerm_pow_dartIdx d
      rw [hf] at h1; rw [h1]))

/-- Cumulative flat arc-length offset of dart `d` along its face cycle from `faceCanonDart`. -/
def dartOffset (d : D.G.D) : ℝ :=
  ∑ j ∈ Finset.range (D.dartIdx d),
    D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d))))

/-- Every `dartOffset` is nonnegative. -/
theorem dartOffset_nonneg (d : D.G.D) : 0 ≤ D.dartOffset d :=
  Finset.sum_nonneg fun _ _ ↦ (D.w_pos _).le

/-- `dartOffset d + w (edgeOf d) ≤ facePerim (faceOf d)`. -/
theorem dartOffset_add_w_le_facePerim (d : D.G.D) :
    D.dartOffset d + D.w (D.G.edgeOf d) ≤ D.facePerim (D.G.faceOf d) := by
  rw [dartOffset, D.facePerim_eq_sum_range]
  have h1 : ∑ j ∈ Finset.range (D.dartIdx d + 1),
      D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d)))) =
      (∑ j ∈ Finset.range (D.dartIdx d),
        D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d))))) +
      D.w (D.G.edgeOf d) := by
    rw [Finset.sum_range_succ, D.facePerm_pow_dartIdx]
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_of_lt (D.dartIdx_lt d)))
    fun _ _ _ ↦ (D.w_pos _).le

/-- Advancing by `facePerm` increases `dartOffset` by `w (edgeOf d)` modulo `facePerim`. -/
theorem dartOffset_facePerm (d : D.G.D) :
    D.dartOffset (D.G.facePerm d) = D.dartOffset d + D.w (D.G.edgeOf d) ∨
      (D.dartOffset (D.G.facePerm d) = 0 ∧
        D.dartOffset d + D.w (D.G.edgeOf d) = D.facePerim (D.G.faceOf d)) := by
  set f := D.G.faceOf d
  have hf_step : D.G.faceOf (D.G.facePerm d) = f := D.G.faceOf_facePerm d
  by_cases hlt : D.dartIdx d + 1 < D.G.faceDegree f
  · left
    have hidx : D.dartIdx (D.G.facePerm d) = D.dartIdx d + 1 := by
      refine D.dartIdx_eq_of_facePerm_pow hf_step hlt ?_
      rw [pow_succ', Equiv.Perm.mul_apply, D.facePerm_pow_dartIdx]
    rw [dartOffset, dartOffset, hf_step, hidx, Finset.sum_range_succ, D.facePerm_pow_dartIdx]
  · right
    have hlt_deg : D.dartIdx d < D.G.faceDegree f := D.dartIdx_lt d
    have heq_deg : D.dartIdx d + 1 = D.G.faceDegree f := by omega
    have hper : Function.minimalPeriod D.G.facePerm (D.faceCanonDart f) = D.G.faceDegree f := by
      rw [← D.G.faceDegree_faceOf_eq_minimalPeriod, D.faceOf_faceCanonDart]
    have hwrap : D.G.facePerm d = D.faceCanonDart f := by
      calc D.G.facePerm d
          = (D.G.facePerm ^ (D.dartIdx d + 1)) (D.faceCanonDart f) := by
              rw [pow_succ', Equiv.Perm.mul_apply, D.facePerm_pow_dartIdx]
        _ = (D.G.facePerm ^ Function.minimalPeriod D.G.facePerm (D.faceCanonDart f))
              (D.faceCanonDart f) := by rw [heq_deg, ← hper]
        _ = D.faceCanonDart f := Function.iterate_minimalPeriod
    have hidx0 : D.dartIdx (D.G.facePerm d) = 0 :=
      D.dartIdx_eq_of_facePerm_pow hf_step (D.G.faceDegree_pos f) (by simpa using hwrap.symm)
    refine ⟨by rw [dartOffset, hidx0]; simp, ?_⟩
    rw [dartOffset, D.facePerim_eq_sum_range, ← heq_deg, Finset.sum_range_succ,
      D.facePerm_pow_dartIdx]

/-- Unimodular boundary phase `C(d) = exp (i * (2π / L(f)) * dartOffset d)`. -/
def dartPhase (d : D.G.D) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi / D.facePerim (D.G.faceOf d) * D.dartOffset d : ℝ) : ℂ))

/-- Every boundary phase has unit norm. -/
@[simp]
theorem norm_dartPhase (d : D.G.D) : ‖D.dartPhase d‖ = 1 := by
  rw [dartPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Face-step monodromy identity for `dartPhase`. -/
theorem dartPhase_facePerm (d : D.G.D) :
    D.dartPhase (D.G.facePerm d) =
      D.dartPhase d *
        Complex.exp (Complex.I * ((2 * Real.pi / D.facePerim (D.G.faceOf d) : ℝ) : ℂ) *
          (D.w (D.G.edgeOf d) : ℂ)) := by
  set L := D.facePerim (D.G.faceOf d)
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.facePerim_pos _).ne'
  rw [dartPhase, dartPhase, D.G.faceOf_facePerm, ← Complex.exp_add]
  rcases D.dartOffset_facePerm d with hadd | ⟨h0, hsum⟩
  · rw [hadd]; congr 1; push_cast; ring
  · rw [h0, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have harg : Complex.I * ((2 * Real.pi / L * D.dartOffset d : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi / L : ℝ) : ℂ) * (D.w (D.G.edgeOf d) : ℂ) =
        2 * Real.pi * Complex.I := by
      have hsumC : (D.dartOffset d : ℂ) + (D.w (D.G.edgeOf d) : ℂ) = (L : ℂ) := by
        exact_mod_cast hsum
      push_cast
      have h1 : Complex.I * (2 * ↑Real.pi / ↑L * ↑(D.dartOffset d)) +
          Complex.I * (2 * ↑Real.pi / ↑L) * ↑(D.w (D.G.edgeOf d)) =
          Complex.I * (2 * ↑Real.pi / ↑L) * (↑(D.dartOffset d) + ↑(D.w (D.G.edgeOf d))) := by
        ring
      rw [h1, hsumC]; field_simp [hLne]
    rw [harg, Complex.exp_two_pi_mul_I]

/-- Exponential coordinate `ζ ↦ C(d) * exp (i * (2π / L) * ζ)` on a face half-plane. -/
def faceCoord (d : D.G.D) (ζ : ℂ) : ℂ :=
  D.dartPhase d *
    Complex.exp (Complex.I * ((2 * Real.pi / D.facePerim (D.G.faceOf d) : ℝ) : ℂ) * ζ)

/-- Norm of `faceCoord d ζ` equals `exp (-2π Im(ζ) / L(f))`. -/
theorem norm_faceCoord (d : D.G.D) (ζ : ℂ) :
    ‖D.faceCoord d ζ‖ = Real.exp (-(2 * Real.pi / D.facePerim (D.G.faceOf d)) * ζ.im) := by
  rw [faceCoord, norm_mul, D.norm_dartPhase, one_mul, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_sub, zero_add, neg_mul]

/-- If `0 < ζ.im`, then `‖faceCoord d ζ‖ < 1`. -/
theorem norm_faceCoord_lt_one (d : D.G.D) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖D.faceCoord d ζ‖ < 1 := by
  rw [D.norm_faceCoord, Real.exp_lt_one_iff]
  have hL : 0 < D.facePerim (D.G.faceOf d) := D.facePerim_pos _
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith [div_pos (mul_pos two_pos hpi) hL]

/-- `faceCoord d ζ` is nonzero everywhere. -/
theorem faceCoord_ne_zero (d : D.G.D) (ζ : ℂ) : D.faceCoord d ζ ≠ 0 :=
  mul_ne_zero (by intro h; have := D.norm_dartPhase d; rw [h, norm_zero] at this; norm_num at this)
    (Complex.exp_ne_zero _)

/-- Shifting `ζ` by `w (edgeOf d)` transitions `faceCoord d` to `faceCoord (facePerm d)`. -/
theorem faceCoord_facePerm (d : D.G.D) (ζ : ℂ) :
    D.faceCoord (D.G.facePerm d) ζ = D.faceCoord d ((D.w (D.G.edgeOf d) : ℂ) + ζ) := by
  rw [faceCoord, faceCoord, D.G.faceOf_facePerm, D.dartPhase_facePerm, mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Equality of `faceCoord` values on the same face forces equal imaginary parts and a real shift
by an integer multiple of the face perimeter. -/
theorem faceCoord_eq_iff {d₁ d₂ : D.G.D} (hf : D.G.faceOf d₁ = D.G.faceOf d₂) {ζ₁ ζ₂ : ℂ} :
    D.faceCoord d₁ ζ₁ = D.faceCoord d₂ ζ₂ ↔
      ζ₁.im = ζ₂.im ∧
        ∃ k : ℤ, (D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re) =
          (k : ℝ) * D.facePerim (D.G.faceOf d₁) := by
  set L := D.facePerim (D.G.faceOf d₁)
  have hLpos : 0 < L := D.facePerim_pos _
  have h2piL : 0 < 2 * Real.pi / L := div_pos (mul_pos two_pos Real.pi_pos) hLpos
  rw [faceCoord, faceCoord, dartPhase, dartPhase, ← hf, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; rfl
  constructor
  · rintro ⟨k, hk⟩
    rw [h2pi] at hk
    have hre := congrArg Complex.re hk
    have him := congrArg Complex.im hk
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, one_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
      at hre him
    have him_eq : ζ₁.im = ζ₂.im := by
      have hneg : -(2 * Real.pi / L * ζ₁.im) = -(2 * Real.pi / L * ζ₂.im) := by
        dsimp only [L]; linarith
      exact mul_left_cancel₀ h2piL.ne' (neg_inj.mp hneg)
    refine ⟨him_eq, k, ?_⟩
    have hmul : 2 * Real.pi / L * ((D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re)) =
        2 * Real.pi / L * ((k : ℝ) * L) := by
      have hk' : 2 * Real.pi / L * (D.dartOffset d₁ + ζ₁.re) -
          2 * Real.pi / L * (D.dartOffset d₂ + ζ₂.re) = (k : ℝ) * (2 * Real.pi) := by
        dsimp only [L]; linarith
      calc 2 * Real.pi / L * ((D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re))
          = (k : ℝ) * (2 * Real.pi) := by linarith
        _ = 2 * Real.pi / L * ((k : ℝ) * L) := by field_simp [hLpos.ne']
    exact mul_left_cancel₀ h2piL.ne' hmul
  · rintro ⟨him_eq, k, hk⟩
    refine ⟨k, ?_⟩
    rw [h2pi]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, one_mul, mul_zero, sub_zero, zero_sub, add_zero]
      rw [him_eq]
    · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
      have hmul : 2 * Real.pi / L * ((D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re)) =
          (k : ℝ) * (2 * Real.pi) := by
        rw [hk]; field_simp [hLpos.ne']
      dsimp only [L] at hmul
      linarith

/-- Ordering of `dartOffset` for distinct darts on the same face. -/
theorem dartOffset_add_w_le_of_dartIdx_lt {d₁ d₂ : D.G.D} (hf : D.G.faceOf d₁ = D.G.faceOf d₂)
    (hlt : D.dartIdx d₁ < D.dartIdx d₂) :
    D.dartOffset d₁ + D.w (D.G.edgeOf d₁) ≤ D.dartOffset d₂ := by
  rw [dartOffset, dartOffset, ← hf]
  have h1 : ∑ j ∈ Finset.range (D.dartIdx d₁ + 1),
      D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d₁)))) =
      (∑ j ∈ Finset.range (D.dartIdx d₁),
        D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d₁))))) +
      D.w (D.G.edgeOf d₁) := by
    rw [Finset.sum_range_succ, D.facePerm_pow_dartIdx]
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hlt))
    fun _ _ _ ↦ (D.w_pos _).le

/-- Open edge intervals `(dartOffset d, dartOffset d + w (edgeOf d))` along a face are pairwise
disjoint and stay strictly inside `(0, L(f))`, so `faceCoord` is jointly injective on them. -/
theorem faceCoord_eq_on_edgeIntervals {d₁ d₂ : D.G.D} (hf : D.G.faceOf d₁ = D.G.faceOf d₂)
    {ζ₁ ζ₂ : ℂ} (h₁ : 0 < ζ₁.re ∧ ζ₁.re < D.w (D.G.edgeOf d₁))
    (h₂ : 0 < ζ₂.re ∧ ζ₂.re < D.w (D.G.edgeOf d₂))
    (heq : D.faceCoord d₁ ζ₁ = D.faceCoord d₂ ζ₂) :
    d₁ = d₂ ∧ ζ₁ = ζ₂ := by
  obtain ⟨him, k, hk⟩ := (D.faceCoord_eq_iff hf).mp heq
  set L := D.facePerim (D.G.faceOf d₁)
  have hLpos : 0 < L := D.facePerim_pos _
  have ha1 : 0 < D.dartOffset d₁ + ζ₁.re := by linarith [D.dartOffset_nonneg d₁, h₁.1]
  have hb1 : D.dartOffset d₁ + ζ₁.re < L := by
    linarith [D.dartOffset_add_w_le_facePerim d₁, h₁.2]
  have ha2 : 0 < D.dartOffset d₂ + ζ₂.re := by linarith [D.dartOffset_nonneg d₂, h₂.1]
  have hb2 : D.dartOffset d₂ + ζ₂.re < L := by
    have := D.dartOffset_add_w_le_facePerim d₂; rw [← hf] at this; linarith [h₂.2]
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  have hd_eq : d₁ = d₂ := by
    by_contra hne
    have hidx_ne : D.dartIdx d₁ ≠ D.dartIdx d₂ := fun hidx ↦ hne (by
      have h1 := D.facePerm_pow_dartIdx d₁
      have h2 := D.facePerm_pow_dartIdx d₂
      rw [hf, hidx] at h1; exact h1.symm.trans h2)
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · have := D.dartOffset_add_w_le_of_dartIdx_lt hf hlt; linarith [h₁.2, h₂.1]
    · have := D.dartOffset_add_w_le_of_dartIdx_lt hf.symm hgt; linarith [h₂.2, h₁.1]
  subst hd_eq
  exact ⟨rfl, Complex.ext (by linarith) him⟩

/-- Open vertex neighborhoods `|Re ζ| < flatRad` along a face are pairwise disjoint modulo `L(f)`,
so `faceCoord` is jointly injective on them. -/
theorem faceCoord_eq_on_vertNeighborhoods {d₁ d₂ : D.G.D} (hf : D.G.faceOf d₁ = D.G.faceOf d₂)
    {ζ₁ ζ₂ : ℂ} (h₁ : |ζ₁.re| < D.flatRad) (h₂ : |ζ₂.re| < D.flatRad)
    (heq : D.faceCoord d₁ ζ₁ = D.faceCoord d₂ ζ₂) :
    d₁ = d₂ ∧ ζ₁ = ζ₂ := by
  obtain ⟨him, k, hk⟩ := (D.faceCoord_eq_iff hf).mp heq
  set L := D.facePerim (D.G.faceOf d₁)
  have hLpos : 0 < L := D.facePerim_pos _
  have hρ1 : 4 * D.flatRad ≤ D.w (D.G.edgeOf d₁) := D.four_mul_flatRad_le _
  have hρ2 : 4 * D.flatRad ≤ D.w (D.G.edgeOf d₂) := D.four_mul_flatRad_le _
  have hρL : 4 * D.flatRad ≤ L := by
    linarith [D.dartOffset_nonneg d₁, D.dartOffset_add_w_le_facePerim d₁]
  have hz1 := abs_lt.mp h₁
  have hz2 := abs_lt.mp h₂
  by_cases hd : d₁ = d₂
  · subst hd
    have hk0 : k = 0 := by
      by_contra hk_ne
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [D.flatRad_pos]
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [D.flatRad_pos]
    rw [hk0, Int.cast_zero, zero_mul] at hk
    exact ⟨rfl, Complex.ext (by linarith) him⟩
  · exfalso
    have hidx_ne : D.dartIdx d₁ ≠ D.dartIdx d₂ := fun hidx ↦ hd (by
      have h1 := D.facePerm_pow_dartIdx d₁
      have h2 := D.facePerm_pow_dartIdx d₂
      rw [hf, hidx] at h1; exact h1.symm.trans h2)
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · have hgap1 : D.dartOffset d₁ + 4 * D.flatRad ≤ D.dartOffset d₂ := by
        linarith [D.dartOffset_add_w_le_of_dartIdx_lt hf hlt]
      have hgap2 : D.dartOffset d₂ + 4 * D.flatRad ≤ L := by
        have := D.dartOffset_add_w_le_facePerim d₂; rw [← hf] at this; linarith
      have hdiff_lt : (D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re) < 0 := by
        linarith [D.flatRad_pos]
      have hdiff_gt : -L < (D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re) := by
        linarith [D.dartOffset_nonneg d₁, D.flatRad_pos]
      have hk_neg : (k : ℝ) < 0 := by nlinarith
      have hk_gt : -1 < (k : ℝ) := by nlinarith
      have hk_lt_int : k < 0 := by exact_mod_cast hk_neg
      have hk_gt_int : -1 < k := by exact_mod_cast hk_gt
      omega
    · have hgap1 : D.dartOffset d₂ + 4 * D.flatRad ≤ D.dartOffset d₁ := by
        linarith [D.dartOffset_add_w_le_of_dartIdx_lt hf.symm hgt]
      have hgap2 : D.dartOffset d₁ + 4 * D.flatRad ≤ L := by
        linarith [D.dartOffset_add_w_le_facePerim d₁]
      have hdiff_gt : 0 < (D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re) := by
        linarith [D.flatRad_pos]
      have hdiff_lt : (D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re) < L := by
        linarith [D.dartOffset_nonneg d₂, D.flatRad_pos]
      have hk_pos : 0 < (k : ℝ) := by nlinarith
      have hk_lt1 : (k : ℝ) < 1 := by nlinarith
      have hk_gt_int : 0 < k := by exact_mod_cast hk_pos
      have hk_lt_int : k < 1 := by exact_mod_cast hk_lt1
      omega

private theorem w_add_four_flatRad_le_facePerim_of_ne_facePerm {d₁ d₂ : D.G.D}
    (hf : D.G.faceOf d₁ = D.G.faceOf d₂) (hne : d₁ ≠ d₂) :
    D.w (D.G.edgeOf d₁) + 4 * D.flatRad ≤ D.facePerim (D.G.faceOf d₁) := by
  have hidx_ne : D.dartIdx d₁ ≠ D.dartIdx d₂ := fun hidx ↦ hne (by
    have h1 := D.facePerm_pow_dartIdx d₁
    have h2 := D.facePerm_pow_dartIdx d₂
    rw [hf, hidx] at h1; exact h1.symm.trans h2)
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · have h1 := D.dartOffset_add_w_le_of_dartIdx_lt hf hlt
    have h2 := D.dartOffset_add_w_le_facePerim d₂
    rw [← hf] at h2
    linarith [D.dartOffset_nonneg d₁, D.four_mul_flatRad_le (D.G.edgeOf d₂)]
  · have h1 := D.dartOffset_add_w_le_of_dartIdx_lt hf.symm hgt
    have h2 := D.dartOffset_add_w_le_facePerim d₁
    linarith [D.dartOffset_nonneg d₂, D.four_mul_flatRad_le (D.G.edgeOf d₂)]

/-- Exact characterization of when a face-edge point `faceCoord d₁ ζ₁` (`0 < ζ₁.re < w e₁`)
coincides with a vertex-sector point `faceCoord d₂ ζ₂` (`|ζ₂.re| < flatRad`) on the same face:
either `d₂ = d₁` with `ζ₂ = ζ₁`, or `d₂ = facePerm d₁` with `ζ₂ = ζ₁ - w e₁`. -/
theorem faceCoord_eq_edge_vert {d₁ d₂ : D.G.D} (hf : D.G.faceOf d₁ = D.G.faceOf d₂)
    {ζ₁ ζ₂ : ℂ} (h₁ : 0 < ζ₁.re ∧ ζ₁.re < D.w (D.G.edgeOf d₁)) (h₂ : |ζ₂.re| < D.flatRad)
    (heq : D.faceCoord d₁ ζ₁ = D.faceCoord d₂ ζ₂) :
    (d₂ = d₁ ∧ ζ₂ = ζ₁) ∨
      (d₂ = D.G.facePerm d₁ ∧ ζ₂ = ζ₁ - (D.w (D.G.edgeOf d₁) : ℂ)) := by
  obtain ⟨him, k, hk⟩ := (D.faceCoord_eq_iff hf).mp heq
  set L := D.facePerim (D.G.faceOf d₁)
  have hLpos : 0 < L := D.facePerim_pos _
  have hz2 := abs_lt.mp h₂
  have hρ1 : 4 * D.flatRad ≤ D.w (D.G.edgeOf d₁) := D.four_mul_flatRad_le _
  have hρ2 : 4 * D.flatRad ≤ D.w (D.G.edgeOf d₂) := D.four_mul_flatRad_le _
  by_cases hsame : d₂ = d₁
  · subst hsame
    have hgapL : D.w (D.G.edgeOf d₂) ≤ L := by
      linarith [D.dartOffset_nonneg d₂, D.dartOffset_add_w_le_facePerim d₂]
    have hk_ge0 : 0 ≤ k := by
      by_contra hlt
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
      nlinarith [D.flatRad_pos, h₁.1, hz2.2]
    have hk_le1 : k ≤ 1 := by
      by_contra hgt
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : (2 : ℤ) ≤ k)
      nlinarith [D.flatRad_pos, h₁.2, hz2.1]
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · rw [Int.cast_zero, zero_mul] at hk
      exact Or.inl ⟨rfl, Complex.ext (by linarith) him.symm⟩
    · -- `k = 1` forces `L < w(d₂) + flatRad`, hence `facePerm d₂ = d₂` (monogon face).
      rw [Int.cast_one, one_mul] at hk
      have hfix : D.G.facePerm d₂ = d₂ := by
        by_contra hne
        have hbig := D.w_add_four_flatRad_le_facePerim_of_ne_facePerm
          (D.G.faceOf_facePerm d₂).symm (Ne.symm hne)
        linarith [D.flatRad_pos, h₁.2, hz2.1]
      have hdeg1 : D.G.faceDegree (D.G.faceOf d₂) = 1 := by
        rw [D.G.faceDegree_faceOf_eq_minimalPeriod]
        exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
      have hLw : L = D.w (D.G.edgeOf d₂) := by
        have hidx0 : D.dartIdx d₂ = 0 := by have := D.dartIdx_lt d₂; omega
        have hcanon : D.faceCanonDart (D.G.faceOf d₂) = d₂ := by
          have := D.facePerm_pow_dartIdx d₂; rwa [hidx0, pow_zero, Equiv.Perm.one_apply] at this
        dsimp only [L]
        rw [D.facePerim_eq_sum_range, hdeg1, Finset.sum_range_one, pow_zero,
          Equiv.Perm.one_apply, hcanon]
      exact Or.inr ⟨hfix.symm, Complex.ext (by simp; linarith) (by simp [him])⟩
  · by_cases hstep : d₂ = D.G.facePerm d₁
    · right
      refine ⟨hstep, ?_⟩
      have heq' : D.faceCoord d₂ (ζ₁ - (D.w (D.G.edgeOf d₁) : ℂ)) = D.faceCoord d₂ ζ₂ := by
        calc D.faceCoord d₂ (ζ₁ - (D.w (D.G.edgeOf d₁) : ℂ))
            = D.faceCoord (D.G.facePerm d₁) (ζ₁ - (D.w (D.G.edgeOf d₁) : ℂ)) := by rw [hstep]
          _ = D.faceCoord d₁ ζ₁ := by rw [D.faceCoord_facePerm, add_sub_cancel]
          _ = D.faceCoord d₂ ζ₂ := heq
      obtain ⟨him', k', hk'⟩ := (D.faceCoord_eq_iff rfl).mp heq'
      have hre_sub : (ζ₁ - (D.w (D.G.edgeOf d₁) : ℂ)).re = ζ₁.re - D.w (D.G.edgeOf d₁) := by simp
      have hbig : D.w (D.G.edgeOf d₁) + 4 * D.flatRad ≤ L :=
        D.w_add_four_flatRad_le_facePerim_of_ne_facePerm hf (Ne.symm hsame)
      have hL2 : D.facePerim (D.G.faceOf d₂) = L := by rw [← hf]
      rw [hL2, hre_sub] at hk'
      have hk'0 : k' = 0 := by
        by_contra hk_ne
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have hk_le : (k' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [D.flatRad_pos, h₁.1, hz2.2]
        · have hk_ge : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          nlinarith [D.flatRad_pos, h₁.2, hz2.1]
      rw [hk'0, Int.cast_zero, zero_mul] at hk'
      exact Complex.ext (by simp; linarith) (by simp [him])
    · exfalso
      have hidx_ne : D.dartIdx d₂ ≠ D.dartIdx d₁ := fun hidx ↦ hsame (by
        have h1 := D.facePerm_pow_dartIdx d₁
        have h2 := D.facePerm_pow_dartIdx d₂
        rw [hf, ← hidx] at h1; exact h2.symm.trans h1)
      have hidx_ne_succ : D.dartIdx d₂ ≠ D.dartIdx d₁ + 1 := fun hidx ↦ hstep (by
        have h2 := D.facePerm_pow_dartIdx d₂
        rw [← hf, hidx, pow_succ', Equiv.Perm.mul_apply, D.facePerm_pow_dartIdx] at h2
        exact h2.symm)
      have hnot_wrap : ¬ (D.dartIdx d₂ = 0 ∧
          D.dartIdx d₁ + 1 = D.G.faceDegree (D.G.faceOf d₁)) := by
        rintro ⟨h0, hlast⟩
        apply hstep
        have hper : Function.minimalPeriod D.G.facePerm (D.faceCanonDart (D.G.faceOf d₁)) =
            D.G.faceDegree (D.G.faceOf d₁) := by
          rw [← D.G.faceDegree_faceOf_eq_minimalPeriod, D.faceOf_faceCanonDart]
        have h2 := D.facePerm_pow_dartIdx d₂
        rw [← hf, h0, pow_zero, Equiv.Perm.one_apply] at h2
        rw [← h2]
        calc D.faceCanonDart (D.G.faceOf d₁)
            = (D.G.facePerm ^ Function.minimalPeriod D.G.facePerm
                (D.faceCanonDart (D.G.faceOf d₁))) (D.faceCanonDart (D.G.faceOf d₁)) :=
              Function.iterate_minimalPeriod.symm
          _ = (D.G.facePerm ^ (D.dartIdx d₁ + 1)) (D.faceCanonDart (D.G.faceOf d₁)) := by
              rw [hper, hlast]
          _ = D.G.facePerm d₁ := by
              rw [pow_succ', Equiv.Perm.mul_apply, D.facePerm_pow_dartIdx]
      rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
      · have h12 : D.dartOffset d₂ + 4 * D.flatRad ≤ D.dartOffset d₁ := by
          linarith [D.dartOffset_add_w_le_of_dartIdx_lt hf.symm hlt]
        have hmargin : 4 * D.flatRad ≤
            L - (D.dartOffset d₁ + D.w (D.G.edgeOf d₁)) + D.dartOffset d₂ := by
          by_cases h0 : D.dartIdx d₂ = 0
          · have hlt_deg : D.dartIdx d₁ + 1 < D.G.faceDegree (D.G.faceOf d₁) := by
              have := D.dartIdx_lt d₁; omega
            have hnext : D.dartOffset d₁ + D.w (D.G.edgeOf d₁) +
                D.w (D.G.edgeOf ((D.G.facePerm ^ (D.dartIdx d₁ + 1))
                  (D.faceCanonDart (D.G.faceOf d₁)))) ≤ L := by
              dsimp only [L]
              rw [dartOffset, D.facePerim_eq_sum_range]
              have hsum2 : ∑ j ∈ Finset.range (D.dartIdx d₁ + 2),
                  D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d₁)))) =
                  (∑ j ∈ Finset.range (D.dartIdx d₁),
                    D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d₁))))) +
                  D.w (D.G.edgeOf d₁) +
                  D.w (D.G.edgeOf ((D.G.facePerm ^ (D.dartIdx d₁ + 1))
                    (D.faceCanonDart (D.G.faceOf d₁)))) := by
                rw [Finset.sum_range_succ, Finset.sum_range_succ, D.facePerm_pow_dartIdx]
              rw [← hsum2]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega)) fun _ _ _ ↦ (D.w_pos _).le
            linarith [D.four_mul_flatRad_le
              (D.G.edgeOf ((D.G.facePerm ^ (D.dartIdx d₁ + 1))
                (D.faceCanonDart (D.G.faceOf d₁)))), D.dartOffset_nonneg d₂]
          · have hpos2 : 0 < D.dartIdx d₂ := Nat.pos_of_ne_zero h0
            have hoff2 : 4 * D.flatRad ≤ D.dartOffset d₂ := by
              rw [dartOffset, ← hf]
              have hle : D.w (D.G.edgeOf ((D.G.facePerm ^ 0) (D.faceCanonDart (D.G.faceOf d₁)))) ≤
                  ∑ j ∈ Finset.range (D.dartIdx d₂),
                    D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d₁)))) :=
                Finset.single_le_sum
                  (f := fun j ↦ D.w (D.G.edgeOf ((D.G.facePerm ^ j)
                    (D.faceCanonDart (D.G.faceOf d₁)))))
                  (fun _ _ ↦ (D.w_pos _).le) (Finset.mem_range.mpr hpos2)
              linarith [D.four_mul_flatRad_le
                (D.G.edgeOf ((D.G.facePerm ^ 0) (D.faceCanonDart (D.G.faceOf d₁))))]
            linarith [D.dartOffset_add_w_le_facePerim d₁]
        have hgt0 : 0 < (D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re) := by
          linarith [D.flatRad_pos, h₁.1, hz2.2]
        have hltL : (D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re) < L := by
          linarith [D.flatRad_pos, h₁.2, hz2.1]
        have hk_pos : 0 < (k : ℝ) := by nlinarith
        have hk_lt1 : (k : ℝ) < 1 := by nlinarith
        have : 0 < k := by exact_mod_cast hk_pos
        have : k < 1 := by exact_mod_cast hk_lt1
        omega
      · have hlt2 : D.dartIdx d₁ + 1 < D.dartIdx d₂ := by omega
        have h12 : D.dartOffset d₁ + D.w (D.G.edgeOf d₁) + 4 * D.flatRad ≤ D.dartOffset d₂ := by
          rw [dartOffset, dartOffset, ← hf]
          have hsum2 : ∑ j ∈ Finset.range (D.dartIdx d₁ + 2),
              D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d₁)))) =
              (∑ j ∈ Finset.range (D.dartIdx d₁),
                D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart (D.G.faceOf d₁))))) +
              D.w (D.G.edgeOf d₁) +
              D.w (D.G.edgeOf ((D.G.facePerm ^ (D.dartIdx d₁ + 1))
                (D.faceCanonDart (D.G.faceOf d₁)))) := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, D.facePerm_pow_dartIdx]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega : D.dartIdx d₁ + 2 ≤ D.dartIdx d₂))
            (f := fun j ↦ D.w (D.G.edgeOf ((D.G.facePerm ^ j)
              (D.faceCanonDart (D.G.faceOf d₁)))))
            fun _ _ _ ↦ (D.w_pos _).le
          rw [hsum2] at hle
          linarith [D.four_mul_flatRad_le
            (D.G.edgeOf ((D.G.facePerm ^ (D.dartIdx d₁ + 1))
              (D.faceCanonDart (D.G.faceOf d₁))))]
        have h2L : D.dartOffset d₂ + 4 * D.flatRad ≤ L := by
          have := D.dartOffset_add_w_le_facePerim d₂; rw [← hf] at this; linarith
        have hlt0 : (D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re) < 0 := by
          linarith [D.flatRad_pos, h₁.2, hz2.1]
        have hgtL : -L < (D.dartOffset d₁ + ζ₁.re) - (D.dartOffset d₂ + ζ₂.re) := by
          linarith [D.dartOffset_nonneg d₁, D.flatRad_pos, h₁.1, hz2.2]
        have hk_neg : (k : ℝ) < 0 := by nlinarith
        have hk_gt : -1 < (k : ℝ) := by nlinarith
        have : k < 0 := by exact_mod_cast hk_neg
        have : -1 < k := by exact_mod_cast hk_gt
        omega

end GluedRibbon

/-! ### 2. Three-Stratum Carrier `GluedSurface` and Explicit Chart Embeddings -/

/-- The underlying point set of the glued Riemann surface of `D : GluedRibbon`, decomposed
disjointly into open face disks, open critical edges, and critical vertices. -/
inductive GluedSurface (D : GluedRibbon) : Type
  /-- Interior point `z` (`‖z‖ < 1`) in the ring domain of face `f`. -/
  | face (f : D.G.Face) (z : ℂ) (hz : ‖z‖ < 1)
  /-- Interior point at arc-length `t ∈ (0, w e)` along the canonical dart of edge `e`. -/
  | edge (e : D.G.Edge) (t : ℝ) (ht : 0 < t ∧ t < D.w e)
  /-- Vertex `v` of `D.G`. -/
  | vertex (v : D.G.Vertex)

/-- Index type for the three chart families on `GluedSurface D`. -/
inductive GluedChartIdx (G : RibbonGraph.{0}) : Type
  /-- Face-disk chart for face `f`. -/
  | face (f : G.Face)
  /-- Edge-strip chart for edge `e`. -/
  | edge (e : G.Edge)
  /-- Vertex-disk chart for vertex `v`. -/
  | vert (v : G.Vertex)

namespace GluedSurface

variable (D : GluedRibbon)

/-- Open domain in `ℂ` of each chart piece `idx : GluedChartIdx D.G`. -/
def chartDom : GluedChartIdx D.G → TopologicalSpace.Opens ℂ
  | .face _ => ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  | .edge e => ⟨{ζ : ℂ | 0 < ζ.re ∧ ζ.re < D.w e},
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)⟩
  | .vert v => ⟨Metric.ball (0 : ℂ) (D.vertRad v), Metric.isOpen_ball⟩

/-- Face-disk embedding `B(0, 1) → GluedSurface D`. -/
def faceEmbed (f : D.G.Face) (z : chartDom D (.face f)) : GluedSurface D :=
  GluedSurface.face f z.1 (mem_ball_zero_iff.mp z.2)

/-- Edge-strip embedding `{ζ : 0 < Re ζ < w e} → GluedSurface D`. -/
def edgeEmbed (e : D.G.Edge) (ζ : chartDom D (.edge e)) : GluedSurface D :=
  let d := D.edgeCanonDart e
  let d' := D.G.edgeRev d
  if hpos : 0 < ζ.1.im then
    GluedSurface.face (D.G.faceOf d) (D.faceCoord d ζ.1) (D.norm_faceCoord_lt_one d hpos)
  else if hneg : ζ.1.im < 0 then
    GluedSurface.face (D.G.faceOf d') (D.faceCoord d' ((D.w e : ℂ) - ζ.1))
      (D.norm_faceCoord_lt_one d' (by simp [hneg]))
  else
    GluedSurface.edge e ζ.1.re ζ.2

private theorem arg_pos_of_im_pos {ζ : ℂ} (h : 0 < ζ.im) : 0 < ζ.arg :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le)
    fun h0 ↦ h.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2

private theorem int_eq_zero_of_two_pi_mul_eq {θ₁ θ₂ : ℝ} {m : ℤ}
    (h10 : 0 ≤ θ₁) (h1hi : θ₁ < 2 * Real.pi) (h20 : 0 ≤ θ₂) (h2hi : θ₂ < 2 * Real.pi)
    (heq : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi)) : m = 0 := by
  by_contra hm_ne
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith [Real.pi_pos]
  · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    nlinarith [Real.pi_pos]

/-- Disjointness of `sectorCoord` values across distinct sectors and critical rays in `B(0, r)`. -/
private theorem sectorCoord_inj_on_upperHalfDisk {k : ℕ} (hk : 2 ≤ k) {R : ℝ}
    {j₁ j₂ : Fin k} {ζ₁ ζ₂ : ℂ} (h₁ : ζ₁ ∈ upperHalfDisk R) (h₂ : ζ₂ ∈ upperHalfDisk R)
    (heq : sectorCoord k j₁ ζ₁ = sectorCoord k j₂ ζ₂) :
    j₁ = j₂ ∧ ζ₁ = ζ₂ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnorm : ‖ζ₁‖ = ‖ζ₂‖ := by
    have hn := congrArg norm heq
    rw [norm_sectorCoord j₁ h₁, norm_sectorCoord j₂ h₂] at hn
    have hinv := congrArg (fun x : ℝ ↦ x ^ ((k : ℝ) / 2)) hn
    rw [← Real.rpow_mul (norm_nonneg ζ₁), ← Real.rpow_mul (norm_nonneg ζ₂),
      show ((2 : ℝ) / (k : ℝ)) * ((k : ℝ) / 2) = 1 by field_simp [hkpos.ne'],
      Real.rpow_one, Real.rpow_one] at hinv
    exact hinv
  have ha1_pos : 0 < ζ₁.arg := arg_pos_of_im_pos h₁.2
  have ha1_lt : ζ₁.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr h₁.2.ne')
  have ha2_pos : 0 < ζ₂.arg := arg_pos_of_im_pos h₂.2
  have ha2_lt : ζ₂.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr h₂.2.ne')
  rw [sectorCoord_def, sectorCoord_def, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨m, hm⟩ := heq
  have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; rfl
  rw [h2pi] at hm
  have him := congrArg Complex.im hm
  have h2k : ((2 : ℂ) / (k : ℂ)) = (((2 : ℝ) / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h2k] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at him
  set θ₁ : ℝ := 2 * Real.pi * (j₁ : ℝ) / (k : ℝ) + 2 / (k : ℝ) * ζ₁.arg
  set θ₂ : ℝ := 2 * Real.pi * (j₂ : ℝ) / (k : ℝ) + 2 / (k : ℝ) * ζ₂.arg
  have hθ1_lo : 0 < θ₁ := by
    have : 0 ≤ (j₁ : ℝ) := Nat.cast_nonneg _
    dsimp only [θ₁]; positivity
  have hθ1_hi : θ₁ < 2 * Real.pi := by
    have hj1 : ((j₁ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast j₁.2
    have hcalc : θ₁ < 2 * Real.pi * ((j₁ : ℝ) + 1) / (k : ℝ) := by
      dsimp only [θ₁]; field_simp [hkpos.ne']; nlinarith [ha1_lt]
    have hle : 2 * Real.pi * ((j₁ : ℝ) + 1) / (k : ℝ) ≤ 2 * Real.pi := by
      rw [div_le_iff₀ hkpos]; nlinarith [Real.pi_pos]
    linarith
  have hθ2_lo : 0 < θ₂ := by
    have : 0 ≤ (j₂ : ℝ) := Nat.cast_nonneg _
    dsimp only [θ₂]; positivity
  have hθ2_hi : θ₂ < 2 * Real.pi := by
    have hj2 : ((j₂ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast j₂.2
    have hcalc : θ₂ < 2 * Real.pi * ((j₂ : ℝ) + 1) / (k : ℝ) := by
      dsimp only [θ₂]; field_simp [hkpos.ne']; nlinarith [ha2_lt]
    have hle : 2 * Real.pi * ((j₂ : ℝ) + 1) / (k : ℝ) ≤ 2 * Real.pi := by
      rw [div_le_iff₀ hkpos]; nlinarith [Real.pi_pos]
    linarith
  have hm0 : m = 0 := int_eq_zero_of_two_pi_mul_eq hθ1_lo.le hθ1_hi hθ2_lo.le hθ2_hi
    (by dsimp only [θ₁, θ₂]; linarith)
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at him
  have hj_eq : j₁ = j₂ := by
    by_contra hj_ne
    have hval_ne : j₁.1 ≠ j₂.1 := fun hv ↦ hj_ne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      have h1 : θ₁ < 2 * Real.pi * ((j₁ : ℝ) + 1) / (k : ℝ) := by
        dsimp only [θ₁]; field_simp [hkpos.ne']; nlinarith [ha1_lt]
      have h2 : 2 * Real.pi * ((j₁ : ℝ) + 1) / (k : ℝ) ≤ θ₂ := by
        dsimp only [θ₂]; field_simp [hkpos.ne']; nlinarith [Real.pi_pos, ha2_pos]
      have hθeq : θ₁ = θ₂ := by dsimp only [θ₁, θ₂]; linarith
      linarith
    · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      have h1 : θ₂ < 2 * Real.pi * ((j₂ : ℝ) + 1) / (k : ℝ) := by
        dsimp only [θ₂]; field_simp [hkpos.ne']; nlinarith [ha2_lt]
      have h2 : 2 * Real.pi * ((j₂ : ℝ) + 1) / (k : ℝ) ≤ θ₁ := by
        dsimp only [θ₁]; field_simp [hkpos.ne']; nlinarith [Real.pi_pos, ha1_pos]
      have hθeq : θ₁ = θ₂ := by dsimp only [θ₁, θ₂]; linarith
      linarith
  subst hj_eq
  have harg : ζ₁.arg = ζ₂.arg := by
    have hpos : (0 : ℝ) < 2 / (k : ℝ) := by positivity
    nlinarith
  refine ⟨rfl, ?_⟩
  rw [← Complex.norm_mul_exp_arg_mul_I ζ₁, ← Complex.norm_mul_exp_arg_mul_I ζ₂, hnorm, harg]

/-- Critical rays and open sectors are disjoint in `B(0, r)`. -/
private theorem criticalRay_disjoint_sectorCoord {k : ℕ} (hk : 2 ≤ k) {R : ℝ}
    {j₁ j₂ : Fin k} {t : ℝ} (ht : 0 < t) {ζ : ℂ} (hζ : ζ ∈ upperHalfDisk R) :
    (t : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j₁ : ℝ) / (k : ℝ) : ℝ) : ℂ)) ≠
      sectorCoord k j₂ ζ := by
  intro heq
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ha_pos : 0 < ζ.arg := arg_pos_of_im_pos hζ.2
  have ha_lt : ζ.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hζ.2.ne')
  have htexp : (t : ℂ) = Complex.exp ((Real.log t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ht]
  rw [htexp, ← Complex.exp_add, sectorCoord_def, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨m, hm⟩ := heq
  have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; rfl
  rw [h2pi] at hm
  have him := congrArg Complex.im hm
  have h2k : ((2 : ℂ) / (k : ℂ)) = (((2 : ℝ) / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h2k] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at him
  set θ₁ : ℝ := 2 * Real.pi * (j₁ : ℝ) / (k : ℝ)
  set θ₂ : ℝ := 2 * Real.pi * (j₂ : ℝ) / (k : ℝ) + 2 / (k : ℝ) * ζ.arg
  have hθ1_lo : 0 ≤ θ₁ := by dsimp only [θ₁]; positivity
  have hθ1_hi : θ₁ < 2 * Real.pi := by
    have hj1 : (j₁ : ℝ) < (k : ℝ) := by exact_mod_cast j₁.2
    dsimp only [θ₁]; rw [div_lt_iff₀ hkpos]; nlinarith [Real.pi_pos]
  have hθ2_lo : 0 < θ₂ := by
    have : 0 ≤ (j₂ : ℝ) := Nat.cast_nonneg _
    dsimp only [θ₂]; positivity
  have hθ2_hi : θ₂ < 2 * Real.pi := by
    have hj2 : ((j₂ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast j₂.2
    have hcalc : θ₂ < 2 * Real.pi * ((j₂ : ℝ) + 1) / (k : ℝ) := by
      dsimp only [θ₂]; field_simp [hkpos.ne']; nlinarith [ha_lt]
    have hle : 2 * Real.pi * ((j₂ : ℝ) + 1) / (k : ℝ) ≤ 2 * Real.pi := by
      rw [div_le_iff₀ hkpos]; nlinarith [Real.pi_pos]
    linarith
  have hm0 : m = 0 := int_eq_zero_of_two_pi_mul_eq hθ1_lo hθ1_hi hθ2_lo.le hθ2_hi
    (by dsimp only [θ₁, θ₂]; linarith)
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at him
  have hmul : 2 * Real.pi * (j₁ : ℝ) = 2 * Real.pi * (j₂ : ℝ) + 2 * ζ.arg := by
    dsimp only [θ₁, θ₂] at him
    have := congrArg (· * (k : ℝ)) him
    field_simp [hkpos.ne'] at this
    linarith
  have hdiff : ((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi = ζ.arg := by linarith
  have hgt0 : 0 < (j₁ : ℝ) - (j₂ : ℝ) := by nlinarith [Real.pi_pos, ha_pos]
  have hlt1 : (j₁ : ℝ) - (j₂ : ℝ) < 1 := by nlinarith [Real.pi_pos, ha_lt]
  have h1 : (j₂ : ℤ) < (j₁ : ℤ) := by exact_mod_cast (sub_pos.mp hgt0)
  have h2 : (j₁ : ℤ) < (j₂ : ℤ) + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < (j₂ : ℝ) + 1)
  omega

/-- Distinct positive critical rays are disjoint. -/
private theorem criticalRay_inj {k : ℕ} (hk : 2 ≤ k) {j₁ j₂ : Fin k} {t₁ t₂ : ℝ}
    (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (heq : (t₁ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j₁ : ℝ) / (k : ℝ) : ℝ) : ℂ)) =
      (t₂ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j₂ : ℝ) / (k : ℝ) : ℝ) : ℂ))) :
    j₁ = j₂ ∧ t₁ = t₂ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_eq : t₁ = t₂ := by
    have hn := congrArg norm heq
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg h₁.le, Real.norm_of_nonneg h₂.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one] at hn
    exact hn
  subst ht_eq
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (j₁ : ℝ) / (k : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (j₂ : ℝ) / (k : ℝ) : ℝ) : ℂ)) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h₁.ne') heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; rfl
  rw [h2pi] at hm
  have him := congrArg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    one_mul, mul_zero, sub_zero, add_zero, zero_add] at him
  have hj1 : (j₁ : ℝ) < (k : ℝ) := by exact_mod_cast j₁.2
  have hj2 : (j₂ : ℝ) < (k : ℝ) := by exact_mod_cast j₂.2
  have hm0 : m = 0 := int_eq_zero_of_two_pi_mul_eq
    (θ₁ := 2 * Real.pi * (j₁ : ℝ) / (k : ℝ)) (θ₂ := 2 * Real.pi * (j₂ : ℝ) / (k : ℝ))
    (by positivity) (by rw [div_lt_iff₀ hkpos]; nlinarith [Real.pi_pos])
    (by positivity) (by rw [div_lt_iff₀ hkpos]; nlinarith [Real.pi_pos])
    (by linarith)
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at him
  have hj_real : (j₁ : ℝ) = (j₂ : ℝ) := by
    have hpos : (0 : ℝ) < 2 * Real.pi / (k : ℝ) := by positivity
    have : 2 * Real.pi / (k : ℝ) * (j₁ : ℝ) = 2 * Real.pi / (k : ℝ) * (j₂ : ℝ) := by
      ring_nf at him ⊢; linarith
    exact mul_left_cancel₀ hpos.ne' this
  exact ⟨Fin.ext (by exact_mod_cast hj_real), rfl⟩

/-- Map a positive parameter `t ∈ (0, w (edgeOf d))` along outgoing dart `d` to its point on
`GluedSurface.edge`. -/
def dartEdgePoint (d : D.G.D) {t : ℝ} (ht : 0 < t ∧ t < D.w (D.G.edgeOf d)) : GluedSurface D :=
  let e := D.G.edgeOf d
  if d = D.edgeCanonDart e then
    GluedSurface.edge e t ht
  else
    GluedSurface.edge e (D.w e - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Congruence lemma for `dartEdgePoint`. -/
theorem dartEdgePoint_congr {d₁ d₂ : D.G.D} {t₁ t₂ : ℝ}
    {ht₁ : 0 < t₁ ∧ t₁ < D.w (D.G.edgeOf d₁)} {ht₂ : 0 < t₂ ∧ t₂ < D.w (D.G.edgeOf d₂)}
    (hd : d₁ = d₂) (ht : t₁ = t₂) :
    dartEdgePoint D d₁ ht₁ = dartEdgePoint D d₂ ht₂ := by
  subst hd; subst ht; rfl

/-- `dartEdgePoint` reverses parameter under `edgeRev`. -/
theorem dartEdgePoint_edgeRev (d : D.G.D) {t : ℝ} (ht : 0 < t ∧ t < D.w (D.G.edgeOf d)) :
    dartEdgePoint D (D.G.edgeRev d)
      (t := D.w (D.G.edgeOf d) - t)
      (by rw [D.G.edgeOf_edgeRev]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩) =
      dartEdgePoint D d ht := by
  have hev : D.G.edgeOf (D.G.edgeRev d) = D.G.edgeOf d := D.G.edgeOf_edgeRev d
  rcases D.eq_edgeCanonDart_or_edgeRev d with hd | hd
  · have hne : D.G.edgeRev d ≠ D.edgeCanonDart (D.G.edgeOf (D.G.edgeRev d)) := by
      rw [hev, ← hd]; exact D.G.edgeRev_ne d
    dsimp only [dartEdgePoint]
    rw [ite_eq_right hne, ite_eq_left hd]
    congr 1
    rw [hev, sub_sub_cancel]
  · have heq : D.G.edgeRev d = D.edgeCanonDart (D.G.edgeOf (D.G.edgeRev d)) := by
      rw [hev]; exact (congrArg D.G.edgeRev hd).trans (D.G.edgeRev_apply_apply _)
    have hne : d ≠ D.edgeCanonDart (D.G.edgeOf d) := by
      intro h; exact D.G.edgeRev_ne (D.edgeCanonDart (D.G.edgeOf d)) (hd.symm.trans h)
    dsimp only [dartEdgePoint]
    rw [ite_eq_left heq, ite_eq_right hne]
    congr 1

/-- Any nonzero point of the vertex chart disk `B(0, vertRad v)` that does not lie on a positive
critical ray lies in an open sector `sectorCoord k j (upperHalfDisk flatRad)`. -/
theorem exists_sectorCoord_of_vert (v : D.G.Vertex) (z : chartDom D (.vert v))
    (hz0 : z.1 ≠ 0)
    (hray : ¬ ∃ (j : Fin (D.G.vertexDegree v)) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) (D.vertRad v) ∧
      z.1 = (t : ℂ) * Complex.exp
        (Complex.I * ((2 * Real.pi * (j : ℝ) / (D.G.vertexDegree v : ℝ) : ℝ) : ℂ))) :
    ∃ (j : Fin (D.G.vertexDegree v)) (ζ : ℂ), ζ ∈ upperHalfDisk D.flatRad ∧
      z.1 = sectorCoord (D.G.vertexDegree v) j ζ := by
  rcases mem_ball_iff_mem_criticalRay_or_sector (D.vertRad_pos v) (D.hdeg v) z.2 with
    ⟨j, t, ht, hzt⟩ | ⟨j, ζ, hζ, hzζ⟩
  · exfalso
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ hz0 (by simp [hzt, ← h0])
    exact hray ⟨j, t, ⟨ht_pos, ht.2⟩, hzt⟩
  · rw [D.vertRad_rpow_half_deg] at hζ
    exact ⟨j, ζ, hζ, hzζ.symm⟩

/-- Vertex-disk embedding `B(0, vertRad v) → GluedSurface D`. -/
def vertEmbed (v : D.G.Vertex) (z : chartDom D (.vert v)) : GluedSurface D :=
  if hz0 : z.1 = 0 then
    GluedSurface.vertex v
  else
    @dite _
      (∃ (j : Fin (D.G.vertexDegree v)) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) (D.vertRad v) ∧
        z.1 = (t : ℂ) * Complex.exp
          (Complex.I * ((2 * Real.pi * (j : ℝ) / (D.G.vertexDegree v : ℝ) : ℝ) : ℂ)))
      (Classical.propDecidable _)
      (fun hray ↦
        let j := hray.choose
        let t := hray.choose_spec.choose
        let s := t ^ ((D.G.vertexDegree v : ℝ) / 2)
        have ht : t ∈ Set.Ioo (0 : ℝ) (D.vertRad v) := hray.choose_spec.choose_spec.1
        have hs_pos : 0 < s := Real.rpow_pos_of_pos ht.1 _
        have hs_lt : s < D.flatRad := by
          have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) / 2 := by
            have := D.hdeg v; positivity
          simpa only [s, D.vertRad_rpow_half_deg] using Real.rpow_lt_rpow ht.1.le ht.2 hkpos
        dartEdgePoint D (D.vertDart v j)
          ⟨hs_pos, lt_of_lt_of_le hs_lt (D.flatRad_le_w _)⟩)
      (fun hray ↦
        have hsec := exists_sectorCoord_of_vert D v z hz0 hray
        let j := hsec.choose
        let ζ := hsec.choose_spec.choose
        GluedSurface.face (D.G.faceOf (D.vertDart v j)) (D.faceCoord (D.vertDart v j) ζ)
          (D.norm_faceCoord_lt_one _ hsec.choose_spec.choose_spec.1.2))

/-- `vertEmbed v` sends `0` to `GluedSurface.vertex v`. -/
@[simp]
theorem vertEmbed_zero (v : D.G.Vertex) :
    vertEmbed D v ⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩ = GluedSurface.vertex v := by
  simp [vertEmbed]

/-- `vertEmbed v` on a positive critical ray `sectorCoord k j t` (`0 < t < flatRad`) evaluates to
`dartEdgePoint D (vertDart v j) t`. -/
theorem vertEmbed_ray (v : D.G.Vertex) (j : Fin (D.G.vertexDegree v)) {t : ℝ}
    (ht : 0 < t ∧ t < D.flatRad)
    (hz : sectorCoord (D.G.vertexDegree v) j (t : ℂ) ∈ chartDom D (.vert v)) :
    vertEmbed D v ⟨sectorCoord (D.G.vertexDegree v) j (t : ℂ), hz⟩ =
      dartEdgePoint D (D.vertDart v j)
        ⟨ht.1, lt_of_lt_of_le ht.2 (D.flatRad_le_w _)⟩ := by
  have hk2 : 2 ≤ D.G.vertexDegree v := D.hdeg v
  have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by exact_mod_cast D.G.vertexDegree_pos v
  set r := t ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht.1 _
  have hr_lt : r < D.vertRad v := Real.rpow_lt_rpow ht.1.le ht.2 (by positivity)
  have hsc : sectorCoord (D.G.vertexDegree v) j (t : ℂ) =
      (r : ℂ) * Complex.exp
        (Complex.I * ((2 * Real.pi * (j : ℝ) / (D.G.vertexDegree v : ℝ) : ℝ) : ℂ)) := by
    rw [sectorCoord_ofReal_pos j ht.1]
  have hne0 : sectorCoord (D.G.vertexDegree v) j (t : ℂ) ≠ 0 := by
    rw [hsc]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
  have hray : ∃ (j' : Fin (D.G.vertexDegree v)) (r' : ℝ), r' ∈ Set.Ioo (0 : ℝ) (D.vertRad v) ∧
      sectorCoord (D.G.vertexDegree v) j (t : ℂ) =
        (r' : ℂ) * Complex.exp
          (Complex.I * ((2 * Real.pi * (j' : ℝ) / (D.G.vertexDegree v : ℝ) : ℝ) : ℂ)) :=
    ⟨j, r, ⟨hr_pos, hr_lt⟩, hsc⟩
  dsimp only [vertEmbed]
  rw [dite_eq_right hne0, dite_eq_left hray]
  have hspec := hray.choose_spec.choose_spec
  obtain ⟨hj_eq, hr_eq⟩ := criticalRay_inj hk2 hspec.1.1 hr_pos (hspec.2.symm.trans hsc)
  have hs_eq : hray.choose_spec.choose ^ ((D.G.vertexDegree v : ℝ) / 2) = t := by
    rw [hr_eq, ← Real.rpow_mul ht.1.le,
      show ((2 : ℝ) / (D.G.vertexDegree v : ℝ)) * ((D.G.vertexDegree v : ℝ) / 2) = 1 by
        field_simp [hkpos.ne'], Real.rpow_one]
  exact dartEdgePoint_congr D (congrArg (D.vertDart v) hj_eq) hs_eq

/-- `vertEmbed v` on an open sector `sectorCoord k j ζ` (`ζ ∈ upperHalfDisk flatRad`) evaluates
to `face (faceOf (vertDart v j)) (faceCoord (vertDart v j) ζ)`. -/
theorem vertEmbed_sector (v : D.G.Vertex) (j : Fin (D.G.vertexDegree v)) {ζ : ℂ}
    (hζ : ζ ∈ upperHalfDisk D.flatRad)
    (hz : sectorCoord (D.G.vertexDegree v) j ζ ∈ chartDom D (.vert v)) :
    vertEmbed D v ⟨sectorCoord (D.G.vertexDegree v) j ζ, hz⟩ =
      GluedSurface.face (D.G.faceOf (D.vertDart v j)) (D.faceCoord (D.vertDart v j) ζ)
        (D.norm_faceCoord_lt_one _ hζ.2) := by
  have hk2 : 2 ≤ D.G.vertexDegree v := D.hdeg v
  have hk_ne : D.G.vertexDegree v ≠ 0 := by omega
  have hne0 : sectorCoord (D.G.vertexDegree v) j ζ ≠ 0 :=
    (sectorCoord_mem_ball_sdiff_zero hk_ne j (D.vertRad_pos v)
      (by rwa [D.vertRad_rpow_half_deg])).2
  have hnot_ray : ¬ ∃ (j' : Fin (D.G.vertexDegree v)) (r' : ℝ),
      r' ∈ Set.Ioo (0 : ℝ) (D.vertRad v) ∧
      sectorCoord (D.G.vertexDegree v) j ζ =
        (r' : ℂ) * Complex.exp
          (Complex.I * ((2 * Real.pi * (j' : ℝ) / (D.G.vertexDegree v : ℝ) : ℝ) : ℂ)) := by
    rintro ⟨j', r', hr', heq⟩
    exact criticalRay_disjoint_sectorCoord hk2 hr'.1 hζ heq.symm
  dsimp only [vertEmbed]
  rw [dite_eq_right hne0, dite_eq_right hnot_ray]
  have hspec :=
    (exists_sectorCoord_of_vert D v ⟨sectorCoord (D.G.vertexDegree v) j ζ, hz⟩
      hne0 hnot_ray).choose_spec.choose_spec
  obtain ⟨hj_eq, hζ_eq⟩ := sectorCoord_inj_on_upperHalfDisk hk2 hspec.1 hζ hspec.2.symm
  congr 1
  · exact congrArg (fun j' ↦ D.G.faceOf (D.vertDart v j')) hj_eq
  · exact congrArg₂ (fun j' ζ' ↦ D.faceCoord (D.vertDart v j') ζ') hj_eq hζ_eq

/-- Unified chart embedding `gluedEmbed D idx : chartDom D idx → GluedSurface D`. -/
def gluedEmbed : (idx : GluedChartIdx D.G) → chartDom D idx → GluedSurface D
  | .face f => faceEmbed D f
  | .edge e => edgeEmbed D e
  | .vert v => vertEmbed D v

/-- `gluedEmbed` on a face chart is `faceEmbed`. -/
@[simp] theorem gluedEmbed_face (f : D.G.Face) : gluedEmbed D (.face f) = faceEmbed D f := rfl

/-- `gluedEmbed` on an edge chart is `edgeEmbed`. -/
@[simp] theorem gluedEmbed_edge (e : D.G.Edge) : gluedEmbed D (.edge e) = edgeEmbed D e := rfl

/-- `gluedEmbed` on a vertex chart is `vertEmbed`. -/
@[simp] theorem gluedEmbed_vert (v : D.G.Vertex) : gluedEmbed D (.vert v) = vertEmbed D v := rfl

/-- Membership in the face chart domain is `z ∈ Metric.ball 0 1`. -/
@[simp] theorem mem_chartDom_face (f : D.G.Face) (z : ℂ) :
    z ∈ chartDom D (.face f) ↔ z ∈ Metric.ball (0 : ℂ) 1 := Iff.rfl

/-- Membership in the edge chart domain is `0 < ζ.re ∧ ζ.re < D.w e`. -/
@[simp] theorem mem_chartDom_edge (e : D.G.Edge) (ζ : ℂ) :
    ζ ∈ chartDom D (.edge e) ↔ 0 < ζ.re ∧ ζ.re < D.w e := Iff.rfl

/-- Membership in the vertex chart domain is `z ∈ Metric.ball 0 (D.vertRad v)`. -/
@[simp] theorem mem_chartDom_vert (v : D.G.Vertex) (z : ℂ) :
    z ∈ chartDom D (.vert v) ↔ z ∈ Metric.ball (0 : ℂ) (D.vertRad v) := Iff.rfl

/-- Evaluation formula for `faceEmbed`. -/
@[simp] theorem faceEmbed_apply (f : D.G.Face) (z : chartDom D (.face f)) :
    faceEmbed D f z = GluedSurface.face f z.1 (mem_ball_zero_iff.mp z.2) := rfl

/-- Evaluation of `edgeEmbed` in the upper half-strip `0 < ζ.im`. -/
theorem edgeEmbed_of_im_pos (e : D.G.Edge) (ζ : chartDom D (.edge e)) (h : 0 < ζ.1.im) :
    edgeEmbed D e ζ =
      GluedSurface.face (D.G.faceOf (D.edgeCanonDart e)) (D.faceCoord (D.edgeCanonDart e) ζ.1)
        (D.norm_faceCoord_lt_one _ h) := by
  dsimp only [edgeEmbed]; exact dite_eq_left h

/-- Evaluation of `edgeEmbed` in the lower half-strip `ζ.im < 0`. -/
theorem edgeEmbed_of_im_neg (e : D.G.Edge) (ζ : chartDom D (.edge e)) (h : ζ.1.im < 0) :
    edgeEmbed D e ζ =
      GluedSurface.face (D.G.faceOf (D.G.edgeRev (D.edgeCanonDart e)))
        (D.faceCoord (D.G.edgeRev (D.edgeCanonDart e)) ((D.w e : ℂ) - ζ.1))
        (D.norm_faceCoord_lt_one _ (by simp [h])) := by
  dsimp only [edgeEmbed]; rw [dite_eq_right (not_lt.mpr h.le), dite_eq_left h]

/-- Evaluation of `edgeEmbed` on the real axis `ζ.im = 0`. -/
theorem edgeEmbed_of_im_zero (e : D.G.Edge) (ζ : chartDom D (.edge e)) (h : ζ.1.im = 0) :
    edgeEmbed D e ζ = GluedSurface.edge e ζ.1.re ζ.2 := by
  dsimp only [edgeEmbed]; rw [dite_eq_right (by linarith), dite_eq_right (by linarith)]

/-- Evaluation of `dartEdgePoint` along the canonical dart of an edge. -/
theorem dartEdgePoint_of_eq {d : D.G.D} (hd : d = D.edgeCanonDart (D.G.edgeOf d))
    {t : ℝ} (ht : 0 < t ∧ t < D.w (D.G.edgeOf d)) :
    dartEdgePoint D d ht = GluedSurface.edge (D.G.edgeOf d) t ht := by
  dsimp only [dartEdgePoint]; exact ite_eq_left hd

/-- Evaluation of `dartEdgePoint` along the non-canonical dart of an edge. -/
theorem dartEdgePoint_of_ne {d : D.G.D} (hd : d ≠ D.edgeCanonDart (D.G.edgeOf d))
    {t : ℝ} (ht : 0 < t ∧ t < D.w (D.G.edgeOf d)) :
    dartEdgePoint D d ht =
      GluedSurface.edge (D.G.edgeOf d) (D.w (D.G.edgeOf d) - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ := by
  dsimp only [dartEdgePoint]; exact ite_eq_right hd

/-- Definitional formula for `GluedRibbon.faceCoord`. -/
theorem faceCoord_eq (d : D.G.D) (ζ : ℂ) :
    D.faceCoord d ζ = D.dartPhase d *
      Complex.exp (Complex.I * ((2 * Real.pi / D.facePerim (D.G.faceOf d) : ℝ) : ℂ) * ζ) := rfl

/-- Definitional formula for `GluedRibbon.dartPhase`. -/
theorem dartPhase_eq (d : D.G.D) :
    D.dartPhase d = Complex.exp
      (Complex.I * ((2 * Real.pi / D.facePerim (D.G.faceOf d) * D.dartOffset d : ℝ) : ℂ)) := rfl

/-- Definitional formula for `GluedRibbon.vertRad`. -/
theorem vertRad_eq (v : D.G.Vertex) :
    D.vertRad v = D.flatRad ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ)) := rfl

/-- Every point of the vertex chart disk `B(0, vertRad v)` is either `0`, a point on a positive
outgoing critical ray `sectorCoord k j t` (`0 < t < flatRad`), or a point in an open sector
`sectorCoord k j ζ` (`ζ ∈ upperHalfDisk flatRad`). -/
theorem exists_vert_decomp (v : D.G.Vertex) (z : chartDom D (.vert v)) :
    z.1 = 0 ∨
    (∃ (j : Fin (D.G.vertexDegree v)) (t : ℝ), (0 < t ∧ t < D.flatRad) ∧
      z.1 = sectorCoord (D.G.vertexDegree v) j (t : ℂ)) ∨
    (∃ (j : Fin (D.G.vertexDegree v)) (ζ : ℂ), ζ ∈ upperHalfDisk D.flatRad ∧
      z.1 = sectorCoord (D.G.vertexDegree v) j ζ) := by
  set k := D.G.vertexDegree v
  have hk2 : 2 ≤ k := D.hdeg v
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hvr : D.vertRad v ^ ((k : ℝ) / 2) = D.flatRad := D.vertRad_rpow_half_deg v
  by_cases hz0 : z.1 = 0
  · exact Or.inl hz0
  · rcases mem_ball_iff_mem_criticalRay_or_sector (D.vertRad_pos v) hk2 z.2 with
      ⟨j, r, hr, hzr⟩ | ⟨j, ζ, hζ, hzζ⟩
    · right; left
      have hr_pos : 0 < r := lt_of_le_of_ne hr.1 fun h0 ↦ hz0 (by simp [hzr, ← h0])
      set t := r ^ ((k : ℝ) / 2)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos _
      have ht_lt : t < D.flatRad := by
        rw [← hvr]
        exact Real.rpow_lt_rpow hr_pos.le hr.2 (by positivity : (0 : ℝ) < (k : ℝ) / 2)
      refine ⟨j, t, ⟨ht_pos, ht_lt⟩, ?_⟩
      rw [hzr, sectorCoord_ofReal_pos j ht_pos, ← Real.rpow_mul hr_pos.le,
        show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hkpos.ne'], Real.rpow_one]
    · right; right
      rw [hvr] at hζ
      exact ⟨j, ζ, hζ, hzζ.symm⟩

/-- The chart embeddings jointly cover `GluedSurface D`. -/
theorem gluedEmbed_jointly_surjective (x : GluedSurface D) :
    ∃ (idx : GluedChartIdx D.G) (z : chartDom D idx), gluedEmbed D idx z = x := by
  cases x with
  | face f z hz => exact ⟨.face f, ⟨z, mem_ball_zero_iff.mpr hz⟩, rfl⟩
  | edge e t ht =>
    refine ⟨.edge e, ⟨(t : ℂ), by
      change 0 < ((t : ℂ)).re ∧ ((t : ℂ)).re < D.w e
      simpa only [Complex.ofReal_re] using ht⟩, ?_⟩
    simp [gluedEmbed, edgeEmbed]
  | vertex v => exact ⟨.vert v, ⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩, vertEmbed_zero D v⟩

/-- `faceEmbed D f` is injective. -/
theorem faceEmbed_injective (f : D.G.Face) : Function.Injective (faceEmbed D f) := by
  intro z₁ z₂ h
  exact Subtype.ext (GluedSurface.face.inj h).2

/-- `edgeEmbed D e` is injective. -/
theorem edgeEmbed_injective (e : D.G.Edge) : Function.Injective (edgeEmbed D e) := by
  intro ζ₁ ζ₂ h
  set d := D.edgeCanonDart e
  set d' := D.G.edgeRev d
  have hde : D.G.edgeOf d = e := D.edgeOf_edgeCanonDart e
  have hd'e : D.G.edgeOf d' = e := by rw [D.G.edgeOf_edgeRev, hde]
  have hd_ne : d ≠ d' := (D.G.edgeRev_ne d).symm
  have hζ1 : 0 < ζ₁.1.re ∧ ζ₁.1.re < D.w e := ζ₁.2
  have hζ2 : 0 < ζ₂.1.re ∧ ζ₂.1.re < D.w e := ζ₂.2
  have hζ1_sub : 0 < ((D.w e : ℂ) - ζ₁.1).re ∧ ((D.w e : ℂ) - ζ₁.1).re < D.w (D.G.edgeOf d') := by
    rw [hd'e]; simp only [Complex.sub_re, Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
  have hζ2_sub : 0 < ((D.w e : ℂ) - ζ₂.1).re ∧ ((D.w e : ℂ) - ζ₂.1).re < D.w (D.G.edgeOf d') := by
    rw [hd'e]; simp only [Complex.sub_re, Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
  have hζ1_d : 0 < ζ₁.1.re ∧ ζ₁.1.re < D.w (D.G.edgeOf d) := by rwa [hde]
  have hζ2_d : 0 < ζ₂.1.re ∧ ζ₂.1.re < D.w (D.G.edgeOf d) := by rwa [hde]
  dsimp only [edgeEmbed] at h
  by_cases h1p : 0 < ζ₁.1.im
  · rw [dite_eq_left h1p] at h
    by_cases h2p : 0 < ζ₂.1.im
    · rw [dite_eq_left h2p] at h
      exact Subtype.ext (D.faceCoord_eq_on_edgeIntervals rfl hζ1_d hζ2_d
        (GluedSurface.face.inj h).2).2
    · rw [dite_eq_right h2p] at h
      by_cases h2n : ζ₂.1.im < 0
      · rw [dite_eq_left h2n] at h
        have hinj := GluedSurface.face.inj h
        exact absurd (D.faceCoord_eq_on_edgeIntervals hinj.1 hζ1_d hζ2_sub hinj.2).1 hd_ne
      · rw [dite_eq_right h2n] at h; exact nomatch h
  · rw [dite_eq_right h1p] at h
    by_cases h1n : ζ₁.1.im < 0
    · rw [dite_eq_left h1n] at h
      by_cases h2p : 0 < ζ₂.1.im
      · rw [dite_eq_left h2p] at h
        have hinj := GluedSurface.face.inj h
        exact absurd (D.faceCoord_eq_on_edgeIntervals hinj.1 hζ1_sub hζ2_d hinj.2).1.symm hd_ne
      · rw [dite_eq_right h2p] at h
        by_cases h2n : ζ₂.1.im < 0
        · rw [dite_eq_left h2n] at h
          have hsub := (D.faceCoord_eq_on_edgeIntervals rfl hζ1_sub hζ2_sub
            (GluedSurface.face.inj h).2).2
          exact Subtype.ext (sub_right_inj.mp hsub)
        · rw [dite_eq_right h2n] at h; exact nomatch h
    · rw [dite_eq_right h1n] at h
      by_cases h2p : 0 < ζ₂.1.im
      · rw [dite_eq_left h2p] at h; exact nomatch h
      · rw [dite_eq_right h2p] at h
        by_cases h2n : ζ₂.1.im < 0
        · rw [dite_eq_left h2n] at h; exact nomatch h
        · rw [dite_eq_right h2n] at h
          have hre : ζ₁.1.re = ζ₂.1.re := (GluedSurface.edge.inj h).2
          have hi1 : ζ₁.1.im = 0 := le_antisymm (not_lt.mp h1p) (not_lt.mp h1n)
          have hi2 : ζ₂.1.im = 0 := le_antisymm (not_lt.mp h2p) (not_lt.mp h2n)
          exact Subtype.ext (Complex.ext hre (hi1.trans hi2.symm))

/-- `vertEmbed D v` is injective. -/
theorem vertEmbed_injective (v : D.G.Vertex) : Function.Injective (vertEmbed D v) := by
  intro z₁ z₂ h
  set k := D.G.vertexDegree v
  rcases exists_vert_decomp D v z₁ with hz1 | ⟨j₁, t₁, ht₁, hz1⟩ | ⟨j₁, ζ₁, hζ₁, hz1⟩ <;>
    rcases exists_vert_decomp D v z₂ with hz2 | ⟨j₂, t₂, ht₂, hz2⟩ | ⟨j₂, ζ₂, hζ₂, hz2⟩
  · exact Subtype.ext (hz1.trans hz2.symm)
  · exfalso
    have he1 : vertEmbed D v z₁ = GluedSurface.vertex v := by
      rw [show z₁ = ⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩ from Subtype.ext hz1,
        vertEmbed_zero]
    have he2 := vertEmbed_ray D v j₂ ht₂ (hz2 ▸ z₂.2)
    rw [show z₂ = ⟨sectorCoord k j₂ (t₂ : ℂ), hz2 ▸ z₂.2⟩ from Subtype.ext hz2] at h
    rw [he1, he2] at h; dsimp only [dartEdgePoint] at h; split_ifs at h
  · exfalso
    have he1 : vertEmbed D v z₁ = GluedSurface.vertex v := by
      rw [show z₁ = ⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩ from Subtype.ext hz1,
        vertEmbed_zero]
    have he2 := vertEmbed_sector D v j₂ hζ₂ (hz2 ▸ z₂.2)
    rw [show z₂ = ⟨sectorCoord k j₂ ζ₂, hz2 ▸ z₂.2⟩ from Subtype.ext hz2] at h
    rw [he1, he2] at h; exact nomatch h
  · exfalso
    have he1 := vertEmbed_ray D v j₁ ht₁ (hz1 ▸ z₁.2)
    have he2 : vertEmbed D v z₂ = GluedSurface.vertex v := by
      rw [show z₂ = ⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩ from Subtype.ext hz2,
        vertEmbed_zero]
    rw [show z₁ = ⟨sectorCoord k j₁ (t₁ : ℂ), hz1 ▸ z₁.2⟩ from Subtype.ext hz1] at h
    rw [he1, he2] at h; dsimp only [dartEdgePoint] at h; split_ifs at h
  · have he1 := vertEmbed_ray D v j₁ ht₁ (hz1 ▸ z₁.2)
    have he2 := vertEmbed_ray D v j₂ ht₂ (hz2 ▸ z₂.2)
    rw [show z₁ = ⟨sectorCoord k j₁ (t₁ : ℂ), hz1 ▸ z₁.2⟩ from Subtype.ext hz1,
      show z₂ = ⟨sectorCoord k j₂ (t₂ : ℂ), hz2 ▸ z₂.2⟩ from Subtype.ext hz2] at h
    rw [he1, he2] at h
    set d₁ := D.vertDart v j₁
    set d₂ := D.vertDart v j₂
    dsimp only [dartEdgePoint] at h
    split_ifs at h with hc1 hc2 hc2'
    · have hinj := GluedSurface.edge.inj h
      have hd_eq : d₁ = d₂ := by rw [hc1, hc2, hinj.1]
      have hj_eq : j₁ = j₂ := D.vertDart_injective v hd_eq
      exact Subtype.ext (by rw [hz1, hz2, hj_eq, hinj.2])
    · exfalso
      have hinj := GluedSurface.edge.inj h
      have := D.four_mul_flatRad_le (D.G.edgeOf d₂)
      linarith [hinj.2, ht₁.2, ht₂.2, D.flatRad_pos]
    · exfalso
      have hinj := GluedSurface.edge.inj h
      have := D.four_mul_flatRad_le (D.G.edgeOf d₁)
      linarith [hinj.2, ht₁.2, ht₂.2, D.flatRad_pos]
    · have hinj := GluedSurface.edge.inj h
      have hd1_rev : d₁ = D.G.edgeRev (D.edgeCanonDart (D.G.edgeOf d₁)) :=
        (D.eq_edgeCanonDart_or_edgeRev d₁).resolve_left hc1
      have hd2_rev : d₂ = D.G.edgeRev (D.edgeCanonDart (D.G.edgeOf d₂)) :=
        (D.eq_edgeCanonDart_or_edgeRev d₂).resolve_left hc2'
      have hd_eq : d₁ = d₂ := by rw [hd1_rev, hd2_rev, hinj.1]
      have hj_eq : j₁ = j₂ := D.vertDart_injective v hd_eq
      have ht_eq : t₁ = t₂ := by
        have hw_eq : D.w (D.G.edgeOf d₁) = D.w (D.G.edgeOf d₂) := congrArg D.w hinj.1
        linarith [hinj.2]
      exact Subtype.ext (by rw [hz1, hz2, hj_eq, ht_eq])
  · exfalso
    have he1 := vertEmbed_ray D v j₁ ht₁ (hz1 ▸ z₁.2)
    have he2 := vertEmbed_sector D v j₂ hζ₂ (hz2 ▸ z₂.2)
    rw [show z₁ = ⟨sectorCoord k j₁ (t₁ : ℂ), hz1 ▸ z₁.2⟩ from Subtype.ext hz1,
      show z₂ = ⟨sectorCoord k j₂ ζ₂, hz2 ▸ z₂.2⟩ from Subtype.ext hz2] at h
    rw [he1, he2] at h; dsimp only [dartEdgePoint] at h; split_ifs at h
  · exfalso
    have he1 := vertEmbed_sector D v j₁ hζ₁ (hz1 ▸ z₁.2)
    have he2 : vertEmbed D v z₂ = GluedSurface.vertex v := by
      rw [show z₂ = ⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩ from Subtype.ext hz2,
        vertEmbed_zero]
    rw [show z₁ = ⟨sectorCoord k j₁ ζ₁, hz1 ▸ z₁.2⟩ from Subtype.ext hz1] at h
    rw [he1, he2] at h; exact nomatch h
  · exfalso
    have he1 := vertEmbed_sector D v j₁ hζ₁ (hz1 ▸ z₁.2)
    have he2 := vertEmbed_ray D v j₂ ht₂ (hz2 ▸ z₂.2)
    rw [show z₁ = ⟨sectorCoord k j₁ ζ₁, hz1 ▸ z₁.2⟩ from Subtype.ext hz1,
      show z₂ = ⟨sectorCoord k j₂ (t₂ : ℂ), hz2 ▸ z₂.2⟩ from Subtype.ext hz2] at h
    rw [he1, he2] at h; dsimp only [dartEdgePoint] at h; split_ifs at h
  · have he1 := vertEmbed_sector D v j₁ hζ₁ (hz1 ▸ z₁.2)
    have he2 := vertEmbed_sector D v j₂ hζ₂ (hz2 ▸ z₂.2)
    rw [show z₁ = ⟨sectorCoord k j₁ ζ₁, hz1 ▸ z₁.2⟩ from Subtype.ext hz1,
      show z₂ = ⟨sectorCoord k j₂ ζ₂, hz2 ▸ z₂.2⟩ from Subtype.ext hz2] at h
    rw [he1, he2] at h
    have hinj := GluedSurface.face.inj h
    have hre1 : |ζ₁.re| < D.flatRad :=
      lt_of_le_of_lt (Complex.abs_re_le_norm ζ₁) hζ₁.1
    have hre2 : |ζ₂.re| < D.flatRad :=
      lt_of_le_of_lt (Complex.abs_re_le_norm ζ₂) hζ₂.1
    obtain ⟨hd_eq, hζ_eq⟩ := D.faceCoord_eq_on_vertNeighborhoods hinj.1 hre1 hre2 hinj.2
    have hj_eq : j₁ = j₂ := D.vertDart_injective v hd_eq
    exact Subtype.ext (by rw [hz1, hz2, hj_eq, hζ_eq])

/-- Every `gluedEmbed D idx` is injective. -/
theorem gluedEmbed_injective (idx : GluedChartIdx D.G) :
    Function.Injective (gluedEmbed D idx) := by
  cases idx with
  | face f => exact faceEmbed_injective D f
  | edge e => exact edgeEmbed_injective D e
  | vert v => exact vertEmbed_injective D v

end GluedSurface

end TauCeti.RiemannSurface
