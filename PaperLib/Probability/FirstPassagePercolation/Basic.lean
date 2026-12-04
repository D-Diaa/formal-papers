module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# First-Passage Percolation: Passage Times, Geodesic Rays, Limit Shapes, and Busemann Linearity

Foundational definitions and theorems for first-passage percolation (FPP) on undirected simple
graphs and planar Euclidean lattices, including walk passage times, point-to-point passage
pseudometrics, finite and semi-infinite geodesic rays, ray coalescence, asymptotic directions,
limit shapes and exposed flat facets, Busemann functions and asymptotic linearity, and standard
ergodic, finite-moment, lattice-symmetry, and upward finite-energy conditions.

## Main declarations

* `PaperLib.ProbabilityTheory.fppPlanePt`, `PaperLib.ProbabilityTheory.intPlane`: canonical planar
  points and additive embedding `(Fin 2 → ℤ) →+ EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.ProbabilityTheory.fppWalkTime`, `PaperLib.ProbabilityTheory.fppDist`,
  `PaperLib.ProbabilityTheory.IsFppGeodesic`, `PaperLib.ProbabilityTheory.fppRaySegment`,
  `PaperLib.ProbabilityTheory.IsFppRayGeodesic`,
  `PaperLib.ProbabilityTheory.HasFppUniqueSimplePathTimes`,
  `PaperLib.ProbabilityTheory.HasFppUniqueGeodesics`, `PaperLib.ProbabilityTheory.FppRayCoalesce`:
  passage times, finite geodesics, semi-infinite geodesic rays, simple-path passage-time
  distinctness, and ray coalescence on arbitrary simple graphs.
* `PaperLib.ProbabilityTheory.fppNormalize`, `PaperLib.ProbabilityTheory.fppRayDir`,
  `PaperLib.ProbabilityTheory.HasFppTimeConstant`, `PaperLib.ProbabilityTheory.fppLimitShape`,
  `PaperLib.ProbabilityTheory.fppLimitShapeBoundary`, `PaperLib.ProbabilityTheory.IsFppSeminorm`,
  `PaperLib.ProbabilityTheory.IsFppSeminorm.toSeminorm`,
  `PaperLib.ProbabilityTheory.HasFppPositiveTimeConstant`,
  `PaperLib.ProbabilityTheory.IsFppExposedFacet`: asymptotic directions, time constants, limit
  shapes, seminorms, and exposed flat facets.
* `PaperLib.ProbabilityTheory.HasFppBusemannLimit`, `PaperLib.ProbabilityTheory.fppBusemann`,
  `PaperLib.ProbabilityTheory.HasFppLinearBusemann`,
  `PaperLib.ProbabilityTheory.HasFppLinearBusemann.eq_of_intPlane`,
  `PaperLib.ProbabilityTheory.not_fppRayCoalesce_of_hasFppLinearBusemann_intPlane`: Busemann
  functions, asymptotic linearity, coalescence invariance, and uniqueness of supporting linear
  functionals.
* `PaperLib.ProbabilityTheory.IsFppTranslationErgodic`,
  `PaperLib.ProbabilityTheory.IsFppShiftEquivariant`,
  `PaperLib.ProbabilityTheory.HasFppFiniteMomentGt`,
  `PaperLib.ProbabilityTheory.IsFppErgodicFiniteMoment`,
  `PaperLib.ProbabilityTheory.IsFppSymmetryInvariant`,
  `PaperLib.ProbabilityTheory.IsFppSymmetryEquivariant`,
  `PaperLib.ProbabilityTheory.HasFppUniqueSimplePathTimesAE`,
  `PaperLib.ProbabilityTheory.IsFppOffBondEvent`,
  `PaperLib.ProbabilityTheory.HasFppUpwardFiniteEnergy`,
  `PaperLib.ProbabilityTheory.IsFppSymmetricFiniteEnergy`: ergodic, moment, symmetry-equivariance,
  simple-path uniqueness, and upward finite-energy conditions for random edge weights.

## References

* A. Auffinger, M. Damron, and J. Hanson, *50 Years of First-Passage Percolation*, American
  Mathematical Society, 2017, DOI: 10.1090/ulect/068.
* J. T. Cox and R. T. Durrett, *Some limit theorems for percolation processes with necessary and
  sufficient conditions*, Ann. Probab. **9** (1981), no. 4, 583–603,
  DOI: 10.1214/aop/1176994364.
* M. Damron and J. Hanson, *Busemann functions and infinite geodesics in two-dimensional
  first-passage percolation*, Comm. Math. Phys. **325** (2014), no. 3, 917–963,
  DOI: 10.1007/s00220-013-1875-y.
* H. Kesten, *Aspects of first passage percolation*, École d'Été de Probabilités de Saint-Flour
  XIV - 1984, Lecture Notes in Math. **1180**, Springer, 1986, pp. 125–264,
  DOI: 10.1007/bfb0074919.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Planar Lattice Embedding -/

section PlanarEmbedding

/-- Canonical Euclidean point $(x, y) \in \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
@[expose]
noncomputable def fppPlanePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

lemma fppPlanePt_def (x y : ℝ) : fppPlanePt x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =]
lemma fppPlanePt_apply_zero (x y : ℝ) : (fppPlanePt x y) 0 = x := rfl

@[simp, grind =]
lemma fppPlanePt_apply_one (x y : ℝ) : (fppPlanePt x y) 1 = y := rfl

@[simp]
lemma fppPlanePt_zero : fppPlanePt 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

lemma fppPlanePt_eta (v : EuclideanSpace ℝ (Fin 2)) : fppPlanePt (v 0) (v 1) = v := by
  ext i; fin_cases i <;> rfl

lemma norm_fppPlanePt_eq_sqrt (x y : ℝ) : ‖fppPlanePt x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- Canonical additive embedding of the planar integer lattice `Fin 2 → ℤ` into
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def intPlane : (Fin 2 → ℤ) →+ EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 fun i ↦ (x i : ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

lemma intPlane_def (x : Fin 2 → ℤ) : intPlane x = WithLp.toLp 2 fun i ↦ (x i : ℝ) := by rfl

@[simp, grind =]
lemma intPlane_apply (x : Fin 2 → ℤ) (i : Fin 2) : intPlane x i = (x i : ℝ) := by rfl

lemma intPlane_injective : Function.Injective intPlane := fun x y h ↦ by
  ext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h)

@[simp]
lemma intPlane_eq_zero_iff {x : Fin 2 → ℤ} : intPlane x = 0 ↔ x = 0 :=
  ⟨fun h ↦ intPlane_injective (h.trans intPlane.map_zero.symm), fun h ↦ h ▸ intPlane.map_zero⟩

lemma intPlane_zsmul (n : ℤ) (x : Fin 2 → ℤ) : intPlane (n • x) = (n : ℝ) • intPlane x := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul ℝ]

lemma norm_intPlane_eq_sqrt (x : Fin 2 → ℤ) :
    ‖intPlane x‖ = Real.sqrt ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) := by
  rw [← fppPlanePt_eta (intPlane x), intPlane_apply, intPlane_apply, norm_fppPlanePt_eq_sqrt]

end PlanarEmbedding

/-! ### 2. Passage Times, Finite Geodesics, Geodesic Rays, and Coalescence -/

section PassageTimesAndGeodesics

variable {V W : Type*}

/-- Passage time $T_\tau(\gamma) = \sum_{e \in \gamma} \tau(e)$ of a finite walk `p` in a simple
graph `G` with edge weights `τ : V → V → ℝ`. -/
def fppWalkTime {G : SimpleGraph V} (τ : V → V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ p => τ u v + fppWalkTime τ p

@[simp, grind =]
lemma fppWalkTime_nil {G : SimpleGraph V} (τ : V → V → ℝ) (u : V) :
    fppWalkTime τ (.nil : G.Walk u u) = 0 := by rfl

@[simp, grind =]
lemma fppWalkTime_cons {G : SimpleGraph V} (τ : V → V → ℝ) {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) : fppWalkTime τ (.cons h p) = τ u v + fppWalkTime τ p := by rfl

@[simp]
lemma fppWalkTime_copy {G : SimpleGraph V} (τ : V → V → ℝ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    fppWalkTime τ (p.copy hu hv) = fppWalkTime τ p := by
  subst hu; subst hv; rfl

@[simp]
lemma fppWalkTime_append {G : SimpleGraph V} (τ : V → V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    fppWalkTime τ (p.append q) = fppWalkTime τ p + fppWalkTime τ q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

lemma fppWalkTime_reverse {G : SimpleGraph V} {τ : V → V → ℝ}
    (hsym : ∀ ⦃x y⦄, G.Adj x y → τ x y = τ y x) {u v : V} (p : G.Walk u v) :
    fppWalkTime τ p.reverse = fppWalkTime τ p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, fppWalkTime_append, ih, fppWalkTime_cons,
      fppWalkTime_nil, add_zero, hsym h.symm, add_comm, fppWalkTime_cons]

lemma fppWalkTime_nonneg {G : SimpleGraph V} {τ : V → V → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → 0 ≤ τ x y) {u v : V} (p : G.Walk u v) :
    0 ≤ fppWalkTime τ p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih => exact add_nonneg (hτ h) ih

lemma fppWalkTime_const {G : SimpleGraph V} (c : ℝ) {u v : V} (p : G.Walk u v) :
    fppWalkTime (fun _ _ ↦ c) p = c * (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ p ih => simp [ih]; ring

lemma fppWalkTime_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    {τG : V → V → ℝ} {τH : W → W → ℝ}
    (hf : ∀ ⦃x y⦄, G.Adj x y → τH (f x) (f y) = τG x y) {u v : V} (p : G.Walk u v) :
    fppWalkTime τH (p.map f) = fppWalkTime τG p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [hf h, ih]

lemma fppWalkTime_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {τG : V → V → ℝ} {τH : W → W → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → τH (e x) (e y) = τG x y) {u v : V} (p : G.Walk u v) :
    fppWalkTime τH (p.map e.toHom) = fppWalkTime τG p :=
  fppWalkTime_map e.toHom hτ p

private lemma fppWalkTime_eq_darts_sum {G : SimpleGraph V} (τ : V → V → ℝ) {u v : V}
    (p : G.Walk u v) :
    fppWalkTime τ p = (p.darts.map fun d ↦ τ d.fst d.snd).sum := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

private lemma list_sum_le_of_sublist {l₁ l₂ : List ℝ} (hsub : List.Sublist l₁ l₂)
    (hnn : ∀ x ∈ l₂, 0 ≤ x) : l₁.sum ≤ l₂.sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.sum_cons]
    linarith [hnn a (by simp), ih fun x hx ↦ hnn x (by simp [hx])]
  | cons_cons _ _ ih =>
    simp only [List.sum_cons]
    linarith [ih fun x hx ↦ hnn x (by simp [hx])]

private lemma list_sum_lt_of_sublist {l₁ l₂ : List ℝ} (hsub : List.Sublist l₁ l₂)
    (hlen : l₁.length < l₂.length) (hpos : ∀ x ∈ l₂, 0 < x) : l₁.sum < l₂.sum := by
  induction hsub with
  | slnil => simp at hlen
  | cons a hsub' _ =>
    simp only [List.sum_cons]
    linarith [hpos a (by simp),
      list_sum_le_of_sublist hsub' fun x hx ↦ (hpos x (by simp [hx])).le]
  | cons_cons _ _ ih =>
    simp only [List.sum_cons, List.length_cons] at hlen ⊢
    linarith [ih (by omega) fun x hx ↦ hpos x (by simp [hx])]

private lemma fppWalkTime_bypass_lt_of_not_isPath [DecidableEq V] {G : SimpleGraph V}
    {τ : V → V → ℝ} (hpos : ∀ ⦃x y⦄, G.Adj x y → 0 < τ x y) {u v : V} {p : G.Walk u v}
    (hp : ¬ p.IsPath) :
    fppWalkTime τ p.bypass < fppWalkTime τ p := by
  rw [fppWalkTime_eq_darts_sum, fppWalkTime_eq_darts_sum]
  have hlt : p.bypass.length < p.length := lt_of_le_of_ne p.length_bypass_le_length fun heq ↦
    hp <| (SimpleGraph.Walk.length_le_bypass_length_iff p).mp heq.ge ▸ p.bypass_isPath
  refine list_sum_lt_of_sublist (p.darts_bypass_sublist_darts.map _) (by simpa using hlt) ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
  exact hpos d.adj

/-- Point-to-point first-passage time $T(x, y) = \inf_{\gamma : x \to y} T_\tau(\gamma)$ in a
simple graph `G`. -/
noncomputable def fppDist (G : SimpleGraph V) (τ : V → V → ℝ) (x y : V) : ℝ :=
  sInf {t : ℝ | ∃ p : G.Walk x y, fppWalkTime τ p = t}

lemma fppDist_def (G : SimpleGraph V) (τ : V → V → ℝ) (x y : V) :
    fppDist G τ x y = sInf {t : ℝ | ∃ p : G.Walk x y, fppWalkTime τ p = t} := by rfl

lemma bddBelow_fppWalkTime {G : SimpleGraph V} {τ : V → V → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → 0 ≤ τ x y) (x y : V) :
    BddBelow {t : ℝ | ∃ p : G.Walk x y, fppWalkTime τ p = t} :=
  ⟨0, fun _ ⟨p, hp⟩ ↦ hp ▸ fppWalkTime_nonneg hτ p⟩

lemma fppDist_le_fppWalkTime {G : SimpleGraph V} {τ : V → V → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → 0 ≤ τ x y) {x y : V} (p : G.Walk x y) :
    fppDist G τ x y ≤ fppWalkTime τ p :=
  csInf_le (bddBelow_fppWalkTime hτ x y) ⟨p, rfl⟩

lemma fppDist_nonneg {G : SimpleGraph V} {τ : V → V → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → 0 ≤ τ x y) (x y : V) : 0 ≤ fppDist G τ x y :=
  Real.sInf_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ fppWalkTime_nonneg hτ p

@[simp]
lemma fppDist_self {G : SimpleGraph V} {τ : V → V → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → 0 ≤ τ x y) (x : V) : fppDist G τ x x = 0 :=
  le_antisymm (by simpa using fppDist_le_fppWalkTime hτ (.nil : G.Walk x x)) (fppDist_nonneg hτ x x)

lemma fppDist_symm {G : SimpleGraph V} {τ : V → V → ℝ}
    (hsym : ∀ ⦃x y⦄, G.Adj x y → τ x y = τ y x) (x y : V) :
    fppDist G τ x y = fppDist G τ y x := by
  rw [fppDist_def, fppDist_def]
  congr 1; ext t
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, (fppWalkTime_reverse hsym p).trans hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, (fppWalkTime_reverse hsym p).trans hp⟩⟩

/-- Triangle inequality $T(x, z) \le T(x, y) + T(y, z)$ on any reachable triple in a simple graph
with nonnegative edge weights. -/
theorem fppDist_triangle_of_reachable {G : SimpleGraph V} {τ : V → V → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → 0 ≤ τ x y) {x y z : V}
    (hxy : G.Reachable x y) (hyz : G.Reachable y z) :
    fppDist G τ x z ≤ fppDist G τ x y + fppDist G τ y z := by
  rcases hxy with ⟨p₀⟩; rcases hyz with ⟨q₀⟩
  rw [fppDist_def G τ x y, fppDist_def G τ y z]
  suffices fppDist G τ x z - sInf {t | ∃ p : G.Walk x y, fppWalkTime τ p = t} ≤
      sInf {t | ∃ q : G.Walk y z, fppWalkTime τ q = t} by linarith
  refine le_csInf ⟨_, q₀, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ ?_
  suffices fppDist G τ x z - fppWalkTime τ q ≤
      sInf {t | ∃ p : G.Walk x y, fppWalkTime τ p = t} by linarith
  refine le_csInf ⟨_, p₀, rfl⟩ fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
  linarith [fppDist_le_fppWalkTime hτ (p.append q), fppWalkTime_append τ p q]

/-- Triangle inequality $T(x, z) \le T(x, y) + T(y, z)$ on any connected simple graph with
nonnegative edge weights. -/
theorem fppDist_triangle {G : SimpleGraph V} (hconn : G.Connected) {τ : V → V → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → 0 ≤ τ x y) (x y z : V) :
    fppDist G τ x z ≤ fppDist G τ x y + fppDist G τ y z :=
  fppDist_triangle_of_reachable hτ (hconn.preconnected x y) (hconn.preconnected y z)

lemma abs_fppDist_sub_le {G : SimpleGraph V} (hconn : G.Connected) {τ : V → V → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → 0 ≤ τ x y) (hsym : ∀ ⦃x y⦄, G.Adj x y → τ x y = τ y x)
    (x y z : V) : |fppDist G τ x z - fppDist G τ y z| ≤ fppDist G τ x y :=
  abs_sub_le_iff.mpr
    ⟨by linarith [fppDist_triangle hconn hτ x y z],
     by linarith [fppDist_triangle hconn hτ y x z, fppDist_symm hsym x y]⟩

lemma fppDist_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {τG : V → V → ℝ} {τH : W → W → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → τH (e x) (e y) = τG x y) (x y : V) :
    fppDist H τH (e x) (e y) = fppDist G τG x y := by
  rw [fppDist_def, fppDist_def]
  congr 1; ext t
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y), ?_⟩
    rw [fppWalkTime_copy, fppWalkTime_map e.symm.toHom]
    intro a b hab
    simpa using (hτ (e.symm.toHom.map_adj hab)).symm
  · rintro ⟨p, rfl⟩
    exact ⟨p.map e.toHom, fppWalkTime_map_iso e hτ p⟩

/-- A finite walk `p : G.Walk x y` is an FPP geodesic for `τ` if
`fppWalkTime τ p = fppDist G τ x y`. -/
@[expose]
def IsFppGeodesic {G : SimpleGraph V} (τ : V → V → ℝ) {x y : V} (p : G.Walk x y) : Prop :=
  fppWalkTime τ p = fppDist G τ x y

@[grind =]
lemma isFppGeodesic_iff {G : SimpleGraph V} (τ : V → V → ℝ) {x y : V} (p : G.Walk x y) :
    IsFppGeodesic τ p ↔ fppWalkTime τ p = fppDist G τ x y := Iff.rfl

/-- Every geodesic under strictly positive edge weights is a simple path
(`SimpleGraph.Walk.IsPath`), since bypassing a repeated vertex strictly decreases passage time. -/
theorem IsFppGeodesic.isPath {G : SimpleGraph V} {τ : V → V → ℝ}
    (hpos : ∀ ⦃x y⦄, G.Adj x y → 0 < τ x y) {x y : V} {p : G.Walk x y}
    (hgeo : IsFppGeodesic τ p) : p.IsPath := by
  classical
  by_contra hnp
  rw [isFppGeodesic_iff] at hgeo
  linarith [fppWalkTime_bypass_lt_of_not_isPath hpos hnp,
    fppDist_le_fppWalkTime (fun _ _ h ↦ (hpos h).le) p.bypass]

/-- Predicate that any two simple paths sharing endpoints with distinct undirected edge sets have
distinct passage times. -/
@[expose]
def HasFppUniqueSimplePathTimes (G : SimpleGraph V) (τ : V → V → ℝ) : Prop :=
  ∀ ⦃x y : V⦄ (p₁ p₂ : G.Walk x y),
    p₁.IsPath → p₂.IsPath →
    {e : Sym2 V | e ∈ p₁.edges} ≠ {e : Sym2 V | e ∈ p₂.edges} →
    fppWalkTime τ p₁ ≠ fppWalkTime τ p₂

@[grind =]
lemma hasFppUniqueSimplePathTimes_iff (G : SimpleGraph V) (τ : V → V → ℝ) :
    HasFppUniqueSimplePathTimes G τ ↔
      ∀ ⦃x y : V⦄ (p₁ p₂ : G.Walk x y),
        p₁.IsPath → p₂.IsPath →
        {e : Sym2 V | e ∈ p₁.edges} ≠ {e : Sym2 V | e ∈ p₂.edges} →
        fppWalkTime τ p₁ ≠ fppWalkTime τ p₂ := Iff.rfl

/-- Uniqueness of finite geodesics between every pair of vertices in `G`. -/
@[expose]
def HasFppUniqueGeodesics (G : SimpleGraph V) (τ : V → V → ℝ) : Prop :=
  ∀ ⦃x y : V⦄ (p₁ p₂ : G.Walk x y), IsFppGeodesic τ p₁ → IsFppGeodesic τ p₂ → p₁ = p₂

@[grind =]
lemma hasFppUniqueGeodesics_iff (G : SimpleGraph V) (τ : V → V → ℝ) :
    HasFppUniqueGeodesics G τ ↔
      ∀ ⦃x y : V⦄ (p₁ p₂ : G.Walk x y), IsFppGeodesic τ p₁ → IsFppGeodesic τ p₂ → p₁ = p₂ :=
  Iff.rfl

private lemma eq_of_isPath_of_edgeSet_eq {G : SimpleGraph V} {x y : V} {p₁ p₂ : G.Walk x y}
    (h₁ : p₁.IsPath) (h₂ : p₂.IsPath)
    (hedge : {e : Sym2 V | e ∈ p₁.edges} = {e : Sym2 V | e ∈ p₂.edges}) : p₁ = p₂ := by
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ => exact absurd (SimpleGraph.Walk.isPath_iff_nil.mp h₂) (by simp)
  | @cons u v w hadj₁ q₁ ih =>
    have hu₁ : u ∉ q₁.support := ((SimpleGraph.Walk.cons_isPath_iff hadj₁ q₁).mp h₁).2
    have hmem₂ : s(u, v) ∈ p₂.edges := by
      have : s(u, v) ∈ {e : Sym2 V | e ∈ (SimpleGraph.Walk.cons hadj₁ q₁).edges} := by simp
      rwa [hedge] at this
    cases p₂ with
    | nil => simp at hmem₂
    | @cons _ v₂ _ hadj₂ q₂ =>
      have hu₂ : u ∉ q₂.support := ((SimpleGraph.Walk.cons_isPath_iff hadj₂ q₂).mp h₂).2
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem₂
      have heq_e := hmem₂.resolve_right fun hm ↦
        hu₂ (SimpleGraph.Walk.fst_mem_support_of_mem_edges q₂ hm)
      have hv : v = v₂ :=
        (Sym2.eq_iff.mp heq_e).elim (fun h ↦ h.2) (fun h ↦ absurd h.2.symm hadj₁.ne)
      subst hv
      congr 1
      apply ih h₁.of_cons h₂.of_cons
      ext e
      have hne₁ : s(u, v) ∉ q₁.edges := fun hm ↦
        hu₁ (SimpleGraph.Walk.fst_mem_support_of_mem_edges q₁ hm)
      have hne₂ : s(u, v) ∉ q₂.edges := fun hm ↦
        hu₂ (SimpleGraph.Walk.fst_mem_support_of_mem_edges q₂ hm)
      have heq := Set.ext_iff.mp hedge e
      simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at heq ⊢
      exact ⟨fun he ↦ (heq.mp (Or.inr he)).resolve_left fun hsu ↦ hne₁ (hsu ▸ he),
        fun he ↦ (heq.mpr (Or.inr he)).resolve_left fun hsu ↦ hne₂ (hsu ▸ he)⟩

/-- Under strictly positive edge weights, distinct simple-path passage times imply uniqueness of
finite geodesics between every pair of vertices. -/
theorem HasFppUniqueSimplePathTimes.hasFppUniqueGeodesics {G : SimpleGraph V} {τ : V → V → ℝ}
    (huniq : HasFppUniqueSimplePathTimes G τ) (hpos : ∀ ⦃x y⦄, G.Adj x y → 0 < τ x y) :
    HasFppUniqueGeodesics G τ := fun _ _ p₁ p₂ hp₁ hp₂ ↦ by
  by_contra hne
  exact huniq p₁ p₂ (hp₁.isPath hpos) (hp₂.isPath hpos)
    (fun heq ↦ hne (eq_of_isPath_of_edgeSet_eq (hp₁.isPath hpos) (hp₂.isPath hpos) heq))
    (hp₁.trans hp₂.symm)

/-- The finite walk segment `Γ(a) → Γ(a + 1) → ⋯ → Γ(b)` extracted from a ray `Γ : G.Ray` for
`a ≤ b`. -/
def fppRaySegment {G : SimpleGraph V} (Γ : G.Ray) : ∀ (a b : ℕ), a ≤ b → G.Walk (Γ.1 a) (Γ.1 b)
  | a, b, h =>
    if hab : a = b then
      .copy .nil rfl (congrArg Γ.1 hab)
    else
      have hlt : a < b := lt_of_le_of_ne h hab
      .cons (Γ.adj a) (fppRaySegment Γ (a + 1) b hlt)
termination_by a b _ => b - a

@[simp]
lemma fppRaySegment_self {G : SimpleGraph V} (Γ : G.Ray) (a : ℕ) :
    fppRaySegment Γ a a le_rfl = .nil := by
  rw [fppRaySegment]; simp

lemma fppRaySegment_succ_left {G : SimpleGraph V} (Γ : G.Ray) {a b : ℕ} (h : a < b) :
    fppRaySegment Γ a b h.le = .cons (Γ.adj a) (fppRaySegment Γ (a + 1) b h) := by
  conv_lhs => rw [fppRaySegment]
  simp [h.ne]

lemma fppRaySegment_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (Γ : G.Ray) :
    ∀ {a b : ℕ} (h : a ≤ b),
      fppRaySegment (e.mapRay Γ) a b h = (fppRaySegment Γ a b h).map e.toHom := by
  intro a b h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  induction k generalizing a b with
  | zero =>
    have hab : a = b := by omega
    subst hab
    simp
  | succ k ih =>
    have hlt : a < b := by omega
    rw [fppRaySegment_succ_left _ hlt, fppRaySegment_succ_left _ hlt, SimpleGraph.Walk.map_cons]
    congr 1
    exact ih hlt (by omega)

/-- A ray `Γ : G.Ray` is a semi-infinite FPP geodesic if every finite subsegment of `Γ` is a
point-to-point geodesic. -/
@[expose]
def IsFppRayGeodesic {G : SimpleGraph V} (τ : V → V → ℝ) (Γ : G.Ray) : Prop :=
  ∀ ⦃a b : ℕ⦄ (h : a ≤ b), IsFppGeodesic τ (fppRaySegment Γ a b h)

@[grind =]
lemma isFppRayGeodesic_iff {G : SimpleGraph V} (τ : V → V → ℝ) (Γ : G.Ray) :
    IsFppRayGeodesic τ Γ ↔ ∀ ⦃a b : ℕ⦄ (h : a ≤ b), IsFppGeodesic τ (fppRaySegment Γ a b h) :=
  Iff.rfl

/-- Transport of `IsFppRayGeodesic` along a graph isomorphism preserving edge weights. -/
theorem IsFppRayGeodesic.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {τG : V → V → ℝ} {τH : W → W → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → τH (e x) (e y) = τG x y)
    {Γ : G.Ray} (hgeo : IsFppRayGeodesic τG Γ) :
    IsFppRayGeodesic τH (e.mapRay Γ) := fun a b h ↦ by
  rw [isFppGeodesic_iff]
  calc fppWalkTime τH (fppRaySegment (e.mapRay Γ) a b h)
      = fppWalkTime τH ((fppRaySegment Γ a b h).map e.toHom) :=
        congrArg (fppWalkTime τH) (fppRaySegment_map_iso e Γ h)
    _ = fppWalkTime τG (fppRaySegment Γ a b h) := fppWalkTime_map_iso e hτ _
    _ = fppDist G τG (Γ.1 a) (Γ.1 b) := hgeo h
    _ = fppDist H τH ((e.mapRay Γ).1 a) ((e.mapRay Γ).1 b) := (fppDist_map_iso e hτ _ _).symm

/-- Two rays `Γ₁, Γ₂ : G.Ray` coalesce if they agree after finite index shifts. -/
@[expose]
def FppRayCoalesce {G : SimpleGraph V} (Γ₁ Γ₂ : G.Ray) : Prop :=
  ∃ m₁ m₂ : ℕ, ∀ k : ℕ, Γ₁.1 (m₁ + k) = Γ₂.1 (m₂ + k)

@[grind =]
lemma fppRayCoalesce_iff {G : SimpleGraph V} (Γ₁ Γ₂ : G.Ray) :
    FppRayCoalesce Γ₁ Γ₂ ↔ ∃ m₁ m₂ : ℕ, ∀ k : ℕ, Γ₁.1 (m₁ + k) = Γ₂.1 (m₂ + k) := Iff.rfl

lemma FppRayCoalesce.refl {G : SimpleGraph V} (Γ : G.Ray) : FppRayCoalesce Γ Γ :=
  ⟨0, 0, fun _ ↦ rfl⟩

lemma FppRayCoalesce.symm {G : SimpleGraph V} {Γ₁ Γ₂ : G.Ray} (h : FppRayCoalesce Γ₁ Γ₂) :
    FppRayCoalesce Γ₂ Γ₁ :=
  let ⟨m₁, m₂, hm⟩ := h; ⟨m₂, m₁, fun k ↦ (hm k).symm⟩

lemma FppRayCoalesce.trans {G : SimpleGraph V} {Γ₁ Γ₂ Γ₃ : G.Ray}
    (h₁₂ : FppRayCoalesce Γ₁ Γ₂) (h₂₃ : FppRayCoalesce Γ₂ Γ₃) : FppRayCoalesce Γ₁ Γ₃ := by
  rcases h₁₂ with ⟨m₁, m₂, h₁⟩; rcases h₂₃ with ⟨n₂, n₃, h₂⟩
  exact ⟨m₁ + n₂, n₃ + m₂, fun k ↦ by
    rw [add_assoc, h₁ (n₂ + k), ← add_assoc, add_comm m₂ n₂, add_assoc, h₂ (m₂ + k), add_assoc]⟩

lemma fppRayCoalesce_map_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (Γ₁ Γ₂ : G.Ray) :
    FppRayCoalesce (e.mapRay Γ₁) (e.mapRay Γ₂) ↔ FppRayCoalesce Γ₁ Γ₂ := by
  simp [FppRayCoalesce, e.injective.eq_iff]

end PassageTimesAndGeodesics

/-! ### 3. Asymptotic Directions, Time Constants, Limit Shapes, and Exposed Facets -/

section LimitShapesAndFacets

/-- Radial projection $x \mapsto \mathrm{emb}(x) / \|\mathrm{emb}(x)\|_2 \in \mathbb{R}^2$
(mapping $0 \mapsto 0$ when $\mathrm{emb}(x) = 0$). -/
noncomputable def fppNormalize {V : Type*} (emb : V → EuclideanSpace ℝ (Fin 2)) (x : V) :
    EuclideanSpace ℝ (Fin 2) :=
  (‖emb x‖)⁻¹ • emb x

lemma fppNormalize_def {V : Type*} (emb : V → EuclideanSpace ℝ (Fin 2)) (x : V) :
    fppNormalize emb x = (‖emb x‖)⁻¹ • emb x := by rfl

lemma norm_fppNormalize_eq_one {V : Type*} {emb : V → EuclideanSpace ℝ (Fin 2)} {x : V}
    (hx : emb x ≠ 0) : ‖fppNormalize emb x‖ = 1 := by
  rw [fppNormalize_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Asymptotic direction set $\mathrm{Dir}(\Gamma) \subseteq S^1$ of a ray `Γ : G.Ray`, defined as
the set of cluster points of `n ↦ fppNormalize emb (Γ n)` as $n \to \infty$. -/
def fppRayDir {V : Type*} {G : SimpleGraph V} (emb : V → EuclideanSpace ℝ (Fin 2)) (Γ : G.Ray) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | MapClusterPt u atTop (fun n ↦ fppNormalize emb (Γ.1 n))}

@[simp, grind =]
lemma mem_fppRayDir_iff {V : Type*} {G : SimpleGraph V} (emb : V → EuclideanSpace ℝ (Fin 2))
    (Γ : G.Ray) (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ fppRayDir emb Γ ↔ MapClusterPt u atTop (fun n ↦ fppNormalize emb (Γ.1 n)) := Iff.rfl

lemma fppRayDir_eq_singleton_of_tendsto {V : Type*} {G : SimpleGraph V}
    {emb : V → EuclideanSpace ℝ (Fin 2)} {Γ : G.Ray} {u : EuclideanSpace ℝ (Fin 2)}
    (h : Tendsto (fun n ↦ fppNormalize emb (Γ.1 n)) atTop (nhds u)) :
    fppRayDir emb Γ = {u} := by
  ext v; simp only [mem_fppRayDir_iff, mem_singleton_iff]
  exact ⟨fun hv ↦ eq_of_nhds_neBot (ClusterPt.mono hv h), fun hv ↦ hv ▸ h.mapClusterPt⟩

lemma fppRayDir_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {embG : V → EuclideanSpace ℝ (Fin 2)} {embH : W → EuclideanSpace ℝ (Fin 2)}
    (hemb : ∀ x, embH (e x) = embG x) (Γ : G.Ray) :
    fppRayDir embH (e.mapRay Γ) = fppRayDir embG Γ := by
  ext u
  simp [fppNormalize_def, hemb]

/-- Predicate that $\mu : \mathbb{R}^2 \to \mathbb{R}$ is the asymptotic time constant of `(G, τ)`
along an additive planar embedding `emb : V →+ EuclideanSpace ℝ (Fin 2)`:
$\lim_{n \to \infty} T(0, n x) / n = \mu(\mathrm{emb}(x))$ for every $x \in V$. -/
@[expose]
def HasFppTimeConstant {V : Type*} [AddCommGroup V] (G : SimpleGraph V)
    (emb : V →+ EuclideanSpace ℝ (Fin 2)) (τ : V → V → ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ x : V, Tendsto (fun n : ℕ ↦ fppDist G τ 0 ((n : ℤ) • x) / (n : ℝ))
    atTop (nhds (μ (emb x)))

@[grind =]
lemma hasFppTimeConstant_iff {V : Type*} [AddCommGroup V] (G : SimpleGraph V)
    (emb : V →+ EuclideanSpace ℝ (Fin 2)) (τ : V → V → ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasFppTimeConstant G emb τ μ ↔
      ∀ x : V, Tendsto (fun n : ℕ ↦ fppDist G τ 0 ((n : ℤ) • x) / (n : ℝ))
        atTop (nhds (μ (emb x))) := Iff.rfl

lemma HasFppTimeConstant.map_iso {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hadd : ∀ x y, e (x + y) = e x + e y)
    {embG : V →+ EuclideanSpace ℝ (Fin 2)} {embH : W →+ EuclideanSpace ℝ (Fin 2)}
    (hemb : ∀ x, embH (e x) = embG x)
    {τG : V → V → ℝ} {τH : W → W → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → τH (e x) (e y) = τG x y)
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (htc : HasFppTimeConstant H embH τH μ) :
    HasFppTimeConstant G embG τG μ := fun x ↦ by
  let eAdd : V →+ W := AddMonoidHom.mk' e hadd
  have he0 : e 0 = 0 := eAdd.map_zero
  have hez (n : ℤ) : e (n • x) = n • e x := map_zsmul eAdd n x
  have h := htc (e x)
  rw [hemb x] at h
  refine h.congr fun n ↦ ?_
  rw [← he0, ← hez, fppDist_map_iso e hτ]

/-- The FPP limit shape $\mathcal{B}_\mu = \{v \in \mathbb{R}^2 : \mu(v) \le 1\}$. -/
def fppLimitShape (μ : EuclideanSpace ℝ (Fin 2) → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | μ v ≤ 1}

/-- The FPP limit-shape boundary $\partial\mathcal{B}_\mu = \{v \in \mathbb{R}^2 : \mu(v) = 1\}$. -/
def fppLimitShapeBoundary (μ : EuclideanSpace ℝ (Fin 2) → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | μ v = 1}

@[simp, grind =]
lemma mem_fppLimitShape_iff (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ fppLimitShape μ ↔ μ v ≤ 1 := Iff.rfl

@[simp, grind =]
lemma mem_fppLimitShapeBoundary_iff (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : v ∈ fppLimitShapeBoundary μ ↔ μ v = 1 := Iff.rfl

lemma fppLimitShapeBoundary_subset_fppLimitShape (μ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fppLimitShapeBoundary μ ⊆ fppLimitShape μ := fun _ hv ↦ le_of_eq hv

/-- Seminorm axioms on the asymptotic time constant $\mu : \mathbb{R}^2 \to \mathbb{R}$:
continuity, absolute homogeneity $\mu(c v) = |c| \mu(v)$, and subadditivity. -/
@[expose]
def IsFppSeminorm (μ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  Continuous μ ∧
    (∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)), μ (c • v) = |c| * μ v) ∧
    ∀ u v : EuclideanSpace ℝ (Fin 2), μ (u + v) ≤ μ u + μ v

@[grind =]
lemma isFppSeminorm_iff (μ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsFppSeminorm μ ↔
      Continuous μ ∧
        (∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)), μ (c • v) = |c| * μ v) ∧
        ∀ u v : EuclideanSpace ℝ (Fin 2), μ (u + v) ≤ μ u + μ v := Iff.rfl

lemma IsFppSeminorm.map_zero {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : IsFppSeminorm μ) :
    μ 0 = 0 := by
  have := hμ.2.1 0 0
  simpa using this

/-- Every FPP seminorm `μ` packages into a Mathlib `Seminorm ℝ (EuclideanSpace ℝ (Fin 2))`. -/
def IsFppSeminorm.toSeminorm {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : IsFppSeminorm μ) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun := μ
  map_zero' := hμ.map_zero
  add_le' := hμ.2.2
  neg' v := by simpa using hμ.2.1 (-1) v
  smul' c v := by simpa [Real.norm_eq_abs] using hμ.2.1 c v

@[simp, grind =]
lemma IsFppSeminorm.toSeminorm_apply {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : IsFppSeminorm μ)
    (v : EuclideanSpace ℝ (Fin 2)) : hμ.toSeminorm v = μ v := by rfl

lemma IsFppSeminorm.nonneg {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : IsFppSeminorm μ)
    (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ μ v :=
  apply_nonneg hμ.toSeminorm v

/-- Strict positivity of $\mu$ away from the origin (compactness/boundedness of $\mathcal{B}_\mu$).
-/
@[expose]
def HasFppPositiveTimeConstant (μ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < μ v

@[grind =]
lemma hasFppPositiveTimeConstant_iff (μ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasFppPositiveTimeConstant μ ↔ ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < μ v := Iff.rfl

/-- Every FPP seminorm defines a convex limit shape $\mathcal{B}_\mu$. -/
theorem IsFppSeminorm.convex_fppLimitShape {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hμ : IsFppSeminorm μ) :
    Convex ℝ (fppLimitShape μ) := fun u hu v hv a b ha hb hab ↦ by
  rw [mem_fppLimitShape_iff] at hu hv ⊢
  calc μ (a • u + b • v)
      ≤ μ (a • u) + μ (b • v) := hμ.2.2 _ _
    _ = a * μ u + b * μ v := by rw [hμ.2.1, hμ.2.1, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
    _ = 1 := by linarith

/-- Predicate that $F \subseteq \mathbb{R}^2$ is an exposed non-degenerate flat facet of
$\mathcal{B}_\mu$ supported by the linear functional $\rho : \mathbb{R}^2 \to \mathbb{R}$:
$F = \{v \in \mathcal{B}_\mu : \rho(v) = 1\}$, $\rho(v) \le 1$ on all of $\mathcal{B}_\mu$, and
$F$ contains at least two distinct points (so $F$ is a genuine flat boundary edge rather than a
single exposed corner). -/
@[expose]
def IsFppExposedFacet (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (F : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  F = {v ∈ fppLimitShape μ | ρ v = 1} ∧
    (∀ v ∈ fppLimitShape μ, ρ v ≤ 1) ∧
    ∃ v₁ ∈ F, ∃ v₂ ∈ F, v₁ ≠ v₂

@[grind =]
lemma isFppExposedFacet_iff (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (F : Set (EuclideanSpace ℝ (Fin 2))) :
    IsFppExposedFacet μ ρ F ↔
      F = {v ∈ fppLimitShape μ | ρ v = 1} ∧
        (∀ v ∈ fppLimitShape μ, ρ v ≤ 1) ∧
        ∃ v₁ ∈ F, ∃ v₂ ∈ F, v₁ ≠ v₂ := Iff.rfl

/-- Every point of an exposed facet is nonzero and therefore has strictly positive Euclidean norm.
-/
theorem IsFppExposedFacet.pos_norm {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsFppExposedFacet μ ρ F) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ F) :
    0 < ‖v‖ := by
  rw [hF.1] at hv
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have h1 := hv.2
  rw [h0, map_zero] at h1
  norm_num at h1

/-- Under `IsFppSeminorm μ`, every exposed facet of $\mathcal{B}_\mu$ lies on the boundary
$\partial\mathcal{B}_\mu = \{v : \mu(v) = 1\}$. -/
theorem IsFppExposedFacet.subset_boundary {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hμ : IsFppSeminorm μ) {ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : IsFppExposedFacet μ ρ F) :
    F ⊆ fppLimitShapeBoundary μ := fun v hv ↦ by
  have hv' : μ v ≤ 1 ∧ ρ v = 1 := by rwa [hF.1] at hv
  rw [mem_fppLimitShapeBoundary_iff]
  refine le_antisymm hv'.1 ?_
  by_contra hlt
  push Not at hlt
  by_cases hpos : 0 < μ v
  · have hmem : ((μ v)⁻¹ • v) ∈ fppLimitShape μ := by
      rw [mem_fppLimitShape_iff, hμ.2.1, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hle := hF.2.1 _ hmem
    rw [map_smul, smul_eq_mul, hv'.2, mul_one] at hle
    have hgt : 1 < (μ v)⁻¹ := (one_lt_inv₀ hpos).mpr hlt
    linarith
  · have hmem : ((2 : ℝ) • v) ∈ fppLimitShape μ := by
      rw [mem_fppLimitShape_iff, hμ.2.1, abs_of_pos two_pos]
      linarith
    have hle := hF.2.1 _ hmem
    rw [map_smul, smul_eq_mul, hv'.2, mul_one] at hle
    linarith

/-- Every exposed facet of a convex limit shape $\mathcal{B}_\mu$ is convex. -/
theorem IsFppExposedFacet.convex {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : IsFppSeminorm μ)
    {ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsFppExposedFacet μ ρ F) : Convex ℝ F := by
  rw [hF.1]
  intro u hu v hv a b ha hb hab
  refine ⟨hμ.convex_fppLimitShape hu.1 hv.1 ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu.2, hv.2, mul_one, mul_one, hab]

end LimitShapesAndFacets

/-! ### 4. Busemann Functions, Linear Asymptotics, and Coalescence Uniqueness -/

section BusemannFunctions

/-- Predicate that the Busemann difference $T(x, \Gamma(n)) - T(y, \Gamma(n))$ converges to $b$
as $n \to \infty$. -/
@[expose]
def HasFppBusemannLimit {V : Type*} (G : SimpleGraph V) (τ : V → V → ℝ) (Γ : G.Ray)
    (x y : V) (b : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ fppDist G τ x (Γ.1 n) - fppDist G τ y (Γ.1 n)) atTop (nhds b)

@[grind =]
lemma hasFppBusemannLimit_iff {V : Type*} (G : SimpleGraph V) (τ : V → V → ℝ) (Γ : G.Ray)
    (x y : V) (b : ℝ) :
    HasFppBusemannLimit G τ Γ x y b ↔
      Tendsto (fun n : ℕ ↦ fppDist G τ x (Γ.1 n) - fppDist G τ y (Γ.1 n)) atTop (nhds b) :=
  Iff.rfl

/-- Busemann function $B_\Gamma(x, y) = \lim_{n \to \infty} (T(x, \Gamma(n)) - T(y, \Gamma(n)))$. -/
noncomputable def fppBusemann {V : Type*} (G : SimpleGraph V) (τ : V → V → ℝ) (Γ : G.Ray)
    (x y : V) : ℝ :=
  limUnder atTop fun n : ℕ ↦ fppDist G τ x (Γ.1 n) - fppDist G τ y (Γ.1 n)

lemma HasFppBusemannLimit.fppBusemann_eq {V : Type*} {G : SimpleGraph V} {τ : V → V → ℝ}
    {Γ : G.Ray} {x y : V} {b : ℝ} (h : HasFppBusemannLimit G τ Γ x y b) :
    fppBusemann G τ Γ x y = b :=
  h.limUnder_eq

/-- Asymptotic linearity of the Busemann function $B_\Gamma$ to a planar linear functional $\rho$:
all Busemann limits exist and $|B_\Gamma(0, x) - \rho(\mathrm{emb}(x))| = o(\|\mathrm{emb}(x)\|_2)$
as $\|\mathrm{emb}(x)\|_2 \to \infty$. -/
@[expose]
def HasFppLinearBusemann {V : Type*} [Zero V] (G : SimpleGraph V)
    (emb : V → EuclideanSpace ℝ (Fin 2)) (τ : V → V → ℝ) (Γ : G.Ray)
    (ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y : V, ∃ b : ℝ, HasFppBusemannLimit G τ Γ x y b) ∧
    ∀ ε > 0, ∃ R : ℝ, ∀ x : V, R ≤ ‖emb x‖ → |fppBusemann G τ Γ 0 x - ρ (emb x)| ≤ ε * ‖emb x‖

@[grind =]
lemma hasFppLinearBusemann_iff {V : Type*} [Zero V] (G : SimpleGraph V)
    (emb : V → EuclideanSpace ℝ (Fin 2)) (τ : V → V → ℝ) (Γ : G.Ray)
    (ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :
    HasFppLinearBusemann G emb τ Γ ρ ↔
      (∀ x y : V, ∃ b : ℝ, HasFppBusemannLimit G τ Γ x y b) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ x : V, R ≤ ‖emb x‖ →
          |fppBusemann G τ Γ 0 x - ρ (emb x)| ≤ ε * ‖emb x‖ := Iff.rfl

lemma FppRayCoalesce.hasFppBusemannLimit {V : Type*} {G : SimpleGraph V} {τ : V → V → ℝ}
    {Γ₁ Γ₂ : G.Ray} {x y : V} {b : ℝ} (hcoal : FppRayCoalesce Γ₁ Γ₂)
    (hb : HasFppBusemannLimit G τ Γ₁ x y b) :
    HasFppBusemannLimit G τ Γ₂ x y b := by
  rcases hcoal with ⟨m₁, m₂, h⟩
  rw [hasFppBusemannLimit_iff] at hb ⊢
  rw [← tendsto_add_atTop_iff_nat m₂]
  refine ((tendsto_add_atTop_iff_nat m₁).mpr hb).congr fun k ↦ ?_
  rw [add_comm k m₁, add_comm k m₂, h k]

/-- Coalescing rays share the same linear Busemann functional. -/
theorem FppRayCoalesce.hasFppLinearBusemann {V : Type*} [Zero V] {G : SimpleGraph V}
    {emb : V → EuclideanSpace ℝ (Fin 2)} {τ : V → V → ℝ} {Γ₁ Γ₂ : G.Ray}
    {ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} (hcoal : FppRayCoalesce Γ₁ Γ₂)
    (h₁ : HasFppLinearBusemann G emb τ Γ₁ ρ) :
    HasFppLinearBusemann G emb τ Γ₂ ρ :=
  ⟨fun x y ↦ let ⟨b, hb⟩ := h₁.1 x y; ⟨b, hcoal.hasFppBusemannLimit hb⟩, fun ε hε ↦
    let ⟨R, hR⟩ := h₁.2 ε hε
    ⟨R, fun x hx ↦ by
      rcases h₁.1 0 x with ⟨b, hb⟩
      rw [(hcoal.hasFppBusemannLimit hb).fppBusemann_eq, ← hb.fppBusemann_eq]
      exact hR x hx⟩⟩

lemma HasFppLinearBusemann.map_iso {V W : Type*} [Zero V] [Zero W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (he0 : e 0 = 0)
    {embG : V → EuclideanSpace ℝ (Fin 2)} {embH : W → EuclideanSpace ℝ (Fin 2)}
    (hemb : ∀ x, embH (e x) = embG x)
    {τG : V → V → ℝ} {τH : W → W → ℝ}
    (hτ : ∀ ⦃x y⦄, G.Adj x y → τH (e x) (e y) = τG x y)
    {Γ : G.Ray} {ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (hbus : HasFppLinearBusemann G embG τG Γ ρ) :
    HasFppLinearBusemann H embH τH (e.mapRay Γ) ρ := by
  have hlim (x y : W) : ∃ b : ℝ, HasFppBusemannLimit H τH (e.mapRay Γ) x y b := by
    rcases hbus.1 (e.symm x) (e.symm y) with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [hasFppBusemannLimit_iff] at hb ⊢
    refine hb.congr fun n ↦ ?_
    simp only [SimpleGraph.Iso.mapRay_apply, ← fppDist_map_iso e hτ (e.symm x) (Γ.1 n),
      ← fppDist_map_iso e hτ (e.symm y) (Γ.1 n), e.apply_symm_apply]
  refine ⟨hlim, fun ε hε ↦ ?_⟩
  rcases hbus.2 ε hε with ⟨R, hR⟩
  refine ⟨R, fun y hy ↦ ?_⟩
  have hy_eq : embG (e.symm y) = embH y := by rw [← hemb (e.symm y), e.apply_symm_apply]
  rcases hbus.1 0 (e.symm y) with ⟨b, hb⟩
  have hbH : HasFppBusemannLimit H τH (e.mapRay Γ) 0 y b := by
    rw [hasFppBusemannLimit_iff] at hb ⊢
    refine hb.congr fun n ↦ ?_
    simp only [SimpleGraph.Iso.mapRay_apply, ← fppDist_map_iso e hτ 0 (Γ.1 n),
      ← fppDist_map_iso e hτ (e.symm y) (Γ.1 n), he0, e.apply_symm_apply]
  rw [hbH.fppBusemann_eq, ← hb.fppBusemann_eq, ← hy_eq]
  exact hR (e.symm y) (by rwa [hy_eq])

/-- Whenever `emb : V →+ EuclideanSpace ℝ (Fin 2)` contains elements spanning the standard basis of
$\mathbb{R}^2$, the linear functional associated to a ray by `HasFppLinearBusemann` is unique. -/
theorem HasFppLinearBusemann.eq_of_span_basis {V : Type*} [AddCommGroup V]
    {G : SimpleGraph V} {emb : V →+ EuclideanSpace ℝ (Fin 2)}
    (he₁ : ∃ x₁ : V, emb x₁ = fppPlanePt 1 0) (he₂ : ∃ x₂ : V, emb x₂ = fppPlanePt 0 1)
    {τ : V → V → ℝ} {Γ : G.Ray} {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (h₁ : HasFppLinearBusemann G emb τ Γ ρ₁) (h₂ : HasFppLinearBusemann G emb τ Γ ρ₂) :
    ρ₁ = ρ₂ := by
  have hlat (x : V) (hx : emb x ≠ 0) : ρ₁ (emb x) = ρ₂ (emb x) := by
    by_contra hne
    have hnorm : 0 < ‖emb x‖ := norm_pos_iff.mpr hx
    have hdiff : 0 < |ρ₁ (emb x) - ρ₂ (emb x)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let ε := |ρ₁ (emb x) - ρ₂ (emb x)| / (3 * ‖emb x‖)
    rcases h₁.2 ε (by positivity) with ⟨R₁, hR₁⟩
    rcases h₂.2 ε (by positivity) with ⟨R₂, hR₂⟩
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (max (max R₁ R₂ / ‖emb x‖) 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right _ 1) hn)
    have hnR : max R₁ R₂ ≤ (n : ℝ) * ‖emb x‖ :=
      (div_le_iff₀ hnorm).mp (lt_of_le_of_lt (le_max_left _ 1) hn).le
    have hnx : emb ((n : ℤ) • x) = (n : ℝ) • emb x := by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
    have hnorm_nx : ‖emb ((n : ℤ) • x)‖ = (n : ℝ) * ‖emb x‖ := by
      rw [hnx, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]
    have hb₁ := hR₁ ((n : ℤ) • x) (by rw [hnorm_nx]; exact le_trans (le_max_left R₁ R₂) hnR)
    have hb₂ := hR₂ ((n : ℤ) • x) (by rw [hnorm_nx]; exact le_trans (le_max_right R₁ R₂) hnR)
    rw [hnorm_nx, hnx, map_smul, smul_eq_mul] at hb₁ hb₂
    have htri : (n : ℝ) * |ρ₁ (emb x) - ρ₂ (emb x)| ≤
        |fppBusemann G τ Γ 0 ((n : ℤ) • x) - (n : ℝ) * ρ₁ (emb x)| +
          |fppBusemann G τ Γ 0 ((n : ℤ) • x) - (n : ℝ) * ρ₂ (emb x)| := by
      have habs : |(fppBusemann G τ Γ 0 ((n : ℤ) • x) - (n : ℝ) * ρ₁ (emb x)) -
          (fppBusemann G τ Γ 0 ((n : ℤ) • x) - (n : ℝ) * ρ₂ (emb x))| =
          (n : ℝ) * |ρ₁ (emb x) - ρ₂ (emb x)| := by
        rw [show (fppBusemann G τ Γ 0 ((n : ℤ) • x) - (n : ℝ) * ρ₁ (emb x)) -
            (fppBusemann G τ Γ 0 ((n : ℤ) • x) - (n : ℝ) * ρ₂ (emb x)) =
            -((n : ℝ) * (ρ₁ (emb x) - ρ₂ (emb x))) by ring,
          abs_neg, abs_mul, abs_of_pos hn_pos]
      rw [← habs]; exact abs_sub _ _
    have h2ε : ε * ((n : ℝ) * ‖emb x‖) + ε * ((n : ℝ) * ‖emb x‖) =
        (2 / 3) * ((n : ℝ) * |ρ₁ (emb x) - ρ₂ (emb x)|) := by
      dsimp [ε]; field_simp [hnorm.ne']; ring
    nlinarith
  rcases he₁ with ⟨x₁, hx₁⟩
  rcases he₂ with ⟨x₂, hx₂⟩
  have h10 : fppPlanePt 1 0 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at this
  have h01 : fppPlanePt 0 1 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp at this
  have hb₁ := hlat x₁ (hx₁.symm ▸ h10)
  have hb₂ := hlat x₂ (hx₂.symm ▸ h01)
  rw [hx₁] at hb₁; rw [hx₂] at hb₂
  ext v
  have hv : v = v 0 • fppPlanePt 1 0 + v 1 • fppPlanePt 0 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hb₁, hb₂]

/-- Uniqueness of the linear Busemann functional on `Fin 2 → ℤ` via `intPlane`. -/
theorem HasFppLinearBusemann.eq_of_intPlane {G : SimpleGraph (Fin 2 → ℤ)}
    {τ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ} {Γ : G.Ray}
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (h₁ : HasFppLinearBusemann G intPlane τ Γ ρ₁)
    (h₂ : HasFppLinearBusemann G intPlane τ Γ ρ₂) : ρ₁ = ρ₂ :=
  h₁.eq_of_span_basis
    ⟨![1, 0], by ext i; fin_cases i <;> simp⟩
    ⟨![0, 1], by ext i; fin_cases i <;> simp⟩
    h₂

/-- Rays on `Fin 2 → ℤ` with distinct linear Busemann functionals are distinct. -/
theorem ne_of_hasFppLinearBusemann_intPlane {G : SimpleGraph (Fin 2 → ℤ)}
    {τ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ} {Γ₁ Γ₂ : G.Ray}
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (h₁ : HasFppLinearBusemann G intPlane τ Γ₁ ρ₁)
    (h₂ : HasFppLinearBusemann G intPlane τ Γ₂ ρ₂) (hne : ρ₁ ≠ ρ₂) : Γ₁ ≠ Γ₂ := by
  rintro rfl; exact hne (h₁.eq_of_intPlane h₂)

/-- Rays on `Fin 2 → ℤ` with distinct linear Busemann functionals cannot coalesce. -/
theorem not_fppRayCoalesce_of_hasFppLinearBusemann_intPlane {G : SimpleGraph (Fin 2 → ℤ)}
    {τ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ} {Γ₁ Γ₂ : G.Ray}
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (h₁ : HasFppLinearBusemann G intPlane τ Γ₁ ρ₁)
    (h₂ : HasFppLinearBusemann G intPlane τ Γ₂ ρ₂) (hne : ρ₁ ≠ ρ₂) :
    ¬ FppRayCoalesce Γ₁ Γ₂ :=
  fun hcoal ↦ hne ((hcoal.hasFppLinearBusemann h₁).eq_of_intPlane h₂)

end BusemannFunctions

/-! ### 5. Ergodic, Moment, Symmetry, and Upward Finite-Energy Conditions -/

section StochasticConditions

/-- Shift equivariance coupling a sample-space translation action `shift` directly to random edge
weights `τ`: shifting `ω` by `v` translates edge weights by `v`. -/
@[expose]
def IsFppShiftEquivariant {Ω V : Type*} [Add V] (G : SimpleGraph V) (shift : V → Ω → Ω)
    (τ : Ω → V → V → ℝ) : Prop :=
  ∀ (v : V) (ω : Ω) ⦃x y : V⦄, G.Adj x y → τ (shift v ω) x y = τ ω (x + v) (y + v)

@[grind =]
lemma isFppShiftEquivariant_iff {Ω V : Type*} [Add V] (G : SimpleGraph V) (shift : V → Ω → Ω)
    (τ : Ω → V → V → ℝ) :
    IsFppShiftEquivariant G shift τ ↔
      ∀ (v : V) (ω : Ω) ⦃x y : V⦄, G.Adj x y → τ (shift v ω) x y = τ ω (x + v) (y + v) := Iff.rfl

/-- Symmetry equivariance coupling a sample-space automorphism action `sym` directly to random edge
weights `τ`. -/
@[expose]
def IsFppSymmetryEquivariant {Ω V : Type*} (G : SimpleGraph V) (sym : (G ≃g G) → Ω → Ω)
    (τ : Ω → V → V → ℝ) : Prop :=
  ∀ (g : G ≃g G) (ω : Ω) ⦃x y : V⦄, G.Adj x y → τ (sym g ω) x y = τ ω (g x) (g y)

@[grind =]
lemma isFppSymmetryEquivariant_iff {Ω V : Type*} (G : SimpleGraph V) (sym : (G ≃g G) → Ω → Ω)
    (τ : Ω → V → V → ℝ) :
    IsFppSymmetryEquivariant G sym τ ↔
      ∀ (g : G ≃g G) (ω : Ω) ⦃x y : V⦄, G.Adj x y → τ (sym g ω) x y = τ ω (g x) (g y) := Iff.rfl

variable {Ω V : Type*} [MeasurableSpace Ω]

/-- Ergodicity of a probability measure `P` under a lattice translation action `shift : V → Ω → Ω`.
-/
@[expose]
def IsFppTranslationErgodic (P : Measure Ω) (shift : V → Ω → Ω) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ v : V, MeasurePreserving (shift v) P P) ∧
    ∀ ⦃A : Set Ω⦄, MeasurableSet A → (∀ v : V, shift v ⁻¹' A = A) → P A = 0 ∨ P Aᶜ = 0

@[grind =]
lemma isFppTranslationErgodic_iff (P : Measure Ω) (shift : V → Ω → Ω) :
    IsFppTranslationErgodic P shift ↔
      IsProbabilityMeasure P ∧
        (∀ v : V, MeasurePreserving (shift v) P P) ∧
        ∀ ⦃A : Set Ω⦄, MeasurableSet A → (∀ v : V, shift v ⁻¹' A = A) → P A = 0 ∨ P Aᶜ = 0 :=
  Iff.rfl

/-- Finite moment strictly above order `p` on random edge passage times: there exists
$\varepsilon > 0$ such that $|\tau(x, y)|^{p + \varepsilon}$ is `P`-integrable on every edge
$\{x, y\}$ of `G`. -/
@[expose]
def HasFppFiniteMomentGt (P : Measure Ω) (G : SimpleGraph V) (τ : Ω → V → V → ℝ)
    (p : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x y : V, G.Adj x y → Integrable (fun ω ↦ |τ ω x y| ^ (p + ε)) P

@[grind =]
lemma hasFppFiniteMomentGt_iff (P : Measure Ω) (G : SimpleGraph V) (τ : Ω → V → V → ℝ)
    (p : ℝ) :
    HasFppFiniteMomentGt P G τ p ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x y : V, G.Adj x y → Integrable (fun ω ↦ |τ ω x y| ^ (p + ε)) P :=
  Iff.rfl

/-- Stationary translation-ergodic, shift-equivariant random edge weights with a finite moment
strictly above order `p` (for $p = 2$, the planar shape-theorem moment condition of Cox–Durrett
and Boivin). -/
@[expose]
def IsFppErgodicFiniteMoment [Add V] (P : Measure Ω) (shift : V → Ω → Ω) (G : SimpleGraph V)
    (τ : Ω → V → V → ℝ) (p : ℝ) : Prop :=
  IsFppTranslationErgodic P shift ∧ IsFppShiftEquivariant G shift τ ∧
    HasFppFiniteMomentGt P G τ p

@[grind =]
lemma isFppErgodicFiniteMoment_iff [Add V] (P : Measure Ω) (shift : V → Ω → Ω) (G : SimpleGraph V)
    (τ : Ω → V → V → ℝ) (p : ℝ) :
    IsFppErgodicFiniteMoment P shift G τ p ↔
      IsFppTranslationErgodic P shift ∧ IsFppShiftEquivariant G shift τ ∧
        HasFppFiniteMomentGt P G τ p := Iff.rfl

/-- Measure-preserving invariance of `P` under an action `sym` of all graph automorphisms of `G`. -/
@[expose]
def IsFppSymmetryInvariant (P : Measure Ω) (G : SimpleGraph V) (sym : (G ≃g G) → Ω → Ω) : Prop :=
  ∀ g : G ≃g G, MeasurePreserving (sym g) P P

@[grind =]
lemma isFppSymmetryInvariant_iff (P : Measure Ω) (G : SimpleGraph V) (sym : (G ≃g G) → Ω → Ω) :
    IsFppSymmetryInvariant P G sym ↔ ∀ g : G ≃g G, MeasurePreserving (sym g) P P := Iff.rfl

/-- Almost-sure distinctness of simple-path passage times for differing undirected edge sets. -/
@[expose]
def HasFppUniqueSimplePathTimesAE (P : Measure Ω) (G : SimpleGraph V) (τ : Ω → V → V → ℝ) : Prop :=
  ∀ᵐ ω ∂P, HasFppUniqueSimplePathTimes G (τ ω)

@[grind =]
lemma hasFppUniqueSimplePathTimesAE_iff (P : Measure Ω) (G : SimpleGraph V) (τ : Ω → V → V → ℝ) :
    HasFppUniqueSimplePathTimesAE P G τ ↔ ∀ᵐ ω ∂P, HasFppUniqueSimplePathTimes G (τ ω) := Iff.rfl

/-- Predicate that a measurable event `B ⊆ Ω` depends only on random bond weights outside the
undirected edge `s(x, y)`. -/
@[expose]
def IsFppOffBondEvent (τ : Ω → V → V → ℝ) (x y : V) (B : Set Ω) : Prop :=
  MeasurableSet B ∧ ∀ ω₁ ω₂ : Ω,
    (∀ u v : V, s(u, v) ≠ s(x, y) → τ ω₁ u v = τ ω₂ u v) → (ω₁ ∈ B ↔ ω₂ ∈ B)

@[grind =]
lemma isFppOffBondEvent_iff (τ : Ω → V → V → ℝ) (x y : V) (B : Set Ω) :
    IsFppOffBondEvent τ x y B ↔
      MeasurableSet B ∧ ∀ ω₁ ω₂ : Ω,
        (∀ u v : V, s(u, v) ≠ s(x, y) → τ ω₁ u v = τ ω₂ u v) → (ω₁ ∈ B ↔ ω₂ ∈ B) := Iff.rfl

/-- Upward finite energy: whenever $P(\tau_e > t) > 0$, every positive-probability event $B$
measurable with respect to $\{\tau_f : f \ne e\}$ intersects $\{\tau_e > t\}$ in positive measure
(equivalent via Radon–Nikodym to $P(\tau_e > t \mid \tau_f, f \ne e) > 0$ a.s.). -/
@[expose]
def HasFppUpwardFiniteEnergy (P : Measure Ω) (G : SimpleGraph V) (τ : Ω → V → V → ℝ) : Prop :=
  ∀ x y : V, G.Adj x y → ∀ t : ℝ, P {ω | t < τ ω x y} ≠ 0 →
    ∀ B : Set Ω, IsFppOffBondEvent τ x y B → P B ≠ 0 → P ({ω | t < τ ω x y} ∩ B) ≠ 0

@[grind =]
lemma hasFppUpwardFiniteEnergy_iff (P : Measure Ω) (G : SimpleGraph V) (τ : Ω → V → V → ℝ) :
    HasFppUpwardFiniteEnergy P G τ ↔
      ∀ x y : V, G.Adj x y → ∀ t : ℝ, P {ω | t < τ ω x y} ≠ 0 →
        ∀ B : Set Ω, IsFppOffBondEvent τ x y B → P B ≠ 0 → P ({ω | t < τ ω x y} ∩ B) ≠ 0 :=
  Iff.rfl

/-- Lattice-symmetric, upward finite-energy FPP regularity: graph-automorphism invariance and
equivariance of `τ`, almost-sure distinctness of simple-path passage times, upward finite energy,
and a strictly positive time constant away from the origin. -/
@[expose]
def IsFppSymmetricFiniteEnergy (P : Measure Ω) (G : SimpleGraph V) (sym : (G ≃g G) → Ω → Ω)
    (τ : Ω → V → V → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsFppSymmetryInvariant P G sym ∧
    IsFppSymmetryEquivariant G sym τ ∧
    HasFppUniqueSimplePathTimesAE P G τ ∧
    HasFppUpwardFiniteEnergy P G τ ∧
    HasFppPositiveTimeConstant μ

@[grind =]
lemma isFppSymmetricFiniteEnergy_iff (P : Measure Ω) (G : SimpleGraph V) (sym : (G ≃g G) → Ω → Ω)
    (τ : Ω → V → V → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsFppSymmetricFiniteEnergy P G sym τ μ ↔
      IsFppSymmetryInvariant P G sym ∧
        IsFppSymmetryEquivariant G sym τ ∧
        HasFppUniqueSimplePathTimesAE P G τ ∧
        HasFppUpwardFiniteEnergy P G τ ∧
        HasFppPositiveTimeConstant μ := Iff.rfl

/-- Almost-sure uniqueness of finite geodesics under `IsFppSymmetricFiniteEnergy` and a.s. positive
edge weights. -/
theorem IsFppSymmetricFiniteEnergy.hasFppUniqueGeodesics_ae {P : Measure Ω} {G : SimpleGraph V}
    {sym : (G ≃g G) → Ω → Ω} {τ : Ω → V → V → ℝ} {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsym : IsFppSymmetricFiniteEnergy P G sym τ μ)
    (hpos : ∀ᵐ ω ∂P, ∀ ⦃x y⦄, G.Adj x y → 0 < τ ω x y) :
    ∀ᵐ ω ∂P, HasFppUniqueGeodesics G (τ ω) :=
  (hsym.2.2.1.and hpos).mono fun _ ⟨hu, hp⟩ ↦ hu.hasFppUniqueGeodesics hp

end StochasticConditions

end PaperLib.ProbabilityTheory
