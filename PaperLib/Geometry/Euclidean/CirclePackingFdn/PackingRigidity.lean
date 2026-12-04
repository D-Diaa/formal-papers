module

public import PaperLib.Geometry.Euclidean.CirclePackingFdn.RadiusAngleSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Discrete Maximum Principle and Uniqueness of Circle Packings

This module develops the discrete maximum principle, Thurston's Perron-type monotonicity,
openness, closedness, and uniqueness (up to positive scaling / similarity) for the angle-sum
map on finite triangulations.

## Main Definitions
* `PosRadius`: the cone of strictly positive radius assignments `r : V → ℝ`.
* `NormalizedPosRadius`: the open simplex of positive radius assignments summing to `1`.
* `IsZeroCurvature`: flatness (`T.angleSum r v = 2 * Real.pi`) on a set of vertices.
* `facesMeeting`: faces of `T` meeting a given vertex subset `A`.
* `ThurstonPolytope`: Thurston's open polytope of combinatorially admissible angle sums.

## Main Results
* `discrete_maximum_principle_local`: local comparison and neighbor-rigidity at a ratio maximum.
* `dirichlet_comparison_principle`: Dirichlet maximum principle with prescribed boundary radii.
* `unique_up_to_scale_of_angleSum_eq`: rigidity up to positive scaling for prescribed angle sums.
* `unique_zeroCurvature_up_to_scale` / `unique_dirichlet_zeroCurvature`: uniqueness of
  zero-curvature radius configurations.
* `perron_max_subpacking` / `existsUnique_vertex_radius_adjustment` / `perron_adjustment_mono`:
  Thurston's Perron subpacking lattice and monotone single-vertex relaxation.
* `angleSum_image_closed_in_thurstonPolytope`: relative closedness of the angle-sum image.
* `angleSum_image_open_in_hyperplane`: openness via the weighted graph Laplacian and the
  inverse function theorem.
* `angleSum_image_eq_thurstonPolytope` / `angleSum_bijOn_thurstonPolytope`: Thurston's
  bijection between normalized positive radii and `ThurstonPolytope T`.
-/

@[expose] public section

namespace PaperLib.Geometry.Euclidean.CirclePackingFdn.PackingRigidity

open PaperLib.Geometry.Euclidean.CirclePackingFdn.RadiusAngleSum
open scoped Topology

variable {V : Type*} [DecidableEq V]

/-! ### Basic Definitions -/

/-- The open cone of strictly positive radius assignments on `V`. -/
def PosRadius (V : Type*) : Set (V → ℝ) :=
  { r | ∀ v, 0 < r v }

/-- The open simplex of strictly positive radius assignments summing to `1`. -/
def NormalizedPosRadius (V : Type*) [Fintype V] : Set (V → ℝ) :=
  { r | (∀ v, 0 < r v) ∧ ∑ v, r v = 1 }

/-- A radius assignment has zero discrete curvature on a vertex subset `I` if the angle sum
at every vertex in `I` equals `2π`. -/
def IsZeroCurvature (T : Triangulation V) (I : Finset V) (r : V → ℝ) : Prop :=
  ∀ v ∈ I, T.angleSum r v = 2 * Real.pi

/-- The set of faces of `T` that contain at least one vertex in `A`. -/
def facesMeeting (T : Triangulation V) (A : Finset V) : Finset (Finset V) :=
  T.faces.filter (fun t => (t ∩ A).Nonempty)

/-- Thurston's polytope of combinatorially admissible angle-sum vectors for `T`: total angle
sum equals `π · |T.faces|`, and every nonempty proper subset `A ⊂ V` has angle sum strictly
less than `π` times the number of faces meeting `A`. -/
def ThurstonPolytope [Fintype V] (T : Triangulation V) : Set (V → ℝ) :=
  { θ | (∑ v, θ v = Real.pi * T.faces.card) ∧
        ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ →
          ∑ v ∈ A, θ v < Real.pi * (facesMeeting T A).card }

/-- The linear functional summing all coordinates of a vector in `V → ℝ`. -/
def sumLinearMap (V : Type*) [Fintype V] : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ v, x v
  map_add' x y := Finset.sum_add_distrib
  map_smul' c x := by simp [Finset.mul_sum]

/-- The codimension-one subspace of zero-sum vectors in `V → ℝ`. -/
def ZeroSum (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) :=
  LinearMap.ker (sumLinearMap V)

/-! ### Discrete Maximum Principle and Comparison -/

/-- Strict monotonicity at a vertex `v` when `r₁ ≤ r₂`, `r₁ v = r₂ v`, and at least one
neighbor `u` of `v` in `T.graph` has strictly larger radius `r₁ u < r₂ u`. -/
lemma angleSum_strict_mono_of_le_neighbor (T : Triangulation V) (r₁ r₂ : V → ℝ)
    (hr₁ : ∀ x, 0 < r₁ x) (hle : ∀ x, r₁ x ≤ r₂ x) (v u : V) (hv : r₁ v = r₂ v)
    (hadj : T.graph.Adj v u) (hru : r₁ u < r₂ u) :
    T.angleSum r₁ v < T.angleSum r₂ v := by
  let r' := Function.update r₁ u (r₂ u)
  have h1 : T.angleSum r₁ v < T.angleSum r' v := by
    have h := angleSum_strictMono_neighbor T r₁ hr₁ v u hadj (r₁ u) (r₂ u) (hr₁ u) hru
    rwa [Function.update_eq_self] at h
  have h2 : T.angleSum r' v ≤ T.angleSum r₂ v := by
    apply angleSum_mono_of_le T r' r₂
    · intro x
      by_cases hx : x = u
      · subst hx
        simpa [r'] using (hr₁ x).trans hru
      · simpa [r', hx] using hr₁ x
    · intro x
      by_cases hx : x = u
      · subst hx
        simp [r']
      · simpa [r', hx] using hle x
    · simp [r', hadj.ne, hv]
  exact lt_of_lt_of_le h1 h2

/-- Local discrete maximum principle: at a vertex `v` maximizing the radius ratio
`x ↦ r₂ x / r₁ x`, we have `T.angleSum r₂ v ≤ T.angleSum r₁ v`; moreover, if
`T.angleSum r₁ v ≤ T.angleSum r₂ v`, then every neighbor `u` of `v` also achieves the
maximum ratio. -/
lemma discrete_maximum_principle_local (T : Triangulation V) (r₁ r₂ : V → ℝ)
    (hr₁ : ∀ x, 0 < r₁ x) (hr₂ : ∀ x, 0 < r₂ x) (v : V)
    (hmax : ∀ x, r₂ x / r₁ x ≤ r₂ v / r₁ v) :
    T.angleSum r₂ v ≤ T.angleSum r₁ v ∧
      (T.angleSum r₁ v ≤ T.angleSum r₂ v →
        ∀ u, T.graph.Adj v u → r₂ u / r₁ u = r₂ v / r₁ v) := by
  set c : ℝ := r₂ v / r₁ v
  have hc : 0 < c := div_pos (hr₂ v) (hr₁ v)
  set r₁' : V → ℝ := fun x => c * r₁ x
  have hle : ∀ x, r₂ x ≤ r₁' x := fun x => (div_le_iff₀ (hr₁ x)).mp (hmax x)
  have hv : r₂ v = r₁' v := (div_mul_cancel₀ (r₂ v) (hr₁ v).ne').symm
  have hscale : T.angleSum r₁' v = T.angleSum r₁ v := angleSum_scale T r₁ c hc v
  refine ⟨?_, ?_⟩
  · rw [← hscale]
    exact angleSum_mono_of_le T r₂ r₁' hr₂ hle v hv
  · intro hge u hadj
    by_contra hne
    have hlt : r₂ u / r₁ u < c := lt_of_le_of_ne (hmax u) hne
    have hru : r₂ u < r₁' u := (div_lt_iff₀ (hr₁ u)).mp hlt
    have hstrict : T.angleSum r₂ v < T.angleSum r₁' v :=
      angleSum_strict_mono_of_le_neighbor T r₂ r₁' hr₂ hle v u hv hadj hru
    linarith

omit [DecidableEq V] in
/-- Walk propagation: a subset `S` closed under adjacency in a graph `G` propagates along any
walk. -/
lemma mem_of_walk_closed {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) {v u : V} (hv : v ∈ S) (w : G.Walk v u) :
    u ∈ S := by
  induction w with
  | nil => exact hv
  | cons hadj _ ih => exact ih (hclosed _ hv _ hadj)

/-- Dirichlet comparison principle: on a connected triangulation with nonempty boundary `B`,
if `r₂` has no smaller angle sum than `r₁` at all interior vertices and `r₂ ≤ r₁` on `B`,
then `r₂ ≤ r₁` everywhere. -/
theorem dirichlet_comparison_principle [Finite V] (T : Triangulation V)
    (hconn : T.graph.Connected) (B : Finset V) (hB : B.Nonempty)
    (r₁ r₂ : V → ℝ) (hr₁ : ∀ x, 0 < r₁ x) (hr₂ : ∀ x, 0 < r₂ x) :
    (∀ v, v ∉ B → T.angleSum r₁ v ≤ T.angleSum r₂ v) →
    (∀ b ∈ B, r₂ b ≤ r₁ b) →
    ∀ x, r₂ x ≤ r₁ x := by
  have := Fintype.ofFinite V
  intro hint hbdry
  obtain ⟨b, hb⟩ := hB
  obtain ⟨v, -, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun x => r₂ x / r₁ x)
      ⟨b, Finset.mem_univ b⟩
  have hmax' : ∀ x, r₂ x / r₁ x ≤ r₂ v / r₁ v := fun x => hmax x (Finset.mem_univ x)
  have hv1 : r₂ v / r₁ v ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let S : Set V := { x | r₂ x / r₁ x = r₂ v / r₁ v }
    have hclosed : ∀ x ∈ S, ∀ y, T.graph.Adj x y → y ∈ S := by
      intro x hx y hadj
      have hxB : x ∉ B := by
        intro hxB
        have hx1 : r₂ x / r₁ x ≤ 1 := (div_le_one (hr₁ x)).mpr (hbdry x hxB)
        linarith [show r₂ x / r₁ x = r₂ v / r₁ v from hx]
      have hmax_x : ∀ z, r₂ z / r₁ z ≤ r₂ x / r₁ x := by
        intro z
        rw [show r₂ x / r₁ x = r₂ v / r₁ v from hx]
        exact hmax' z
      have hy := (discrete_maximum_principle_local T r₁ r₂ hr₁ hr₂ x hmax_x).2
        (hint x hxB) y hadj
      exact hy.trans hx
    obtain ⟨w⟩ := hconn.preconnected v b
    have hbS : r₂ b / r₁ b = r₂ v / r₁ v := mem_of_walk_closed hclosed rfl w
    have hb1 : r₂ b / r₁ b ≤ 1 := (div_le_one (hr₁ b)).mpr (hbdry b hb)
    linarith
  intro x
  exact (div_le_one (hr₁ x)).mp ((hmax' x).trans hv1)

/-! ### Uniqueness and Rigidity of Circle Packings -/

/-- Strong rigidity: if `T.graph` is connected and `T.angleSum r₁ v ≤ T.angleSum r₂ v` for
all vertices `v`, then `r₂` is a positive scalar multiple of `r₁`. -/
theorem unique_up_to_scale_of_angleSum_le [Finite V] (T : Triangulation V)
    (hconn : T.graph.Connected) (r₁ r₂ : V → ℝ)
    (hr₁ : ∀ x, 0 < r₁ x) (hr₂ : ∀ x, 0 < r₂ x) :
    (∀ v, T.angleSum r₁ v ≤ T.angleSum r₂ v) →
    ∃ c : ℝ, 0 < c ∧ ∀ v, r₂ v = c * r₁ v := by
  have := Fintype.ofFinite V
  intro hle
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀, _, hv₀⟩ :=
    Finset.exists_max_image Finset.univ (fun x => r₂ x / r₁ x) Finset.univ_nonempty
  refine ⟨r₂ v₀ / r₁ v₀, div_pos (hr₂ v₀) (hr₁ v₀), fun v => ?_⟩
  let S : Set V := { x | r₂ x / r₁ x = r₂ v₀ / r₁ v₀ }
  have hclosed : ∀ x ∈ S, ∀ y, T.graph.Adj x y → y ∈ S := by
    intro x hx y hadj
    have hmax : ∀ z, r₂ z / r₁ z ≤ r₂ x / r₁ x := fun z => by
      rw [hx]
      exact hv₀ z (Finset.mem_univ z)
    have hy := (discrete_maximum_principle_local T r₁ r₂ hr₁ hr₂ x hmax).2 (hle x) y hadj
    exact hy.trans hx
  obtain ⟨w⟩ := hconn.preconnected v₀ v
  have hv : r₂ v / r₁ v = r₂ v₀ / r₁ v₀ := mem_of_walk_closed hclosed rfl w
  exact (div_eq_iff (hr₁ v).ne').mp hv

/-- Uniqueness up to positive scaling (Euclidean similarity) for prescribed angle sums on a
connected triangulation. -/
theorem unique_up_to_scale_of_angleSum_eq [Finite V] (T : Triangulation V)
    (hconn : T.graph.Connected) (r₁ r₂ : V → ℝ)
    (hr₁ : ∀ x, 0 < r₁ x) (hr₂ : ∀ x, 0 < r₂ x) :
    (∀ v, T.angleSum r₁ v = T.angleSum r₂ v) →
    ∃ c : ℝ, 0 < c ∧ ∀ v, r₂ v = c * r₁ v :=
  fun heq => unique_up_to_scale_of_angleSum_le T hconn r₁ r₂ hr₁ hr₂ (fun v => (heq v).le)

/-- Uniqueness up to positive scaling for zero-curvature radius configurations on a closed
connected triangulation. -/
theorem unique_zeroCurvature_up_to_scale [Fintype V] (T : Triangulation V)
    (hconn : T.graph.Connected) (r₁ r₂ : V → ℝ)
    (hr₁ : ∀ x, 0 < r₁ x) (hr₂ : ∀ x, 0 < r₂ x) :
    IsZeroCurvature T Finset.univ r₁ → IsZeroCurvature T Finset.univ r₂ →
    ∃ c : ℝ, 0 < c ∧ ∀ v, r₂ v = c * r₁ v :=
  fun hz₁ hz₂ => unique_up_to_scale_of_angleSum_eq T hconn r₁ r₂ hr₁ hr₂ (fun v => by
    rw [hz₁ v (Finset.mem_univ v), hz₂ v (Finset.mem_univ v)])

/-- Exact uniqueness on the normalized positive simplex `NormalizedPosRadius V`: the
angle-sum map is injective on `NormalizedPosRadius V`. -/
theorem angleSum_injOn_normalizedPosRadius [Fintype V] (T : Triangulation V)
    (hconn : T.graph.Connected) :
    Set.InjOn (fun r => T.angleSum r) (NormalizedPosRadius V) := by
  intro r₁ hr₁ r₂ hr₂ heq
  obtain ⟨c, -, hscale⟩ :=
    unique_up_to_scale_of_angleSum_eq T hconn r₁ r₂ hr₁.1 hr₂.1 (congrFun heq)
  have hc : c = 1 := by
    have hsum : ∑ v, r₂ v = c * ∑ v, r₁ v := by
      simp only [hscale, ← Finset.mul_sum]
    rw [hr₁.2, hr₂.2, mul_one] at hsum
    exact hsum.symm
  funext v
  have hv := hscale v
  rw [hc, one_mul] at hv
  exact hv.symm

/-- Exact uniqueness of zero-curvature radius configurations with prescribed boundary radii
on a connected triangulation with nonempty boundary `B`. -/
theorem unique_dirichlet_zeroCurvature [Fintype V] (T : Triangulation V)
    (hconn : T.graph.Connected) (B : Finset V) (hB : B.Nonempty)
    (r₁ r₂ : V → ℝ) (hr₁ : ∀ x, 0 < r₁ x) (hr₂ : ∀ x, 0 < r₂ x) :
    IsZeroCurvature T Bᶜ r₁ → IsZeroCurvature T Bᶜ r₂ →
    (∀ b ∈ B, r₁ b = r₂ b) → r₁ = r₂ := by
  intro hz₁ hz₂ hbdy
  funext x
  have h12 : r₂ x ≤ r₁ x := dirichlet_comparison_principle T hconn B hB r₁ r₂ hr₁ hr₂
    (fun v hv => by
      have hv' : v ∈ Bᶜ := Finset.mem_compl.mpr hv
      rw [hz₁ v hv', hz₂ v hv'])
    (fun b hb => (hbdy b hb).symm.le) x
  have h21 : r₁ x ≤ r₂ x := dirichlet_comparison_principle T hconn B hB r₂ r₁ hr₂ hr₁
    (fun v hv => by
      have hv' : v ∈ Bᶜ := Finset.mem_compl.mpr hv
      rw [hz₁ v hv', hz₂ v hv'])
    (fun b hb => (hbdy b hb).le) x
  exact le_antisymm h21 h12

/-! ### Thurston Perron-Type Monotonicity -/

/-- Perron lattice property for subpackings: the pointwise maximum of two subpackings
(`θ v ≤ T.angleSum rᵢ v`) is again a subpacking. -/
theorem perron_max_subpacking (T : Triangulation V) (I : Finset V) (θ : V → ℝ)
    (r₁ r₂ : V → ℝ) (hr₁ : ∀ x, 0 < r₁ x) (hr₂ : ∀ x, 0 < r₂ x)
    (h₁ : ∀ v ∈ I, θ v ≤ T.angleSum r₁ v) (h₂ : ∀ v ∈ I, θ v ≤ T.angleSum r₂ v) :
    ∀ v ∈ I, θ v ≤ T.angleSum (fun x => max (r₁ x) (r₂ x)) v := by
  intro v hv
  rcases le_total (r₁ v) (r₂ v) with h | h
  · exact (h₂ v hv).trans
      (angleSum_mono_of_le T r₂ (fun x => max (r₁ x) (r₂ x)) hr₂
        (fun x => le_max_right _ _) v (max_eq_right h).symm)
  · exact (h₁ v hv).trans
      (angleSum_mono_of_le T r₁ (fun x => max (r₁ x) (r₂ x)) hr₁
        (fun x => le_max_left _ _) v (max_eq_left h).symm)

/-- Dual Perron lattice property for superpackings: the pointwise minimum of two
superpackings (`T.angleSum rᵢ v ≤ θ v`) is again a superpacking. -/
theorem perron_min_superpacking (T : Triangulation V) (I : Finset V) (θ : V → ℝ)
    (r₁ r₂ : V → ℝ) (hr₁ : ∀ x, 0 < r₁ x) (hr₂ : ∀ x, 0 < r₂ x)
    (h₁ : ∀ v ∈ I, T.angleSum r₁ v ≤ θ v) (h₂ : ∀ v ∈ I, T.angleSum r₂ v ≤ θ v) :
    ∀ v ∈ I, T.angleSum (fun x => min (r₁ x) (r₂ x)) v ≤ θ v := by
  intro v hv
  have hpos : ∀ x, 0 < min (r₁ x) (r₂ x) := fun x => lt_min (hr₁ x) (hr₂ x)
  rcases le_total (r₁ v) (r₂ v) with hle | hle
  · exact (angleSum_mono_of_le T (fun x => min (r₁ x) (r₂ x)) r₁ hpos
      (fun x => min_le_left _ _) v (min_eq_left hle)).trans (h₁ v hv)
  · exact (angleSum_mono_of_le T (fun x => min (r₁ x) (r₂ x)) r₂ hpos
      (fun x => min_le_right _ _) v (min_eq_right hle)).trans (h₂ v hv)

/-- Single-vertex Perron relaxation: for any vertex `v` with nonempty star and any target
angle `θv ∈ (0, π · |(T.star v)|)`, there exists a unique positive radius `a` making
`T.angleSum (Function.update r v a) v = θv`. -/
theorem existsUnique_vertex_radius_adjustment (T : Triangulation V) (r : V → ℝ)
    (hr : ∀ x, 0 < r x) (v : V) (hv : (T.star v).Nonempty)
    (θv : ℝ) (hθ : θv ∈ Set.Ioo 0 (Real.pi * (T.star v).card)) :
    ∃! a : ℝ, 0 < a ∧ T.angleSum (Function.update r v a) v = θv := by
  let f : ℝ → ℝ := fun a => T.angleSum (Function.update r v a) v
  have hupd_cont : Continuous (fun a : ℝ => Function.update r v a) :=
    continuous_pi fun x => by
      by_cases hx : x = v
      · subst hx
        simp only [Function.update_self]
        exact continuous_id
      · simp only [Function.update_of_ne hx]
        exact continuous_const
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    intro a ha
    have ha_pos : ∀ x, 0 < Function.update r v a x := fun x => by
      by_cases hx : x = v
      · subst hx
        simpa using ha
      · simpa [Function.update, hx] using hr x
    exact ((continuousAt_angleSum T (Function.update r v a) ha_pos v).comp
      hupd_cont.continuousAt).continuousWithinAt
  have hlim0 : Filter.Tendsto f (𝓝[>] 0) (𝓝 (Real.pi * (T.star v).card)) :=
    tendsto_angleSum_zero T r hr v
  have h_ev0 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ θv < f a :=
    eventually_mem_nhdsWithin.and (hlim0.eventually (Ioi_mem_nhds hθ.2))
  obtain ⟨a_lo, ha_lo_pos, ha_lo_gt⟩ := h_ev0.exists
  have hlimTop : Filter.Tendsto f Filter.atTop (𝓝 0) :=
    tendsto_angleSum_atTop T r hr v
  have h_evTop : ∀ᶠ a in Filter.atTop, a_lo ≤ a ∧ f a < θv :=
    (Filter.eventually_ge_atTop a_lo).and (hlimTop.eventually (Iio_mem_nhds hθ.1))
  obtain ⟨a_hi, ha_le, ha_hi_lt⟩ := h_evTop.exists
  have hIcc_cont : ContinuousOn f (Set.Icc a_lo a_hi) :=
    hf_cont.mono (fun x hx => lt_of_lt_of_le ha_lo_pos hx.1)
  obtain ⟨a, ha_mem, ha_eq⟩ :=
    intermediate_value_Icc' ha_le hIcc_cont ⟨ha_hi_lt.le, ha_lo_gt.le⟩
  have ha_pos : 0 < a := lt_of_lt_of_le ha_lo_pos ha_mem.1
  refine ⟨a, ⟨ha_pos, ha_eq⟩, ?_⟩
  intro b ⟨hb_pos, hb_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := angleSum_strictAnti_self T r hr v hv b a hb_pos hlt
    change f a < f b at hlt'
    linarith
  · have hgt' := angleSum_strictAnti_self T r hr v hv a b ha_pos hgt
    change f b < f a at hgt'
    linarith

/-- Monotonicity of single-vertex Perron relaxation: larger ambient radii require a larger
adjusted radius at `v`. -/
theorem perron_adjustment_mono (T : Triangulation V) (r₁ r₂ : V → ℝ)
    (hr₁ : ∀ x, 0 < r₁ x) (hr₂ : ∀ x, 0 < r₂ x) (hle : ∀ x, r₁ x ≤ r₂ x)
    (v : V) (hv : (T.star v).Nonempty) (θv a₁ a₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    T.angleSum (Function.update r₁ v a₁) v = θv →
    T.angleSum (Function.update r₂ v a₂) v = θv →
    a₁ ≤ a₂ := by
  intro h₁ h₂
  by_contra hlt
  push Not at hlt
  have hmono : T.angleSum (Function.update r₁ v a₁) v ≤
      T.angleSum (Function.update r₂ v a₁) v :=
    angleSum_mono_of_le T (Function.update r₁ v a₁) (Function.update r₂ v a₁)
      (fun x => by by_cases hx : x = v <;> simp [hx, ha₁, hr₁])
      (fun x => by by_cases hx : x = v <;> simp [hx, hle])
      v (by simp)
  have hanti : T.angleSum (Function.update r₂ v a₁) v <
      T.angleSum (Function.update r₂ v a₂) v := by
    apply angleSum_strictAnti_self <;> assumption
  linarith

/-! ### Closedness of the Angle-Sum Image in Thurston's Polytope -/

/-- For a connected triangulation, every positive radius assignment produces an angle-sum
vector inside `ThurstonPolytope T`. -/
lemma angleSum_mem_thurstonPolytope [Fintype V] (T : Triangulation V)
    (hconn : T.graph.Connected) (r : V → ℝ) (hr : ∀ x, 0 < r x) :
    T.angleSum r ∈ ThurstonPolytope T := by
  refine ⟨sum_angleSum_eq_pi_mul_card_faces T r hr, fun A hA hA_ne => ?_⟩
  have hAc : ∃ b : V, b ∉ A := by
    by_contra h
    push Not at h
    exact hA_ne (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hAc
  have hedge : ∃ x ∈ A, ∃ y, y ∉ A ∧ T.graph.Adj x y := by
    by_contra h
    push Not at h
    have hclosed : ∀ x ∈ (A : Set V), ∀ y, T.graph.Adj x y → y ∈ (A : Set V) :=
      fun x hx y hadj => by_contra fun hy => h x hx y hy hadj
    exact hb (mem_of_walk_closed hclosed ha (hconn a b).some)
  obtain ⟨x, hxA, y, hyA, hadj⟩ := hedge
  obtain ⟨t₀, ht₀, hxt₀, hyt₀⟩ := hadj.2
  have hsum : ∑ v ∈ A, T.angleSum r v =
      ∑ t ∈ facesMeeting T A, ∑ v ∈ t ∩ A, faceAngle r v t := by
    calc ∑ v ∈ A, T.angleSum r v
        = ∑ v ∈ A, ∑ t ∈ T.faces, if v ∈ t then faceAngle r v t else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Triangulation.angleSum, Triangulation.star, Finset.sum_filter]
      _ = ∑ t ∈ T.faces, ∑ v ∈ A, if v ∈ t then faceAngle r v t else 0 := Finset.sum_comm
      _ = ∑ t ∈ T.faces, ∑ v ∈ t ∩ A, faceAngle r v t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v
          simp [Finset.mem_filter, Finset.mem_inter, and_comm]
      _ = ∑ t ∈ facesMeeting T A, ∑ v ∈ t ∩ A, faceAngle r v t := by
          rw [facesMeeting, Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with h
          · rfl
          · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
  have hcard3 : ∀ t ∈ T.faces, t.card = 3 := fun t ht => by
    have h := T.2
    apply h
    exact ht
  have hpos : ∀ t ∈ T.faces, ∀ v ∈ t, 0 < faceAngle r v t := by
    intro t ht v hv
    have hcard : (t.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, hcard3 t ht]
    obtain ⟨u, w, huw, hte⟩ := Finset.card_eq_two.mp hcard
    have htv : t = {v, u, w} := by
      rw [← Finset.insert_erase hv, hte]
    have hvu : v ≠ u := by
      rintro rfl
      have : v ∈ t.erase v := hte ▸ by simp
      simp at this
    have hvw : v ≠ w := by
      rintro rfl
      have : v ∈ t.erase v := hte ▸ by simp
      simp at this
    rw [htv, faceAngle_eq_triangleAngle r v u w hvu hvw huw]
    exact (triangleAngle_mem_Ioo (r v) (r u) (r w) (hr v) (hr u) (hr w)).1
  have hpi : ∀ t ∈ T.faces, ∑ v ∈ t, faceAngle r v t = Real.pi := fun t ht => by
    have ht3 : t.card = 3 := hcard3 t ht
    apply sum_faceAngle_eq_pi <;> first | exact ht3 | exact fun x _ => hr x
  have ht₀_mem : t₀ ∈ facesMeeting T A :=
    Finset.mem_filter.mpr ⟨ht₀, ⟨x, Finset.mem_inter.mpr ⟨hxt₀, hxA⟩⟩⟩
  rw [hsum]
  calc ∑ t ∈ facesMeeting T A, ∑ v ∈ t ∩ A, faceAngle r v t
      < ∑ _t ∈ facesMeeting T A, Real.pi := by
        refine Finset.sum_lt_sum ?_ ⟨t₀, ht₀_mem, ?_⟩
        · intro t ht
          have ht' : t ∈ T.faces := (Finset.mem_filter.mp ht).1
          rw [← hpi t ht']
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
            (fun v hv _ => (hpos t ht' v hv).le)
        · rw [← hpi t₀ ht₀]
          exact Finset.sum_lt_sum_of_subset Finset.inter_subset_left hyt₀
            (by simp [hyA]) (hpos t₀ ht₀ y hyt₀)
            (fun v hv _ => (hpos t₀ ht₀ v hv).le)
    _ = Real.pi * (facesMeeting T A).card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Boundary degeneration of a single face: if `r n → r₀` with `r n > 0` and `r₀ ≥ 0`,
and `A = {v | r₀ v = 0}`, then for every face `t ∈ T.faces` meeting `A`, the sum of face
angles of `t` at vertices in `t ∩ A` converges to `π`. -/
lemma tendsto_faceAngle_sum_of_zero_set [Fintype V] (T : Triangulation V)
    (r : ℕ → V → ℝ) (hr : ∀ n x, 0 < r n x) (r₀ : V → ℝ) (hr₀ : ∀ x, 0 ≤ r₀ x)
    (htend : Filter.Tendsto r Filter.atTop (nhds r₀))
    (t : Finset V) (ht : t ∈ T.faces)
    (hmeet : (t ∩ Finset.univ.filter (fun v => r₀ v = 0)).Nonempty) :
    Filter.Tendsto
      (fun n => ∑ v ∈ t ∩ Finset.univ.filter (fun v => r₀ v = 0), faceAngle (r n) v t)
      Filter.atTop (nhds Real.pi) := by
  have ht3 : t.card = 3 := T.2 t ht
  rcases Finset.card_eq_three.mp ht3 with ⟨a, b, c, hab, hac, hbc, ht_eq⟩
  let Z : Finset V := Finset.univ.filter (fun v => r₀ v = 0)
  have htend_pt : ∀ x, Filter.Tendsto (fun n => r n x) Filter.atTop (nhds (r₀ x)) :=
    fun x => (tendsto_pi_nhds.mp htend) x
  have h_cont : ∀ a₀ b₀ c₀ : ℝ, 0 < a₀ + b₀ → 0 < a₀ + c₀ →
      ContinuousAt (fun p : ℝ × ℝ × ℝ => triangleAngle p.1 p.2.1 p.2.2) (a₀, b₀, c₀) := by
    intro a₀ b₀ c₀ hab₀ hac₀
    unfold triangleAngle triangleCos
    fun_prop (disch := positivity)
  have h_tend_angle : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → t = {x, y, z} →
      0 < r₀ x + r₀ y → 0 < r₀ x + r₀ z →
      Filter.Tendsto (fun n => faceAngle (r n) x t) Filter.atTop
        (nhds (triangleAngle (r₀ x) (r₀ y) (r₀ z))) := by
    intro x y z hxy hxz hyz htxyz h1 h2
    have hcomp : Filter.Tendsto (fun n => (r n x, r n y, r n z)) Filter.atTop
        (nhds (r₀ x, r₀ y, r₀ z)) :=
      (htend_pt x).prodMk_nhds ((htend_pt y).prodMk_nhds (htend_pt z))
    have hlim := (h_cont (r₀ x) (r₀ y) (r₀ z) h1 h2).tendsto.comp hcomp
    refine hlim.congr (fun n => ?_)
    simp only [Function.comp_apply, htxyz, faceAngle_eq_triangleAngle (r n) x y z hxy hxz hyz]
  have h_angle_pi : ∀ b₀ c₀ : ℝ, 0 < b₀ → 0 < c₀ → triangleAngle 0 b₀ c₀ = Real.pi := by
    intro b₀ c₀ hb₀ hc₀
    unfold triangleAngle triangleCos
    have hcos : 1 - 2 * b₀ * c₀ / ((0 + b₀) * (0 + c₀)) = -1 := by
      field_simp
      ring
    rw [hcos, Real.arccos_neg_one]
  have h_angle_zero : ∀ a₀ : ℝ, 0 < a₀ → triangleAngle a₀ 0 0 = 0 := by
    intro a₀ _
    unfold triangleAngle triangleCos
    simp [Real.arccos_one]
  have h_sum_pi : ∀ n, ∑ v ∈ t, faceAngle (r n) v t = Real.pi :=
    fun n => sum_faceAngle_eq_pi (r n) t ht3 (fun x _ => hr n x)
  have h_two : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → t = {x, y, z} →
      0 < r₀ x → r₀ y = 0 → r₀ z = 0 →
      Filter.Tendsto (fun n => ∑ v ∈ ({y, z} : Finset V), faceAngle (r n) v t)
        Filter.atTop (nhds Real.pi) := by
    intro x y z hxy hxz hyz htxyz hx hy hz
    have hlim : Filter.Tendsto (fun n => faceAngle (r n) x t) Filter.atTop (nhds 0) := by
      have h := h_tend_angle x y z hxy hxz hyz htxyz (by linarith) (by linarith)
      rwa [hy, hz, h_angle_zero (r₀ x) hx] at h
    have hsub : Filter.Tendsto (fun n => Real.pi - faceAngle (r n) x t) Filter.atTop
        (nhds (Real.pi - 0)) := tendsto_const_nhds.sub hlim
    rw [sub_zero] at hsub
    refine hsub.congr (fun n => ?_)
    have hs := h_sum_pi n
    nth_rw 1 [htxyz] at hs
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hs
    rw [Finset.sum_pair hyz]
    linarith
  have h_one : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → t = {x, y, z} →
      r₀ x = 0 → 0 < r₀ y → 0 < r₀ z →
      Filter.Tendsto (fun n => ∑ v ∈ ({x} : Finset V), faceAngle (r n) v t)
        Filter.atTop (nhds Real.pi) := by
    intro x y z hxy hxz hyz htxyz hx hy hz
    have hlim : Filter.Tendsto (fun n => faceAngle (r n) x t) Filter.atTop (nhds Real.pi) := by
      have h := h_tend_angle x y z hxy hxz hyz htxyz (by linarith) (by linarith)
      rwa [hx, h_angle_pi (r₀ y) (r₀ z) hy hz] at h
    simpa using hlim
  have hpos : ∀ v, r₀ v ≠ 0 → 0 < r₀ v := fun v hv => lt_of_le_of_ne (hr₀ v) hv.symm
  by_cases ha : r₀ a = 0 <;> by_cases hb : r₀ b = 0 <;> by_cases hc : r₀ c = 0
  · have hS : t ∩ Z = t := by
      ext v; simp [Z, ht_eq, ha, hb, hc]
    rw [show t ∩ Finset.univ.filter (fun v => r₀ v = 0) = t from hS]
    exact tendsto_const_nhds.congr (fun n => (h_sum_pi n).symm)
  · have hS : t ∩ Finset.univ.filter (fun v => r₀ v = 0) = {a, b} := by
      ext v; simp [ht_eq, ha, hb, hc]
    rw [hS]
    exact h_two c a b hac.symm hbc.symm hab (by rw [ht_eq]; ext v; simp [or_comm, or_left_comm])
      (hpos c hc) ha hb
  · have hS : t ∩ Finset.univ.filter (fun v => r₀ v = 0) = {a, c} := by
      ext v; simp [ht_eq, ha, hb, hc]
    rw [hS]
    exact h_two b a c hab.symm hbc hac (by rw [ht_eq]; ext v; simp [or_left_comm])
      (hpos b hb) ha hc
  · have hS : t ∩ Finset.univ.filter (fun v => r₀ v = 0) = {a} := by
      ext v; simp [ht_eq, ha, hb, hc]
    rw [hS]
    exact h_one a b c hab hac hbc ht_eq ha (hpos b hb) (hpos c hc)
  · have hS : t ∩ Finset.univ.filter (fun v => r₀ v = 0) = {b, c} := by
      ext v; simp [ht_eq, ha, hb, hc]
    rw [hS]
    exact h_two a b c hab hac hbc ht_eq (hpos a ha) hb hc
  · have hS : t ∩ Finset.univ.filter (fun v => r₀ v = 0) = {b} := by
      ext v; simp [ht_eq, ha, hb, hc]
    rw [hS]
    exact h_one b a c hab.symm hbc hac (by rw [ht_eq]; ext v; simp [or_left_comm])
      hb (hpos a ha) (hpos c hc)
  · have hS : t ∩ Finset.univ.filter (fun v => r₀ v = 0) = {c} := by
      ext v; simp [ht_eq, ha, hb, hc]
    rw [hS]
    exact h_one c a b hac.symm hbc.symm hab (by rw [ht_eq]; ext v; simp [or_comm, or_left_comm])
      hc (hpos a ha) (hpos b hb)
  · exfalso
    rcases hmeet with ⟨v, hv⟩
    simp only [Finset.mem_inter, ht_eq, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨rfl | rfl | rfl, h0⟩
    · exact ha h0
    · exact hb h0
    · exact hc h0

/-- Boundary degeneration of total angle sums: under the same degeneration `r n → r₀`,
the sum of angle sums over `A = {v | r₀ v = 0}` converges to `π · |(facesMeeting T A)|`. -/
lemma tendsto_sum_angleSum_of_zero_set [Fintype V] (T : Triangulation V)
    (r : ℕ → V → ℝ) (hr : ∀ n x, 0 < r n x) (r₀ : V → ℝ) (hr₀ : ∀ x, 0 ≤ r₀ x)
    (htend : Filter.Tendsto r Filter.atTop (nhds r₀)) :
    Filter.Tendsto
      (fun n => ∑ v ∈ Finset.univ.filter (fun v => r₀ v = 0), T.angleSum (r n) v)
      Filter.atTop
      (nhds (Real.pi * (facesMeeting T (Finset.univ.filter (fun v => r₀ v = 0))).card)) := by
  set A : Finset V := Finset.univ.filter (fun v => r₀ v = 0)
  have hsum : ∀ n, ∑ v ∈ A, T.angleSum (r n) v =
      ∑ t ∈ facesMeeting T A, ∑ v ∈ t ∩ A, faceAngle (r n) v t := by
    intro n
    have hstar : ∀ v ∈ A,
        T.angleSum (r n) v =
          ∑ t ∈ facesMeeting T A, if v ∈ t then faceAngle (r n) v t else 0 := by
      intro v hv
      rw [Triangulation.angleSum, Triangulation.star, ← Finset.sum_filter]
      congr 1
      ext t
      simp only [facesMeeting, Finset.mem_filter]
      exact ⟨fun ⟨ht, hvt⟩ => ⟨⟨ht, ⟨v, Finset.mem_inter.mpr ⟨hvt, hv⟩⟩⟩, hvt⟩,
        fun ⟨⟨ht, _⟩, hvt⟩ => ⟨ht, hvt⟩⟩
    rw [Finset.sum_congr rfl hstar, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
  simp_rw [hsum]
  have hlim_aux : ∀ S : Finset (Finset V),
      (∀ t ∈ S, Filter.Tendsto (fun n => ∑ v ∈ t ∩ A, faceAngle (r n) v t)
        Filter.atTop (nhds Real.pi)) →
      Filter.Tendsto (fun n => ∑ t ∈ S, ∑ v ∈ t ∩ A, faceAngle (r n) v t)
        Filter.atTop (nhds (∑ _t ∈ S, Real.pi)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | insert a s ha ih =>
      intro h
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun t ht => h t (Finset.mem_insert_of_mem ht))
  have hlim := hlim_aux (facesMeeting T A) fun t ht => by
    rw [facesMeeting, Finset.mem_filter] at ht
    exact tendsto_faceAngle_sum_of_zero_set T r hr r₀ hr₀ htend t ht.1 ht.2
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hlim

/-- Closedness of the angle-sum image inside `ThurstonPolytope T`: any limit point in
`ThurstonPolytope T` of angle sums of normalized positive radii is realized by a normalized
positive radius assignment. -/
theorem angleSum_image_closed_in_thurstonPolytope [Fintype V] (T : Triangulation V)
    (_hconn : T.graph.Connected) :
    ∀ θ ∈ ThurstonPolytope T,
      θ ∈ closure ((fun r => T.angleSum r) '' NormalizedPosRadius V) →
        θ ∈ (fun r => T.angleSum r) '' NormalizedPosRadius V := by
  intro θ hθ hcl
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hcl
  choose r hr_mem hr_eq using hu_mem
  have hr_tend : Filter.Tendsto (fun n => T.angleSum (r n)) Filter.atTop (nhds θ) := by
    simpa [hr_eq] using hu_tend
  have hsum_cont : ∀ s : Finset V, Continuous (fun ρ : V → ℝ => ∑ v ∈ s, ρ v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  let K : Set (V → ℝ) := { ρ | (∀ v, 0 ≤ ρ v) ∧ ∑ v, ρ v = 1 }
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { ρ : V → ℝ | ∀ v, 0 ≤ ρ v } := by
      simpa [Set.ofPred_forall] using
        isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed { ρ : V → ℝ | ∑ v, ρ v = 1 } :=
      isClosed_eq (hsum_cont Finset.univ) continuous_const
    exact h1.inter h2
  have hK_sub : K ⊆ Set.pi Set.univ (fun _ : V => Set.Icc (0 : ℝ) 1) := by
    intro ρ hρ v _
    exact ⟨hρ.1 v, by
      rw [← hρ.2]
      exact Finset.single_le_sum (fun w _ => hρ.1 w) (Finset.mem_univ v)⟩
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ : V => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hrK : ∀ n, r n ∈ K := fun n => ⟨fun v => (hr_mem n).1 v |>.le, (hr_mem n).2⟩
  obtain ⟨r₀, hr₀K, φ, hφ, htend⟩ := hK.tendsto_subseq hrK
  let r' : ℕ → V → ℝ := r ∘ φ
  have hr'_pos : ∀ n x, 0 < r' n x := fun n x => (hr_mem (φ n)).1 x
  have hθ_tend : Filter.Tendsto (fun n => T.angleSum (r' n)) Filter.atTop (nhds θ) :=
    hr_tend.comp hφ.tendsto_atTop
  have hr₀_pos : ∀ v, 0 < r₀ v := by
    intro v
    by_contra hv
    have hv0 : r₀ v = 0 := le_antisymm (not_lt.mp hv) (hr₀K.1 v)
    let A : Finset V := Finset.univ.filter (fun w => r₀ w = 0)
    have hA_ne : A.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩⟩
    have hA_ne_univ : A ≠ Finset.univ := by
      intro hA_eq
      have hzero : ∀ w, r₀ w = 0 := fun w => by
        have hw : w ∈ A := hA_eq ▸ Finset.mem_univ w
        exact (Finset.mem_filter.mp hw).2
      have hsum0 : ∑ w, r₀ w = 0 := Finset.sum_eq_zero (fun w _ => hzero w)
      linarith [hr₀K.2]
    have htend_pi := tendsto_sum_angleSum_of_zero_set T r' hr'_pos r₀ hr₀K.1 htend
    have htend_θ : Filter.Tendsto (fun n => ∑ w ∈ A, T.angleSum (r' n) w)
        Filter.atTop (nhds (∑ w ∈ A, θ w)) :=
      ((hsum_cont A).tendsto θ).comp hθ_tend
    have hsum_eq : ∑ w ∈ A, θ w = Real.pi * (facesMeeting T A).card :=
      tendsto_nhds_unique htend_θ htend_pi
    exact (hθ.2 A hA_ne hA_ne_univ).ne hsum_eq
  refine ⟨r₀, ⟨hr₀_pos, hr₀K.2⟩, ?_⟩
  funext v
  have hcont : Filter.Tendsto (fun n => T.angleSum (r' n) v)
      Filter.atTop (nhds (T.angleSum r₀ v)) :=
    (continuousAt_angleSum T r₀ hr₀_pos v).tendsto.comp htend
  exact tendsto_nhds_unique hcont ((tendsto_pi_nhds.mp hθ_tend) v)

/-! ### Openness via Weighted Graph Laplacian and Inverse Function Theorem -/

/-- Strict differentiability of `triangleAngle` in logarithmic coordinates, with strictly
positive off-diagonal partial derivatives and zero row sum. -/
lemma hasStrictFDerivAt_logTriangleAngle (x y z : ℝ) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
      HasStrictFDerivAt
        (fun w : ℝ × ℝ × ℝ =>
          triangleAngle (Real.exp w.1) (Real.exp w.2.1) (Real.exp w.2.2))
        ((-(p + q)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          p • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
          q • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (x, y, z) := by
  let L1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let u₀ : ℝ := (1 + Real.exp (x - y))⁻¹
  let v₀ : ℝ := (1 + Real.exp (x - z))⁻¹
  let α : ℝ := ((1 + Real.exp (x - y)) ^ 2)⁻¹ * Real.exp (x - y)
  let β : ℝ := ((1 + Real.exp (x - z)) ^ 2)⁻¹ * Real.exp (x - z)
  let t : ℝ := 1 - 2 * (u₀ * v₀)
  have ht_eq : t = triangleCos (Real.exp x) (Real.exp y) (Real.exp z) := by
    simp only [t, u₀, v₀, triangleCos, Real.exp_sub]
    have h1 : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    have h2 : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    have h3 : Real.exp x + Real.exp y ≠ 0 := by positivity
    have h4 : Real.exp x + Real.exp z ≠ 0 := by positivity
    field_simp
    ring
  have ht : t ∈ Set.Ioo (-1) 1 := by
    rw [ht_eq]
    exact triangleCos_mem_Ioo (Real.exp x) (Real.exp y) (Real.exp z)
      (Real.exp_pos x) (Real.exp_pos y) (Real.exp_pos z)
  let s : ℝ := (Real.sqrt (1 - t ^ 2))⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))
  have hu₀ : 0 < u₀ := by positivity
  have hv₀ : 0 < v₀ := by positivity
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  let p : ℝ := 2 * s * v₀ * α
  let q : ℝ := 2 * s * u₀ * β
  refine ⟨p, q, by positivity, by positivity, ?_⟩
  have hL1 : HasStrictFDerivAt (fun w : ℝ × ℝ × ℝ => w.1) L1 (x, y, z) := L1.hasStrictFDerivAt
  have hL2 : HasStrictFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.1) L2 (x, y, z) := L2.hasStrictFDerivAt
  have hL3 : HasStrictFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2) L3 (x, y, z) := L3.hasStrictFDerivAt
  have hden1 :=
    ((Real.hasStrictDerivAt_exp (x - y)).comp_hasStrictFDerivAt (x, y, z) (hL1.sub hL2)).const_add 1
  have hden2 :=
    ((Real.hasStrictDerivAt_exp (x - z)).comp_hasStrictFDerivAt (x, y, z) (hL1.sub hL3)).const_add 1
  have hu := (hasStrictDerivAt_inv (by positivity : 1
      + Real.exp (x - y) ≠ 0)).comp_hasStrictFDerivAt
    (x, y, z) hden1
  have hv := (hasStrictDerivAt_inv (by positivity : 1
      + Real.exp (x - z) ≠ 0)).comp_hasStrictFDerivAt
    (x, y, z) hden2
  have hg := ((hu.mul hv).const_mul 2).const_sub 1
  have harccos :=
    (Real.hasStrictDerivAt_arccos (ne_of_gt ht.1) (ne_of_lt ht.2)).comp_hasStrictFDerivAt
      (x, y, z) hg
  convert harccos using 1
  · funext w
    simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, triangleAngle, triangleCos]
    congr 1
    rw [Real.exp_sub, Real.exp_sub]
    have h1 : Real.exp w.2.1 ≠ 0 := (Real.exp_pos w.2.1).ne'
    have h2 : Real.exp w.2.2 ≠ 0 := (Real.exp_pos w.2.2).ne'
    have h3 : Real.exp w.1 + Real.exp w.2.1 ≠ 0 := by positivity
    have h4 : Real.exp w.1 + Real.exp w.2.2 ≠ 0 := by positivity
    field_simp
    ring
  · apply ContinuousLinearMap.ext
    intro w
    simp only [L1, L2, L3, p, q, s, u₀, v₀, α, β, t, add_apply,
      sub_apply, smul_apply,
      neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, Pi.sub_apply, smul_eq_mul, one_div]
    ring

/-- The angle-sum map in logarithmic coordinates `x ↦ T.angleSum (fun u => Real.exp (x u))`
is strictly Fréchet differentiable at every `x : V → ℝ`, and its derivative `L` is a
weighted graph Laplacian on `T.graph` with zero row sums and zero column sums. -/
lemma exists_laplacian_hasStrictFDerivAt_logAngleSum [Fintype V] (T : Triangulation V)
    (x : V → ℝ) :
    ∃ L : (V → ℝ) →L[ℝ] (V → ℝ),
      HasStrictFDerivAt (fun y : V → ℝ => T.angleSum (fun u => Real.exp (y u))) L x ∧
      (∀ v, ∑ u, L (Pi.single u 1) v = 0) ∧
      (∀ v u, u ≠ v → 0 ≤ L (Pi.single u 1) v) ∧
      (∀ v u, T.graph.Adj v u → 0 < L (Pi.single u 1) v) ∧
      (∀ h, ∑ v, L h v = 0) := by
  have hface : ∀ (v : V) (t : Finset V), ∃ Lvt : (V → ℝ) →L[ℝ] ℝ,
      t ∈ T.star v →
        HasStrictFDerivAt (fun y : V → ℝ => faceAngle (fun u => Real.exp (y u)) v t) Lvt x ∧
        (∑ u, Lvt (Pi.single u 1) = 0) ∧
        (∀ u, u ≠ v → 0 ≤ Lvt (Pi.single u 1)) ∧
        (∀ u, u ≠ v → u ∈ t → 0 < Lvt (Pi.single u 1)) := by
    intro v t
    by_cases ht : t ∈ T.star v
    · have ht_faces : t ∈ T.faces := (Finset.mem_filter.mp ht).1
      have hv_mem : v ∈ t := (Finset.mem_filter.mp ht).2
      have hcard : (t.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hv_mem, T.2 t ht_faces]
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, htab⟩
      have hva : v ≠ a := by
        intro h
        have : a ∈ t.erase v := by rw [htab]; simp
        exact (Finset.mem_erase.mp this).1 h.symm
      have hvb : v ≠ b := by
        intro h
        have : b ∈ t.erase v := by rw [htab]; simp
        exact (Finset.mem_erase.mp this).1 h.symm
      have ht_eq : t = {v, a, b} := by
        rw [← Finset.insert_erase hv_mem, htab]
      rcases hasStrictFDerivAt_logTriangleAngle (x v) (x a) (x b) with ⟨p, q, hp, hq, hpq⟩
      let g : (V → ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
        (ContinuousLinearMap.proj (R := ℝ) v).prod
          ((ContinuousLinearMap.proj (R := ℝ) a).prod
            (ContinuousLinearMap.proj (R := ℝ) b))
      let D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
        (-(p + q)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          p • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
          q • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      have hval : ∀ h : V → ℝ, (D.comp g) h = -(p + q) * h v + p * h a + q * h b := by
        intro h
        simp [D, g]
      refine ⟨D.comp g, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · have hcomp := hpq.comp x g.hasStrictFDerivAt
        have hfun : (fun y : V → ℝ => faceAngle (fun u => Real.exp (y u)) v t) =
            (fun w : ℝ × ℝ × ℝ =>
              triangleAngle (Real.exp w.1) (Real.exp w.2.1) (Real.exp w.2.2)) ∘ g := by
          funext y
          simp only [Function.comp_apply, g, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.proj_apply, ht_eq]
          exact faceAngle_eq_triangleAngle (fun u => Real.exp (y u)) v a b hva hvb hab
        rw [hfun]
        exact hcomp
      · rw [← map_sum]
        have hones : (∑ u : V, Pi.single u (1 : ℝ)) = fun _ => 1 := by
          funext w
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hones, hval]
        ring
      · intro u huv
        rw [hval]
        have hv0 : (Pi.single u (1 : ℝ) : V → ℝ) v = 0 := Pi.single_eq_of_ne huv.symm 1
        have ha0 : 0 ≤ (Pi.single u (1 : ℝ) : V → ℝ) a := by
          by_cases h : a = u <;> simp [h]
        have hb0 : 0 ≤ (Pi.single u (1 : ℝ) : V → ℝ) b := by
          by_cases h : b = u <;> simp [h]
        rw [hv0]
        nlinarith
      · intro u huv hu_mem
        rw [hval]
        have hv0 : (Pi.single u (1 : ℝ) : V → ℝ) v = 0 := Pi.single_eq_of_ne huv.symm 1
        rw [hv0]
        rw [ht_eq] at hu_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with hu_eq | hu_eq | hu_eq
        · exact absurd hu_eq huv
        · rw [hu_eq, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm]
          linarith
        · rw [hu_eq, Pi.single_eq_of_ne hab, Pi.single_eq_same]
          linarith
    · exact ⟨0, fun h => absurd h ht⟩
  choose Lface hLface using hface
  let Lv : V → (V → ℝ) →L[ℝ] ℝ := fun v => ∑ t ∈ T.star v, Lface v t
  let L : (V → ℝ) →L[ℝ] (V → ℝ) := ContinuousLinearMap.pi Lv
  have hLv_deriv : ∀ v, HasStrictFDerivAt
      (fun y : V → ℝ => T.angleSum (fun u => Real.exp (y u)) v) (Lv v) x := by
    intro v
    have hfun : (fun y : V → ℝ => T.angleSum (fun u => Real.exp (y u)) v) =
        fun y => ∑ t ∈ T.star v, faceAngle (fun u => Real.exp (y u)) v t := by
      funext y
      rfl
    rw [hfun]
    exact HasStrictFDerivAt.fun_sum fun t ht => (hLface v t ht).1
  refine ⟨L, hasStrictFDerivAt_pi.mpr hLv_deriv, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [L, ContinuousLinearMap.pi_apply, Lv, FunLike.coe_sum,
      Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t ht => (hLface v t ht).2.1
  · intro v u huv
    simp only [L, ContinuousLinearMap.pi_apply, Lv, FunLike.coe_sum,
      Finset.sum_apply]
    exact Finset.sum_nonneg fun t ht => (hLface v t ht).2.2.1 u huv
  · intro v u hadj
    simp only [L, ContinuousLinearMap.pi_apply, Lv, FunLike.coe_sum,
      Finset.sum_apply]
    rcases hadj with ⟨hvu, t, ht_faces, hv_mem, hu_mem⟩
    have ht_star : t ∈ T.star v := Finset.mem_filter.mpr ⟨ht_faces, hv_mem⟩
    exact Finset.sum_pos' (fun t' ht' => (hLface v t' ht').2.2.1 u hvu.symm)
      ⟨t, ht_star, (hLface v t ht_star).2.2.2 u hvu.symm hu_mem⟩
  · intro h
    have hsum_deriv : HasStrictFDerivAt
        (fun y : V → ℝ => ∑ v : V, T.angleSum (fun u => Real.exp (y u)) v)
        (∑ v : V, Lv v) x :=
      HasStrictFDerivAt.fun_sum fun v _ => hLv_deriv v
    have hconst : (fun y : V → ℝ => ∑ v : V, T.angleSum (fun u => Real.exp (y u)) v) =
        fun _ => Real.pi * T.faces.card := by
      funext y
      exact sum_angleSum_eq_pi_mul_card_faces T (fun u => Real.exp (y u))
        (fun u => Real.exp_pos (y u))
    rw [hconst] at hsum_deriv
    have hzero : HasStrictFDerivAt (fun _ : V → ℝ => (Real.pi * T.faces.card : ℝ)) 0 x :=
      hasStrictFDerivAt_const (𝕜 := ℝ) (Real.pi * T.faces.card : ℝ) x
    have heq : (∑ v : V, Lv v) = 0 := hsum_deriv.hasFDerivAt.unique hzero.hasFDerivAt
    have happ := congr_arg (fun f : (V → ℝ) →L[ℝ] ℝ => f h) heq
    simpa [L, ContinuousLinearMap.pi_apply] using happ

/-- Any weighted graph Laplacian `L` on a connected graph `G` with zero row and column sums
restricts to a continuous linear equivalence on `ZeroSum V`. -/
lemma laplacian_equiv_zeroSum [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (L : (V → ℝ) →L[ℝ] (V → ℝ))
    (hrow : ∀ v, ∑ u, L (Pi.single u 1) v = 0)
    (hoff : ∀ v u, u ≠ v → 0 ≤ L (Pi.single u 1) v)
    (hadj : ∀ v u, G.Adj v u → 0 < L (Pi.single u 1) v)
    (hcol : ∀ h, ∑ v, L h v = 0) :
    ∃ e : ZeroSum V ≃L[ℝ] ZeroSum V, ∀ h : ZeroSum V, (e h : V → ℝ) = L h := by
  let L₀ : ZeroSum V →ₗ[ℝ] ZeroSum V :=
    { toFun := fun h => ⟨L h.1, hcol h.1⟩
      map_add' := fun x y => by ext v; simp
      map_smul' := fun c x => by ext v; simp }
  have hdecomp : ∀ (x : V → ℝ) (v : V), L x v = ∑ u, x u * L (Pi.single u 1) v := by
    intro x v
    have hx : x = ∑ u : V, x u • Pi.single u (1 : ℝ) := by
      ext w
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, Finset.sum_apply]
  have hinj : Function.Injective L₀ := by
    rw [injective_iff_map_eq_zero]
    intro h hL
    have hL' : L h.1 = 0 := congrArg Subtype.val hL
    have : Nonempty V := hconn.nonempty
    obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ h.1 Finset.univ_nonempty
    let S : Set V := { v | h.1 v = h.1 v₀ }
    have hclosed : ∀ v ∈ S, ∀ u₀, G.Adj v u₀ → u₀ ∈ S := by
      intro v hv u₀ hadj_vu
      have hnonneg : ∀ u ∈ Finset.univ, 0 ≤ (h.1 v₀ - h.1 u) * L (Pi.single u 1) v := by
        intro u _
        by_cases huv : u = v
        · subst huv
          simp [S] at hv
          simp [hv]
        · exact mul_nonneg (sub_nonneg.mpr (hv₀_max u (Finset.mem_univ u))) (hoff v u huv)
      have hsum_zero : ∑ u : V, (h.1 v₀ - h.1 u) * L (Pi.single u 1) v = 0 := by
        have h1 : ∑ u : V, (h.1 v₀ - h.1 u) * L (Pi.single u 1) v =
            h.1 v₀ * (∑ u : V, L (Pi.single u 1) v) - ∑ u : V, h.1 u * L (Pi.single u 1) v := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [h1, hrow v, mul_zero, ← hdecomp h.1 v, hL', Pi.zero_apply, sub_zero]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero u₀ (Finset.mem_univ u₀)
      have hpos : L (Pi.single u₀ 1) v ≠ 0 := ne_of_gt (hadj v u₀ hadj_vu)
      have hsub : h.1 v₀ - h.1 u₀ = 0 := (mul_eq_zero.mp hterm).resolve_right hpos
      exact (sub_eq_zero.mp hsub).symm
    have hconst : ∀ u : V, h.1 u = h.1 v₀ := fun u => by
      obtain ⟨w⟩ := hconn v₀ u
      exact mem_of_walk_closed hclosed rfl w
    have hsum_h : ∑ u : V, h.1 u = 0 := h.2
    have hcard_mul : (Fintype.card V : ℝ) * h.1 v₀ = 0 := by
      simpa [hconst, Finset.sum_const, nsmul_eq_mul] using hsum_h
    have hv₀_zero : h.1 v₀ = 0 :=
      (mul_eq_zero.mp hcard_mul).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    ext u
    simp [hconst u, hv₀_zero]
  let e₀ : ZeroSum V ≃ₗ[ℝ] ZeroSum V :=
    LinearEquiv.ofBijective L₀ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨e₀.toContinuousLinearEquiv, fun h => rfl⟩

/-- Openness of the angle-sum image in the constant-sum hyperplane: for every normalized
positive radius assignment `r`, the image of `NormalizedPosRadius V` contains a relative
neighborhood of `T.angleSum r` in `{θ | ∑ v, θ v = π · |T.faces|}`. -/
theorem angleSum_image_open_in_hyperplane [Fintype V] (T : Triangulation V)
    (hconn : T.graph.Connected) (r : V → ℝ) (hr : r ∈ NormalizedPosRadius V) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ T.angleSum r ∈ U ∧
      U ∩ { θ | ∑ v, θ v = Real.pi * T.faces.card } ⊆
        (fun ρ => T.angleSum ρ) '' NormalizedPosRadius V := by
  have hr_pos : ∀ v, 0 < r v := hr.1
  have : Nonempty V := hconn.nonempty
  have : CompleteSpace (ZeroSum V) := FiniteDimensional.completeSpace ℝ (ZeroSum V)
  let x : V → ℝ := fun v => Real.log (r v)
  have hexp_x : (fun u => Real.exp (x u)) = r := by
    funext u
    exact Real.exp_log (hr_pos u)
  obtain ⟨L, hderiv, hrow, hoff, hadj, hcol⟩ :=
    exists_laplacian_hasStrictFDerivAt_logAngleSum T x
  obtain ⟨e, he⟩ := laplacian_equiv_zeroSum hconn L hrow hoff hadj hcol
  let Φ : ZeroSum V → ZeroSum V := fun y =>
    ⟨T.angleSum (fun u => Real.exp (x u + y.1 u)) - T.angleSum r, by
      change ∑ v, (T.angleSum (fun u => Real.exp (x u + y.1 u)) v - T.angleSum r v) = 0
      rw [Finset.sum_sub_distrib,
        sum_angleSum_eq_pi_mul_card_faces T _ (fun _ => Real.exp_pos _),
        sum_angleSum_eq_pi_mul_card_faces T r hr_pos, sub_self]⟩
  have hΦ0 : Φ 0 = 0 := by
    ext v
    simp [Φ, hexp_x]
  have h1 : HasStrictFDerivAt (fun y : ZeroSum V => x + (y : V → ℝ)) (ZeroSum V).subtypeL 0 := by
    simpa using (hasStrictFDerivAt_const x (0 : ZeroSum V)).add
      (ZeroSum V).subtypeL.hasStrictFDerivAt
  have hderiv_at :
      HasStrictFDerivAt (fun z : V → ℝ => T.angleSum (fun u => Real.exp (z u)))
        L (x + ((0 : ZeroSum V) : V → ℝ)) := by
    simpa using hderiv
  have hL_eq : L.comp (ZeroSum V).subtypeL =
      (ZeroSum V).subtypeL.comp (e : ZeroSum V →L[ℝ] ZeroSum V) := by
    ext y v
    exact congrFun (he y).symm v
  have hΦ_val : HasStrictFDerivAt (fun y : ZeroSum V => (Φ y : V → ℝ))
      ((ZeroSum V).subtypeL.comp (e : ZeroSum V →L[ℝ] ZeroSum V)) 0 := by
    have hsub := (hderiv_at.comp (0 : ZeroSum V) h1).sub
      (hasStrictFDerivAt_const (T.angleSum r) (0 : ZeroSum V))
    simpa [Φ, hL_eq] using hsub
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P_lin : (V → ℝ) →ₗ[ℝ] ZeroSum V :=
    { toFun := fun z => ⟨fun v => z v - (∑ u, z u) / (Fintype.card V : ℝ), by
        change ∑ v, (z v - (∑ u, z u) / (Fintype.card V : ℝ)) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hcard, sub_self]⟩
      map_add' := fun z₁ z₂ => by
        ext v
        simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib, add_div]
        ring
      map_smul' := fun c z => by
        ext v
        simp [← Finset.mul_sum, mul_div_assoc]
        ring }
  let P : (V → ℝ) →L[ℝ] ZeroSum V := P_lin.toContinuousLinearMap
  have hP_coe : ∀ y : ZeroSum V, P (y : V → ℝ) = y := by
    intro y
    ext v
    have hy : ∑ u, (y : V → ℝ) u = 0 := y.2
    simp [P, P_lin, hy]
  have hΦ_eq : (fun y : ZeroSum V => P (Φ y : V → ℝ)) = Φ := by
    funext y
    exact hP_coe (Φ y)
  have hPe : P.comp ((ZeroSum V).subtypeL.comp (e : ZeroSum V →L[ℝ] ZeroSum V)) =
      (e : ZeroSum V →L[ℝ] ZeroSum V) := by
    ext y v
    exact congrFun (congrArg Subtype.val (hP_coe (e y))) v
  have hΦ : HasStrictFDerivAt Φ (e : ZeroSum V →L[ℝ] ZeroSum V) 0 := by
    simpa [Function.comp_def, hΦ_eq, hPe] using P.hasStrictFDerivAt.comp (0 : ZeroSum V) hΦ_val
  have hmap : Filter.map Φ (𝓝 (0 : ZeroSum V)) = 𝓝 (0 : ZeroSum V) := by
    simpa [hΦ0] using hΦ.map_nhds_eq_of_equiv
  have hrange_nhds : Set.range Φ ∈ 𝓝 (0 : ZeroSum V) := by
    rw [← hmap]
    exact Filter.mem_map.mpr (Filter.univ_mem' fun y => Set.mem_range_self y)
  obtain ⟨W, hW_sub, hW_open, h0W⟩ := mem_nhds_iff.mp hrange_nhds
  obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp hW_open
  refine ⟨(fun θ => θ - T.angleSum r) ⁻¹' U₀,
    hU₀_open.preimage (continuous_id.sub continuous_const), ?_, ?_⟩
  · have h0U₀ : (0 : V → ℝ) ∈ U₀ := by
      have : (0 : ZeroSum V) ∈ Subtype.val ⁻¹' U₀ := by rwa [hU₀_eq]
      simpa using this
    simpa using h0U₀
  · rintro θ ⟨hθU, hθsum⟩
    have hw_mem : θ - T.angleSum r ∈ ZeroSum V := by
      change ∑ v, (θ v - T.angleSum r v) = 0
      rw [Finset.sum_sub_distrib, hθsum,
        sum_angleSum_eq_pi_mul_card_faces T r hr_pos, sub_self]
    let w : ZeroSum V := ⟨θ - T.angleSum r, hw_mem⟩
    have hwW : w ∈ W := by
      rw [← hU₀_eq]
      exact hθU
    obtain ⟨y, hy⟩ := hW_sub hwW
    let ρ₀ : V → ℝ := fun u => Real.exp (x u + y.1 u)
    have hs : 0 < ∑ u : V, ρ₀ u :=
      Finset.sum_pos (fun u _ => Real.exp_pos _) Finset.univ_nonempty
    refine ⟨fun u => (∑ w : V, ρ₀ w)⁻¹ * ρ₀ u, ⟨fun u => mul_pos (inv_pos.mpr hs) (Real.exp_pos _),
      ?_⟩, ?_⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    · funext v
      dsimp only
      rw [angleSum_scale T ρ₀ (∑ w : V, ρ₀ w)⁻¹ (inv_pos.mpr hs) v]
      have hyv : T.angleSum ρ₀ v - T.angleSum r v = θ v - T.angleSum r v :=
        congrFun (congrArg Subtype.val hy) v
      linarith

/-! ### Thurston's Characterization of the Angle-Sum Image -/

/-- `ThurstonPolytope T` is convex (hence connected). -/
lemma convex_thurstonPolytope [Fintype V] (T : Triangulation V) :
    Convex ℝ (ThurstonPolytope T) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hθ₁.1, hθ₂.1]
    rw [← add_mul, hab, one_mul]
  · intro A hA hAuniv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hθ₁.2 A hA hAuniv
    have h2 := hθ₂.2 A hA hAuniv
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact h2
    · have hlt : a * ∑ v ∈ A, θ₁ v < a * (Real.pi * (facesMeeting T A).card) :=
        mul_lt_mul_of_pos_left h1 ha'
      have hle : b * ∑ v ∈ A, θ₂ v ≤ b * (Real.pi * (facesMeeting T A).card) :=
        mul_le_mul_of_nonneg_left h2.le hb
      have hsum : a * (Real.pi * (facesMeeting T A).card) +
          b * (Real.pi * (facesMeeting T A).card) = Real.pi * (facesMeeting T A).card := by
        rw [← add_mul, hab, one_mul]
      linarith

/-- Thurston's theorem for prescribed angle sums: on a connected triangulation `T`, the
angle-sum map sends the normalized positive radius simplex onto `ThurstonPolytope T`. -/
theorem angleSum_image_eq_thurstonPolytope [Fintype V] (T : Triangulation V)
    (hconn : T.graph.Connected) :
    (fun r => T.angleSum r) '' NormalizedPosRadius V = ThurstonPolytope T := by
  set S : Set (V → ℝ) := (fun r => T.angleSum r) '' NormalizedPosRadius V
  have hsub : S ⊆ ThurstonPolytope T := by
    rintro θ ⟨r, hr, rfl⟩
    exact angleSum_mem_thurstonPolytope T hconn r hr.1
  refine Set.Subset.antisymm hsub ?_
  have hpre : IsPreconnected (ThurstonPolytope T) :=
    (convex_thurstonPolytope T).isPreconnected
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hcard
  let r₀ : V → ℝ := fun _ => (Fintype.card V : ℝ)⁻¹
  have hr₀ : r₀ ∈ NormalizedPosRadius V := by
    refine ⟨fun _ => inv_pos.mpr hcard_pos, ?_⟩
    simp [r₀, mul_inv_cancel₀ hcard_pos.ne']
  have hS_ne : (ThurstonPolytope T ∩ S).Nonempty :=
    ⟨T.angleSum r₀, hsub ⟨r₀, hr₀, rfl⟩, ⟨r₀, hr₀, rfl⟩⟩
  let u : Set (V → ℝ) :=
    ⋃ (U : Set (V → ℝ)) (_ : IsOpen U)
      (_ : U ∩ { θ | ∑ v, θ v = Real.pi * T.faces.card } ⊆ S), U
  have hu_open : IsOpen u :=
    isOpen_iUnion fun _ => isOpen_iUnion fun hU => isOpen_iUnion fun _ => hU
  have hSu : S ⊆ u := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨U, hU, hmem, hUsub⟩ := angleSum_image_open_in_hyperplane T hconn r hr
    exact Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨hU, Set.mem_iUnion.mpr ⟨hUsub, hmem⟩⟩⟩
  have hPu : ThurstonPolytope T ∩ u ⊆ S := by
    rintro θ ⟨hθP, hθu⟩
    rcases Set.mem_iUnion.mp hθu with ⟨U, hθu⟩
    rcases Set.mem_iUnion.mp hθu with ⟨_, hθu⟩
    rcases Set.mem_iUnion.mp hθu with ⟨hUsub, hmem⟩
    exact hUsub ⟨hmem, hθP.1⟩
  let v : Set (V → ℝ) := (closure S)ᶜ
  have hv_open : IsOpen v := isClosed_closure.isOpen_compl
  have hPuv : ThurstonPolytope T ⊆ u ∪ v := by
    intro θ hθ
    by_cases hθS : θ ∈ S
    · exact Or.inl (hSu hθS)
    · exact Or.inr (fun hcl => hθS (angleSum_image_closed_in_thurstonPolytope T hconn θ hθ hcl))
  intro θ hθ
  by_contra hθS
  have hPv_ne : (ThurstonPolytope T ∩ v).Nonempty :=
    ⟨θ, hθ, fun hcl => hθS (angleSum_image_closed_in_thurstonPolytope T hconn θ hθ hcl)⟩
  have hPu_ne : (ThurstonPolytope T ∩ u).Nonempty :=
    hS_ne.mono (Set.inter_subset_inter_right _ hSu)
  obtain ⟨x, hxP, hxu, hxv⟩ := hpre u v hu_open hv_open hPuv hPu_ne hPv_ne
  exact hxv (subset_closure (hPu ⟨hxP, hxu⟩))

/-- Thurston's bijection: on a connected triangulation `T`, the angle-sum map is a bijection
from `NormalizedPosRadius V` onto `ThurstonPolytope T`. -/
theorem angleSum_bijOn_thurstonPolytope [Fintype V] (T : Triangulation V)
    (hconn : T.graph.Connected) :
    Set.BijOn (fun r => T.angleSum r) (NormalizedPosRadius V) (ThurstonPolytope T) :=
  ⟨fun r hr => angleSum_mem_thurstonPolytope T hconn r hr.1,
    angleSum_injOn_normalizedPosRadius T hconn,
    (angleSum_image_eq_thurstonPolytope T hconn).symm.subset⟩

end PaperLib.Geometry.Euclidean.CirclePackingFdn.PackingRigidity
