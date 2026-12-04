module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Geometry.Euclidean.CirclePackingFdn.RadiusAngleSum

/-!
# Planar Triangulations, Radius Vectors, and Triangle Angle Sums

This module develops the Euclidean triangle angle function determined by three mutually tangent
circles of positive radii, together with combinatorial triangulations, positive radius vectors,
and vertex angle sums.

## Main definitions
* `triangleCos`, `triangleAngle`: The cosine and angle at the circle of radius `a` in a Euclidean
  triangle formed by three mutually tangent circles of radii `a, b, c > 0`.
* `Triangulation`: A finite combinatorial triangulation given by a finite set of 3-element faces.
* `Triangulation.star`, `Triangulation.graph`: The star of a vertex and the 1-skeleton graph.
* `faceAngle`, `Triangulation.angleSum`: The Euclidean angle of a face at a vertex and the total
  angle sum `θ_v(r)` around a vertex `v` for a radius assignment `r : V → ℝ`.

## Main results
* `triangleAngle_sum_eq_pi`: The three angles of a tangent-circle triangle sum to `π`.
* `angleSum_strictAnti_self`: Increasing the radius at `v` strictly decreases `θ_v(r)`.
* `angleSum_strictMono_neighbor`: Increasing the radius at a neighbor of `v` strictly increases
  `θ_v(r)`.
* `angleSum_mono_of_le`: Pointwise comparison principle for angle sums.
* `continuousAt_angleSum`: Continuity of `θ_v` on the positive radius cone.
* `sum_angleSum_eq_pi_mul_card_faces`: The total angle sum across all vertices equals `π * |F|`.
* `tendsto_angleSum_zero`, `tendsto_angleSum_atTop`: Limiting behavior of `θ_v(r)` as `r_v → 0⁺`
  and `r_v → +∞`.
-/

section TriangleAngle

/-- The cosine of the Euclidean angle at the vertex of radius `a` in the triangle formed by
three mutually tangent circles of radii `a`, `b`, and `c` (with side lengths `a + b`, `a + c`,
and `b + c`). -/
noncomputable def triangleCos (a b c : ℝ) : ℝ :=
  1 - 2 * b * c / ((a + b) * (a + c))

/-- The Euclidean angle at the vertex of radius `a` in the triangle formed by three mutually
tangent circles of radii `a`, `b`, and `c`. -/
noncomputable def triangleAngle (a b c : ℝ) : ℝ :=
  Real.arccos (triangleCos a b c)

/-- Law of cosines representation of `triangleCos` for a triangle with side lengths
`a + b`, `a + c`, and `b + c`. -/
lemma triangleCos_eq_law_of_cosines (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    triangleCos a b c =
      ((a + b) ^ 2 + (a + c) ^ 2 - (b + c) ^ 2) / (2 * (a + b) * (a + c)) := by
  unfold triangleCos
  have hab : a + b ≠ 0 := by linarith
  have hac : a + c ≠ 0 := by linarith
  field_simp
  ring

/-- Symmetry of `triangleAngle` in the two opposite radii. -/
lemma triangleAngle_comm (a b c : ℝ) : triangleAngle a b c = triangleAngle a c b := by
  simp only [triangleAngle, triangleCos]
  ring_nf

/-- For positive radii, `triangleCos a b c` lies strictly in `(-1, 1)`. -/
lemma triangleCos_mem_Ioo (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    -1 < triangleCos a b c ∧ triangleCos a b c < 1 := by
  unfold triangleCos
  have hden : 0 < (a + b) * (a + c) := by positivity
  have hpos : 0 < 2 * b * c / ((a + b) * (a + c)) := by positivity
  have hlt : 2 * b * c / ((a + b) * (a + c)) < 2 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  constructor <;> linarith

/-- For positive radii, `triangleAngle a b c` lies strictly in `(0, π)`. -/
lemma triangleAngle_mem_Ioo (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < triangleAngle a b c ∧ triangleAngle a b c < Real.pi :=
  ⟨Real.arccos_pos.mpr (triangleCos_mem_Ioo a b c ha hb hc).2,
    Real.arccos_lt_pi.mpr (triangleCos_mem_Ioo a b c ha hb hc).1⟩

/-- The cosine of `triangleAngle a b c` equals `triangleCos a b c` for positive radii. -/
lemma cos_triangleAngle (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.cos (triangleAngle a b c) = triangleCos a b c :=
  Real.cos_arccos (le_of_lt (triangleCos_mem_Ioo a b c ha hb hc).1)
    (le_of_lt (triangleCos_mem_Ioo a b c ha hb hc).2)

/-- Explicit formula for the sine of `triangleAngle a b c` for positive radii. -/
lemma sin_triangleAngle (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.sin (triangleAngle a b c) =
      2 * Real.sqrt (a * b * c * (a + b + c)) / ((a + b) * (a + c)) := by
  rw [triangleAngle, Real.sin_arccos]
  have hden : 0 < (a + b) * (a + c) := by positivity
  have hsq : 1 - triangleCos a b c ^ 2 =
      (2 ^ 2 * (a * b * c * (a + b + c))) / ((a + b) * (a + c)) ^ 2 := by
    rw [triangleCos]
    field_simp
    ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hden.le]

/-- The three interior angles of a Euclidean triangle formed by three mutually tangent circles
of positive radii sum to `π`. -/
theorem triangleAngle_sum_eq_pi (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    triangleAngle a b c + triangleAngle b a c + triangleAngle c a b = Real.pi := by
  set α := triangleAngle a b c
  set β := triangleAngle b a c
  set γ := triangleAngle c a b
  have hα := triangleAngle_mem_Ioo a b c ha hb hc
  have hβ := triangleAngle_mem_Ioo b a c hb ha hc
  have hγ := triangleAngle_mem_Ioo c a b hc ha hb
  have hcα : Real.cos α = triangleCos a b c := cos_triangleAngle a b c ha hb hc
  have hcβ : Real.cos β = triangleCos b a c := cos_triangleAngle b a c hb ha hc
  have hcγ : Real.cos γ = triangleCos c a b := cos_triangleAngle c a b hc ha hb
  have hsα : Real.sin α = 2 * Real.sqrt (a * b * c * (a + b + c)) / ((a + b) * (a + c)) :=
    sin_triangleAngle a b c ha hb hc
  have hsβ : Real.sin β = 2 * Real.sqrt (a * b * c * (a + b + c)) / ((b + a) * (b + c)) := by
    rw [sin_triangleAngle b a c hb ha hc]
    have h_comm : b * a * c * (b + a + c) = a * b * c * (a + b + c) := by ring
    rw [h_comm]
  have hS_sq : Real.sqrt (a * b * c * (a + b + c)) ^ 2 = a * b * c * (a + b + c) :=
    Real.sq_sqrt (by positivity)
  have hsin_pos : 0 < Real.sin (α + β) := by
    rw [Real.sin_add, hsα, hsβ, hcα, hcβ, triangleCos, triangleCos]
    have h_eq :
        2 * Real.sqrt (a * b * c * (a + b + c)) / ((a + b) * (a + c)) *
            (1 - 2 * a * c / ((b + a) * (b + c))) +
          (1 - 2 * b * c / ((a + b) * (a + c))) *
            (2 * Real.sqrt (a * b * c * (a + b + c)) / ((b + a) * (b + c))) =
        2 * Real.sqrt (a * b * c * (a + b + c)) / ((a + c) * (b + c)) := by
      field_simp
      ring
    rw [h_eq]
    positivity
  have hαβ_le : α + β ≤ Real.pi := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ Real.sin (α + β - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h1
    linarith
  have hcos_eq : Real.cos (α + β) = Real.cos (Real.pi - γ) := by
    rw [Real.cos_add, Real.cos_pi_sub, hcα, hcβ, hcγ, hsα, hsβ,
      triangleCos, triangleCos, triangleCos]
    have h_mul :
        2 * Real.sqrt (a * b * c * (a + b + c)) / ((a + b) * (a + c)) *
          (2 * Real.sqrt (a * b * c * (a + b + c)) / ((b + a) * (b + c))) =
        4 * (a * b * c * (a + b + c)) / ((a + b) * (a + c) * ((b + a) * (b + c))) := by
      rw [div_mul_div_comm]
      congr 1
      calc
        2 * Real.sqrt (a * b * c * (a + b + c)) * (2 * Real.sqrt (a * b * c * (a + b + c)))
            = 4 * Real.sqrt (a * b * c * (a + b + c)) ^ 2 := by ring
        _ = 4 * (a * b * c * (a + b + c)) := by rw [hS_sq]
    rw [h_mul]
    field_simp
    ring
  have h_eq : α + β = Real.pi - γ := by
    rw [← Real.arccos_cos (by linarith : 0 ≤ α + β) hαβ_le, hcos_eq,
      Real.arccos_cos (by linarith : 0 ≤ Real.pi - γ) (by linarith : Real.pi - γ ≤ Real.pi)]
  linarith

/-- Scale invariance of `triangleAngle` under positive rescaling of all three radii. -/
lemma triangleAngle_scale (s a b c : ℝ) (hs : 0 < s) :
    triangleAngle (s * a) (s * b) (s * c) = triangleAngle a b c := by
  simp only [triangleAngle, triangleCos]
  congr 2
  have hs2 : s * s ≠ 0 := mul_ne_zero hs.ne' hs.ne'
  calc
    2 * (s * b) * (s * c) / ((s * a + s * b) * (s * a + s * c))
      = (s * s * (2 * b * c)) / (s * s * ((a + b) * (a + c))) := by
        congr 1 <;> ring
    _ = 2 * b * c / ((a + b) * (a + c)) := mul_div_mul_left _ _ hs2

/-- `triangleAngle` is strictly decreasing in the radius at the angle vertex. -/
lemma triangleAngle_strictAnti_left (a₁ a₂ b c : ℝ)
    (ha₁ : 0 < a₁) (h : a₁ < a₂) (hb : 0 < b) (hc : 0 < c) :
    triangleAngle a₂ b c < triangleAngle a₁ b c := by
  have ha₂ : 0 < a₂ := ha₁.trans h
  apply Real.arccos_lt_arccos
  · exact le_of_lt (triangleCos_mem_Ioo a₁ b c ha₁ hb hc).1
  · simp only [triangleCos]
    have hden : (a₁ + b) * (a₁ + c) < (a₂ + b) * (a₂ + c) := by nlinarith
    have hdiv : 2 * b * c / ((a₂ + b) * (a₂ + c)) < 2 * b * c / ((a₁ + b) * (a₁ + c)) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hden
    linarith
  · exact le_of_lt (triangleCos_mem_Ioo a₂ b c ha₂ hb hc).2

/-- `triangleAngle` is strictly increasing in an opposite radius. -/
lemma triangleAngle_strictMono_mid (a b₁ b₂ c : ℝ)
    (ha : 0 < a) (hb₁ : 0 < b₁) (h : b₁ < b₂) (hc : 0 < c) :
    triangleAngle a b₁ c < triangleAngle a b₂ c := by
  have hb₂ : 0 < b₂ := hb₁.trans h
  have h₁ := triangleCos_mem_Ioo a b₁ c ha hb₁ hc
  have h₂ := triangleCos_mem_Ioo a b₂ c ha hb₂ hc
  have hlt : triangleCos a b₂ c < triangleCos a b₁ c := by
    rw [← sub_pos]
    have hdiff : triangleCos a b₁ c - triangleCos a b₂ c =
        2 * a * c * (b₂ - b₁) / ((a + b₁) * (a + b₂) * (a + c)) := by
      simp only [triangleCos]
      field_simp
      ring
    rw [hdiff]
    have hsub : 0 < b₂ - b₁ := sub_pos.mpr h
    positivity
  exact Real.strictAntiOn_arccos ⟨le_of_lt h₂.1, le_of_lt h₂.2⟩ ⟨le_of_lt h₁.1, le_of_lt h₁.2⟩ hlt

/-- `triangleAngle` is nondecreasing in the two opposite radii. -/
lemma triangleAngle_mono_of_le (a b₁ b₂ c₁ c₂ : ℝ)
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    triangleAngle a b₁ c₁ ≤ triangleAngle a b₂ c₂ := by
  have h1 : triangleAngle a b₁ c₁ ≤ triangleAngle a b₂ c₁ := by
    rcases hb.eq_or_lt with rfl | hb_lt
    · exact le_rfl
    · exact le_of_lt (triangleAngle_strictMono_mid a b₁ b₂ c₁ ha hb₁ hb_lt hc₁)
  have h2 : triangleAngle a b₂ c₁ ≤ triangleAngle a b₂ c₂ := by
    rw [triangleAngle_comm a b₂ c₁, triangleAngle_comm a b₂ c₂]
    rcases hc.eq_or_lt with rfl | hc_lt
    · exact le_rfl
    · exact le_of_lt (triangleAngle_strictMono_mid a c₁ c₂ b₂ ha hc₁ hc_lt (hb₁.trans_le hb))
  exact h1.trans h2

/-- As the radius at the angle vertex tends to `0⁺`, `triangleAngle` tends to `π`. -/
lemma tendsto_triangleAngle_zero (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Filter.Tendsto (fun a => triangleAngle a b c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
  have hbc : (0 + b) * (0 + c) ≠ 0 := by positivity
  have hcont : ContinuousAt (fun a => triangleAngle a b c) 0 := by
    unfold triangleAngle triangleCos
    refine Real.continuous_arccos.continuousAt.comp ?_
    exact continuousAt_const.sub (continuousAt_const.div
      ((continuousAt_id.add continuousAt_const).mul (continuousAt_id.add continuousAt_const)) hbc)
  have hval : triangleAngle 0 b c = Real.pi := by
    simp only [triangleAngle, triangleCos, zero_add]
    have hbc' : b * c ≠ 0 := by positivity
    rw [show 1 - 2 * b * c / (b * c) = -1 by field_simp; ring, Real.arccos_neg_one]
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- As the radius at the angle vertex tends to `+∞`, `triangleAngle` tends to `0`. -/
lemma tendsto_triangleAngle_atTop (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Filter.Tendsto (fun a => triangleAngle a b c) Filter.atTop (nhds 0) := by
  have h3 : Filter.Tendsto (fun a : ℝ => (a + b) * (a + c)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' Filter.atTop
      (Filter.eventually_atTop.2 ⟨1, fun a ha => by dsimp; nlinarith⟩) Filter.tendsto_id
  have h4 : Filter.Tendsto (fun a : ℝ => 2 * b * c / ((a + b) * (a + c))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h3
  have h5 : Filter.Tendsto (fun a : ℝ => triangleCos a b c) Filter.atTop (nhds 1) := by
    simpa [triangleCos] using tendsto_const_nhds.sub h4
  have h6 : Filter.Tendsto (fun a : ℝ => triangleAngle a b c) Filter.atTop (nhds (Real.arccos 1)) :=
    (Real.continuous_arccos.tendsto 1).comp h5
  rwa [Real.arccos_one] at h6

end TriangleAngle

section TriangulationAngleSum

/-- A finite combinatorial triangulation on a vertex type `V`, specified by a finite set of
3-element subsets representing triangular faces. -/
structure Triangulation (V : Type*) [DecidableEq V] where
  /-- The finite set of triangular faces. -/
  faces : Finset (Finset V)
  /-- Every face consists of exactly three distinct vertices. -/
  card_face : ∀ t ∈ faces, t.card = 3

/-- The star of a vertex `v` in a triangulation `T`, consisting of all faces containing `v`. -/
def Triangulation.star {V : Type*} [DecidableEq V] (T : Triangulation V) (v : V) :
    Finset (Finset V) :=
  T.faces.filter (v ∈ ·)

/-- The 1-skeleton simple graph of a triangulation `T`, where two distinct vertices are adjacent
if and only if they belong to a common triangular face. -/
def Triangulation.graph {V : Type*} [DecidableEq V] (T : Triangulation V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ t ∈ T.faces, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The Euclidean angle of a triangular face `t` at vertex `v` induced by a radius assignment
`r : V → ℝ`, written symmetrically using products over `t.erase v`. -/
noncomputable def faceAngle {V : Type*} [DecidableEq V] (r : V → ℝ) (v : V) (t : Finset V) : ℝ :=
  Real.arccos (1 - 2 * (∏ x ∈ t.erase v, r x) / (∏ x ∈ t.erase v, (r v + r x)))

/-- The vertex angle sum `θ_v(r)` of a triangulation `T` at vertex `v` for a radius assignment
`r : V → ℝ`. -/
noncomputable def Triangulation.angleSum {V : Type*} [DecidableEq V]
    (T : Triangulation V) (r : V → ℝ) (v : V) : ℝ :=
  ∑ t ∈ T.star v, faceAngle r v t

/-- On a 3-element face `{v, u, w}`, `faceAngle` coincides with `triangleAngle`. -/
lemma faceAngle_eq_triangleAngle {V : Type*} [DecidableEq V] (r : V → ℝ) (v u w : V)
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    faceAngle r v {v, u, w} = triangleAngle (r v) (r u) (r w) := by
  have hv : v ∉ ({u, w} : Finset V) := by simp [hvu, hvw]
  have herase : ({v, u, w} : Finset V).erase v = {u, w} := Finset.erase_insert hv
  simp only [faceAngle, triangleAngle, triangleCos, herase, Finset.prod_pair huw]
  ring_nf

/-- The sum of the three vertex angles of a triangular face equals `π` for positive radii. -/
lemma sum_faceAngle_eq_pi {V : Type*} [DecidableEq V] (r : V → ℝ) (t : Finset V)
    (ht : t.card = 3) (hr : ∀ x ∈ t, 0 < r x) :
    ∑ v ∈ t, faceAngle r v t = Real.pi := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht
  have ha : faceAngle r a {a, b, c} = triangleAngle (r a) (r b) (r c) :=
    faceAngle_eq_triangleAngle r a b c hab hac hbc
  have hb : faceAngle r b {a, b, c} = triangleAngle (r b) (r a) (r c) := by
    have h : ({a, b, c} : Finset V) = {b, a, c} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [h]
    exact faceAngle_eq_triangleAngle r b a c hab.symm hbc hac
  have hc : faceAngle r c {a, b, c} = triangleAngle (r c) (r a) (r b) := by
    have h : ({a, b, c} : Finset V) = {c, a, b} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [h]
    exact faceAngle_eq_triangleAngle r c a b hac.symm hbc.symm hab
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, ha, hb, hc, ← add_assoc]
  exact triangleAngle_sum_eq_pi (r a) (r b) (r c) (hr a (by simp)) (hr b (by simp))
    (hr c (by simp))

/-- Vertex angle sums are invariant under positive global rescaling of the radius vector. -/
theorem angleSum_scale {V : Type*} [DecidableEq V] (T : Triangulation V) (r : V → ℝ)
    (s : ℝ) (hs : 0 < s) (v : V) :
    T.angleSum (fun x => s * r x) v = T.angleSum r v := by
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [faceAngle, ← mul_add, Finset.prod_mul_distrib, Finset.prod_const]
  rw [mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')]

/-- Strict monotonicity in the self-radius: if `v` lies in at least one face, increasing `r v`
strictly decreases the angle sum `θ_v(r)`. -/
theorem angleSum_strictAnti_self {V : Type*} [DecidableEq V] (T : Triangulation V)
    (r : V → ℝ) (hr : ∀ x, 0 < r x) (v : V) (hv : (T.star v).Nonempty)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    T.angleSum (Function.update r v b) v < T.angleSum (Function.update r v a) v := by
  simp only [Triangulation.angleSum]
  apply Finset.sum_lt_sum_of_nonempty hv
  intro t ht
  rw [Triangulation.star, Finset.mem_filter] at ht
  rcases ht with ⟨ht_faces, hvt⟩
  have hcard : (t.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hvt, T.card_face t ht_faces]
  rcases Finset.card_eq_two.mp hcard with ⟨u, w, huw, herase⟩
  have hvu : v ≠ u := by
    intro h
    have hvmem : v ∈ t.erase v := by rw [herase, h]; simp
    exact (Finset.mem_erase.mp hvmem).1 rfl
  have hvw : v ≠ w := by
    intro h
    have hvmem : v ∈ t.erase v := by rw [herase, h]; simp
    exact (Finset.mem_erase.mp hvmem).1 rfl
  have ht_eq : t = {v, u, w} := by
    rw [← Finset.insert_erase hvt, herase]
  rw [ht_eq, faceAngle_eq_triangleAngle _ v u w hvu hvw huw,
    faceAngle_eq_triangleAngle _ v u w hvu hvw huw]
  simp only [Function.update_self, Function.update_of_ne hvu.symm, Function.update_of_ne hvw.symm]
  exact triangleAngle_strictAnti_left a b (r u) (r w) ha hab (hr u) (hr w)

/-- Strict monotonicity in a neighbor radius: if `u` is adjacent to `v` in the 1-skeleton of `T`,
increasing `r u` strictly increases the angle sum `θ_v(r)`. -/
theorem angleSum_strictMono_neighbor {V : Type*} [DecidableEq V] (T : Triangulation V)
    (r : V → ℝ) (hr : ∀ x, 0 < r x) (v u : V) (hadj : T.graph.Adj v u)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    T.angleSum (Function.update r u a) v < T.angleSum (Function.update r u b) v := by
  obtain ⟨hvu, t₀, ht₀, hv₀, hu₀⟩ := hadj
  have hlt : ∀ t ∈ T.star v, u ∈ t →
      faceAngle (Function.update r u a) v t < faceAngle (Function.update r u b) v t := by
    intro t ht hu
    obtain ⟨htf, hv⟩ := Finset.mem_filter.mp ht
    have hcard : ((t.erase v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu.symm, hu⟩),
        Finset.card_erase_of_mem hv, T.card_face t htf]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hwm : w ∈ (t.erase v).erase u := by rw [hw]; exact Finset.mem_singleton_self w
    have hwu : w ≠ u := (Finset.mem_erase.mp hwm).1
    have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1
    have hwt : w ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).2
    have ht_eq : t = {v, u, w} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        right; right
        have hx' : x ∈ (t.erase v).erase u :=
          Finset.mem_erase.mpr ⟨hxu, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩
        rw [hw, Finset.mem_singleton] at hx'
        exact hx'
      · rintro (rfl | rfl | rfl) <;> assumption
    rw [ht_eq, faceAngle_eq_triangleAngle _ v u w hvu hwv.symm hwu.symm,
      faceAngle_eq_triangleAngle _ v u w hvu hwv.symm hwu.symm]
    simp only [Function.update_self, Function.update_of_ne hvu, Function.update_of_ne hwu]
    exact triangleAngle_strictMono_mid (r v) a b (r w) (hr v) ha hab (hr w)
  refine Finset.sum_lt_sum (fun t ht => ?_) ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, hv₀⟩,
    hlt t₀ (Finset.mem_filter.mpr ⟨ht₀, hv₀⟩) hu₀⟩
  by_cases hu : u ∈ t
  · exact le_of_lt (hlt t ht hu)
  · apply le_of_eq
    have h1 : ∏ x ∈ t.erase v, Function.update r u a x =
        ∏ x ∈ t.erase v, Function.update r u b x :=
      Finset.prod_congr rfl fun x hx => by
        have hxu : x ≠ u := fun h => hu (h ▸ Finset.mem_of_mem_erase hx)
        rw [Function.update_of_ne hxu, Function.update_of_ne hxu]
    have h2 : ∏ x ∈ t.erase v, (r v + Function.update r u a x) =
        ∏ x ∈ t.erase v, (r v + Function.update r u b x) :=
      Finset.prod_congr rfl fun x hx => by
        have hxu : x ≠ u := fun h => hu (h ▸ Finset.mem_of_mem_erase hx)
        rw [Function.update_of_ne hxu, Function.update_of_ne hxu]
    simp only [faceAngle, Function.update_of_ne hvu, h1, h2]

/-- Pointwise comparison principle: if `r₁ ≤ r₂` everywhere and `r₁ v = r₂ v`, then
`θ_v(r₁) ≤ θ_v(r₂)`. -/
theorem angleSum_mono_of_le {V : Type*} [DecidableEq V] (T : Triangulation V)
    (r₁ r₂ : V → ℝ) (hr₁ : ∀ x, 0 < r₁ x) (hle : ∀ x, r₁ x ≤ r₂ x) (v : V)
    (hv : r₁ v = r₂ v) :
    T.angleSum r₁ v ≤ T.angleSum r₂ v := by
  unfold Triangulation.angleSum
  apply Finset.sum_le_sum
  intro t ht
  simp only [Triangulation.star, Finset.mem_filter] at ht
  have hcard : (t.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem ht.2, T.card_face t ht.1]
  obtain ⟨u, w, huw, heq⟩ := Finset.card_eq_two.mp hcard
  have hvu : v ≠ u := by
    rintro rfl
    have : v ∈ t.erase v := by simp [heq]
    simp at this
  have hvw : v ≠ w := by
    rintro rfl
    have : v ∈ t.erase v := by simp [heq]
    simp at this
  have ht_eq : t = {v, u, w} := by
    rw [← Finset.insert_erase ht.2, heq]
  rw [ht_eq, faceAngle_eq_triangleAngle r₁ v u w hvu hvw huw,
    faceAngle_eq_triangleAngle r₂ v u w hvu hvw huw, ← hv]
  exact triangleAngle_mono_of_le (r₁ v) (r₁ u) (r₂ u) (r₁ w) (r₂ w)
    (hr₁ v) (hr₁ u) (hle u) (hr₁ w) (hle w)

/-- Continuity of the vertex angle sum `r ↦ θ_v(r)` at every positive radius vector. -/
theorem continuousAt_angleSum {V : Type*} [DecidableEq V] (T : Triangulation V)
    (r : V → ℝ) (hr : ∀ x, 0 < r x) (v : V) :
    ContinuousAt (fun ρ : V → ℝ => T.angleSum ρ v) r := by
  unfold Triangulation.angleSum faceAngle
  fun_prop (disch := exact ne_of_gt (Finset.prod_pos fun x _ => add_pos (hr v) (hr x)))

/-- The sum of all vertex angle sums across a finite triangulation equals `π` times the number
of triangular faces. -/
theorem sum_angleSum_eq_pi_mul_card_faces {V : Type*} [DecidableEq V] [Fintype V]
    (T : Triangulation V) (r : V → ℝ) (hr : ∀ x, 0 < r x) :
    ∑ v : V, T.angleSum r v = Real.pi * T.faces.card := by
  simp only [Triangulation.angleSum, Triangulation.star, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    ∑ t ∈ T.faces, ∑ v : V, (if v ∈ t then faceAngle r v t else 0)
      = ∑ t ∈ T.faces, ∑ v ∈ t, faceAngle r v t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ _t ∈ T.faces, Real.pi :=
        Finset.sum_congr rfl fun t ht =>
          sum_faceAngle_eq_pi r t (T.card_face t ht) (fun x _ => hr x)
    _ = Real.pi * T.faces.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- As `r v → 0⁺` with all other radii fixed and positive, `θ_v(r)` tends to `π * |star(v)|`. -/
theorem tendsto_angleSum_zero {V : Type*} [DecidableEq V] (T : Triangulation V)
    (r : V → ℝ) (hr : ∀ x, 0 < r x) (v : V) :
    Filter.Tendsto (fun a => T.angleSum (Function.update r v a) v)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * (T.star v).card)) := by
  simp only [Triangulation.angleSum]
  have hsum : Real.pi * (T.star v).card = ∑ _t ∈ T.star v, Real.pi := by
    simp [mul_comm]
  rw [hsum]
  have hface : ∀ t ∈ T.star v,
      Filter.Tendsto (fun a => faceAngle (Function.update r v a) v t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
    intro t ht
    rw [Triangulation.star, Finset.mem_filter] at ht
    obtain ⟨ht_mem, hv_mem⟩ := ht
    have hcard : (t.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv_mem, T.card_face t ht_mem]
    obtain ⟨u, w, huw, herase⟩ := Finset.card_eq_two.mp hcard
    have hvu : v ≠ u := by
      rintro rfl
      have : v ∈ t.erase v := by simp [herase]
      exact (Finset.mem_erase.mp this).1 rfl
    have hvw : v ≠ w := by
      rintro rfl
      have : v ∈ t.erase v := by simp [herase]
      exact (Finset.mem_erase.mp this).1 rfl
    have ht_eq : t = {v, u, w} := by
      rw [← Finset.insert_erase hv_mem, herase]
    have hfun : (fun a => faceAngle (Function.update r v a) v t) =
        (fun a => triangleAngle a (r u) (r w)) := by
      funext a
      rw [ht_eq, faceAngle_eq_triangleAngle _ v u w hvu hvw huw]
      simp [hvu.symm, hvw.symm]
    rw [hfun]
    exact tendsto_triangleAngle_zero (r u) (r w) (hr u) (hr w)
  have hsum_tendsto : ∀ s : Finset (Finset V), (∀ t ∈ s, t ∈ T.star v) →
      Filter.Tendsto (fun a => ∑ t ∈ s, faceAngle (Function.update r v a) v t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ _t ∈ s, Real.pi)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert t s hts ih =>
      simp only [Finset.sum_insert hts]
      exact (hface t (hs t (Finset.mem_insert_self t s))).add
        (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
  exact hsum_tendsto (T.star v) (fun _ h => h)

/-- As `r v → +∞` with all other radii fixed and positive, `θ_v(r)` tends to `0`. -/
theorem tendsto_angleSum_atTop {V : Type*} [DecidableEq V] (T : Triangulation V)
    (r : V → ℝ) (hr : ∀ x, 0 < r x) (v : V) :
    Filter.Tendsto (fun a => T.angleSum (Function.update r v a) v)
      Filter.atTop (nhds 0) := by
  unfold Triangulation.angleSum
  have hface : ∀ t ∈ T.star v,
      Filter.Tendsto (fun a => faceAngle (Function.update r v a) v t) Filter.atTop (nhds 0) := by
    intro t ht
    rw [Triangulation.star, Finset.mem_filter] at ht
    obtain ⟨ht_faces, hv⟩ := ht
    have herase : (t.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, T.card_face t ht_faces]
    obtain ⟨u, w, huw, htuw⟩ := Finset.card_eq_two.mp herase
    have hvu : v ≠ u := by
      rintro rfl
      have : v ∈ t.erase v := by rw [htuw]; simp
      exact (Finset.mem_erase.mp this).1 rfl
    have hvw : v ≠ w := by
      rintro rfl
      have : v ∈ t.erase v := by rw [htuw]; simp
      exact (Finset.mem_erase.mp this).1 rfl
    have ht_eq : t = {v, u, w} := by
      rw [← Finset.insert_erase hv, htuw]
    have hfun : (fun a => faceAngle (Function.update r v a) v t) =
        (fun a => triangleAngle a (r u) (r w)) := by
      funext a
      rw [ht_eq, faceAngle_eq_triangleAngle _ v u w hvu hvw huw]
      simp [hvu.symm, hvw.symm]
    rw [hfun]
    exact tendsto_triangleAngle_atTop (r u) (r w) (hr u) (hr w)
  suffices ∀ s : Finset (Finset V),
      (∀ t ∈ s,
        Filter.Tendsto (fun a => faceAngle (Function.update r v a) v t) Filter.atTop (nhds 0)) →
      Filter.Tendsto (fun a => ∑ t ∈ s, faceAngle (Function.update r v a) v t)
        Filter.atTop (nhds 0) from this (T.star v) hface
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert t s hts ih =>
    intro h
    have h1 := h t (Finset.mem_insert_self t s)
    have h2 := ih (fun t' ht' => h t' (Finset.mem_insert_of_mem ht'))
    simpa [Finset.sum_insert hts] using h1.add h2

end TriangulationAngleSum

end PaperLib.Geometry.Euclidean.CirclePackingFdn.RadiusAngleSum
