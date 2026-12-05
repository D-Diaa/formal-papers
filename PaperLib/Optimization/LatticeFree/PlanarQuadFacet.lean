module

public import PaperLib.Optimization.LatticeFree.PlanarQuad

/-!
# Lattice-Free Planar Quadrilateral Facet Characterization

Cornuéjols–Margot lattice-point classification and cut-facet equivalence for cyclically ordered
lattice-free planar quadrilaterals on `Fin 2 → ℝ`:

1. **Unimodular parallelogram structure**: any four lattice points
   `w i ∈ affineLattice b ∩ openSegment ℝ (r i) (r (i + 1))` on the open edges of a lattice-free
   ordered planar quadrilateral form a unimodular parallelogram `w 0 + w 2 = w 1 + w 3`
   (`IsOrderedPlanarQuad.edge_points_parallelogram`).
2. **Complete boundary lattice-point classification**: no quadrilateral vertices and no second
   edge points lie in `affineLattice b`, so `K ∩ affineLattice b = Set.range w`
   (`IsOrderedPlanarQuad.inter_affineLattice_eq_range`).
3. **Planar quadrilateral facet equivalence**: `∑ i, s i ≥ 1` defines a cut facet of
   `continuousFeasibleSet (affineLattice b) r` if and only if the alternating edge-ratio condition
   `HasAlternatingQuadRatio r w` fails (`isCutFacet_continuousFeasibleSet_planar_quad_iff`).

## Main declarations

- `Optimization.LatticeFree.IsOrderedPlanarQuad.edge_points_parallelogram`
- `Optimization.LatticeFree.IsOrderedPlanarQuad.inter_affineLattice_eq_range`
- `Optimization.LatticeFree.isCutFacet_continuousFeasibleSet_planar_quad_iff`
-/

@[expose] public section

open Set PaperLib.Optimization.CutGenerating
open scoped Matrix Topology

namespace Optimization.LatticeFree

/-! ### Lattice-free planar quadrilaterals and facet characterization -/

section PlanarQuadFacet

private def det2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

private def det2Int (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

private lemma det2_intCastVec (u v : Fin 2 → ℤ) :
    det2 (intCastVec u) (intCastVec v) = (det2Int u v : ℝ) := by simp [det2, det2Int]

private lemma fin2_ext {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := funext fun j ↦ match j with | 0 => h0 | 1 => h1

private lemma det2_ne_zero_of_linearIndependent {u v : Fin 2 → ℝ}
    (hlin : LinearIndependent ℝ ![u, v]) : det2 u v ≠ 0 := by
  intro h0
  have hdep : ∃ g : Fin 2 → ℝ, g ≠ 0 ∧ g 0 • u + g 1 • v = 0 := by
    by_cases hu0 : u 0 = 0
    · by_cases hu1 : u 1 = 0
      · exact ⟨![1, 0], fun h ↦ by simpa using congrFun h 0,
          fin2_ext (by simp [hu0]) (by simp [hu1])⟩
      · exact ⟨![v 1, -u 1], fun h ↦ hu1 (by simpa using congrFun h 1),
          fin2_ext (by simpa [det2, hu0] using h0) (by simp; ring)⟩
    · exact ⟨![v 0, -u 0], fun h ↦ hu0 (by simpa using congrFun h 1),
        fin2_ext (by simp; ring) (by simp; dsimp [det2] at h0; linarith)⟩
  obtain ⟨g, hgne, hgc⟩ := hdep
  exact hgne (funext (Fintype.linearIndependent_iff.mp hlin g
    (by simpa [Fin.sum_univ_two] using hgc)))

/-- Factored vertex active/strict inequalities for an aligned H-representation of an ordered
planar quadrilateral. -/
private lemma ordered_quad_vertex_ineqs {K : Set (Fin 2 → ℝ)} {r a : Fin 4 → Fin 2 → ℝ}
    {c : Fin 4 → ℝ} (hord : IsOrderedPlanarQuad K r) (hirr : IsIrredundantHalfspaceRep a c)
    (hK : K = halfspaceInter a c)
    (hfac : ∀ i : Fin 4, halfspaceFacet a c i = segment ℝ (r i) (r (i + 1))) :
    (∀ k : Fin 4, a k ⬝ᵥ r k = c k ∧ a k ⬝ᵥ r (k + 1) = c k) ∧
      (∀ k j : Fin 4, j ≠ k → j ≠ k + 1 → a k ⬝ᵥ r j < c k) := by
  refine ⟨fun k ↦ ⟨(mem_halfspaceFacet_iff.mp (hfac k ▸ left_mem_segment ℝ _ _)).2,
      (mem_halfspaceFacet_iff.mp (hfac k ▸ right_mem_segment ℝ _ _)).2⟩,
    fun k j h1 h2 ↦
      lt_of_le_of_ne (mem_halfspaceInter_iff.mp (hK ▸ hord.mem_vertex j) k) fun heq ↦ ?_⟩
  have hj_ext : r j ∈ (halfspaceFacet a c k).extremePoints ℝ := by
    rw [(Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr k)).1.extremePoints_eq]
    exact ⟨hK ▸ (hord.extremePoints_eq ▸ ⟨j, rfl⟩),
      mem_halfspaceFacet_iff.mpr ⟨mem_halfspaceInter_iff.mp (hK ▸ hord.mem_vertex j), heq⟩⟩
  have hj_pair : r j ∈ ({r k, r (k + 1)} : Set (Fin 2 → ℝ)) :=
    extremePoints_convexHull_subset (𝕜 := ℝ) (by rw [convexHull_pair, ← hfac k]; exact hj_ext)
  rcases hj_pair with h | h
  · exact h1 (hord.injective h)
  · exact h2 (hord.injective h)

/-- Factored open-edge active/strict inequalities for `w i ∈ openSegment ℝ (r i) (r (i + 1))`. -/
private lemma ordered_quad_open_edge_ineqs {K : Set (Fin 2 → ℝ)} {r w a : Fin 4 → Fin 2 → ℝ}
    {c : Fin 4 → ℝ} (hord : IsOrderedPlanarQuad K r) (hirr : IsIrredundantHalfspaceRep a c)
    (hK : K = halfspaceInter a c)
    (hfac : ∀ i : Fin 4, halfspaceFacet a c i = segment ℝ (r i) (r (i + 1)))
    (hwseg : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1))) :
    (∀ i : Fin 4, a i ⬝ᵥ w i = c i) ∧ (∀ i j : Fin 4, j ≠ i → a j ⬝ᵥ w i < c j) := by
  obtain ⟨hact_r, hlt_r⟩ := ordered_quad_vertex_ineqs hord hirr hK hfac
  refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
  · obtain ⟨α, β, _, _, hαβ, hcomb⟩ := hwseg i
    rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      (hact_r i).1, (hact_r i).2]; linear_combination c i * hαβ
  · obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hwseg i
    rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hle1 : a j ⬝ᵥ r i ≤ c j := mem_halfspaceInter_iff.mp (hK ▸ hord.mem_vertex i) j
    have hle2 : a j ⬝ᵥ r (i + 1) ≤ c j :=
      mem_halfspaceInter_iff.mp (hK ▸ hord.mem_vertex (i + 1)) j
    have hor : a j ⬝ᵥ r i < c j ∨ a j ⬝ᵥ r (i + 1) < c j := by
      by_cases h1 : i = j + 1
      · right; exact hlt_r j (i + 1) (by subst h1; fin_cases j <;> decide)
          (by subst h1; fin_cases j <;> decide)
      · left; exact hlt_r j i hji.symm h1
    rcases hor with h | h
    · calc α * (a j ⬝ᵥ r i) + β * (a j ⬝ᵥ r (i + 1))
          < α * c j + β * c j :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hα)
              (mul_le_mul_of_nonneg_left hle2 hβ.le)
        _ = c j := by linear_combination c j * hαβ
    · calc α * (a j ⬝ᵥ r i) + β * (a j ⬝ᵥ r (i + 1))
          < α * c j + β * c j :=
            add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hle1 hα.le)
              (mul_lt_mul_of_pos_left h hβ)
        _ = c j := by linear_combination c j * hαβ

/-- Strict dot-product signs of the four facet normals on the parallelogram basis
`e₁ = w 0 - w 3`, `e₂ = w 2 - w 3`. -/
private lemma quad_parallelogram_dot_signs {w a : Fin 4 → Fin 2 → ℝ} {c : Fin 4 → ℝ}
    (hpar : w 0 + w 2 = w 1 + w 3) (hw_act : ∀ i : Fin 4, a i ⬝ᵥ w i = c i)
    (hw_lt : ∀ i j : Fin 4, j ≠ i → a j ⬝ᵥ w i < c j) :
    0 < a 0 ⬝ᵥ (w 0 - w 3) ∧ a 0 ⬝ᵥ (w 2 - w 3) < 0 ∧
      0 < a 1 ⬝ᵥ (w 0 - w 3) ∧ 0 < a 1 ⬝ᵥ (w 2 - w 3) ∧
      a 2 ⬝ᵥ (w 0 - w 3) < 0 ∧ 0 < a 2 ⬝ᵥ (w 2 - w 3) ∧
      a 3 ⬝ᵥ (w 0 - w 3) < 0 ∧ a 3 ⬝ᵥ (w 2 - w 3) < 0 := by
  have he1 : w 1 - w 2 = w 0 - w 3 := by ext m; have := congrFun hpar m; simp at this ⊢; linarith
  have he2 : w 1 - w 0 = w 2 - w 3 := by ext m; have := congrFun hpar m; simp at this ⊢; linarith
  refine ⟨by rw [dotProduct_sub, hw_act 0]; linarith [hw_lt 3 0 (by decide)],
    by rw [← he2, dotProduct_sub, hw_act 0]; linarith [hw_lt 1 0 (by decide)],
    by rw [← he1, dotProduct_sub, hw_act 1]; linarith [hw_lt 2 1 (by decide)],
    by rw [← he2, dotProduct_sub, hw_act 1]; linarith [hw_lt 0 1 (by decide)],
    by rw [← he1, dotProduct_sub, hw_act 2]; linarith [hw_lt 1 2 (by decide)],
    by rw [dotProduct_sub, hw_act 2]; linarith [hw_lt 3 2 (by decide)],
    by rw [dotProduct_sub, hw_act 3]; linarith [hw_lt 0 3 (by decide)],
    by rw [dotProduct_sub, hw_act 3]; linarith [hw_lt 2 3 (by decide)]⟩

/-- An empty lattice triangle in `b + ℤ²` has unimodular determinant `|det(u, v)| = 1`. -/
private lemma abs_det2Int_eq_one_of_empty_lattice_triangle {b : Fin 2 → ℝ}
    {w₀ : Fin 2 → ℝ} (hw₀ : w₀ ∈ affineLattice b) {u v : Fin 2 → ℤ} (hdet : det2Int u v ≠ 0)
    (hempty : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ 1 → (α ≠ 0 ∨ β ≠ 0) → α < 1 → β < 1 →
      w₀ + α • intCastVec u + β • intCastVec v ∉ affineLattice b) :
    |det2Int u v| = 1 := by
  set D : ℤ := det2Int u v
  by_contra hne1
  have hD_ne1 : D ≠ 1 ∧ D ≠ -1 := ⟨fun h ↦ hne1 (by simp [h]), fun h ↦ hne1 (by simp [h])⟩
  have hex_x : ∃ x : Fin 2 → ℤ, ∀ p q : ℤ, x ≠ p • u + q • v := by
    by_contra hall; push Not at hall
    obtain ⟨p₀, q₀, h0⟩ := hall ![1, 0]; obtain ⟨p₁, q₁, h1⟩ := hall ![0, 1]
    have h00 : (1 : ℤ) = p₀ * u 0 + q₀ * v 0 := by simpa using congrFun h0 0
    have h01 : (0 : ℤ) = p₀ * u 1 + q₀ * v 1 := by simpa using congrFun h0 1
    have h10 : (0 : ℤ) = p₁ * u 0 + q₁ * v 0 := by simpa using congrFun h1 0
    have h11 : (1 : ℤ) = p₁ * u 1 + q₁ * v 1 := by simpa using congrFun h1 1
    have hprod : (p₀ * q₁ - q₀ * p₁) * D = 1 := by
      have halg : (p₀ * q₁ - q₀ * p₁) * D =
          (p₀ * u 0 + q₀ * v 0) * (p₁ * u 1 + q₁ * v 1) -
            (p₀ * u 1 + q₀ * v 1) * (p₁ * u 0 + q₁ * v 0) := by dsimp [D, det2Int]; ring
      rw [← h00, ← h01, ← h10, ← h11] at halg; linarith
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨p₀ * q₁ - q₀ * p₁, by linarith⟩) with h | h
    · exact hD_ne1.1 h
    · exact hD_ne1.2 h
  obtain ⟨x, hx_not⟩ := hex_x
  have hDR : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hD_eq : (D : ℝ) = (u 0 : ℝ) * (v 1 : ℝ) - (u 1 : ℝ) * (v 0 : ℝ) := by simp [D, det2Int]
  let α₀ : ℝ := det2 (intCastVec x) (intCastVec v) / (D : ℝ)
  let β₀ : ℝ := det2 (intCastVec u) (intCastVec x) / (D : ℝ)
  have hcramer : intCastVec x = α₀ • intCastVec u + β₀ • intCastVec v :=
    fin2_ext
      (by simp only [α₀, β₀, det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply]
          field_simp [hDR]; rw [hD_eq]; ring)
      (by simp only [α₀, β₀, det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply]
          field_simp [hDR]; rw [hD_eq]; ring)
  let p : ℤ := ⌊α₀⌋; let q : ℤ := ⌊β₀⌋
  let α : ℝ := α₀ - p; let β : ℝ := β₀ - q
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le α₀)
  have hα1 : α < 1 := Int.fract_lt_one α₀
  have hβ0 : 0 ≤ β := sub_nonneg.mpr (Int.floor_le β₀)
  have hβ1 : β < 1 := Int.fract_lt_one β₀
  let z : Fin 2 → ℤ := x - p • u - q • v
  have hz_eq : intCastVec z = α • intCastVec u + β • intCastVec v := by
    ext j; have hj := congrFun hcramer j
    simp only [z, α, β, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      intCastVec_apply, Int.cast_sub, Int.cast_mul] at hj ⊢; linarith
  have hnz : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hz0' : z = 0 := intCastVec_injective (by simp [hz_eq, hboth.1, hboth.2])
    exact hx_not p q (by
      ext j; have := congrFun hz0' j
      simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at this ⊢
      linarith)
  obtain ⟨z₀, hz₀⟩ := mem_affineLattice_iff.mp hw₀
  rcases le_or_gt (α + β) 1 with hle | hgt
  · refine hempty α β hα0 hβ0 hle hnz hα1 hβ1 (mem_affineLattice_iff.mpr ⟨z₀ + z, ?_⟩)
    rw [hz₀, intCastVec_add, add_assoc, hz_eq, add_assoc]
  · refine hempty (1 - α) (1 - β) (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
      (by linarith) (by linarith) (mem_affineLattice_iff.mpr ⟨z₀ + (u + v - z), ?_⟩)
    rw [hz₀, intCastVec_add, intCastVec_sub, intCastVec_add, hz_eq]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Opposite vertices `r i` and `r (i + 2)` of an ordered planar quadrilateral lie strictly on
opposite sides of the diagonal through `r (i + 1)` and `r (i + 3)`. -/
private lemma quad_diagonal_opposite_signs {K : Set (Fin 2 → ℝ)} {r a : Fin 4 → Fin 2 → ℝ}
    {c : Fin 4 → ℝ} (hord : IsOrderedPlanarQuad K r) (hirr : IsIrredundantHalfspaceRep a c)
    (hK : K = halfspaceInter a c)
    (hfac : ∀ i : Fin 4, halfspaceFacet a c i = segment ℝ (r i) (r (i + 1))) (i : Fin 4) :
    det2 (r i - r (i + 1)) (r (i + 3) - r (i + 1)) *
      det2 (r (i + 2) - r (i + 1)) (r (i + 3) - r (i + 1)) < 0 := by
  obtain ⟨hact, hlt⟩ := ordered_quad_vertex_ineqs hord hirr hK hfac
  set u₀ : Fin 2 → ℝ := r i - r (i + 1)
  set u₂ : Fin 2 → ℝ := r (i + 2) - r (i + 1)
  set u₃ : Fin 2 → ℝ := r (i + 3) - r (i + 1)
  have hi_u₀ : a i ⬝ᵥ u₀ = 0 := by rw [dotProduct_sub, (hact i).1, (hact i).2, sub_self]
  have hi_u₂ : a i ⬝ᵥ u₂ < 0 := by
    rw [dotProduct_sub, (hact i).2]
    linarith [hlt i (i + 2) (by fin_cases i <;> decide) (by fin_cases i <;> decide)]
  have hi_u₃ : a i ⬝ᵥ u₃ < 0 := by
    rw [dotProduct_sub, (hact i).2]
    linarith [hlt i (i + 3) (by fin_cases i <;> decide) (by fin_cases i <;> decide)]
  have hi1_u₂ : a (i + 1) ⬝ᵥ u₂ = 0 := by
    have h2 : i + 2 = (i + 1) + 1 := by fin_cases i <;> decide
    rw [dotProduct_sub, h2, (hact (i + 1)).2, (hact (i + 1)).1, sub_self]
  have hi1_u₀ : a (i + 1) ⬝ᵥ u₀ < 0 := by
    rw [dotProduct_sub, (hact (i + 1)).1]
    linarith [hlt (i + 1) i (by fin_cases i <;> decide) (by fin_cases i <;> decide)]
  have hi1_u₃ : a (i + 1) ⬝ᵥ u₃ < 0 := by
    rw [dotProduct_sub, (hact (i + 1)).1]
    linarith [hlt (i + 1) (i + 3) (by fin_cases i <;> decide) (by fin_cases i <;> decide)]
  have hlin : LinearIndependent ℝ ![u₀, u₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hd : a i ⬝ᵥ (g 0 • u₀ + g 1 • u₃) = 0 := by
      have : g 0 • u₀ + g 1 • u₃ = 0 := by simpa [Fin.sum_univ_two] using hg
      rw [this, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hi_u₀,
      mul_zero, zero_add] at hd
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hd).resolve_right hi_u₃.ne
    have hg0 : g 0 = 0 :=
      (smul_eq_zero.mp (by simpa [Fin.sum_univ_two, hg1] using hg)).resolve_right
        (sub_ne_zero.mpr (hord.injective.ne (by fin_cases i <;> decide)))
    intro k; fin_cases k <;> assumption
  let B := Module.Basis.mk hlin (hlin.span_eq_top_of_card_eq_finrank (by simp)).ge
  let α : ℝ := B.repr u₂ 0; let β : ℝ := B.repr u₂ 1
  have hu₂_eq : α • u₀ + β • u₃ = u₂ := by simpa [B, α, β, Fin.sum_univ_two] using B.sum_repr u₂
  have hβ_pos : 0 < β := by
    have : a i ⬝ᵥ u₂ = β * (a i ⬝ᵥ u₃) := by
      rw [← hu₂_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hi_u₀, mul_zero, zero_add]
    nlinarith
  have hα_neg : α < 0 := by
    have : 0 = α * (a (i + 1) ⬝ᵥ u₀) + β * (a (i + 1) ⬝ᵥ u₃) := by
      rw [← hi1_u₂, ← hu₂_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
    nlinarith
  have hdet_u₂ : det2 u₂ u₃ = α * det2 u₀ u₃ := by
    rw [← hu₂_eq]; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdet_u₂]
  nlinarith [mul_self_pos.mpr (det2_ne_zero_of_linearIndependent hlin)]

private lemma quad_edge_triangle_mem_interior {K : Set (Fin 2 → ℝ)} {a w : Fin 4 → Fin 2 → ℝ}
    {c : Fin 4 → ℝ} (hirr : IsIrredundantHalfspaceRep a c) (hK : K = halfspaceInter a c)
    (hw_act : ∀ i : Fin 4, a i ⬝ᵥ w i = c i) (hw_lt : ∀ i j : Fin 4, j ≠ i → a j ⬝ᵥ w i < c j)
    {i j l : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (α β : ℝ)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hsum : α + β ≤ 1) (hnz : α ≠ 0 ∨ β ≠ 0)
    (hα1 : α < 1) (hβ1 : β < 1) :
    w i + α • (w j - w i) + β • (w l - w i) ∈ interior K := by
  rw [hK, interior_halfspaceInter_eq (isIrredundantHalfspaceRep_iff.mp hirr).2.1]; intro k
  have hcomb : w i + α • (w j - w i) + β • (w l - w i) =
      (1 - α - β) • w i + α • w j + β • w l := by
    ext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcomb, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hi_le : a k ⬝ᵥ w i ≤ c k := if h : k = i then h ▸ (hw_act i).le else (hw_lt i k h).le
  have hj_le : a k ⬝ᵥ w j ≤ c k := if h : k = j then h ▸ (hw_act j).le else (hw_lt j k h).le
  have hl_le : a k ⬝ᵥ w l ≤ c k := if h : k = l then h ▸ (hw_act l).le else (hw_lt l k h).le
  by_cases hki : k = i
  · rcases hnz with hα | hβ
    · nlinarith [lt_of_le_of_ne hα0 hα.symm, hw_lt j k (hki ▸ hij)]
    · nlinarith [lt_of_le_of_ne hβ0 hβ.symm, hw_lt l k (hki ▸ hil)]
  · by_cases h1 : 1 - α - β = 0
    · by_cases hkj : k = j
      · nlinarith [hw_lt l k (hkj ▸ hjl)]
      · nlinarith [hw_lt j k hkj]
    · nlinarith [lt_of_le_of_ne (by linarith : 0 ≤ 1 - α - β) (Ne.symm h1), hw_lt i k hki]

private lemma quad_edge_points_abs_det2Int_eq_one {b : Fin 2 → ℝ} {K : Set (Fin 2 → ℝ)}
    {a w : Fin 4 → Fin 2 → ℝ} {c : Fin 4 → ℝ} {z : Fin 4 → Fin 2 → ℤ}
    (hirr : IsIrredundantHalfspaceRep a c) (hK : K = halfspaceInter a c)
    (hdisj : Disjoint (interior K) (affineLattice b))
    (hwS : ∀ i : Fin 4, w i ∈ affineLattice b) (hz : ∀ i : Fin 4, w i = b + intCastVec (z i))
    (hw_act : ∀ i : Fin 4, a i ⬝ᵥ w i = c i) (hw_lt : ∀ i j : Fin 4, j ≠ i → a j ⬝ᵥ w i < c j)
    {i j l : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    |det2Int (z j - z i) (z l - z i)| = 1 := by
  have hsub_z : ∀ p q : Fin 4, w q - w p = intCastVec (z q - z p) := fun p q ↦ by
    rw [hz q, hz p, intCastVec_sub]; abel
  have hdet_ne : det2Int (z j - z i) (z l - z i) ≠ 0 := fun h0 ↦ by
    have h0R : det2 (w j - w i) (w l - w i) = 0 := by
      rw [hsub_z i j, hsub_z i l, det2_intCastVec, h0, Int.cast_zero]
    have hne_ji : w j - w i ≠ 0 := fun heq ↦
      (hw_lt j i hij).ne (by rw [sub_eq_zero.mp heq, hw_act i])
    have hcol : ∃ t : ℝ, w l - w i = t • (w j - w i) := by
      by_cases h00 : (w j - w i) 0 = 0
      · have h01 : (w j - w i) 1 ≠ 0 := fun h1 ↦ hne_ji (fin2_ext h00 h1)
        refine ⟨(w l - w i) 1 / (w j - w i) 1,
          fin2_ext (by
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, det2] at h00 h01 h0R ⊢
              rw [h00, zero_mul, zero_sub, neg_eq_zero] at h0R
              rw [h00, mul_zero]
              exact (mul_eq_zero.mp h0R).resolve_left h01)
            (by simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h01])⟩
      · refine ⟨(w l - w i) 0 / (w j - w i) 0,
          fin2_ext (by simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h00])
            (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, det2] at h00 h0R ⊢
                field_simp [h00]; linarith)⟩
    obtain ⟨t, ht⟩ := hcol
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have h1t : 0 < 1 - t := by linarith
      have hint := quad_edge_triangle_mem_interior hirr hK hw_act hw_lt hil.symm hij hjl.symm
        0 (-t / (1 - t)) le_rfl (div_nonneg (by linarith) h1t.le)
        (by rw [zero_add, div_le_one h1t]; linarith)
        (Or.inr (div_pos (by linarith) h1t).ne')
        zero_lt_one (by rw [div_lt_one h1t]; linarith)
      have heq : w l + (0 : ℝ) • (w i - w l) + (-t / (1 - t)) • (w j - w l) = w i := by
        ext m; have := congrFun ht m
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul,
          add_zero] at this ⊢
        field_simp [h1t.ne']; linear_combination this
      exact Set.disjoint_left.mp hdisj (heq ▸ hint) (hwS i)
    · exact (hw_lt l i hil).ne
        (by rw [sub_eq_zero.mp (by simpa using ht : w l - w i = 0), hw_act i])
    · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
      · have heq : w i + t • (w j - w i) + (0 : ℝ) • (w l - w i) = w l := by
          rw [zero_smul, add_zero, ← ht, add_sub_cancel]
        exact Set.disjoint_left.mp hdisj
          (heq ▸ quad_edge_triangle_mem_interior hirr hK hw_act hw_lt hij hjl hil
            t 0 ht_pos.le le_rfl (by linarith) (Or.inl ht_pos.ne') ht1 zero_lt_one) (hwS l)
      · exact (hw_lt l j hjl).ne (by
          have : w l = w j := by ext m; have := congrFun ht m; simp at this; linarith
          rw [this, hw_act j])
      · have heq : w i + (1 / t) • (w l - w i) + (0 : ℝ) • (w j - w i) = w j := by
          rw [zero_smul, add_zero, ht, smul_smul, one_div_mul_cancel ht_pos.ne', one_smul,
            add_sub_cancel]
        exact Set.disjoint_left.mp hdisj
          (heq ▸ quad_edge_triangle_mem_interior hirr hK hw_act hw_lt hil hjl.symm hij
            (1 / t) 0 (div_nonneg zero_le_one ht_pos.le) le_rfl
            (by rw [add_zero]; exact (div_le_one ht_pos).mpr ht1.le)
            (Or.inl (div_pos zero_lt_one ht_pos).ne') (by rw [div_lt_one ht_pos]; exact ht1)
            zero_lt_one) (hwS j)
  refine abs_det2Int_eq_one_of_empty_lattice_triangle (hwS i) hdet_ne
    fun α β hα0 hβ0 hsum hnz hα1 hβ1 hmem ↦ ?_
  rw [← hsub_z i j, ← hsub_z i l] at hmem
  exact Set.disjoint_left.mp hdisj
    (quad_edge_triangle_mem_interior hirr hK hw_act hw_lt hij hjl hil
      α β hα0 hβ0 hsum hnz hα1 hβ1) hmem

private lemma quad_edge_points_not_adjacent_parallelogram {K : Set (Fin 2 → ℝ)}
    {r w a : Fin 4 → Fin 2 → ℝ} {c θ : Fin 4 → ℝ} (hord : IsOrderedPlanarQuad K r)
    (hirr : IsIrredundantHalfspaceRep a c) (hK : K = halfspaceInter a c)
    (hfac : ∀ i : Fin 4, halfspaceFacet a c i = segment ℝ (r i) (r (i + 1)))
    (hθ0 : ∀ i : Fin 4, 0 < θ i) (hθ1 : ∀ i : Fin 4, θ i < 1)
    (hw_eq : ∀ i : Fin 4, w i = (1 - θ i) • r i + θ i • r (i + 1)) (i : Fin 4)
    (hpar : w i + w (i + 3) = w (i + 1) + w (i + 2)) : False := by
  let L : (Fin 2 → ℝ) → ℝ := fun x ↦ det2 (x - r (i + 1)) (r (i + 3) - r (i + 1))
  have hL_aff : ∀ (t : ℝ) (x y : Fin 2 → ℝ),
      L ((1 - t) • x + t • y) = (1 - t) * L x + t * L y := fun t x y ↦ by
    simp only [L, det2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hL1 : L (r (i + 1)) = 0 := by simp [L, det2]
  have hL3 : L (r (i + 3)) = 0 := by simp [L, det2]; ring
  have hL_sum : L (w i) + L (w (i + 3)) = L (w (i + 1)) + L (w (i + 2)) := by
    have h0 := congrFun hpar 0; have h1 := congrFun hpar 1
    simp only [Pi.add_apply] at h0 h1; simp only [L, det2, Pi.sub_apply]
    linear_combination (r (i + 3) 1 - r (i + 1) 1) * h0 - (r (i + 3) 0 - r (i + 1) 0) * h1
  have hLw0 : L (w i) = (1 - θ i) * L (r i) := by
    rw [hw_eq i, hL_aff, hL1, mul_zero, add_zero]
  have hLw3 : L (w (i + 3)) = θ (i + 3) * L (r i) := by
    rw [hw_eq (i + 3), show (i + 3) + 1 = i by fin_cases i <;> decide, hL_aff, hL3,
      mul_zero, zero_add]
  have hLw1 : L (w (i + 1)) = θ (i + 1) * L (r (i + 2)) := by
    rw [hw_eq (i + 1), show (i + 1) + 1 = i + 2 by fin_cases i <;> decide, hL_aff, hL1,
      mul_zero, zero_add]
  have hLw2 : L (w (i + 2)) = (1 - θ (i + 2)) * L (r (i + 2)) := by
    rw [hw_eq (i + 2), show (i + 2) + 1 = i + 3 by fin_cases i <;> decide, hL_aff, hL3,
      mul_zero, add_zero]
  rw [hLw0, hLw3, hLw1, hLw2] at hL_sum
  have hopp : L (r i) * L (r (i + 2)) < 0 := quad_diagonal_opposite_signs hord hirr hK hfac i
  have hsq : 0 < L (r i) * L (r i) :=
    mul_self_pos.mpr fun h0 ↦ by rw [h0, zero_mul] at hopp; exact lt_irrefl 0 hopp
  have hmul : ((1 - θ i) + θ (i + 3)) * (L (r i) * L (r i)) =
      (θ (i + 1) + (1 - θ (i + 2))) * (L (r i) * L (r (i + 2))) := by
    linear_combination L (r i) * hL_sum
  nlinarith [hθ0 (i + 3), hθ1 i, hθ0 (i + 1), hθ1 (i + 2)]

/-- Core lattice structure of the four open-edge lattice points on a lattice-free ordered planar
quadrilateral: they form a unimodular parallelogram `w 0 + w 2 = w 1 + w 3` with
`|det(z 0 - z 3, z 2 - z 3)| = 1`. -/
private lemma quad_edge_points_unimodular_parallelogram {b : Fin 2 → ℝ} {K : Set (Fin 2 → ℝ)}
    {r w : Fin 4 → Fin 2 → ℝ} (hord : IsOrderedPlanarQuad K r)
    (hdisj : Disjoint (interior K) (affineLattice b))
    (hwS : ∀ i : Fin 4, w i ∈ affineLattice b)
    (hwseg : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1))) :
    w 0 + w 2 = w 1 + w 3 ∧
      ∃ z : Fin 4 → Fin 2 → ℤ, (∀ i, w i = b + intCastVec (z i)) ∧
        |det2Int (z 0 - z 3) (z 2 - z 3)| = 1 := by
  obtain ⟨a, c, hirr, hK, hfac⟩ := hord.exists_ordered_halfspaceRep
  obtain ⟨hw_act, hw_lt⟩ := ordered_quad_open_edge_ineqs hord hirr hK hfac hwseg
  have hex_θ : ∀ i : Fin 4, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ w i = (1 - θ) • r i + θ • r (i + 1) :=
    fun i ↦ by
      obtain ⟨α, β, _, hβ, hαβ, hcomb⟩ := hwseg i
      exact ⟨β, hβ, by linarith, by rw [← hcomb, show 1 - β = α by linarith]⟩
  choose θ hθ0 hθ1 hw_eq using hex_θ
  choose z hz using fun i : Fin 4 ↦ mem_affineLattice_iff.mp (hwS i)
  have hdet_one : ∀ i j l : Fin 4, i ≠ j → j ≠ l → i ≠ l →
      |det2Int (z j - z i) (z l - z i)| = 1 := fun _ _ _ hij hjl hil ↦
    quad_edge_points_abs_det2Int_eq_one hirr hK hdisj hwS hz hw_act hw_lt hij hjl hil
  set u : Fin 2 → ℤ := z 1 - z 0; set v : Fin 2 → ℤ := z 2 - z 0; set w' : Fin 2 → ℤ := z 3 - z 0
  have huv : |det2Int u v| = 1 := hdet_one 0 1 2 (by decide) (by decide) (by decide)
  have hvw : |det2Int v w'| = 1 := hdet_one 0 2 3 (by decide) (by decide) (by decide)
  have huw : |det2Int u w'| = 1 := hdet_one 0 1 3 (by decide) (by decide) (by decide)
  have h123 : |det2Int (v - u) (w' - u)| = 1 := by
    have h := hdet_one 1 2 3 (by decide) (by decide) (by decide)
    rwa [show z 2 - z 1 = v - u by ext m; simp [u, v],
      show z 3 - z 1 = w' - u by ext m; simp [u, w']] at h
  set ε : ℤ := det2Int u v
  have hεsq : ε * ε = 1 := by rcases eq_or_eq_neg_of_abs_eq huv with h | h <;> simp [ε, h]
  have hcramer : ∀ w₀ : Fin 2 → ℤ, w₀ = (ε * det2Int w₀ v) • u + (ε * det2Int u w₀) • v :=
    fun w₀ ↦ fin2_ext
      (by rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          simp only [det2Int]
          have : ε * (u 0 * v 1 - u 1 * v 0) = 1 := hεsq; linear_combination -w₀ 0 * this)
      (by rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          simp only [det2Int]
          have : ε * (u 0 * v 1 - u 1 * v 0) = 1 := hεsq; linear_combination -w₀ 1 * this)
  let p : ℤ := ε * det2Int w' v; let q : ℤ := ε * det2Int u w'
  have hw'_eq : w' = p • u + q • v := hcramer w'
  have hp_abs : |p| = 1 := by
    rw [show p = ε * det2Int w' v from rfl, abs_mul,
      show det2Int w' v = -det2Int v w' by simp [det2Int]; ring, abs_neg, huv, hvw, mul_one]
  have hq_abs : |q| = 1 := by rw [show q = ε * det2Int u w' from rfl, abs_mul, huv, huw, mul_one]
  have hpq_abs : |p + q - 1| = 1 := by
    have hdet' : det2Int (v - u) (w' - u) = -((p + q - 1) * ε) := by
      rw [hw'_eq]
      simp only [det2Int, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ε]
      ring
    rw [hdet', abs_neg, abs_mul, huv, mul_one] at h123; exact h123
  have hpq_eq : p = -1 ∧ q = 1 := by
    rcases eq_or_eq_neg_of_abs_eq hp_abs with hp | hp <;>
      rcases eq_or_eq_neg_of_abs_eq hq_abs with hq | hq
    · refine False.elim
        (quad_edge_points_not_adjacent_parallelogram hord hirr hK hfac hθ0 hθ1 hw_eq 0 ?_)
      change w 0 + w 3 = w 1 + w 2
      have h : z 3 - z 0 = (z 1 - z 0) + (z 2 - z 0) := by simpa [u, v, w', hp, hq] using hw'_eq
      ext m; have hm : ((z 3 m : ℝ) - z 0 m) = ((z 1 m : ℝ) - z 0 m) + ((z 2 m : ℝ) - z 0 m) := by
        exact_mod_cast congrFun h m
      simp only [hz, Pi.add_apply, intCastVec_apply]; linarith
    · refine False.elim
        (quad_edge_points_not_adjacent_parallelogram hord hirr hK hfac hθ0 hθ1 hw_eq 1 ?_)
      change w 1 + w 0 = w 2 + w 3
      have h : z 3 - z 0 = (z 1 - z 0) - (z 2 - z 0) := by
        ext m; have := congrFun hw'_eq m; simp [u, v, w', hp, hq] at this ⊢; linarith
      ext m; have hm : ((z 3 m : ℝ) - z 0 m) = ((z 1 m : ℝ) - z 0 m) - ((z 2 m : ℝ) - z 0 m) := by
        exact_mod_cast congrFun h m
      simp only [hz, Pi.add_apply, intCastVec_apply]; linarith
    · exact ⟨hp, hq⟩
    · exfalso; rw [hp, hq] at hpq_abs; norm_num at hpq_abs
  have hpar_ok : w 0 + w 2 = w 1 + w 3 := by
    have h : z 3 - z 0 = -(z 1 - z 0) + (z 2 - z 0) := by
      simpa [u, v, w', hpq_eq.1, hpq_eq.2] using hw'_eq
    ext m; have hm : ((z 3 m : ℝ) - z 0 m) = -((z 1 m : ℝ) - z 0 m) + ((z 2 m : ℝ) - z 0 m) := by
      exact_mod_cast congrFun h m
    simp only [hz, Pi.add_apply, intCastVec_apply]; linarith
  have hdet03 : |det2Int (z 0 - z 3) (z 2 - z 3)| = 1 := by
    have h03 : z 0 - z 3 = u - v := by
      ext m; have := congrFun hw'_eq m; simp [u, v, w', hpq_eq.1, hpq_eq.2] at this ⊢; linarith
    have h23 : z 2 - z 3 = u := by
      ext m; have := congrFun hw'_eq m; simp [u, v, w', hpq_eq.1, hpq_eq.2] at this ⊢; linarith
    rw [h03, h23, show det2Int (u - v) u = det2Int u v by simp [det2Int]; ring]; exact huv
  exact ⟨hpar_ok, z, hz, hdet03⟩

/-- **Unimodular parallelogram identity**: on an ordered planar quadrilateral `K` whose interior
is disjoint from `affineLattice b`, any four lattice points `w i ∈ openSegment ℝ (r i) (r (i + 1))`
form a parallelogram `w 0 + w 2 = w 1 + w 3`. -/
theorem IsOrderedPlanarQuad.edge_points_parallelogram {b : Fin 2 → ℝ} {K : Set (Fin 2 → ℝ)}
    {r w : Fin 4 → Fin 2 → ℝ} (hord : IsOrderedPlanarQuad K r)
    (hdisj : Disjoint (interior K) (affineLattice b))
    (hwS : ∀ i : Fin 4, w i ∈ affineLattice b)
    (hwseg : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1))) :
    w 0 + w 2 = w 1 + w 3 :=
  (quad_edge_points_unimodular_parallelogram hord hdisj hwS hwseg).1

/-- **Complete boundary lattice-point classification**: if `K` is an ordered planar quadrilateral
with `Disjoint (interior K) (affineLattice b)` and
`w i ∈ affineLattice b ∩ openSegment ℝ (r i) (r (i + 1))`, then `K ∩ affineLattice b = Set.range w`
(no vertices and no second edge points lie in `affineLattice b`). -/
theorem IsOrderedPlanarQuad.inter_affineLattice_eq_range {b : Fin 2 → ℝ} {K : Set (Fin 2 → ℝ)}
    {r w : Fin 4 → Fin 2 → ℝ} (hord : IsOrderedPlanarQuad K r)
    (hdisj : Disjoint (interior K) (affineLattice b))
    (hwS : ∀ i : Fin 4, w i ∈ affineLattice b)
    (hwseg : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1))) :
    K ∩ affineLattice b = Set.range w := by
  obtain ⟨a, c, hirr, hK, hfac⟩ := hord.exists_ordered_halfspaceRep
  obtain ⟨hpar, z, hz, hdet03⟩ := quad_edge_points_unimodular_parallelogram hord hdisj hwS hwseg
  obtain ⟨hw_act, hw_lt⟩ := ordered_quad_open_edge_ineqs hord hirr hK hfac hwseg
  obtain ⟨hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3⟩ := quad_parallelogram_dot_signs hpar hw_act hw_lt
  refine Subset.antisymm (fun x ⟨hxK, hxS⟩ ↦ ?_) fun _ ⟨i, hi⟩ ↦ hi ▸
    ⟨(hK ▸ hfac i ▸ halfspaceFacet_subset a c i)
      (openSegment_subset_segment ℝ _ _ (hwseg i)), hwS i⟩
  obtain ⟨zx, hzx⟩ := mem_affineLattice_iff.mp hxS
  set e₁ℤ : Fin 2 → ℤ := z 0 - z 3; set e₂ℤ : Fin 2 → ℤ := z 2 - z 3
  set e₁ : Fin 2 → ℝ := w 0 - w 3; set e₂ : Fin 2 → ℝ := w 2 - w 3
  have hw1_eq : w 1 - w 3 = e₁ + e₂ := by
    ext m; have := congrFun hpar m; simp [e₁, e₂] at this ⊢; linarith
  set ε : ℤ := det2Int e₁ℤ e₂ℤ
  have hεsq : ε * ε = 1 := by rcases eq_or_eq_neg_of_abs_eq hdet03 with h | h <;> simp [ε, h]
  let ξ : ℤ := ε * det2Int (zx - z 3) e₂ℤ; let η : ℤ := ε * det2Int e₁ℤ (zx - z 3)
  have hzx_eq : zx - z 3 = ξ • e₁ℤ + η • e₂ℤ :=
    fin2_ext
      (by rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          simp only [ξ, η, Pi.sub_apply, det2Int]
          have : ε * (e₁ℤ 0 * e₂ℤ 1 - e₁ℤ 1 * e₂ℤ 0) = 1 := hεsq
          linear_combination -(zx 0 - z 3 0) * this)
      (by rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          simp only [ξ, η, Pi.sub_apply, det2Int]
          have : ε * (e₁ℤ 0 * e₂ℤ 1 - e₁ℤ 1 * e₂ℤ 0) = 1 := hεsq
          linear_combination -(zx 1 - z 3 1) * this)
  have hx_eq : x - w 3 = (ξ : ℝ) • e₁ + (η : ℝ) • e₂ := by
    have hdiff : x - w 3 = intCastVec (zx - z 3) := by rw [hzx, hz 3, intCastVec_sub]; abel
    have he₁ : e₁ = intCastVec e₁ℤ := by dsimp only [e₁, e₁ℤ]; rw [hz 0, hz 3, intCastVec_sub]; abel
    have he₂ : e₂ = intCastVec e₂ℤ := by dsimp only [e₂, e₂ℤ]; rw [hz 2, hz 3, intCastVec_sub]; abel
    rw [hdiff, hzx_eq, he₁, he₂]; ext m; simp [intCastVec_apply]
  have hle_i : ∀ i : Fin 4, a i ⬝ᵥ (x - w i) ≤ 0 := fun i ↦ by
    rw [dotProduct_sub, hw_act i]; linarith [mem_halfspaceInter_iff.mp (hK ▸ hxK) i]
  have h0_ineq : ((ξ : ℝ) - 1) * (a 0 ⬝ᵥ e₁) + (η : ℝ) * (a 0 ⬝ᵥ e₂) ≤ 0 := by
    have : x - w 0 = ((ξ : ℝ) - 1) • e₁ + (η : ℝ) • e₂ := by
      ext m; have := congrFun hx_eq m; simp [e₁] at this ⊢; linarith
    have h := hle_i 0
    rwa [this, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have h1_ineq : ((ξ : ℝ) - 1) * (a 1 ⬝ᵥ e₁) + ((η : ℝ) - 1) * (a 1 ⬝ᵥ e₂) ≤ 0 := by
    have : x - w 1 = ((ξ : ℝ) - 1) • e₁ + ((η : ℝ) - 1) • e₂ := by
      ext m; have h1 := congrFun hx_eq m; have h2 := congrFun hw1_eq m
      simp [e₁, e₂] at h1 h2 ⊢; linarith
    have h := hle_i 1
    rwa [this, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have h2_ineq : (ξ : ℝ) * (a 2 ⬝ᵥ e₁) + ((η : ℝ) - 1) * (a 2 ⬝ᵥ e₂) ≤ 0 := by
    have : x - w 2 = (ξ : ℝ) • e₁ + ((η : ℝ) - 1) • e₂ := by
      ext m; have := congrFun hx_eq m; simp [e₂] at this ⊢; linarith
    have h := hle_i 2
    rwa [this, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have h3_ineq : (ξ : ℝ) * (a 3 ⬝ᵥ e₁) + (η : ℝ) * (a 3 ⬝ᵥ e₂) ≤ 0 := by
    have h := hle_i 3
    rwa [hx_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  rcases le_or_gt ξ 0 with hξ0 | hξ1 <;> rcases le_or_gt η 0 with hη0 | hη1
  · have hξR : (ξ : ℝ) ≤ 0 := Int.cast_nonpos.mpr hξ0
    have hηR : (η : ℝ) ≤ 0 := Int.cast_nonpos.mpr hη0
    have hξe : (ξ : ℝ) = 0 := by nlinarith
    have hηe : (η : ℝ) = 0 := by nlinarith
    exact ⟨3, (sub_eq_zero.mp (by rw [hx_eq, hξe, hηe]; simp)).symm⟩
  · have hξR : (ξ : ℝ) ≤ 0 := Int.cast_nonpos.mpr hξ0
    have hηR : (1 : ℝ) ≤ (η : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hη1
    have hξe : (ξ : ℝ) = 0 := by nlinarith
    have hηe : (η : ℝ) = 1 := by nlinarith
    exact ⟨2, by ext m; have := congrFun hx_eq m; simp [e₂, hξe, hηe] at this; linarith⟩
  · have hξR : (1 : ℝ) ≤ (ξ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hξ1
    have hηR : (η : ℝ) ≤ 0 := Int.cast_nonpos.mpr hη0
    have hξe : (ξ : ℝ) = 1 := by nlinarith
    have hηe : (η : ℝ) = 0 := by nlinarith
    exact ⟨0, by ext m; have := congrFun hx_eq m; simp [e₁, hξe, hηe] at this; linarith⟩
  · have hξR : (1 : ℝ) ≤ (ξ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hξ1
    have hηR : (1 : ℝ) ≤ (η : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hη1
    have hξe : (ξ : ℝ) = 1 := by nlinarith
    have hηe : (η : ℝ) = 1 := by nlinarith
    exact ⟨1, by
      ext m; have h1 := congrFun hx_eq m; have h2 := congrFun hw1_eq m
      simp [e₁, e₂, hξe, hηe] at h1 h2; linarith⟩

/-- Cyclic `4 × 4` barycentric linear independence criterion. -/
private lemma linearIndependent_quad_barycentric_iff {θ : Fin 4 → ℝ}
    (hθ : ∀ i : Fin 4, 0 < θ i ∧ θ i < 1) :
    LinearIndependent ℝ
        (![![1 - θ 0, θ 0, 0, 0], ![0, 1 - θ 1, θ 1, 0],
          ![0, 0, 1 - θ 2, θ 2], ![θ 3, 0, 0, 1 - θ 3]] : Fin 4 → Fin 4 → ℝ) ↔
      (1 - θ 0) * (1 - θ 1) * (1 - θ 2) * (1 - θ 3) ≠ θ 0 * θ 1 * θ 2 * θ 3 := by
  let s : Fin 4 → Fin 4 → ℝ :=
    ![![1 - θ 0, θ 0, 0, 0], ![0, 1 - θ 1, θ 1, 0],
      ![0, 0, 1 - θ 2, θ 2], ![θ 3, 0, 0, 1 - θ 3]]
  change LinearIndependent ℝ s ↔ _; constructor
  · intro hlin heq
    let c : Fin 4 → ℝ :=
      ![(1 - θ 1) * (1 - θ 2) * (1 - θ 3), -(θ 0 * (1 - θ 2) * (1 - θ 3)),
        θ 0 * θ 1 * (1 - θ 3), -(θ 0 * θ 1 * θ 2)]
    have hcomb : ∑ j : Fin 4, c j • s j = 0 := funext fun i ↦ by
      match i with
      | 0 => simp [Fin.sum_univ_four, c, s]; linarith
      | 1 => simp [Fin.sum_univ_four, c, s]; ring
      | 2 => simp [Fin.sum_univ_four, c, s]; ring
      | 3 => simp [Fin.sum_univ_four, c, s]; ring
    have hc0 : c 0 = 0 := Fintype.linearIndependent_iff.mp hlin c hcomb 0
    have hpos : 0 < c 0 :=
      mul_pos (mul_pos (sub_pos.mpr (hθ 1).2) (sub_pos.mpr (hθ 2).2)) (sub_pos.mpr (hθ 3).2)
    linarith
  · intro hne; rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 * (1 - θ 0) + c 3 * θ 3 = 0 := by
      have := congrFun hc 0; simp [Fin.sum_univ_four, s] at this; linarith
    have h1 : c 0 * θ 0 + c 1 * (1 - θ 1) = 0 := by
      have := congrFun hc 1; simp [Fin.sum_univ_four, s] at this; linarith
    have h2 : c 1 * θ 1 + c 2 * (1 - θ 2) = 0 := by
      have := congrFun hc 2; simp [Fin.sum_univ_four, s] at this; linarith
    have h3 : c 2 * θ 2 + c 3 * (1 - θ 3) = 0 := by
      have := congrFun hc 3; simp [Fin.sum_univ_four, s] at this; linarith
    have hc0_mul : c 0 * ((1 - θ 0) * (1 - θ 1) * (1 - θ 2) * (1 - θ 3) -
        θ 0 * θ 1 * θ 2 * θ 3) = 0 := by
      linear_combination (1 - θ 1) * (1 - θ 2) * (1 - θ 3) * h0 - θ 1 * θ 2 * θ 3 * h1 +
        (1 - θ 1) * θ 2 * θ 3 * h2 - (1 - θ 1) * (1 - θ 2) * θ 3 * h3
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0_mul).resolve_right (sub_ne_zero.mpr hne)
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right (sub_pos.mpr (hθ 1).2).ne'
    have hc2 : c 2 = 0 := by
      rw [hc1, zero_mul, zero_add] at h2
      exact (mul_eq_zero.mp h2).resolve_right (sub_pos.mpr (hθ 2).2).ne'
    have hc3 : c 3 = 0 := by
      rw [hc2, zero_mul, zero_add] at h3
      exact (mul_eq_zero.mp h3).resolve_right (sub_pos.mpr (hθ 3).2).ne'
    intro j; fin_cases j <;> assumption

/-- Pure real-algebra step for the parallelogram quadrilateral slope-ratio identity. -/
private lemma quad_slope_ratio_algebra {m0 m1 m2 m3 : ℝ} {θ : Fin 4 → ℝ}
    (hm0 : 0 < m0) (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (hθ : ∀ i : Fin 4, 0 < θ i ∧ θ i < 1)
    (hρ0 : θ 0 / (1 - θ 0) = m3 * (m0 + m1) / (m0 + m3))
    (hρ1 : θ 1 / (1 - θ 1) = (m1 + m2) / (m2 * (m0 + m1)))
    (hρ2 : θ 2 / (1 - θ 2) = m1 * (m2 + m3) / (m1 + m2))
    (hρ3 : θ 3 / (1 - θ 3) = (m0 + m3) / (m0 * (m2 + m3)))
    (hprod : (1 - θ 0) * (1 - θ 1) * (1 - θ 2) * (1 - θ 3) = θ 0 * θ 1 * θ 2 * θ 3) :
    θ 0 = θ 2 ∧ θ 1 = 1 - θ 0 ∧ θ 3 = 1 - θ 0 := by
  have hd0 : 1 - θ 0 ≠ 0 := (sub_pos.mpr (hθ 0).2).ne'
  have hd1 : 1 - θ 1 ≠ 0 := (sub_pos.mpr (hθ 1).2).ne'
  have hd2 : 1 - θ 2 ≠ 0 := (sub_pos.mpr (hθ 2).2).ne'
  have hd3 : 1 - θ 3 ≠ 0 := (sub_pos.mpr (hθ 3).2).ne'
  have h03 : m0 + m3 ≠ 0 := by linarith
  have h01 : m0 + m1 ≠ 0 := by linarith
  have h12 : m1 + m2 ≠ 0 := by linarith
  have h23 : m2 + m3 ≠ 0 := by linarith
  have hprod_div :
      (θ 0 / (1 - θ 0)) * (θ 1 / (1 - θ 1)) * (θ 2 / (1 - θ 2)) * (θ 3 / (1 - θ 3)) = 1 := by
    field_simp [hd0, hd1, hd2, hd3]; linarith
  have hm_eq : m1 * m3 = m0 * m2 := by
    rw [hρ0, hρ1, hρ2, hρ3] at hprod_div
    field_simp [h03, h01, h12, h23, hm0.ne', hm2.ne'] at hprod_div
    linarith
  have hρ02 : θ 0 / (1 - θ 0) = θ 2 / (1 - θ 2) := by
    rw [hρ0, hρ2]; field_simp [h03, h12]
    linear_combination (m1 - m3) * hm_eq
  have hρ01 : (θ 0 / (1 - θ 0)) * (θ 1 / (1 - θ 1)) = 1 := by
    rw [hρ0, hρ1]; field_simp [h03, h01, hm2.ne']
    linear_combination hm_eq
  have hρ03 : (θ 0 / (1 - θ 0)) * (θ 3 / (1 - θ 3)) = 1 := by
    rw [hρ0, hρ3]; field_simp [h03, h23, hm0.ne']
    linear_combination hm_eq
  refine ⟨by field_simp [hd0, hd2] at hρ02; linarith,
    by field_simp [hd0, hd1] at hρ01; linarith,
    by field_simp [hd0, hd3] at hρ03; linarith⟩

/-- For a parallelogram of edge points `w 0 + w 2 = w 1 + w 3` on an ordered planar quadrilateral,
vanishing of `(1 - θ 0)(1 - θ 1)(1 - θ 2)(1 - θ 3) - θ 0 θ 1 θ 2 θ 3` is equivalent to
`HasAlternatingQuadRatio r w`. -/
private lemma prod_barycentric_eq_iff_hasAlternatingQuadRatio {K : Set (Fin 2 → ℝ)}
    {r w : Fin 4 → Fin 2 → ℝ} {θ : Fin 4 → ℝ} (hord : IsOrderedPlanarQuad K r)
    (hpar : w 0 + w 2 = w 1 + w 3) (hθ : ∀ i : Fin 4, 0 < θ i ∧ θ i < 1)
    (hw_eq : ∀ i : Fin 4, w i = (1 - θ i) • r i + θ i • r (i + 1)) :
    (1 - θ 0) * (1 - θ 1) * (1 - θ 2) * (1 - θ 3) = θ 0 * θ 1 * θ 2 * θ 3 ↔
      HasAlternatingQuadRatio r w := by
  have hr_ne : ∀ i : Fin 4, r i ≠ r (i + 1) := fun i ↦ hord.injective.ne (by fin_cases i <;> decide)
  rw [hasAlternatingQuadRatio_iff_of_openSegment_weights hr_ne hθ hw_eq]
  refine ⟨fun hprod ↦ ?_, fun ⟨h02, h10, h30⟩ ↦ by rw [h10, h30, h02]; ring⟩
  obtain ⟨a, c, hirr, hK, hfac⟩ := hord.exists_ordered_halfspaceRep
  have hwseg : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1)) := fun i ↦
    ⟨1 - θ i, θ i, sub_pos.mpr (hθ i).2, (hθ i).1, sub_add_cancel 1 (θ i), (hw_eq i).symm⟩
  obtain ⟨hact_r, _⟩ := ordered_quad_vertex_ineqs hord hirr hK hfac
  obtain ⟨hw_act, hw_lt⟩ := ordered_quad_open_edge_ineqs hord hirr hK hfac hwseg
  obtain ⟨hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3⟩ := quad_parallelogram_dot_signs hpar hw_act hw_lt
  set e₁ : Fin 2 → ℝ := w 0 - w 3; set e₂ : Fin 2 → ℝ := w 2 - w 3
  have hdet_ne : det2 e₁ e₂ ≠ 0 := det2_ne_zero_of_linearIndependent <| by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hcomb : g 0 • e₁ + g 1 • e₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hd0 : g 0 * (a 0 ⬝ᵥ e₁) + g 1 * (a 0 ⬝ᵥ e₂) = 0 := by
      simpa [dotProduct_add, dotProduct_smul] using congrArg (a 0 ⬝ᵥ ·) hcomb
    have hd1 : g 0 * (a 1 ⬝ᵥ e₁) + g 1 * (a 1 ⬝ᵥ e₂) = 0 := by
      simpa [dotProduct_add, dotProduct_smul] using congrArg (a 1 ⬝ᵥ ·) hcomb
    have hda : 0 < (a 0 ⬝ᵥ e₁) * (a 1 ⬝ᵥ e₂) - (a 0 ⬝ᵥ e₂) * (a 1 ⬝ᵥ e₁) := by nlinarith
    have hg0 : g 0 = 0 := (mul_eq_zero.mp (by
      linear_combination (a 1 ⬝ᵥ e₂) * hd0 - (a 0 ⬝ᵥ e₂) * hd1 :
        g 0 * ((a 0 ⬝ᵥ e₁) * (a 1 ⬝ᵥ e₂) - (a 0 ⬝ᵥ e₂) * (a 1 ⬝ᵥ e₁)) = 0)).resolve_right hda.ne'
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_mul, zero_add] at hd1; exact (mul_eq_zero.mp hd1).resolve_right hq1.ne'
    intro k; fin_cases k <;> assumption
  have hdn : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0 := hdet_ne
  let ξ : (Fin 2 → ℝ) → ℝ := fun x ↦ det2 (x - w 3) e₂ / det2 e₁ e₂
  let η : (Fin 2 → ℝ) → ℝ := fun x ↦ det2 e₁ (x - w 3) / det2 e₁ e₂
  have hdecomp : ∀ x : Fin 2 → ℝ, x - w 3 = ξ x • e₁ + η x • e₂ := fun x ↦
    fin2_ext
      (by simp only [ξ, η, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet_ne]
          simp only [det2, Pi.sub_apply]; ring)
      (by simp only [ξ, η, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet_ne]
          simp only [det2, Pi.sub_apply]; ring)
  have hξ_aff : ∀ (t : ℝ) (x y : Fin 2 → ℝ), ξ ((1 - t) • x + t • y) = (1 - t) * ξ x + t * ξ y :=
    fun t x y ↦ by simp only [ξ, det2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                   field_simp [hdn]; ring
  have hη_aff : ∀ (t : ℝ) (x y : Fin 2 → ℝ), η ((1 - t) • x + t • y) = (1 - t) * η x + t * η y :=
    fun t x y ↦ by simp only [η, det2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                   field_simp [hdn]; ring
  let m0 : ℝ := -(a 0 ⬝ᵥ e₁) / (a 0 ⬝ᵥ e₂); let m1 : ℝ := (a 1 ⬝ᵥ e₁) / (a 1 ⬝ᵥ e₂)
  let m2 : ℝ := -(a 2 ⬝ᵥ e₁) / (a 2 ⬝ᵥ e₂); let m3 : ℝ := (a 3 ⬝ᵥ e₁) / (a 3 ⬝ᵥ e₂)
  have hm0 : 0 < m0 := div_pos_of_neg_of_neg (by linarith) hq0
  have hm1 : 0 < m1 := div_pos hp1 hq1
  have hm2 : 0 < m2 := div_pos (by linarith) hq2
  have hm3 : 0 < m3 := div_pos_of_neg_of_neg hp3 hq3
  have hf0 : ∀ x, a 0 ⬝ᵥ x = c 0 → η x = m0 * (ξ x - 1) := fun x hx ↦ by
    have h0 : a 0 ⬝ᵥ (x - w 0) = 0 := by rw [dotProduct_sub, hx, hw_act 0, sub_self]
    have hx0 : x - w 0 = (ξ x - 1) • e₁ + η x • e₂ := by
      ext j; have := congrFun (hdecomp x) j; simp [e₁] at this ⊢; linarith
    rw [hx0, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h0
    dsimp [m0]; rw [div_mul_eq_mul_div, eq_div_iff hq0.ne]; linarith
  have hf1 : ∀ x, a 1 ⬝ᵥ x = c 1 → η x - 1 = -m1 * (ξ x - 1) := fun x hx ↦ by
    have h1 : a 1 ⬝ᵥ (x - w 1) = 0 := by rw [dotProduct_sub, hx, hw_act 1, sub_self]
    have hx1 : x - w 1 = (ξ x - 1) • e₁ + (η x - 1) • e₂ := by
      ext j; have h1' := congrFun (hdecomp x) j; have h2' := congrFun hpar j
      simp [e₁, e₂] at h1' h2' ⊢; linarith
    rw [hx1, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    dsimp [m1]; field_simp [hq1.ne']; linarith
  have hf2 : ∀ x, a 2 ⬝ᵥ x = c 2 → η x - 1 = m2 * ξ x := fun x hx ↦ by
    have h2 : a 2 ⬝ᵥ (x - w 2) = 0 := by rw [dotProduct_sub, hx, hw_act 2, sub_self]
    have hx2 : x - w 2 = ξ x • e₁ + (η x - 1) • e₂ := by
      ext j; have := congrFun (hdecomp x) j; simp [e₂] at this ⊢; linarith
    rw [hx2, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h2
    dsimp [m2]; field_simp [hq2.ne']; linarith
  have hf3 : ∀ x, a 3 ⬝ᵥ x = c 3 → η x = -m3 * ξ x := fun x hx ↦ by
    have h3 : a 3 ⬝ᵥ (x - w 3) = 0 := by rw [dotProduct_sub, hx, hw_act 3, sub_self]
    rw [hdecomp x, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h3
    dsimp [m3]; rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hq3.ne]; linarith
  have hr0_0 := hf0 (r 0) (hact_r 0).1; have hr0_3 := hf3 (r 0) (hact_r 3).2
  have hr1_0 := hf0 (r 1) (hact_r 0).2; have hr1_1 := hf1 (r 1) (hact_r 1).1
  have hr2_1 := hf1 (r 2) (hact_r 1).2; have hr2_2 := hf2 (r 2) (hact_r 2).1
  have hr3_2 := hf2 (r 3) (hact_r 2).2; have hr3_3 := hf3 (r 3) (hact_r 3).1
  have hξr0 : 1 - ξ (r 0) = m3 / (m0 + m3) := by
    rw [eq_div_iff (by linarith : m0 + m3 ≠ 0)]; linear_combination hr0_0 - hr0_3
  have hηr0 : -η (r 0) = m0 * m3 / (m0 + m3) := by
    rw [eq_div_iff (by linarith : m0 + m3 ≠ 0)]; linear_combination -m3 * hr0_0 - m0 * hr0_3
  have hξr1 : ξ (r 1) - 1 = 1 / (m0 + m1) := by
    rw [eq_div_iff (by linarith : m0 + m1 ≠ 0)]; linear_combination hr1_1 - hr1_0
  have hηr1 : 1 - η (r 1) = m1 / (m0 + m1) := by
    rw [eq_div_iff (by linarith : m0 + m1 ≠ 0)]; linear_combination -m1 * hr1_0 - m0 * hr1_1
  have hξr2 : ξ (r 2) = m1 / (m1 + m2) := by
    rw [eq_div_iff (by linarith : m1 + m2 ≠ 0)]; linear_combination hr2_1 - hr2_2
  have hηr2 : η (r 2) - 1 = m1 * m2 / (m1 + m2) := by
    rw [eq_div_iff (by linarith : m1 + m2 ≠ 0)]; linear_combination m1 * hr2_2 + m2 * hr2_1
  have hξr3 : -ξ (r 3) = 1 / (m2 + m3) := by
    rw [eq_div_iff (by linarith : m2 + m3 ≠ 0)]; linear_combination hr3_2 - hr3_3
  have hηr3 : η (r 3) = m3 / (m2 + m3) := by
    rw [eq_div_iff (by linarith : m2 + m3 ≠ 0)]; linear_combination m3 * hr3_2 + m2 * hr3_3
  have hξw0 : ξ (w 0) = 1 := by simp [ξ, e₁, div_self hdet_ne]
  have hηw1 : η (w 1) = 1 := by
    have h13 : w 1 - w 3 = e₁ + e₂ := by
      ext m; have := congrFun hpar m; simp [e₁, e₂] at this ⊢; linarith
    have hdet1 : det2 e₁ (e₁ + e₂) = det2 e₁ e₂ := by simp [det2]; ring
    simp [η, h13, hdet1, div_self hdet_ne]
  have hξw2 : ξ (w 2) = 0 := by
    have : det2 e₂ e₂ = 0 := by simp [det2]; ring
    simp [ξ, e₂, this]
  have hηw3 : η (w 3) = 0 := by simp [η, det2]
  have h03 : m0 + m3 ≠ 0 := by linarith
  have h01 : m0 + m1 ≠ 0 := by linarith
  have h12 : m1 + m2 ≠ 0 := by linarith
  have h23 : m2 + m3 ≠ 0 := by linarith
  have hρ0 : θ 0 / (1 - θ 0) = m3 * (m0 + m1) / (m0 + m3) := by
    have hw0 := hξw0 ▸ (congrArg ξ (hw_eq 0)).trans (hξ_aff (θ 0) (r 0) (r 1))
    have h0 : (1 - θ 0) * (1 - ξ (r 0)) = θ 0 * (ξ (r 1) - 1) := by linarith
    rw [hξr0, hξr1] at h0
    have hd0 : 1 - θ 0 ≠ 0 := (sub_pos.mpr (hθ 0).2).ne'
    field_simp [hd0, h03, h01] at h0 ⊢; linarith
  have hρ1 : θ 1 / (1 - θ 1) = (m1 + m2) / (m2 * (m0 + m1)) := by
    have hw1 := hηw1 ▸ (congrArg η (hw_eq 1)).trans (hη_aff (θ 1) (r 1) (r 2))
    have h1 : (1 - θ 1) * (1 - η (r 1)) = θ 1 * (η (r 2) - 1) := by linarith
    rw [hηr1, hηr2] at h1
    have hd1 : 1 - θ 1 ≠ 0 := (sub_pos.mpr (hθ 1).2).ne'
    field_simp [hd1, h01, h12, hm2.ne'] at h1 ⊢; linarith
  have hρ2 : θ 2 / (1 - θ 2) = m1 * (m2 + m3) / (m1 + m2) := by
    have hw2 := hξw2 ▸ (congrArg ξ (hw_eq 2)).trans (hξ_aff (θ 2) (r 2) (r 3))
    have h2 : (1 - θ 2) * ξ (r 2) = θ 2 * (-ξ (r 3)) := by linarith
    rw [hξr2, hξr3] at h2
    have hd2 : 1 - θ 2 ≠ 0 := (sub_pos.mpr (hθ 2).2).ne'
    field_simp [hd2, h12, h23] at h2 ⊢; linarith
  have hρ3 : θ 3 / (1 - θ 3) = (m0 + m3) / (m0 * (m2 + m3)) := by
    have hw3 := hηw3 ▸ (congrArg η (hw_eq 3)).trans (hη_aff (θ 3) (r 3) (r 0))
    have h3 : (1 - θ 3) * η (r 3) = θ 3 * (-η (r 0)) := by linarith
    rw [hηr3, hηr0] at h3
    have hd3 : 1 - θ 3 ≠ 0 := (sub_pos.mpr (hθ 3).2).ne'
    field_simp [hd3, h23, h03, hm0.ne'] at h3 ⊢; linarith
  exact quad_slope_ratio_algebra hm0 hm1 hm2 hm3 hθ hρ0 hρ1 hρ2 hρ3 hprod

/-- **Cornuéjols–Margot Planar Quadrilateral Facet Characterization**: if `K` is a cyclically
ordered planar quadrilateral with `0 ∈ interior K`, `Disjoint (interior K) (affineLattice b)`, and
`w i ∈ affineLattice b ∩ openSegment ℝ (r i) (r (i + 1))` for all `i : Fin 4`, then
`∑ i, s i ≥ 1` defines a cut facet of `continuousFeasibleSet (affineLattice b) r` if and only if
the alternating edge-ratio condition `HasAlternatingQuadRatio r w` fails. -/
theorem isCutFacet_continuousFeasibleSet_planar_quad_iff {b : Fin 2 → ℝ}
    {K : Set (Fin 2 → ℝ)} {r w : Fin 4 → Fin 2 → ℝ}
    (hord : IsOrderedPlanarQuad K r) (h0 : (0 : Fin 2 → ℝ) ∈ interior K)
    (hdisj : Disjoint (interior K) (affineLattice b))
    (hwS : ∀ i : Fin 4, w i ∈ affineLattice b)
    (hwseg : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1))) :
    IsCutFacet (continuousFeasibleSet (affineLattice b) r) (fun _ ↦ 1) ↔
      ¬ HasAlternatingQuadRatio r w := by
  have hcgf : IsContinuousCGF (affineLattice b) (gauge K) :=
    (isContinuousCGF_gauge_iff hord.convex h0).mpr hdisj
  have hg1 : ∀ i : Fin 4, gauge K (r i) = 1 := gauge_planar_quad_vertex_eq_one hord h0
  have hvalid : IsCutIneq (continuousFeasibleSet (affineLattice b) r) (fun _ ↦ 1) :=
    isCutIneq_iff.mpr fun s hs ↦ by
      simpa [dotProduct, hg1] using (isContinuousCGF_iff.mp hcgf) 4 r s hs
  have hex_θ : ∀ i : Fin 4, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ w i = (1 - θ) • r i + θ • r (i + 1) :=
    fun i ↦ by
      obtain ⟨α, β, _, hβ, hαβ, hcomb⟩ := hwseg i
      exact ⟨β, hβ, by linarith, by rw [← hcomb, show 1 - β = α by linarith]⟩
  choose θ hθ0 hθ1 hw_eq using hex_θ
  have hθ : ∀ i : Fin 4, 0 < θ i ∧ θ i < 1 := fun i ↦ ⟨hθ0 i, hθ1 i⟩
  have hw0 : w 0 = (1 - θ 0) • r 0 + θ 0 • r 1 := hw_eq 0
  have hw1 : w 1 = (1 - θ 1) • r 1 + θ 1 • r 2 := hw_eq 1
  have hw2 : w 2 = (1 - θ 2) • r 2 + θ 2 • r 3 := hw_eq 2
  have hw3 : w 3 = (1 - θ 3) • r 3 + θ 3 • r 0 := hw_eq 3
  let s : Fin 4 → Fin 4 → ℝ :=
    ![![1 - θ 0, θ 0, 0, 0], ![0, 1 - θ 1, θ 1, 0],
      ![0, 0, 1 - θ 2, θ 2], ![θ 3, 0, 0, 1 - θ 3]]
  have hs_mem : ∀ j : Fin 4,
      s j ∈ continuousFeasibleSet (affineLattice b) r ∧ (fun _ ↦ (1 : ℝ)) ⬝ᵥ s j = 1 := fun j ↦ by
    fin_cases j
    · exact ⟨mem_continuousFeasibleSet_iff.mpr
          ⟨fun i ↦ by fin_cases i <;> simp [s] <;> linarith [hθ0 0, hθ1 0],
            by simpa [s, Fin.sum_univ_four, ← hw0] using hwS 0⟩,
        by simp [s, dotProduct, Fin.sum_univ_four]⟩
    · exact ⟨mem_continuousFeasibleSet_iff.mpr
          ⟨fun i ↦ by fin_cases i <;> simp [s] <;> linarith [hθ0 1, hθ1 1],
            by simpa [s, Fin.sum_univ_four, ← hw1] using hwS 1⟩,
        by simp [s, dotProduct, Fin.sum_univ_four]⟩
    · exact ⟨mem_continuousFeasibleSet_iff.mpr
          ⟨fun i ↦ by fin_cases i <;> simp [s] <;> linarith [hθ0 2, hθ1 2],
            by simpa [s, Fin.sum_univ_four, ← hw2] using hwS 2⟩,
        by simp [s, dotProduct, Fin.sum_univ_four]⟩
    · exact ⟨mem_continuousFeasibleSet_iff.mpr
          ⟨fun i ↦ by fin_cases i <;> simp [s] <;> linarith [hθ0 3, hθ1 3],
            by
              have hsum3 : ∑ i : Fin 4, s 3 i • r i = w 3 := by
                simp only [s, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val, zero_smul, add_zero]
                rw [hw3, add_comm]
              exact hsum3.symm ▸ hwS 3⟩,
        by simp [s, dotProduct, Fin.sum_univ_four]⟩
  have hpar := hord.edge_points_parallelogram hdisj hwS hwseg
  have hKS := hord.inter_affineLattice_eq_range hdisj hwS hwseg
  obtain ⟨a, c, hirr, hK, hfac⟩ := hord.exists_ordered_halfspaceRep
  obtain ⟨hact_r, hlt_r⟩ := ordered_quad_vertex_ineqs hord hirr hK hfac
  have hact_mem_range : ∀ v : Fin 4 → ℝ,
      v ∈ continuousFeasibleSet (affineLattice b) r → (fun _ ↦ (1 : ℝ)) ⬝ᵥ v = 1 →
      v ∈ Set.range s := fun v hv hv1 ↦ by
    obtain ⟨hv_nonneg, hv_mem⟩ := mem_continuousFeasibleSet_iff.mp hv
    have hv_sum : ∑ i : Fin 4, v i = 1 := by simpa [dotProduct] using hv1
    have hxK : (∑ i : Fin 4, v i • r i) ∈ K :=
      hord.eq_convexHull ▸ (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hv_nonneg i) hv_sum
        fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := (hKS ▸ ⟨hxK, hv_mem⟩ : (∑ i : Fin 4, v i • r i) ∈ Set.range w)
    have hdot_k : a k ⬝ᵥ (∑ i : Fin 4, v i • r i) = c k := by
      rw [← hk, hw_eq k, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, (hact_r k).1, (hact_r k).2]; ring
    have hzero_other : ∀ j : Fin 4, j ≠ k → j ≠ k + 1 → v j = 0 := fun j hj1 hj2 ↦ by
      by_contra hne0
      have hvj_pos : 0 < v j := lt_of_le_of_ne (hv_nonneg j) (Ne.symm hne0)
      have hlt_sum : a k ⬝ᵥ (∑ i : Fin 4, v i • r i) < c k := by
        rw [dotProduct_sum]
        have hlt_t : ∑ i : Fin 4, v i * (a k ⬝ᵥ r i) < ∑ i : Fin 4, v i * c k :=
          Finset.sum_lt_sum
            (fun i _ ↦ mul_le_mul_of_nonneg_left
              (mem_halfspaceInter_iff.mp (hK ▸ hord.mem_vertex i) k) (hv_nonneg i))
            ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hlt_r k j hj1 hj2) hvj_pos⟩
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul]]
        rwa [← Finset.sum_mul, hv_sum, one_mul] at hlt_t
      linarith
    have huniq : ∀ {u₁ u₂ : Fin 2 → ℝ} {α β : ℝ}, u₁ ≠ u₂ →
        (1 - α) • u₁ + α • u₂ = (1 - β) • u₁ + β • u₂ → α = β := fun {u₁ u₂ α β} hne heq ↦ by
      have hsub : (α - β) • (u₂ - u₁) = 0 := by
        ext m; have := congrFun heq m
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        linarith
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne.symm))
    refine ⟨k, ?_⟩
    match k with
    | 0 =>
      have hv2 : v 2 = 0 := hzero_other 2 (by decide) (by decide)
      have hv3 : v 3 = 0 := hzero_other 3 (by decide) (by decide)
      have hv01 : v 0 = 1 - v 1 := by simp [Fin.sum_univ_four, hv2, hv3] at hv_sum; linarith
      have hv1_eq : v 1 = θ 0 := huniq (hord.injective.ne (by decide : (0 : Fin 4) ≠ 1))
        (by rw [← hw0, hk]; simp [Fin.sum_univ_four, hv2, hv3, hv01])
      ext i; fin_cases i <;> simp [s, hv01, hv1_eq, hv2, hv3]
    | 1 =>
      have hv3 : v 3 = 0 := hzero_other 3 (by decide) (by decide)
      have hv0 : v 0 = 0 := hzero_other 0 (by decide) (by decide)
      have hv12 : v 1 = 1 - v 2 := by simp [Fin.sum_univ_four, hv3, hv0] at hv_sum; linarith
      have hv2_eq : v 2 = θ 1 := huniq (hord.injective.ne (by decide : (1 : Fin 4) ≠ 2))
        (by rw [← hw1, hk]; simp [Fin.sum_univ_four, hv3, hv0, hv12])
      ext i; fin_cases i <;> simp [s, hv0, hv12, hv2_eq, hv3]
    | 2 =>
      have hv0 : v 0 = 0 := hzero_other 0 (by decide) (by decide)
      have hv1 : v 1 = 0 := hzero_other 1 (by decide) (by decide)
      have hv23 : v 2 = 1 - v 3 := by simp [Fin.sum_univ_four, hv0, hv1] at hv_sum; linarith
      have hv3_eq : v 3 = θ 2 := huniq (hord.injective.ne (by decide : (2 : Fin 4) ≠ 3))
        (by rw [← hw2, hk]; simp [Fin.sum_univ_four, hv0, hv1, hv23])
      ext i; fin_cases i <;> simp [s, hv0, hv1, hv23, hv3_eq]
    | 3 =>
      have hv1 : v 1 = 0 := hzero_other 1 (by decide) (by decide)
      have hv2 : v 2 = 0 := hzero_other 2 (by decide) (by decide)
      have hv30 : v 3 = 1 - v 0 := by simp [Fin.sum_univ_four, hv1, hv2] at hv_sum; linarith
      have hv0_eq : v 0 = θ 3 := huniq (hord.injective.ne (by decide : (3 : Fin 4) ≠ 0))
        (by rw [← hw3, hk]; simp [Fin.sum_univ_four, hv1, hv2, hv30, add_comm])
      ext i; fin_cases i <;> simp [s, hv0_eq, hv1, hv2, hv30]
  rw [isCutFacet_iff, ← prod_barycentric_eq_iff_hasAlternatingQuadRatio hord hpar hθ hw_eq]
  change _ ↔ (1 - θ 0) * (1 - θ 1) * (1 - θ 2) * (1 - θ 3) ≠ θ 0 * θ 1 * θ 2 * θ 3
  rw [← linearIndependent_quad_barycentric_iff hθ]
  refine ⟨fun ⟨_, v, hv, hlin_v⟩ ↦ ?_, fun hlin_s ↦ ⟨hvalid, s, hs_mem, hlin_s⟩⟩
  have hspan_s : Submodule.span ℝ (Set.range s) = ⊤ :=
    top_unique ((hlin_v.span_eq_top_of_card_eq_finrank (by simp)).symm.le.trans
      (Submodule.span_mono fun _ ⟨j, hj⟩ ↦ hj ▸ hact_mem_range (v j) (hv j).1 (hv j).2))
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_s.ge (by simp)

end PlanarQuadFacet

end Optimization.LatticeFree
