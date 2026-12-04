module

public import PaperLib.AlgebraicGeometry.Fano.DegenerationsUnobstructedFano.ReflexiveMinkowski.DelPezzo

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# Altmann Lattice Minkowski Decompositions of Planar Reflexive Polygons

Altmann lattice Minkowski decompositions for planar lattice polygons in $\mathbb{Q}^2$ and
one-dimensional lattice segments in $\mathbb{Q}^1$: halfspace characterization and failure of
reflexivity for the standard unit triangle $\Delta_2$, lattice Minkowski-indecomposability of
$\Delta_2$, nontrivial Minkowski decompositions of $[0, 2]$ and the unit square $\square_2$,
lattice-point cardinality invariance under lattice translation, and the two inequivalent
decompositions of the degree-$6$ del Pezzo hexagon $P_{\mathrm{hex}}$ (two triangles versus
segment plus parallelogram).

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.standardUnitTriangleVertices`,
  `PaperLib.AlgebraicGeometry.standardUnitTriangle`: vertex set and rational convex hull of
  $\Delta_2 \subseteq \mathbb{Q}^2$.
- `PaperLib.AlgebraicGeometry.segmentZeroTwoVertices`,
  `PaperLib.AlgebraicGeometry.segmentZeroOneVertices`: vertex sets of $[0, 2]$ and $[0, 1]$ in
  $\mathbb{Z}^1$.
- `PaperLib.AlgebraicGeometry.unitSquareVertices`,
  `PaperLib.AlgebraicGeometry.unitHorizSegVertices`,
  `PaperLib.AlgebraicGeometry.unitVertSegVertices`: vertex sets of $\square_2$ and the unit
  coordinate segments in $\mathbb{Z}^2$.
- `PaperLib.AlgebraicGeometry.hexTriPosVertices`,
  `PaperLib.AlgebraicGeometry.hexTriNegVertices`,
  `PaperLib.AlgebraicGeometry.hexParallelogramVertices`: Altmann Minkowski summand vertex sets for
  the degree-$6$ del Pezzo hexagon $P_{\mathrm{hex}}$.

## Main results

- `PaperLib.AlgebraicGeometry.mem_standardUnitTriangle_iff`,
  `PaperLib.AlgebraicGeometry.convex_standardUnitTriangle`,
  `PaperLib.AlgebraicGeometry.zero_mem_standardUnitTriangle`,
  `PaperLib.AlgebraicGeometry.intToRatVec_mem_standardUnitTriangle_iff`,
  `PaperLib.AlgebraicGeometry.not_hasZeroInRadialInterior_standardUnitTriangle`,
  `PaperLib.AlgebraicGeometry.not_isReflexiveRatPolytope_standardUnitTriangle`: halfspace and
  lattice-point characterizations of $\Delta_2$, origin boundary membership, and failure of
  reflexivity.
- `PaperLib.AlgebraicGeometry.subsingleton_or_of_standardUnitTriangle_eq_add`,
  `PaperLib.AlgebraicGeometry.isLatticeMinkowskiIndecomposable_standardUnitTriangleVertices`:
  lattice Minkowski-indecomposability of $\Delta_2$ over $\mathbb{Z}^2$.
- `PaperLib.AlgebraicGeometry.ratLatticePolytope_segmentZeroTwo_eq_add`,
  `PaperLib.AlgebraicGeometry.hasNontrivialLatticeMinkowskiDecomp_segmentZeroTwo`,
  `PaperLib.AlgebraicGeometry.ratLatticePolytope_unitSquare_eq_add`,
  `PaperLib.AlgebraicGeometry.hasNontrivialLatticeMinkowskiDecomp_unitSquareVertices`: nontrivial
  lattice Minkowski decompositions of $[0, 2]$ and $\square_2$.
- `PaperLib.AlgebraicGeometry.card_latticePoints_eq_of_vadd_eq`: invariance of lattice-point
  cardinality under lattice translation.
- `PaperLib.AlgebraicGeometry.delPezzoHexagonPolytope_eq_two_triangles`,
  `PaperLib.AlgebraicGeometry.delPezzoHexagonPolytope_eq_segment_add_parallelogram`,
  `PaperLib.AlgebraicGeometry.hasNontrivialLatticeMinkowskiDecomp_delPezzoHexagonVertices`,
  `PaperLib.AlgebraicGeometry.intToRatVec_mem_hexTriPos_iff`,
  `PaperLib.AlgebraicGeometry.intToRatVec_mem_hexTriNeg_iff`,
  `PaperLib.AlgebraicGeometry.intToRatVec_mem_unitHorizSeg_iff`,
  `PaperLib.AlgebraicGeometry.intToRatVec_mem_hexParallelogram_iff`,
  `PaperLib.AlgebraicGeometry.delPezzoHexagon_minkowski_summands_not_lattice_translate`: the two
  Altmann Minkowski decompositions of $P_{\mathrm{hex}}$ and their lattice-translate
  inequivalence.

## References

* K. Altmann, *The versal deformation of an isolated toric Gorenstein singularity*, Inventiones
  Mathematicae **128** (1997), 443--479.
* V. V. Batyrev, *Dual polyhedra and mirror symmetry for Calabi-Yau hypersurfaces in toric
  varieties*, Journal of Algebraic Geometry **3** (1994), 493--535.
* [R. Schneider, *Convex Bodies: The Brunn-Minkowski Theory*][schneider2014] (2014), Cambridge
  University Press, Cambridge, Ch. 3, doi:10.1017/cbo9781139003858, ISBN 978-1-107-60101-7, Zbl
  1287.52001.
-/

public section

open Set AlgebraicGeometry
open scoped Pointwise

namespace PaperLib.AlgebraicGeometry

section LatticeHelpers

private lemma coord_le_of_mem_ratLatticePolytope {d : ℕ} {A : Finset (Fin d → ℤ)}
    {i : Fin d} {c : ℤ} (hc : ∀ a ∈ A, c ≤ a i) {q : Fin d → ℚ}
    (hq : q ∈ ratLatticePolytope A) : (c : ℚ) ≤ q i :=
  convexHull_min
    (by rintro _ ⟨a, ha, rfl⟩; change (c : ℚ) ≤ (a i : ℚ); exact_mod_cast hc a ha)
    (convex_halfSpace_ge (LinearMap.proj i).isLinear (c : ℚ)) hq

private lemma subsingleton_ratLatticePolytope_of_forall_eq {d : ℕ} {B : Finset (Fin d → ℤ)}
    (c : Fin d → ℤ) (hB : B.Nonempty) (hc : ∀ v ∈ B, v = c) :
    (ratLatticePolytope B).Subsingleton := by
  obtain ⟨b₀, hb₀⟩ := hB
  have hBeq : B = {c} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hc b₀ hb₀ ▸ hb₀, hc⟩
  rw [hBeq, ratLatticePolytope_singleton]
  exact subsingleton_singleton

private lemma ratLatticePolytope_insert_zero_eq {d : ℕ} {A : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℚ) ∈ ratLatticePolytope A) :
    ratLatticePolytope (insert 0 A) = ratLatticePolytope A := by
  rw [ratLatticePolytope_def, Finset.coe_insert, image_insert_eq, map_zero]
  refine Subset.antisymm (convexHull_min (insert_subset h0 (subset_convexHull ℚ _)) ?_)
    (convexHull_mono (subset_insert _ _))
  exact convex_convexHull ℚ _

/-- Lattice translation `ι v +ᵥ Q` preserves the cardinality of the set of lattice points
contained in a subset `Q ⊆ V`. -/
theorem card_latticePoints_eq_of_vadd_eq {L V : Type*} [AddCommGroup L] [AddCommGroup V]
    {ι : L →+ V} {Q R : Set V} {A B : Finset L}
    (hA : ∀ m : L, ι m ∈ Q ↔ m ∈ A) (hB : ∀ m : L, ι m ∈ R ↔ m ∈ B)
    {v : L} (htrans : R = ι v +ᵥ Q) : B.card = A.card := by
  have hBeq : B = A.map ⟨fun m ↦ v + m, add_right_injective v⟩ := by
    ext m
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    rw [← hB m, htrans, mem_vadd_set]
    refine ⟨fun ⟨q, hq, hqm⟩ ↦ ?_, fun ⟨a, ha, ha_eq⟩ ↦ ?_⟩
    · have hm_sub : ι (m - v) = q := by
        rw [map_sub, ← hqm, vadd_eq_add, add_sub_cancel_left]
      exact ⟨m - v, (hA (m - v)).mp (hm_sub.symm ▸ hq), add_sub_cancel v m⟩
    · subst ha_eq
      exact ⟨ι a, (hA a).mpr ha, (map_add ι v a).symm⟩
  rw [hBeq, Finset.card_map]

end LatticeHelpers

section UnitTriangle

/-- Vertex set $\{(0, 0), (1, 0), (0, 1)\} \subseteq \mathbb{Z}^2$ of $\Delta_2$. -/
abbrev standardUnitTriangleVertices : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1]}

/-- Standard unit triangle $\Delta_2 \subseteq \mathbb{Q}^2$. -/
@[expose] def standardUnitTriangle : Set (Fin 2 → ℚ) :=
  ratLatticePolytope standardUnitTriangleVertices

/-- Convexity of the standard unit triangle $\Delta_2 \subseteq \mathbb{Q}^2$. -/
theorem convex_standardUnitTriangle : Convex ℚ standardUnitTriangle :=
  convex_ratLatticePolytope standardUnitTriangleVertices

/-- Halfspace characterization of the standard unit triangle $\Delta_2 \subseteq \mathbb{Q}^2$. -/
theorem mem_standardUnitTriangle_iff {y : Fin 2 → ℚ} :
    y ∈ standardUnitTriangle ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1 := by
  refine ⟨fun hy ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, hs⟩ ↦ ?_⟩
  · have h := rat_affine_le_of_mem (-1) 0 0 (by decide) hy
    push_cast at h
    linarith
  · have h := rat_affine_le_of_mem 0 (-1) 0 (by decide) hy
    push_cast at h
    linarith
  · have h := rat_affine_le_of_mem 1 1 1 (by decide) hy
    push_cast at h
    linarith
  · let w : Fin 3 → ℚ := ![1 - y 0 - y 1, y 0, y 1]
    let pts : Fin 3 → Fin 2 → ℤ := ![![0, 0], ![1, 0], ![0, 1]]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> simp [w] <;> linarith
    have hw1 : ∑ i : Fin 3, w i = 1 := by simp [Fin.sum_univ_three, w]; ring
    have hpts : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        intToRatVec 2 (pts i) ∈ standardUnitTriangle := fun i _ ↦ by
      fin_cases i <;> exact intToRatVec_mem_ratLatticePolytope (by decide)
    have hcomb := (convex_standardUnitTriangle).sum_mem hw0 hw1 hpts
    rwa [show ∑ i : Fin 3, w i • intToRatVec 2 (pts i) = y by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three, w, pts]] at hcomb

/-- The origin $0 \in \mathbb{Q}^2$ belongs to the standard unit triangle $\Delta_2$. -/
@[simp] theorem zero_mem_standardUnitTriangle :
    (0 : Fin 2 → ℚ) ∈ standardUnitTriangle :=
  mem_standardUnitTriangle_iff.mpr ⟨le_rfl, le_rfl, by norm_num⟩

/-- Lattice points of the standard unit triangle $\Delta_2 \subseteq \mathbb{Q}^2$. -/
theorem intToRatVec_mem_standardUnitTriangle_iff {m : Fin 2 → ℤ} :
    intToRatVec 2 m ∈ standardUnitTriangle ↔ m ∈ standardUnitTriangleVertices :=
  ⟨fun hm ↦ (by
      decide : ∀ x ∈ intBox2 0 1, 1 * x 0 + 1 * x 1 ≤ 1 → x ∈ standardUnitTriangleVertices) m
    (mem_intBox2_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm),
    intToRatVec_mem_ratLatticePolytope⟩

/-- The origin $0 \in \mathbb{Q}^2$ does not lie in the radial interior of $\Delta_2$. -/
theorem not_hasZeroInRadialInterior_standardUnitTriangle :
    ¬ HasZeroInRadialInterior ℚ standardUnitTriangle := by
  intro hrad
  obtain ⟨ε, hε_pos, hmem⟩ := hrad ![-1, 0]
  have h0 := (mem_standardUnitTriangle_iff.mp hmem).1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_neg, mul_one] at h0
  linarith

/-- The standard unit triangle $\Delta_2 \subseteq \mathbb{Q}^2$ is not a reflexive rational
lattice polytope. -/
theorem not_isReflexiveRatPolytope_standardUnitTriangle :
    ¬ IsReflexiveRatPolytope standardUnitTriangle :=
  fun hrefl ↦ not_hasZeroInRadialInterior_standardUnitTriangle hrefl.2.1

/-- **Lattice Minkowski-Indecomposability of $\Delta_2$**: in any decomposition
$\Delta_2 = \mathrm{conv}_{\mathbb{Q}}(\iota_2(A_0)) + \mathrm{conv}_{\mathbb{Q}}(\iota_2(A_1))$
with nonempty finite $A_0, A_1 \subseteq \mathbb{Z}^2$, at least one summand is a singleton. -/
theorem subsingleton_or_of_standardUnitTriangle_eq_add {A₀ A₁ : Finset (Fin 2 → ℤ)}
    (hA₀ : A₀.Nonempty) (hA₁ : A₁.Nonempty)
    (hsum : standardUnitTriangle = ratLatticePolytope A₀ + ratLatticePolytope A₁) :
    (ratLatticePolytope A₀).Subsingleton ∨ (ratLatticePolytope A₁).Subsingleton := by
  -- Step 1: Every pair `(a, b) ∈ A₀ × A₁` sums into `Δ₂`, bounding `a + b`.
  have hmem_add : ∀ a ∈ A₀, ∀ b ∈ A₁,
      0 ≤ a 0 + b 0 ∧ 0 ≤ a 1 + b 1 ∧ (a 0 + a 1) + (b 0 + b 1) ≤ 1 := by
    intro a ha b hb
    have hq : intToRatVec 2 (a + b) ∈ standardUnitTriangle := by
      rw [map_add, hsum]
      exact add_mem_add (intToRatVec_mem_ratLatticePolytope ha)
        (intToRatVec_mem_ratLatticePolytope hb)
    obtain ⟨h0, h1, hs⟩ := mem_standardUnitTriangle_iff.mp hq
    simp only [intToRatVec_apply, Pi.add_apply, Int.cast_add] at h0 h1 hs
    have h0' : (0 : ℤ) ≤ a 0 + b 0 := by exact_mod_cast h0
    have h1' : (0 : ℤ) ≤ a 1 + b 1 := by exact_mod_cast h1
    have hs' : a 0 + b 0 + (a 1 + b 1) ≤ 1 := by
      exact_mod_cast (by push_cast; exact hs : ((a 0 + b 0 + (a 1 + b 1) : ℤ) : ℚ) ≤ 1)
    exact ⟨h0', h1', by omega⟩
  -- Step 2: Minimize coordinates on `A₀` and `A₁`; decomposing `0 ∈ Δ₂` forces exact pairing.
  obtain ⟨u₀, hu₀, hmin₀0⟩ := A₀.exists_min_image (fun v ↦ v 0) hA₀
  obtain ⟨v₀, hv₀, hmin₀1⟩ := A₀.exists_min_image (fun v ↦ v 1) hA₀
  obtain ⟨u₁, hu₁, hmin₁0⟩ := A₁.exists_min_image (fun v ↦ v 0) hA₁
  obtain ⟨v₁, hv₁, hmin₁1⟩ := A₁.exists_min_image (fun v ↦ v 1) hA₁
  obtain ⟨q₀, hq₀, q₁, hq₁, hqsum⟩ := hsum ▸ zero_mem_standardUnitTriangle
  have hcoord_le (i : Fin 2) (c₀ c₁ : ℤ)
      (hc₀ : ∀ a ∈ A₀, c₀ ≤ a i) (hc₁ : ∀ b ∈ A₁, c₁ ≤ b i) : c₀ + c₁ ≤ 0 := by
    have hl₀ := coord_le_of_mem_ratLatticePolytope hc₀ hq₀
    have hl₁ := coord_le_of_mem_ratLatticePolytope hc₁ hq₁
    have hsumi : q₀ i + q₁ i = 0 := congrArg (fun f ↦ f i) hqsum
    exact_mod_cast (by push_cast; linarith : ((c₀ + c₁ : ℤ) : ℚ) ≤ 0)
  have hm0_eq : u₀ 0 + u₁ 0 = 0 :=
    le_antisymm (hcoord_le 0 (u₀ 0) (u₁ 0) hmin₀0 hmin₁0) (hmem_add u₀ hu₀ u₁ hu₁).1
  have hm1_eq : v₀ 1 + v₁ 1 = 0 :=
    le_antisymm (hcoord_le 1 (v₀ 1) (v₁ 1) hmin₀1 hmin₁1) (hmem_add v₀ hv₀ v₁ hv₁).2.1
  -- Step 3: Shift by the coordinate minima; nonnegative sums bounded by `1` collapse one summand.
  have hshift : ∀ a ∈ A₀, ∀ b ∈ A₁,
      ((a 0 - u₀ 0) + (a 1 - v₀ 1)) + ((b 0 - u₁ 0) + (b 1 - v₁ 1)) ≤ 1 := fun a ha b hb ↦ by
    have h := (hmem_add a ha b hb).2.2
    omega
  by_cases hA₀_all : ∀ a ∈ A₀, (a 0 - u₀ 0) + (a 1 - v₀ 1) = 0
  · refine Or.inl (subsingleton_ratLatticePolytope_of_forall_eq ![u₀ 0, v₀ 1] hA₀ fun a ha ↦ ?_)
    have h0 := hmin₀0 a ha
    have h1 := hmin₀1 a ha
    have hz := hA₀_all a ha
    ext i; fin_cases i <;> simp <;> omega
  · push Not at hA₀_all
    obtain ⟨a₀, ha₀, hne⟩ := hA₀_all
    have ha₀_pos : 1 ≤ (a₀ 0 - u₀ 0) + (a₀ 1 - v₀ 1) := by
      have h0 := hmin₀0 a₀ ha₀
      have h1 := hmin₀1 a₀ ha₀
      omega
    refine Or.inr (subsingleton_ratLatticePolytope_of_forall_eq ![u₁ 0, v₁ 1] hA₁ fun b hb ↦ ?_)
    have h0 := hmin₁0 b hb
    have h1 := hmin₁1 b hb
    have hle := hshift a₀ ha₀ b hb
    ext i; fin_cases i <;> simp <;> omega

/-- The standard unit triangle $\Delta_2 \subseteq \mathbb{Q}^2$ is lattice
Minkowski-indecomposable over $\mathbb{Z}^2$. -/
theorem isLatticeMinkowskiIndecomposable_standardUnitTriangleVertices :
    IsLatticeMinkowskiIndecomposable (intToRatVec 2) standardUnitTriangleVertices := by
  rintro ⟨A₀, A₁, hA₀, hA₁, hns₀, hns₁, hsum⟩
  exact (subsingleton_or_of_standardUnitTriangle_eq_add hA₀ hA₁ hsum).elim hns₀ hns₁

end UnitTriangle

section DecomposablePolygons

/-- Vertex set $\{0, 2\} \subseteq \mathbb{Z}^1$ of $[0, 2] \subseteq \mathbb{Q}^1$. -/
abbrev segmentZeroTwoVertices : Finset (Fin 1 → ℤ) := {![0], ![2]}

/-- Vertex set $\{0, 1\} \subseteq \mathbb{Z}^1$ of $[0, 1] \subseteq \mathbb{Q}^1$. -/
abbrev segmentZeroOneVertices : Finset (Fin 1 → ℤ) := {![0], ![1]}

/-- Identity $[0, 2] = [0, 1] + [0, 1]$ in $\mathbb{Q}^1$. -/
theorem ratLatticePolytope_segmentZeroTwo_eq_add :
    ratLatticePolytope segmentZeroTwoVertices =
      ratLatticePolytope segmentZeroOneVertices + ratLatticePolytope segmentZeroOneVertices := by
  rw [← ratLatticePolytope_add,
    (by decide : segmentZeroOneVertices + segmentZeroOneVertices = {![0], ![1], ![2]})]
  refine Subset.antisymm (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (by decide)))) ?_
  refine convexHull_min ?_ (convex_ratLatticePolytope segmentZeroTwoVertices)
  rintro _ ⟨v, hv, rfl⟩
  rcases (by simpa using hv : v = ![0] ∨ v = ![1] ∨ v = ![2]) with rfl | rfl | rfl
  · exact intToRatVec_mem_ratLatticePolytope (by decide)
  · have hmid := (convex_ratLatticePolytope segmentZeroTwoVertices)
      (intToRatVec_mem_ratLatticePolytope (m := ![0]) (by decide))
      (intToRatVec_mem_ratLatticePolytope (m := ![2]) (by decide))
      (a := (1 / 2 : ℚ)) (b := (1 / 2 : ℚ)) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (1 / 2 : ℚ) • intToRatVec 1 ![0] + (1 / 2 : ℚ) • intToRatVec 1 ![2] =
      intToRatVec 1 ![1] by ext i; fin_cases i; simp] at hmid
  · exact intToRatVec_mem_ratLatticePolytope (by decide)

/-- The segment $[0, 2] \subseteq \mathbb{Q}^1$ admits the nontrivial Minkowski decomposition
$[0, 1] + [0, 1]$. -/
theorem hasNontrivialLatticeMinkowskiDecomp_segmentZeroTwo :
    HasNontrivialLatticeMinkowskiDecomp (intToRatVec 1) segmentZeroTwoVertices := by
  rw [hasNontrivialLatticeMinkowskiDecomp_iff_card (intToRatVec_injective 1)]
  exact ⟨segmentZeroOneVertices, segmentZeroOneVertices, by decide, by decide,
    ratLatticePolytope_segmentZeroTwo_eq_add⟩

/-- Vertex set $\{(0, 0), (1, 0), (0, 1), (1, 1)\} \subseteq \mathbb{Z}^2$ of $\square_2$. -/
abbrev unitSquareVertices : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}

/-- Horizontal unit segment vertices $\{(0, 0), (1, 0)\} \subseteq \mathbb{Z}^2$. -/
abbrev unitHorizSegVertices : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0]}

/-- Vertical unit segment vertices $\{(0, 0), (0, 1)\} \subseteq \mathbb{Z}^2$. -/
abbrev unitVertSegVertices : Finset (Fin 2 → ℤ) := {![0, 0], ![0, 1]}

/-- Identity $\square_2 = \mathrm{conv}_{\mathbb{Q}}\{(0, 0), (1, 0)\} +
\mathrm{conv}_{\mathbb{Q}}\{(0, 0), (0, 1)\}$ in $\mathbb{Q}^2$. -/
theorem ratLatticePolytope_unitSquare_eq_add :
    ratLatticePolytope unitSquareVertices =
      ratLatticePolytope unitHorizSegVertices + ratLatticePolytope unitVertSegVertices := by
  rw [← ratLatticePolytope_add,
    (by decide : unitHorizSegVertices + unitVertSegVertices = unitSquareVertices)]

/-- The unit square $\square_2 \subseteq \mathbb{Q}^2$ admits a nontrivial lattice Minkowski
decomposition. -/
theorem hasNontrivialLatticeMinkowskiDecomp_unitSquareVertices :
    HasNontrivialLatticeMinkowskiDecomp (intToRatVec 2) unitSquareVertices := by
  rw [hasNontrivialLatticeMinkowskiDecomp_iff_card (intToRatVec_injective 2)]
  exact ⟨unitHorizSegVertices, unitVertSegVertices, by decide, by decide,
    ratLatticePolytope_unitSquare_eq_add⟩

end DecomposablePolygons

section DelPezzoHexagon

/-- Positive triangle summand $\{(0, 0), (1, 0), (1, 1)\} \subseteq \mathbb{Z}^2$. -/
abbrev hexTriPosVertices : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![1, 1]}

/-- Negative triangle summand $\{(0, 0), (-1, 0), (-1, -1)\} \subseteq \mathbb{Z}^2$. -/
abbrev hexTriNegVertices : Finset (Fin 2 → ℤ) := {![0, 0], ![-1, 0], ![-1, -1]}

/-- Parallelogram summand $\{(0, 0), (0, 1), (-1, -1), (-1, 0)\} \subseteq \mathbb{Z}^2$. -/
abbrev hexParallelogramVertices : Finset (Fin 2 → ℤ) := {![0, 0], ![0, 1], ![-1, -1], ![-1, 0]}

private lemma ratLatticePolytope_insert_zero_delPezzoHexagon :
    ratLatticePolytope (insert ![0, 0] delPezzoHexagonVertices) = delPezzoHexagonPolytope := by
  rw [delPezzoHexagonPolytope_def]
  exact (show (![0, 0] : Fin 2 → ℤ) = 0 by ext i; fin_cases i <;> rfl) ▸
    ratLatticePolytope_insert_zero_eq
      (delPezzoHexagonPolytope_def ▸ isReflexiveRatPolytope_delPezzoHexagonPolytope.zero_mem)

/-- **First Altmann Minkowski Decomposition of $P_{\mathrm{hex}}$ (Two Triangles)**. -/
theorem delPezzoHexagonPolytope_eq_two_triangles :
    delPezzoHexagonPolytope =
      ratLatticePolytope hexTriPosVertices + ratLatticePolytope hexTriNegVertices := by
  rw [← ratLatticePolytope_add,
    (by decide : hexTriPosVertices + hexTriNegVertices = insert ![0, 0] delPezzoHexagonVertices),
    ratLatticePolytope_insert_zero_delPezzoHexagon]

/-- **Second Altmann Minkowski Decomposition of $P_{\mathrm{hex}}$ (Segment + Parallelogram)**. -/
theorem delPezzoHexagonPolytope_eq_segment_add_parallelogram :
    delPezzoHexagonPolytope =
      ratLatticePolytope unitHorizSegVertices + ratLatticePolytope hexParallelogramVertices := by
  rw [← ratLatticePolytope_add,
    (by decide :
      unitHorizSegVertices + hexParallelogramVertices = insert ![0, 0] delPezzoHexagonVertices),
    ratLatticePolytope_insert_zero_delPezzoHexagon]

/-- The degree-$6$ del Pezzo hexagon $P_{\mathrm{hex}}$ admits a nontrivial lattice Minkowski
decomposition. -/
theorem hasNontrivialLatticeMinkowskiDecomp_delPezzoHexagonVertices :
    HasNontrivialLatticeMinkowskiDecomp (intToRatVec 2) delPezzoHexagonVertices := by
  rw [hasNontrivialLatticeMinkowskiDecomp_iff_card (intToRatVec_injective 2)]
  exact ⟨hexTriPosVertices, hexTriNegVertices, by decide, by decide,
    delPezzoHexagonPolytope_eq_two_triangles⟩

/-- Lattice points of the positive triangle summand of $P_{\mathrm{hex}}$. -/
theorem intToRatVec_mem_hexTriPos_iff {m : Fin 2 → ℤ} :
    intToRatVec 2 m ∈ ratLatticePolytope hexTriPosVertices ↔ m ∈ hexTriPosVertices :=
  ⟨fun hm ↦ (by decide : ∀ x ∈ intBox2 0 1, -1 * x 0 + 1 * x 1 ≤ 0 → x ∈ hexTriPosVertices) m
    (mem_intBox2_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm),
    intToRatVec_mem_ratLatticePolytope⟩

/-- Lattice points of the negative triangle summand of $P_{\mathrm{hex}}$. -/
theorem intToRatVec_mem_hexTriNeg_iff {m : Fin 2 → ℤ} :
    intToRatVec 2 m ∈ ratLatticePolytope hexTriNegVertices ↔ m ∈ hexTriNegVertices :=
  ⟨fun hm ↦ (by decide : ∀ x ∈ intBox2 (-1) 0, 1 * x 0 + -1 * x 1 ≤ 0 → x ∈ hexTriNegVertices) m
    (mem_intBox2_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm),
    intToRatVec_mem_ratLatticePolytope⟩

/-- Lattice points of the horizontal unit segment summand. -/
theorem intToRatVec_mem_unitHorizSeg_iff {m : Fin 2 → ℤ} :
    intToRatVec 2 m ∈ ratLatticePolytope unitHorizSegVertices ↔ m ∈ unitHorizSegVertices :=
  ⟨fun hm ↦ (by decide : ∀ x ∈ intBox2 0 1, 0 * x 0 + 1 * x 1 ≤ 0 → x ∈ unitHorizSegVertices) m
    (mem_intBox2_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm),
    intToRatVec_mem_ratLatticePolytope⟩

/-- Lattice points of the parallelogram summand of $P_{\mathrm{hex}}$. -/
theorem intToRatVec_mem_hexParallelogram_iff {m : Fin 2 → ℤ} :
    intToRatVec 2 m ∈ ratLatticePolytope hexParallelogramVertices ↔ m ∈ hexParallelogramVertices :=
  ⟨fun hm ↦ (by decide : ∀ x ∈ intBox2 (-1) 1, 1 * x 0 + 0 * x 1 ≤ 0 →
      1 * x 0 + -1 * x 1 ≤ 0 → -1 * x 0 + 1 * x 1 ≤ 1 → x ∈ hexParallelogramVertices) m
    (mem_intBox2_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm)
    (int_affine_le_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm),
    intToRatVec_mem_ratLatticePolytope⟩

/-- **Inequivalence of the Two Altmann Decompositions of $P_{\mathrm{hex}}$**: neither summand of
the segment-parallelogram decomposition is a $\mathbb{Z}^2$-lattice translate of either summand of
the two-triangle decomposition. -/
theorem delPezzoHexagon_minkowski_summands_not_lattice_translate (v : Fin 2 → ℤ) :
    ratLatticePolytope unitHorizSegVertices ≠
        intToRatVec 2 v +ᵥ ratLatticePolytope hexTriPosVertices ∧
      ratLatticePolytope unitHorizSegVertices ≠
        intToRatVec 2 v +ᵥ ratLatticePolytope hexTriNegVertices ∧
      ratLatticePolytope hexParallelogramVertices ≠
        intToRatVec 2 v +ᵥ ratLatticePolytope hexTriPosVertices ∧
      ratLatticePolytope hexParallelogramVertices ≠
        intToRatVec 2 v +ᵥ ratLatticePolytope hexTriNegVertices :=
  ⟨fun h ↦ absurd (card_latticePoints_eq_of_vadd_eq (fun _ ↦ intToRatVec_mem_hexTriPos_iff)
      (fun _ ↦ intToRatVec_mem_unitHorizSeg_iff) h) (by decide),
    fun h ↦ absurd (card_latticePoints_eq_of_vadd_eq (fun _ ↦ intToRatVec_mem_hexTriNeg_iff)
      (fun _ ↦ intToRatVec_mem_unitHorizSeg_iff) h) (by decide),
    fun h ↦ absurd (card_latticePoints_eq_of_vadd_eq (fun _ ↦ intToRatVec_mem_hexTriPos_iff)
      (fun _ ↦ intToRatVec_mem_hexParallelogram_iff) h) (by decide),
    fun h ↦ absurd (card_latticePoints_eq_of_vadd_eq (fun _ ↦ intToRatVec_mem_hexTriNeg_iff)
      (fun _ ↦ intToRatVec_mem_hexParallelogram_iff) h) (by decide)⟩

end DelPezzoHexagon

-- Non-vacuity and sharpness examples on `ℚ²` and `ℤ² ↪ ℚ²`.
example :
    (∃ P : Set (Fin 2 → ℚ), HasZeroInRadialInterior ℚ P) ∧
      (∃ Q : Set (Fin 2 → ℚ), ¬ HasZeroInRadialInterior ℚ Q) :=
  ⟨⟨p2FanoPolytope, isReflexiveRatPolytope_p2FanoPolytope.2.1⟩,
    ⟨standardUnitTriangle, not_hasZeroInRadialInterior_standardUnitTriangle⟩⟩

example :
    (∃ P : Set (Fin 2 → ℚ), IsReflexiveRatPolytope P) ∧
      (∃ Q : Set (Fin 2 → ℚ), ¬ IsReflexiveRatPolytope Q) :=
  ⟨⟨p2FanoPolytope, isReflexiveRatPolytope_p2FanoPolytope⟩,
    ⟨scaledDiamondPolytope, not_isReflexiveRatPolytope_scaledDiamondPolytope⟩⟩

example :
    (∃ A : Finset (Fin 2 → ℤ), HasNontrivialLatticeMinkowskiDecomp (intToRatVec 2) A) ∧
      (∃ B : Finset (Fin 2 → ℤ), IsLatticeMinkowskiIndecomposable (intToRatVec 2) B) :=
  ⟨⟨unitSquareVertices, hasNontrivialLatticeMinkowskiDecomp_unitSquareVertices⟩,
    ⟨standardUnitTriangleVertices,
      isLatticeMinkowskiIndecomposable_standardUnitTriangleVertices⟩⟩

end PaperLib.AlgebraicGeometry
