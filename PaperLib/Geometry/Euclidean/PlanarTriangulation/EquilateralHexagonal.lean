module

public import PaperLib.Geometry.Euclidean.PlanarTriangulation.Basic
public import PaperLib.Geometry.Euclidean.PlanarTriangulation.Grid
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.Convex.Combination

/-!
# The Standard Equilateral Hexagonal Planar Triangulation

Constructs `PaperLib.EuclideanGeometry.equilateralHexagonalPlanarTriangulation` by applying the
invertible shear equivalence `PaperLib.EuclideanGeometry.hexShearEquiv` to
`squareGridTriangulation`, and proves its vertex lattice characterization, uniform vertex degree
`6`, unit edge length `1`, and interior angles `π / 3`. All results are proved under standard Lean
axioms.

## Main declarations

* `PaperLib.EuclideanGeometry.hexShearEquiv`, `hexShearEquiv_def`, `hexShearEquiv_apply_zero`,
  `hexShearEquiv_apply_one`, `hexShearEquiv_symm_apply_zero`, `hexShearEquiv_symm_apply_one`:
  invertible shear equivalence sending `(1, 0)`, `(0, 1)`, `(1, 1)` to unit vectors at `π / 3`.
* `PaperLib.EuclideanGeometry.equilateralHexagonalPlanarTriangulation`,
  `PaperLib.EuclideanGeometry.equilateralHexagonalPlanarTriangulation_faces`: standard equilateral
  hexagonal triangulation of `ℝ²`.
* `PaperLib.EuclideanGeometry.vertices_equilateralHexagonalPlanarTriangulation`: vertex
  characterization as `hexShearEquiv (ℤ²)`.
* `PaperLib.EuclideanGeometry.equilateralHexagonalPlanarTriangulation_degree`,
  `PaperLib.EuclideanGeometry.equilateralHexagonalPlanarTriangulation_edgeLength`,
  `PaperLib.EuclideanGeometry.equilateralHexagonalPlanarTriangulation_interiorAngle`: uniform
  degree `6`, edge length `1`, and interior angles `π / 3`.
-/

public section

namespace PaperLib.EuclideanGeometry

open scoped Real InnerProductSpace _root_.EuclideanGeometry

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private abbrev mkE2 (x y : ℝ) : E₂ := WithLp.toLp 2 ![x, y]

private lemma e2_ext {x y : E₂} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma e2_norm_sq (u : E₂) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

private noncomputable def hexShearLinearEquiv : E₂ ≃ₗ[ℝ] E₂ where
  toFun v := mkE2 (v 0 - v 1 / 2) ((√3 / 2) * v 1)
  invFun w := mkE2 (w 0 + w 1 / √3) ((2 / √3) * w 1)
  map_add' _ _ := by apply e2_ext <;> simp <;> ring
  map_smul' _ _ := by apply e2_ext <;> simp <;> ring
  left_inv _ := by
    have h3 : (√3 : ℝ) ≠ 0 := by positivity
    apply e2_ext <;> [ (simp; field_simp [h3]; ring); (simp; field_simp [h3]) ]
  right_inv _ := by
    have h3 : (√3 : ℝ) ≠ 0 := by positivity
    apply e2_ext <;> [ (simp; field_simp [h3]; ring); (simp; field_simp [h3]) ]

/-- Continuous linear equivalence sending `(x, y) ↦ (x - y / 2, (√3 / 2) * y)` on `ℝ²`,
shearing the integer square grid into the unit equilateral triangular lattice. -/
noncomputable def hexShearEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  hexShearLinearEquiv.toContinuousLinearEquiv

/-- Explicit coordinate formula for `hexShearEquiv`. -/
theorem hexShearEquiv_def (v : EuclideanSpace ℝ (Fin 2)) :
    hexShearEquiv v = WithLp.toLp 2 ![v 0 - v 1 / 2, (√3 / 2) * v 1] := by
  change hexShearLinearEquiv v = _; rfl

@[simp] theorem hexShearEquiv_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    hexShearEquiv v 0 = v 0 - v 1 / 2 := by change (hexShearLinearEquiv v) 0 = _; rfl

@[simp] theorem hexShearEquiv_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    hexShearEquiv v 1 = (√3 / 2) * v 1 := by change (hexShearLinearEquiv v) 1 = _; rfl

@[simp] theorem hexShearEquiv_symm_apply_zero (w : EuclideanSpace ℝ (Fin 2)) :
    hexShearEquiv.symm w 0 = w 0 + w 1 / √3 := by change (hexShearLinearEquiv.symm w) 0 = _; rfl

@[simp] theorem hexShearEquiv_symm_apply_one (w : EuclideanSpace ℝ (Fin 2)) :
    hexShearEquiv.symm w 1 = (2 / √3) * w 1 := by change (hexShearLinearEquiv.symm w) 1 = _; rfl

private lemma hexShearEquiv_isLinearMap : IsLinearMap ℝ (hexShearEquiv : E₂ → E₂) :=
  ⟨fun x y ↦ hexShearEquiv.map_add x y, fun c x ↦ hexShearEquiv.map_smul c x⟩

/-- The standard equilateral hexagonal planar triangulation of `ℝ²`, obtained as the image of
`squareGridTriangulation` under `hexShearEquiv`. -/
noncomputable def equilateralHexagonalPlanarTriangulation : PlanarTriangulation where
  faces := (fun t : Finset E₂ ↦ t.image hexShearEquiv) '' squareGridTriangulation.faces
  card_eq_three := by
    classical
    rintro _ ⟨t, ht, rfl⟩
    rw [Finset.card_image_of_injective t hexShearEquiv.injective]
    exact squareGridTriangulation.card_eq_three t ht
  affineIndependent := by
    classical
    rintro _ ⟨t, ht, rfl⟩
    let e : t ≃ (t.image hexShearEquiv : Finset E₂) :=
      { toFun v := ⟨hexShearEquiv v.1, Finset.mem_image_of_mem _ v.2⟩
        invFun w := ⟨hexShearEquiv.symm w.1, by
          obtain ⟨u, _, huw⟩ := Finset.mem_image.mp w.2
          rwa [← huw, hexShearEquiv.symm_apply_apply]⟩
        left_inv _ := Subtype.ext (hexShearEquiv.symm_apply_apply _)
        right_inv _ := Subtype.ext (hexShearEquiv.apply_symm_apply _) }
    have hcomp : (fun v : (t.image hexShearEquiv : Finset E₂) ↦ (v : E₂)) ∘ e =
        (hexShearEquiv.toLinearEquiv.toAffineEquiv : E₂ →ᵃ[ℝ] E₂) ∘
          (fun v : t ↦ (v : E₂)) := rfl
    rw [← affineIndependent_equiv e, hcomp]
    exact (squareGridTriangulation.affineIndependent t ht).map' _
      hexShearEquiv.toLinearEquiv.toAffineEquiv.injective
  iUnion_convexHull := by
    ext x; simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    have hx : hexShearEquiv.symm x ∈
        ⋃ t ∈ squareGridTriangulation.faces, convexHull ℝ (t : Set E₂) :=
      squareGridTriangulation.iUnion_convexHull.symm ▸ Set.mem_univ _
    simp only [Set.mem_iUnion, exists_prop] at hx; obtain ⟨t, ht, hxt⟩ := hx
    refine ⟨t.image hexShearEquiv, ⟨t, ht, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← hexShearEquiv_isLinearMap.image_convexHull]
    exact ⟨hexShearEquiv.symm x, hxt, hexShearEquiv.apply_symm_apply x⟩
  inter_convexHull := by
    classical
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    rw [← Finset.image_inter (s₁ := t₁) (s₂ := t₂) hexShearEquiv.injective]
    simp only [Finset.coe_image]
    rw [← hexShearEquiv_isLinearMap.image_convexHull,
      ← hexShearEquiv_isLinearMap.image_convexHull,
      ← Set.image_inter hexShearEquiv.injective,
      squareGridTriangulation.inter_convexHull t₁ ht₁ t₂ ht₂,
      hexShearEquiv_isLinearMap.image_convexHull]
  locallyFinite K hK := by
    classical
    obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : E₂)
    have hB : Bornology.IsBounded (hexShearEquiv.symm '' K) :=
      ((isCompact_closedBall (0 : E₂) R).image hexShearEquiv.symm.continuous).isBounded.subset
        (Set.image_mono hR)
    refine ((squareGridTriangulation.locallyFinite _ hB).image
      (fun t : Finset E₂ ↦ t.image hexShearEquiv)).subset ?_
    rintro _ ⟨⟨t, ht, rfl⟩, ⟨x, hxt, hxK⟩⟩
    rw [Finset.coe_image, ← hexShearEquiv_isLinearMap.image_convexHull] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    exact ⟨t, ⟨ht, ⟨hexShearEquiv.symm x, (hexShearEquiv.eq_symm_apply.mpr hyx) ▸ hy,
      x, hxK, rfl⟩⟩, rfl⟩

/-- Face set of `equilateralHexagonalPlanarTriangulation` as sheared faces of
`squareGridTriangulation`. -/
theorem equilateralHexagonalPlanarTriangulation_faces :
    equilateralHexagonalPlanarTriangulation.faces =
      (fun t : Finset (EuclideanSpace ℝ (Fin 2)) ↦ t.image hexShearEquiv) ''
        squareGridTriangulation.faces := by rfl

private noncomputable def eqvSquareVert :
    equilateralHexagonalPlanarTriangulation.vertices ≃ squareGridTriangulation.vertices where
  toFun p := ⟨hexShearEquiv.symm p, by
    obtain ⟨t, ⟨s, hs, rfl⟩, hpt⟩ := (PlanarTriangulation.mem_vertices_iff _ _).mp p.2
    obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hpt
    exact (PlanarTriangulation.mem_vertices_iff _ _).mpr
      ⟨s, hs, by simpa [← hu', hexShearEquiv.symm_apply_apply] using hu⟩⟩
  invFun q := ⟨hexShearEquiv q, by
    obtain ⟨s, hs, hqs⟩ := (PlanarTriangulation.mem_vertices_iff _ _).mp q.2
    exact (PlanarTriangulation.mem_vertices_iff _ _).mpr
      ⟨s.image hexShearEquiv, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ hqs⟩⟩
  left_inv _ := Subtype.ext (hexShearEquiv.apply_symm_apply _)
  right_inv _ := Subtype.ext (hexShearEquiv.symm_apply_apply _)

/-- Vertex characterization of `equilateralHexagonalPlanarTriangulation` as the sheared integer
lattice `hexShearEquiv (ℤ²)`. -/
theorem vertices_equilateralHexagonalPlanarTriangulation (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ equilateralHexagonalPlanarTriangulation.vertices ↔
      ∃ m n : ℤ, v = hexShearEquiv (WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]) := by
  have hv : v ∈ equilateralHexagonalPlanarTriangulation.vertices ↔
      hexShearEquiv.symm v ∈ squareGridTriangulation.vertices :=
    ⟨fun h ↦ (eqvSquareVert ⟨v, h⟩).2, fun h ↦ by
      simpa [eqvSquareVert] using (eqvSquareVert.symm ⟨hexShearEquiv.symm v, h⟩).2⟩
  rw [hv, vertices_squareGridTriangulation]
  exact ⟨fun ⟨m, n, hm⟩ ↦ ⟨m, n, by rw [← hm, hexShearEquiv.apply_symm_apply]⟩,
    fun ⟨m, n, hm⟩ ↦ ⟨m, n, by rw [hm, hexShearEquiv.symm_apply_apply]⟩⟩

private lemma mkE2_int_inj {m₁ n₁ m₂ n₂ : ℤ}
    (h : mkE2 (m₁ : ℝ) (n₁ : ℝ) = mkE2 (m₂ : ℝ) (n₂ : ℝ)) : m₁ = m₂ ∧ n₁ = n₂ :=
  ⟨Int.cast_injective (congrArg (fun v : E₂ ↦ v 0) h),
    Int.cast_injective (congrArg (fun v : E₂ ↦ v 1) h)⟩

private lemma squareGrid_adj_iff_steps {m₁ n₁ m₂ n₂ : ℤ}
    {p q : squareGridTriangulation.vertices}
    (hp : (p : E₂) = mkE2 (m₁ : ℝ) (n₁ : ℝ)) (hq : (q : E₂) = mkE2 (m₂ : ℝ) (n₂ : ℝ)) :
    squareGridTriangulation.oneSkeleton.Adj p q ↔
      (m₂ - m₁ = 1 ∧ n₂ - n₁ = 0) ∨ (m₂ - m₁ = -1 ∧ n₂ - n₁ = 0) ∨
      (m₂ - m₁ = 0 ∧ n₂ - n₁ = 1) ∨ (m₂ - m₁ = 0 ∧ n₂ - n₁ = -1) ∨
      (m₂ - m₁ = 1 ∧ n₂ - n₁ = 1) ∨ (m₂ - m₁ = -1 ∧ n₂ - n₁ = -1) := by
  classical
  rw [PlanarTriangulation.oneSkeleton_adj_iff, squareGridTriangulation_faces]
  refine ⟨?_, fun hstep ↦ ?_⟩
  · rintro ⟨hne, s, ⟨a, b, hs⟩, hps, hqs⟩
    have hne' : ¬ (m₁ = m₂ ∧ n₁ = n₂) := fun ⟨h1, h2⟩ ↦
      hne (Subtype.ext (hp.trans (by rw [h1, h2, ← hq])))
    rcases hs with hs | hs <;> (
      have hps' := (hs (p : E₂)).mp hps; have hqs' := (hs (q : E₂)).mp hqs
      rw [hp] at hps'; rw [hq] at hqs'
      rcases hps' with h1 | h1 | h1 <;> rcases hqs' with h2 | h2 | h2
      all_goals obtain ⟨rfl, rfl⟩ := mkE2_int_inj h1; obtain ⟨hm, hn⟩ := mkE2_int_inj h2; omega)
  · refine ⟨fun heq ↦ by
      have := mkE2_int_inj (hp.symm.trans ((congrArg Subtype.val heq).trans hq)); omega, ?_⟩
    have hlow (a b : ℤ) : ({mkE2 (a : ℝ) (b : ℝ), mkE2 ((a + 1 : ℤ) : ℝ) (b : ℝ),
        mkE2 ((a + 1 : ℤ) : ℝ) ((b + 1 : ℤ) : ℝ)} : Finset E₂) ∈
        squareGridTriangulation.faces := by
      rw [squareGridTriangulation_faces]
      exact ⟨a, b, Or.inl fun _ ↦ by simp [Finset.mem_insert, Finset.mem_singleton]⟩
    have hupp (a b : ℤ) : ({mkE2 (a : ℝ) (b : ℝ), mkE2 (a : ℝ) ((b + 1 : ℤ) : ℝ),
        mkE2 ((a + 1 : ℤ) : ℝ) ((b + 1 : ℤ) : ℝ)} : Finset E₂) ∈
        squareGridTriangulation.faces := by
      rw [squareGridTriangulation_faces]
      exact ⟨a, b, Or.inr fun _ ↦ by simp [Finset.mem_insert, Finset.mem_singleton]⟩
    rw [← squareGridTriangulation_faces]
    rcases hstep with ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩
    · exact ⟨_, hlow m₁ n₁, by simp [hp], by simp [hq, show m₂ = m₁ + 1 by omega,
        show n₂ = n₁ by omega]⟩
    · exact ⟨_, hlow m₂ n₂, by simp [hp, show m₁ = m₂ + 1 by omega,
        show n₁ = n₂ by omega], by simp [hq]⟩
    · exact ⟨_, hupp m₁ n₁, by simp [hp], by simp [hq, show m₂ = m₁ by omega,
        show n₂ = n₁ + 1 by omega]⟩
    · exact ⟨_, hupp m₂ n₂, by simp [hp, show m₁ = m₂ by omega,
        show n₁ = n₂ + 1 by omega], by simp [hq]⟩
    · exact ⟨_, hlow m₁ n₁, by simp [hp], by simp [hq, show m₂ = m₁ + 1 by omega,
        show n₂ = n₁ + 1 by omega]⟩
    · exact ⟨_, hlow m₂ n₂, by simp [hp, show m₁ = m₂ + 1 by omega,
        show n₁ = n₂ + 1 by omega], by simp [hq]⟩

private lemma equilateral_adj_iff (p q : equilateralHexagonalPlanarTriangulation.vertices) :
    equilateralHexagonalPlanarTriangulation.oneSkeleton.Adj p q ↔
      squareGridTriangulation.oneSkeleton.Adj (eqvSquareVert p) (eqvSquareVert q) := by
  classical
  rw [PlanarTriangulation.oneSkeleton_adj_iff, PlanarTriangulation.oneSkeleton_adj_iff]
  refine ⟨?_, fun ⟨hne, s, hs, hps, hqs⟩ ↦ ?_⟩
  · rintro ⟨hne, t, ⟨s, hs, rfl⟩, hpt, hqt⟩
    obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hpt
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp hqt
    exact ⟨fun heq ↦ hne (eqvSquareVert.injective heq), s, hs,
      by simpa [eqvSquareVert, ← hu', hexShearEquiv.symm_apply_apply] using hu,
      by simpa [eqvSquareVert, ← hv', hexShearEquiv.symm_apply_apply] using hv⟩
  · exact ⟨fun heq ↦ hne (congrArg eqvSquareVert heq), s.image hexShearEquiv, ⟨s, hs, rfl⟩,
      Finset.mem_image.mpr ⟨(eqvSquareVert p : E₂), hps, hexShearEquiv.apply_symm_apply _⟩,
      Finset.mem_image.mpr ⟨(eqvSquareVert q : E₂), hqs, hexShearEquiv.apply_symm_apply _⟩⟩

/-- Every vertex of `equilateralHexagonalPlanarTriangulation` has degree `6`. -/
theorem equilateralHexagonalPlanarTriangulation_degree
    (p : equilateralHexagonalPlanarTriangulation.vertices) :
    Nat.card (equilateralHexagonalPlanarTriangulation.oneSkeleton.neighborSet p) = 6 := by
  classical
  let p₀ := eqvSquareVert p
  obtain ⟨m, n, hp₀⟩ := (vertices_squareGridTriangulation p₀).mp p₀.2
  let delta : Fin 6 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
  let mkNbr (i : Fin 6) : squareGridTriangulation.oneSkeleton.neighborSet p₀ :=
    ⟨⟨mkE2 ((m + (delta i).1 : ℤ) : ℝ) ((n + (delta i).2 : ℤ) : ℝ),
        (vertices_squareGridTriangulation _).mpr ⟨m + (delta i).1, n + (delta i).2, rfl⟩⟩,
      (squareGrid_adj_iff_steps hp₀ rfl).mpr (by fin_cases i <;> simp [delta])⟩
  have hbij : Function.Bijective mkNbr := by
    refine ⟨fun i j hij ↦ ?_, fun q ↦ ?_⟩
    · have hv := mkE2_int_inj (congrArg (fun x ↦ (x.1 : E₂)) hij)
      fin_cases i <;> fin_cases j <;> simp [delta] at hv <;> omega
    · obtain ⟨a, b, hq⟩ := (vertices_squareGridTriangulation q.1).mp q.1.2
      have hidx : ∃ i : Fin 6, a = m + (delta i).1 ∧ b = n + (delta i).2 := by
        rcases (squareGrid_adj_iff_steps hp₀ hq).mp q.2 with
          ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          [exact ⟨0, by simp [delta]; omega, by simp [delta]; omega⟩;
           exact ⟨1, by simp [delta]; omega, by simp [delta]; omega⟩;
           exact ⟨2, by simp [delta]; omega, by simp [delta]; omega⟩;
           exact ⟨3, by simp [delta]; omega, by simp [delta]; omega⟩;
           exact ⟨4, by simp [delta]; omega, by simp [delta]; omega⟩;
           exact ⟨5, by simp [delta]; omega, by simp [delta]; omega⟩]
      obtain ⟨i, ha, hb⟩ := hidx
      exact ⟨i, Subtype.ext (Subtype.ext (by rw [hq]; simp [mkNbr, ha, hb]))⟩
  let e : equilateralHexagonalPlanarTriangulation.oneSkeleton.neighborSet p ≃
      squareGridTriangulation.oneSkeleton.neighborSet p₀ :=
    { toFun q := ⟨eqvSquareVert q.1, (equilateral_adj_iff p q.1).mp q.2⟩
      invFun q₀ := ⟨eqvSquareVert.symm q₀.1,
        (equilateral_adj_iff p _).mpr (by rw [Equiv.apply_symm_apply]; exact q₀.2)⟩
      left_inv _ := Subtype.ext (eqvSquareVert.symm_apply_apply _)
      right_inv _ := Subtype.ext (eqvSquareVert.apply_symm_apply _) }
  rw [Nat.card_congr e, ← Nat.card_congr (Equiv.ofBijective mkNbr hbij), Nat.card_fin]

/-- Every edge of `equilateralHexagonalPlanarTriangulation` has Euclidean length `1`. -/
theorem equilateralHexagonalPlanarTriangulation_edgeLength
    {p q : equilateralHexagonalPlanarTriangulation.vertices}
    (h : equilateralHexagonalPlanarTriangulation.oneSkeleton.Adj p q) :
    dist (p : EuclideanSpace ℝ (Fin 2)) q = 1 := by
  obtain ⟨m₁, n₁, hm₁⟩ :=
    (vertices_squareGridTriangulation (eqvSquareVert p)).mp (eqvSquareVert p).2
  obtain ⟨m₂, n₂, hm₂⟩ :=
    (vertices_squareGridTriangulation (eqvSquareVert q)).mp (eqvSquareVert q).2
  have hstep := (squareGrid_adj_iff_steps hm₁ hm₂).mp ((equilateral_adj_iff p q).mp h)
  have hsub : (q : E₂) - (p : E₂) =
      hexShearEquiv (mkE2 ((m₂ - m₁ : ℤ) : ℝ) ((n₂ - n₁ : ℤ) : ℝ)) := by
    have hp : (p : E₂) = hexShearEquiv (mkE2 (m₁ : ℝ) (n₁ : ℝ)) := by
      simpa [eqvSquareVert] using congrArg hexShearEquiv hm₁
    have hq : (q : E₂) = hexShearEquiv (mkE2 (m₂ : ℝ) (n₂ : ℝ)) := by
      simpa [eqvSquareVert] using congrArg hexShearEquiv hm₂
    rw [hq, hp, ← hexShearEquiv.map_sub]; congr 1; apply e2_ext <;> simp
  rw [dist_comm, dist_eq_norm, hsub, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, e2_norm_sq,
    hexShearEquiv_apply_zero, hexShearEquiv_apply_one]
  rcases hstep with ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ <;>
    simp [hm, hn, div_pow] <;> norm_num

/-- Every interior angle of every triangle of `equilateralHexagonalPlanarTriangulation`
equals `π / 3`. -/
theorem equilateralHexagonalPlanarTriangulation_interiorAngle
    {t : Finset (EuclideanSpace ℝ (Fin 2))}
    (ht : t ∈ equilateralHexagonalPlanarTriangulation.faces)
    {u v w : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ t) (hv : v ∈ t) (hw : w ∈ t)
    (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w) : ∠ u v w = π / 3 := by
  have hedge (a b : E₂) (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) : ‖a - b‖ = 1 := by
    rw [← dist_eq_norm]
    exact equilateralHexagonalPlanarTriangulation_edgeLength
      (p := ⟨a, (PlanarTriangulation.mem_vertices_iff _ _).mpr ⟨t, ht, ha⟩⟩)
      (q := ⟨b, (PlanarTriangulation.mem_vertices_iff _ _).mpr ⟨t, ht, hb⟩⟩)
      ((PlanarTriangulation.oneSkeleton_adj_iff _ _ _).mpr
        ⟨fun h ↦ hab (congrArg Subtype.val h), t, ht, ha, hb⟩)
  have duv := hedge u v hu hv huv; have dwv := hedge w v hw hv hwv
  have duw : ‖(u - v) - (w - v)‖ = 1 := by
    rw [show (u - v) - (w - v) = u - w by abel]; exact hedge u w hu hw huw
  have hnsq := norm_sub_sq_real (u - v) (w - v); rw [duw, duv, dwv] at hnsq
  have hcos : Real.cos (∠ u v w) = Real.cos (π / 3) := by
    rw [_root_.EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
      duv, dwv, show inner ℝ (u - v) (w - v) = 1 / 2 by linarith, Real.cos_pi_div_three]; ring
  exact Real.strictAntiOn_cos.injOn
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

end PaperLib.EuclideanGeometry
