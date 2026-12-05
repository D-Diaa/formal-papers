module

public import PaperLib.NumericalAnalysis.FiniteElement.RedGreenRefinement

/-!
# Concrete 3D Tetrahedral and 2D Triangular Witnesses for Red–Green BEK Complexity

Standard Lean axioms geometric witnesses validating
`Geometry.SimplicialComplex.IsRedGreenTetrahedralStep`,
`Geometry.SimplicialComplex.IsBEKTetrahedralHierarchy`, and the sharp `3` vs. `2` dimensional
threshold on genuine simplicial complexes in `EuclideanSpace ℝ (Fin 3)` and
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Geometry.SimplicialComplex.exists_isRedGreenTetrahedralStep_3d`: explicit 2-tetrahedron 3D mesh
  in `EuclideanSpace ℝ (Fin 3)` (`5` coarse vertices, `1` marked tetrahedron, `6` bisected edges,
  `11` fine vertices, `4` changed coarse vertices with `3 * 4 ≤ 2 * 6`), paired with a genuinely
  conforming single-step BEK hierarchy of depth `1` satisfying `∑ \tilde{N}_j = 15 < 55 / 3`.
* `Geometry.SimplicialComplex.exists_2d_red_green_triangle_exceeds_two_thirds`: explicit 2D
  single-triangle complex in `EuclideanSpace ℝ (Fin 2)` (`3` coarse vertices, `3` bisected edges)
  demonstrating `3 * |changedCoarseNodes| = 9 > 6 = 2 * |refinedMidpoints|` (showing why 2D
  requires the larger factor `2` in `2 * 3 ≤ 2 * 3` while `3 / 2` fails).
-/

@[expose] public section

namespace Geometry.SimplicialComplex

/-! ### 1. Generic Finite-Facet Simplicial Complex Constructor -/

section FacetBuilder
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem affineIndependent_of_dual_weights {n : ℕ} {p : Fin n → E}
    (w : Fin n → E → ℝ)
    (hw_kronecker : ∀ i k : Fin n, w k (p i) = if i = k then 1 else 0)
    (hw_lin : ∀ (k : Fin n) (s : Finset (Fin n)) (c : Fin n → ℝ),
      ∑ i ∈ s, c i = 0 → ∑ i ∈ s, c i • p i = 0 → ∑ i ∈ s, c i * w k (p i) = 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff]
  intro s c hc hsum i hi
  have h := hw_lin i s c hc hsum
  have hsub : ∑ j ∈ s, c j * w i (p j) = c i := by
    calc ∑ j ∈ s, c j * w i (p j)
        = ∑ j ∈ s, if j = i then c j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hw_kronecker j i]
          split_ifs <;> ring
      _ = c i := by simp [hi]
  linarith

section WithDecidableEq
variable [DecidableEq E]

/-- Build a `SimplicialComplex ℝ E` from a finite collection `F : Finset (Finset E)` of
affinely independent facets satisfying pairwise convex-hull intersection compatibility. -/
private noncomputable def ofFacets (F : Finset (Finset E))
    (hind : ∀ T ∈ F, AffineIndepOn ℝ id (T : Set E))
    (hinter : ∀ T₁ ∈ F, ∀ T₂ ∈ F,
      convexHull ℝ (T₁ : Set E) ∩ convexHull ℝ (T₂ : Set E) ⊆
        convexHull ℝ ((T₁ ∩ T₂ : Finset E) : Set E)) :
    SimplicialComplex ℝ E where
  faces := {s : Finset E | s.Nonempty ∧ ∃ T ∈ F, s ⊆ T}
  isRelLowerSet_faces := by
    rintro s ⟨hsne, T, hTF, hsT⟩
    exact ⟨hsne, fun t hts htne ↦ ⟨htne, T, hTF, hts.trans hsT⟩⟩
  indep := by
    rintro s ⟨_, T, hTF, hsT⟩
    exact (hind T hTF).mono (Finset.coe_subset.mpr hsT)
  inter_subset_convexHull := by
    rintro s₁ s₂ ⟨_, T₁, hT₁, hs₁⟩ ⟨_, T₂, hT₂, hs₂⟩ x ⟨hx₁, hx₂⟩
    have hxT₁ : x ∈ convexHull ℝ (T₁ : Set E) :=
      convexHull_mono (Finset.coe_subset.mpr hs₁) hx₁
    have hxT₂ : x ∈ convexHull ℝ (T₂ : Set E) :=
      convexHull_mono (Finset.coe_subset.mpr hs₂) hx₂
    have hxT : x ∈ convexHull ℝ ((T₁ ∩ T₂ : Finset E) : Set E) :=
      hinter T₁ hT₁ T₂ hT₂ ⟨hxT₁, hxT₂⟩
    have hsub : T₁ ∩ T₂ ⊆ T₁ := Finset.inter_subset_left
    have hsub₂ : T₁ ∩ T₂ ⊆ T₂ := Finset.inter_subset_right
    have hind_int : AffineIndepOn ℝ id ((T₁ ∩ T₂ : Finset E) : Set E) :=
      (hind T₁ hT₁).mono (Finset.coe_subset.mpr hsub)
    have hgl := hind_int.convexHull_inter (s := T₁ ∩ T₂) (t₁ := s₁ ∩ (T₁ ∩ T₂))
      (t₂ := s₂ ∩ (T₁ ∩ T₂)) Finset.inter_subset_right Finset.inter_subset_right
    have hx_s1 : x ∈ convexHull ℝ ((s₁ ∩ (T₁ ∩ T₂) : Finset E) : Set E) := by
      have h1 : convexHull ℝ (s₁ : Set E) ∩ convexHull ℝ ((T₁ ∩ T₂ : Finset E) : Set E) =
          convexHull ℝ ((s₁ ∩ (T₁ ∩ T₂) : Finset E) : Set E) := by
        rw [Finset.coe_inter (s₁ := s₁)]
        exact ((hind T₁ hT₁).convexHull_inter hs₁ hsub).symm
      rw [← h1]
      exact ⟨hx₁, hxT⟩
    have hx_s2 : x ∈ convexHull ℝ ((s₂ ∩ (T₁ ∩ T₂) : Finset E) : Set E) := by
      have h2 : convexHull ℝ (s₂ : Set E) ∩ convexHull ℝ ((T₁ ∩ T₂ : Finset E) : Set E) =
          convexHull ℝ ((s₂ ∩ (T₁ ∩ T₂) : Finset E) : Set E) := by
        rw [Finset.coe_inter (s₁ := s₂)]
        exact ((hind T₂ hT₂).convexHull_inter hs₂ hsub₂).symm
      rw [← h2]
      exact ⟨hx₂, hxT⟩
    have hxeq :
        x ∈ convexHull ℝ (((s₁ ∩ (T₁ ∩ T₂)) ∩ (s₂ ∩ (T₁ ∩ T₂)) : Finset E) : Set E) := by
      rw [Finset.coe_inter (s₁ := s₁ ∩ (T₁ ∩ T₂)), hgl]
      exact ⟨hx_s1, hx_s2⟩
    refine convexHull_mono ?_ hxeq
    rw [← Finset.coe_inter]
    exact Finset.coe_subset.mpr fun z hz ↦ by
      simp only [Finset.mem_inter] at hz ⊢
      exact ⟨hz.1.1, hz.2.1⟩

private theorem mem_ofFacets_faces {F : Finset (Finset E)}
    {hind : ∀ T ∈ F, AffineIndepOn ℝ id (T : Set E)}
    {hinter : ∀ T₁ ∈ F, ∀ T₂ ∈ F,
      convexHull ℝ (T₁ : Set E) ∩ convexHull ℝ (T₂ : Set E) ⊆
        convexHull ℝ ((T₁ ∩ T₂ : Finset E) : Set E)} {s : Finset E} :
    s ∈ (ofFacets F hind hinter).faces ↔ s.Nonempty ∧ ∃ T ∈ F, s ⊆ T :=
  Iff.rfl

private theorem vertices_ofFacets {F : Finset (Finset E)}
    {hind : ∀ T ∈ F, AffineIndepOn ℝ id (T : Set E)}
    {hinter : ∀ T₁ ∈ F, ∀ T₂ ∈ F,
      convexHull ℝ (T₁ : Set E) ∩ convexHull ℝ (T₂ : Set E) ⊆
        convexHull ℝ ((T₁ ∩ T₂ : Finset E) : Set E)} :
    (ofFacets F hind hinter).vertices = ((F.biUnion id : Finset E) : Set E) := by
  ext v
  simp only [mem_vertices, mem_ofFacets_faces, Finset.singleton_nonempty, true_and,
    Finset.singleton_subset_iff, Finset.mem_coe, Finset.mem_biUnion, id_eq]

private theorem space_ofFacets {F : Finset (Finset E)} (hne : ∀ T ∈ F, T.Nonempty)
    {hind : ∀ T ∈ F, AffineIndepOn ℝ id (T : Set E)}
    {hinter : ∀ T₁ ∈ F, ∀ T₂ ∈ F,
      convexHull ℝ (T₁ : Set E) ∩ convexHull ℝ (T₂ : Set E) ⊆
        convexHull ℝ ((T₁ ∩ T₂ : Finset E) : Set E)} :
    (ofFacets F hind hinter).space = ⋃ T ∈ F, convexHull ℝ (T : Set E) := by
  ext x
  simp only [mem_space_iff, mem_ofFacets_faces, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨s, ⟨_, T, hTF, hsT⟩, hxs⟩ ↦
      ⟨T, hTF, convexHull_mono (Finset.coe_subset.mpr hsT) hxs⟩,
    fun ⟨T, hTF, hxT⟩ ↦ ⟨T, ⟨hne T hTF, T, hTF, Finset.Subset.rfl⟩, hxT⟩⟩

private theorem affineIndependent_image_of_aff {n : ℕ} {p : Fin n → E}
    (w : Fin n → E →ᵃ[ℝ] ℝ)
    (hw_kronecker : ∀ i k : Fin n, w k (p i) = if i = k then 1 else 0) :
    AffineIndepOn ℝ id ((Finset.univ.image p : Finset E) : Set E) := by
  have hind : AffineIndependent ℝ p := by
    refine affineIndependent_of_dual_weights (fun k x ↦ w k x) hw_kronecker ?_
    intro k s c hc hsum
    have h0 : s.weightedVSub p c = 0 := by
      rwa [s.weightedVSub_eq_linear_combination hc]
    have hmap : (w k).linear (s.weightedVSub p c) = 0 := by rw [h0, map_zero]
    rw [s.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero c p hc (0 : E),
      Finset.weightedVSubOfPoint_apply, map_sum] at hmap
    have hexp : ∑ i ∈ s, c i * w k (p i) =
        ∑ i ∈ s, (w k).linear (c i • (p i -ᵥ (0 : E))) := by
      have hconst : ∑ i ∈ s, c i * w k 0 = 0 := by
        rw [← Finset.sum_mul, hc, zero_mul]
      rw [← sub_zero (∑ i ∈ s, c i * w k (p i)), ← hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← mul_sub]
      congr 1
      have ha := (w k).linear_apply_vsub (p i) (0 : E)
      simpa [vsub_eq_sub] using ha.symm
    exact hexp.trans hmap
  have h1 : AffineIndepOn ℝ id (Set.range p) := hind.range
  have hsub : ((Finset.univ.image p : Finset E) : Set E) ⊆ Set.range p := by
    intro y hy
    obtain ⟨i, -, hiy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ⟨i, hiy⟩
  exact h1.mono hsub

private theorem mem_convexHull_image_of_weights {n : ℕ} {p : Fin n → E} {x : E}
    (c : Fin n → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1)
    (hcx : ∑ i, c i • p i = x) :
    x ∈ convexHull ℝ ((Finset.univ.image p : Finset E) : Set E) := by
  rw [← hcx]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hc0 i) hc1 fun i _ ↦
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_univ i)))

end WithDecidableEq
end FacetBuilder

section FinsetHelpers

private theorem powersetCard_image_of_injective {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s : Finset α) (k : ℕ) :
    (s.image f).powersetCard k = (s.powersetCard k).image (fun e ↦ e.image f) := by
  classical
  ext e'
  simp only [Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hcard⟩
    have heq : (s.filter (fun x ↦ f x ∈ e')).image f = e' := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨x, ⟨_, hye⟩, hxy⟩ ↦ hxy ▸ hye, fun hy ↦ ?_⟩
      obtain ⟨x, hxs, hxy⟩ := Finset.mem_image.mp (hsub hy)
      exact ⟨x, ⟨hxs, hxy ▸ hy⟩, hxy⟩
    refine ⟨s.filter (fun x ↦ f x ∈ e'), ⟨Finset.filter_subset _ _, ?_⟩, heq⟩
    rw [← Finset.card_image_of_injective _ hf, heq, hcard]
  · rintro ⟨e, ⟨hes, hec⟩, rfl⟩
    exact ⟨Finset.image_subset_image hes, (Finset.card_image_of_injective e hf).trans hec⟩

private theorem biUnion_image_facets {α β ι : Type*} {n : ℕ} [DecidableEq α] [DecidableEq β]
    [Fintype ι] (f : α → β) (Q : ι → Fin n → α) :
    ((Finset.univ.image fun a : ι ↦ Finset.univ.image (fun i ↦ f (Q a i))).biUnion id) =
      ((Finset.univ : Finset ι).biUnion fun a ↦ Finset.univ.image (Q a)).image f := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hx⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Q a i, ⟨a, i, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨a, i, rfl⟩, rfl⟩
    exact ⟨Finset.univ.image (fun j ↦ f (Q a j)), ⟨a, rfl⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

end FinsetHelpers

/-! ### 2. Explicit 3D Two-Tetrahedron Red–Green Witness (`EuclideanSpace ℝ (Fin 3)`) -/

section Witness3D

private noncomputable def p3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

@[simp] private theorem p3_apply (x y z : ℝ) (j : Fin 3) :
    p3 x y z j = (![x, y, z] : Fin 3 → ℝ) j := rfl

private noncomputable def p3Z (t : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  p3 t.1 t.2.1 t.2.2

private lemma p3Z_injective : Function.Injective p3Z := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  have hx : (x₁ : ℝ) = x₂ := by simpa [p3Z] using congrArg (fun v ↦ v 0) h
  have hy : (y₁ : ℝ) = y₂ := by simpa [p3Z] using congrArg (fun v ↦ v 1) h
  have hz : (z₁ : ℝ) = z₂ := by simpa [p3Z] using congrArg (fun v ↦ v 2) h
  exact Prod.ext (Int.cast_injective hx)
    (Prod.ext (Int.cast_injective hy) (Int.cast_injective hz))

private def midpointZ3 (eZ : Finset (ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ :=
  ((∑ t ∈ eZ, t.1) / 2, (∑ t ∈ eZ, t.2.1) / 2, (∑ t ∈ eZ, t.2.2) / 2)

private lemma edgeMidpoint_image_p3Z [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    (eZ : Finset (ℤ × ℤ × ℤ))
    (hdiv : (2 * (midpointZ3 eZ).1, 2 * (midpointZ3 eZ).2.1, 2 * (midpointZ3 eZ).2.2) =
      (∑ t ∈ eZ, t.1, ∑ t ∈ eZ, t.2.1, ∑ t ∈ eZ, t.2.2)) :
    edgeMidpoint (eZ.image p3Z) = p3Z (midpointZ3 eZ) := by
  set mZ := midpointZ3 eZ
  have h1 : ∑ t ∈ eZ, t.1 = 2 * mZ.1 := (congrArg Prod.fst hdiv).symm
  have h2 : ∑ t ∈ eZ, t.2.1 = 2 * mZ.2.1 := (congrArg (Prod.fst ∘ Prod.snd) hdiv).symm
  have h3 : ∑ t ∈ eZ, t.2.2 = 2 * mZ.2.2 := (congrArg (Prod.snd ∘ Prod.snd) hdiv).symm
  rw [edgeMidpoint_def, Finset.sum_image (fun _ _ _ _ h ↦ p3Z_injective h)]
  have hj : ∀ j : Fin 3, (∑ t ∈ eZ, p3Z t) j = ∑ t ∈ eZ, p3Z t j :=
    fun j ↦ map_sum (EuclideanSpace.proj j).toLinearMap _ _
  have h1' : (∑ t ∈ eZ, (t.1 : ℝ)) = 2 * (mZ.1 : ℝ) := by exact_mod_cast h1
  have h2' : (∑ t ∈ eZ, (t.2.1 : ℝ)) = 2 * (mZ.2.1 : ℝ) := by exact_mod_cast h2
  have h3' : (∑ t ∈ eZ, (t.2.2 : ℝ)) = 2 * (mZ.2.2 : ℝ) := by exact_mod_cast h3
  ext j
  fin_cases j
  · change (1 / 2 : ℝ) * ((∑ t ∈ eZ, p3Z t) 0) = p3Z mZ 0
    rw [hj 0]; simp only [p3Z, p3_apply, Fin.isValue, Matrix.cons_val_zero]; linarith
  · change (1 / 2 : ℝ) * ((∑ t ∈ eZ, p3Z t) 1) = p3Z mZ 1
    rw [hj 1]; simp only [p3Z, p3_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  · change (1 / 2 : ℝ) * ((∑ t ∈ eZ, p3Z t) 2) = p3Z mZ 2
    rw [hj 2]; simp only [p3Z, p3_apply, Fin.isValue, Matrix.cons_val]; linarith

private noncomputable def aff3 (c₀ c₁ c₂ c₃ : ℝ) : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) c₀ +
    LinearMap.toAffineMap
      (c₁ • (EuclideanSpace.proj (0 : Fin 3)).toLinearMap +
       c₂ • (EuclideanSpace.proj (1 : Fin 3)).toLinearMap +
       c₃ • (EuclideanSpace.proj (2 : Fin 3)).toLinearMap)

@[simp] private theorem aff3_apply (c₀ c₁ c₂ c₃ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    aff3 c₀ c₁ c₂ c₃ v = c₀ + (c₁ * v 0 + c₂ * v 1 + c₃ * v 2) := by
  simp [aff3, add_assoc]

private def evalLinZ (c : ℤ × ℤ × ℤ × ℤ) (t : ℤ × ℤ × ℤ) : ℤ :=
  c.1 * t.1 + c.2.1 * t.2.1 + c.2.2.1 * t.2.2

private lemma aff3_p3Z (c : ℤ × ℤ × ℤ × ℤ) (t : ℤ × ℤ × ℤ) :
    aff3 0 c.1 c.2.1 c.2.2.1 (p3Z t) = (evalLinZ c t : ℝ) := by
  simp [p3Z, evalLinZ]

private def coarseQZ : Fin 2 → Fin 4 → ℤ × ℤ × ℤ
  | 0 => ![(0,0,0), (2,0,0), (0,2,0), (0,0,2)]
  | 1 => ![(0,0,0), (2,0,0), (0,2,0), (0,0,-2)]

private noncomputable def coarseQ (a : Fin 2) (i : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  p3Z (coarseQZ a i)

private noncomputable def coarseW : Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ
  | 0 => ![aff3 1 (-1/2) (-1/2) (-1/2), aff3 0 (1/2) 0 0, aff3 0 0 (1/2) 0, aff3 0 0 0 (1/2)]
  | 1 => ![aff3 1 (-1/2) (-1/2) (1/2), aff3 0 (1/2) 0 0, aff3 0 0 (1/2) 0, aff3 0 0 0 (-1/2)]

private lemma coarseQ_kronecker (a : Fin 2) (i k : Fin 4) :
    coarseW a k (coarseQ a i) = if i = k then 1 else 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases k <;>
    simp [coarseW, coarseQ, coarseQZ, p3Z]

private lemma sum_coarseW_eq_one (a : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 4, coarseW a k x = 1 := by
  fin_cases a <;> simp [Fin.sum_univ_four, coarseW] <;> ring

private lemma sum_coarseW_smul_eq (a : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 4, coarseW a k x • coarseQ a k = x := by
  ext j
  fin_cases a <;> fin_cases j <;>
    simp [Fin.sum_univ_four, coarseW, coarseQ, coarseQZ, p3Z] <;> ring

private lemma coarseW_nonneg_of_mem_convexHull [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    (a : Fin 2) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ convexHull ℝ ((Finset.univ.image (coarseQ a) : Finset _) : Set _))
    (k : Fin 4) :
    0 ≤ coarseW a k x := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hx
  have hinj : Function.Injective (coarseQ a) := fun i j hij ↦ by
    have := p3Z_injective hij
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [coarseQZ] at this ⊢
  have himg1 : ∑ u ∈ Finset.univ.image (coarseQ a), w u • u =
      ∑ i : Fin 4, w (coarseQ a i) • coarseQ a i :=
    Finset.sum_image (fun i _ j _ h ↦ hinj h)
  have himg2 : ∑ u ∈ Finset.univ.image (coarseQ a), w u = ∑ i : Fin 4, w (coarseQ a i) :=
    Finset.sum_image (fun i _ j _ h ↦ hinj h)
  rw [himg1]
  rw [himg2] at hw1
  have hlin : coarseW a k (∑ i : Fin 4, w (coarseQ a i) • coarseQ a i) =
      ∑ i : Fin 4, w (coarseQ a i) * coarseW a k (coarseQ a i) := by
    have hzero : ∑ i : Fin 4, w (coarseQ a i) * coarseW a k 0 = coarseW a k 0 := by
      rw [← Finset.sum_mul, hw1, one_mul]
    have hsub : coarseW a k (∑ i : Fin 4, w (coarseQ a i) • coarseQ a i) - coarseW a k 0 =
        (coarseW a k).linear (∑ i : Fin 4, w (coarseQ a i) • coarseQ a i) := by
      have ha := (coarseW a k).linear_apply_vsub (∑ i : Fin 4, w (coarseQ a i) • coarseQ a i) 0
      simpa [vsub_eq_sub] using ha.symm
    have hmap : (coarseW a k).linear (∑ i : Fin 4, w (coarseQ a i) • coarseQ a i) =
        ∑ i : Fin 4, w (coarseQ a i) * (coarseW a k (coarseQ a i) - coarseW a k 0) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      simpa [vsub_eq_sub] using (coarseW a k).linear_apply_vsub (coarseQ a i) 0
    have hdist : ∑ i : Fin 4, w (coarseQ a i) * (coarseW a k (coarseQ a i) - coarseW a k 0) =
        ∑ i : Fin 4, w (coarseQ a i) * coarseW a k (coarseQ a i) - coarseW a k 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hzero]
    linarith
  rw [hlin]
  have hval : ∑ i : Fin 4, w (coarseQ a i) * coarseW a k (coarseQ a i) = w (coarseQ a k) := by
    calc ∑ i : Fin 4, w (coarseQ a i) * coarseW a k (coarseQ a i)
        = ∑ i : Fin 4, if i = k then w (coarseQ a i) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coarseQ_kronecker a i k]; split_ifs <;> ring
      _ = w (coarseQ a k) := by simp
  rw [hval]
  exact hw0 (coarseQ a k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))

private def coarseSepZ : Fin 2 → Fin 2 → ℤ × ℤ × ℤ × ℤ
  | 0 => ![(0,0,0,0), (0,0,-1,0)]
  | 1 => ![(0,0,1,0), (0,0,0,0)]

private lemma coarseSepZ_valid :
    ∀ a b : Fin 2, a ≠ b →
      (∀ i : Fin 4, evalLinZ (coarseSepZ a b) (coarseQZ a i) ≤ (coarseSepZ a b).2.2.2) ∧
      (∀ j : Fin 4, (coarseSepZ a b).2.2.2 ≤ evalLinZ (coarseSepZ a b) (coarseQZ b j)) ∧
      (∀ i : Fin 4, evalLinZ (coarseSepZ a b) (coarseQZ a i) = (coarseSepZ a b).2.2.2 →
        ∃ j : Fin 4, coarseQZ b j = coarseQZ a i) := by
  decide

private def fineQZ : Fin 12 → Fin 4 → ℤ × ℤ × ℤ
  | 0 => ![(0,0,0), (1,0,0), (0,1,0), (0,0,1)]
  | 1 => ![(1,0,0), (2,0,0), (1,1,0), (1,0,1)]
  | 2 => ![(0,1,0), (1,1,0), (0,2,0), (0,1,1)]
  | 3 => ![(0,0,1), (1,0,1), (0,1,1), (0,0,2)]
  | 4 => ![(1,0,0), (0,1,0), (0,0,1), (1,1,0)]
  | 5 => ![(1,0,0), (0,0,1), (1,1,0), (1,0,1)]
  | 6 => ![(0,1,0), (0,0,1), (1,1,0), (0,1,1)]
  | 7 => ![(0,0,1), (1,1,0), (1,0,1), (0,1,1)]
  | 8 => ![(0,0,0), (1,0,0), (0,1,0), (0,0,-2)]
  | 9 => ![(1,0,0), (2,0,0), (1,1,0), (0,0,-2)]
  | 10 => ![(0,1,0), (1,1,0), (0,2,0), (0,0,-2)]
  | 11 => ![(1,0,0), (0,1,0), (1,1,0), (0,0,-2)]

private noncomputable def fineQ (a : Fin 12) (i : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  p3Z (fineQZ a i)

private noncomputable def fineW : Fin 12 → Fin 4 → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ
  | 0 => ![aff3 1 (-1) (-1) (-1), aff3 0 1 0 0, aff3 0 0 1 0, aff3 0 0 0 1]
  | 1 => ![aff3 2 (-1) (-1) (-1), aff3 (-1) 1 0 0, aff3 0 0 1 0, aff3 0 0 0 1]
  | 2 => ![aff3 2 (-1) (-1) (-1), aff3 0 1 0 0, aff3 (-1) 0 1 0, aff3 0 0 0 1]
  | 3 => ![aff3 2 (-1) (-1) (-1), aff3 0 1 0 0, aff3 0 0 1 0, aff3 (-1) 0 0 1]
  | 4 => ![aff3 1 0 (-1) (-1), aff3 1 (-1) 0 (-1), aff3 0 0 0 1, aff3 (-1) 1 1 1]
  | 5 => ![aff3 1 0 (-1) (-1), aff3 1 (-1) 0 0, aff3 0 0 1 0, aff3 (-1) 1 0 1]
  | 6 => ![aff3 1 (-1) 0 (-1), aff3 1 0 (-1) 0, aff3 0 1 0 0, aff3 (-1) 0 1 1]
  | 7 => ![aff3 2 (-1) (-1) (-1), aff3 1 0 0 (-1), aff3 (-1) 1 0 1, aff3 (-1) 0 1 1]
  | 8 => ![aff3 1 (-1) (-1) (1/2), aff3 0 1 0 0, aff3 0 0 1 0, aff3 0 0 0 (-1/2)]
  | 9 => ![aff3 2 (-1) (-1) 1, aff3 (-1) 1 0 (-1/2), aff3 0 0 1 0, aff3 0 0 0 (-1/2)]
  | 10 => ![aff3 2 (-1) (-1) 1, aff3 0 1 0 0, aff3 (-1) 0 1 (-1/2), aff3 0 0 0 (-1/2)]
  | 11 => ![aff3 1 0 (-1) (1/2), aff3 1 (-1) 0 (1/2), aff3 (-1) 1 1 (-1/2), aff3 0 0 0 (-1/2)]

private lemma fineQ_kronecker (a : Fin 12) (i k : Fin 4) :
    fineW a k (fineQ a i) = if i = k then 1 else 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases k <;>
    simp [fineW, fineQ, fineQZ, p3Z] <;> norm_num

private lemma sum_fineW_eq_one (a : Fin 12) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 4, fineW a k x = 1 := by
  fin_cases a <;> simp [Fin.sum_univ_four, fineW] <;> ring

private lemma sum_fineW_smul_eq (a : Fin 12) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 4, fineW a k x • fineQ a k = x := by
  ext j
  fin_cases a <;> fin_cases j <;>
    simp [Fin.sum_univ_four, fineW, fineQ, fineQZ, p3Z] <;> ring

private def sepCoeffsZ : Fin 12 → Fin 12 → ℤ × ℤ × ℤ × ℤ
  | 0 => ![ (0,0,0,0), (1,0,0,1), (0,1,0,1), (0,0,1,1), (1,1,1,1), (1,0,1,1),
            (0,1,1,1), (1,1,2,2), (0,0,-1,0), (1,0,-1,1), (0,1,-1,1), (1,1,-1,1) ]
  | 1 => ![ (-1,-1,-1,-1), (0,0,0,0), (-1,1,0,0), (-1,0,1,0), (-1,0,-1,-1), (-1,0,0,-1),
            (-1,1,0,0), (-1,1,1,0), (-1,-1,-1,-1), (0,0,-1,0), (-1,1,0,0), (-1,0,-1,-1) ]
  | 2 => ![ (-1,-1,-1,-1), (1,-1,0,0), (0,0,0,0), (0,-1,1,0), (0,-1,-1,-1), (1,-1,0,0),
            (0,-1,0,-1), (1,-1,1,0), (-1,-1,-1,-1), (1,-1,0,0), (0,0,-1,0), (0,-1,-1,-1) ]
  | 3 => ![ (-1,-1,-1,-1), (1,0,-1,0), (0,1,-1,0), (0,0,0,0), (-1,-1,-2,-2), (0,-1,-1,-1),
            (-1,0,-1,-1), (0,0,-1,-1), (0,0,-1,0), (0,0,-1,0), (0,0,-1,0), (0,0,-1,0) ]
  | 4 => ![ (-1,-1,-1,-1), (1,0,0,1), (0,1,0,1), (0,0,1,1), (0,0,0,0), (1,0,1,1),
            (0,1,1,1), (1,1,2,2), (-1,-1,-2,-1), (1,0,-1,1), (0,1,-1,1), (0,0,-1,0) ]
  | 5 => ![ (-1,-1,-1,-1), (1,0,0,1), (0,1,0,1), (0,0,1,1), (-1,0,-1,-1), (0,0,0,0),
            (-1,1,0,0), (0,1,1,1), (-1,-1,-2,-1), (0,0,-1,0), (-1,1,-1,0), (0,0,-1,0) ]
  | 6 => ![ (-1,-1,-1,-1), (1,0,0,1), (0,1,0,1), (0,0,1,1), (0,-1,-1,-1), (1,-1,0,0),
            (0,0,0,0), (1,0,1,1), (-1,-1,-2,-1), (1,-1,-1,0), (0,0,-1,0), (0,0,-1,0) ]
  | 7 => ![ (-1,-1,-1,-1), (1,0,0,1), (0,1,0,1), (0,0,1,1), (-1,-1,-2,-2), (0,-1,-1,-1),
            (-1,0,-1,-1), (0,0,0,0), (-1,-1,-2,-1), (0,0,-1,0), (0,0,-1,0), (0,0,-1,0) ]
  | 8 => ![ (0,0,1,0), (1,0,0,1), (0,1,0,1), (0,0,1,1), (1,1,1,1), (1,0,1,1),
            (0,1,1,1), (1,1,2,2), (0,0,0,0), (2,0,-1,2), (0,2,-1,2), (2,2,-1,2) ]
  | 9 => ![ (-1,-1,1,-1), (0,0,1,0), (0,1,0,1), (-1,0,1,0), (-1,0,1,-1), (-1,0,1,-1),
            (-1,1,1,0), (-1,1,1,0), (-2,-1,1,-2), (0,0,0,0), (-1,1,0,0), (-2,0,1,-2) ]
  | 10 => ![ (-1,-1,1,-1), (1,0,0,1), (0,0,1,0), (0,-1,1,0), (0,-1,1,-1), (1,-1,1,0),
             (0,-1,1,-1), (1,-1,1,0), (-1,-2,1,-2), (1,-1,0,0), (0,0,0,0), (0,-2,1,-2) ]
  | 11 => ![ (-1,-1,1,-1), (1,0,0,1), (0,1,0,1), (0,0,1,1), (0,0,1,0), (1,0,1,1),
             (0,1,1,1), (1,1,2,2), (-2,-2,1,-2), (2,0,-1,2), (0,2,-1,2), (0,0,0,0) ]

private lemma sepCoeffsZ_valid :
    ∀ a b : Fin 12, a ≠ b →
      (∀ i : Fin 4, evalLinZ (sepCoeffsZ a b) (fineQZ a i) ≤ (sepCoeffsZ a b).2.2.2) ∧
      (∀ j : Fin 4, (sepCoeffsZ a b).2.2.2 ≤ evalLinZ (sepCoeffsZ a b) (fineQZ b j)) ∧
      (∀ i : Fin 4, evalLinZ (sepCoeffsZ a b) (fineQZ a i) = (sepCoeffsZ a b).2.2.2 →
        ∃ j : Fin 4, fineQZ b j = fineQZ a i) := by
  decide

private lemma inter_from_Z {n : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    (QZ : Fin n → Fin 4 → ℤ × ℤ × ℤ)
    (sep : Fin n → Fin n → ℤ × ℤ × ℤ × ℤ)
    (hvalid : ∀ a b : Fin n, a ≠ b →
      (∀ i : Fin 4, evalLinZ (sep a b) (QZ a i) ≤ (sep a b).2.2.2) ∧
      (∀ j : Fin 4, (sep a b).2.2.2 ≤ evalLinZ (sep a b) (QZ b j)) ∧
      (∀ i : Fin 4, evalLinZ (sep a b) (QZ a i) = (sep a b).2.2.2 →
        ∃ j : Fin 4, QZ b j = QZ a i))
    (a b : Fin n) :
    let F := fun k ↦ Finset.univ.image (fun i ↦ p3Z (QZ k i))
    convexHull ℝ (F a : Set (EuclideanSpace ℝ (Fin 3))) ∩
        convexHull ℝ (F b : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ ((F a ∩ F b : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) := by
  intro F
  by_cases hab : a = b
  · subst hab; simp
  · rw [Finset.coe_inter (s₁ := F a)]
    set c := sep a b
    obtain ⟨hle, hge, heq⟩ := hvalid a b hab
    refine inter_convexHull_subset_of_affine_sep
      (aff3 0 c.1 c.2.1 c.2.2.1) (c.2.2.2 : ℝ) ?_ ?_ ?_
    · intro u hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      rw [aff3_p3Z]
      exact_mod_cast hle i
    · intro w hw
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
      rw [aff3_p3Z]
      exact_mod_cast hge j
    · intro u hu hu_eq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      rw [aff3_p3Z] at hu_eq
      obtain ⟨j, hj⟩ := heq i (Int.cast_injective hu_eq)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [hj]⟩

private lemma coarse_zero_subset_fine [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    {y : EuclideanSpace ℝ (Fin 3)}
    (hx : y ∈ convexHull ℝ ((Finset.univ.image (coarseQ 0) : Finset _) : Set _)) :
    ∃ a : Fin 12, y ∈ convexHull ℝ ((Finset.univ.image (fineQ a) : Finset _) : Set _) := by
  have hw0 := coarseW_nonneg_of_mem_convexHull 0 hx 0
  have hw1 := coarseW_nonneg_of_mem_convexHull 0 hx 1
  have hw2 := coarseW_nonneg_of_mem_convexHull 0 hx 2
  have hw3 := coarseW_nonneg_of_mem_convexHull 0 hx 3
  simp only [coarseW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    aff3_apply] at hw0 hw1 hw2 hw3
  have hy0 : 0 ≤ y 0 := by linarith
  have hy1 : 0 ≤ y 1 := by linarith
  have hy2 : 0 ≤ y 2 := by linarith
  have hysum : y 0 + y 1 + y 2 ≤ 2 := by linarith
  by_cases hs1 : y 0 + y 1 + y 2 ≤ 1
  · refine ⟨0, mem_convexHull_image_of_weights (fun k ↦ fineW 0 k y) ?_
      (sum_fineW_eq_one 0 y) (sum_fineW_smul_eq 0 y)⟩
    intro i; fin_cases i <;> simp [fineW] <;> linarith
  · by_cases hx1 : 1 ≤ y 0
    · refine ⟨1, mem_convexHull_image_of_weights (fun k ↦ fineW 1 k y) ?_
        (sum_fineW_eq_one 1 y) (sum_fineW_smul_eq 1 y)⟩
      intro i; fin_cases i <;> simp [fineW] <;> linarith
    · by_cases hy1' : 1 ≤ y 1
      · refine ⟨2, mem_convexHull_image_of_weights (fun k ↦ fineW 2 k y) ?_
          (sum_fineW_eq_one 2 y) (sum_fineW_smul_eq 2 y)⟩
        intro i; fin_cases i <;> simp [fineW] <;> linarith
      · by_cases hz1 : 1 ≤ y 2
        · refine ⟨3, mem_convexHull_image_of_weights (fun k ↦ fineW 3 k y) ?_
            (sum_fineW_eq_one 3 y) (sum_fineW_smul_eq 3 y)⟩
          intro i; fin_cases i <;> simp [fineW] <;> linarith
        · by_cases hxz : y 0 + y 2 ≤ 1
          · by_cases hyz : y 1 + y 2 ≤ 1
            · refine ⟨4, mem_convexHull_image_of_weights (fun k ↦ fineW 4 k y) ?_
                (sum_fineW_eq_one 4 y) (sum_fineW_smul_eq 4 y)⟩
              intro i; fin_cases i <;> simp [fineW] <;> linarith
            · refine ⟨6, mem_convexHull_image_of_weights (fun k ↦ fineW 6 k y) ?_
                (sum_fineW_eq_one 6 y) (sum_fineW_smul_eq 6 y)⟩
              intro i; fin_cases i <;> simp [fineW] <;> linarith
          · by_cases hyz : y 1 + y 2 ≤ 1
            · refine ⟨5, mem_convexHull_image_of_weights (fun k ↦ fineW 5 k y) ?_
                (sum_fineW_eq_one 5 y) (sum_fineW_smul_eq 5 y)⟩
              intro i; fin_cases i <;> simp [fineW] <;> linarith
            · refine ⟨7, mem_convexHull_image_of_weights (fun k ↦ fineW 7 k y) ?_
                (sum_fineW_eq_one 7 y) (sum_fineW_smul_eq 7 y)⟩
              intro i; fin_cases i <;> simp [fineW] <;> linarith

private lemma coarse_one_subset_fine [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    {y : EuclideanSpace ℝ (Fin 3)}
    (hx : y ∈ convexHull ℝ ((Finset.univ.image (coarseQ 1) : Finset _) : Set _)) :
    ∃ a : Fin 12, y ∈ convexHull ℝ ((Finset.univ.image (fineQ a) : Finset _) : Set _) := by
  have hw0 := coarseW_nonneg_of_mem_convexHull 1 hx 0
  have hw1 := coarseW_nonneg_of_mem_convexHull 1 hx 1
  have hw2 := coarseW_nonneg_of_mem_convexHull 1 hx 2
  have hw3 := coarseW_nonneg_of_mem_convexHull 1 hx 3
  simp only [coarseW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    aff3_apply] at hw0 hw1 hw2 hw3
  have hy0 : 0 ≤ y 0 := by linarith
  have hy1 : 0 ≤ y 1 := by linarith
  have hy2 : y 2 ≤ 0 := by linarith
  have hysum : y 0 + y 1 - y 2 ≤ 2 := by linarith
  by_cases hs : 2 * y 0 + 2 * y 1 - y 2 ≤ 2
  · refine ⟨8, mem_convexHull_image_of_weights (fun k ↦ fineW 8 k y) ?_
      (sum_fineW_eq_one 8 y) (sum_fineW_smul_eq 8 y)⟩
    intro i; fin_cases i <;> simp [fineW] <;> linarith
  · by_cases hx1 : 2 ≤ 2 * y 0 - y 2
    · refine ⟨9, mem_convexHull_image_of_weights (fun k ↦ fineW 9 k y) ?_
        (sum_fineW_eq_one 9 y) (sum_fineW_smul_eq 9 y)⟩
      intro i; fin_cases i <;> simp [fineW] <;> linarith
    · by_cases hy1' : 2 ≤ 2 * y 1 - y 2
      · refine ⟨10, mem_convexHull_image_of_weights (fun k ↦ fineW 10 k y) ?_
          (sum_fineW_eq_one 10 y) (sum_fineW_smul_eq 10 y)⟩
        intro i; fin_cases i <;> simp [fineW] <;> linarith
      · refine ⟨11, mem_convexHull_image_of_weights (fun k ↦ fineW 11 k y) ?_
          (sum_fineW_eq_one 11 y) (sum_fineW_smul_eq 11 y)⟩
        intro i; fin_cases i <;> simp [fineW] <;> linarith

private def fineParentIdx : Fin 12 → Fin 2 :=
  fun a ↦ if a.1 < 8 then 0 else 1

private lemma fineQ_mem_parent [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    (a : Fin 12) (i : Fin 4) :
    fineQ a i ∈ convexHull ℝ
      ((Finset.univ.image (coarseQ (fineParentIdx a)) : Finset _) : Set _) := by
  refine mem_convexHull_image_of_weights
    (fun k ↦ coarseW (fineParentIdx a) k (fineQ a i)) ?_
    (sum_coarseW_eq_one (fineParentIdx a) _) (sum_coarseW_smul_eq (fineParentIdx a) _)
  intro k
  fin_cases a <;> fin_cases i <;> fin_cases k <;>
    simp [fineParentIdx, coarseW, fineQ, fineQZ, p3Z] <;> norm_num

private def VcoarseZ3 : Finset (ℤ × ℤ × ℤ) :=
  {(0,0,0), (2,0,0), (0,2,0), (0,0,2), (0,0,-2)}

private def tetT1Z3 : Finset (ℤ × ℤ × ℤ) :=
  {(0,0,0), (2,0,0), (0,2,0), (0,0,2)}

private def midpointsZ3 : Finset (ℤ × ℤ × ℤ) :=
  {(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1), (0,1,1)}

private def VfineZ3 : Finset (ℤ × ℤ × ℤ) :=
  VcoarseZ3 ∪ midpointsZ3

private lemma comb_3d_valid :
    VcoarseZ3.card = 5 ∧
    tetT1Z3.card = 4 ∧
    VfineZ3.card = 11 ∧
    (VcoarseZ3 \ tetT1Z3).card = 1 ∧
    ((Finset.univ : Finset (Fin 2)).biUnion fun a ↦ Finset.univ.image (coarseQZ a)) = VcoarseZ3 ∧
    ((Finset.univ : Finset (Fin 12)).biUnion fun a ↦ Finset.univ.image (fineQZ a)) = VfineZ3 ∧
    Finset.univ.image (coarseQZ 0) = tetT1Z3 ∧
    (∀ eZ ∈ tetT1Z3.powersetCard 2,
      (2 * (midpointZ3 eZ).1, 2 * (midpointZ3 eZ).2.1, 2 * (midpointZ3 eZ).2.2) =
        (∑ t ∈ eZ, t.1, ∑ t ∈ eZ, t.2.1, ∑ t ∈ eZ, t.2.2)) ∧
    (tetT1Z3.powersetCard 2).image midpointZ3 = midpointsZ3 := by
  decide

/-- **Domain-Authentic 3D Tetrahedral Red–Green & BEK Complexity Witness**:
in `EuclideanSpace ℝ (Fin 3)`, there exist two conforming geometric simplicial complexes
`K₀, K₁ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))` (`K₀` consisting of two
adjacent 3-simplices sharing a triangular face and `K₁` obtained by red-refining one tetrahedron
into `8` subtetrahedra and green-closing the adjacent tetrahedron into `4` subtetrahedra with zero
additional vertices) and vertex finsets `V₀, V₁` together with a single marked tetrahedron `R₁`
such that:
1. `IsRedGreenTetrahedralStep K₀ K₁ V₀ V₁ R₁` holds with `V₀.card = 5`, `R₁.card = 1`,
   `(refinedMidpoints R₁).card = 6`, and `V₁.card = 11`;
2. `4` coarse vertices change their $P_1$ nodal basis function (`3 * 4 ≤ 2 * 6`) while the
   opposite apex retains its exact $P_1$ nodal basis function (`K₁.nodalP1Basis = K₀.nodalP1Basis`
   there);
3. the induced two-level hierarchy (`J = 1`) satisfies `IsBEKTetrahedralHierarchy` with total
   smoothed degrees of freedom `5 + 10 = 15 < (5 / 3) * 11`. -/
theorem exists_isRedGreenTetrahedralStep_3d :
    ∃ (K₀ K₁ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (V₀ V₁ : Finset (EuclideanSpace ℝ (Fin 3)))
      (R₁ : Finset (Finset (EuclideanSpace ℝ (Fin 3)))),
      IsRedGreenTetrahedralStep K₀ K₁ V₀ V₁ R₁ ∧
      V₀.card = 5 ∧ V₁.card = 11 ∧ R₁.card = 1 ∧
      (refinedMidpoints R₁).card = 6 ∧
      (changedNodalVertices K₀ K₁ V₀).card = 4 ∧
      (unchangedNodalVertices K₀ K₁ V₀).card = 1 ∧
      ∃ (K : ℕ → SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
        (V : ℕ → Finset (EuclideanSpace ℝ (Fin 3)))
        (R : ℕ → Finset (Finset (EuclideanSpace ℝ (Fin 3)))),
        K 0 = K₀ ∧ K 1 = K₁ ∧ V 0 = V₀ ∧ V 1 = V₁ ∧ R 1 = R₁ ∧
        IsBEKTetrahedralHierarchy K V R 1 ∧
        ∑ j ∈ Finset.range 2, (bekNodalSmoothingNodes K V R j).card = 15 ∧
        (∑ j ∈ Finset.range 2, ((bekNodalSmoothingNodes K V R j).card : ℝ)) <
          (5 / 3 : ℝ) * ((V 1).card : ℝ) := by
  classical
  obtain ⟨hcV0, hcT1, hcV1, hcDiff, hbiC, hbiF, hQ0T1, hmidDiv, hmidEq⟩ := comb_3d_valid
  let F₀ : Finset (Finset (EuclideanSpace ℝ (Fin 3))) :=
    Finset.univ.image fun a : Fin 2 ↦ Finset.univ.image (coarseQ a)
  let F₁ : Finset (Finset (EuclideanSpace ℝ (Fin 3))) :=
    Finset.univ.image fun a : Fin 12 ↦ Finset.univ.image (fineQ a)
  have hne₀ : ∀ T ∈ F₀, T.Nonempty := fun T hT ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨coarseQ a 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hind₀ : ∀ T ∈ F₀, AffineIndepOn ℝ id (T : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun T hT ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT
      exact affineIndependent_image_of_aff (coarseW a) (coarseQ_kronecker a)
  have hinter₀ : ∀ T₁ ∈ F₀, ∀ T₂ ∈ F₀,
      convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        convexHull ℝ ((T₁ ∩ T₂ : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) :=
    fun T₁ h₁ T₂ h₂ ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp h₂
      exact inter_from_Z coarseQZ coarseSepZ coarseSepZ_valid a b
  have hne₁ : ∀ T ∈ F₁, T.Nonempty := fun T hT ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨fineQ a 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hind₁ : ∀ T ∈ F₁, AffineIndepOn ℝ id (T : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun T hT ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT
      exact affineIndependent_image_of_aff (fineW a) (fineQ_kronecker a)
  have hinter₁ : ∀ T₁ ∈ F₁, ∀ T₂ ∈ F₁,
      convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        convexHull ℝ ((T₁ ∩ T₂ : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) :=
    fun T₁ h₁ T₂ h₂ ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp h₂
      exact inter_from_Z fineQZ sepCoeffsZ sepCoeffsZ_valid a b
  let K₀ := ofFacets F₀ hind₀ hinter₀
  let K₁ := ofFacets F₁ hind₁ hinter₁
  let V₀ := VcoarseZ3.image p3Z
  let V₁ := VfineZ3.image p3Z
  let T₁ := tetT1Z3.image p3Z
  let R₁ : Finset (Finset (EuclideanSpace ℝ (Fin 3))) := {T₁}
  have hV₀_card : V₀.card = 5 := by
    rw [Finset.card_image_of_injective _ p3Z_injective, hcV0]
  have hV₁_card : V₁.card = 11 := by
    rw [Finset.card_image_of_injective _ p3Z_injective, hcV1]
  have hT₁_card : T₁.card = 4 := by
    rw [Finset.card_image_of_injective _ p3Z_injective, hcT1]
  have hT₁_eq : Finset.univ.image (coarseQ 0) = T₁ := by
    calc Finset.univ.image (coarseQ 0)
        = (Finset.univ.image (coarseQZ 0)).image p3Z := Finset.image_image.symm
      _ = T₁ := by rw [hQ0T1]
  have hT₁_mem_F₀ : T₁ ∈ F₀ := by
    rw [← hT₁_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 2))
  have hverts₀ : (V₀ : Set (EuclideanSpace ℝ (Fin 3))) = K₀.vertices := by
    rw [vertices_ofFacets]
    refine Finset.coe_inj.mpr ?_
    calc V₀ = (((Finset.univ : Finset (Fin 2)).biUnion fun a ↦
            Finset.univ.image (coarseQZ a))).image p3Z := by rw [hbiC]
      _ = F₀.biUnion id := (biUnion_image_facets p3Z coarseQZ).symm
  have hverts₁ : (V₁ : Set (EuclideanSpace ℝ (Fin 3))) = K₁.vertices := by
    rw [vertices_ofFacets]
    refine Finset.coe_inj.mpr ?_
    calc V₁ = (((Finset.univ : Finset (Fin 12)).biUnion fun a ↦
            Finset.univ.image (fineQZ a))).image p3Z := by rw [hbiF]
      _ = F₁.biUnion id := (biUnion_image_facets p3Z fineQZ).symm
  have hnested : ∀ s' ∈ K₁.faces, ∃ s ∈ K₀.faces,
      (s' : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro s' hs'
    obtain ⟨_, T', hT'F₁, hs'T'⟩ := mem_ofFacets_faces.mp hs'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT'F₁
    let S := Finset.univ.image (coarseQ (fineParentIdx a))
    have hSF₀ : S ∈ F₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨S, mem_ofFacets_faces.mpr ⟨hne₀ S hSF₀, S, hSF₀, Finset.Subset.rfl⟩, ?_⟩
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hs'T' (Finset.mem_coe.mp hu))
    exact fineQ_mem_parent a i
  have hspace : K₁.space = K₀.space := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨s', hs', hxs'⟩ := K₁.mem_space_iff.mp hx
      obtain ⟨s, hs, hsub⟩ := hnested s' hs'
      exact K₀.convexHull_subset_space hs (convexHull_min hsub (convex_convexHull ℝ _) hxs')
    · rw [space_ofFacets hne₀, space_ofFacets hne₁]
      intro x hx
      simp only [Set.mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨T, hTF₀, hxT⟩ := hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hTF₀
      fin_cases b
      · obtain ⟨a, hxa⟩ := coarse_zero_subset_fine hxT
        exact ⟨Finset.univ.image (fineQ a),
          Finset.mem_image_of_mem _ (Finset.mem_univ a), hxa⟩
      · obtain ⟨a, hxa⟩ := coarse_one_subset_fine hxT
        exact ⟨Finset.univ.image (fineQ a),
          Finset.mem_image_of_mem _ (Finset.mem_univ a), hxa⟩
  have hrefMid : refinedMidpoints R₁ = midpointsZ3.image p3Z := by
    rw [refinedMidpoints_def, refinedEdges_singleton,
      powersetCard_image_of_injective p3Z_injective, Finset.image_image]
    calc (tetT1Z3.powersetCard 2).image (edgeMidpoint ∘ fun e ↦ e.image p3Z)
        = (tetT1Z3.powersetCard 2).image (p3Z ∘ midpointZ3) := by
          refine Finset.image_congr fun eZ heZ ↦ ?_
          exact edgeMidpoint_image_p3Z eZ (hmidDiv eZ heZ)
      _ = ((tetT1Z3.powersetCard 2).image midpointZ3).image p3Z :=
          Finset.image_image.symm
      _ = midpointsZ3.image p3Z := by rw [hmidEq]
  have hV₁_union : V₁ = V₀ ∪ refinedMidpoints R₁ := by
    rw [hrefMid, ← Finset.image_union]
    rfl
  have hstep : IsRedGreenTetrahedralStep K₀ K₁ V₀ V₁ R₁ :=
    { coe_coarse_vertices := hverts₀
      coe_fine_vertices := hverts₁
      space_eq := hspace
      nested := hnested
      marked_tetrahedra := fun T hT ↦ by
        rw [Finset.mem_singleton.mp hT]
        exact ⟨mem_ofFacets_faces.mpr ⟨hne₀ T₁ hT₁_mem_F₀, T₁, hT₁_mem_F₀, Finset.Subset.rfl⟩,
          hT₁_card⟩
      coe_fine_vertices_eq := by rw [hV₁_union, Finset.coe_union] }
  have hmid_card : (refinedMidpoints R₁).card = 6 := by
    rw [hrefMid, Finset.card_image_of_injective _ p3Z_injective]
    decide
  have hchanged_card : (changedNodalVertices K₀ K₁ V₀).card = 4 := by
    rw [hstep.changedNodalVertices_eq_markedVertices]
    simp [R₁, hT₁_card]
  have hunchanged_card : (unchangedNodalVertices K₀ K₁ V₀).card = 1 := by
    have hpart := card_unchangedNodalVertices_add_changedNodalVertices K₀ K₁ V₀
    omega
  let K : ℕ → SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))
    | 0 => K₀
    | _ => K₁
  let V : ℕ → Finset (EuclideanSpace ℝ (Fin 3))
    | 0 => V₀
    | _ => V₁
  let R : ℕ → Finset (Finset (EuclideanSpace ℝ (Fin 3)))
    | 1 => R₁
    | _ => ∅
  have hHier : IsBEKTetrahedralHierarchy K V R 1 :=
    { coe_vertices_zero := hverts₀
      step := fun j hj0 hj1 ↦ by
        interval_cases j
        exact hstep }
  have hsum15 : ∑ j ∈ Finset.range 2, (bekNodalSmoothingNodes K V R j).card = 15 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, bekNodalSmoothingNodes_zero,
      hHier.bekNodalSmoothingNodes_card (by decide) le_rfl,
      hHier.changedNodalVertices_eq_markedVertices (by decide) le_rfl]
    simp only [V, R, R₁, markedVertices_singleton, hV₀_card, hV₁_card, hT₁_card]
  have hlt : (∑ j ∈ Finset.range 2, ((bekNodalSmoothingNodes K V R j).card : ℝ)) <
      (5 / 3 : ℝ) * ((V 1).card : ℝ) :=
    hHier.bekNodalSmoothingNodes_sum_lt (Finset.card_pos.mp (by simp [V, hV₀_card]))
  exact ⟨K₀, K₁, V₀, V₁, R₁, hstep, hV₀_card, hV₁_card, Finset.card_singleton T₁,
    hmid_card, hchanged_card, hunchanged_card, K, V, R, rfl, rfl, rfl, rfl, rfl,
    hHier, hsum15, hlt⟩

end Witness3D

/-! ### 3. Explicit 2D Single-Triangle Red-Refinement Counterexample (`EuclideanSpace ℝ (Fin 2)`) -/

section Witness2D

private noncomputable def p2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] private theorem p2_apply (x y : ℝ) (j : Fin 2) :
    p2 x y j = (![x, y] : Fin 2 → ℝ) j := rfl

private noncomputable def p2Z (t : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  p2 t.1 t.2

private lemma p2Z_injective : Function.Injective p2Z := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hx : (x₁ : ℝ) = x₂ := by simpa [p2Z] using congrArg (fun v ↦ v 0) h
  have hy : (y₁ : ℝ) = y₂ := by simpa [p2Z] using congrArg (fun v ↦ v 1) h
  exact Prod.ext (Int.cast_injective hx) (Int.cast_injective hy)

private def midpointZ2 (eZ : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  ((∑ t ∈ eZ, t.1) / 2, (∑ t ∈ eZ, t.2) / 2)

private lemma edgeMidpoint_image_p2Z [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (eZ : Finset (ℤ × ℤ))
    (hdiv : (2 * (midpointZ2 eZ).1, 2 * (midpointZ2 eZ).2) = (∑ t ∈ eZ, t.1, ∑ t ∈ eZ, t.2)) :
    edgeMidpoint (eZ.image p2Z) = p2Z (midpointZ2 eZ) := by
  set mZ := midpointZ2 eZ
  have h1 : ∑ t ∈ eZ, t.1 = 2 * mZ.1 := (congrArg Prod.fst hdiv).symm
  have h2 : ∑ t ∈ eZ, t.2 = 2 * mZ.2 := (congrArg Prod.snd hdiv).symm
  rw [edgeMidpoint_def, Finset.sum_image (fun _ _ _ _ h ↦ p2Z_injective h)]
  have hj : ∀ j : Fin 2, (∑ t ∈ eZ, p2Z t) j = ∑ t ∈ eZ, p2Z t j :=
    fun j ↦ map_sum (EuclideanSpace.proj j).toLinearMap _ _
  have h1' : (∑ t ∈ eZ, (t.1 : ℝ)) = 2 * (mZ.1 : ℝ) := by exact_mod_cast h1
  have h2' : (∑ t ∈ eZ, (t.2 : ℝ)) = 2 * (mZ.2 : ℝ) := by exact_mod_cast h2
  ext j
  fin_cases j
  · change (1 / 2 : ℝ) * ((∑ t ∈ eZ, p2Z t) 0) = p2Z mZ 0
    rw [hj 0]; simp only [p2Z, p2_apply, Fin.isValue, Matrix.cons_val_zero]; linarith
  · change (1 / 2 : ℝ) * ((∑ t ∈ eZ, p2Z t) 1) = p2Z mZ 1
    rw [hj 1]; simp only [p2Z, p2_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith

private noncomputable def aff2 (c₀ c₁ c₂ : ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c₀ +
    LinearMap.toAffineMap
      (c₁ • (EuclideanSpace.proj (0 : Fin 2)).toLinearMap +
       c₂ • (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)

@[simp] private theorem aff2_apply (c₀ c₁ c₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    aff2 c₀ c₁ c₂ v = c₀ + (c₁ * v 0 + c₂ * v 1) := by
  simp [aff2]

private def evalLinZ2 (c : ℤ × ℤ × ℤ) (t : ℤ × ℤ) : ℤ :=
  c.1 * t.1 + c.2.1 * t.2

private lemma aff2_p2Z (c : ℤ × ℤ × ℤ) (t : ℤ × ℤ) :
    aff2 0 c.1 c.2.1 (p2Z t) = (evalLinZ2 c t : ℝ) := by
  simp [p2Z, evalLinZ2]

private def triQZ : Fin 3 → ℤ × ℤ := ![(0,0), (2,0), (0,2)]

private noncomputable def triQ (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  p2Z (triQZ i)

private noncomputable def triW : Fin 3 → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  ![aff2 1 (-1/2) (-1/2), aff2 0 (1/2) 0, aff2 0 0 (1/2)]

private lemma triQ_kronecker (i k : Fin 3) :
    triW k (triQ i) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [triW, triQ, triQZ, p2Z]

private lemma sum_triW_eq_one (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 3, triW k x = 1 := by
  simp [Fin.sum_univ_three, triW]; ring

private lemma sum_triW_smul_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 3, triW k x • triQ k = x := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_three, triW, triQ, triQZ, p2Z] <;> ring

private lemma triW_nonneg_of_mem_convexHull [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ ((Finset.univ.image triQ : Finset _) : Set _))
    (k : Fin 3) :
    0 ≤ triW k x := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hx
  have hinj : Function.Injective triQ := fun i j hij ↦ by
    have := p2Z_injective hij
    fin_cases i <;> fin_cases j <;> simp [triQZ] at this ⊢
  rw [Finset.sum_image (f := fun u ↦ w u • u) (fun i _ j _ h ↦ hinj h)]
  rw [Finset.sum_image (f := w) (fun i _ j _ h ↦ hinj h)] at hw1
  have hlin : triW k (∑ i : Fin 3, w (triQ i) • triQ i) =
      ∑ i : Fin 3, w (triQ i) * triW k (triQ i) := by
    have hzero : ∑ i : Fin 3, w (triQ i) * triW k 0 = triW k 0 := by
      rw [← Finset.sum_mul, hw1, one_mul]
    have hsub : triW k (∑ i : Fin 3, w (triQ i) • triQ i) - triW k 0 =
        (triW k).linear (∑ i : Fin 3, w (triQ i) • triQ i) := by
      have ha := (triW k).linear_apply_vsub (∑ i : Fin 3, w (triQ i) • triQ i) 0
      simpa [vsub_eq_sub] using ha.symm
    have hmap : (triW k).linear (∑ i : Fin 3, w (triQ i) • triQ i) =
        ∑ i : Fin 3, w (triQ i) * (triW k (triQ i) - triW k 0) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]; congr 1
      simpa [vsub_eq_sub] using (triW k).linear_apply_vsub (triQ i) 0
    have hdist : ∑ i : Fin 3, w (triQ i) * (triW k (triQ i) - triW k 0) =
        ∑ i : Fin 3, w (triQ i) * triW k (triQ i) - triW k 0 := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hzero]
    linarith
  rw [hlin]
  have hval : ∑ i : Fin 3, w (triQ i) * triW k (triQ i) = w (triQ k) := by
    calc ∑ i : Fin 3, w (triQ i) * triW k (triQ i)
        = ∑ i : Fin 3, if i = k then w (triQ i) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [triQ_kronecker i k]; split_ifs <;> ring
      _ = w (triQ k) := by simp
  rw [hval]
  exact hw0 (triQ k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))

private def fine2DQZ : Fin 4 → Fin 3 → ℤ × ℤ
  | 0 => ![(0,0), (1,0), (0,1)]
  | 1 => ![(1,0), (2,0), (1,1)]
  | 2 => ![(0,1), (1,1), (0,2)]
  | 3 => ![(1,0), (0,1), (1,1)]

private noncomputable def fine2DQ (a : Fin 4) (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  p2Z (fine2DQZ a i)

private noncomputable def fine2DW : Fin 4 → Fin 3 → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ
  | 0 => ![aff2 1 (-1) (-1), aff2 0 1 0, aff2 0 0 1]
  | 1 => ![aff2 2 (-1) (-1), aff2 (-1) 1 0, aff2 0 0 1]
  | 2 => ![aff2 2 (-1) (-1), aff2 0 1 0, aff2 (-1) 0 1]
  | 3 => ![aff2 1 0 (-1), aff2 1 (-1) 0, aff2 (-1) 1 1]

private lemma fine2DQ_kronecker (a : Fin 4) (i k : Fin 3) :
    fine2DW a k (fine2DQ a i) = if i = k then 1 else 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases k <;>
    simp [fine2DW, fine2DQ, fine2DQZ, p2Z] <;> norm_num

private lemma sum_fine2DW_eq_one (a : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 3, fine2DW a k x = 1 := by
  fin_cases a <;> simp [Fin.sum_univ_three, fine2DW] <;> ring

private lemma sum_fine2DW_smul_eq (a : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 3, fine2DW a k x • fine2DQ a k = x := by
  ext j; fin_cases a <;> fin_cases j <;>
    simp [Fin.sum_univ_three, fine2DW, fine2DQ, fine2DQZ, p2Z] <;> ring

private def sep2DZ : Fin 4 → Fin 4 → ℤ × ℤ × ℤ
  | 0 => ![(0,0,0), (1,0,1), (0,1,1), (1,1,1)]
  | 1 => ![(-1,-1,-1), (0,0,0), (-1,1,0), (-1,0,-1)]
  | 2 => ![(-1,-1,-1), (1,-1,0), (0,0,0), (0,-1,-1)]
  | 3 => ![(-1,-1,-1), (1,0,1), (0,1,1), (0,0,0)]

private lemma sep2DZ_valid :
    ∀ a b : Fin 4, a ≠ b →
      (∀ i : Fin 3, evalLinZ2 (sep2DZ a b) (fine2DQZ a i) ≤ (sep2DZ a b).2.2) ∧
      (∀ j : Fin 3, (sep2DZ a b).2.2 ≤ evalLinZ2 (sep2DZ a b) (fine2DQZ b j)) ∧
      (∀ i : Fin 3, evalLinZ2 (sep2DZ a b) (fine2DQZ a i) = (sep2DZ a b).2.2 →
        ∃ j : Fin 3, fine2DQZ b j = fine2DQZ a i) := by
  decide

private def VcoarseZ2 : Finset (ℤ × ℤ) := {(0,0), (2,0), (0,2)}

private def midpointsZ2 : Finset (ℤ × ℤ) := {(1,0), (0,1), (1,1)}

private def VfineZ2 : Finset (ℤ × ℤ) := VcoarseZ2 ∪ midpointsZ2

private lemma comb_2d_valid :
    VcoarseZ2.card = 3 ∧
    VfineZ2.card = 6 ∧
    Finset.univ.image triQZ = VcoarseZ2 ∧
    ((Finset.univ : Finset (Fin 4)).biUnion fun a ↦ Finset.univ.image (fine2DQZ a)) = VfineZ2 ∧
    (∀ eZ ∈ VcoarseZ2.powersetCard 2,
      (2 * (midpointZ2 eZ).1, 2 * (midpointZ2 eZ).2) = (∑ t ∈ eZ, t.1, ∑ t ∈ eZ, t.2)) ∧
    (VcoarseZ2.powersetCard 2).image midpointZ2 = midpointsZ2 := by
  decide

/-- **2D Red-Refinement Dimension-Sharpness Witness**:
on a genuine 2D triangular complex `K₀ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))`
refined into `4` congruent subtriangles `K₁` by bisecting all `3` edges (`R₁ = {T₀}` with
`T₀.card = 3`), all `3` coarse vertices change their $P_1$ nodal basis functions while only `3`
fine edge midpoints are created:
`2 * |changedCoarseNodes| = 2 * |refinedMidpoints| = 6` (sharp `d = 2` equality), whereas the 3D
BEK inequality `3 * |changedCoarseNodes| ≤ 2 * |refinedMidpoints|` strictly fails (`9 > 6`). -/
theorem exists_2d_red_green_triangle_exceeds_two_thirds :
    ∃ (K₀ K₁ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (V₀ V₁ : Finset (EuclideanSpace ℝ (Fin 2)))
      (R₁ : Finset (Finset (EuclideanSpace ℝ (Fin 2)))),
      (V₀ : Set (EuclideanSpace ℝ (Fin 2))) = K₀.vertices ∧
      (V₁ : Set (EuclideanSpace ℝ (Fin 2))) = K₁.vertices ∧
      K₁.space = K₀.space ∧
      (∀ s' ∈ K₁.faces, ∃ s ∈ K₀.faces,
        (s' : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ T ∈ R₁, T ∈ K₀.faces ∧ T.card = 3) ∧
      (V₁ : Set (EuclideanSpace ℝ (Fin 2))) =
        (V₀ : Set (EuclideanSpace ℝ (Fin 2))) ∪ (refinedMidpoints R₁ : Set _) ∧
      (changedNodalVertices K₀ K₁ V₀).card = 3 ∧
      (refinedMidpoints R₁).card = 3 ∧
      2 * (refinedMidpoints R₁).card < 3 * (changedNodalVertices K₀ K₁ V₀).card := by
  classical
  obtain ⟨hcV0, _, htriEq, hbiF, hmidDiv, hmidEq⟩ := comb_2d_valid
  let T₀ := Finset.univ.image triQ
  let F₀ : Finset (Finset (EuclideanSpace ℝ (Fin 2))) := {T₀}
  let F₁ : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    Finset.univ.image fun a : Fin 4 ↦ Finset.univ.image (fine2DQ a)
  have hne₀ : ∀ T ∈ F₀, T.Nonempty := fun T hT ↦ by
    rw [Finset.mem_singleton.mp hT]
    exact ⟨triQ 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hind₀ : ∀ T ∈ F₀, AffineIndepOn ℝ id (T : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun T hT ↦ by
      rw [Finset.mem_singleton.mp hT]
      exact affineIndependent_image_of_aff triW triQ_kronecker
  have hinter₀ : ∀ T₁ ∈ F₀, ∀ T₂ ∈ F₀,
      convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
          convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ ((T₁ ∩ T₂ : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) :=
    fun T₁ h₁ T₂ h₂ ↦ by
      rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂]; simp
  have hne₁ : ∀ T ∈ F₁, T.Nonempty := fun T hT ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨fine2DQ a 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hind₁ : ∀ T ∈ F₁, AffineIndepOn ℝ id (T : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun T hT ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT
      exact affineIndependent_image_of_aff (fine2DW a) (fine2DQ_kronecker a)
  have hinter₁ : ∀ T₁ ∈ F₁, ∀ T₂ ∈ F₁,
      convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
          convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ ((T₁ ∩ T₂ : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) :=
    fun T₁ h₁ T₂ h₂ ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp h₂
    by_cases hab : a = b
    · subst hab; simp
    · rw [Finset.coe_inter (s₁ := Finset.univ.image (fine2DQ a))]
      set c := sep2DZ a b
      obtain ⟨hle, hge, heq⟩ := sep2DZ_valid a b hab
      refine inter_convexHull_subset_of_affine_sep
        (aff2 0 c.1 c.2.1) (c.2.2 : ℝ) ?_ ?_ ?_
      · intro u hu
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
        rw [fine2DQ, aff2_p2Z]; exact_mod_cast hle i
      · intro w hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        rw [fine2DQ, aff2_p2Z]; exact_mod_cast hge j
      · intro u hu hu_eq
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
        rw [fine2DQ, aff2_p2Z] at hu_eq
        obtain ⟨j, hj⟩ := heq i (Int.cast_injective hu_eq)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [fine2DQ, hj]⟩
  let K₀ := ofFacets F₀ hind₀ hinter₀
  let K₁ := ofFacets F₁ hind₁ hinter₁
  let V₀ := VcoarseZ2.image p2Z
  let V₁ := VfineZ2.image p2Z
  let R₁ : Finset (Finset (EuclideanSpace ℝ (Fin 2))) := {V₀}
  have hT₀_eq : T₀ = V₀ := by
    calc T₀ = (Finset.univ.image triQZ).image p2Z := Finset.image_image.symm
      _ = V₀ := by rw [htriEq]
  have hV₀_card : V₀.card = 3 := by
    rw [Finset.card_image_of_injective _ p2Z_injective, hcV0]
  have hverts₀ : (V₀ : Set (EuclideanSpace ℝ (Fin 2))) = K₀.vertices := by
    rw [vertices_ofFacets]
    simp [F₀, hT₀_eq]
  have hverts₁ : (V₁ : Set (EuclideanSpace ℝ (Fin 2))) = K₁.vertices := by
    rw [vertices_ofFacets]
    refine Finset.coe_inj.mpr ?_
    calc V₁ = (((Finset.univ : Finset (Fin 4)).biUnion fun a ↦
            Finset.univ.image (fine2DQZ a))).image p2Z := by rw [hbiF]
      _ = F₁.biUnion id := (biUnion_image_facets p2Z fine2DQZ).symm
  have hfine_mem_T₀ : ∀ (a : Fin 4) (i : Fin 3),
      fine2DQ a i ∈ convexHull ℝ (T₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a i
    refine mem_convexHull_image_of_weights (fun k ↦ triW k (fine2DQ a i)) ?_
      (sum_triW_eq_one _) (sum_triW_smul_eq _)
    intro k
    fin_cases a <;> fin_cases i <;> fin_cases k <;>
      simp [triW, fine2DQ, fine2DQZ, p2Z] <;> norm_num
  have hnested : ∀ s' ∈ K₁.faces, ∃ s ∈ K₀.faces,
      (s' : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro s' hs'
    obtain ⟨_, T', hT'F₁, hs'T'⟩ := mem_ofFacets_faces.mp hs'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT'F₁
    refine ⟨T₀, mem_ofFacets_faces.mpr ⟨hne₀ T₀ (by simp [F₀]), T₀, by simp [F₀],
      Finset.Subset.rfl⟩, ?_⟩
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hs'T' (Finset.mem_coe.mp hu))
    exact hfine_mem_T₀ a i
  have hspace : K₁.space = K₀.space := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨s', hs', hxs'⟩ := K₁.mem_space_iff.mp hx
      obtain ⟨s, hs, hsub⟩ := hnested s' hs'
      exact K₀.convexHull_subset_space hs (convexHull_min hsub (convex_convexHull ℝ _) hxs')
    · rw [space_ofFacets hne₀, space_ofFacets hne₁]
      intro y hy
      simp only [F₀, Finset.mem_singleton, Set.iUnion_iUnion_eq_left] at hy
      have hw0 := triW_nonneg_of_mem_convexHull hy 0
      have hw1 := triW_nonneg_of_mem_convexHull hy 1
      have hw2 := triW_nonneg_of_mem_convexHull hy 2
      simp only [triW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        aff2_apply] at hw0 hw1 hw2
      have hy0 : 0 ≤ y 0 := by linarith
      have hy1 : 0 ≤ y 1 := by linarith
      have hysum : y 0 + y 1 ≤ 2 := by linarith
      simp only [Set.mem_iUnion, exists_prop]
      by_cases hs1 : y 0 + y 1 ≤ 1
      · refine ⟨Finset.univ.image (fine2DQ 0),
          Finset.mem_image_of_mem _ (Finset.mem_univ 0),
          mem_convexHull_image_of_weights (fun k ↦ fine2DW 0 k y) ?_
            (sum_fine2DW_eq_one 0 y) (sum_fine2DW_smul_eq 0 y)⟩
        intro i; fin_cases i <;> simp [fine2DW] <;> linarith
      · by_cases hx1 : 1 ≤ y 0
        · refine ⟨Finset.univ.image (fine2DQ 1),
            Finset.mem_image_of_mem _ (Finset.mem_univ 1),
            mem_convexHull_image_of_weights (fun k ↦ fine2DW 1 k y) ?_
              (sum_fine2DW_eq_one 1 y) (sum_fine2DW_smul_eq 1 y)⟩
          intro i; fin_cases i <;> simp [fine2DW] <;> linarith
        · by_cases hy1' : 1 ≤ y 1
          · refine ⟨Finset.univ.image (fine2DQ 2),
              Finset.mem_image_of_mem _ (Finset.mem_univ 2),
              mem_convexHull_image_of_weights (fun k ↦ fine2DW 2 k y) ?_
                (sum_fine2DW_eq_one 2 y) (sum_fine2DW_smul_eq 2 y)⟩
            intro i; fin_cases i <;> simp [fine2DW] <;> linarith
          · refine ⟨Finset.univ.image (fine2DQ 3),
              Finset.mem_image_of_mem _ (Finset.mem_univ 3),
              mem_convexHull_image_of_weights (fun k ↦ fine2DW 3 k y) ?_
                (sum_fine2DW_eq_one 3 y) (sum_fine2DW_smul_eq 3 y)⟩
            intro i; fin_cases i <;> simp [fine2DW] <;> linarith
  have hrefMid : refinedMidpoints R₁ = midpointsZ2.image p2Z := by
    rw [refinedMidpoints_def, refinedEdges_singleton,
      powersetCard_image_of_injective p2Z_injective, Finset.image_image]
    calc (VcoarseZ2.powersetCard 2).image (edgeMidpoint ∘ fun e ↦ e.image p2Z)
        = (VcoarseZ2.powersetCard 2).image (p2Z ∘ midpointZ2) := by
          refine Finset.image_congr fun eZ heZ ↦ ?_
          exact edgeMidpoint_image_p2Z eZ (hmidDiv eZ heZ)
      _ = ((VcoarseZ2.powersetCard 2).image midpointZ2).image p2Z :=
          Finset.image_image.symm
      _ = midpointsZ2.image p2Z := by rw [hmidEq]
  have hV₁_union : V₁ = V₀ ∪ refinedMidpoints R₁ := by
    rw [hrefMid, ← Finset.image_union]
    rfl
  have hV₀_face : V₀ ∈ K₀.faces := by
    rw [← hT₀_eq]
    exact mem_ofFacets_faces.mpr ⟨hne₀ T₀ (by simp [F₀]), T₀, by simp [F₀], Finset.Subset.rfl⟩
  have hall_change : changedNodalVertices K₀ K₁ V₀ = V₀ := by
    rw [changedNodalVertices_eq_filter]
    refine Finset.filter_eq_self.mpr fun v hv ↦ ?_
    have herase : (V₀.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv, hV₀_card]
      decide
    obtain ⟨w, hw⟩ := herase
    obtain ⟨hwv, hwV⟩ := Finset.mem_erase.mp hw
    have he_sub : ({v, w} : Finset _) ⊆ V₀ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzw
      · exact hv
      · rw [Finset.mem_singleton.mp hzw]; exact hwV
    have hec : ({v, w} : Finset _).card = 2 := Finset.card_pair hwv.symm
    have hef : ({v, w} : Finset _) ∈ K₀.faces :=
      K₀.down_closed hV₀_face he_sub (by simp)
    have hm_R₁ : edgeMidpoint ({v, w} : Finset _) ∈ refinedMidpoints R₁ :=
      mem_refinedMidpoints.mpr ⟨{v, w}, mem_refinedEdges.mpr ⟨V₀, by simp [R₁], he_sub, hec⟩, rfl⟩
    have hm_fine : edgeMidpoint ({v, w} : Finset _) ∈ K₁.vertices := by
      rw [← hverts₁, hV₁_union, Finset.coe_union]
      exact Or.inr (Finset.mem_coe.mpr hm_R₁)
    have hmv : edgeMidpoint ({v, w} : Finset _) ≠ v := by
      intro hmv
      apply edgeMidpoint_notMem_vertices hef hec
      rw [← hverts₀, Finset.mem_coe]
      rwa [hmv]
    intro heq
    have h1 := congr_fun heq (edgeMidpoint ({v, w} : Finset _))
    rw [nodalP1Basis_ne_of_mem_vertices hm_fine hmv,
      nodalP1Basis_edgeMidpoint_of_mem hef hec (by simp)] at h1
    norm_num at h1
  have hmid_card : (refinedMidpoints R₁).card = 3 := by
    rw [hrefMid, Finset.card_image_of_injective _ p2Z_injective]
    decide
  have hchanged_card : (changedNodalVertices K₀ K₁ V₀).card = 3 := by
    rw [hall_change, hV₀_card]
  exact ⟨K₀, K₁, V₀, V₁, R₁, hverts₀, hverts₁, hspace, hnested,
    fun T hT ↦ by rw [Finset.mem_singleton.mp hT]; exact ⟨hV₀_face, hV₀_card⟩,
    by rw [hV₁_union, Finset.coe_union], hchanged_card, hmid_card, by omega⟩

end Witness2D

end Geometry.SimplicialComplex
