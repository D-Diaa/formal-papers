module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import TauCeti.LinearAlgebra.Projectivization.AffineChart

/-!
# Standard Affine Chart Embeddings, Collinearity Preservation, and Cartesian Boxes

This module develops standard affine chart embeddings of coordinate spaces into projective space
over arbitrary division rings and fields, dot-product incidence formulas in standard affine charts,
the exact equivalence between projective collinearity and affine collinearity in every chart and
dimension, and sharp cardinality bounds for collinear subsets of finite Cartesian boxes:

1. **Standard affine chart embeddings**: `Projectivization.affineChartEmbedding K i` embeds
   `Fin n → K` into `ℙ K (Fin (n + 1) → K)` over any division ring `K` by inserting `1` in the
   `i`-th homogeneous coordinate, agreeing over fields with `(Projectivization.affineChart i).symm`
   and mapping onto `Projectivization.affineOpen i`. For `n = 3`,
   `Projectivization.tupleChartEmbedding K i` specializes this embedding to `K × K × K` in
   `ℙ K (Fin 4 → K)`.
2. **Dot-product incidence formulas in charts**: over any field `F`, projective orthogonality
   `Projectivization.orthogonal` between `affineChartEmbedding F i x` and
   `affineChartEmbedding F j y` reduces to vanishing of the homogeneous dot product, yielding
   explicit affine point-plane incidence equations in charts `(0, 2)` and `(0, 3)` of
   `ℙ F (Fin 4 → F)`.
3. **Projective and affine collinearity equivalence**: over any division ring `K`, a subset
   `S₀ ⊆ Fin n → K` (respectively `S₀ ⊆ K × K × K`) is affinely collinear (`Collinear K S₀`) if
   and only if its image under `affineChartEmbedding K i` (respectively `tupleChartEmbedding K i`)
   is projectively collinear (`Projectivization.IsCollinear`), accompanied by nontrivial positive
   and negative rational witnesses.
4. **Collinear subsets of finite Cartesian boxes**: over any division ring `K`, any affinely
   collinear finite subset `L₀` of a Cartesian box `Fintype.piFinset A` over a nonempty finite
   index type has cardinality at most `Finset.univ.sup fun j ↦ #(A j)`; in `K × K × K`, any
   collinear subset of `A ×ˢ B ×ˢ C` has cardinality at most `max (#A) (max (#B) (#C))`, and this
   bound is attained along each coordinate axis whenever the remaining factors are nonempty.

## Main declarations

- `Projectivization.affineChartEmbedding`, `Projectivization.affineChartEmbedding_def`,
  `Projectivization.affineChartEmbedding_apply`,
  `Projectivization.affineChartEmbedding_eq_affineChart_symm`,
  `Projectivization.mem_affineOpen_affineChartEmbedding`,
  `Projectivization.affineChart_affineChartEmbedding`,
  `Projectivization.affineChartEmbedding_affineChart`,
  `Projectivization.range_affineChartEmbedding`, `Projectivization.affineChartEmbedding_zero`:
  bundled standard affine chart embeddings `(Fin n → K) ↪ ℙ K (Fin (n + 1) → K)` and chart API.
- `Projectivization.tupleChartEmbedding`, `Projectivization.tupleChartEmbedding_def`,
  `Projectivization.tupleChartEmbedding_apply`,
  `Projectivization.mem_affineOpen_tupleChartEmbedding`,
  `Projectivization.range_tupleChartEmbedding`,
  `Projectivization.card_product_map_tupleChartEmbedding`: triple affine chart embeddings
  `(K × K × K) ↪ ℙ K (Fin 4 → K)` and Cartesian-product cardinality preservation.
- `Projectivization.orthogonal_affineChartEmbedding_iff`,
  `Projectivization.orthogonal_tupleChartEmbedding_zero_two_iff`,
  `Projectivization.orthogonal_tupleChartEmbedding_zero_three_iff`,
  `Projectivization.exists_orthogonal_tupleChartEmbedding_zero_two_rat`,
  `Projectivization.exists_not_orthogonal_tupleChartEmbedding_zero_two_rat`: dot-product incidence
  criteria in standard affine charts and rational witnesses.
- `Projectivization.isCollinear_image_affineChartEmbedding_iff`,
  `Projectivization.isCollinear_image_tupleChartEmbedding_iff`,
  `Projectivization.exists_collinear_fin_two_rat`,
  `Projectivization.exists_not_collinear_fin_two_rat`,
  `Projectivization.exists_collinear_triple_rat`,
  `Projectivization.exists_not_collinear_triple_rat`: exact equivalence between projective
  collinearity in charts and affine collinearity, with rational witnesses.
- `Collinear.card_le_sup_of_subset_piFinset`, `Collinear.card_le_max_of_subset_product`,
  `exists_collinear_subset_product_card_eq_left`,
  `exists_collinear_subset_product_card_eq_mid`,
  `exists_collinear_subset_product_card_eq_right`: sharp cardinality bounds for collinear subsets
  of finite Cartesian boxes over arbitrary division rings.
-/

@[expose] public section

open Set
open scoped Finset LinearAlgebra.Projectivization

/-! ### Internal linear helpers for coordinate insertion and triple equivalences -/

private def insertZeroLinear (K : Type*) [Semiring K] {n : ℕ} (i : Fin (n + 1)) :
    (Fin n → K) →ₗ[K] Fin (n + 1) → K where
  toFun v := Fin.insertNth (α := fun _ ↦ K) i 0 v
  map_add' u v := by
    ext l
    refine i.succAboveCases ?_ (fun j ↦ ?_) l <;> simp
  map_smul' c v := by
    ext l
    refine i.succAboveCases ?_ (fun j ↦ ?_) l <;> simp

private theorem insertZeroLinear_injective (K : Type*) [Semiring K] {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (insertZeroLinear K i) := by
  intro u v h
  ext j
  simpa [insertZeroLinear] using congr_fun h (i.succAbove j)

private def tupleFin3LinearEquiv (K : Type*) [Semiring K] :
    (K × K × K) ≃ₗ[K] Fin 3 → K where
  toFun x := ![x.1, x.2.1, x.2.2]
  map_add' _ _ := by
    ext j
    fin_cases j <;> rfl
  map_smul' _ _ := by
    ext j
    fin_cases j <;> rfl
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv _ := by
    ext j
    fin_cases j <;> rfl

private theorem collinear_image_of_linearEquiv {K V₁ V₂ : Type*} [DivisionRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (e : V₁ ≃ₗ[K] V₂) {S : Set V₁} (hS : Collinear K S) :
    Collinear K (e '' S) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hS ⊢
  obtain ⟨p₀, v, hv⟩ := hS
  refine ⟨e p₀, e v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by simp [vadd_eq_add]⟩

private theorem collinear_image_linearEquiv_iff {K V₁ V₂ : Type*} [DivisionRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (e : V₁ ≃ₗ[K] V₂) (S : Set V₁) :
    Collinear K (e '' S) ↔ Collinear K S :=
  ⟨fun h ↦ by simpa [Set.image_image] using collinear_image_of_linearEquiv e.symm h,
    collinear_image_of_linearEquiv e⟩

namespace Projectivization

/-! ### Standard affine chart embeddings and triple chart embeddings -/

/-- The standard affine chart embedding `(Fin n → K) ↪ ℙ K (Fin (n + 1) → K)` at coordinate `i`
over a division ring `K`, sending `z` to `[Fin.insertNth i 1 z]`. -/
def affineChartEmbedding (K : Type*) [DivisionRing K] {n : ℕ} (i : Fin (n + 1)) :
    (Fin n → K) ↪ ℙ K (Fin (n + 1) → K) where
  toFun z := mk K (Fin.insertNth (α := fun _ ↦ K) i 1 z) (Fin.insertNth_one_ne_zero i z)
  inj' x y h := by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h
    have ha1 : a = 1 := by simpa using congr_fun ha i
    ext j
    simpa [ha1] using (congr_fun ha (i.succAbove j)).symm

/-- Definitional unfolding of `Projectivization.affineChartEmbedding`. -/
theorem affineChartEmbedding_def (K : Type*) [DivisionRing K] {n : ℕ} (i : Fin (n + 1)) :
    affineChartEmbedding K i =
      { toFun := fun z ↦
          mk K (Fin.insertNth (α := fun _ ↦ K) i 1 z) (Fin.insertNth_one_ne_zero i z)
        inj' := (affineChartEmbedding K i).inj' } :=
  rfl

/-- Evaluation of `Projectivization.affineChartEmbedding` in homogeneous coordinates. -/
@[simp, grind =]
theorem affineChartEmbedding_apply (K : Type*) [DivisionRing K] {n : ℕ}
    (i : Fin (n + 1)) (z : Fin n → K) :
    affineChartEmbedding K i z =
      mk K (Fin.insertNth (α := fun _ ↦ K) i 1 z) (Fin.insertNth_one_ne_zero i z) :=
  rfl

/-- Over a field `K`, `Projectivization.affineChartEmbedding K i` agrees pointwise with the inverse
of the standard affine chart `Projectivization.affineChart i`. -/
theorem affineChartEmbedding_eq_affineChart_symm {K : Type*} [Field K] {n : ℕ}
    (i : Fin (n + 1)) (z : Fin n → K) :
    affineChartEmbedding K i z = (affineChart i).symm z := by
  rw [affineChartEmbedding_apply, affineChart_symm_apply]

/-- Every point in the image of `Projectivization.affineChartEmbedding K i` lies in the standard
affine open `Projectivization.affineOpen i`. -/
theorem mem_affineOpen_affineChartEmbedding {K : Type*} [DivisionRing K] {n : ℕ}
    (i : Fin (n + 1)) (z : Fin n → K) :
    affineChartEmbedding K i z ∈ affineOpen i := by
  simp

/-- Over a field `K`, applying `Projectivization.affineChart i` is a left inverse to
`Projectivization.affineChartEmbedding K i`. -/
theorem affineChart_affineChartEmbedding {K : Type*} [Field K] {n : ℕ}
    (i : Fin (n + 1)) (z : Fin n → K) :
    affineChart i (affineChartEmbedding K i z) = z := by
  rw [affineChartEmbedding_eq_affineChart_symm]
  exact (affineChart i).right_inv (by simp)

/-- Over a field `K`, `Projectivization.affineChartEmbedding K i` recovers any point `x` lying in
`Projectivization.affineOpen i` from its affine coordinates `Projectivization.affineChart i x`. -/
theorem affineChartEmbedding_affineChart {K : Type*} [Field K] {n : ℕ}
    {i : Fin (n + 1)} {x : ℙ K (Fin (n + 1) → K)} (hx : x ∈ affineOpen i) :
    affineChartEmbedding K i (affineChart i x) = x := by
  rw [affineChartEmbedding_eq_affineChart_symm]
  exact (affineChart i).left_inv (by rwa [affineChart_source])

/-- Over any division ring `K`, the range of `Projectivization.affineChartEmbedding K i` is the
standard affine open `Projectivization.affineOpen i`. -/
@[simp]
theorem range_affineChartEmbedding {K : Type*} [DivisionRing K] {n : ℕ} (i : Fin (n + 1)) :
    Set.range (affineChartEmbedding K i) = affineOpen i := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    exact mem_affineOpen_affineChartEmbedding i z
  · induction x using ind with | h v hv =>
    rw [mk_mem_affineOpen_iff] at hx
    refine ⟨fun j ↦ (v i)⁻¹ * v (i.succAbove j), ?_⟩
    rw [affineChartEmbedding_apply, mk_eq_mk_iff']
    refine ⟨(v i)⁻¹, ?_⟩
    ext l
    refine i.succAboveCases ?_ (fun j ↦ ?_) l
    · simp [inv_mul_cancel₀ hx]
    · simp

/-- The standard affine chart embedding at `i` sends `0` to the `i`-th coordinate point `[eᵢ]`. -/
theorem affineChartEmbedding_zero {K : Type*} [DivisionRing K] {n : ℕ} (i : Fin (n + 1)) :
    affineChartEmbedding K i 0 = mk K (Pi.single i 1) (by simp) := by
  rw [affineChartEmbedding_apply]
  congr 1
  ext l
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩ <;> simp

/-- The standard affine chart embedding `(K × K × K) ↪ ℙ K (Fin 4 → K)` of three-space into
projective three-space at coordinate `i : Fin 4` over a division ring `K`. -/
def tupleChartEmbedding (K : Type*) [DivisionRing K] (i : Fin 4) :
    (K × K × K) ↪ ℙ K (Fin 4 → K) where
  toFun x := affineChartEmbedding K i ![x.1, x.2.1, x.2.2]
  inj' _ _ h := by
    have hxy := (affineChartEmbedding K i).injective h
    exact Prod.ext (congr_fun hxy 0) (Prod.ext (congr_fun hxy 1) (congr_fun hxy 2))

/-- Definitional unfolding of `Projectivization.tupleChartEmbedding`. -/
theorem tupleChartEmbedding_def (K : Type*) [DivisionRing K] (i : Fin 4) :
    tupleChartEmbedding K i =
      { toFun := fun x ↦ affineChartEmbedding K i ![x.1, x.2.1, x.2.2]
        inj' := (tupleChartEmbedding K i).inj' } :=
  rfl

/-- Evaluation of `Projectivization.tupleChartEmbedding` via `affineChartEmbedding`. -/
@[simp, grind =]
theorem tupleChartEmbedding_apply (K : Type*) [DivisionRing K] (i : Fin 4) (x : K × K × K) :
    tupleChartEmbedding K i x = affineChartEmbedding K i ![x.1, x.2.1, x.2.2] :=
  rfl

/-- Every point in the image of `Projectivization.tupleChartEmbedding K i` lies in
`Projectivization.affineOpen i`. -/
theorem mem_affineOpen_tupleChartEmbedding {K : Type*} [DivisionRing K]
    (i : Fin 4) (x : K × K × K) :
    tupleChartEmbedding K i x ∈ affineOpen i := by
  simp

/-- Over any division ring `K`, the range of `Projectivization.tupleChartEmbedding K i` is
`Projectivization.affineOpen i`. -/
@[simp]
theorem range_tupleChartEmbedding {K : Type*} [DivisionRing K] (i : Fin 4) :
    Set.range (tupleChartEmbedding K i) = affineOpen i := by
  have hcomp : (tupleChartEmbedding K i : (K × K × K) → ℙ K (Fin 4 → K)) =
      affineChartEmbedding K i ∘ tupleFin3LinearEquiv K := rfl
  rw [hcomp, Set.range_comp, (tupleFin3LinearEquiv K).surjective.range_eq, Set.image_univ,
    range_affineChartEmbedding]

/-- Mapping a finite Cartesian box `A ×ˢ B ×ˢ C` into `ℙ K (Fin 4 → K)` along
`Projectivization.tupleChartEmbedding K i` preserves its product cardinality `#A * #B * #C`. -/
@[grind =]
theorem card_product_map_tupleChartEmbedding {K : Type*} [DivisionRing K]
    (i : Fin 4) (A B C : Finset K) :
    #((A ×ˢ B ×ˢ C).map (tupleChartEmbedding K i)) = #A * #B * #C := by
  rw [Finset.card_map, Finset.card_product, Finset.card_product, Nat.mul_assoc]

/-! ### Dot-product incidence formulas in standard affine charts -/

/-- Over a field `F`, two points given in standard affine charts `i` and `j` are projectively
orthogonal if and only if the dot product of their normalized homogeneous coordinate vectors
`Fin.insertNth i 1 x` and `Fin.insertNth j 1 y` vanishes. -/
theorem orthogonal_affineChartEmbedding_iff {F : Type*} [Field F] {n : ℕ}
    (i j : Fin (n + 1)) (x y : Fin n → F) :
    (affineChartEmbedding F i x).orthogonal (affineChartEmbedding F j y) ↔
      Fin.insertNth (α := fun _ ↦ F) i 1 x ⬝ᵥ Fin.insertNth (α := fun _ ↦ F) j 1 y = 0 := by
  rw [affineChartEmbedding_apply, affineChartEmbedding_apply, orthogonal_mk]

/-- Point-plane incidence formula between chart `0` and chart `2` in `ℙ F (Fin 4 → F)`:
`[1, a₁, a₂, a₃]` and `[b₁, b₂, 1, b₃]` are orthogonal iff `b₁ + a₁ * b₂ + a₂ + a₃ * b₃ = 0`. -/
theorem orthogonal_tupleChartEmbedding_zero_two_iff {F : Type*} [Field F] (a b : F × F × F) :
    (tupleChartEmbedding F 0 a).orthogonal (tupleChartEmbedding F 2 b) ↔
      b.1 + a.1 * b.2.1 + a.2.1 + a.2.2 * b.2.2 = 0 := by
  rw [tupleChartEmbedding_apply, tupleChartEmbedding_apply, orthogonal_affineChartEmbedding_iff,
    dotProduct, Fin.sum_univ_four]
  have h0 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![a.1, a.2.1, a.2.2] 0 *
      Fin.insertNth (α := fun _ ↦ F) 2 1 ![b.1, b.2.1, b.2.2] 0 = b.1 := by
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_below (by decide : (0 : Fin 4) < 2)]
    simp
  have h1 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![a.1, a.2.1, a.2.2] 1 *
      Fin.insertNth (α := fun _ ↦ F) 2 1 ![b.1, b.2.1, b.2.2] 1 = a.1 * b.2.1 := by
    rw [Fin.insertNth_apply_above (by decide : (0 : Fin 4) < 1),
      Fin.insertNth_apply_below (by decide : (1 : Fin 4) < 2)]
    rfl
  have h2 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![a.1, a.2.1, a.2.2] 2 *
      Fin.insertNth (α := fun _ ↦ F) 2 1 ![b.1, b.2.1, b.2.2] 2 = a.2.1 := by
    rw [Fin.insertNth_apply_above (by decide : (0 : Fin 4) < 2), Fin.insertNth_apply_same]
    simp
  have h3 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![a.1, a.2.1, a.2.2] 3 *
      Fin.insertNth (α := fun _ ↦ F) 2 1 ![b.1, b.2.1, b.2.2] 3 = a.2.2 * b.2.2 := by
    rw [Fin.insertNth_apply_above (by decide : (0 : Fin 4) < 3),
      Fin.insertNth_apply_above (by decide : (2 : Fin 4) < 3)]
    rfl
  rw [h0, h1, h2, h3]

/-- Point-plane incidence formula between chart `0` and chart `3` in `ℙ F (Fin 4 → F)`:
`[1, a₁, a₂, a₃]` and `[b₁, b₂, b₃, 1]` are orthogonal iff `b₁ + a₁ * b₂ + a₂ * b₃ + a₃ = 0`. -/
theorem orthogonal_tupleChartEmbedding_zero_three_iff {F : Type*} [Field F] (a b : F × F × F) :
    (tupleChartEmbedding F 0 a).orthogonal (tupleChartEmbedding F 3 b) ↔
      b.1 + a.1 * b.2.1 + a.2.1 * b.2.2 + a.2.2 = 0 := by
  rw [tupleChartEmbedding_apply, tupleChartEmbedding_apply, orthogonal_affineChartEmbedding_iff,
    dotProduct, Fin.sum_univ_four]
  have h0 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![a.1, a.2.1, a.2.2] 0 *
      Fin.insertNth (α := fun _ ↦ F) 3 1 ![b.1, b.2.1, b.2.2] 0 = b.1 := by
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_below (by decide : (0 : Fin 4) < 3)]
    simp
  have h1 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![a.1, a.2.1, a.2.2] 1 *
      Fin.insertNth (α := fun _ ↦ F) 3 1 ![b.1, b.2.1, b.2.2] 1 = a.1 * b.2.1 := by
    rw [Fin.insertNth_apply_above (by decide : (0 : Fin 4) < 1),
      Fin.insertNth_apply_below (by decide : (1 : Fin 4) < 3)]
    rfl
  have h2 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![a.1, a.2.1, a.2.2] 2 *
      Fin.insertNth (α := fun _ ↦ F) 3 1 ![b.1, b.2.1, b.2.2] 2 = a.2.1 * b.2.2 := by
    rw [Fin.insertNth_apply_above (by decide : (0 : Fin 4) < 2),
      Fin.insertNth_apply_below (by decide : (2 : Fin 4) < 3)]
    rfl
  have h3 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![a.1, a.2.1, a.2.2] 3 *
      Fin.insertNth (α := fun _ ↦ F) 3 1 ![b.1, b.2.1, b.2.2] 3 = a.2.2 := by
    rw [Fin.insertNth_apply_above (by decide : (0 : Fin 4) < 3), Fin.insertNth_apply_same]
    simp
  rw [h0, h1, h2, h3]

/-- Positive witness on `ℚ × ℚ × ℚ` for projective orthogonality between charts `0` and `2`. -/
theorem exists_orthogonal_tupleChartEmbedding_zero_two_rat :
    ∃ a b : ℚ × ℚ × ℚ, (tupleChartEmbedding ℚ 0 a).orthogonal (tupleChartEmbedding ℚ 2 b) := by
  refine ⟨(1, -1, 0), (0, 1, 0), ?_⟩
  rw [orthogonal_tupleChartEmbedding_zero_two_iff]
  norm_num

/-- Negative witness on `ℚ × ℚ × ℚ` for projective orthogonality between charts `0` and `2`. -/
theorem exists_not_orthogonal_tupleChartEmbedding_zero_two_rat :
    ∃ a b : ℚ × ℚ × ℚ, ¬ (tupleChartEmbedding ℚ 0 a).orthogonal (tupleChartEmbedding ℚ 2 b) := by
  refine ⟨(0, 0, 0), (1, 0, 0), ?_⟩
  rw [orthogonal_tupleChartEmbedding_zero_two_iff]
  norm_num

/-! ### Equivalence of projective collinearity and affine collinearity -/

/-- Over any division ring `K`, the image of a set `S₀ ⊆ Fin n → K` under the standard affine chart
embedding `Projectivization.affineChartEmbedding K i` is projectively collinear in
`ℙ K (Fin (n + 1) → K)` if and only if `S₀` is affinely collinear over `K`. -/
@[simp]
theorem isCollinear_image_affineChartEmbedding_iff {K : Type*} [DivisionRing K] {n : ℕ}
    (i : Fin (n + 1)) (S₀ : Set (Fin n → K)) :
    IsCollinear (affineChartEmbedding K i '' S₀) ↔ Collinear K S₀ := by
  rcases S₀.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp [collinear_empty]
  refine ⟨fun ⟨M, _, hMdim, hsub⟩ ↦ ?_, fun hcol ↦ ?_⟩
  · set φ₀ : Fin (n + 1) → K := Fin.insertNth (α := fun _ ↦ K) i 1 p₀
    have hφ₀_ne : φ₀ ≠ 0 := Fin.insertNth_one_ne_zero i p₀
    have hφ₀_mem : φ₀ ∈ M.submodule :=
      (Subspace.mem_submodule_iff M hφ₀_ne).2 (hsub ⟨p₀, hp₀, rfl⟩)
    let W₁ : Submodule K (Fin (n + 1) → K) := (vectorSpan K S₀).map (insertZeroLinear K i)
    let W₂ : Submodule K (Fin (n + 1) → K) := K ∙ φ₀
    have hW₁ : W₁ ≤ M.submodule := by
      rw [Submodule.map_le_iff_le_comap, vectorSpan_eq_span_vsub_set_right K hp₀, Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      have hz_mem : Fin.insertNth (α := fun _ ↦ K) i 1 z ∈ M.submodule :=
        (Subspace.mem_submodule_iff M (Fin.insertNth_one_ne_zero i z)).2 (hsub ⟨z, hz, rfl⟩)
      have hdiff : insertZeroLinear K i (z -ᵥ p₀) =
          Fin.insertNth (α := fun _ ↦ K) i 1 z - φ₀ := by
        ext l
        refine i.succAboveCases ?_ (fun j ↦ ?_) l <;> simp [φ₀, insertZeroLinear, vsub_eq_sub]
      rw [SetLike.mem_coe, Submodule.mem_comap, hdiff]
      exact M.submodule.sub_mem hz_mem hφ₀_mem
    have hW₂ : W₂ ≤ M.submodule := (Submodule.span_singleton_le_iff_mem φ₀ M.submodule).2 hφ₀_mem
    have hdisj : W₁ ⊓ W₂ = ⊥ := by
      rw [eq_bot_iff]
      rintro w ⟨hw₁, hw₂⟩
      obtain ⟨u, _, rfl⟩ := Submodule.mem_map.1 hw₁
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw₂
      have hc0 : c = 0 := by simpa [φ₀, insertZeroLinear] using congr_fun hc i
      simp [← hc, hc0]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hφ₀_ne] at hsup
    have hle : Module.finrank K ↥(W₁ ⊔ W₂) ≤ Module.finrank K M.submodule :=
      Submodule.finrank_mono (sup_le hW₁ hW₂)
    have hW₁_dim : Module.finrank K W₁ ≤ 1 := by omega
    have heq : Module.finrank K (vectorSpan K S₀) = Module.finrank K W₁ :=
      (Submodule.equivMapOfInjective (insertZeroLinear K i)
        (insertZeroLinear_injective K i) (vectorSpan K S₀)).finrank_eq
    rw [collinear_iff_finrank_le_one, heq]
    exact hW₁_dim
  · obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₀).1 hcol
    set φ₀ : Fin (n + 1) → K := Fin.insertNth (α := fun _ ↦ K) i 1 p₀
    set w : Fin (n + 1) → K := insertZeroLinear K i v
    refine ⟨(Submodule.span K (Set.range ![φ₀, w])).projectivization, ?_, ?_, ?_⟩
    · rw [Subspace.submodule.apply_symm_apply]
      exact Module.Finite.span_of_finite K (Set.toFinite _)
    · rw [Subspace.submodule.apply_symm_apply]
      exact (finrank_range_le_card ![φ₀, w]).trans (by simp)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨r, rfl⟩ := hv z hz
      rw [affineChartEmbedding_apply, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
      have hdecomp : Fin.insertNth (α := fun _ ↦ K) i 1 (r • v +ᵥ p₀) = r • w + φ₀ := by
        ext l
        refine i.succAboveCases ?_ (fun j ↦ ?_) l <;> simp [φ₀, w, insertZeroLinear, vadd_eq_add]
      rw [hdecomp]
      exact add_mem (Submodule.smul_mem _ r (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.subset_span ⟨0, rfl⟩)

/-- Over any division ring `K`, the image of a set `S₀ ⊆ K × K × K` under
`Projectivization.tupleChartEmbedding K i` is projectively collinear in `ℙ K (Fin 4 → K)` if and
only if `S₀` is affinely collinear over `K`. -/
@[simp]
theorem isCollinear_image_tupleChartEmbedding_iff {K : Type*} [DivisionRing K]
    (i : Fin 4) (S₀ : Set (K × K × K)) :
    IsCollinear (tupleChartEmbedding K i '' S₀) ↔ Collinear K S₀ := by
  have himg : tupleChartEmbedding K i '' S₀ =
      affineChartEmbedding K i '' (tupleFin3LinearEquiv K '' S₀) := by
    rw [← Set.image_comp]
    rfl
  rw [himg, isCollinear_image_affineChartEmbedding_iff,
    collinear_image_linearEquiv_iff (tupleFin3LinearEquiv K)]

/-- Nontrivial positive witness on `Fin 2 → ℚ` exhibiting three pairwise distinct collinear points
whose image under `Projectivization.affineChartEmbedding ℚ 0` is projectively collinear. -/
theorem exists_collinear_fin_two_rat :
    ∃ p₁ p₂ p₃ : Fin 2 → ℚ,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        Collinear ℚ ({p₁, p₂, p₃} : Set (Fin 2 → ℚ)) ∧
        IsCollinear (affineChartEmbedding ℚ 0 '' ({p₁, p₂, p₃} : Set (Fin 2 → ℚ))) := by
  refine ⟨![0, 0], ![1, 1], ![2, 2], ?_, ?_, ?_, ?_⟩
  · intro h
    have := congr_fun h 0
    norm_num at this
  · intro h
    have := congr_fun h 0
    norm_num at this
  · intro h
    have := congr_fun h 0
    norm_num at this
  · have hcol : Collinear ℚ ({![0, 0], ![1, 1], ![2, 2]} : Set (Fin 2 → ℚ)) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨![0, 0], ![1, 1], ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by ext j; fin_cases j <;> norm_num⟩
      · exact ⟨1, by ext j; fin_cases j <;> norm_num⟩
      · exact ⟨2, by ext j; fin_cases j <;> norm_num⟩
    exact ⟨hcol, (isCollinear_image_affineChartEmbedding_iff 0 _).2 hcol⟩

/-- Nontrivial negative witness on `Fin 2 → ℚ` exhibiting three non-collinear points whose image
under `Projectivization.affineChartEmbedding ℚ 0` is not projectively collinear. -/
theorem exists_not_collinear_fin_two_rat :
    ∃ S₀ : Set (Fin 2 → ℚ),
      ¬ Collinear ℚ S₀ ∧ ¬ IsCollinear (affineChartEmbedding ℚ 0 '' S₀) := by
  refine ⟨{![0, 0], ![1, 0], ![0, 1]}, ?_⟩
  have hncol : ¬ Collinear ℚ ({![0, 0], ![1, 0], ![0, 1]} : Set (Fin 2 → ℚ)) := by
    intro hcol
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := ![0, 0]) (by simp)).1 hcol
    obtain ⟨r₁, hr₁⟩ := hv ![1, 0] (by simp)
    obtain ⟨r₂, hr₂⟩ := hv ![0, 1] (by simp)
    have hr₁0 : 1 = r₁ * v 0 := by simpa [vadd_eq_add] using congr_fun hr₁ 0
    have hr₁1 : 0 = r₁ * v 1 := by simpa [vadd_eq_add] using congr_fun hr₁ 1
    have hr₂1 : 1 = r₂ * v 1 := by simpa [vadd_eq_add] using congr_fun hr₂ 1
    have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ by simp [h0] at hr₁0
    have hv1 : v 1 = 0 := (mul_eq_zero.1 hr₁1.symm).resolve_left hr₁_ne
    simp [hv1] at hr₂1
  exact ⟨hncol, mt (isCollinear_image_affineChartEmbedding_iff 0 _).1 hncol⟩

/-- Nontrivial positive witness on `ℚ × ℚ × ℚ` exhibiting three pairwise distinct collinear points
whose image under `Projectivization.tupleChartEmbedding ℚ 0` is projectively collinear. -/
theorem exists_collinear_triple_rat :
    ∃ p₁ p₂ p₃ : ℚ × ℚ × ℚ,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        Collinear ℚ ({p₁, p₂, p₃} : Set (ℚ × ℚ × ℚ)) ∧
        IsCollinear (tupleChartEmbedding ℚ 0 '' ({p₁, p₂, p₃} : Set (ℚ × ℚ × ℚ))) := by
  refine ⟨(0, 0, 0), (1, 1, 1), (2, 2, 2), by decide, by decide, by decide, ?_⟩
  have hcol : Collinear ℚ ({((0 : ℚ), (0 : ℚ), (0 : ℚ)), (1, 1, 1), (2, 2, 2)} :
      Set (ℚ × ℚ × ℚ)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(0, 0, 0), (1, 1, 1), ?_⟩
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by norm_num [vadd_eq_add]⟩
    · exact ⟨1, by norm_num [vadd_eq_add]⟩
    · exact ⟨2, by norm_num [vadd_eq_add]⟩
  exact ⟨hcol, (isCollinear_image_tupleChartEmbedding_iff 0 _).2 hcol⟩

/-- Nontrivial negative witness on `ℚ × ℚ × ℚ` exhibiting three non-collinear points whose image
under `Projectivization.tupleChartEmbedding ℚ 0` is not projectively collinear. -/
theorem exists_not_collinear_triple_rat :
    ∃ S₀ : Set (ℚ × ℚ × ℚ),
      ¬ Collinear ℚ S₀ ∧ ¬ IsCollinear (tupleChartEmbedding ℚ 0 '' S₀) := by
  refine ⟨{(0, 0, 0), (1, 0, 0), (0, 1, 0)}, ?_⟩
  have hncol : ¬ Collinear ℚ ({((0 : ℚ), (0 : ℚ), (0 : ℚ)), (1, 0, 0), (0, 1, 0)} :
      Set (ℚ × ℚ × ℚ)) := by
    intro hcol
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := ((0 : ℚ), (0 : ℚ), (0 : ℚ))) (by simp)).1 hcol
    obtain ⟨r₁, hr₁⟩ := hv (1, 0, 0) (by simp)
    obtain ⟨r₂, hr₂⟩ := hv (0, 1, 0) (by simp)
    have hr₁0 : (1 : ℚ) = r₁ * v.1 := by simpa [vadd_eq_add] using congrArg Prod.fst hr₁
    have hr₁1 : (0 : ℚ) = r₁ * v.2.1 := by
      simpa [vadd_eq_add] using congrArg (Prod.fst ∘ Prod.snd) hr₁
    have hr₂1 : (1 : ℚ) = r₂ * v.2.1 := by
      simpa [vadd_eq_add] using congrArg (Prod.fst ∘ Prod.snd) hr₂
    have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ by simp [h0] at hr₁0
    have hv1 : v.2.1 = 0 := (mul_eq_zero.1 hr₁1.symm).resolve_left hr₁_ne
    simp [hv1] at hr₂1
  exact ⟨hncol, mt (isCollinear_image_tupleChartEmbedding_iff 0 _).1 hncol⟩

end Projectivization

/-! ### Affine collinearity bounds in finite Cartesian boxes -/

/-- Over any division ring `K` and nonempty finite index type `ι`, any affinely collinear finite
subset `L₀` of the Cartesian box `Fintype.piFinset A` has cardinality at most
`Finset.univ.sup fun j ↦ #(A j)`. -/
theorem Collinear.card_le_sup_of_subset_piFinset {K ι : Type*} [DivisionRing K]
    [DecidableEq ι] [Fintype ι] [Nonempty ι] {A : ι → Finset K} {L₀ : Finset (ι → K)}
    (hcol : Collinear K (L₀ : Set (ι → K))) (hsub : L₀ ⊆ Fintype.piFinset A) :
    #L₀ ≤ Finset.univ.sup fun j ↦ #(A j) := by
  rcases le_or_gt (#L₀) 1 with hle | hgt
  · rcases L₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · obtain ⟨j₀⟩ := ‹Nonempty ι›
      have hx₀j₀ : x₀ j₀ ∈ A j₀ := Fintype.mem_piFinset.1 (hsub hx₀) j₀
      have hpos : 1 ≤ #(A j₀) := Finset.one_le_card.2 ⟨x₀ j₀, hx₀j₀⟩
      exact hle.trans (hpos.trans (Finset.le_sup (f := fun j ↦ #(A j)) (Finset.mem_univ j₀)))
  · obtain ⟨p₀, hp₀, p₁, hp₁, hp₀₁⟩ := Finset.one_lt_card.1 hgt
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.2 hp₀)).1 hcol
    have hv_ne : v ≠ 0 := by
      rintro rfl
      obtain ⟨r, hr⟩ := hv p₁ (Finset.mem_coe.2 hp₁)
      simp [vadd_eq_add] at hr
      exact hp₀₁ hr.symm
    obtain ⟨j₀, hvj₀⟩ := Function.ne_iff.1 hv_ne
    have hmaps : Set.MapsTo (fun p : ι → K ↦ p j₀) L₀ (A j₀) :=
      fun p hp ↦ Fintype.mem_piFinset.1 (hsub hp) j₀
    have hinj : Set.InjOn (fun p : ι → K ↦ p j₀) L₀ := by
      intro x hx y hy hxy
      obtain ⟨rx, rfl⟩ := hv x hx
      obtain ⟨ry, rfl⟩ := hv y hy
      have hmul : rx * v j₀ = ry * v j₀ := by
        simpa [vadd_eq_add] using hxy
      rw [mul_right_cancel₀ hvj₀ hmul]
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
      (Finset.le_sup (f := fun j ↦ #(A j)) (Finset.mem_univ j₀))

/-- Over any division ring `K`, any affinely collinear finite subset `L₀` of a three-dimensional
Cartesian box `A ×ˢ B ×ˢ C` in `K × K × K` has cardinality at most `max (#A) (max (#B) (#C))`. -/
theorem Collinear.card_le_max_of_subset_product {K : Type*} [DivisionRing K]
    {A B C : Finset K} {L₀ : Finset (K × K × K)}
    (hcol : Collinear K (L₀ : Set (K × K × K))) (hsub : L₀ ⊆ A ×ˢ B ×ˢ C) :
    #L₀ ≤ max (#A) (max (#B) (#C)) := by
  let L₀' : Finset (Fin 3 → K) := L₀.map (tupleFin3LinearEquiv K).toEquiv.toEmbedding
  have hcol' : Collinear K (L₀' : Set (Fin 3 → K)) := by
    rw [Finset.coe_map]
    exact (collinear_image_linearEquiv_iff (tupleFin3LinearEquiv K) _).2 hcol
  have hsub' : L₀' ⊆ Fintype.piFinset ![A, B, C] := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hf
    obtain ⟨hxA, hxB, hxC⟩ : x.1 ∈ A ∧ x.2.1 ∈ B ∧ x.2.2 ∈ C := by
      simpa [Finset.mem_product] using hsub hx
    rw [Fintype.mem_piFinset]
    intro j
    fin_cases j <;> simpa [tupleFin3LinearEquiv]
  rw [← Finset.card_map (tupleFin3LinearEquiv K).toEquiv.toEmbedding]
  refine (hcol'.card_le_sup_of_subset_piFinset hsub').trans (Finset.sup_le fun j _ ↦ ?_)
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

/-- Sharpness along the first coordinate axis: whenever `B` and `C` are nonempty, the Cartesian
box `A ×ˢ B ×ˢ C` contains an affinely collinear subset `L₀` of cardinality `#A`. -/
theorem exists_collinear_subset_product_card_eq_left {K : Type*} [DivisionRing K]
    (A : Finset K) {B C : Finset K} (hB : B.Nonempty) (hC : C.Nonempty) :
    ∃ L₀ : Finset (K × K × K),
      L₀ ⊆ A ×ˢ B ×ˢ C ∧ Collinear K (L₀ : Set (K × K × K)) ∧ #L₀ = #A := by
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨c₀, hc₀⟩ := hC
  let emb : K ↪ K × K × K := ⟨fun a ↦ (a, b₀, c₀), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  refine ⟨A.map emb, ?_, ?_, Finset.card_map emb⟩
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
    exact Finset.mk_mem_product ha (Finset.mk_mem_product hb₀ hc₀)
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(0, b₀, c₀), (1, 0, 0), ?_⟩
    rintro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
    exact ⟨a, by change (a, b₀, c₀) = _; simp⟩

/-- Sharpness along the second coordinate axis: whenever `A` and `C` are nonempty, the Cartesian
box `A ×ˢ B ×ˢ C` contains an affinely collinear subset `L₀` of cardinality `#B`. -/
theorem exists_collinear_subset_product_card_eq_mid {K : Type*} [DivisionRing K]
    {A : Finset K} (B : Finset K) {C : Finset K} (hA : A.Nonempty) (hC : C.Nonempty) :
    ∃ L₀ : Finset (K × K × K),
      L₀ ⊆ A ×ˢ B ×ˢ C ∧ Collinear K (L₀ : Set (K × K × K)) ∧ #L₀ = #B := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨c₀, hc₀⟩ := hC
  let emb : K ↪ K × K × K :=
    ⟨fun b ↦ (a₀, b, c₀), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1⟩
  refine ⟨B.map emb, ?_, ?_, Finset.card_map emb⟩
  · intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hp
    exact Finset.mk_mem_product ha₀ (Finset.mk_mem_product hb hc₀)
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(a₀, 0, c₀), (0, 1, 0), ?_⟩
    rintro p hp
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
    exact ⟨b, by change (a₀, b, c₀) = _; simp⟩

/-- Sharpness along the third coordinate axis: whenever `A` and `B` are nonempty, the Cartesian
box `A ×ˢ B ×ˢ C` contains an affinely collinear subset `L₀` of cardinality `#C`. -/
theorem exists_collinear_subset_product_card_eq_right {K : Type*} [DivisionRing K]
    {A B : Finset K} (C : Finset K) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ L₀ : Finset (K × K × K),
      L₀ ⊆ A ×ˢ B ×ˢ C ∧ Collinear K (L₀ : Set (K × K × K)) ∧ #L₀ = #C := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  let emb : K ↪ K × K × K :=
    ⟨fun c ↦ (a₀, b₀, c), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  refine ⟨C.map emb, ?_, ?_, Finset.card_map emb⟩
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hp
    exact Finset.mk_mem_product ha₀ (Finset.mk_mem_product hb₀ hc)
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(a₀, b₀, 0), (0, 0, 1), ?_⟩
    rintro p hp
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
    exact ⟨c, by change (a₀, b₀, c) = _; simp⟩
