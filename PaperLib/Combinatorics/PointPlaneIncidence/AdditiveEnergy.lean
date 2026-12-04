module

public import PaperLib.Combinatorics.PointPlaneIncidence.AffineChart
public import PaperLib.Combinatorics.PointPlaneIncidence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

/-!
# Projective Cartesian Collinearity and Roche-Newton–Rudnev–Shkredov Additive Energy Bounds

This module establishes sharp collinearity multiplicity bounds for embedded Cartesian boxes in
projective space over arbitrary division rings and derives the Roche-Newton–Rudnev–Shkredov
additive energy upper bounds from Rudnev-type three-dimensional point–plane incidence bounds,
together with uniform positive-characteristic, prime-field, and characteristic-zero corollaries and
the `Z = {0}` non-degeneracy counterexample:

1. **Projective collinearity multiplicity of embedded Cartesian boxes**: over any division ring `K`,
   pulling back collinear subsets along `Projectivization.affineChartEmbedding K i` and
   `Projectivization.tupleChartEmbedding K i` bounds `Projectivization.maxCollinear` on
   `(Fintype.piFinset A).map (affineChartEmbedding K i)` (for `1 ≤ n`) by
   `Finset.univ.sup fun j ↦ #(A j)` and on `(A ×ˢ B ×ˢ C).map (tupleChartEmbedding K i)` by
   `max (#A) (max (#B) (#C))`, with exact equality whenever all factor finsets are nonempty.
2. **Point–plane incidence encoding of additive energy**: over any field `F` with `(0 : F) ∉ Y`,
   embedding `Y⁻¹ ×ˢ X ×ˢ (Y * Z)` in chart `0` and `(-X) ×ˢ (Y * Z) ×ˢ (-Y⁻¹)` in chart `2`
   preserves the common cardinality `#X * #Y * #(Y * Z)` and injects `Y × Y × E⁺(X, Z)` into
   incident point–plane pairs, giving `#Y ^ 2 * X.addEnergy Z ≤ hyperplaneIncidences P Q`.
3. **Roche-Newton–Rudnev–Shkredov additive energy bounds (`Finset.rnrsEnergyConst`)**: conditional
   on `Projectivization.RudnevPointPlaneBound F p C_rud` under `#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2`,
   the unrestricted-`Z` bound with `M₃ = max (#X) (max (#Y) (#(Y * Z)))` holds whenever
   `(Y.erase 0).Nonempty`, and when `∃ z ∈ Z, z ≠ 0` right-multiplication injectivity collapses
   `M₃` to `M = max (#X) (#(Y * Z))`, yielding both the sharp `rnrsEnergyConst` bound and the
   `2 * rnrsEnergyConst` bound under `Y.Nonempty` and `#Y ≤ 2 * #(Y.erase 0)`, accompanied by an
   unconditional rational active witness.
4. **Uniform `ZMod p` corollaries and `Z = {0}` sharpness**: specializing
   `Projectivization.RudnevPointPlaneMegatheorem.{0}` yields uniform prime-field additive energy
   bounds over `ZMod p`, while for any `C > 0` and sufficiently large prime `p`, the triple
   `X = {0, 1}`, `Y = univ.erase 0`, `Z = {0}` in `ZMod p` has `X.addEnergy Z = 2` and violates the
   `max (#X) (#(Y * Z))` bound, demonstrating sharpness of `∃ z ∈ Z, z ≠ 0`.
5. **Unconditional Roche-Newton–Rudnev–Shkredov energy corollaries (`@[megatheorem_corollary]`)**:
   combining the conditional energy bounds with `Projectivization.rudnevPointPlaneMegatheorem` and
   `Projectivization.exists_uniform_pointPlaneBound_charZero` establishes uniform additive energy
   bounds across arbitrary positive-characteristic fields, prime fields `ZMod p`, and
   characteristic-zero fields (without cardinality cutoff).

## Main declarations

- `Projectivization.maxCollinear_map_affineChartEmbedding_piFinset_le`,
  `Projectivization.maxCollinear_map_affineChartEmbedding_piFinset_eq`,
  `Projectivization.maxCollinear_product_map_tupleChartEmbedding_le`,
  `Projectivization.maxCollinear_product_map_tupleChartEmbedding_eq`: projective collinearity
  multiplicity upper bounds and exact nonempty-box equalities in standard affine charts.
- `Finset.card_inv_product_mul_map_tupleChartEmbedding`,
  `Finset.card_neg_product_mul_neg_inv_map_tupleChartEmbedding`,
  `Finset.card_sq_mul_addEnergy_le_hyperplaneIncidences`: cardinality identities and injective
  point–plane incidence encoding of `#Y ^ 2 * X.addEnergy Z`.
- `Finset.rnrsEnergyConst`, `Finset.rnrsEnergyConst_def`, `Finset.rnrsEnergyConst_eq_mul`,
  `Finset.rnrsEnergyConst_pos`, `Finset.addEnergy_le_of_rudnevPointPlaneBound_max_three`,
  `Finset.addEnergy_le_of_rudnevPointPlaneBound_of_exists_ne_zero`,
  `Finset.addEnergy_le_of_rudnevPointPlaneBound`,
  `Finset.exists_active_witness_addEnergy_le_of_rudnevPointPlaneBound_rat`: scaling constant API,
  Roche-Newton–Rudnev–Shkredov additive energy bounds, and unconditional active rational witness.
- `Finset.exists_const_addEnergy_le_max_three_of_rudnevPointPlaneMegatheorem`,
  `Finset.exists_const_addEnergy_le_of_rudnevPointPlaneMegatheorem`: uniform `ZMod p` additive
  energy corollaries conditional on `Projectivization.RudnevPointPlaneMegatheorem.{0}`.
- `Finset.addEnergy_pair_zero_one_singleton_zero_zmod_gt`,
  `Finset.exists_prime_zmod_counterexample_addEnergy_zero`: explicit prime-field `Z = {0}`
  sharpness construction and existential counterexample.
- `Finset.exists_const_addEnergy_le_max_three_charP`,
  `Finset.exists_const_addEnergy_le_charP`,
  `Finset.exists_const_addEnergy_le_max_three_zmod`,
  `Finset.exists_const_addEnergy_le_zmod`,
  `Finset.exists_const_addEnergy_le_max_three_charZero`,
  `Finset.exists_const_addEnergy_le_charZero`: canonical `@[megatheorem_corollary]`
  Roche-Newton–Rudnev–Shkredov additive energy bounds over positive-characteristic fields,
  prime fields `ZMod p`, and characteristic-zero fields.
-/

@[expose] public section

open scoped Finset LinearAlgebra.Projectivization Pointwise

namespace Projectivization

/-! ### Projective collinearity multiplicity of embedded Cartesian boxes -/

private lemma maxCollinear_map_le_of_forall {K V α : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (S : Finset α) (f : α ↪ ℙ K V) {k : ℕ}
    (h : ∀ L₀ ⊆ S, IsCollinear (f '' (L₀ : Set α)) → #L₀ ≤ k) :
    maxCollinear (S.map f) ≤ k := by
  classical
  refine maxCollinear_le_iff.mpr fun L hL hLcol ↦ ?_
  let L₀ : Finset α := S.filter fun x ↦ f x ∈ L
  have hmap : L₀.map f = L := by
    ext p
    simp only [L₀, Finset.mem_map, Finset.mem_filter]
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨_, ⟨-, hxL⟩, rfl⟩
      exact hxL
    · obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp (hL hp)
      exact ⟨x, ⟨hxS, hp⟩, rfl⟩
  rw [← hmap, Finset.card_map]
  exact h L₀ (Finset.filter_subset _ _) (by rwa [← Finset.coe_map, hmap])

/-- Over any division ring `K` and dimension `1 ≤ n`, embedding the finite Cartesian box
`Fintype.piFinset A` into `ℙ K (Fin (n + 1) → K)` along `Projectivization.affineChartEmbedding K i`
produces a point set whose collinearity multiplicity is at most `Finset.univ.sup fun j ↦ #(A j)`. -/
theorem maxCollinear_map_affineChartEmbedding_piFinset_le {K : Type*} [DivisionRing K] {n : ℕ}
    (hn : 1 ≤ n) (i : Fin (n + 1)) (A : Fin n → Finset K) :
    maxCollinear ((Fintype.piFinset A).map (affineChartEmbedding K i)) ≤
      Finset.univ.sup fun j ↦ #(A j) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine maxCollinear_map_le_of_forall _ _ fun L₀ hsub hcol ↦ ?_
  exact ((isCollinear_image_affineChartEmbedding_iff i _).mp hcol).card_le_sup_of_subset_piFinset
    hsub

/-- Sharpness for `n`-dimensional embedded Cartesian boxes: when `1 ≤ n` and every coordinate
factor `A j` is nonempty, `maxCollinear ((Fintype.piFinset A).map (affineChartEmbedding K i))`
equals `Finset.univ.sup fun j ↦ #(A j)`. -/
theorem maxCollinear_map_affineChartEmbedding_piFinset_eq {K : Type*} [DivisionRing K] {n : ℕ}
    (hn : 1 ≤ n) (i : Fin (n + 1)) {A : Fin n → Finset K} (hA : ∀ j, (A j).Nonempty) :
    maxCollinear ((Fintype.piFinset A).map (affineChartEmbedding K i)) =
      Finset.univ.sup fun j ↦ #(A j) := by
  refine le_antisymm (maxCollinear_map_affineChartEmbedding_piFinset_le hn i A)
    (Finset.sup_le fun j₀ _ ↦ ?_)
  choose x₀ hx₀ using hA
  let emb : K ↪ Fin n → K :=
    ⟨fun a ↦ Function.update x₀ j₀ a, fun a₁ a₂ h ↦ by
      simpa using congr_fun h j₀⟩
  let L₀ : Finset (Fin n → K) := (A j₀).map emb
  have hsub : L₀ ⊆ Fintype.piFinset A := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hf
    rw [Fintype.mem_piFinset]
    intro j
    change Function.update x₀ j₀ a j ∈ A j
    by_cases hjj₀ : j = j₀
    · subst hjj₀; simpa using ha
    · simpa [hjj₀] using hx₀ j
  have hcol₀ : Collinear K (L₀ : Set (Fin n → K)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨Function.update x₀ j₀ 0, Pi.single j₀ 1, ?_⟩
    rintro p hp
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
    refine ⟨a, ?_⟩
    ext j
    change Function.update x₀ j₀ a j =
      (a • (Pi.single j₀ (1 : K) : Fin n → K) + Function.update x₀ j₀ 0) j
    by_cases hjj₀ : j = j₀
    · subst hjj₀; simp
    · simp [hjj₀]
  rw [← Finset.card_map emb, ← Finset.card_map (affineChartEmbedding K i)]
  refine card_le_maxCollinear (Finset.map_subset_map.mpr hsub) ?_
  rw [Finset.coe_map, isCollinear_image_affineChartEmbedding_iff]
  exact hcol₀

/-- Over any division ring `K`, embedding a finite Cartesian box `A ×ˢ B ×ˢ C` into
`ℙ K (Fin 4 → K)` along `Projectivization.tupleChartEmbedding K i` produces a point set whose
collinearity multiplicity is at most `max (#A) (max (#B) (#C))`. -/
theorem maxCollinear_product_map_tupleChartEmbedding_le {K : Type*} [DivisionRing K]
    (i : Fin 4) (A B C : Finset K) :
    maxCollinear ((A ×ˢ B ×ˢ C).map (tupleChartEmbedding K i)) ≤
      max (#A) (max (#B) (#C)) := by
  refine maxCollinear_map_le_of_forall _ _ fun L₀ hsub hcol ↦ ?_
  exact ((isCollinear_image_tupleChartEmbedding_iff i _).mp hcol).card_le_max_of_subset_product
    hsub

private lemma card_le_maxCollinear_product_map_tupleChartEmbedding {K : Type*} [DivisionRing K]
    (i : Fin 4) {A B C : Finset K} {k : ℕ}
    (h : ∃ L₀ : Finset (K × K × K),
      L₀ ⊆ A ×ˢ B ×ˢ C ∧ Collinear K (L₀ : Set (K × K × K)) ∧ #L₀ = k) :
    k ≤ maxCollinear ((A ×ˢ B ×ˢ C).map (tupleChartEmbedding K i)) := by
  obtain ⟨L₀, hsub, hcol, rfl⟩ := h
  rw [← Finset.card_map (tupleChartEmbedding K i)]
  refine card_le_maxCollinear (Finset.map_subset_map.mpr hsub) ?_
  rwa [Finset.coe_map, isCollinear_image_tupleChartEmbedding_iff]

/-- Sharpness for three-dimensional embedded Cartesian boxes: whenever `A`, `B`, and `C` are
nonempty, `maxCollinear ((A ×ˢ B ×ˢ C).map (tupleChartEmbedding K i))` equals
`max (#A) (max (#B) (#C))`. -/
theorem maxCollinear_product_map_tupleChartEmbedding_eq {K : Type*} [DivisionRing K]
    (i : Fin 4) {A B C : Finset K} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    maxCollinear ((A ×ˢ B ×ˢ C).map (tupleChartEmbedding K i)) =
      max (#A) (max (#B) (#C)) := by
  refine le_antisymm (maxCollinear_product_map_tupleChartEmbedding_le i A B C) ?_
  refine max_le (card_le_maxCollinear_product_map_tupleChartEmbedding i
    (exists_collinear_subset_product_card_eq_left A hB hC)) (max_le ?_ ?_)
  · exact card_le_maxCollinear_product_map_tupleChartEmbedding i
      (exists_collinear_subset_product_card_eq_mid B hA hC)
  · exact card_le_maxCollinear_product_map_tupleChartEmbedding i
      (exists_collinear_subset_product_card_eq_right C hA hB)

end Projectivization

namespace Finset

/-! ### Point–plane incidence encoding of additive energy -/

/-- Cardinality of the primal projective Cartesian box
`(Y⁻¹ ×ˢ X ×ˢ (Y * Z)).map (Projectivization.tupleChartEmbedding K i)` encoding additive energy. -/
theorem card_inv_product_mul_map_tupleChartEmbedding {K : Type*} [DivisionRing K] [DecidableEq K]
    (i : Fin 4) (X Y Z : Finset K) :
    #((Y⁻¹ ×ˢ X ×ˢ (Y * Z)).map (Projectivization.tupleChartEmbedding K i)) =
      #X * #Y * #(Y * Z) := by
  rw [Projectivization.card_product_map_tupleChartEmbedding, card_inv, Nat.mul_comm #Y #X]

/-- Cardinality of the dual projective Cartesian box
`((-X) ×ˢ (Y * Z) ×ˢ (-Y⁻¹)).map (Projectivization.tupleChartEmbedding K i)` encoding additive
energy. -/
theorem card_neg_product_mul_neg_inv_map_tupleChartEmbedding {K : Type*} [DivisionRing K]
    [DecidableEq K] (i : Fin 4) (X Y Z : Finset K) :
    #(((-X) ×ˢ (Y * Z) ×ˢ (-Y⁻¹)).map (Projectivization.tupleChartEmbedding K i)) =
      #X * #Y * #(Y * Z) := by
  rw [Projectivization.card_product_map_tupleChartEmbedding, card_neg, card_neg, card_inv]
  ring

/-- Point–plane incidence encoding of additive energy: over any field `F`, for finite subsets
`X, Y, Z ⊆ F` with `0 ∉ Y`, the point set
`P = (Y⁻¹ ×ˢ X ×ˢ (Y * Z)).map (Projectivization.tupleChartEmbedding F 0)` and dual plane set
`Q = ((-X) ×ˢ (Y * Z) ×ˢ (-Y⁻¹)).map (Projectivization.tupleChartEmbedding F 2)` satisfy
`#Y ^ 2 * X.addEnergy Z ≤ Projectivization.hyperplaneIncidences P Q`. -/
theorem card_sq_mul_addEnergy_le_hyperplaneIncidences {F : Type*} [Field F] [DecidableEq F]
    {X Y Z : Finset F} (hY0 : (0 : F) ∉ Y) :
    #Y ^ 2 * X.addEnergy Z ≤
      Projectivization.hyperplaneIncidences
        ((Y⁻¹ ×ˢ X ×ˢ (Y * Z)).map (Projectivization.tupleChartEmbedding F 0))
        (((-X) ×ˢ (Y * Z) ×ˢ (-Y⁻¹)).map (Projectivization.tupleChartEmbedding F 2)) := by
  classical
  let Eset : Finset ((F × F) × (F × F)) :=
    ((X ×ˢ Z) ×ˢ (X ×ˢ Z)).filter fun e ↦ e.1.1 + e.1.2 = e.2.1 + e.2.2
  let S : Finset ((F × F) × ((F × F) × (F × F))) := (Y ×ˢ Y) ×ˢ Eset
  have hScard : #S = #Y ^ 2 * X.addEnergy Z := by
    rw [card_product, card_product, sq, ← addEnergy_eq_card_filter]
  rw [← hScard, Projectivization.hyperplaneIncidences_eq_card_filter]
  let P : Finset (ℙ F (Fin 4 → F)) :=
    (Y⁻¹ ×ˢ X ×ˢ (Y * Z)).map (Projectivization.tupleChartEmbedding F 0)
  let Q : Finset (ℙ F (Fin 4 → F)) :=
    ((-X) ×ˢ (Y * Z) ×ˢ (-Y⁻¹)).map (Projectivization.tupleChartEmbedding F 2)
  let Ψ : (F × F) × ((F × F) × (F × F)) → ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) := fun w ↦
    (Projectivization.tupleChartEmbedding F 0 (w.1.1⁻¹, w.2.1.1, w.1.2 * w.2.2.2),
      Projectivization.tupleChartEmbedding F 2 (-w.2.2.1, w.1.1 * w.2.1.2, -w.1.2⁻¹))
  refine card_le_card_of_injOn Ψ (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ _ hEq ↦ ?_)
  · rcases w with ⟨⟨y₁, y₂⟩, ⟨⟨x₁, z₁⟩, ⟨x₂, z₂⟩⟩⟩
    simp only [S, Eset, mem_coe, mem_product, mem_filter] at hw
    rcases hw with ⟨⟨hy₁, hy₂⟩, ⟨⟨hx₁, hz₁⟩, ⟨hx₂, hz₂⟩⟩, hadd⟩
    have hy₁0 : y₁ ≠ 0 := fun h0 ↦ hY0 (h0 ▸ hy₁)
    have hy₂0 : y₂ ≠ 0 := fun h0 ↦ hY0 (h0 ▸ hy₂)
    have hp : Projectivization.tupleChartEmbedding F 0 (y₁⁻¹, x₁, y₂ * z₂) ∈ P :=
      mem_map_of_mem _
        (mem_product.mpr ⟨inv_mem_inv hy₁, mem_product.mpr ⟨hx₁, mul_mem_mul hy₂ hz₂⟩⟩)
    have hq : Projectivization.tupleChartEmbedding F 2 (-x₂, y₁ * z₁, -y₂⁻¹) ∈ Q :=
      mem_map_of_mem _ (mem_product.mpr ⟨neg_mem_neg hx₂,
        mem_product.mpr ⟨mul_mem_mul hy₁ hz₁, neg_mem_neg (inv_mem_inv hy₂)⟩⟩)
    have horth : (Projectivization.tupleChartEmbedding F 0 (y₁⁻¹, x₁, y₂ * z₂)).orthogonal
        (Projectivization.tupleChartEmbedding F 2 (-x₂, y₁ * z₁, -y₂⁻¹)) := by
      rw [Projectivization.orthogonal_tupleChartEmbedding_zero_two_iff]
      have h1 : y₁⁻¹ * (y₁ * z₁) = z₁ := inv_mul_cancel_left₀ hy₁0 z₁
      have h2 : y₂ * z₂ * -y₂⁻¹ = -z₂ := by
        calc
          y₂ * z₂ * -y₂⁻¹ = -(z₂ * (y₂ * y₂⁻¹)) := by ring
          _ = -z₂ := by rw [mul_inv_cancel₀ hy₂0, mul_one]
      rw [h1, h2]
      calc
        -x₂ + z₁ + x₁ + -z₂ = (x₁ + z₁) - (x₂ + z₂) := by ring
        _ = 0 := sub_eq_zero.mpr hadd
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, horth⟩)
  · rcases w₁ with ⟨⟨y₁, y₂⟩, ⟨⟨x₁, z₁⟩, ⟨x₂, z₂⟩⟩⟩
    rcases w₂ with ⟨⟨y₁', y₂'⟩, ⟨⟨x₁', z₁'⟩, ⟨x₂', z₂'⟩⟩⟩
    simp only [S, mem_coe, mem_product] at hw₁
    have hy₁0 : y₁ ≠ 0 := fun h0 ↦ hY0 (h0 ▸ hw₁.1.1)
    have hy₂0 : y₂ ≠ 0 := fun h0 ↦ hY0 (h0 ▸ hw₁.1.2)
    have hPeq := (Projectivization.tupleChartEmbedding F 0).injective (Prod.mk.inj hEq).1
    have hQeq := (Projectivization.tupleChartEmbedding F 2).injective (Prod.mk.inj hEq).2
    have hy₁_eq : y₁ = y₁' := inv_injective (Prod.mk.inj hPeq).1
    have hx₁_eq : x₁ = x₁' := (Prod.mk.inj (Prod.mk.inj hPeq).2).1
    have hy₂z₂_eq : y₂ * z₂ = y₂' * z₂' := (Prod.mk.inj (Prod.mk.inj hPeq).2).2
    have hx₂_eq : x₂ = x₂' := neg_injective (Prod.mk.inj hQeq).1
    have hy₁z₁_eq : y₁ * z₁ = y₁' * z₁' := (Prod.mk.inj (Prod.mk.inj hQeq).2).1
    have hy₂_eq : y₂ = y₂' := inv_injective (neg_injective (Prod.mk.inj (Prod.mk.inj hQeq).2).2)
    subst hy₁_eq hy₂_eq hx₁_eq hx₂_eq
    have hz₁_eq : z₁ = z₁' := mul_left_cancel₀ hy₁0 hy₁z₁_eq
    have hz₂_eq : z₂ = z₂' := mul_left_cancel₀ hy₂0 hy₂z₂_eq
    subst hz₁_eq hz₂_eq
    rfl

/-! ### Roche-Newton–Rudnev–Shkredov additive energy bounds -/

/-- Scaling constant `4 * Projectivization.rudnevPartitionConst C_rud C₀ = 8 * C_rud * (C₀ + 1)`
governing the Roche-Newton–Rudnev–Shkredov additive energy upper bounds derived from
`Projectivization.RudnevPointPlaneBound F p C_rud` under `#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2`. -/
noncomputable def rnrsEnergyConst (C_rud C₀ : ℝ) : ℝ :=
  4 * Projectivization.rudnevPartitionConst C_rud C₀

/-- Definitional unfolding of `Finset.rnrsEnergyConst`. -/
lemma rnrsEnergyConst_def (C_rud C₀ : ℝ) :
    rnrsEnergyConst C_rud C₀ = 4 * Projectivization.rudnevPartitionConst C_rud C₀ :=
  rfl

/-- Explicit polynomial expansion `rnrsEnergyConst C_rud C₀ = 8 * C_rud * (C₀ + 1)`. -/
theorem rnrsEnergyConst_eq_mul (C_rud C₀ : ℝ) :
    rnrsEnergyConst C_rud C₀ = 8 * C_rud * (C₀ + 1) := by
  rw [rnrsEnergyConst_def, Projectivization.rudnevPartitionConst_def]
  ring

/-- `rnrsEnergyConst 0 C₀` evaluates to `0`. -/
@[simp, grind =]
lemma rnrsEnergyConst_zero_left (C₀ : ℝ) : rnrsEnergyConst 0 C₀ = 0 := by
  rw [rnrsEnergyConst_def, Projectivization.rudnevPartitionConst_zero_left, mul_zero]

/-- `rnrsEnergyConst C_rud 0` evaluates to `8 * C_rud`. -/
@[simp, grind =]
lemma rnrsEnergyConst_zero_right (C_rud : ℝ) : rnrsEnergyConst C_rud 0 = 8 * C_rud := by
  rw [rnrsEnergyConst_def, Projectivization.rudnevPartitionConst_zero_right]
  ring

/-- `rnrsEnergyConst C_rud (-1)` evaluates to `0`. -/
@[simp, grind =]
lemma rnrsEnergyConst_neg_one_right (C_rud : ℝ) : rnrsEnergyConst C_rud (-1) = 0 := by
  rw [rnrsEnergyConst_def, Projectivization.rudnevPartitionConst_neg_one_right, mul_zero]

/-- `rnrsEnergyConst C_rud C₀ = 0` holds if and only if `C_rud = 0` or `C₀ = -1`. -/
@[simp]
lemma rnrsEnergyConst_eq_zero_iff {C_rud C₀ : ℝ} :
    rnrsEnergyConst C_rud C₀ = 0 ↔ C_rud = 0 ∨ C₀ = -1 := by
  rw [rnrsEnergyConst_def, mul_eq_zero, Projectivization.rudnevPartitionConst_eq_zero_iff]
  simp

/-- Positivity of `Finset.rnrsEnergyConst C_rud C₀` whenever `0 < C_rud` and `-1 < C₀`. -/
lemma rnrsEnergyConst_pos_of_neg_one_lt {C_rud C₀ : ℝ}
    (hCrud : 0 < C_rud) (hC₀ : -1 < C₀) : 0 < rnrsEnergyConst C_rud C₀ := by
  rw [rnrsEnergyConst_def]
  have h := Projectivization.rudnevPartitionConst_pos_of_neg_one_lt hCrud hC₀
  positivity

/-- Positivity of `Finset.rnrsEnergyConst C_rud C₀` for `0 < C_rud` and `0 ≤ C₀`. -/
lemma rnrsEnergyConst_pos {C_rud C₀ : ℝ} (hCrud : 0 < C_rud) (hC₀ : 0 ≤ C₀) :
    0 < rnrsEnergyConst C_rud C₀ :=
  rnrsEnergyConst_pos_of_neg_one_lt hCrud (by linarith)

private lemma mul_sqrt_div_sq_eq_rpow {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    (A * B) * Real.sqrt (A * B) / B ^ 2 = A ^ (3 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_mul hA, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have h1 : A * A ^ (1 / 2 : ℝ) = A ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hA (by norm_num)]
    norm_num
  have h2 : B * B ^ (1 / 2 : ℝ) / B ^ 2 = B ^ (-(1 / 2 : ℝ)) := by
    have hB1 : B * B ^ (1 / 2 : ℝ) = B ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hB.le (by norm_num)]
      norm_num
    rw [hB1, ← Real.rpow_natCast B 2, ← Real.rpow_sub hB]
    norm_num
  calc
    (A * B) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) / B ^ 2 =
        (A * A ^ (1 / 2 : ℝ)) * (B * B ^ (1 / 2 : ℝ) / B ^ 2) := by ring
    _ = A ^ (3 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by rw [h1, h2]

private lemma rpow_neg_half_le_two_mul_of_le_two_mul {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : b ≤ 2 * a) :
    a ^ (-(1 / 2 : ℝ)) ≤ 2 * b ^ (-(1 / 2 : ℝ)) := by
  have hmono : (2 * a) ^ (-(1 / 2 : ℝ)) ≤ b ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hb h (by norm_num)
  have htwo : a ^ (-(1 / 2 : ℝ)) ≤ 2 * (2 * a) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) ha.le, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' (by norm_num) (by norm_num)]
      norm_num
    rw [h1]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  linarith

private lemma addEnergy_le_of_rudnevPointPlaneBound_not_mem_zero_max_three {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {X Y Z : Finset F} (hY : Y.Nonempty) (hY0 : (0 : F) ∉ Y)
    (hcard : (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (X.addEnergy Z : ℝ) ≤
      2 * Projectivization.rudnevPartitionConst C_rud C₀ *
        (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
          (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  have hCpart_pos : 0 < Projectivization.rudnevPartitionConst C_rud C₀ :=
    Projectivization.rudnevPartitionConst_pos hRud.pos hC₀
  have hYR_pos : (0 : ℝ) < (#Y : ℝ) := by exact_mod_cast hY.card_pos
  let P : Finset (ℙ F (Fin 4 → F)) :=
    (Y⁻¹ ×ˢ X ×ˢ (Y * Z)).map (Projectivization.tupleChartEmbedding F 0)
  let Q : Finset (ℙ F (Fin 4 → F)) :=
    ((-X) ×ˢ (Y * Z) ×ˢ (-Y⁻¹)).map (Projectivization.tupleChartEmbedding F 2)
  let A : ℝ := (#X : ℝ) * (#(Y * Z) : ℝ)
  have hA_nonneg : 0 ≤ A := by positivity
  have hPcard : (#P : ℝ) = A * (#Y : ℝ) := by
    have h1 := card_inv_product_mul_map_tupleChartEmbedding 0 X Y Z
    have h1R : (#P : ℝ) = (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) := by exact_mod_cast h1
    rw [h1R]
    ring
  have hQcard : (#Q : ℝ) = (#P : ℝ) := by
    have h2 := card_neg_product_mul_neg_inv_map_tupleChartEmbedding 2 X Y Z
    have h2R : (#Q : ℝ) = (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) := by exact_mod_cast h2
    rw [h2R, hPcard]
    ring
  have hPp : (#P : ℝ) ≤ C₀ * (p : ℝ) ^ 2 := by
    calc
      (#P : ℝ) = (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) := by rw [hPcard]; ring
      _ ≤ C₀ * (p : ℝ) ^ 2 := hcard
  have hinc := Projectivization.hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq
    hRud hC₀ (Q := Q) hPp
  have hE_inc :
      (#Y : ℝ) ^ 2 * (X.addEnergy Z : ℝ) ≤ (Projectivization.hyperplaneIncidences P Q : ℝ) := by
    exact_mod_cast card_sq_mul_addEnergy_le_hyperplaneIncidences (X := X) (Z := Z) hY0
  have hcol : Projectivization.maxCollinear P ≤ max (#X) (max (#Y) (#(Y * Z))) := by
    refine (Projectivization.maxCollinear_product_map_tupleChartEmbedding_le 0 Y⁻¹ X (Y * Z)).trans
      ?_
    rw [card_inv, max_left_comm]
  have hcolR : (Projectivization.maxCollinear P : ℝ) ≤ (max (#X) (max (#Y) (#(Y * Z))) : ℝ) := by
    exact_mod_cast hcol
  have hcombined : (#Y : ℝ) ^ 2 * (X.addEnergy Z : ℝ) ≤
      2 * Projectivization.rudnevPartitionConst C_rud C₀ *
        ((A * (#Y : ℝ)) * Real.sqrt (A * (#Y : ℝ)) +
          (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * A * (#Y : ℝ)) := by
    rw [hQcard, hPcard] at hinc
    have hstep : (Projectivization.maxCollinear P : ℝ) * (A * (#Y : ℝ) + A * (#Y : ℝ)) ≤
        (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (A * (#Y : ℝ) + A * (#Y : ℝ)) := by gcongr
    nlinarith [hE_inc, hinc, hstep, hCpart_pos]
  have hdiv := (le_div_iff₀' (sq_pos_of_pos hYR_pos)).mpr hcombined
  refine hdiv.trans_eq ?_
  have hrpow := mul_sqrt_div_sq_eq_rpow hA_nonneg hYR_pos
  have hinv : (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * A * (#Y : ℝ) / (#Y : ℝ) ^ 2 =
      (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹ := by
    have hYne : (#Y : ℝ) ≠ 0 := hYR_pos.ne'
    dsimp only [A]
    field_simp
  calc
    2 * Projectivization.rudnevPartitionConst C_rud C₀ *
        (A * (#Y : ℝ) * Real.sqrt (A * (#Y : ℝ)) +
          (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * A * (#Y : ℝ)) / (#Y : ℝ) ^ 2 =
        2 * Projectivization.rudnevPartitionConst C_rud C₀ *
          (A * (#Y : ℝ) * Real.sqrt (A * (#Y : ℝ)) / (#Y : ℝ) ^ 2 +
            (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * A * (#Y : ℝ) / (#Y : ℝ) ^ 2) := by ring
    _ = 2 * Projectivization.rudnevPartitionConst C_rud C₀ *
          (A ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
            (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
        rw [hrpow, hinv]

/-- Unrestricted-`Z` Roche-Newton–Rudnev–Shkredov additive energy upper bound over a field `F`
satisfying `Projectivization.RudnevPointPlaneBound F p C_rud`: for all finite subsets `X, Y, Z ⊆ F`
with `(Y.erase 0).Nonempty` and `#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2` (`0 ≤ C₀`), setting
`M₃ = max (#X) (max (#Y) (#(Y * Z)))`, we have
`X.addEnergy Z ≤ rnrsEnergyConst C_rud C₀ * ((#X * #(Y * Z)) ^ (3 / 2) * #Y ^ (-1 / 2) +
M₃ * #X * #(Y * Z) * (#Y)⁻¹)`. -/
theorem addEnergy_le_of_rudnevPointPlaneBound_max_three {F : Type*} [Field F] [DecidableEq F]
    {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {X Y Z : Finset F} (hY : (Y.erase 0).Nonempty)
    (hcard : (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (X.addEnergy Z : ℝ) ≤
      rnrsEnergyConst C_rud C₀ *
        (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
          (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  let Y' : Finset F := Y.erase 0
  have hY'sub : Y' ⊆ Y := erase_subset 0 Y
  have hY'0 : (0 : F) ∉ Y' := notMem_erase 0 Y
  have h2Y' : #Y ≤ 2 * #Y' := by
    have hle : #Y ≤ #Y' + 1 := by
      by_cases h0 : (0 : F) ∈ Y
      · exact (card_erase_add_one h0).ge
      · dsimp only [Y']
        rw [erase_eq_of_notMem h0]
        omega
    have hpos : 1 ≤ #Y' := hY.card_pos
    omega
  have hY'pos : (0 : ℝ) < (#Y' : ℝ) := by exact_mod_cast hY.card_pos
  have hYpos : (0 : ℝ) < (#Y : ℝ) := by exact_mod_cast (hY.mono hY'sub).card_pos
  have h2Y'R : (#Y : ℝ) ≤ 2 * (#Y' : ℝ) := by exact_mod_cast h2Y'
  have hYZsub : Y' * Z ⊆ Y * Z := mul_subset_mul_right hY'sub
  have hYZle : (#(Y' * Z) : ℝ) ≤ (#(Y * Z) : ℝ) := by exact_mod_cast card_le_card hYZsub
  have hcard' : (#X : ℝ) * (#Y' : ℝ) * (#(Y' * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 := by
    have hY'le : (#Y' : ℝ) ≤ (#Y : ℝ) := by exact_mod_cast card_le_card hY'sub
    refine (?_ : (#X : ℝ) * (#Y' : ℝ) * (#(Y' * Z) : ℝ) ≤
        (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ)).trans hcard
    gcongr
  have hbase := addEnergy_le_of_rudnevPointPlaneBound_not_mem_zero_max_three hRud hC₀ hY hY'0 hcard'
  have hCpart_pos : 0 < Projectivization.rudnevPartitionConst C_rud C₀ :=
    Projectivization.rudnevPartitionConst_pos hRud.pos hC₀
  have hrpow_mono : ((#X : ℝ) * (#(Y' * Z) : ℝ)) ^ (3 / 2 : ℝ) ≤
      ((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    gcongr
  have hrpow_inv : (#Y' : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) :=
    rpow_neg_half_le_two_mul_of_le_two_mul hY'pos hYpos h2Y'R
  have hinv_le : (#Y' : ℝ)⁻¹ ≤ 2 * (#Y : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' hY'pos]
    have hdiv : 1 ≤ 2 * (#Y' : ℝ) / (#Y : ℝ) := (one_le_div hYpos).mpr h2Y'R
    calc
      (1 : ℝ) ≤ 2 * (#Y' : ℝ) / (#Y : ℝ) := hdiv
      _ = (#Y' : ℝ) * (2 * (#Y : ℝ)⁻¹) := by ring
  have hMle : (max (#X) (max (#Y') (#(Y' * Z))) : ℝ) ≤
      (max (#X) (max (#Y) (#(Y * Z))) : ℝ) := by
    exact_mod_cast max_le_max_left (#X)
      (max_le_max (card_le_card hY'sub) (card_le_card hYZsub))
  have hterm1 : ((#X : ℝ) * (#(Y' * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y' : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ))) := by
    calc
      ((#X : ℝ) * (#(Y' * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y' : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          ((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (2 * (#Y : ℝ) ^ (-(1 / 2 : ℝ))) := by
        gcongr
      _ = 2 * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
  have hterm2 :
      (max (#X) (max (#Y') (#(Y' * Z))) : ℝ) * (#X : ℝ) * (#(Y' * Z) : ℝ) * (#Y' : ℝ)⁻¹ ≤
        2 * ((max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
    calc
      (max (#X) (max (#Y') (#(Y' * Z))) : ℝ) * (#X : ℝ) * (#(Y' * Z) : ℝ) * (#Y' : ℝ)⁻¹ ≤
          (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) *
            (2 * (#Y : ℝ)⁻¹) := by gcongr
      _ = 2 * ((max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
          ring
  rw [rnrsEnergyConst_def]
  nlinarith [hbase, hterm1, hterm2, hCpart_pos]

/-- Sharp-constant Roche-Newton–Rudnev–Shkredov additive energy bound when `Z` contains a nonzero
element: right multiplication by `z₀ ∈ Z \ {0}` injects `Y` into `Y * Z`, giving `#Y ≤ #(Y * Z)`
and collapsing `max (#X) (max (#Y) (#(Y * Z)))` directly to `max (#X) (#(Y * Z))` with constant
`rnrsEnergyConst C_rud C₀`. -/
theorem addEnergy_le_of_rudnevPointPlaneBound_of_exists_ne_zero {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {X Y Z : Finset F} (hY : (Y.erase 0).Nonempty) (hZ : ∃ z ∈ Z, z ≠ 0)
    (hcard : (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (X.addEnergy Z : ℝ) ≤
      rnrsEnergyConst C_rud C₀ *
        (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
          (max (#X) (#(Y * Z)) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  obtain ⟨z₀, hz₀, hz₀0⟩ := hZ
  have hY_le_YZ : #Y ≤ #(Y * Z) :=
    card_le_card_of_injOn (fun y ↦ y * z₀) (fun y hy ↦ mul_mem_mul hy hz₀)
      fun _ _ _ _ hmul ↦ mul_right_cancel₀ hz₀0 hmul
  have hY_le_YZR : (#Y : ℝ) ≤ (#(Y * Z) : ℝ) := by exact_mod_cast hY_le_YZ
  have hmax : max (#X : ℝ) (max (#Y : ℝ) (#(Y * Z) : ℝ)) = max (#X : ℝ) (#(Y * Z) : ℝ) :=
    congrArg (max (#X : ℝ)) (max_eq_right hY_le_YZR)
  have hbase := addEnergy_le_of_rudnevPointPlaneBound_max_three hRud hC₀ hY hcard
  rwa [hmax] at hbase

/-- Roche-Newton–Rudnev–Shkredov additive energy upper bound over a field `F` satisfying
`Projectivization.RudnevPointPlaneBound F p C_rud`: for all finite subsets `X, Y, Z ⊆ F` with
`Y.Nonempty`, `#Y ≤ 2 * #(Y.erase 0)`, `∃ z ∈ Z, z ≠ 0`, and `#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2`
(`0 ≤ C₀`), setting `M = max (#X) (#(Y * Z))`, we have
`X.addEnergy Z ≤ 2 * rnrsEnergyConst C_rud C₀ * ((#X * #(Y * Z)) ^ (3 / 2) * #Y ^ (-1 / 2) +
M * #X * #(Y * Z) * (#Y)⁻¹)`. -/
theorem addEnergy_le_of_rudnevPointPlaneBound {F : Type*} [Field F] [DecidableEq F]
    {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {X Y Z : Finset F} (hY : Y.Nonempty) (hY0 : #Y ≤ 2 * #(Y.erase 0))
    (hZ : ∃ z ∈ Z, z ≠ 0)
    (hcard : (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (X.addEnergy Z : ℝ) ≤
      2 * rnrsEnergyConst C_rud C₀ *
        (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
          (max (#X) (#(Y * Z)) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  have h2pos : 0 < 2 * #(Y.erase 0) := hY.card_pos.trans_le hY0
  have hY' : (Y.erase 0).Nonempty := card_pos.mp (by omega)
  have hbase := addEnergy_le_of_rudnevPointPlaneBound_of_exists_ne_zero hRud hC₀ hY' hZ hcard
  have hCpos : 0 < rnrsEnergyConst C_rud C₀ := rnrsEnergyConst_pos hRud.pos hC₀
  have hR_nonneg : 0 ≤ ((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
      (max (#X) (#(Y * Z)) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹ := by
    positivity
  nlinarith

/-- Unconditional active witness on `ℚ` satisfying all hypotheses of
`Finset.addEnergy_le_of_rudnevPointPlaneBound` with strictly positive additive energy. -/
theorem exists_active_witness_addEnergy_le_of_rudnevPointPlaneBound_rat :
    ∃ (p : ℕ) (C_rud C₀ : ℝ) (X Y Z : Finset ℚ),
      Projectivization.RudnevPointPlaneBound ℚ p C_rud ∧ 0 ≤ C₀ ∧
        Y.Nonempty ∧ #Y ≤ 2 * #(Y.erase 0) ∧ (∃ z ∈ Z, z ≠ 0) ∧
        (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 ∧
        0 < X.addEnergy Z := by
  refine ⟨3, max (3 : ℝ) 1, 1, {0, 1}, {1}, {0, 1},
    Projectivization.rudnevPointPlaneBound_max_one ℚ 3, zero_le_one,
    singleton_nonempty 1, ?_, ⟨1, by simp, one_ne_zero⟩, ?_, ?_⟩
  · rw [erase_eq_of_notMem (by simp), card_singleton]
    omega
  · have hYZ : ({1} : Finset ℚ) * {0, 1} = {0, 1} := one_mul {0, 1}
    rw [hYZ, card_pair (by norm_num : (0 : ℚ) ≠ 1), card_singleton]
    norm_num
  · exact addEnergy_pos ⟨0, by simp⟩ ⟨0, by simp⟩

/-! ### Uniform prime-field corollaries and `Z = {0}` non-degeneracy sharpness -/

/-- Uniform prime-field unrestricted-`Z` additive energy corollary from
`Projectivization.RudnevPointPlaneMegatheorem.{0}`: for every `0 ≤ C₀`, there exists `0 < C` such
that for every prime `p` and all finite subsets `X, Y, Z ⊆ ZMod p` with `(Y.erase 0).Nonempty` and
`#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2`, the `max (#X) (max (#Y) (#(Y * Z)))` additive energy bound holds
with constant `C`. -/
theorem exists_const_addEnergy_le_max_three_of_rudnevPointPlaneMegatheorem
    (hMega : Projectivization.RudnevPointPlaneMegatheorem.{0}) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (X Y Z : Finset (ZMod p)),
        (Y.erase 0).Nonempty →
        (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (X.addEnergy Z : ℝ) ≤
            C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
              (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp hMega
  refine ⟨rnrsEnergyConst C_rud C₀, rnrsEnergyConst_pos hU.pos hC₀,
    fun p _ X Y Z hY hcard ↦ ?_⟩
  exact addEnergy_le_of_rudnevPointPlaneBound_max_three (hU.rudnevPointPlaneBound_zmod p)
    hC₀ hY hcard

/-- Uniform prime-field Roche-Newton–Rudnev–Shkredov additive energy corollary from
`Projectivization.RudnevPointPlaneMegatheorem.{0}`: for every `0 ≤ C₀`, there exists `0 < C` such
that for every prime `p` and all finite subsets `X, Y, Z ⊆ ZMod p` with `Y.Nonempty`,
`#Y ≤ 2 * #(Y.erase 0)`, `∃ z ∈ Z, z ≠ 0`, and `#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2`, the
`max (#X) (#(Y * Z))` additive energy bound holds with constant `C`. -/
theorem exists_const_addEnergy_le_of_rudnevPointPlaneMegatheorem
    (hMega : Projectivization.RudnevPointPlaneMegatheorem.{0}) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (X Y Z : Finset (ZMod p)),
        Y.Nonempty → #Y ≤ 2 * #(Y.erase 0) → (∃ z ∈ Z, z ≠ 0) →
        (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (X.addEnergy Z : ℝ) ≤
            C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
              (max (#X) (#(Y * Z)) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp hMega
  refine ⟨2 * rnrsEnergyConst C_rud C₀, ?_, fun p _ X Y Z hY hY0 hZ hcard ↦ ?_⟩
  · have h := rnrsEnergyConst_pos hU.pos hC₀
    positivity
  · exact addEnergy_le_of_rudnevPointPlaneBound (hU.rudnevPointPlaneBound_zmod p)
      hC₀ hY hY0 hZ hcard

private lemma addEnergy_singleton_right {G : Type*} [AddCancelCommMonoid G] [DecidableEq G]
    (X : Finset G) (z : G) :
    X.addEnergy {z} = #X := by
  rw [addEnergy_eq_card_filter]
  refine le_antisymm ?_ ?_
  · refine card_le_card_of_injOn (fun e : (G × G) × (G × G) ↦ e.1.1)
      (fun e he ↦ (mem_product.mp (mem_product.mp (mem_filter.mp he).1).1).1) ?_
    rintro ⟨⟨x₁, z₁⟩, ⟨x₁', z₁'⟩⟩ he₁ ⟨⟨x₂, w₁⟩, ⟨x₂', w₁'⟩⟩ he₂ (rfl : x₁ = x₂)
    rcases mem_filter.mp he₁ with ⟨hp₁, hsum₁⟩
    rcases mem_filter.mp he₂ with ⟨hp₂, hsum₂⟩
    have hz₁ : z₁ = z := mem_singleton.mp (mem_product.mp (mem_product.mp hp₁).1).2
    have hz₁' : z₁' = z := mem_singleton.mp (mem_product.mp (mem_product.mp hp₁).2).2
    have hw₁ : w₁ = z := mem_singleton.mp (mem_product.mp (mem_product.mp hp₂).1).2
    have hw₁' : w₁' = z := mem_singleton.mp (mem_product.mp (mem_product.mp hp₂).2).2
    subst hz₁ hz₁' hw₁ hw₁'
    have hx₁ : x₁ = x₁' := add_right_cancel hsum₁
    have hx₂ : x₁ = x₂' := add_right_cancel hsum₂
    subst hx₁ hx₂
    rfl
  · refine card_le_card_of_injOn (fun x : G ↦ ((x, z), (x, z))) (fun x hx ↦ ?_)
      fun _ _ _ _ h ↦ by simpa using h
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx, mem_singleton_self z⟩,
      mem_product.mpr ⟨hx, mem_singleton_self z⟩⟩, rfl⟩)

/-- Explicit `Z = {0}` sharpness construction in `ZMod p`: for every `0 < C` and every prime
`p ≥ max 3 (⌈16 * C ^ 2 + 4 * C⌉₊ + 2)`, setting `X = {0, 1}`, `Y = univ.erase 0`, and `Z = {0}` in
`ZMod p` yields `#X * #Y * #(Y * Z) = 2 * (p - 1) ≤ p ^ 2`, `max (#X) (#(Y * Z)) = 2`, and
`X.addEnergy Z = 2`, strictly exceeding the `max (#X) (#(Y * Z))` bound with constant `C`. -/
theorem addEnergy_pair_zero_one_singleton_zero_zmod_gt {C : ℝ} (hC : 0 < C)
    {p : ℕ} [Fact p.Prime] (hp : max 3 (⌈16 * C ^ 2 + 4 * C⌉₊ + 2) ≤ p) :
    let X : Finset (ZMod p) := {0, 1}
    let Y : Finset (ZMod p) := univ.erase 0
    let Z : Finset (ZMod p) := {0}
    X.Nonempty ∧ Y.Nonempty ∧ Z.Nonempty ∧ (0 : ZMod p) ∉ Y ∧
      #X * #Y * #(Y * Z) = 2 * (p - 1) ∧
      2 * (p - 1) ≤ p ^ 2 ∧
      max (#X) (#(Y * Z)) = 2 ∧
      X.addEnergy Z = 2 ∧
      C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
        (max (#X) (#(Y * Z)) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) <
        (X.addEnergy Z : ℝ) := by
  dsimp only
  let X : Finset (ZMod p) := {0, 1}
  let Y : Finset (ZMod p) := univ.erase 0
  let Z : Finset (ZMod p) := {0}
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hp
  have hp_ceil : ⌈16 * C ^ 2 + 4 * C⌉₊ + 2 ≤ p := (le_max_right _ _).trans hp
  have hXcard : #X = 2 := card_pair zero_ne_one
  have hYcard : #Y = p - 1 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
  have hYne : Y.Nonempty := card_pos.mp (by omega)
  have hYZ_eq : Y * Z = {0} := by
    refine Subset.antisymm (fun w hw ↦ ?_) ?_
    · rcases mem_mul.mp hw with ⟨y, -, z, hz, rfl⟩
      rw [mem_singleton.mp hz, mul_zero]
      exact mem_singleton_self 0
    · obtain ⟨y₀, hy₀⟩ := hYne
      rw [singleton_subset_iff]
      simpa using mul_mem_mul hy₀ (mem_singleton_self (0 : ZMod p))
  have hYZcard : #(Y * Z) = 1 := by rw [hYZ_eq, card_singleton]
  have hprod : #X * #Y * #(Y * Z) = 2 * (p - 1) := by
    rw [hXcard, hYcard, hYZcard, mul_one]
  have hle_sq : 2 * (p - 1) ≤ p ^ 2 := by
    have hp_sub : 2 * (p - 1) + 2 = 2 * p := by omega
    nlinarith
  have hmax : max (#X) (#(Y * Z)) = 2 := by
    rw [hXcard, hYZcard]
    omega
  have hE : X.addEnergy Z = 2 := by
    rw [addEnergy_singleton_right, hXcard]
  refine ⟨⟨0, by simp⟩, hYne, singleton_nonempty 0, notMem_erase 0 univ,
    hprod, hle_sq, hmax, hE, ?_⟩
  change C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
    max (#X : ℝ) (#(Y * Z) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) < (X.addEnergy Z : ℝ)
  rw [hXcard, hYZcard, hE]
  push_cast
  have hmaxR : max (2 : ℝ) 1 = 2 := by norm_num
  rw [hmaxR]
  let m : ℝ := (#Y : ℝ)
  have hm_gt : 16 * C ^ 2 + 4 * C < m := by
    have hceil : 16 * C ^ 2 + 4 * C ≤ (⌈16 * C ^ 2 + 4 * C⌉₊ : ℝ) := Nat.le_ceil _
    have hpR : (⌈16 * C ^ 2 + 4 * C⌉₊ + 1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈16 * C ^ 2 + 4 * C⌉₊ + 1 ≤ p - 1)
    dsimp only [m]
    rw [hYcard]
    linarith
  have hm0 : 0 < m := by nlinarith
  have htwo32 : (2 * 1 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    rw [mul_one]
    calc
      (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hsqrt : m ^ (-(1 / 2 : ℝ)) = (Real.sqrt m)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm0.le]
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have h1 : 4 * C < Real.sqrt m := (Real.lt_sqrt (by positivity)).mpr (by nlinarith)
  have hterm1 : C * ((2 * 1 : ℝ) ^ (3 / 2 : ℝ) * m ^ (-(1 / 2 : ℝ))) < 1 := by
    rw [hsqrt]
    calc
      C * ((2 * 1 : ℝ) ^ (3 / 2 : ℝ) * (Real.sqrt m)⁻¹) ≤
          C * (4 * (Real.sqrt m)⁻¹) := by gcongr
      _ = 4 * C / Real.sqrt m := by ring
      _ < 1 := (div_lt_one hsm_pos).mpr h1
  have hterm2 : C * (2 * 2 * 1 * m⁻¹) < 1 := by
    have h4C : 4 * C < m := by nlinarith
    calc
      C * (2 * 2 * 1 * m⁻¹) = 4 * C / m := by ring
      _ < 1 := (div_lt_one hm0).mpr h4C
  dsimp only [m] at hterm1 hterm2
  linarith

/-- Sharpness of the non-degeneracy hypothesis `∃ z ∈ Z, z ≠ 0` in the
Roche-Newton–Rudnev–Shkredov additive energy bound with `max (#X) (#(Y * Z))`: for every `0 < C`,
there exist a prime `p` and nonempty subsets `X, Y, Z ⊆ ZMod p` with `0 ∉ Y`,
`#X * #Y * #(Y * Z) ≤ p ^ 2`, and `X.addEnergy Z = 2` strictly exceeding the
`max (#X) (#(Y * Z))` bound with constant `C`. -/
theorem exists_prime_zmod_counterexample_addEnergy_zero {C : ℝ} (hC : 0 < C) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (X Y Z : Finset (ZMod p)),
      X.Nonempty ∧ Y.Nonempty ∧ Z.Nonempty ∧ (0 : ZMod p) ∉ Y ∧
      (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ (p : ℝ) ^ 2 ∧
      X.addEnergy Z = 2 ∧
      C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
        (max (#X) (#(Y * Z)) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) <
        (X.addEnergy Z : ℝ) := by
  obtain ⟨p, hpN, hpPrime⟩ := Nat.exists_infinite_primes (max 3 (⌈16 * C ^ 2 + 4 * C⌉₊ + 2))
  let : Fact p.Prime := ⟨hpPrime⟩
  obtain ⟨hX, hY, hZ, hY0, hprod, hle_sq, -, hE, hgt⟩ :=
    addEnergy_pair_zero_one_singleton_zero_zmod_gt hC hpN
  refine ⟨p, inferInstance, {0, 1}, univ.erase 0, {0}, hX, hY, hZ, hY0, ?_, hE, hgt⟩
  exact_mod_cast hprod.trans_le hle_sq

/-! ### Canonical Roche-Newton–Rudnev–Shkredov additive energy megatheorem corollaries -/

section RudnevEnergyCorollaries

universe u

/-- Uniform positive-characteristic unrestricted-`Z` Roche-Newton–Rudnev–Shkredov additive energy
bound: for every `0 ≤ C₀`, there exists `0 < C` such that for every field `F : Type u` of positive
characteristic `p ≠ 0` and all finite subsets `X, Y, Z ⊆ F` with `(Y.erase 0).Nonempty` and
`#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2`, the `max (#X) (max (#Y) (#(Y * Z)))` additive energy bound holds
with constant `C`. -/
theorem exists_const_addEnergy_le_max_three_charP {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (X Y Z : Finset F), (Y.erase 0).Nonempty →
          (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
            (X.addEnergy Z : ℝ) ≤
              C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
                (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{u}
  exact ⟨rnrsEnergyConst C_rud C₀, rnrsEnergyConst_pos hU.pos hC₀,
    fun F _ _ p _ hp X Y Z hY hcard ↦
      addEnergy_le_of_rudnevPointPlaneBound_max_three (hU.rudnevPointPlaneBound F p hp)
        hC₀ hY hcard⟩

/-- Uniform positive-characteristic Roche-Newton–Rudnev–Shkredov additive energy bound: for every
`0 ≤ C₀`, there exists `0 < C` such that for every field `F : Type u` of positive characteristic
`p ≠ 0` and all finite subsets `X, Y, Z ⊆ F` with `Y.Nonempty`, `#Y ≤ 2 * #(Y.erase 0)`,
`∃ z ∈ Z, z ≠ 0`, and `#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2`, the `max (#X) (#(Y * Z))` additive energy
bound holds with constant `C`. -/
theorem exists_const_addEnergy_le_charP {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (X Y Z : Finset F), Y.Nonempty → #Y ≤ 2 * #(Y.erase 0) → (∃ z ∈ Z, z ≠ 0) →
          (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
            (X.addEnergy Z : ℝ) ≤
              C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
                (max (#X) (#(Y * Z)) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{u}
  refine ⟨2 * rnrsEnergyConst C_rud C₀, ?_, fun F _ _ p _ hp X Y Z hY hY0 hZ hcard ↦ ?_⟩
  · have h := rnrsEnergyConst_pos hU.pos hC₀
    positivity
  · exact addEnergy_le_of_rudnevPointPlaneBound (hU.rudnevPointPlaneBound F p hp)
      hC₀ hY hY0 hZ hcard

/-- Uniform prime-field unrestricted-`Z` Roche-Newton–Rudnev–Shkredov additive energy bound: for
every `0 ≤ C₀`, there exists `0 < C` such that for every prime `p` and all finite subsets
`X, Y, Z ⊆ ZMod p` with `(Y.erase 0).Nonempty` and `#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2`, the
`max (#X) (max (#Y) (#(Y * Z)))` additive energy bound holds with constant `C`. -/
theorem exists_const_addEnergy_le_max_three_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (X Y Z : Finset (ZMod p)),
        (Y.erase 0).Nonempty →
        (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (X.addEnergy Z : ℝ) ≤
            C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
              (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) :=
  exists_const_addEnergy_le_max_three_of_rudnevPointPlaneMegatheorem
    Projectivization.rudnevPointPlaneMegatheorem.{0} hC₀

/-- Uniform prime-field Roche-Newton–Rudnev–Shkredov additive energy bound: for every `0 ≤ C₀`,
there exists `0 < C` such that for every prime `p` and all finite subsets `X, Y, Z ⊆ ZMod p` with
`Y.Nonempty`, `#Y ≤ 2 * #(Y.erase 0)`, `∃ z ∈ Z, z ≠ 0`, and `#X * #Y * #(Y * Z) ≤ C₀ * p ^ 2`,
the `max (#X) (#(Y * Z))` additive energy bound holds with constant `C`. -/
theorem exists_const_addEnergy_le_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (X Y Z : Finset (ZMod p)),
        Y.Nonempty → #Y ≤ 2 * #(Y.erase 0) → (∃ z ∈ Z, z ≠ 0) →
        (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (X.addEnergy Z : ℝ) ≤
            C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
              (max (#X) (#(Y * Z)) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) :=
  exists_const_addEnergy_le_of_rudnevPointPlaneMegatheorem
    Projectivization.rudnevPointPlaneMegatheorem.{0} hC₀

/-- Uniform characteristic-zero unrestricted-`Z` Roche-Newton–Rudnev–Shkredov additive energy bound
without cardinality cutoff: there exists an absolute constant `0 < C` such that for every field
`F : Type u` of characteristic zero and all finite subsets `X, Y, Z ⊆ F` with
`(Y.erase 0).Nonempty`, the `max (#X) (max (#Y) (#(Y * Z)))` additive energy bound holds with
constant `C`. -/
theorem exists_const_addEnergy_le_max_three_charZero :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] [CharZero F] (X Y Z : Finset F),
        (Y.erase 0).Nonempty →
          (X.addEnergy Z : ℝ) ≤
            C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
              (max (#X) (max (#Y) (#(Y * Z))) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.exists_uniform_pointPlaneBound_charZero.{u}
  refine ⟨rnrsEnergyConst (max C_rud 1) 1,
    rnrsEnergyConst_pos (lt_of_lt_of_le zero_lt_one (le_max_right C_rud 1)) zero_le_one,
    fun F _ _ _ X Y Z hY ↦ ?_⟩
  let p : ℕ := #X * #Y * #(Y * Z)
  have hcard : (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ 1 * (p : ℝ) ^ 2 := by
    rw [one_mul]
    exact_mod_cast Nat.le_self_pow two_ne_zero p
  exact addEnergy_le_of_rudnevPointPlaneBound_max_three
    (((hU F).mono_const (le_max_left C_rud 1)).rudnevPointPlaneBound p) zero_le_one hY hcard

/-- Uniform characteristic-zero Roche-Newton–Rudnev–Shkredov additive energy bound without
cardinality cutoff: there exists an absolute constant `0 < C` such that for every field
`F : Type u` of characteristic zero and all finite subsets `X, Y, Z ⊆ F` with `Y.Nonempty`,
`#Y ≤ 2 * #(Y.erase 0)`, and `∃ z ∈ Z, z ≠ 0`, the `max (#X) (#(Y * Z))` additive energy bound
holds with constant `C`. -/
theorem exists_const_addEnergy_le_charZero :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] [CharZero F] (X Y Z : Finset F),
        Y.Nonempty → #Y ≤ 2 * #(Y.erase 0) → (∃ z ∈ Z, z ≠ 0) →
          (X.addEnergy Z : ℝ) ≤
            C * (((#X : ℝ) * (#(Y * Z) : ℝ)) ^ (3 / 2 : ℝ) * (#Y : ℝ) ^ (-(1 / 2 : ℝ)) +
              (max (#X) (#(Y * Z)) : ℝ) * (#X : ℝ) * (#(Y * Z) : ℝ) * (#Y : ℝ)⁻¹) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.exists_uniform_pointPlaneBound_charZero.{u}
  refine ⟨2 * rnrsEnergyConst (max C_rud 1) 1, ?_, fun F _ _ _ X Y Z hY hY0 hZ ↦ ?_⟩
  · have h := rnrsEnergyConst_pos (lt_of_lt_of_le zero_lt_one (le_max_right C_rud 1)) zero_le_one
    positivity
  · let p : ℕ := #X * #Y * #(Y * Z)
    have hcard : (#X : ℝ) * (#Y : ℝ) * (#(Y * Z) : ℝ) ≤ 1 * (p : ℝ) ^ 2 := by
      rw [one_mul]
      exact_mod_cast Nat.le_self_pow two_ne_zero p
    exact addEnergy_le_of_rudnevPointPlaneBound
      (((hU F).mono_const (le_max_left C_rud 1)).rudnevPointPlaneBound p)
      zero_le_one hY hY0 hZ hcard

end RudnevEnergyCorollaries

end Finset
