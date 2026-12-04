module

public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Normal Cone Calculus, Riesz Identification, and Proximal Normals

This module extends `PaperLib.Optimization.VariationalAnalysis.NormalCone` with calculus rules
for Fréchet and norm-limiting normal cones, explicit constraint cones, the inner-product Riesz
bridge, and the proximal-to-Fréchet normal inclusion:

1. **Linear equivalence transport and product rules**: transport along continuous linear
   equivalences, binary product rules on `E × F`, and finite-indexed product rules on `∀ i, E i`.
2. **Explicit constraint cones**: exact Fréchet and limiting normal cones for `Set.univ`,
   singletons `{x₀}`, lower half-lines `Set.Iic K ⊆ ℝ`, linear subspaces `W : Submodule ℝ E`,
   and diagonals `Set.diagonal E ⊆ E × E`.
3. **Hilbert-space Riesz bridge and proximal normals**: `innerFrechetNormalCone` and
   `innerLimitingNormalCone`, sequential characterization in complete inner product spaces,
   explicit primal cones (`univ`, `{x₀}`, `Iic K`, subspaces, `WithLp 2 (E × F)`, diagonals,
   `PiLp 2 E`), proximal-to-Fréchet inclusion, and nearest-point existence in proper spaces.
4. **Non-vacuity witnesses**: positive and negative witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `VariationalAnalysis.mem_frechetNormalCone_preimage_iff`,
  `VariationalAnalysis.mem_limitingNormalCone_preimage_iff`,
  `VariationalAnalysis.mem_frechetNormalCone_prod_iff`,
  `VariationalAnalysis.mem_limitingNormalCone_prod_iff`,
  `VariationalAnalysis.mem_frechetNormalCone_pi_iff`,
  `VariationalAnalysis.mem_limitingNormalCone_pi_iff`.
- `VariationalAnalysis.frechetNormalCone_univ`, `VariationalAnalysis.limitingNormalCone_univ`,
  `VariationalAnalysis.frechetNormalCone_singleton_self`,
  `VariationalAnalysis.limitingNormalCone_singleton_self`,
  `VariationalAnalysis.mem_frechetNormalCone_Iic_iff`,
  `VariationalAnalysis.mem_limitingNormalCone_Iic_iff`,
  `VariationalAnalysis.mem_frechetNormalCone_submodule_iff`,
  `VariationalAnalysis.mem_limitingNormalCone_submodule_iff_mem_closure`,
  `VariationalAnalysis.mem_limitingNormalCone_submodule_iff`,
  `VariationalAnalysis.mem_frechetNormalCone_diagonal_iff`,
  `VariationalAnalysis.mem_limitingNormalCone_diagonal_iff`.
- `VariationalAnalysis.innerFrechetNormalCone`, `VariationalAnalysis.innerLimitingNormalCone`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_Iic_iff`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_diagonal_iff`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_piLp_iff`,
  `VariationalAnalysis.sub_mem_innerFrechetNormalCone_of_isMinOn_norm`,
  `VariationalAnalysis.sub_mem_innerLimitingNormalCone_of_isMinOn_norm`,
  `VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed`.
-/

@[expose] public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Linear Equivalence Transport and Product Rules -/

section TransportAndProd

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma frechetNormalCone_preimage_imp (e : E ≃L[ℝ] F) {S : Set F} {x : E}
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ frechetNormalCone (e ⁻¹' S) x) :
    ξ.comp (e.symm : F →L[ℝ] E) ∈ frechetNormalCone S (e x) := by
  rw [mem_frechetNormalCone_iff_exists_pos] at hξ ⊢
  refine ⟨hξ.1, fun ε hε ↦ ?_⟩
  let M : ℝ := ‖(e.symm : F →L[ℝ] E)‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ, hδ, hball⟩ := hξ.2 (ε / M) (div_pos hε hM)
  refine ⟨δ / M, div_pos hδ hM, fun y hy hynorm ↦ ?_⟩
  have hsub : e.symm y - x = e.symm (y - e x) := by rw [map_sub, e.symm_apply_apply]
  have hnorm_le : ‖e.symm y - x‖ ≤ M * ‖y - e x‖ := by
    rw [hsub]
    exact ((e.symm : F →L[ℝ] E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
  have hlt : ‖e.symm y - x‖ < δ :=
    hnorm_le.trans_lt (by rwa [lt_div_iff₀ hM, mul_comm] at hynorm)
  calc (ξ.comp (e.symm : F →L[ℝ] E)) (y - e x) = ξ (e.symm y - x) := by rw [hsub]; rfl
    _ ≤ (ε / M) * ‖e.symm y - x‖ := hball (e.symm y) (by simpa using hy) hlt
    _ ≤ (ε / M) * (M * ‖y - e x‖) := mul_le_mul_of_nonneg_left hnorm_le (div_pos hε hM).le
    _ = ε * ‖y - e x‖ := by field_simp

/-- Transport of Fréchet normal cones along a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem mem_frechetNormalCone_preimage_iff (e : E ≃L[ℝ] F) {S : Set F} {x : E}
    {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetNormalCone (e ⁻¹' S) x ↔
      ξ.comp (e.symm : F →L[ℝ] E) ∈ frechetNormalCone S (e x) := by
  refine ⟨frechetNormalCone_preimage_imp e, fun h ↦ ?_⟩
  have hback := frechetNormalCone_preimage_imp e.symm (S := e ⁻¹' S) (x := e x)
    (by have heq : e.symm ⁻¹' (e ⁻¹' S) = S := by ext y; simp
        rwa [heq])
  have hcomp : (ξ.comp (e.symm : F →L[ℝ] E)).comp (e : E →L[ℝ] F) = ξ := by ext v; simp
  simpa [hcomp] using hback

/-- Transport of norm-limiting normal cones along a continuous linear equivalence
`e : E ≃L[ℝ] F`. -/
theorem mem_limitingNormalCone_preimage_iff (e : E ≃L[ℝ] F) {S : Set F} {x : E}
    {ξ : E →L[ℝ] ℝ} :
    ξ ∈ limitingNormalCone (e ⁻¹' S) x ↔
      ξ.comp (e.symm : F →L[ℝ] E) ∈ limitingNormalCone S (e x) := by
  constructor
  · rintro ⟨u, η, hmem, hu, hη⟩
    exact ⟨fun n ↦ e (u n), fun n ↦ (η n).comp (e.symm : F →L[ℝ] E),
      fun n ↦ (mem_frechetNormalCone_preimage_iff e).1 (hmem n),
      (e.continuous.tendsto x).comp hu,
      (((ContinuousLinearMap.compL ℝ F E ℝ).flip (e.symm : F →L[ℝ] E)).continuous.tendsto ξ).comp
        hη⟩
  · rintro ⟨u, η, hmem, hu, hη⟩
    have hcomp_ξ : (ξ.comp (e.symm : F →L[ℝ] E)).comp (e : E →L[ℝ] F) = ξ := by ext v; simp
    refine ⟨fun n ↦ e.symm (u n), fun n ↦ (η n).comp (e : E →L[ℝ] F), fun n ↦ ?_,
      ?_, ?_⟩
    · rw [mem_frechetNormalCone_preimage_iff e]
      have hcomp : ((η n).comp (e : E →L[ℝ] F)).comp (e.symm : F →L[ℝ] E) = η n := by ext v; simp
      simpa [hcomp] using hmem n
    · have h := (e.symm.continuous.tendsto (e x)).comp hu
      rwa [e.symm_apply_apply] at h
    · have h := (((ContinuousLinearMap.compL ℝ E F ℝ).flip (e : E →L[ℝ] F)).continuous.tendsto
        (ξ.comp (e.symm : F →L[ℝ] E))).comp hη
      change Tendsto (fun n ↦ (η n).comp (e : E →L[ℝ] F)) atTop (𝓝 ((ξ.comp _).comp _)) at h
      rwa [hcomp_ξ] at h

/-- Binary product rule for Fréchet normal cones: a functional `ξ : (E × F) →L[ℝ] ℝ` belongs to
`frechetNormalCone (S₁ ×ˢ S₂) (x₁, x₂)` iff its restrictions along `inl` and `inr` belong to
`frechetNormalCone S₁ x₁` and `frechetNormalCone S₂ x₂`. -/
theorem mem_frechetNormalCone_prod_iff {S₁ : Set E} {S₂ : Set F} {x₁ : E} {x₂ : F}
    {ξ : (E × F) →L[ℝ] ℝ} :
    ξ ∈ frechetNormalCone (S₁ ×ˢ S₂) (x₁, x₂) ↔
      ξ.comp (.inl ℝ E F) ∈ frechetNormalCone S₁ x₁ ∧
        ξ.comp (.inr ℝ E F) ∈ frechetNormalCone S₂ x₂ := by
  simp only [mem_frechetNormalCone_iff_exists_pos, mem_prod]
  constructor
  · rintro ⟨⟨hx₁, hx₂⟩, h⟩
    refine ⟨⟨hx₁, fun ε hε ↦ ?_⟩, ⟨hx₂, fun ε hε ↦ ?_⟩⟩
    · obtain ⟨δ, hδ, hball⟩ := h ε hε
      refine ⟨δ, hδ, fun y₁ hy₁ hnorm ↦ ?_⟩
      have hsub : (y₁, x₂) - (x₁, x₂) = (y₁ - x₁, (0 : F)) := by ext <;> simp
      have hprod : ‖(y₁, x₂) - (x₁, x₂)‖ = ‖y₁ - x₁‖ := by
        rw [hsub, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      simpa [hsub, hprod] using hball (y₁, x₂) ⟨hy₁, hx₂⟩ (hprod.symm ▸ hnorm)
    · obtain ⟨δ, hδ, hball⟩ := h ε hε
      refine ⟨δ, hδ, fun y₂ hy₂ hnorm ↦ ?_⟩
      have hsub : (x₁, y₂) - (x₁, x₂) = ((0 : E), y₂ - x₂) := by ext <;> simp
      have hprod : ‖(x₁, y₂) - (x₁, x₂)‖ = ‖y₂ - x₂‖ := by
        rw [hsub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      simpa [hsub, hprod] using hball (x₁, y₂) ⟨hx₁, hy₂⟩ (hprod.symm ▸ hnorm)
  · rintro ⟨⟨hx₁, h₁⟩, ⟨hx₂, h₂⟩⟩
    refine ⟨⟨hx₁, hx₂⟩, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hball₁⟩ := h₁ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := h₂ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hnorm ↦ ?_⟩
    have hn₁ : ‖y.1 - x₁‖ ≤ ‖y - (x₁, x₂)‖ := norm_fst_le (y - (x₁, x₂))
    have hn₂ : ‖y.2 - x₂‖ ≤ ‖y - (x₁, x₂)‖ := norm_snd_le (y - (x₁, x₂))
    have hb₁ := hball₁ y.1 hy.1 (hn₁.trans_lt (hnorm.trans_le (min_le_left _ _)))
    have hb₂ := hball₂ y.2 hy.2 (hn₂.trans_lt (hnorm.trans_le (min_le_right _ _)))
    have hdecomp : y - (x₁, x₂) = ContinuousLinearMap.inl ℝ E F (y.1 - x₁) +
        ContinuousLinearMap.inr ℝ E F (y.2 - x₂) := by ext <;> simp
    conv_lhs => rw [hdecomp, map_add]
    have h1 := mul_le_mul_of_nonneg_left hn₁ (half_pos hε).le
    have h2 := mul_le_mul_of_nonneg_left hn₂ (half_pos hε).le
    change ξ.comp (.inl ℝ E F) (y.1 - x₁) + ξ.comp (.inr ℝ E F) (y.2 - x₂) ≤ _
    linarith

/-- Binary product rule for norm-limiting normal cones in `E × F`. -/
theorem mem_limitingNormalCone_prod_iff {S₁ : Set E} {S₂ : Set F} {x₁ : E} {x₂ : F}
    {ξ : (E × F) →L[ℝ] ℝ} :
    ξ ∈ limitingNormalCone (S₁ ×ˢ S₂) (x₁, x₂) ↔
      ξ.comp (.inl ℝ E F) ∈ limitingNormalCone S₁ x₁ ∧
        ξ.comp (.inr ℝ E F) ∈ limitingNormalCone S₂ x₂ := by
  constructor
  · rintro ⟨u, η, hmem, hu, hη⟩
    exact ⟨⟨fun n ↦ (u n).1, fun n ↦ (η n).comp (.inl ℝ E F),
        fun n ↦ (mem_frechetNormalCone_prod_iff.1 (hmem n)).1,
        (continuous_fst.tendsto (x₁, x₂)).comp hu,
        (((ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip
          (.inl ℝ E F)).continuous.tendsto ξ).comp hη⟩,
      ⟨fun n ↦ (u n).2, fun n ↦ (η n).comp (.inr ℝ E F),
        fun n ↦ (mem_frechetNormalCone_prod_iff.1 (hmem n)).2,
        (continuous_snd.tendsto (x₁, x₂)).comp hu,
        (((ContinuousLinearMap.compL ℝ F (E × F) ℝ).flip
          (.inr ℝ E F)).continuous.tendsto ξ).comp hη⟩⟩
  · rintro ⟨⟨u₁, η₁, hmem₁, hu₁, hη₁⟩, ⟨u₂, η₂, hmem₂, hu₂, hη₂⟩⟩
    refine ⟨fun n ↦ (u₁ n, u₂ n),
      fun n ↦ (η₁ n).comp (.fst ℝ E F) + (η₂ n).comp (.snd ℝ E F),
      fun n ↦ ?_, hu₁.prodMk_nhds hu₂, ?_⟩
    · rw [mem_frechetNormalCone_prod_iff]
      have h1 : ((η₁ n).comp (.fst ℝ E F) + (η₂ n).comp (.snd ℝ E F)).comp (.inl ℝ E F) =
          η₁ n := by ext v; simp
      have h2 : ((η₁ n).comp (.fst ℝ E F) + (η₂ n).comp (.snd ℝ E F)).comp (.inr ℝ E F) =
          η₂ n := by ext v; simp
      rw [h1, h2]; exact ⟨hmem₁ n, hmem₂ n⟩
    · have hlim₁ := (((ContinuousLinearMap.compL ℝ (E × F) E ℝ).flip
        (.fst ℝ E F)).continuous.tendsto (ξ.comp (.inl ℝ E F))).comp hη₁
      have hlim₂ := (((ContinuousLinearMap.compL ℝ (E × F) F ℝ).flip
        (.snd ℝ E F)).continuous.tendsto (ξ.comp (.inr ℝ E F))).comp hη₂
      have hsum : (ξ.comp (.inl ℝ E F)).comp (.fst ℝ E F) +
          (ξ.comp (.inr ℝ E F)).comp (.snd ℝ E F) = ξ := by
        ext p <;> simp [show ((0 : E), (0 : F)) = 0 from rfl]
      have hadd := hlim₁.add hlim₂
      change Tendsto (fun n ↦ (η₁ n).comp (.fst ℝ E F) + (η₂ n).comp (.snd ℝ E F)) atTop
        (𝓝 ((ξ.comp (.inl ℝ E F)).comp (.fst ℝ E F) +
          (ξ.comp (.inr ℝ E F)).comp (.snd ℝ E F))) at hadd
      rwa [hsum] at hadd

end TransportAndProd

section PiProd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Finite-indexed product rule for Fréchet normal cones in `∀ i : ι, E i`. -/
theorem mem_frechetNormalCone_pi_iff {S : ∀ i, Set (E i)} {x : ∀ i, E i}
    {ξ : (∀ i, E i) →L[ℝ] ℝ} :
    ξ ∈ frechetNormalCone (Set.univ.pi S) x ↔
      ∀ i, ξ.comp (.single ℝ E i) ∈ frechetNormalCone (S i) (x i) := by
  simp only [mem_frechetNormalCone_iff_exists_pos, mem_univ_pi]
  constructor
  · rintro ⟨hx, h⟩ i
    refine ⟨hx i, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun yᵢ hyᵢ hnorm ↦ ?_⟩
    let y : ∀ j, E j := Function.update x i yᵢ
    have hy_mem : ∀ j, y j ∈ S j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [y] using hyᵢ
      · simpa [y, hji] using hx j
    have hsub : y - x = Pi.single i (yᵢ - x i) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [y]
      · simp [y, hji]
    have hynorm : ‖y - x‖ = ‖yᵢ - x i‖ := by
      rw [hsub]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_)
        (by simpa using norm_le_pi_norm (Pi.single i (yᵢ - x i)) i)
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hineq := hball y hy_mem (hynorm.symm ▸ hnorm)
    rw [hynorm, hsub] at hineq
    exact hineq
  · intro h
    refine ⟨fun i ↦ (h i).1, fun ε hε ↦ ?_⟩
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine ⟨1, zero_lt_one, fun y _ _ ↦ ?_⟩
      have hyx : y - x = 0 := Subsingleton.elim _ _
      rw [hyx, map_zero, norm_zero, mul_zero]
    · let N : ℝ := (Fintype.card ι : ℝ)
      have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
      have hex : ∀ i, ∃ δ > (0 : ℝ), ∀ yᵢ ∈ S i, ‖yᵢ - x i‖ < δ →
          ξ.comp (.single ℝ E i) (yᵢ - x i) ≤ (ε / N) * ‖yᵢ - x i‖ :=
        fun i ↦ (h i).2 (ε / N) (div_pos hε hN)
      choose δ hδ hball using hex
      let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
      have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hδ i
      refine ⟨δ₀, hδ₀, fun y hy hnorm ↦ ?_⟩
      rw [← ContinuousLinearMap.sum_comp_single ℝ E ξ (y - x)]
      calc ∑ i, ξ.comp (.single ℝ E i) (y i - x i)
          ≤ ∑ i, (ε / N) * ‖y i - x i‖ := Finset.sum_le_sum fun i _ ↦ hball i (y i) (hy i)
            ((norm_le_pi_norm (y - x) i).trans_lt
              (hnorm.trans_le (Finset.inf'_le δ (Finset.mem_univ i))))
        _ ≤ ∑ _i : ι, (ε / N) * ‖y - x‖ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) i) (div_pos hε hN).le
        _ = ε * ‖y - x‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change N * ((ε / N) * ‖y - x‖) = ε * ‖y - x‖; field_simp

/-- Finite-indexed product rule for norm-limiting normal cones in `∀ i : ι, E i`. -/
theorem mem_limitingNormalCone_pi_iff {S : ∀ i, Set (E i)} {x : ∀ i, E i}
    {ξ : (∀ i, E i) →L[ℝ] ℝ} :
    ξ ∈ limitingNormalCone (Set.univ.pi S) x ↔
      ∀ i, ξ.comp (.single ℝ E i) ∈ limitingNormalCone (S i) (x i) := by
  constructor
  · rintro ⟨u, η, hmem, hu, hη⟩ i
    exact ⟨fun n ↦ u n i, fun n ↦ (η n).comp (.single ℝ E i),
      fun n ↦ (mem_frechetNormalCone_pi_iff.1 (hmem n)) i,
      (continuous_apply i |>.tendsto x).comp hu,
      (((ContinuousLinearMap.compL ℝ (E i) (∀ j, E j) ℝ).flip
        (.single ℝ E i)).continuous.tendsto ξ).comp hη⟩
  · intro h
    choose u η hmem hu hη using h
    refine ⟨fun n i ↦ u i n, fun n ↦ ∑ i, (η i n).comp (.proj (R := ℝ) (φ := E) i),
      fun n ↦ ?_, tendsto_pi_nhds.2 hu, ?_⟩
    · rw [mem_frechetNormalCone_pi_iff]
      intro j
      have heq : (∑ i, (η i n).comp (.proj (R := ℝ) (φ := E) i)).comp (.single ℝ E j) = η j n := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [heq]; exact hmem j n
    · have hsum : ∑ i, (ξ.comp (.single ℝ E i)).comp (.proj (R := ℝ) (φ := E) i) = ξ := by
        ext v
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply]
        exact ContinuousLinearMap.sum_comp_single ℝ E ξ v
      rw [← hsum]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      exact (((ContinuousLinearMap.compL ℝ (∀ j, E j) (E i) ℝ).flip
        (.proj (R := ℝ) (φ := E) i)).continuous.tendsto (ξ.comp (.single ℝ E i))).comp (hη i)

end PiProd

/-! ### Explicit Constraint Cones -/

section ExplicitCones

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- At `x₀`, every continuous linear functional is Fréchet normal to the singleton `{x₀}`. -/
@[simp]
theorem frechetNormalCone_singleton_self (x₀ : E) :
    frechetNormalCone ({x₀} : Set E) x₀ = Set.univ := by
  ext ξ
  simp only [mem_frechetNormalCone_iff_exists_pos, mem_singleton_iff, mem_univ, iff_true,
    true_and]
  exact fun _ _ ↦ ⟨1, zero_lt_one, fun _ hy _ ↦ by subst hy; simp⟩

/-- At `x₀`, every continuous linear functional is limiting normal to the singleton `{x₀}`. -/
@[simp]
theorem limitingNormalCone_singleton_self (x₀ : E) :
    limitingNormalCone ({x₀} : Set E) x₀ = Set.univ :=
  Set.eq_univ_of_univ_subset <| frechetNormalCone_singleton_self x₀ ▸
    frechetNormalCone_subset_limitingNormalCone ({x₀} : Set E) x₀

end ExplicitCones

section ExplicitConesNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the whole space `Set.univ`, the Fréchet normal cone at any `x` is `{0}`. -/
@[simp]
theorem frechetNormalCone_univ (x : E) :
    frechetNormalCone (Set.univ : Set E) x = {0} :=
  frechetNormalCone_eq_singleton_zero_of_mem_nhds Filter.univ_mem

/-- On the whole space `Set.univ`, the norm-limiting normal cone at any `x` is `{0}`. -/
@[simp]
theorem limitingNormalCone_univ (x : E) :
    limitingNormalCone (Set.univ : Set E) x = {0} :=
  limitingNormalCone_eq_singleton_zero_of_isOpen isOpen_univ (mem_univ x)

/-- Away from `x₀`, the norm-limiting normal cone to `{x₀}` is empty. -/
theorem limitingNormalCone_singleton_of_ne {x₀ x : E} (hx : x ≠ x₀) :
    limitingNormalCone ({x₀} : Set E) x = ∅ :=
  eq_empty_of_forall_notMem fun ξ hξ ↦ hx <| mem_singleton_iff.1 <|
    mem_of_isClosed_of_nonempty_limitingNormalCone isClosed_singleton ⟨ξ, hξ⟩

/-- Explicit Fréchet normal cone to a lower half-line `Set.Iic K ⊆ ℝ`. -/
theorem mem_frechetNormalCone_Iic_iff {K x : ℝ} {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ frechetNormalCone (Set.Iic K) x ↔ x ≤ K ∧ 0 ≤ ξ 1 ∧ (x < K → ξ = 0) := by
  by_cases hx : x ≤ K
  · rw [mem_frechetNormalCone_iff_of_convex (convex_Iic K) hx]
    have hmul (t : ℝ) : ξ t = t * ξ 1 := by simpa [smul_eq_mul] using ξ.map_smul t (1 : ℝ)
    constructor
    · intro h
      have hnonneg : 0 ≤ ξ 1 := by
        have h1 := h (x - 1) (show x - 1 ≤ K by linarith)
        rw [show x - 1 - x = -1 by ring, hmul] at h1; linarith
      refine ⟨hx, hnonneg, fun hlt ↦ ContinuousLinearMap.ext_ring ?_⟩
      have h2 := h K le_rfl
      rw [hmul] at h2
      exact le_antisymm (nonpos_of_mul_nonpos_right h2 (sub_pos.2 hlt)) hnonneg
    · rintro ⟨_, hnonneg, hlt⟩ y hy
      rcases eq_or_lt_of_le hx with rfl | hstrict
      · rw [hmul]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) hnonneg
      · rw [hlt hstrict]; simp
  · exact ⟨fun h ↦ False.elim (hx h.1), fun h ↦ False.elim (hx h.1)⟩

/-- Explicit norm-limiting normal cone to a lower half-line `Set.Iic K ⊆ ℝ`. -/
theorem mem_limitingNormalCone_Iic_iff {K x : ℝ} {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ limitingNormalCone (Set.Iic K) x ↔ x ≤ K ∧ 0 ≤ ξ 1 ∧ (x < K → ξ = 0) := by
  by_cases hx : x ≤ K
  · rw [limitingNormalCone_eq_frechetNormalCone_of_convex (convex_Iic K) hx,
      mem_frechetNormalCone_Iic_iff]
  · exact ⟨fun h ↦ False.elim (hx (mem_of_isClosed_of_nonempty_limitingNormalCone isClosed_Iic
      ⟨ξ, h⟩)), fun h ↦ False.elim (hx h.1)⟩

/-- Explicit Fréchet normal cone to a linear subspace `W : Submodule ℝ E`: a functional is Fréchet
normal at `x` iff `x ∈ W` and `ξ` annihilates `W`. -/
theorem mem_frechetNormalCone_submodule_iff {W : Submodule ℝ E} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetNormalCone (W : Set E) x ↔ x ∈ W ∧ ∀ w ∈ W, ξ w = 0 := by
  by_cases hx : x ∈ W
  · rw [mem_frechetNormalCone_iff_of_convex W.convex hx]
    refine ⟨fun h ↦ ⟨hx, fun w hw ↦ ?_⟩, fun ⟨_, h⟩ y hy ↦ by
      rw [h (y - x) (W.sub_mem hy hx)]⟩
    have hpos := h (x + w) (W.add_mem hx hw)
    have hneg := h (x - w) (W.sub_mem hx hw)
    rw [add_sub_cancel_left] at hpos
    rw [sub_sub_cancel_left, map_neg] at hneg
    linarith
  · exact ⟨fun h ↦ False.elim (hx h.1), fun h ↦ False.elim (hx h.1)⟩

/-- Explicit norm-limiting normal cone to an arbitrary linear subspace `W : Submodule ℝ E`:
`ξ ∈ limitingNormalCone W x` iff `x ∈ closure W` and `ξ` annihilates `W`. -/
theorem mem_limitingNormalCone_submodule_iff_mem_closure {W : Submodule ℝ E} {x : E}
    {ξ : E →L[ℝ] ℝ} :
    ξ ∈ limitingNormalCone (W : Set E) x ↔ x ∈ closure (W : Set E) ∧ ∀ w ∈ W, ξ w = 0 := by
  constructor
  · rintro ⟨u, η, hmem, hu, hη⟩
    refine ⟨mem_closure_of_tendsto hu (Eventually.of_forall fun n ↦ (hmem n).1), fun w hw ↦ ?_⟩
    have hlim := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto ξ).comp hη
    have hzero : ∀ n, ((ContinuousLinearMap.apply ℝ ℝ w) ∘ η) n = 0 :=
      fun n ↦ (mem_frechetNormalCone_submodule_iff.1 (hmem n)).2 w hw
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hzero n).symm)
  · rintro ⟨hx, hann⟩
    obtain ⟨u, huW, hu⟩ := mem_closure_iff_seq_limit.1 hx
    exact ⟨u, fun _ ↦ ξ, fun n ↦ mem_frechetNormalCone_submodule_iff.2 ⟨huW n, hann⟩,
      hu, tendsto_const_nhds⟩

/-- Explicit norm-limiting normal cone to a closed linear subspace `W : Submodule ℝ E`. -/
theorem mem_limitingNormalCone_submodule_iff {W : Submodule ℝ E} (hW : IsClosed (W : Set E))
    {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ limitingNormalCone (W : Set E) x ↔ x ∈ W ∧ ∀ w ∈ W, ξ w = 0 := by
  rw [mem_limitingNormalCone_submodule_iff_mem_closure, hW.closure_eq]; rfl

private lemma convex_diagonal : Convex ℝ (Set.diagonal E) := fun p hp q hq a b _ _ _ ↦ by
  change a • p.1 + b • q.1 = a • p.2 + b • q.2
  rw [mem_diagonal_iff.1 hp, mem_diagonal_iff.1 hq]

/-- Explicit Fréchet normal cone to the diagonal `Set.diagonal E ⊆ E × E` at `(x, x)`:
`ξ` is normal iff `ξ.comp (.inl ℝ E E) + ξ.comp (.inr ℝ E E) = 0`. -/
theorem mem_frechetNormalCone_diagonal_iff {x : E} {ξ : (E × E) →L[ℝ] ℝ} :
    ξ ∈ frechetNormalCone (Set.diagonal E) (x, x) ↔
      ξ.comp (.inl ℝ E E) + ξ.comp (.inr ℝ E E) = 0 := by
  rw [mem_frechetNormalCone_iff_of_convex convex_diagonal (mem_diagonal x)]
  have hsum (w : E) : (ξ.comp (.inl ℝ E E) + ξ.comp (.inr ℝ E E)) w = ξ (w, w) := by
    change ξ (w, 0) + ξ (0, w) = ξ (w, w); rw [← map_add]; congr 1; ext <;> simp
  constructor
  · intro h; ext w
    change (ξ.comp (.inl ℝ E E) + ξ.comp (.inr ℝ E E)) w = 0; rw [hsum w]
    have hpos : ξ (w, w) ≤ 0 := by
      simpa using h (x + w, x + w) (mem_diagonal (x + w))
    have hneg : ξ (-w, -w) ≤ 0 := by
      have hsub : (x - w, x - w) - (x, x) = (-w, -w) := by ext <;> simp
      simpa [hsub] using h (x - w, x - w) (mem_diagonal (x - w))
    have hneg' : -ξ (w, w) ≤ 0 := by rwa [show (-w, -w) = -(w, w) from rfl, map_neg] at hneg
    linarith
  · intro h p hp
    have hsub : p - (x, x) = (p.1 - x, p.1 - x) := by ext <;> simp [mem_diagonal_iff.1 hp]
    rw [hsub, ← hsum, h]; simp

/-- Explicit norm-limiting normal cone to the diagonal `Set.diagonal E ⊆ E × E` at `(x, x)`. -/
theorem mem_limitingNormalCone_diagonal_iff {x : E} {ξ : (E × E) →L[ℝ] ℝ} :
    ξ ∈ limitingNormalCone (Set.diagonal E) (x, x) ↔
      ξ.comp (.inl ℝ E E) + ξ.comp (.inr ℝ E E) = 0 := by
  rw [limitingNormalCone_eq_frechetNormalCone_of_convex convex_diagonal (mem_diagonal x),
    mem_frechetNormalCone_diagonal_iff]

end ExplicitConesNormed

/-! ### Real Inner Product Space Riesz Bridge and Proximal Normals -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma innerSL_eq_zero_iff {v : E} : innerSL ℝ v = (0 : E →L[ℝ] ℝ) ↔ v = 0 := by
  simpa [map_zero] using (innerSL_inj (𝕜 := ℝ) (x := v) (y := (0 : E)))

/-- The primal (Riesz-identified) Fréchet normal cone to `S : Set E` at `x : E` in a real inner
product space, consisting of all `v : E` whose dual functional `innerSL ℝ v` lies in
`frechetNormalCone S x`. -/
def innerFrechetNormalCone (S : Set E) (x : E) : Set E :=
  {v | innerSL ℝ v ∈ frechetNormalCone S x}

/-- Definitional unfolding of `VariationalAnalysis.innerFrechetNormalCone`. -/
theorem innerFrechetNormalCone_def (S : Set E) (x : E) :
    innerFrechetNormalCone S x = {v | innerSL ℝ v ∈ frechetNormalCone S x} := rfl

/-- Membership characterization for `VariationalAnalysis.innerFrechetNormalCone`. -/
@[simp, grind =]
theorem mem_innerFrechetNormalCone_iff {S : Set E} {x v : E} :
    v ∈ innerFrechetNormalCone S x ↔ innerSL ℝ v ∈ frechetNormalCone S x := Iff.rfl

/-- Metric `ε`-`δ` characterization of `VariationalAnalysis.innerFrechetNormalCone`. -/
theorem mem_innerFrechetNormalCone_iff_exists_pos {S : Set E} {x v : E} :
    v ∈ innerFrechetNormalCone S x ↔
      x ∈ S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ y ∈ S, ‖y - x‖ < δ → ⟪v, y - x⟫ ≤ ε * ‖y - x‖ := by
  rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff_exists_pos]; rfl

/-- The primal (Riesz-identified) norm-limiting normal cone to `S : Set E` at `x : E` in a real
inner product space, consisting of all `v : E` whose dual functional `innerSL ℝ v` lies in
`limitingNormalCone S x`. -/
def innerLimitingNormalCone (S : Set E) (x : E) : Set E :=
  {v | innerSL ℝ v ∈ limitingNormalCone S x}

/-- Definitional unfolding of `VariationalAnalysis.innerLimitingNormalCone`. -/
theorem innerLimitingNormalCone_def (S : Set E) (x : E) :
    innerLimitingNormalCone S x = {v | innerSL ℝ v ∈ limitingNormalCone S x} := rfl

/-- Membership characterization for `VariationalAnalysis.innerLimitingNormalCone`. -/
@[simp, grind =]
theorem mem_innerLimitingNormalCone_iff {S : Set E} {x v : E} :
    v ∈ innerLimitingNormalCone S x ↔ innerSL ℝ v ∈ limitingNormalCone S x := Iff.rfl

/-- Every primal Fréchet normal belongs to the primal limiting normal cone. -/
theorem innerFrechetNormalCone_subset_innerLimitingNormalCone (S : Set E) (x : E) :
    innerFrechetNormalCone S x ⊆ innerLimitingNormalCone S x :=
  fun _ hv ↦ frechetNormalCone_subset_limitingNormalCone S x hv

/-- Zero belongs to `innerFrechetNormalCone S x` iff `x ∈ S`. -/
@[grind =]
theorem zero_mem_innerFrechetNormalCone_iff {S : Set E} {x : E} :
    (0 : E) ∈ innerFrechetNormalCone S x ↔ x ∈ S := by
  rw [mem_innerFrechetNormalCone_iff, map_zero, zero_mem_frechetNormalCone_iff]

/-- `innerFrechetNormalCone S x` is closed under addition. -/
theorem add_mem_innerFrechetNormalCone {S : Set E} {x v₁ v₂ : E}
    (h₁ : v₁ ∈ innerFrechetNormalCone S x) (h₂ : v₂ ∈ innerFrechetNormalCone S x) :
    v₁ + v₂ ∈ innerFrechetNormalCone S x := by
  rw [mem_innerFrechetNormalCone_iff, map_add]; exact add_mem_frechetNormalCone h₁ h₂

/-- `innerFrechetNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_innerFrechetNormalCone {S : Set E} {x v : E} {c : ℝ}
    (hc : 0 ≤ c) (hv : v ∈ innerFrechetNormalCone S x) :
    c • v ∈ innerFrechetNormalCone S x := by
  rw [mem_innerFrechetNormalCone_iff, map_smul]; exact smul_mem_frechetNormalCone hc hv

/-- `innerLimitingNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_innerLimitingNormalCone {S : Set E} {x v : E} {c : ℝ}
    (hc : 0 ≤ c) (hv : v ∈ innerLimitingNormalCone S x) :
    c • v ∈ innerLimitingNormalCone S x := by
  rw [mem_innerLimitingNormalCone_iff, map_smul]; exact smul_mem_limitingNormalCone hc hv

/-- `innerFrechetNormalCone S x` is closed in `E`. -/
theorem isClosed_innerFrechetNormalCone (S : Set E) (x : E) :
    IsClosed (innerFrechetNormalCone S x) :=
  (isClosed_frechetNormalCone S x).preimage (innerSL ℝ).continuous

/-- `innerLimitingNormalCone S x` is closed in `E`. -/
theorem isClosed_innerLimitingNormalCone (S : Set E) (x : E) :
    IsClosed (innerLimitingNormalCone S x) :=
  (isClosed_limitingNormalCone S x).preimage (innerSL ℝ).continuous

/-- Sequential characterization of `innerLimitingNormalCone` in a real Hilbert space (complete
real inner product space): `v ∈ innerLimitingNormalCone S x` iff there exist sequences `u n ∈ S`
converging to `x` and `w n ∈ innerFrechetNormalCone S (u n)` converging to `v`. -/
theorem mem_innerLimitingNormalCone_iff_exists_seq [CompleteSpace E] {S : Set E} {x v : E} :
    v ∈ innerLimitingNormalCone S x ↔
      ∃ (u w : ℕ → E), (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 x) ∧ Tendsto w atTop (𝓝 v) ∧
        ∀ n, w n ∈ innerFrechetNormalCone S (u n) := by
  constructor
  · rintro ⟨u, η, hmem, hu, hη⟩
    let e := InnerProductSpace.toDual ℝ E
    refine ⟨u, fun n ↦ e.symm (η n), fun n ↦ (hmem n).1, hu, ?_, fun n ↦ ?_⟩
    · have hcont := (e.symm.continuous.tendsto (innerSL ℝ v)).comp hη
      have hinv : e.symm (innerSL ℝ v) = v := e.symm_apply_apply v
      change Tendsto (fun n ↦ e.symm (η n)) atTop (𝓝 (e.symm (innerSL ℝ v))) at hcont
      rwa [hinv] at hcont
    · rw [mem_innerFrechetNormalCone_iff]
      have heq : innerSL ℝ (e.symm (η n)) = η n := e.apply_symm_apply (η n)
      rw [heq]; exact hmem n
  · rintro ⟨u, w, _, hu, hw, hmem⟩
    exact ⟨u, fun n ↦ innerSL ℝ (w n), hmem, hu, ((innerSL ℝ).continuous.tendsto v).comp hw⟩

/-- On the whole space `Set.univ`, `innerFrechetNormalCone` at any `x` is `{0}`. -/
@[simp]
theorem innerFrechetNormalCone_univ (x : E) :
    innerFrechetNormalCone (Set.univ : Set E) x = {0} := by
  ext v; simp [mem_innerFrechetNormalCone_iff, frechetNormalCone_univ, innerSL_eq_zero_iff]

/-- On the whole space `Set.univ`, `innerLimitingNormalCone` at any `x` is `{0}`. -/
@[simp]
theorem innerLimitingNormalCone_univ (x : E) :
    innerLimitingNormalCone (Set.univ : Set E) x = {0} := by
  ext v; simp [mem_innerLimitingNormalCone_iff, limitingNormalCone_univ, innerSL_eq_zero_iff]

/-- At `x₀`, `innerFrechetNormalCone {x₀} x₀ = Set.univ`. -/
@[simp]
theorem innerFrechetNormalCone_singleton_self (x₀ : E) :
    innerFrechetNormalCone ({x₀} : Set E) x₀ = Set.univ := by
  ext v; simp [mem_innerFrechetNormalCone_iff, frechetNormalCone_singleton_self]

/-- At `x₀`, `innerLimitingNormalCone {x₀} x₀ = Set.univ`. -/
@[simp]
theorem innerLimitingNormalCone_singleton_self (x₀ : E) :
    innerLimitingNormalCone ({x₀} : Set E) x₀ = Set.univ := by
  ext v; simp [mem_innerLimitingNormalCone_iff, limitingNormalCone_singleton_self]

/-- Explicit primal Fréchet normal cone to a lower half-line `Set.Iic K ⊆ ℝ`. -/
theorem mem_innerFrechetNormalCone_Iic_iff {K x v : ℝ} :
    v ∈ innerFrechetNormalCone (Set.Iic K) x ↔ x ≤ K ∧ 0 ≤ v ∧ (x < K → v = 0) := by
  rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_Iic_iff, innerSL_eq_zero_iff]
  simp

/-- Explicit primal limiting normal cone to a lower half-line `Set.Iic K ⊆ ℝ`. -/
theorem mem_innerLimitingNormalCone_Iic_iff {K x v : ℝ} :
    v ∈ innerLimitingNormalCone (Set.Iic K) x ↔ x ≤ K ∧ 0 ≤ v ∧ (x < K → v = 0) := by
  rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_Iic_iff, innerSL_eq_zero_iff]
  simp

/-- Explicit primal Fréchet normal cone to a linear subspace `W : Submodule ℝ E`:
`v ∈ innerFrechetNormalCone W x` iff `x ∈ W` and `v ∈ Wᗮ`. -/
theorem mem_innerFrechetNormalCone_submodule_iff {W : Submodule ℝ E} {x v : E} :
    v ∈ innerFrechetNormalCone (W : Set E) x ↔ x ∈ W ∧ v ∈ Wᗮ := by
  rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_submodule_iff,
    Submodule.mem_orthogonal']; rfl

/-- Explicit primal limiting normal cone to a closed linear subspace `W : Submodule ℝ E`. -/
theorem mem_innerLimitingNormalCone_submodule_iff {W : Submodule ℝ E} (hW : IsClosed (W : Set E))
    {x v : E} :
    v ∈ innerLimitingNormalCone (W : Set E) x ↔ x ∈ W ∧ v ∈ Wᗮ := by
  rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_submodule_iff hW,
    Submodule.mem_orthogonal']; rfl

private lemma innerSL_prodLp_comp_inl {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : WithLp 2 (E × F)) :
    ((innerSL ℝ v).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm : (E × F) →L[ℝ] WithLp 2 (E × F))).comp
        (.inl ℝ E F) = innerSL ℝ v.fst := by
  ext u; simp [WithLp.prod_inner_apply]

private lemma innerSL_prodLp_comp_inr {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : WithLp 2 (E × F)) :
    ((innerSL ℝ v).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm : (E × F) →L[ℝ] WithLp 2 (E × F))).comp
        (.inr ℝ E F) = innerSL ℝ v.snd := by
  ext u; simp [WithLp.prod_inner_apply]

/-- Binary product rule for `innerFrechetNormalCone` in the `L²` product inner product space
`WithLp 2 (E × F)`. -/
theorem mem_innerFrechetNormalCone_prodLp_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {S₁ : Set E} {S₂ : Set F} {x v : WithLp 2 (E × F)} :
    v ∈ innerFrechetNormalCone (WithLp.ofLp ⁻¹' (S₁ ×ˢ S₂)) x ↔
      v.fst ∈ innerFrechetNormalCone S₁ x.fst ∧ v.snd ∈ innerFrechetNormalCone S₂ x.snd := by
  rw [mem_innerFrechetNormalCone_iff]
  change innerSL ℝ v ∈
    frechetNormalCone ((WithLp.prodContinuousLinearEquiv 2 ℝ E F) ⁻¹' (S₁ ×ˢ S₂)) x ↔ _
  rw [mem_frechetNormalCone_preimage_iff (WithLp.prodContinuousLinearEquiv 2 ℝ E F),
    WithLp.prodContinuousLinearEquiv_apply, mem_frechetNormalCone_prod_iff,
    innerSL_prodLp_comp_inl, innerSL_prodLp_comp_inr]; rfl

/-- Binary product rule for `innerLimitingNormalCone` in the `L²` product inner product space
`WithLp 2 (E × F)`. -/
theorem mem_innerLimitingNormalCone_prodLp_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {S₁ : Set E} {S₂ : Set F} {x v : WithLp 2 (E × F)} :
    v ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' (S₁ ×ˢ S₂)) x ↔
      v.fst ∈ innerLimitingNormalCone S₁ x.fst ∧ v.snd ∈ innerLimitingNormalCone S₂ x.snd := by
  rw [mem_innerLimitingNormalCone_iff]
  change innerSL ℝ v ∈
    limitingNormalCone ((WithLp.prodContinuousLinearEquiv 2 ℝ E F) ⁻¹' (S₁ ×ˢ S₂)) x ↔ _
  rw [mem_limitingNormalCone_preimage_iff (WithLp.prodContinuousLinearEquiv 2 ℝ E F),
    WithLp.prodContinuousLinearEquiv_apply, mem_limitingNormalCone_prod_iff,
    innerSL_prodLp_comp_inl, innerSL_prodLp_comp_inr]; rfl

/-- Explicit primal Fréchet normal cone to the diagonal `WithLp.ofLp ⁻¹' Set.diagonal E` in
`WithLp 2 (E × E)` at `(x, x)`. -/
theorem mem_innerFrechetNormalCone_diagonal_iff {x : E} {v : WithLp 2 (E × E)} :
    v ∈ innerFrechetNormalCone (WithLp.ofLp ⁻¹' Set.diagonal E) (WithLp.toLp 2 (x, x)) ↔
      v.fst + v.snd = 0 := by
  rw [mem_innerFrechetNormalCone_iff]
  change innerSL ℝ v ∈
    frechetNormalCone ((WithLp.prodContinuousLinearEquiv 2 ℝ E E) ⁻¹' Set.diagonal E)
      (WithLp.toLp 2 (x, x)) ↔ _
  rw [mem_frechetNormalCone_preimage_iff (WithLp.prodContinuousLinearEquiv 2 ℝ E E)]
  change _ ∈ frechetNormalCone (Set.diagonal E) (x, x) ↔ _
  rw [mem_frechetNormalCone_diagonal_iff, innerSL_prodLp_comp_inl, innerSL_prodLp_comp_inr,
    ← map_add, innerSL_eq_zero_iff]

/-- Explicit primal limiting normal cone to the diagonal `WithLp.ofLp ⁻¹' Set.diagonal E` in
`WithLp 2 (E × E)` at `(x, x)`. -/
theorem mem_innerLimitingNormalCone_diagonal_iff {x : E} {v : WithLp 2 (E × E)} :
    v ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' Set.diagonal E) (WithLp.toLp 2 (x, x)) ↔
      v.fst + v.snd = 0 := by
  rw [mem_innerLimitingNormalCone_iff]
  change innerSL ℝ v ∈
    limitingNormalCone ((WithLp.prodContinuousLinearEquiv 2 ℝ E E) ⁻¹' Set.diagonal E)
      (WithLp.toLp 2 (x, x)) ↔ _
  rw [mem_limitingNormalCone_preimage_iff (WithLp.prodContinuousLinearEquiv 2 ℝ E E)]
  change _ ∈ limitingNormalCone (Set.diagonal E) (x, x) ↔ _
  rw [mem_limitingNormalCone_diagonal_iff, innerSL_prodLp_comp_inl, innerSL_prodLp_comp_inr,
    ← map_add, innerSL_eq_zero_iff]

/-- Nearest-point proximal-to-Fréchet normal inclusion: if `z ∈ S` minimizes `‖x - ·‖` over `S`
in a real inner product space `E`, then `x - z ∈ innerFrechetNormalCone S z`. -/
theorem sub_mem_innerFrechetNormalCone_of_isMinOn_norm {S : Set E} {x z : E}
    (hz : z ∈ S) (hmin : ∀ y ∈ S, ‖x - z‖ ≤ ‖x - y‖) :
    x - z ∈ innerFrechetNormalCone S z := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨hz, fun ε hε ↦ ⟨2 * ε, by positivity, fun y hy hnorm ↦ ?_⟩⟩
  have hsq : ‖x - z‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x - z), norm_nonneg (x - y)]) (hmin y hy)
  rw [show x - y = (x - z) - (y - z) by abel, norm_sub_sq_real (x - z) (y - z)] at hsq
  have hprox : ⟪x - z, y - z⟫ ≤ (1 / 2) * ‖y - z‖ ^ 2 := by linarith
  exact hprox.trans (by nlinarith [norm_nonneg (y - z)])

/-- Nearest-point proximal-to-limiting normal inclusion: if `z ∈ S` minimizes `‖x - ·‖` over `S`
in a real inner product space `E`, then `x - z ∈ innerLimitingNormalCone S z`. -/
theorem sub_mem_innerLimitingNormalCone_of_isMinOn_norm {S : Set E} {x z : E}
    (hz : z ∈ S) (hmin : ∀ y ∈ S, ‖x - z‖ ≤ ‖x - y‖) :
    x - z ∈ innerLimitingNormalCone S z :=
  innerFrechetNormalCone_subset_innerLimitingNormalCone S z
    (sub_mem_innerFrechetNormalCone_of_isMinOn_norm hz hmin)

/-- Existence of a nearest-point Fréchet normal in a proper real inner product space: for any
nonempty closed `S : Set E` and any `x : E`, there exists `z ∈ S` achieving
`‖x - z‖ = Metric.infDist x S` with `x - z ∈ innerFrechetNormalCone S z`. -/
theorem exists_mem_innerFrechetNormalCone_of_isClosed [ProperSpace E] {S : Set E}
    (hS : IsClosed S) (hne : S.Nonempty) (x : E) :
    ∃ z ∈ S, ‖x - z‖ = Metric.infDist x S ∧ x - z ∈ innerFrechetNormalCone S z := by
  obtain ⟨z, hz, hdist⟩ := hS.exists_infDist_eq_dist hne x
  have hnorm : ‖x - z‖ = Metric.infDist x S := by rw [← dist_eq_norm, hdist]
  refine ⟨z, hz, hnorm, sub_mem_innerFrechetNormalCone_of_isMinOn_norm hz fun y hy ↦ ?_⟩
  rw [hnorm, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy

end InnerProduct

section InnerPiLp

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

private lemma innerSL_piLp_comp_single [DecidableEq ι] (v : PiLp 2 E) (i : ι) :
    ((innerSL ℝ v).comp
      ((PiLp.continuousLinearEquiv 2 ℝ E).symm : (∀ j, E j) →L[ℝ] PiLp 2 E)).comp
        (.single ℝ E i) = innerSL ℝ (v i) := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.single_apply, PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [real_inner_comm]
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Finite-indexed product rule for `innerFrechetNormalCone` in `PiLp 2 E` (including
`EuclideanSpace ℝ ι`). -/
theorem mem_innerFrechetNormalCone_piLp_iff {S : ∀ i, Set (E i)} {x v : PiLp 2 E} :
    v ∈ innerFrechetNormalCone (WithLp.ofLp ⁻¹' (Set.univ.pi S)) x ↔
      ∀ i, v i ∈ innerFrechetNormalCone (S i) (x i) := by
  classical
  rw [mem_innerFrechetNormalCone_iff]
  change innerSL ℝ v ∈
    frechetNormalCone ((PiLp.continuousLinearEquiv 2 ℝ E) ⁻¹' (Set.univ.pi S)) x ↔ _
  rw [mem_frechetNormalCone_preimage_iff (PiLp.continuousLinearEquiv 2 ℝ E),
    mem_frechetNormalCone_pi_iff]
  refine forall_congr' fun i ↦ ?_
  rw [innerSL_piLp_comp_single, PiLp.continuousLinearEquiv_apply]; rfl

/-- Finite-indexed product rule for `innerLimitingNormalCone` in `PiLp 2 E` (including
`EuclideanSpace ℝ ι`). -/
theorem mem_innerLimitingNormalCone_piLp_iff {S : ∀ i, Set (E i)} {x v : PiLp 2 E} :
    v ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' (Set.univ.pi S)) x ↔
      ∀ i, v i ∈ innerLimitingNormalCone (S i) (x i) := by
  classical
  rw [mem_innerLimitingNormalCone_iff]
  change innerSL ℝ v ∈
    limitingNormalCone ((PiLp.continuousLinearEquiv 2 ℝ E) ⁻¹' (Set.univ.pi S)) x ↔ _
  rw [mem_limitingNormalCone_preimage_iff (PiLp.continuousLinearEquiv 2 ℝ E),
    mem_limitingNormalCone_pi_iff]
  refine forall_congr' fun i ↦ ?_
  rw [innerSL_piLp_comp_single, PiLp.continuousLinearEquiv_apply]; rfl

end InnerPiLp

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: `1 ∈ innerFrechetNormalCone (Set.Iic 0) 0`. -/
theorem one_mem_innerFrechetNormalCone_Iic_zero :
    (1 : ℝ) ∈ innerFrechetNormalCone (Set.Iic (0 : ℝ)) 0 :=
  mem_innerFrechetNormalCone_Iic_iff.2 ⟨le_rfl, zero_le_one, fun h ↦ absurd h (lt_irrefl 0)⟩

/-- Negative witness on `ℝ`: `-1 ∉ innerFrechetNormalCone (Set.Iic 0) 0`. -/
theorem neg_one_notMem_innerFrechetNormalCone_Iic_zero :
    (-1 : ℝ) ∉ innerFrechetNormalCone (Set.Iic (0 : ℝ)) 0 := by
  rw [mem_innerFrechetNormalCone_Iic_iff]; norm_num

/-- Positive witness on `ℝ`: `1 ∈ innerLimitingNormalCone (Set.Iic 0) 0`. -/
theorem one_mem_innerLimitingNormalCone_Iic_zero :
    (1 : ℝ) ∈ innerLimitingNormalCone (Set.Iic (0 : ℝ)) 0 :=
  mem_innerLimitingNormalCone_Iic_iff.2 ⟨le_rfl, zero_le_one, fun h ↦ absurd h (lt_irrefl 0)⟩

/-- Negative witness on `ℝ`: `-1 ∉ innerLimitingNormalCone (Set.Iic 0) 0`. -/
theorem neg_one_notMem_innerLimitingNormalCone_Iic_zero :
    (-1 : ℝ) ∉ innerLimitingNormalCone (Set.Iic (0 : ℝ)) 0 := by
  rw [mem_innerLimitingNormalCone_Iic_iff]; norm_num

/-- Positive product-cone witness on `EuclideanSpace ℝ (Fin 2)`: for the half-space
`(-∞, 0] × ℝ`, the outward normal `e₀` belongs to the limiting normal cone at `0`. -/
theorem single_zero_mem_innerLimitingNormalCone_prod_witness :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹'
          (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Iic (0 : ℝ) else Set.univ))
        (0 : EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_innerLimitingNormalCone_piLp_iff]
  intro i; fin_cases i
  · simpa using one_mem_innerLimitingNormalCone_Iic_zero
  · simp [innerLimitingNormalCone_univ]

/-- Negative product-cone witness on `EuclideanSpace ℝ (Fin 2)`: for the half-space
`(-∞, 0] × ℝ`, the tangential vector `e₁` does not belong to the limiting normal cone at `0`. -/
theorem single_one_notMem_innerLimitingNormalCone_prod_witness :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∉
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹'
          (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Iic (0 : ℝ) else Set.univ))
        (0 : EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_innerLimitingNormalCone_piLp_iff]
  intro h; have h1 := h 1; simp [innerLimitingNormalCone_univ] at h1

/-- Positive diagonal witness on `EuclideanSpace ℝ (Fin 2)`: `(e₀, -e₀)` belongs to the
primal limiting normal cone to the diagonal at `(0, 0)`. -/
theorem mem_innerLimitingNormalCone_diagonal_eucl2_witness :
    WithLp.toLp 2
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' Set.diagonal (EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2)))) := by
  rw [mem_innerLimitingNormalCone_diagonal_iff]; simp

/-- Negative diagonal witness on `EuclideanSpace ℝ (Fin 2)`: `(e₀, e₀)` does not belong to the
primal limiting normal cone to the diagonal at `(0, 0)`. -/
theorem notMem_innerLimitingNormalCone_diagonal_eucl2_witness :
    WithLp.toLp 2
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∉
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' Set.diagonal (EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2)))) := by
  rw [mem_innerLimitingNormalCone_diagonal_iff]
  intro h
  have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := by
    have h' : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := h
    rw [h']; rfl
  simp at h0

end Witnesses

end VariationalAnalysis
