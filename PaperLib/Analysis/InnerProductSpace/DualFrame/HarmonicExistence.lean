module

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame

import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Harmonic

/-!
# Dimension Characterization for Frames and Equal-Norm Parseval Frames

Characterization of finite-dimensional Hilbert spaces `E` over `𝕜` (`[RCLike 𝕜]`) admitting
`ι`-indexed finite frames and equal-norm Parseval frames (`finrank 𝕜 E ≤ Fintype.card ι`), proved
by rescaling the harmonic unit-norm tight frame construction from
`PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Harmonic`.

## Main declarations

* `FiniteFrame.exists_isFrame_iff`, `FiniteFrame.exists_isEqualNormParseval_iff`,
  `FiniteFrame.nonempty_isEqualNormParseval_iff`.
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace FiniteFrame

/-! ### Dimension Characterization for Equal-Norm Parseval Frames -/

section HarmonicExistence

/-- **Dimension characterization for finite frames.** A finite-dimensional Hilbert space `E` admits
an `ι`-indexed frame if and only if `finrank 𝕜 E ≤ Fintype.card ι`. -/
theorem exists_isFrame_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι] :
    (∃ Φ : ι → E, IsFrame 𝕜 Φ) ↔ finrank 𝕜 E ≤ Fintype.card ι := by
  classical
  refine ⟨fun ⟨Φ, ⟨A, _, hA, _, hbounds⟩⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hspan : Submodule.span 𝕜 (Set.range Φ) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      by_contra hmem
      let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range Φ)
      let y : E := S.starProjection x
      let z : E := x - y
      have hz_ne : z ≠ 0 := sub_ne_zero.mpr fun hxy ↦ hmem (hxy ▸ S.starProjection_apply_mem x)
      have hz_orth : ∀ i : ι, ⟪Φ i, z⟫_𝕜 = 0 := fun i ↦ by
        have hmem_i : Φ i ∈ S := Submodule.subset_span ⟨i, rfl⟩
        rw [← inner_conj_symm, S.starProjection_inner_eq_zero x (Φ i) hmem_i, map_zero]
      have hlo := hbounds z |>.1
      simp only [hz_orth, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at hlo
      have hpos : 0 < A * ‖z‖ ^ 2 := mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hz_ne))
      linarith
    calc finrank 𝕜 E = finrank 𝕜 (⊤ : Submodule 𝕜 E) := (finrank_top 𝕜 E).symm
      _ = finrank 𝕜 (Submodule.span 𝕜 (Set.range Φ)) := by rw [hspan]
      _ ≤ (Set.range Φ).toFinset.card := finrank_span_le_card (R := 𝕜) (M := E) (Set.range Φ)
      _ = Fintype.card (Set.range Φ) := Set.toFinset_card (Set.range Φ)
      _ ≤ Fintype.card ι := Fintype.card_range_le Φ
  · let b := stdOrthonormalBasis 𝕜 E
    let f : Fin (finrank 𝕜 E) ↪ ι :=
      (Fin.castLEEmb hle).trans (Fintype.equivFin ι).symm.toEmbedding
    let Φ : ι → E := fun i ↦ if hi : i ∈ Set.range f then b (Classical.choose hi) else 0
    have hparseval : IsParseval 𝕜 Φ := by
      refine isParseval_iff.mpr fun x ↦ ?_
      have hinj : Function.Injective f := f.injective
      have hsplit : ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ∑ k : Fin (finrank 𝕜 E), ‖⟪b k, x⟫_𝕜‖ ^ 2 := by
        calc ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2
            = ∑ i ∈ Finset.univ.image f, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := by
                rw [← Finset.sum_subset (Finset.subset_univ _)]
                intro i _ hi
                have hnot : i ∉ Set.range f := by
                  rintro ⟨k, rfl⟩
                  exact hi (Finset.mem_image_of_mem f (Finset.mem_univ k))
                have hΦ0 : Φ i = 0 := by dsimp [Φ]; simp [hnot]
                rw [hΦ0, inner_zero_left, norm_zero, sq, mul_zero]
          _ = ∑ k : Fin (finrank 𝕜 E), ‖⟪Φ (f k), x⟫_𝕜‖ ^ 2 :=
                Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h)
          _ = ∑ k : Fin (finrank 𝕜 E), ‖⟪b k, x⟫_𝕜‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hk : f k ∈ Set.range f := ⟨k, rfl⟩
                have hΦk : Φ (f k) = b k := by
                  dsimp [Φ]
                  simp [hk]
                rw [hΦk]
      rw [hsplit, b.sum_sq_norm_inner_right]
    exact ⟨Φ, hparseval.isFrame⟩

/-- **Dimension characterization for equal-norm Parseval frames.** A finite-dimensional Hilbert
space `E` over `𝕜` (`[RCLike 𝕜]`) admits an `ι`-indexed equal-norm Parseval frame if and only if
`finrank 𝕜 E ≤ Fintype.card ι`. -/
theorem exists_isEqualNormParseval_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι] :
    (∃ Φ : ι → E, IsEqualNormParseval 𝕜 Φ) ↔ finrank 𝕜 E ≤ Fintype.card ι := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ exists_isFrame_iff.mp ⟨Φ, hΦ.isFrame⟩, fun hle ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with hn0 | hn_pos
  · refine ⟨0, isParseval_iff.mpr fun x ↦ ?_, isEqualNorm_iff.mpr fun _ _ ↦ rfl⟩
    have hx : x = 0 := by
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn0
      exact Subsingleton.elim x 0
    simp [hx]
  · obtain ⟨Ψ, hΨ⟩ :=
      PaperLib.FiniteFrame.exists_isUnitNormTight (𝕜 := 𝕜) (E := E) (ι := ι) hn_pos hle
    obtain ⟨A, hΨt⟩ := hΨ.exists_isTight
    have hA : 0 < A := hΨt.pos
    let Φ : ι → E := fun i ↦ (((Real.sqrt A)⁻¹ : ℝ) : 𝕜) • Ψ i
    refine ⟨Φ, isParseval_iff.mpr fun x ↦ ?_, isEqualNorm_iff.mpr fun i j ↦ ?_⟩
    · have hterm (i : ι) : ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = A⁻¹ * ‖⟪Ψ i, x⟫_𝕜‖ ^ 2 := by
        rw [show Φ i = (((Real.sqrt A)⁻¹ : ℝ) : 𝕜) • Ψ i from rfl, inner_smul_left,
          RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hA)), mul_pow, inv_pow, Real.sq_sqrt hA.le]
      simp_rw [hterm]
      rw [← Finset.mul_sum, hΨt.sum_norm_inner_sq x, ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
    · simp only [Φ, norm_smul, hΨ.isUnitNorm.norm_eq i, hΨ.isUnitNorm.norm_eq j]

/-- Equivalence between nonemptiness of `{Φ : ι → E | IsEqualNormParseval 𝕜 Φ}` and
`finrank 𝕜 E ≤ Fintype.card ι`. -/
theorem nonempty_isEqualNormParseval_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι] :
    Nonempty {Φ : ι → E // IsEqualNormParseval 𝕜 Φ} ↔ finrank 𝕜 E ≤ Fintype.card ι := by
  rw [← exists_isEqualNormParseval_iff (𝕜 := 𝕜) (E := E) (ι := ι)]
  exact ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨Φ, hΦ⟩, fun ⟨Φ, hΦ⟩ ↦ ⟨⟨Φ, hΦ⟩⟩⟩

end HarmonicExistence

end FiniteFrame
