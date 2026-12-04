module

public import PaperLib.Analysis.InnerProductSpace.RieszFischer.Defs

/-!
# Biorthogonal Riesz–Fischer Duality and Riesz Basis Characterizations

Hilbert-space duality between Riesz–Fischer families and Bessel families over `𝕜` (`[RCLike 𝕜]`),
together with sharp Riesz-basis criteria and `ℓ²(ℕ, ℂ)` sharpness witnesses:

1. **Casazza–Christensen–Li–Lindner biorthogonal duality**:
   - `PaperLib.InnerProductSpace.IsBiorthogonal.exists_rieszFischer_bound_of_isBesselFamily` and
     `PaperLib.InnerProductSpace.IsBiorthogonal.isRieszFischerFamily_of_isBesselFamily`: any family
     biorthogonal to a Bessel family is a Riesz–Fischer family.
   - `PaperLib.InnerProductSpace.IsRieszFischerFamily.exists_isBiorthogonal_isBesselFamily`: any
     Riesz–Fischer family `v` in a complete Hilbert space admits a biorthogonal Bessel partner `g`
     constructed explicitly via `hv.momentSolutionCLM (lp.single 2 j 1)`.
   - `PaperLib.InnerProductSpace.isRieszFischerFamily_iff_exists_isBiorthogonal_isBesselFamily`:
     a family in a complete Hilbert space is Riesz–Fischer if and only if it admits a biorthogonal
     Bessel partner.
2. **Stoeva's theorem, Christensen's characterization, and Riesz-basis criteria for biorthogonal
   Riesz sequences and Riesz–Fischer pairs**:
   - `IsRieszBasis.of_isBiorthogonal_of_isRieszSequence_of_isCompleteFamily` (in
     `PaperLib.InnerProductSpace`): if `(v, g)` is biorthogonal and `g` is a complete
     `(A, B)`-Riesz sequence, then `g` is an `(A, B)`-Riesz basis and `v` is a `(B⁻¹, A⁻¹)`-Riesz
     basis.
   - `PaperLib.InnerProductSpace.exists_isRieszBasis_of_isBiorthogonal_of_isBesselFamily`
     (Stoeva's theorem): if `(v, g)` are biorthogonal Bessel families and at least one of `v` or
     `g` is complete, then both `v` and `g` are Riesz bases.
   - `PaperLib.InnerProductSpace.exists_isRieszBasis_iff_complete_bessel_biorthogonal`
     (Christensen's characterization): `v` is a Riesz basis if and only if `v` is a complete
     Bessel family admitting a complete biorthogonal Bessel partner.
   - `PaperLib.InnerProductSpace.exists_isRieszBasis_of_isBiorthogonal_of_isRieszFischerFamily` and
     `exists_isRieszBasis_iff_dual_complete_of_isBiorthogonal_of_isRieszFischerFamily`
     (in `PaperLib.InnerProductSpace`) characterize biorthogonal Riesz–Fischer pairs: if `(v, g)`
     are biorthogonal Riesz–Fischer families and both `v` and `g` are complete in `H`, then both
     `v` and `g` are Riesz bases for `H`; when `v` is complete, both are Riesz bases if and only
     if `g` is complete.
3. **Sharpness and non-vacuity witnesses on `lp (fun _ : ℕ ↦ ℂ) 2`**:
   - `PaperLib.InnerProductSpace.isRieszFischerFamily_shiftedAugmentFamily`,
     `PaperLib.InnerProductSpace.isRieszFischerFamily_shiftedDualFamily`,
     `PaperLib.InnerProductSpace.not_exists_isBesselFamily_shiftedAugmentFamily`,
     `PaperLib.InnerProductSpace.exists_biorthogonal_rieszFischer_one_complete_not_rieszBasis_l2`,
     `PaperLib.InnerProductSpace.exists_biorthogonal_rieszFischer_dual_complete_not_rieszBasis_l2`,
     `PaperLib.InnerProductSpace.exists_biorthogonal_rieszFischer_both_complete_isRieszBasis_l2`.

## Main results

- `PaperLib.InnerProductSpace.IsBiorthogonal.exists_rieszFischer_bound_of_isBesselFamily`,
  `PaperLib.InnerProductSpace.IsBiorthogonal.isRieszFischerFamily_of_isBesselFamily`,
  `PaperLib.InnerProductSpace.IsRieszFischerFamily.exists_isBiorthogonal_isBesselFamily`,
  `PaperLib.InnerProductSpace.isRieszFischerFamily_iff_exists_isBiorthogonal_isBesselFamily`.
- `PaperLib.InnerProductSpace.exists_isRieszBasis_of_isBiorthogonal_of_isBesselFamily_left`,
  `PaperLib.InnerProductSpace.exists_isRieszBasis_of_isBiorthogonal_of_isBesselFamily`,
  `PaperLib.InnerProductSpace.exists_isRieszBasis_iff_complete_bessel_biorthogonal`,
  `PaperLib.InnerProductSpace.exists_isRieszBasis_of_isBiorthogonal_of_isRieszFischerFamily`,
  `IsRieszBasis.of_isBiorthogonal_of_isRieszSequence_of_isCompleteFamily`, and
  `exists_isRieszBasis_iff_dual_complete_of_isBiorthogonal_of_isRieszFischerFamily`
  (in `PaperLib.InnerProductSpace`).
- `PaperLib.InnerProductSpace.isRieszFischerFamily_shiftedAugmentFamily`,
  `PaperLib.InnerProductSpace.isRieszFischerFamily_shiftedDualFamily`,
  `PaperLib.InnerProductSpace.not_exists_isBesselFamily_shiftedAugmentFamily`,
  `PaperLib.InnerProductSpace.exists_biorthogonal_rieszFischer_one_complete_not_rieszBasis_l2`,
  `PaperLib.InnerProductSpace.exists_biorthogonal_rieszFischer_dual_complete_not_rieszBasis_l2`,
  `PaperLib.InnerProductSpace.exists_biorthogonal_rieszFischer_both_complete_isRieszBasis_l2`.

## References

- P. G. Casazza, O. Christensen, S. Li, and A. M. Lindner,
  *Riesz-Fischer Sequences and Lower Frame Bounds*, Z. Anal. Anwend. **21** (2002), 305–314,
  `doi:10.4171/zaa/1079`.
- R. J. Duffin and A. C. Schaeffer, *A class of nonharmonic Fourier series*,
  Trans. Amer. Math. Soc. **72** (1952), 341–366, `doi:10.1090/s0002-9947-1952-0047179-6`.
- O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
- O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed., Birkhäuser, 2016,
  `doi:10.1007/978-3-319-25613-9`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap _root_.InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace PaperLib.InnerProductSpace

/-! ### Casazza–Christensen–Li–Lindner biorthogonal duality -/

section BiorthogonalDuality

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Casazza–Christensen–Li–Lindner duality (Part a, quantitative bound)**: if `(v, g)` is
biorthogonal and `g` is a `B`-Bessel family, then `v` satisfies Nina Bari's lower Riesz–Fischer
bound with constant `(max B 1)⁻¹ > 0`. -/
theorem IsBiorthogonal.exists_rieszFischer_bound_of_isBesselFamily {v g : ι → H} {B : ℝ}
    (hbio : IsBiorthogonal 𝕜 v g) (hb : IsBesselFamily 𝕜 g B) :
    ∃ A > 0, ∀ (s : Finset ι) (β : ι → 𝕜),
      A * (∑ i ∈ s, ‖β i‖ ^ 2) ≤ ‖∑ i ∈ s, β i • v i‖ ^ 2 := by
  classical
  let M : ℝ := max B 1
  have hM_one : 1 ≤ M := le_max_right B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun s β ↦ ?_⟩
  let y : H := ∑ j ∈ s, β j • v j
  have hinner : ∀ i : ι, ⟪g i, y⟫_𝕜 = if i ∈ s then β i else 0 := fun i ↦ by
    simp only [y, inner_sum, inner_smul_right]
    have hterm : ∑ j ∈ s, β j * ⟪g i, v j⟫_𝕜 = ∑ j ∈ s, if i = j then β j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [hbio.symm.inner_self]
      · simp [hbio.symm.inner_ne hij, hij]
    rw [hterm, Finset.sum_ite_eq s i β]
  have hsum_sq : ∑ i ∈ s, ‖β i‖ ^ 2 ≤ M * ‖y‖ ^ 2 := by
    have h1 : ∑ i ∈ s, ‖β i‖ ^ 2 = ∑ i ∈ s, ‖⟪g i, y⟫_𝕜‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hinner i, hi]
    have h2 : ∑ i ∈ s, ‖⟪g i, y⟫_𝕜‖ ^ 2 ≤ B * ‖y‖ ^ 2 :=
      ((hb.summable y).sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans (hb.tsum_le y)
    have h3 : B * ‖y‖ ^ 2 ≤ M * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left B 1) (sq_nonneg ‖y‖)
    exact h1 ▸ h2.trans h3
  exact (inv_mul_le_iff₀ hM_pos).mpr hsum_sq

/-- **Casazza–Christensen–Li–Lindner duality (Part a)**: any family `v` admitting a biorthogonal
Bessel partner `g` in a complete Hilbert space is a Riesz–Fischer family. -/
theorem IsBiorthogonal.isRieszFischerFamily_of_isBesselFamily {v g : ι → H} {B : ℝ}
    (hbio : IsBiorthogonal 𝕜 v g) (hb : IsBesselFamily 𝕜 g B) :
    IsRieszFischerFamily 𝕜 v := by
  obtain ⟨A, hA, hfin⟩ := IsBiorthogonal.exists_rieszFischer_bound_of_isBesselFamily hbio hb
  exact isRieszFischerFamily_iff_finset.mpr ⟨A, hA, hfin⟩

/-- **Casazza–Christensen–Li–Lindner duality (Part b)**: every Riesz–Fischer family `v` in a
complete Hilbert space admits a biorthogonal Bessel partner `g`, given explicitly by applying
`hv.momentSolutionCLM (lp.single 2 j 1)`. -/
theorem IsRieszFischerFamily.exists_isBiorthogonal_isBesselFamily {v : ι → H}
    (hv : IsRieszFischerFamily 𝕜 v) :
    ∃ g : ι → H, IsBiorthogonal 𝕜 v g ∧ ∃ B : ℝ, IsBesselFamily 𝕜 g B := by
  classical
  let R : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H := hv.momentSolutionCLM
  let g : ι → H := fun j ↦ R (lp.single 2 j (1 : 𝕜))
  refine ⟨g, isBiorthogonal_iff_ite.mpr fun i j ↦ ?_, ‖R‖ ^ 2,
    isBesselFamily_iff.mpr ⟨sq_nonneg ‖R‖, fun x ↦ ?_⟩⟩
  · simp only [g, R, hv.inner_momentSolutionCLM, lp.single_apply, Pi.single_apply]
  · have hfin : ∀ s : Finset ι, ∑ j ∈ s, ‖⟪g j, x⟫_𝕜‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖x‖ ^ 2 := fun s ↦ by
      set S : ℝ := ∑ j ∈ s, ‖⟪g j, x⟫_𝕜‖ ^ 2
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
      · rw [← hS0]; positivity
      · let u : lp (fun _ : ι ↦ 𝕜) 2 := ∑ j ∈ s, lp.single 2 j (⟪g j, x⟫_𝕜)
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hu_norm : ‖u‖ ^ 2 = S := by
          have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2)
            (by rw [h2]; positivity) (fun j ↦ ⟪g j, x⟫_𝕜) s
          rw [h2] at hn
          simpa [u, S, Real.rpow_two] using hn
        have hRu : R u = ∑ j ∈ s, ⟪g j, x⟫_𝕜 • g j := by
          simp only [u, map_sum, g]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsm := lp.single_smul (E := fun _ : ι ↦ 𝕜) (2 : ℝ≥0∞) j (⟪g j, x⟫_𝕜) (1 : 𝕜)
          have hsm' :
              lp.single (E := fun _ : ι ↦ 𝕜) 2 j (⟪g j, x⟫_𝕜) =
                ⟪g j, x⟫_𝕜 • lp.single (E := fun _ : ι ↦ 𝕜) 2 j (1 : 𝕜) := by
            simpa [smul_eq_mul, mul_one] using hsm
          rw [hsm', map_smul]
        have hinner : RCLike.re ⟪R u, x⟫_𝕜 = S := by
          rw [hRu, sum_inner]
          simp only [S, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow, map_sum,
            RCLike.ofReal_re]
        have hle : S ≤ ‖R‖ * ‖u‖ * ‖x‖ := by
          calc S = RCLike.re ⟪R u, x⟫_𝕜 := hinner.symm
            _ ≤ ‖⟪R u, x⟫_𝕜‖ := RCLike.re_le_norm _
            _ ≤ ‖R u‖ * ‖x‖ := norm_inner_le_norm (R u) x
            _ ≤ (‖R‖ * ‖u‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (R.le_opNorm u) (norm_nonneg x)
        have hsq : S * S ≤ S * (‖R‖ ^ 2 * ‖x‖ ^ 2) := by
          calc S * S = S ^ 2 := (sq S).symm
            _ ≤ (‖R‖ * ‖u‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hS_nonneg hle 2
            _ = ‖R‖ ^ 2 * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by ring
            _ = S * (‖R‖ ^ 2 * ‖x‖ ^ 2) := by rw [hu_norm]; ring
        exact le_of_mul_le_mul_left hsq hSpos
    have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- **Casazza–Christensen–Li–Lindner characterization**: in a complete Hilbert space `H`,
`v : ι → H` is a Riesz–Fischer family if and only if there exists a Bessel family `g : ι → H`
biorthogonal to `v`. -/
theorem isRieszFischerFamily_iff_exists_isBiorthogonal_isBesselFamily {v : ι → H} :
    IsRieszFischerFamily 𝕜 v ↔
      ∃ g : ι → H, IsBiorthogonal 𝕜 v g ∧ ∃ B : ℝ, IsBesselFamily 𝕜 g B :=
  ⟨fun hv ↦ hv.exists_isBiorthogonal_isBesselFamily,
    fun ⟨_, hbio, _, hb⟩ ↦ IsBiorthogonal.isRieszFischerFamily_of_isBesselFamily hbio hb⟩

end BiorthogonalDuality

/-! ### Stoeva's theorem, Christensen's characterization, and Riesz basis criteria -/

section RieszBasisCriteria

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Riesz-basis criterion for biorthogonal Riesz sequences**: if `(v, g)` is biorthogonal in a
complete Hilbert space `H` and `g` is a complete `(A, B)`-Riesz sequence in `H`, then `g` is an
`(A, B)`-Riesz basis for `H` and `v` is a `(B⁻¹, A⁻¹)`-Riesz basis for `H`. -/
theorem IsRieszBasis.of_isBiorthogonal_of_isRieszSequence_of_isCompleteFamily {v g : ι → H}
    {A B : ℝ} (hbio : IsBiorthogonal 𝕜 v g) (hr : IsRieszSequence 𝕜 g A B)
    (hc : IsCompleteFamily 𝕜 g) :
    IsRieszBasis 𝕜 g A B ∧ IsRieszBasis 𝕜 v B⁻¹ A⁻¹ := by
  classical
  have hg_basis : IsRieszBasis 𝕜 g A B := isRieszBasis_iff.mpr ⟨hr, isCompleteFamily_iff.mp hc⟩
  have hdual_eq : v = hg_basis.isHilbertFrame.dualFamily :=
    hg_basis.eq_dualFamily_of_biorthogonal (isBiorthogonal_iff_ite.mp hbio)
  exact ⟨hg_basis, hdual_eq ▸ hg_basis.isRieszBasis_dualFamily⟩

/-- **Stoeva's theorem (left-complete form)**: if `(v, g)` is biorthogonal, `v` is a `B₁`-Bessel
family, `g` is a `B₂`-Bessel family, and `v` is complete in `H`, then both `v` and `g` are Riesz
bases for `H`. -/
theorem exists_isRieszBasis_of_isBiorthogonal_of_isBesselFamily_left {v g : ι → H} {B₁ B₂ : ℝ}
    (hbio : IsBiorthogonal 𝕜 v g) (hbv : IsBesselFamily 𝕜 v B₁) (hbg : IsBesselFamily 𝕜 g B₂)
    (hcv : IsCompleteFamily 𝕜 v) :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ∧ (∃ A B : ℝ, IsRieszBasis 𝕜 g A B) := by
  have hrfv : IsRieszFischerFamily 𝕜 v :=
    IsBiorthogonal.isRieszFischerFamily_of_isBesselFamily hbio hbg
  obtain ⟨A, B, hrv⟩ :=
    exists_isRieszSequence_iff_isRieszFischerFamily_and_exists_isBesselFamily.mpr
      ⟨hrfv, B₁, hbv⟩
  obtain ⟨hvb, hgb⟩ :=
    IsRieszBasis.of_isBiorthogonal_of_isRieszSequence_of_isCompleteFamily hbio.symm hrv hcv
  exact ⟨⟨A, B, hvb⟩, ⟨B⁻¹, A⁻¹, hgb⟩⟩

/-- **Stoeva's theorem (Stoeva 2020, Theorem 2.5)**: if two families `v, g : ι → H` in a complete
Hilbert space `H` are biorthogonal, both are Bessel families, and at least one of `v` or `g` is
complete in `H`, then both `v` and `g` are Riesz bases for `H`. -/
theorem exists_isRieszBasis_of_isBiorthogonal_of_isBesselFamily {v g : ι → H} {B₁ B₂ : ℝ}
    (hbio : IsBiorthogonal 𝕜 v g) (hbv : IsBesselFamily 𝕜 v B₁) (hbg : IsBesselFamily 𝕜 g B₂)
    (hc : IsCompleteFamily 𝕜 v ∨ IsCompleteFamily 𝕜 g) :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ∧ (∃ A B : ℝ, IsRieszBasis 𝕜 g A B) := by
  rcases hc with hcv | hcg
  · exact exists_isRieszBasis_of_isBiorthogonal_of_isBesselFamily_left hbio hbv hbg hcv
  · obtain ⟨hgb, hvb⟩ :=
      exists_isRieszBasis_of_isBiorthogonal_of_isBesselFamily_left hbio.symm hbg hbv hcg
    exact ⟨hvb, hgb⟩

/-- **Christensen's characterization of Riesz bases**: in a complete Hilbert space `H`, `v : ι → H`
is a Riesz basis if and only if `v` is a complete Bessel family admitting a complete biorthogonal
Bessel partner `g : ι → H`. -/
theorem exists_isRieszBasis_iff_complete_bessel_biorthogonal {v : ι → H} :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ↔
      IsCompleteFamily 𝕜 v ∧ (∃ B : ℝ, IsBesselFamily 𝕜 v B) ∧
        ∃ g : ι → H, IsBiorthogonal 𝕜 v g ∧ IsCompleteFamily 𝕜 g ∧
          ∃ B' : ℝ, IsBesselFamily 𝕜 g B' := by
  refine ⟨fun ⟨A, B, hvb⟩ ↦ ?_, fun ⟨hcv, ⟨B, hbv⟩, g, hbio, _hcg, ⟨B', hbg⟩⟩ ↦ ?_⟩
  · let g := hvb.isHilbertFrame.dualFamily
    have hbio : IsBiorthogonal 𝕜 v g := by
      classical
      exact isBiorthogonal_iff_ite.mpr hvb.inner_dualFamily_eq_ite
    have hgb := hvb.isRieszBasis_dualFamily
    obtain ⟨hrv, hcv⟩ := isRieszBasis_iff.mp hvb
    obtain ⟨hrg, hcg⟩ := isRieszBasis_iff.mp hgb
    exact ⟨isCompleteFamily_iff.mpr hcv, ⟨B, hrv.isBesselFamily⟩, g, hbio,
      isCompleteFamily_iff.mpr hcg, ⟨A⁻¹, hrg.isBesselFamily⟩⟩
  · exact (exists_isRieszBasis_of_isBiorthogonal_of_isBesselFamily hbio hbv hbg (Or.inl hcv)).1

/-- **Riesz-basis criterion for biorthogonal Riesz–Fischer pairs**: if two families `v, g : ι → H`
in a complete Hilbert space `H` are biorthogonal, both `v` and `g` are Riesz–Fischer families, and
both `v` and `g` are complete in `H`, then both `v` and `g` are Riesz bases for `H`. -/
theorem exists_isRieszBasis_of_isBiorthogonal_of_isRieszFischerFamily {v g : ι → H}
    (hbio : IsBiorthogonal 𝕜 v g) (hrfv : IsRieszFischerFamily 𝕜 v)
    (hrfg : IsRieszFischerFamily 𝕜 g) (hcv : IsCompleteFamily 𝕜 v)
    (hcg : IsCompleteFamily 𝕜 g) :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ∧ (∃ A B : ℝ, IsRieszBasis 𝕜 g A B) := by
  obtain ⟨h, hbio_h, B, hbh⟩ := hrfv.exists_isBiorthogonal_isBesselFamily
  have hgh : g = h := hcv.eq_of_isBiorthogonal hbio hbio_h
  have hbg : IsBesselFamily 𝕜 g B := hgh ▸ hbh
  obtain ⟨A', B', hrg⟩ :=
    exists_isRieszSequence_iff_isRieszFischerFamily_and_exists_isBesselFamily.mpr
      ⟨hrfg, B, hbg⟩
  obtain ⟨hgb, hvb⟩ :=
    IsRieszBasis.of_isBiorthogonal_of_isRieszSequence_of_isCompleteFamily hbio hrg hcg
  exact ⟨⟨B'⁻¹, A'⁻¹, hvb⟩, ⟨A', B', hgb⟩⟩

/-- When `v` and `g` are biorthogonal Riesz–Fischer families in a complete Hilbert space `H` and
`v` is complete in `H`, `v` (equivalently both `v` and `g`) is a Riesz basis for `H` if and only
if `g` is complete in `H`. -/
theorem exists_isRieszBasis_iff_dual_complete_of_isBiorthogonal_of_isRieszFischerFamily
    {v g : ι → H} (hbio : IsBiorthogonal 𝕜 v g) (hrfv : IsRieszFischerFamily 𝕜 v)
    (hrfg : IsRieszFischerFamily 𝕜 g) (hcv : IsCompleteFamily 𝕜 v) :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ↔ IsCompleteFamily 𝕜 g := by
  refine ⟨fun ⟨A, B, hvb⟩ ↦ ?_,
    fun hcg ↦ (exists_isRieszBasis_of_isBiorthogonal_of_isRieszFischerFamily
      hbio hrfv hrfg hcv hcg).1⟩
  have hbio_dual : IsBiorthogonal 𝕜 v hvb.isHilbertFrame.dualFamily := by
    classical
    exact isBiorthogonal_iff_ite.mpr hvb.inner_dualFamily_eq_ite
  have hEq : g = hvb.isHilbertFrame.dualFamily := hcv.eq_of_isBiorthogonal hbio hbio_dual
  rw [hEq]
  exact isCompleteFamily_iff.mpr (isRieszBasis_iff.mp hvb.isRieszBasis_dualFamily).2

end RieszBasisCriteria

/-! ### Sharpness and non-vacuity witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section SharpnessWitnesses

/-- The shifted-augment sequence `f n = e₀ + e_{n+1}` in `ℓ²(ℕ, ℂ)` is a Riesz–Fischer sequence:
for any `c ∈ ℓ²(ℕ, ℂ)`, the right-shifted sequence `x = (0, c₀, c₁, …)` solves
`⟪f n, x⟫_ℂ = c n` for every `n : ℕ`. -/
theorem isRieszFischerFamily_shiftedAugmentFamily :
    IsRieszFischerFamily ℂ shiftedAugmentFamily := by
  rw [isRieszFischerFamily_iff_forall_summable_norm_sq]
  intro c hc
  let f : ℕ → ℂ := fun k ↦ Nat.casesOn k 0 c
  have hf_sum : Summable (fun k : ℕ ↦ ‖f k‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    simpa [f] using hc
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
  let x : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨f, (memℓp_gen_iff hpos).mpr (by simpa [h2, Real.rpow_two] using hf_sum)⟩
  refine ⟨x, fun n ↦ ?_⟩
  rw [shiftedAugmentFamily_apply, inner_add_left, lp.inner_single_left, lp.inner_single_left]
  simp [x, f]

/-- The shifted standard basis sequence `g n = e_{n+1}` in `ℓ²(ℕ, ℂ)` is orthonormal and hence a
Riesz–Fischer sequence. -/
theorem isRieszFischerFamily_shiftedDualFamily :
    IsRieszFischerFamily ℂ shiftedDualFamily := by
  have horth : Orthonormal ℂ shiftedDualFamily := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [shiftedDualFamily_apply, shiftedDualFamily_apply, lp.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact PaperLib.Orthonormal.isRieszFischerFamily horth

/-- The shifted-augment sequence `f n = e₀ + e_{n+1}` in `ℓ²(ℕ, ℂ)` is not a Bessel sequence for
any bound `B : ℝ`: testing against `e₀` gives `|⟪f n, e₀⟫_ℂ|² = 1` for all `n : ℕ`. -/
theorem not_exists_isBesselFamily_shiftedAugmentFamily :
    ¬ ∃ B : ℝ, IsBesselFamily ℂ shiftedAugmentFamily B := by
  rintro ⟨B, hb⟩
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have hsum := hb.summable e₀
  have hval : ∀ n : ℕ, ‖⟪shiftedAugmentFamily n, e₀⟫_ℂ‖ ^ 2 = (1 : ℝ) := fun n ↦ by
    have h0 : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), e₀⟫_ℂ = 1 := by simp [e₀]
    have h1 : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) (1 : ℂ), e₀⟫_ℂ = 0 := by
      simp [e₀, lp.inner_single_left]
    rw [shiftedAugmentFamily_apply, inner_add_left, h0, h1, add_zero, norm_one, one_pow]
  have heq : (fun n : ℕ ↦ ‖⟪shiftedAugmentFamily n, e₀⟫_ℂ‖ ^ 2) = fun _ : ℕ ↦ (1 : ℝ) :=
    funext hval
  rw [heq] at hsum
  have hzero : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
  exact one_ne_zero hzero

/-- **Sharpness counterexample on `ℓ²(ℕ, ℂ)` (primary complete, dual incomplete)**:
`f n = e₀ + e_{n+1}` and `g n = e_{n+1}` are biorthogonal Riesz–Fischer sequences in `ℓ²(ℕ, ℂ)`
and `f` is complete in `ℓ²(ℕ, ℂ)` (in fact `g` is even an orthonormal Riesz sequence), yet `g` is
not complete in `ℓ²(ℕ, ℂ)` and neither `f` nor `g` is a Riesz basis for `ℓ²(ℕ, ℂ)`. -/
theorem exists_biorthogonal_rieszFischer_one_complete_not_rieszBasis_l2 :
    ∃ f g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      IsBiorthogonal ℂ f g ∧
      IsRieszFischerFamily ℂ f ∧
      IsRieszFischerFamily ℂ g ∧
      IsRieszSequence ℂ g 1 1 ∧
      IsCompleteFamily ℂ f ∧
      ¬ IsCompleteFamily ℂ g ∧
      (∀ A B : ℝ, ¬ IsRieszBasis ℂ f A B) ∧
      (∀ A B : ℝ, ¬ IsRieszBasis ℂ g A B) := by
  have hrg : IsRieszSequence ℂ shiftedDualFamily 1 1 := by
    have horth : Orthonormal ℂ shiftedDualFamily := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [shiftedDualFamily_apply, shiftedDualFamily_apply, lp.inner_single_left]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    exact horth.isRieszSequence
  refine ⟨shiftedAugmentFamily, shiftedDualFamily,
    isBiorthogonal_shiftedAugmentFamily,
    isRieszFischerFamily_shiftedAugmentFamily,
    isRieszFischerFamily_shiftedDualFamily,
    hrg,
    isCompleteFamily_shiftedAugmentFamily,
    not_isCompleteFamily_shiftedDualFamily,
    fun A B hfb ↦ not_exists_isBesselFamily_shiftedAugmentFamily
      ⟨B, (isRieszBasis_iff.mp hfb).1.isBesselFamily⟩,
    fun A B hgb ↦ not_isCompleteFamily_shiftedDualFamily
      (isCompleteFamily_iff.mpr (isRieszBasis_iff.mp hgb).2)⟩

/-- **Symmetric sharpness counterexample on `ℓ²(ℕ, ℂ)` (dual complete, primary incomplete)**:
swapping primary and dual in `exists_biorthogonal_rieszFischer_one_complete_not_rieszBasis_l2` shows
that completeness of the biorthogonal partner `g` does not make a Riesz–Fischer sequence `f` a
Riesz basis. -/
theorem exists_biorthogonal_rieszFischer_dual_complete_not_rieszBasis_l2 :
    ∃ f g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      IsBiorthogonal ℂ f g ∧
      IsRieszFischerFamily ℂ f ∧
      IsRieszFischerFamily ℂ g ∧
      IsCompleteFamily ℂ g ∧
      ¬ IsCompleteFamily ℂ f ∧
      (∀ A B : ℝ, ¬ IsRieszBasis ℂ f A B) ∧
      (∀ A B : ℝ, ¬ IsRieszBasis ℂ g A B) := by
  obtain ⟨g, f, hbio, hrfg, hrff, _, hcg, hncf, hnbg, hnbf⟩ :=
    exists_biorthogonal_rieszFischer_one_complete_not_rieszBasis_l2
  exact ⟨f, g, hbio.symm, hrff, hrfg, hcg, hncf, hnbf, hnbg⟩

/-- **Non-vacuity positive witness on `ℓ²(ℕ, ℂ)`**: the non-unit rescaled basis pair
`f n = 2 • e_n` and `g n = (1 / 2) • e_n` forms a biorthogonal pair of complete Riesz–Fischer
sequences in `ℓ²(ℕ, ℂ)`, and both `f` and `g` are Riesz bases for `ℓ²(ℕ, ℂ)` with distinct
non-trivial bounds `(4, 4)` and `(1 / 4, 1 / 4)`. -/
theorem exists_biorthogonal_rieszFischer_both_complete_isRieszBasis_l2 :
    ∃ f g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      IsBiorthogonal ℂ f g ∧
      IsRieszFischerFamily ℂ f ∧
      IsRieszFischerFamily ℂ g ∧
      IsCompleteFamily ℂ f ∧
      IsCompleteFamily ℂ g ∧
      (∃ A B : ℝ, IsRieszBasis ℂ f A B) ∧
      (∃ A B : ℝ, IsRieszBasis ℂ g A B) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
  let f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ (2 : ℂ) • e n
  let g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ (2⁻¹ : ℂ) • e n
  have hbio : IsBiorthogonal ℂ f g := by
    rw [isBiorthogonal_iff_ite]
    intro i j
    simp only [f, g, e, inner_smul_left, inner_smul_right, lp.inner_single_left]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, starRingEnd_apply, star_ofNat]
      norm_num
    · simp [hij]
  have horth_e : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [e, lp.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hbf : IsBesselFamily ℂ f 4 := by
    refine isBesselFamily_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
    have hsum_e := horth_e.isBesselFamily.summable x
    have htsum_e := horth_e.isBesselFamily.tsum_le x
    have hterm : (fun n : ℕ ↦ ‖⟪f n, x⟫_ℂ‖ ^ 2) = fun n : ℕ ↦ 4 * ‖⟪e n, x⟫_ℂ‖ ^ 2 := by
      ext n
      rw [show f n = (2 : ℂ) • e n from rfl, inner_smul_left, norm_mul, RCLike.norm_conj]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2, mul_pow]
      ring
    rw [hterm]
    refine ⟨hsum_e.mul_left 4, ?_⟩
    rw [tsum_mul_left]
    linarith [one_mul (‖x‖ ^ 2)]
  have hbg : IsBesselFamily ℂ g (4⁻¹) := by
    refine isBesselFamily_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
    have hsum_e := horth_e.isBesselFamily.summable x
    have htsum_e := horth_e.isBesselFamily.tsum_le x
    have hterm : (fun n : ℕ ↦ ‖⟪g n, x⟫_ℂ‖ ^ 2) = fun n : ℕ ↦ 4⁻¹ * ‖⟪e n, x⟫_ℂ‖ ^ 2 := by
      ext n
      rw [show g n = (2⁻¹ : ℂ) • e n from rfl, inner_smul_left, norm_mul, RCLike.norm_conj]
      have h2 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
      rw [h2, mul_pow]
      ring
    rw [hterm]
    refine ⟨hsum_e.mul_left (4⁻¹), ?_⟩
    rw [tsum_mul_left]
    linarith [one_mul (‖x‖ ^ 2)]
  have hrf_f : IsRieszFischerFamily ℂ f :=
    IsBiorthogonal.isRieszFischerFamily_of_isBesselFamily hbio hbg
  have hrf_g : IsRieszFischerFamily ℂ g :=
    IsBiorthogonal.isRieszFischerFamily_of_isBesselFamily hbio.symm hbf
  have hcomp_single : IsCompleteFamily ℂ e := by
    rw [isCompleteFamily_iff_forall_inner_eq_zero]
    intro x hx
    ext n
    simpa [e, lp.inner_single_left] using hx n
  have hcf : IsCompleteFamily ℂ f := by
    rw [isCompleteFamily_iff_forall_inner_eq_zero]
    intro x hx
    refine isCompleteFamily_iff_forall_inner_eq_zero.mp hcomp_single x fun n ↦ ?_
    have hn := hx n
    rw [show f n = (2 : ℂ) • e n from rfl, inner_smul_left, mul_eq_zero] at hn
    exact hn.resolve_left (by norm_num)
  have hcg : IsCompleteFamily ℂ g := by
    rw [isCompleteFamily_iff_forall_inner_eq_zero]
    intro x hx
    refine isCompleteFamily_iff_forall_inner_eq_zero.mp hcomp_single x fun n ↦ ?_
    have hn := hx n
    rw [show g n = (2⁻¹ : ℂ) • e n from rfl, inner_smul_left, mul_eq_zero] at hn
    exact hn.resolve_left (by norm_num)
  obtain ⟨hfb, hgb⟩ :=
    exists_isRieszBasis_of_isBiorthogonal_of_isRieszFischerFamily hbio hrf_f hrf_g hcf hcg
  exact ⟨f, g, hbio, hrf_f, hrf_g, hcf, hcg, hfb, hgb⟩

end SharpnessWitnesses

end PaperLib.InnerProductSpace
