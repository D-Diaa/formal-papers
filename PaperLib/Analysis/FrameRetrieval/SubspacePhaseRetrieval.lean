module

public import PaperLib.Analysis.FrameRetrieval.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Subspace Phase Retrieval in Inner Product Spaces

Theory of subspace phase retrieval (phase retrieval by orthogonal projections) in real and complex
inner product spaces, vector phase-retrieval dimension lower bounds, and minimal count problems.

## Main declarations

- **Nonzero vector retrieval & dimension bounds**:
  `InnerProductSpace.DoesVectorPhaseRetrievalNonzero`,
  `InnerProductSpace.doesVectorPhaseRetrievalNonzero_def`,
  `InnerProductSpace.doesVectorPhaseRetrievalNonzero_iff`,
  `InnerProductSpace.doesVectorPhaseRetrievalNonzero_iff_doesPhaseRetrieval`,
  `InnerProductSpace.HasComplementProperty.two_mul_finrank_le`,
  `InnerProductSpace.DoesSignRetrieval.two_mul_finrank_le`,
  `InnerProductSpace.DoesPhaseRetrieval.two_mul_finrank_le`.
- **Subspace phase retrieval & characterizations**:
  `InnerProductSpace.DoesSubspacePhaseRetrieval`,
  `InnerProductSpace.doesSubspacePhaseRetrieval_def`,
  `InnerProductSpace.doesSubspacePhaseRetrieval_iff`,
  `InnerProductSpace.doesSubspacePhaseRetrieval_real_iff`,
  `InnerProductSpace.doesSubspacePhaseRetrieval_iff_orthogonalProjection`,
  `InnerProductSpace.doesSubspacePhaseRetrieval_span_singleton_of_doesPhaseRetrieval`,
  `InnerProductSpace.doesSubspacePhaseRetrieval_iff_span_starProjection` (Edidin),
  `InnerProductSpace.doesSubspacePhaseRetrieval_iff_forall_orthonormalBasis`
  (Cahill–Casazza–Peterson–Woodland),
  `InnerProductSpace.DoesSubspacePhaseRetrieval.two_mul_finrank_sub_two_le_of_hyperplanes`
  (Botelho-Andrade et al.), `InnerProductSpace.span_erase_starProjection_eq_top_or_hyperplane`,
  `InnerProductSpace.eq_or_eq_neg_of_span_erase_starProjection_eq`.
- **Minimal count problems**: `InnerProductSpace.SubspacePhaseRetrievalMinBoundProblem`,
  `InnerProductSpace.subspacePhaseRetrievalMinBoundProblem_def`,
  `InnerProductSpace.subspacePhaseRetrievalMinBoundProblem_iff`,
  `InnerProductSpace.ComplexVectorPhaseRetrievalMinCount`,
  `InnerProductSpace.complexVectorPhaseRetrievalMinCount_def`,
  `InnerProductSpace.ComplexSubspacePhaseRetrievalMinCount`,
  `InnerProductSpace.complexSubspacePhaseRetrievalMinCount_def`,
  `InnerProductSpace.complexSubspacePhaseRetrievalMinCount_le_vector`.
-/

public section

open scoped InnerProductSpace
open PaperLib.InnerProductSpace

namespace InnerProductSpace

/-! ### Nonzero vector phase retrieval and dimension lower bounds -/

section NonzeroVectorPR

variable (𝕜 : Type*) {H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Nonzero formulation of vector phase retrieval: any two nonzero vectors with equal measurement
magnitudes differ by a unit-modulus scalar. -/
def DoesVectorPhaseRetrievalNonzero (φ : I → H) : Prop :=
  ∀ x ≠ 0, ∀ y ≠ 0, (∀ i, ‖⟪φ i, x⟫_𝕜‖ = ‖⟪φ i, y⟫_𝕜‖) → ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y

/-- Definitional equation for `InnerProductSpace.DoesVectorPhaseRetrievalNonzero`. -/
theorem doesVectorPhaseRetrievalNonzero_def (φ : I → H) :
    DoesVectorPhaseRetrievalNonzero 𝕜 φ = (∀ x ≠ 0, ∀ y ≠ 0,
      (∀ i, ‖⟪φ i, x⟫_𝕜‖ = ‖⟪φ i, y⟫_𝕜‖) → ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y) := by rfl

variable {𝕜}

/-- Characterization of `InnerProductSpace.DoesVectorPhaseRetrievalNonzero`. -/
@[simp, grind =] theorem doesVectorPhaseRetrievalNonzero_iff {φ : I → H} :
    DoesVectorPhaseRetrievalNonzero 𝕜 φ ↔ ∀ x ≠ 0, ∀ y ≠ 0,
      (∀ i, ‖⟪φ i, x⟫_𝕜‖ = ‖⟪φ i, y⟫_𝕜‖) → ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y := by rfl

private lemma eq_zero_of_doesVectorPhaseRetrievalNonzero {φ : I → H}
    (h : DoesVectorPhaseRetrievalNonzero 𝕜 φ) {x : H} (hx : ∀ i, ‖⟪φ i, x⟫_𝕜‖ = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨c, hc1, hceq⟩ := (doesVectorPhaseRetrievalNonzero_iff.mp h) ((2 : 𝕜) • x)
    (smul_ne_zero two_ne_zero hx0) x hx0 fun i ↦ by rw [inner_smul_right, norm_mul, hx i, mul_zero]
  have hc2 : c = 2 := (sub_eq_zero.mp ((smul_eq_zero.mp
    (show ((2 : 𝕜) - c) • x = 0 by rw [sub_smul, hceq, sub_self])).resolve_right hx0)).symm
  have hnorm2 : ‖(2 : 𝕜)‖ = 2 := by rw [← RCLike.ofReal_ofNat, RCLike.norm_ofReal]; norm_num
  rw [hc2, hnorm2] at hc1; norm_num at hc1

/-- Restricting vector phase retrieval to nonzero vectors is equivalent to full phase retrieval. -/
theorem doesVectorPhaseRetrievalNonzero_iff_doesPhaseRetrieval (φ : I → H) :
    DoesVectorPhaseRetrievalNonzero 𝕜 φ ↔ DoesPhaseRetrieval 𝕜 φ := by
  rw [doesVectorPhaseRetrievalNonzero_iff, doesPhaseRetrieval_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x _ y _ hxy ↦ h x y hxy⟩
  by_cases hx : x = 0
  · subst hx; exact ⟨1, norm_one, by
      simp [eq_zero_of_doesVectorPhaseRetrievalNonzero h fun i ↦ by simpa using (hxy i).symm]⟩
  · by_cases hy : y = 0
    · subst hy
      exact (hx (eq_zero_of_doesVectorPhaseRetrievalNonzero h fun i ↦ by simpa using hxy i)).elim
    · exact h x hx y hy hxy

end NonzeroVectorPR

section ComplementBounds

/-- A finite family satisfying the complement property in an inner product space satisfies
`2 * finrank 𝕜 H ≤ Fintype.card I + 1`. -/
theorem HasComplementProperty.two_mul_finrank_le {𝕜 H I : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype I]
    {φ : I → H} (hcp : HasComplementProperty 𝕜 φ) :
    2 * Module.finrank 𝕜 H ≤ Fintype.card I + 1 := by
  classical
  set n := Module.finrank 𝕜 H; by_contra hlt; push Not at hlt
  have hk : min (n - 1) (Fintype.card I) ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]; exact min_le_right _ _
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hk
  have hSlt : S.card < n := by omega
  have hSclt : Sᶜ.card < n := by have := Finset.card_add_card_compl S; omega
  have hbound : ∀ T : Finset I, Submodule.span 𝕜 (φ '' (T : Set I)) = ⊤ → n ≤ T.card := by
    intro T hT
    have hle := finrank_range_le_card (R := 𝕜) (ι := ↥T) (fun t ↦ φ t.1)
    dsimp only [Set.finrank] at hle
    have hrange : Set.range (fun t : ↥T ↦ φ t.1) = φ '' (T : Set I) := by ext v; simp
    rw [hrange, hT, finrank_top, Fintype.card_coe] at hle; exact hle
  rcases hcp (S : Set I) with hS | hSc
  · exact absurd (hbound S hS) (not_le.mpr hSlt)
  · rw [← Finset.coe_compl] at hSc; exact absurd (hbound Sᶜ hSc) (not_le.mpr hSclt)

/-- Any finite real sign-retrieving family satisfies `2 * finrank ℝ H ≤ Fintype.card I + 1`. -/
theorem DoesSignRetrieval.two_mul_finrank_le {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype I] {φ : I → H}
    (hsr : DoesSignRetrieval φ) : 2 * Module.finrank ℝ H ≤ Fintype.card I + 1 :=
  hsr.hasComplementProperty.two_mul_finrank_le

/-- Any finite phase-retrieving family satisfies `2 * finrank 𝕜 H ≤ Fintype.card I + 1`. -/
theorem DoesPhaseRetrieval.two_mul_finrank_le {𝕜 H I : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] [Fintype I]
    {φ : I → H} (hpr : DoesPhaseRetrieval 𝕜 φ) : 2 * Module.finrank 𝕜 H ≤ Fintype.card I + 1 :=
  (DoesPhaseRetrieval.hasComplementProperty hpr).two_mul_finrank_le

end ComplementBounds

/-! ### Subspace phase retrieval -/

section SubspacePR

variable (𝕜 : Type*) {H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A family of subspaces `W : I → Submodule 𝕜 H` (each admitting an orthogonal projection) does
*subspace phase retrieval* if equal orthogonal projection norms `‖(W i).starProjection x‖` determine
`x` up to a unit-modulus scalar. -/
def DoesSubspacePhaseRetrieval (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] :
    Prop :=
  ∀ x y : H, (∀ i, ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖) →
    ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y

/-- Definitional equation for `InnerProductSpace.DoesSubspacePhaseRetrieval`. -/
theorem doesSubspacePhaseRetrieval_def (W : I → Submodule 𝕜 H)
    [∀ i, (W i).HasOrthogonalProjection] :
    DoesSubspacePhaseRetrieval 𝕜 W = (∀ x y : H,
      (∀ i, ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖) →
        ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y) := by rfl

variable {𝕜}

/-- Characterization of `InnerProductSpace.DoesSubspacePhaseRetrieval`. -/
@[simp, grind =] theorem doesSubspacePhaseRetrieval_iff {W : I → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] :
    DoesSubspacePhaseRetrieval 𝕜 W ↔ ∀ x y : H,
      (∀ i, ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖) →
        ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y := by rfl

/-- Over `ℝ`, subspace phase retrieval reduces to recovery up to a global sign. -/
theorem doesSubspacePhaseRetrieval_real_iff {H' I' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] (W : I' → Submodule ℝ H') [∀ i, (W i).HasOrthogonalProjection] :
    DoesSubspacePhaseRetrieval ℝ W ↔
      ∀ x y : H', (∀ i, ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖) →
        x = y ∨ x = -y := by
  rw [doesSubspacePhaseRetrieval_iff]
  refine forall₂_congr fun x y ↦ imp_congr Iff.rfl ?_
  rw [← phaseSetoid_real_iff, phaseSetoid_iff]

/-- Equivalent formulation of `DoesSubspacePhaseRetrieval` using
`Submodule.orthogonalProjectionOnto`. -/
theorem doesSubspacePhaseRetrieval_iff_orthogonalProjection (W : I → Submodule 𝕜 H)
    [∀ i, (W i).HasOrthogonalProjection] :
    DoesSubspacePhaseRetrieval 𝕜 W ↔
      ∀ x y : H, (∀ i, ‖(W i).orthogonalProjectionOnto x‖ = ‖(W i).orthogonalProjectionOnto y‖) →
        ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y := by
  rw [doesSubspacePhaseRetrieval_iff]
  refine forall₂_congr fun x y ↦ imp_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  rw [← Submodule.coe_orthogonalProjectionOnto_apply,
    ← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.norm_coe, Submodule.norm_coe]

/-- Every vector phase-retrieving family induces subspace phase retrieval by its line spans. -/
theorem doesSubspacePhaseRetrieval_span_singleton_of_doesPhaseRetrieval {φ : I → H}
    [∀ i, (𝕜 ∙ φ i).HasOrthogonalProjection] (hpr : DoesPhaseRetrieval 𝕜 φ) :
    DoesSubspacePhaseRetrieval 𝕜 (fun i ↦ 𝕜 ∙ φ i) := by
  rw [doesSubspacePhaseRetrieval_iff]; intro x y hxy
  refine doesPhaseRetrieval_iff.mp hpr x y fun i ↦ ?_
  have hi := hxy i
  rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton,
    norm_smul, norm_smul, norm_div, norm_div] at hi
  by_cases hφ : φ i = 0
  · simp [hφ]
  · have hpos : 0 < ‖φ i‖ := norm_pos_iff.mpr hφ
    rw [RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)] at hi
    exact (div_left_inj₀ (pow_ne_zero 2 hpos.ne')).mp (mul_right_cancel₀ hpos.ne' hi)

end SubspacePR

/-! ### Edidin's span criterion and Cahill–Casazza–Peterson–Woodland characterization -/

section RealSubspacePR

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma eq_zero_of_span_eq_top_of_inner_zero {S : Set H} (hS : Submodule.span ℝ S = ⊤)
    {v : H} (hv : ∀ w ∈ S, ⟪w, v⟫_ℝ = 0) : v = 0 := by
  have hmem : v ∈ (Submodule.span ℝ S)ᗮ := (Submodule.mem_orthogonal _ _).mpr fun w hw ↦
    Submodule.span_induction hv (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [inner_add_left, ha, hb])
      (fun c _ _ ha ↦ by simp [inner_smul_left, ha]) hw
  rw [hS] at hmem; exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hmem v Submodule.mem_top)

private lemma inner_starProjection_add_sub (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (x y : H) :
    ⟪W.starProjection (x + y), x - y⟫_ℝ = ‖W.starProjection x‖ ^ 2 - ‖W.starProjection y‖ ^ 2 := by
  have hsq : ∀ v : H, ⟪W.starProjection v, v⟫_ℝ = ‖W.starProjection v‖ ^ 2 := fun v ↦ by
    have h := Submodule.re_inner_starProjection_eq_normSq (K := W) v
    rw [RCLike.re_to_real, ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply] at h
    exact h
  rw [map_add, inner_add_left, inner_sub_right, inner_sub_right, hsq x, hsq y,
    Submodule.inner_starProjection_left_eq_right (K := W) y x,
    real_inner_comm y (W.starProjection x)]
  ring

/-- **Edidin's span criterion**: a family of subspaces in a finite-dimensional real inner product
space does subspace phase retrieval if and only if for every nonzero `x`, the orthogonal
projections `(W i).starProjection x` span `H`. -/
theorem doesSubspacePhaseRetrieval_iff_span_starProjection [FiniteDimensional ℝ H]
    (W : I → Submodule ℝ H) :
    DoesSubspacePhaseRetrieval ℝ W ↔
      ∀ x : H, x ≠ 0 → Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x) = ⊤ := by
  rw [doesSubspacePhaseRetrieval_real_iff]
  refine ⟨fun hW u hu ↦ ?_, fun hspan x y hxy ↦ ?_⟩
  · set S := Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection u)
    by_contra hne
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot ↦ hne (S.orthogonal_eq_bot_iff.mp hbot))
    have horth : ∀ i, ⟪(W i).starProjection u, v⟫_ℝ = 0 := fun i ↦
      (Submodule.mem_orthogonal S v).mp hvS _ (Submodule.subset_span ⟨i, rfl⟩)
    have hnorm : ∀ i, ‖(W i).starProjection (u + v)‖ = ‖(W i).starProjection (u - v)‖ := fun i ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp ?_)
      rw [← inner_starProjection_add_sub,
        show (u + v) + (u - v) = (2 : ℝ) • u by rw [two_smul]; abel,
        show (u + v) - (u - v) = (2 : ℝ) • v by rw [two_smul]; abel,
        map_smul, inner_smul_left, inner_smul_right, horth i]; simp
    rcases hW (u + v) (u - v) hnorm with heq | heq
    · exact hv0 ((smul_eq_zero.mp (show (2 : ℝ) • v = 0 by
        calc (2 : ℝ) • v = (u + v) - (u - v) := by rw [two_smul]; abel
          _ = 0 := sub_eq_zero.mpr heq)).resolve_left two_ne_zero)
    · exact hu ((smul_eq_zero.mp (show (2 : ℝ) • u = 0 by
        calc (2 : ℝ) • u = (u + v) + (u - v) := by rw [two_smul]; abel
          _ = 0 := by rw [heq, neg_add_cancel])).resolve_left two_ne_zero)
  · by_cases hxy0 : x + y = 0
    · exact Or.inr (eq_neg_of_add_eq_zero_left hxy0)
    · left; exact sub_eq_zero.mp (eq_zero_of_span_eq_top_of_inner_zero (hspan (x + y) hxy0)
        (by rintro _ ⟨i, rfl⟩; rw [inner_starProjection_add_sub, hxy i, sub_self]))

private lemma norm_starProjection_sq_eq_sum_orthonormalBasis [FiniteDimensional ℝ H]
    (U : Submodule ℝ H) (b : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U) (x : H) :
    ‖U.starProjection x‖ ^ 2 = ∑ j, ⟪(b j : H), x⟫_ℝ ^ 2 := by
  have hparseval := b.sum_sq_norm_inner_right (U.orthogonalProjectionOnto x)
  rw [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.norm_coe, ← hparseval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

private lemma exists_orthonormalBasis_zero_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e₀ : V} (he₀ : ‖e₀‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
      ∃ h0 : 0 < Module.finrank ℝ V, b ⟨0, h0⟩ = e₀ := by
  set L : Submodule ℝ V := ℝ ∙ e₀
  have hLdim : Module.finrank ℝ L = 1 := finrank_span_singleton (norm_ne_zero_iff.mp (by linarith))
  have hdim : Module.finrank ℝ Lᗮ + 1 = Module.finrank ℝ V := by
    have := Submodule.finrank_add_finrank_orthogonal L; omega
  have h0 : 0 < Module.finrank ℝ V := by omega
  let b' := stdOrthonormalBasis ℝ Lᗮ
  let e : Fin (Module.finrank ℝ V) ≃ Fin (Module.finrank ℝ Lᗮ + 1) := finCongr hdim.symm
  let f : Fin (Module.finrank ℝ Lᗮ + 1) → V := Fin.cases e₀ (fun j ↦ (b' j : V))
  have hf_ortho : Orthonormal ℝ f := by
    refine ⟨fun k ↦ Fin.cases (by dsimp only [f]; rw [Fin.cases_zero]; exact he₀) (fun j ↦ by
      dsimp only [f]; rw [Fin.cases_succ, Submodule.norm_coe]; exact b'.orthonormal.1 j) k,
      fun k₁ k₂ hne ↦ ?_⟩
    revert hne; refine Fin.cases ?_ (fun j₁ ↦ ?_) k₁
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) k₂
      dsimp only [f]; rw [Fin.cases_zero, Fin.cases_succ]
      exact (Submodule.mem_orthogonal L (b' j₂ : V)).mp (b' j₂).2 e₀
        (Submodule.subset_span (Set.mem_singleton e₀))
    · refine Fin.cases (fun _ ↦ ?_) (fun j₂ hne'' ↦ ?_) k₂
      · dsimp only [f]; rw [Fin.cases_zero, Fin.cases_succ, real_inner_comm]
        exact (Submodule.mem_orthogonal L (b' j₁ : V)).mp (b' j₁).2 e₀
          (Submodule.subset_span (Set.mem_singleton e₀))
      · dsimp only [f]; rw [Fin.cases_succ, Fin.cases_succ]
        exact b'.orthonormal.2 (fun h ↦ hne'' (congrArg Fin.succ h))
  let v : Fin (Module.finrank ℝ V) → V := f ∘ e
  have hv_ortho : Orthonormal ℝ v := hf_ortho.comp e e.injective
  let B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_ortho.linearIndependent (Fintype.card_fin _)
  refine ⟨B.toOrthonormalBasis (by simpa [B] using hv_ortho), h0, ?_⟩
  simp [B, v, f, e, finCongr_apply]

/-- **Cahill–Casazza–Peterson–Woodland characterization**: a family of subspaces in a
finite-dimensional real inner product space does subspace phase retrieval if and only if every
choice of orthonormal bases of the subspaces forms a sign-retrieving vector family. -/
theorem doesSubspacePhaseRetrieval_iff_forall_orthonormalBasis [FiniteDimensional ℝ H]
    (W : I → Submodule ℝ H) :
    DoesSubspacePhaseRetrieval ℝ W ↔
      ∀ (u : ∀ i, OrthonormalBasis (Fin (Module.finrank ℝ (W i))) ℝ (W i)),
        DoesSignRetrieval (Sigma.uncurry fun i j ↦ (u i j : H)) := by
  refine ⟨fun hW u ↦ ?_, fun hu ↦ ?_⟩
  · rw [doesSignRetrieval_iff]; intro x y hxy
    refine (doesSubspacePhaseRetrieval_real_iff W).mp hW x y fun i ↦ ?_
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_starProjection_sq_eq_sum_orthonormalBasis (W i) (u i) x,
      norm_starProjection_sq_eq_sum_orthonormalBasis (W i) (u i) y]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congrArg (· ^ 2) (hxy ⟨i, j⟩); dsimp only [Sigma.uncurry] at hj
    rwa [sq_abs, sq_abs] at hj
  · rw [doesSubspacePhaseRetrieval_iff_span_starProjection]; intro x hx
    have hex : ∀ i, ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (W i))) ℝ (W i),
        ∀ j, ⟪(b j : H), x⟫_ℝ ≠ 0 →
          (b j : H) ∈ Submodule.span ℝ (Set.range fun k ↦ (W k).starProjection x) := fun i ↦ by
      by_cases hpi : (W i).starProjection x = 0
      · refine ⟨stdOrthonormalBasis ℝ (W i), fun j hne ↦ (hne ?_).elim⟩
        rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := W i)]
        have horth : (W i).orthogonalProjectionOnto x = 0 := Subtype.ext <| by
          rw [Submodule.coe_orthogonalProjectionOnto_apply, hpi]; rfl
        simp [horth]
      · set p : W i := (W i).orthogonalProjectionOnto x
        have hp_norm : ‖p‖ ≠ 0 := by
          rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
          exact norm_ne_zero_iff.mpr hpi
        set e₀ : W i := ‖p‖⁻¹ • p
        have he₀ : ‖e₀‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp_norm]
        obtain ⟨b, h0, hb0⟩ := exists_orthonormalBasis_zero_eq he₀
        refine ⟨b, fun j hne ↦ ?_⟩
        have hj0 : j = ⟨0, h0⟩ := by
          by_contra hjne; refine hne ?_
          rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := W i) (b j) x]
          have hp_eq : p = ‖p‖ • e₀ := by
            dsimp only [e₀]; rw [smul_smul, mul_inv_cancel₀ hp_norm, one_smul]
          change ⟪b j, p⟫_ℝ = 0
          rw [hp_eq, inner_smul_right, ← hb0, b.orthonormal.2 hjne, mul_zero]
        rw [hj0, hb0]; change ‖p‖⁻¹ • ((W i).orthogonalProjectionOnto x : H) ∈ _
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    choose u hu_mem using hex
    set φ : (Σ i, Fin (Module.finrank ℝ (W i))) → H := Sigma.uncurry fun i j ↦ (u i j : H)
    set S : Set (Σ i, Fin (Module.finrank ℝ (W i))) := {p | ⟪φ p, x⟫_ℝ = 0}
    rcases (hu u).hasComplementProperty S with hS | hSc
    · exact (hx (eq_zero_of_span_eq_top_of_inner_zero hS
        (by rintro _ ⟨p, hp, rfl⟩; exact hp))).elim
    · refine top_unique (hSc.symm.le.trans (Submodule.span_le.mpr ?_))
      rintro _ ⟨⟨i, j⟩, hij, rfl⟩; exact hu_mem i j hij

/-! ### Botelho-Andrade et al. hyperplane bound and single-subspace removal -/

/-- **Botelho-Andrade et al. hyperplane lower bound**: if `m` hyperplanes in a finite-dimensional
real inner product space do subspace phase retrieval, then `2 * finrank ℝ H ≤ m + 2`. -/
theorem DoesSubspacePhaseRetrieval.two_mul_finrank_sub_two_le_of_hyperplanes [FiniteDimensional ℝ H]
    {m : ℕ} {W : Fin m → Submodule ℝ H} (hW : DoesSubspacePhaseRetrieval ℝ W)
    (hhyp : ∀ i, Module.finrank ℝ (W i)ᗮ = 1) : 2 * Module.finrank ℝ H ≤ m + 2 := by
  set n := Module.finrank ℝ H; by_contra hlt; push Not at hlt
  have hex_unit : ∀ i : Fin m, ∃ a : H, ‖a‖ = 1 ∧ (W i)ᗮ = ℝ ∙ a := fun i ↦ by
    obtain ⟨v, hvmem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (W i)ᗮ) fun hbot ↦ by
      have := hhyp i; rw [hbot, finrank_bot] at this; exact one_ne_zero this.symm
    set a := ‖v‖⁻¹ • v
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    refine ⟨a, ha_norm, (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.smul_mem _ _ hvmem)))
      (by rw [finrank_span_singleton (norm_ne_zero_iff.mp (by linarith)), hhyp i])).symm⟩
  choose a ha_norm ha_eq using hex_unit
  have hproj : ∀ i x, (W i).starProjection x = x - ⟪a i, x⟫_ℝ • a i := fun i x ↦ by
    have horth : (W i)ᗮ.starProjection x = ⟪a i, x⟫_ℝ • a i := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.smul_mem _ _ (by
        rw [ha_eq i]; exact Submodule.subset_span (Set.mem_singleton _))) fun w hw ↦ ?_
      rw [ha_eq i, Submodule.mem_span_singleton] at hw; rcases hw with ⟨c, rfl⟩
      rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, ha_norm i,
        real_inner_comm x (a i)]; simp
    have hadd := Submodule.starProjection_add_starProjection_orthogonal (K := W i) x
    rw [horth] at hadd; exact eq_sub_of_add_eq hadd
  have hk : min (n - 1) m ≤ (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact min_le_right _ _
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq hk
  have hAc_card : Aᶜ.card ≤ n - 2 := by
    have := Finset.card_add_card_compl A; rw [Fintype.card_fin] at this; omega
  set SA := Submodule.span ℝ (a '' (A : Set (Fin m)))
  have hSA_ne_top : SA ≠ ⊤ := fun htop ↦ by
    have hle := finrank_range_le_card (R := ℝ) (ι := ↥A) (fun i ↦ a i.1)
    dsimp only [Set.finrank] at hle
    have hrange : Set.range (fun i : ↥A ↦ a i.1) = a '' (A : Set (Fin m)) := by ext v; simp
    rw [hrange, show Submodule.span ℝ (a '' (A : Set (Fin m))) = SA from rfl, htop, finrank_top,
      Fintype.card_coe] at hle; omega
  obtain ⟨x, hxSA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hSA_ne_top (SA.orthogonal_eq_bot_iff.mp hbot))
  let g : Option {j : Fin m // j ∈ Aᶜ} → H := fun | none => x | some i => a i.1
  have hsub_span : Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x) ≤
      Submodule.span ℝ (Set.range g) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩; dsimp only; rw [hproj i x]
    by_cases hi : i ∈ A
    · have hax : ⟪a i, x⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal SA x).mp hxSA (a i) (Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [hax, zero_smul, sub_zero]; exact Submodule.subset_span ⟨none, rfl⟩
    · exact Submodule.sub_mem _ (Submodule.subset_span ⟨none, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨some ⟨i, Finset.mem_compl.mpr hi⟩, rfl⟩))
  have htop_g : Submodule.span ℝ (Set.range g) = ⊤ := top_unique
    (((doesSubspacePhaseRetrieval_iff_span_starProjection W).mp hW x hx0).symm.le.trans hsub_span)
  have hle := finrank_range_le_card (R := ℝ) g; dsimp only [Set.finrank] at hle
  rw [htop_g, finrank_top, Fintype.card_option, Fintype.card_coe] at hle; omega

/-- Removing a single subspace `W i₀` from a real subspace phase-retrieving family leaves either
the whole space or a hyperplane not containing `(W i₀).starProjection x`. -/
theorem span_erase_starProjection_eq_top_or_hyperplane [FiniteDimensional ℝ H]
    {W : I → Submodule ℝ H} (hW : DoesSubspacePhaseRetrieval ℝ W) (i₀ : I) {x : H} (hx : x ≠ 0) :
    Submodule.span ℝ (Set.range fun i : {i // i ≠ i₀} ↦ (W i.1).starProjection x) = ⊤ ∨
      (Module.finrank ℝ
          (Submodule.span ℝ
            (Set.range fun i : {i // i ≠ i₀} ↦ (W i.1).starProjection x))ᗮ = 1 ∧
        (W i₀).starProjection x ∉
          Submodule.span ℝ (Set.range fun i : {i // i ≠ i₀} ↦ (W i.1).starProjection x)) := by
  set Hx := Submodule.span ℝ (Set.range fun i : {i // i ≠ i₀} ↦ (W i.1).starProjection x)
  by_cases htop : Hx = ⊤
  · exact Or.inl htop
  · right
    have hsup : Hx ⊔ (ℝ ∙ (W i₀).starProjection x) = ⊤ := by
      refine top_unique (((doesSubspacePhaseRetrieval_iff_span_starProjection W).mp
        hW x hx).symm.le.trans (Submodule.span_le.mpr ?_))
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    have hnotmem : (W i₀).starProjection x ∉ Hx := fun hmem ↦ htop <| by
      rw [← hsup, sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))]
    have hpos : 0 < Module.finrank ℝ Hxᗮ := Module.finrank_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr fun hbot ↦ htop (Hx.orthogonal_eq_bot_iff.mp hbot))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Hx (ℝ ∙ (W i₀).starProjection x)
    rw [hsup, finrank_top] at hmod
    have hline : Module.finrank ℝ (ℝ ∙ (W i₀).starProjection x) ≤ 1 := by
      by_cases h0 : (W i₀).starProjection x = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
      · rw [finrank_span_singleton h0]
    have hsum := Submodule.finrank_add_finrank_orthogonal Hx; exact ⟨by omega, hnotmem⟩

/-- If removing `W i₀` from a real subspace phase-retrieving family produces the same proper
hyperplane for two unit vectors `x₁` and `x₂`, then `x₁ = x₂ ∨ x₁ = -x₂`. -/
theorem eq_or_eq_neg_of_span_erase_starProjection_eq [FiniteDimensional ℝ H]
    {W : I → Submodule ℝ H} (hW : DoesSubspacePhaseRetrieval ℝ W) (i₀ : I) {x₁ x₂ : H}
    (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1)
    (hne : Submodule.span ℝ (Set.range fun i : {i // i ≠ i₀} ↦ (W i.1).starProjection x₁) ≠ ⊤)
    (heq : Submodule.span ℝ (Set.range fun i : {i // i ≠ i₀} ↦ (W i.1).starProjection x₁) =
      Submodule.span ℝ (Set.range fun i : {i // i ≠ i₀} ↦ (W i.1).starProjection x₂)) :
    x₁ = x₂ ∨ x₁ = -x₂ := by
  set H₁ := Submodule.span ℝ (Set.range fun i : {i // i ≠ i₀} ↦ (W i.1).starProjection x₁)
  have hx₂_ne : x₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  obtain ⟨v, hvH₁, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hne (H₁.orthogonal_eq_bot_iff.mp hbot))
  have horth₁ : ∀ i, i ≠ i₀ → ⟪(W i).starProjection x₁, v⟫_ℝ = 0 := fun i hi ↦
    (Submodule.mem_orthogonal H₁ v).mp hvH₁ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have horth₂ : ∀ i, i ≠ i₀ → ⟪(W i).starProjection x₂, v⟫_ℝ = 0 := fun i hi ↦
    (Submodule.mem_orthogonal H₁ v).mp hvH₁ _ (heq ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  set c₁ := ⟪(W i₀).starProjection x₁, v⟫_ℝ; set c₂ := ⟪(W i₀).starProjection x₂, v⟫_ℝ
  have hvanish : ∀ y : H, (∀ i, ⟪(W i).starProjection y, v⟫_ℝ = 0) → y = 0 := fun y hy ↦ by
    by_contra hy0
    exact hv0 (eq_zero_of_span_eq_top_of_inner_zero
      ((doesSubspacePhaseRetrieval_iff_span_starProjection W).mp hW y hy0)
      (by rintro _ ⟨i, rfl⟩; exact hy i))
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ hx₂_ne (hvanish x₂ fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; exact h0
    · exact horth₂ i hi)
  have hu0 : c₂ • x₁ - c₁ • x₂ = 0 := hvanish (c₂ • x₁ - c₁ • x₂) fun i ↦ by
    rw [map_sub, map_smul, map_smul, inner_sub_left, inner_smul_left, inner_smul_left]
    by_cases hi : i = i₀
    · subst hi; simp [c₁, c₂]; ring
    · rw [horth₁ i hi, horth₂ i hi]; simp
  have hx₁_eq : x₁ = (c₁ / c₂) • x₂ := by
    rw [← inv_smul_smul₀ hc₂ x₁, sub_eq_zero.mp hu0, smul_smul, inv_mul_eq_div]
  have habs : |c₁ / c₂| = 1 := by
    have hnorm := congrArg norm hx₁_eq
    rw [hx₁, norm_smul, hx₂, mul_one, Real.norm_eq_abs] at hnorm; exact hnorm.symm
  rcases (abs_eq zero_le_one).mp habs with h1 | h1 <;> [left; right] <;> simpa [h1] using hx₁_eq

end RealSubspacePR

/-! ### Open problems and minimal measurement counts -/

section MinCounts

/-- The real subspace phase retrieval lower-bound problem: whether every family of `m` proper
nonzero subspaces in `ℝ^n` performing subspace phase retrieval satisfies `2 * n ≤ m + 2`. -/
def SubspacePhaseRetrievalMinBoundProblem : Prop :=
  ∀ (n m : ℕ) (W : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin n))),
    (∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < n) →
    DoesSubspacePhaseRetrieval ℝ W → 2 * n ≤ m + 2

/-- Definitional equation for `InnerProductSpace.SubspacePhaseRetrievalMinBoundProblem`. -/
theorem subspacePhaseRetrievalMinBoundProblem_def : SubspacePhaseRetrievalMinBoundProblem =
    (∀ (n m : ℕ) (W : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      (∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < n) →
      DoesSubspacePhaseRetrieval ℝ W → 2 * n ≤ m + 2) := by rfl

/-- Characterization of `InnerProductSpace.SubspacePhaseRetrievalMinBoundProblem`. -/
@[simp, grind =] theorem subspacePhaseRetrievalMinBoundProblem_iff :
    SubspacePhaseRetrievalMinBoundProblem ↔
      ∀ (n m : ℕ) (W : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        (∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < n) →
        DoesSubspacePhaseRetrieval ℝ W → 2 * n ≤ m + 2 := by rfl

/-- Minimum number of measurement vectors in `ℂ^n` that perform complex phase retrieval. -/
noncomputable def ComplexVectorPhaseRetrievalMinCount (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ φ : Fin m → EuclideanSpace ℂ (Fin n), DoesPhaseRetrieval ℂ φ}

/-- Definitional equation for `InnerProductSpace.ComplexVectorPhaseRetrievalMinCount`. -/
theorem complexVectorPhaseRetrievalMinCount_def (n : ℕ) : ComplexVectorPhaseRetrievalMinCount n =
    sInf {m : ℕ | ∃ φ : Fin m → EuclideanSpace ℂ (Fin n), DoesPhaseRetrieval ℂ φ} := by rfl

/-- Minimum number of subspaces in `ℂ^n` that perform complex subspace phase retrieval. -/
noncomputable def ComplexSubspacePhaseRetrievalMinCount (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ W : Fin m → Submodule ℂ (EuclideanSpace ℂ (Fin n)),
    DoesSubspacePhaseRetrieval ℂ W}

/-- Definitional equation for `InnerProductSpace.ComplexSubspacePhaseRetrievalMinCount`. -/
theorem complexSubspacePhaseRetrievalMinCount_def (n : ℕ) :
    ComplexSubspacePhaseRetrievalMinCount n = sInf
      {m : ℕ | ∃ W : Fin m → Submodule ℂ (EuclideanSpace ℂ (Fin n)),
        DoesSubspacePhaseRetrieval ℂ W} := by rfl

private lemma exists_complex_vector_phaseRetrieval (n : ℕ) :
    ∃ m : ℕ, ∃ φ : Fin m → EuclideanSpace ℂ (Fin n), DoesPhaseRetrieval ℂ φ := by
  let e : Fin n → EuclideanSpace ℂ (Fin n) := fun a ↦ WithLp.toLp 2 (Pi.single a (1 : ℂ))
  let I0 := Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)
  let ψ : I0 → EuclideanSpace ℂ (Fin n) := fun
    | Sum.inl a => e a
    | Sum.inr (Sum.inl (a, b)) => e a + e b
    | Sum.inr (Sum.inr (a, b)) => e a + Complex.I • e b
  have hMR : DoesMatrixRecovery ψ := by
    rw [doesMatrixRecovery_iff_span_outerProduct]
    set S := Submodule.span ℂ (Set.range fun i ↦ outerProduct (ψ i) (ψ i))
    refine eq_top_iff.mpr fun A _ ↦ ?_
    have hE : ∀ a b : Fin n, outerProduct (e a) (e b) ∈ S := fun a b ↦ by
      have hpol : ((2 : ℂ)⁻¹) • (outerProduct (e a + e b) (e a + e b) +
          Complex.I • outerProduct (e a + Complex.I • e b) (e a + Complex.I • e b) -
          (1 + Complex.I) • (outerProduct (e a) (e a) + outerProduct (e b) (e b))) =
          outerProduct (e a) (e b) := by
        ext p q
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
          outerProduct_apply, PiLp.add_apply, PiLp.smul_apply, star_add, RCLike.star_def,
          map_mul, Complex.conj_I]
        ring_nf
        rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
        ring
      rw [← hpol]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.add_mem _ (Submodule.subset_span ⟨Sum.inr (Sum.inl (a, b)), rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr (a, b)), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.subset_span ⟨Sum.inl a, rfl⟩) (Submodule.subset_span ⟨Sum.inl b, rfl⟩))))
    have hA : A = ∑ a : Fin n, ∑ b : Fin n, A a b • outerProduct (e a) (e b) := by
      ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerProduct_apply, e,
        Pi.single_apply]
      rw [Finset.sum_eq_single p (fun a _ hap ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hap.symm])
        (fun h ↦ (h (Finset.mem_univ p)).elim),
        Finset.sum_eq_single q (fun b _ hbq ↦ by simp [hbq.symm])
        (fun h ↦ (h (Finset.mem_univ q)).elim)]; simp
    rw [hA]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hE a b)
  let eqv := Fintype.equivFin I0
  exact ⟨Fintype.card I0, ψ ∘ eqv.symm,
    (doesPhaseRetrieval_comp_equiv_iff eqv.symm).mpr hMR.doesPhaseRetrieval⟩

/-- Complex subspace phase retrieval requires at most as many subspaces as complex vector phase
retrieval requires vectors. -/
theorem complexSubspacePhaseRetrievalMinCount_le_vector (n : ℕ) :
    ComplexSubspacePhaseRetrievalMinCount n ≤ ComplexVectorPhaseRetrievalMinCount n := by
  rw [complexSubspacePhaseRetrievalMinCount_def, complexVectorPhaseRetrievalMinCount_def]
  exact csInf_le_csInf (OrderBot.bddBelow _) (exists_complex_vector_phaseRetrieval n)
    fun m ⟨φ, hφ⟩ ↦ ⟨fun i ↦ ℂ ∙ φ i,
      doesSubspacePhaseRetrieval_span_singleton_of_doesPhaseRetrieval hφ⟩

end MinCounts

end InnerProductSpace
