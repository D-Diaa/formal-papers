module

public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import PaperLib.Analysis.EquiangularTightFrame.Switching
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-!
# Binder, Welch–Spark Saturation, and Bender Block Designs

Simplex subfamilies (`Matrix.IsSimplexSubfamily`), the binder (`Matrix.binder`) and Welch–spark
saturation theorem, the bender (`Matrix.bender` and `Matrix.benderFinset`) of short circuits and
its `t`-design / BIBD theorem under homogeneous symmetry groups, together with concrete
positive and negative ETF witness constructions.

## Main declarations

- Binder and saturation (`Matrix`): `Matrix.IsSimplexSubfamily`, `Matrix.isSimplexSubfamily_def`,
  `Matrix.isSimplexSubfamily_iff`, `Matrix.isSimplexSubfamily_iff_isTightFrame`,
  `Matrix.IsSimplexSubfamily.two_le_card`,
  `Matrix.IsSimplexSubfamily.isLinearlyDependentSubfamily`, `Matrix.binder`, `Matrix.binder_def`,
  `Matrix.mem_binder_iff`, `Matrix.IsEquiangular.card_eq_sparkNat_of_mem_binder`,
  `Matrix.IsEquiangular.sparkNat_eq_one_add_div_iff_binder_nonempty`,
  `Matrix.IsETF.sparkNat_eq_one_add_sqrt_iff_binder_nonempty`.
- Bender and block designs (`Matrix`): `Matrix.bender`, `Matrix.bender_def`,
  `Matrix.mem_bender_iff`, `Matrix.bender_nonempty_of_card_lt`, `Matrix.benderFinset`,
  `Matrix.benderFinset_def`, `Matrix.mem_benderFinset_iff`, `Matrix.coe_benderFinset`,
  `Matrix.benderFinset_nonempty_of_card_lt`, `Matrix.IsEquiangular.binder_subset_bender`,
  `Matrix.IsEquiangular.bender_eq_binder_of_binder_nonempty`,
  `Matrix.IsETF.bender_eq_binder_of_binder_nonempty`, `Matrix.IsFullSpark.mem_bender_iff`,
  `Matrix.IsFullSpark.benderFinset_eq`, `Matrix.IsFullSpark.isTDesign_benderFinset`,
  `Matrix.IsFullSpark.isBIBD_benderFinset`,
  `Matrix.isTDesign_benderFinset_of_isPretransitive_powersetCard`,
  `Matrix.isBIBD_benderFinset_of_isPretransitive_powersetCard_two`,
  `Matrix.IsEquiangular.isBIBD_benderFinset_of_isPretransitive_powersetCard_two`,
  `Matrix.isLinearlyDependentSubfamily_image_iff_mem_lineSymmetryGroup`,
  `Matrix.mem_benderFinset_image_iff_mem_lineSymmetryGroup`,
  `Matrix.isTDesign_benderFinset_of_lineSymmetryGroup`,
  `Matrix.IsETF.isBIBD_benderFinset_of_two_homogeneous_lineSymmetryGroup`.
- Concrete ETF witnesses (`Matrix`): `Matrix.tetrahedronETFMatrix`,
  `Matrix.tetrahedronETFMatrix_def`, `Matrix.tetrahedronETFMatrix_apply`,
  `Matrix.isRegularSimplexETF_tetrahedronETFMatrix`, `Matrix.univ_mem_binder_tetrahedronETFMatrix`,
  `Matrix.icosahedronETFMatrix`, `Matrix.icosahedronETFMatrix_def`,
  `Matrix.icosahedronETFMatrix_apply`, `Matrix.isETF_icosahedronETFMatrix`,
  `Matrix.binder_icosahedronETFMatrix_eq_empty`, `Matrix.exists_nontrivial_binder_nonempty`,
  `Matrix.exists_nontrivial_binder_empty`, `Matrix.exists_nontrivial_benderFinset_nonempty`,
  `Matrix.exists_nontrivial_benderFinset_empty`.
-/

public section

open scoped InnerProductSpace ComplexConjugate Pointwise

namespace Matrix

/-! ### Simplex subfamilies, binder, and saturation -/

section BinderSaturation

variable {𝕜 I J : Type*} [RCLike 𝕜]

/-- A column subset `S : Finset J` of `Φ : Matrix I J 𝕜` forms a *simplex subfamily* if its
columns form a simplex ETF for their span `Submodule.span 𝕜 (frameCol Φ '' (S : Set J))`. -/
@[expose]
def IsSimplexSubfamily [Fintype I] (Φ : Matrix I J 𝕜) (S : Finset J) : Prop :=
  let V := Submodule.span 𝕜 (frameCol Φ '' (S : Set J))
  ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V) (A b₀ a : ℝ),
    IsSimplexETF
      (Matrix.of fun i (j : S) ↦
        b.repr ⟨frameCol Φ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩ i)
      A b₀ a

/-- Definitional equation for `Matrix.IsSimplexSubfamily`. -/
theorem isSimplexSubfamily_def [Fintype I] (Φ : Matrix I J 𝕜) (S : Finset J) :
    IsSimplexSubfamily Φ S =
      (let V := Submodule.span 𝕜 (frameCol Φ '' (S : Set J))
       ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V) (A b₀ a : ℝ),
         IsSimplexETF
           (Matrix.of fun i (j : S) ↦
             b.repr ⟨frameCol Φ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩ i)
           A b₀ a) := rfl

/-- Characterization of `Matrix.IsSimplexSubfamily`. -/
theorem isSimplexSubfamily_iff [Fintype I] {Φ : Matrix I J 𝕜} {S : Finset J} :
    IsSimplexSubfamily Φ S ↔
      let V := Submodule.span 𝕜 (frameCol Φ '' (S : Set J))
      ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V) (A b₀ a : ℝ),
        IsSimplexETF
          (Matrix.of fun i (j : S) ↦
            b.repr ⟨frameCol Φ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩ i)
          A b₀ a := Iff.rfl

private lemma isTightFrame_comp_linearIsometryEquiv {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (v : ι → E) (A : ℝ) :
    InnerProductSpace.IsTightFrame 𝕜 (fun i ↦ e (v i)) A ↔
      InnerProductSpace.IsTightFrame 𝕜 v A := by
  simp only [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (e x)
    have hinner (i : ι) : ⟪e (v i), e x⟫_𝕜 = ⟪v i, x⟫_𝕜 := e.inner_map_map (v i) x
    simpa [hinner, e.norm_map] using hx
  · have hy := h (e.symm y)
    have hinner (i : ι) : ⟪v i, e.symm y⟫_𝕜 = ⟪e (v i), y⟫_𝕜 := by
      simpa using (e.inner_map_map (v i) (e.symm y)).symm
    simpa [hinner, e.symm.norm_map] using hy

/-- Intrinsic Hilbert-space characterization of `Matrix.IsSimplexSubfamily`: the restricted family
is an equiangular tight frame for its span `V` and satisfies `S.card = Module.finrank 𝕜 V + 1`. -/
theorem isSimplexSubfamily_iff_isTightFrame [Fintype I] {Φ : Matrix I J 𝕜} {S : Finset J} :
    IsSimplexSubfamily Φ S ↔
      let V := Submodule.span 𝕜 (frameCol Φ '' (S : Set J))
      (∃ A : ℝ, InnerProductSpace.IsTightFrame 𝕜
        (fun j : S ↦ (⟨frameCol Φ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩ : V)) A) ∧
      (∃ b₀ a : ℝ, 0 < b₀ ∧ 0 ≤ a ∧ (∀ j ∈ S, ‖frameCol Φ j‖ ^ 2 = b₀) ∧
        (∀ j ∈ S, ∀ k ∈ S, j ≠ k → ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ = a)) ∧
      S.card = Module.finrank 𝕜 V + 1 := by
  classical
  let V := Submodule.span 𝕜 (frameCol Φ '' (S : Set J))
  let vS : S → V := fun j ↦ ⟨frameCol Φ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩
  have hcol_repr (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V) (j : S) :
      frameCol (Matrix.of fun i (k : S) ↦ b.repr (vS k) i) j = b.repr (vS j) :=
    PiLp.ext fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨b, A, b₀, a, hsim⟩
    have htf : InnerProductSpace.IsTightFrame 𝕜 vS A := by
      rw [← isTightFrame_comp_linearIsometryEquiv b.repr vS A]
      have htfM := (isTightFrame_frameCol_iff_isTightFrameMatrix).mpr hsim.isETF.isTightFrameMatrix
      convert htfM using 1
      ext j i; exact congrFun (congrArg WithLp.ofLp (hcol_repr b j).symm) i
    refine ⟨⟨A, htf⟩, ⟨b₀, a, hsim.isETF.isEquiangular.sq_norm_pos,
      hsim.isETF.isEquiangular.coherence_nonneg, fun j hj ↦ ?_, fun j hj k hk hjk ↦ ?_⟩, ?_⟩
    · have hnorm := hsim.isETF.isEquiangular.norm_frameCol_sq ⟨j, hj⟩
      rwa [hcol_repr b ⟨j, hj⟩, b.repr.norm_map] at hnorm
    · have hinner := hsim.isETF.isEquiangular.norm_inner_frameCol_of_ne
        (show (⟨j, hj⟩ : S) ≠ ⟨k, hk⟩ from fun h ↦ hjk (congrArg Subtype.val h))
      rwa [hcol_repr b ⟨j, hj⟩, hcol_repr b ⟨k, hk⟩, b.repr.inner_map_map] at hinner
    · simpa [Fintype.card_coe, Fintype.card_fin] using hsim.card_eq_succ
  · rintro ⟨⟨A, htf⟩, ⟨b₀, a, hb₀, ha, hnorm, hinner⟩, hcard⟩
    let b := stdOrthonormalBasis 𝕜 V
    let Ψ : Matrix (Fin (Module.finrank 𝕜 V)) S 𝕜 := Matrix.of fun i j ↦ b.repr (vS j) i
    have htf_Ψ : InnerProductSpace.IsTightFrame 𝕜 (frameCol Ψ) A := by
      have h1 := (isTightFrame_comp_linearIsometryEquiv b.repr vS A).mpr htf
      convert h1 using 1
      ext j i; exact congrFun (congrArg WithLp.ofLp (hcol_repr b j)) i
    refine ⟨b, A, b₀, a, ⟨⟨(isTightFrame_frameCol_iff_isTightFrameMatrix).mp htf_Ψ,
      ⟨hb₀, ha, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩, ?_⟩⟩
    · rw [hcol_repr b j, b.repr.norm_map]; exact hnorm j.1 j.2
    · rw [hcol_repr b j, hcol_repr b k, b.repr.inner_map_map]
      exact hinner j.1 j.2 k.1 k.2 (fun h ↦ hjk (Subtype.ext h))
    · simpa [Fintype.card_coe, Fintype.card_fin] using hcard

/-- Any simplex subfamily `S` has cardinality at least `2`. -/
theorem IsSimplexSubfamily.two_le_card [Fintype I] {Φ : Matrix I J 𝕜} {S : Finset J}
    (hS : IsSimplexSubfamily Φ S) : 2 ≤ S.card := by
  obtain ⟨_, ⟨b₀, _, hb₀, _, hnorm, _⟩, hcard⟩ := isSimplexSubfamily_iff_isTightFrame.mp hS
  have h1 : 1 ≤ S.card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h1
  have hne0 : frameCol Φ j ≠ 0 := fun h0 ↦ by
    have hsq := hnorm j hj
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact hb₀.ne hsq
  have hfin_pos : 1 ≤ Module.finrank 𝕜 (Submodule.span 𝕜 (frameCol Φ '' (S : Set J))) := by
    by_contra h0
    have hbot : Submodule.span 𝕜 (frameCol Φ '' (S : Set J)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hmem : frameCol Φ j ∈ (⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 I)) :=
      hbot ▸ Submodule.subset_span ⟨j, hj, rfl⟩
    exact hne0 ((Submodule.mem_bot 𝕜).mp hmem)
  omega

/-- Every simplex subfamily is linearly dependent. -/
theorem IsSimplexSubfamily.isLinearlyDependentSubfamily [Fintype I] {Φ : Matrix I J 𝕜}
    {S : Finset J} (hS : IsSimplexSubfamily Φ S) : IsLinearlyDependentSubfamily Φ S := by
  obtain ⟨_, _, hcard⟩ := isSimplexSubfamily_iff_isTightFrame.mp hS
  intro hli
  let V := Submodule.span 𝕜 (frameCol Φ '' (S : Set J))
  let vS : S → V := fun j ↦ ⟨frameCol Φ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩
  have hliV : LinearIndependent 𝕜 vS := hli.of_comp V.subtype
  have hle : Fintype.card S ≤ Module.finrank 𝕜 V := hliV.fintype_card_le_finrank
  rw [Fintype.card_coe] at hle
  change S.card = Module.finrank 𝕜 V + 1 at hcard
  omega

private lemma isSimplexSubfamily_card_eq_one_add_div [Fintype I] {Φ : Matrix I J 𝕜}
    {S : Finset J} (hS : IsSimplexSubfamily Φ S) :
    ∃ b₀ a : ℝ, 0 < b₀ ∧ 0 < a ∧ (∀ j ∈ S, ‖frameCol Φ j‖ ^ 2 = b₀) ∧
      (∀ j ∈ S, ∀ k ∈ S, j ≠ k → ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ = a) ∧
      (S.card : ℝ) = 1 + b₀ / a := by
  have htwo := hS.two_le_card
  obtain ⟨b, A, b₀, a, hsim⟩ := hS
  let V := Submodule.span 𝕜 (frameCol Φ '' (S : Set J))
  let Ψ : Matrix (Fin (Module.finrank 𝕜 V)) S 𝕜 :=
    Matrix.of fun i j ↦ b.repr ⟨frameCol Φ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩ i
  have hfin_pos : 0 < Module.finrank 𝕜 V := by
    have hsucc : S.card = Module.finrank 𝕜 V + 1 := by
      simpa [Fintype.card_coe, Fintype.card_fin] using hsim.card_eq_succ
    omega
  have hNonempty : Nonempty (Fin (Module.finrank 𝕜 V)) := Fin.pos_iff_nonempty.mp hfin_pos
  have hS1 : 1 < Fintype.card S := by rw [Fintype.card_coe]; omega
  have hsq := hsim.isETF.coherence_sq_eq hS1
  have hcardS : (Fintype.card S : ℝ) = (Fintype.card (Fin (Module.finrank 𝕜 V)) : ℝ) + 1 := by
    exact_mod_cast hsim.card_eq_succ
  have hd : (0 : ℝ) < Fintype.card (Fin (Module.finrank 𝕜 V)) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hcardS, add_sub_cancel_left, add_sub_cancel_right, mul_one] at hsq
  have ha_mul : a * (Fintype.card (Fin (Module.finrank 𝕜 V)) : ℝ) = b₀ := by
    have hsq' : (a * (Fintype.card (Fin (Module.finrank 𝕜 V)) : ℝ)) ^ 2 = b₀ ^ 2 := by
      linarith [(eq_div_iff (mul_pos hd hd).ne').mp hsq]
    exact (sq_eq_sq₀ (mul_nonneg hsim.isETF.isEquiangular.coherence_nonneg hd.le)
      hsim.isETF.isEquiangular.sq_norm_pos.le).mp hsq'
  have ha_pos : 0 < a := pos_of_mul_pos_left (ha_mul ▸ hsim.isETF.isEquiangular.sq_norm_pos) hd.le
  have hdiv : b₀ / a = (Fintype.card (Fin (Module.finrank 𝕜 V)) : ℝ) :=
    div_eq_of_eq_mul ha_pos.ne' (ha_mul.symm.trans (mul_comm _ _))
  have hcard_real : (S.card : ℝ) = 1 + b₀ / a := by
    have : (S.card : ℝ) = (Fintype.card S : ℝ) := by simp
    linarith [hcardS, hdiv]
  refine ⟨b₀, a, hsim.isETF.isEquiangular.sq_norm_pos, ha_pos, fun j hj ↦ ?_,
    fun j hj k hk hjk ↦ ?_, hcard_real⟩
  · have h1 := hsim.isETF.isEquiangular.norm_frameCol_sq ⟨j, hj⟩
    have hcol : frameCol Ψ ⟨j, hj⟩ =
        b.repr ⟨frameCol Φ j, Submodule.subset_span ⟨j, hj, rfl⟩⟩ := PiLp.ext fun _ ↦ rfl
    rwa [hcol, b.repr.norm_map] at h1
  · have h1 := hsim.isETF.isEquiangular.norm_inner_frameCol_of_ne
      (show (⟨j, hj⟩ : S) ≠ ⟨k, hk⟩ from fun h ↦ hjk (congrArg Subtype.val h))
    have hcol₁ : frameCol Ψ ⟨j, hj⟩ =
        b.repr ⟨frameCol Φ j, Submodule.subset_span ⟨j, hj, rfl⟩⟩ := PiLp.ext fun _ ↦ rfl
    have hcol₂ : frameCol Ψ ⟨k, hk⟩ =
        b.repr ⟨frameCol Φ k, Submodule.subset_span ⟨k, hk, rfl⟩⟩ := PiLp.ext fun _ ↦ rfl
    rwa [hcol₁, hcol₂, b.repr.inner_map_map] at h1

private lemma isSimplexSubfamily_of_equiangular_card_eq_one_add_div [Fintype I]
    {Φ : Matrix I J 𝕜} {b a : ℝ} (hΦ : IsEquiangular Φ b a) (ha : 0 < a)
    {S : Finset J} (hSdep : IsLinearlyDependentSubfamily Φ S)
    (hScard : (S.card : ℝ) = 1 + b / a) :
    IsSimplexSubfamily Φ S := by
  classical
  obtain ⟨c, ⟨j₁, hj₁, hcj₁⟩, hsum⟩ := isLinearlyDependentSubfamily_iff_exists_sum_eq_zero.mp hSdep
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image S (fun j ↦ ‖c j‖) hSdep.nonempty
  have hr_pos : 0 < ‖c j₀‖ := lt_of_lt_of_le (norm_pos_iff.mpr hcj₁) (hmax j₁ hj₁)
  have hinner0 : ⟪frameCol Φ j₀, ∑ j ∈ S, c j • frameCol Φ j⟫_𝕜 = 0 := by
    rw [hsum, inner_zero_right]
  rw [inner_sum, ← Finset.add_sum_erase S _ hj₀, inner_smul_right,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hΦ.norm_frameCol_sq j₀] at hinner0
  have hdiag_eq : c j₀ * (b : 𝕜) =
      -∑ j ∈ S.erase j₀, c j * ⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜 := by
    rw [eq_neg_iff_add_eq_zero.mpr hinner0]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right]
  have hsum_eq : ∑ j ∈ S.erase j₀, ‖c j‖ * a = ∑ _j ∈ S.erase j₀, ‖c j₀‖ * a := by
    refine le_antisymm (Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (hmax j (Finset.erase_subset _ _ hj)) ha.le) ?_
    have h1 : ‖c j₀‖ * b ≤ ∑ j ∈ S.erase j₀, ‖c j‖ * a := by
      calc ‖c j₀‖ * b
          = ‖c j₀ * (b : 𝕜)‖ := by
            rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hΦ.sq_norm_pos]
        _ = ‖∑ j ∈ S.erase j₀, c j * ⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜‖ := by
            rw [hdiag_eq, norm_neg]
        _ ≤ ∑ j ∈ S.erase j₀, ‖c j * ⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜‖ := norm_sum_le _ _
        _ = ∑ j ∈ S.erase j₀, ‖c j‖ * a := Finset.sum_congr rfl fun j hj ↦ by
            rw [norm_mul, hΦ.norm_inner_frameCol_of_ne (Finset.ne_of_mem_erase hj).symm]
    have h2 : ∑ _j ∈ S.erase j₀, ‖c j₀‖ * a = ‖c j₀‖ * b := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hj₀, nsmul_eq_mul,
        Nat.cast_sub hSdep.card_pos, Nat.cast_one, show (S.card : ℝ) - 1 = b / a by linarith]
      field_simp [ha.ne']
    linarith
  have hnorm_c (j : J) (hj : j ∈ S) : ‖c j‖ = ‖c j₀‖ := by
    by_cases hjj₀ : j = j₀
    · subst hjj₀; rfl
    · have hmem := (Finset.sum_eq_sum_iff_of_le (fun k hk ↦
        mul_le_mul_of_nonneg_right (hmax k (Finset.erase_subset _ _ hk)) ha.le)).mp hsum_eq
      exact mul_right_cancel₀ ha.ne' (hmem j (Finset.mem_erase.mpr ⟨hjj₀, hj⟩))
  let u : J → 𝕜 := fun j ↦ ((‖c j₀‖⁻¹ : ℝ) : 𝕜) * c j
  let ψ : S → EuclideanSpace 𝕜 I := fun j ↦ u j.1 • frameCol Φ j.1
  have hu_norm (j : S) : ‖u j.1‖ = 1 := by
    simp only [u, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hr_pos.le),
      hnorm_c j.1 j.2, inv_mul_cancel₀ hr_pos.ne']
  have hu_ne (j : S) : u j.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm j]; exact one_ne_zero)
  have hψ_sum : ∑ j : S, ψ j = 0 := by
    have h1 : ∑ j : S, ψ j = ((‖c j₀‖⁻¹ : ℝ) : 𝕜) • ∑ j ∈ S, c j • frameCol Φ j := by
      rw [Finset.smul_sum, ← S.sum_coe_sort (fun j ↦ ((‖c j₀‖⁻¹ : ℝ) : 𝕜) • (c j • frameCol Φ j))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ψ, u, smul_smul]
    rw [h1, hsum, smul_zero]
  have hψ_norm (j : S) : ‖ψ j‖ ^ 2 = b := by
    rw [norm_smul, hu_norm j, one_mul, hΦ.norm_frameCol_sq j.1]
  have hψ_inner_norm {j k : S} (hjk : j ≠ k) : ‖⟪ψ j, ψ k⟫_𝕜‖ = a := by
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hu_norm j,
      hu_norm k, one_mul, one_mul]
    exact hΦ.norm_inner_frameCol_of_ne fun h ↦ hjk (Subtype.ext h)
  have hψ_inner {j k : S} (hjk : j ≠ k) : ⟪ψ j, ψ k⟫_𝕜 = -(a : 𝕜) := by
    have h0 : ⟪ψ j, ∑ m : S, ψ m⟫_𝕜 = 0 := by rw [hψ_sum, inner_zero_right]
    rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hψ_norm j] at h0
    have hre_sum : ∑ m ∈ Finset.univ.erase j, RCLike.re ⟪ψ j, ψ m⟫_𝕜 = -b := by
      have hre0 := congrArg RCLike.re h0
      simp only [map_add, RCLike.ofReal_re, map_sum, map_zero] at hre0
      linarith
    have hle_m (m : S) (hm : m ∈ Finset.univ.erase j) :
        -a ≤ RCLike.re ⟪ψ j, ψ m⟫_𝕜 := by
      have hne : j ≠ m := (Finset.ne_of_mem_erase hm).symm
      have habs := RCLike.abs_re_le_norm ⟪ψ j, ψ m⟫_𝕜
      rw [hψ_inner_norm hne] at habs
      linarith [(abs_le.mp habs).1]
    have hconst : ∑ _m ∈ Finset.univ.erase j, (-a) =
        ∑ m ∈ Finset.univ.erase j, RCLike.re ⟪ψ j, ψ m⟫_𝕜 := by
      rw [hre_sum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        Nat.cast_sub hSdep.card_pos, Nat.cast_one, show (S.card : ℝ) - 1 = b / a by linarith]
      field_simp [ha.ne']
    have hre_k : RCLike.re ⟪ψ j, ψ k⟫_𝕜 = -a :=
      ((Finset.sum_eq_sum_iff_of_le hle_m).mp hconst k
        (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)).symm
    have him0 : RCLike.im ⟪ψ j, ψ k⟫_𝕜 = 0 := by
      have hnsq := RCLike.normSq_apply ⟪ψ j, ψ k⟫_𝕜
      rw [RCLike.normSq_eq_def', hψ_inner_norm hjk, hre_k] at hnsq
      have him_sq : RCLike.im ⟪ψ j, ψ k⟫_𝕜 * RCLike.im ⟪ψ j, ψ k⟫_𝕜 = 0 := by nlinarith
      exact mul_self_eq_zero.mp him_sq
    apply RCLike.ext
    · simpa using hre_k
    · simpa using him0
  have hinner_combo (y : S → 𝕜) (hy : ∑ j : S, y j = 0) (k : S) :
      ⟪ψ k, ∑ j : S, y j • ψ j⟫_𝕜 = ((b + a : ℝ) : 𝕜) * y k := by
    rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hdiag : ⟪ψ k, y k • ψ k⟫_𝕜 = (b : 𝕜) * y k := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hψ_norm k, mul_comm]
    have hoff : ∑ j ∈ Finset.univ.erase k, ⟪ψ k, y j • ψ j⟫_𝕜 =
        -(a : 𝕜) * ∑ j ∈ Finset.univ.erase k, y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [inner_smul_right, hψ_inner (Finset.ne_of_mem_erase hj).symm]
      ring
    have hrem : ∑ j ∈ Finset.univ.erase k, y j = -y k := by
      have hy' := hy
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hy'
      exact eq_neg_of_add_eq_zero_right hy'
    rw [hdiag, hoff, hrem]
    push_cast; ring
  have hnorm_combo (y : S → 𝕜) (hy : ∑ j : S, y j = 0) :
      ‖∑ j : S, y j • ψ j‖ ^ 2 = (b + a) * ∑ j : S, ‖y j‖ ^ 2 := by
    have hself : ⟪∑ k : S, y k • ψ k, ∑ j : S, y j • ψ j⟫_𝕜 =
        (((b + a) * ∑ k : S, ‖y k‖ ^ 2 : ℝ) : 𝕜) := by
      rw [sum_inner]
      have hterm (k : S) : ⟪y k • ψ k, ∑ j : S, y j • ψ j⟫_𝕜 =
          ((b + a : ℝ) : 𝕜) * ((‖y k‖ ^ 2 : ℝ) : 𝕜) := by
        rw [inner_smul_left, hinner_combo y hy k, ← RCLike.star_def, mul_comm (star (y k)),
          mul_assoc, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
      simp_rw [hterm, ← Finset.mul_sum, ← RCLike.ofReal_sum, RCLike.ofReal_mul]
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hself
    exact (RCLike.ofReal_inj (K := 𝕜)).mp hself
  let V := Submodule.span 𝕜 (frameCol Φ '' (S : Set J))
  have hV_eq : Submodule.span 𝕜 (Set.range ψ) = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, j.2, rfl⟩)
    · rintro _ ⟨j, hj, rfl⟩
      have heq : frameCol Φ j = (u j)⁻¹ • ψ ⟨j, hj⟩ := by
        simp [ψ, smul_smul, inv_mul_cancel₀ (hu_ne ⟨j, hj⟩)]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  have hS_pos : 0 < S.card := hSdep.card_pos
  have hfinrank : S.card = Module.finrank 𝕜 V + 1 := by
    obtain ⟨k₀, hk₀⟩ := hSdep.nonempty
    let s₀ : S := ⟨k₀, hk₀⟩
    let ψ' : {j : S // j ≠ s₀} → V := fun j ↦ ⟨ψ j.1, hV_eq ▸ Submodule.subset_span ⟨j.1, rfl⟩⟩
    have hψ'_span : Submodule.span 𝕜 (Set.range ψ') = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hxV : (x : EuclideanSpace 𝕜 I) ∈ Submodule.span 𝕜 (Set.range ψ) := hV_eq.symm ▸ x.2
      obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hxV
      have hx_eq : x = ∑ j : {j : S // j ≠ s₀}, (α j.1 - α s₀) • ψ' j := by
        apply Subtype.ext
        rw [← hα, Submodule.coe_sum]
        simp_rw [SetLike.val_smul, ψ', sub_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum]
        have hsum_all : ∑ j : {j : S // j ≠ s₀}, ψ j.1 = -ψ s₀ := by
          have h1 := hψ_sum
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)] at h1
          have h2 : ∑ j ∈ Finset.univ.erase s₀, ψ j = ∑ j : {j : S // j ≠ s₀}, ψ j.1 := by
            refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [h2] at h1
          exact eq_neg_of_add_eq_zero_right h1
        have hsum_α : ∑ j : S, α j • ψ j =
            α s₀ • ψ s₀ + ∑ j : {j : S // j ≠ s₀}, α j.1 • ψ j.1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
          congr 1
          refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_all, smul_neg, sub_neg_eq_add, hsum_α]; abel
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hψ'_li : LinearIndependent 𝕜 ψ' := by
      rw [Fintype.linearIndependent_iff]
      intro α hα j
      let α' : S → 𝕜 := fun k ↦ if h : k = s₀ then 0 else α ⟨k, h⟩
      let m : 𝕜 := (∑ k : S, α' k) / (S.card : 𝕜)
      let y : S → 𝕜 := fun k ↦ α' k - m
      have hy_sum : ∑ k : S, y k = 0 := by
        simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul, m]
        have hSc_ne : (S.card : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
        rw [mul_div_cancel₀ _ hSc_ne, sub_self]
      have hy_vec : ∑ k : S, y k • ψ k = 0 := by
        simp only [y, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hψ_sum, smul_zero,
          sub_zero]
        have hsum_α' : ∑ k : S, α' k • ψ k = ∑ k : {k : S // k ≠ s₀}, α k • ψ k.1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
          have h0 : α' s₀ • ψ s₀ = 0 := by simp [α']
          rw [h0, zero_add]
          refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
            (fun k hk ↦ by simp [α', (Finset.mem_erase.mp hk).1])
        rw [hsum_α']
        have hval := congrArg Subtype.val hα
        rwa [Submodule.coe_sum, ZeroMemClass.coe_zero] at hval
      have hnorm0 := hnorm_combo y hy_sum
      rw [hy_vec, norm_zero, zero_pow two_ne_zero] at hnorm0
      have hba_pos : 0 < b + a := by linarith [hΦ.sq_norm_pos]
      have hsum_y0 : ∑ k : S, ‖y k‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hnorm0.symm).resolve_left hba_pos.ne'
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum_y0
      have hy0 (k : S) : y k = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum_y0 k (Finset.mem_univ k)))
      have hm0 : m = 0 := by
        have hys := hy0 s₀
        simpa [y, α'] using hys
      have hyj := hy0 j.1
      simpa [y, α', j.2, hm0] using hyj
    have hfr := finrank_span_eq_card hψ'_li
    rw [hψ'_span, finrank_top] at hfr
    have hcard_sub : Fintype.card {j : S // j ≠ s₀} = S.card - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_unique]
    omega
  refine isSimplexSubfamily_iff_isTightFrame.mpr ⟨⟨b + a, ?_⟩,
    ⟨b, a, hΦ.sq_norm_pos, ha.le, fun j _ ↦ hΦ.norm_frameCol_sq j,
      fun j _ k _ hjk ↦ hΦ.norm_inner_frameCol_of_ne hjk⟩, hfinrank⟩
  rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨by linarith [hΦ.sq_norm_pos], le_rfl, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩ <;>
  · rw [tsum_fintype]
    have hxV : (x : EuclideanSpace 𝕜 I) ∈ Submodule.span 𝕜 (Set.range ψ) := hV_eq.symm ▸ x.2
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hxV
    let m : 𝕜 := (∑ j : S, α j) / (S.card : 𝕜)
    let y : S → 𝕜 := fun j ↦ α j - m
    have hy_sum : ∑ j : S, y j = 0 := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, m]
      have hSc_ne : (S.card : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
      rw [mul_div_cancel₀ _ hSc_ne, sub_self]
    have hx_y : (x : EuclideanSpace 𝕜 I) = ∑ j : S, y j • ψ j := by
      simp only [y, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hψ_sum, smul_zero,
        sub_zero, hα]
    have hsum_inner : ∑ j : S, ‖⟪(⟨frameCol Φ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩ : V),
        x⟫_𝕜‖ ^ 2 = (b + a) * ‖x‖ ^ 2 := by
      have hterm (j : S) :
          ‖⟪(⟨frameCol Φ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩ : V), x⟫_𝕜‖ ^ 2 =
            (b + a) ^ 2 * ‖y j‖ ^ 2 := by
        have hcol_ψ : frameCol Φ j.1 = (u j.1)⁻¹ • ψ j := by
          simp [ψ, smul_smul, inv_mul_cancel₀ (hu_ne j)]
        change ‖⟪frameCol Φ j.1, (x : EuclideanSpace 𝕜 I)⟫_𝕜‖ ^ 2 = _
        rw [hcol_ψ, inner_smul_left, hx_y, hinner_combo y hy_sum j, norm_mul, norm_mul,
          RCLike.norm_conj, norm_inv, hu_norm j, inv_one, one_mul, RCLike.norm_ofReal,
          abs_of_nonneg (by linarith [hΦ.sq_norm_pos]), mul_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      have hnx : ‖x‖ ^ 2 = (b + a) * ∑ j : S, ‖y j‖ ^ 2 := by
        change ‖(x : EuclideanSpace 𝕜 I)‖ ^ 2 = _
        rw [hx_y, hnorm_combo y hy_sum]
      rw [hnx]; ring
    linarith

/-- The *binder* of `Φ : Matrix I J 𝕜` is the set of column subsets forming simplex ETFs for
their linear span. -/
@[expose]
def binder [Fintype I] (Φ : Matrix I J 𝕜) : Set (Finset J) :=
  {S | IsSimplexSubfamily Φ S}

/-- Definitional equation for `Matrix.binder`. -/
theorem binder_def [Fintype I] (Φ : Matrix I J 𝕜) :
    binder Φ = {S | IsSimplexSubfamily Φ S} := rfl

/-- Membership characterization for `Matrix.binder`. -/
@[simp, grind =]
theorem mem_binder_iff [Fintype I] {Φ : Matrix I J 𝕜} {S : Finset J} :
    S ∈ binder Φ ↔ IsSimplexSubfamily Φ S := Iff.rfl

/-- For an equiangular matrix `Φ`, every block `S ∈ binder Φ` has cardinality `sparkNat Φ`. -/
theorem IsEquiangular.card_eq_sparkNat_of_mem_binder [Fintype I] {Φ : Matrix I J 𝕜} {b a : ℝ}
    (hΦ : IsEquiangular Φ b a) {S : Finset J} (hS : S ∈ binder Φ) :
    S.card = sparkNat Φ := by
  have hsim : IsSimplexSubfamily Φ S := mem_binder_iff.mp hS
  obtain ⟨b₀, a₀, _, ha₀, hnorm, hinner, hScard⟩ := isSimplexSubfamily_card_eq_one_add_div hsim
  obtain ⟨j₁, j₂, hj₁, hj₂, hne⟩ := Finset.one_lt_card_iff.mp hsim.two_le_card
  have hb_eq : b₀ = b := (hnorm j₁ hj₁).symm.trans (hΦ.norm_frameCol_sq j₁)
  have ha_eq : a₀ = a := (hinner j₁ hj₁ j₂ hj₂ hne).symm.trans (hΦ.norm_inner_frameCol_of_ne hne)
  subst hb_eq ha_eq
  have hle : sparkNat Φ ≤ S.card := sparkNat_le_card hsim.isLinearlyDependentSubfamily
  obtain ⟨T, hTcard, hTdep⟩ :=
    exists_isLinearlyDependentSubfamily_card_eq_sparkNat_of_exists
      ⟨S, hsim.isLinearlyDependentSubfamily⟩
  have hbound := hΦ.one_add_div_le_card_of_dependent ha₀ hTdep
  have hreal : (S.card : ℝ) = (T.card : ℝ) := by
    have : (T.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hTcard ▸ hle
    linarith
  have hST : S.card = T.card := by exact_mod_cast hreal
  exact hST.trans hTcard

/-- Welch–spark saturation for equiangular matrices: when `0 < a` and
`Fintype.card I < Fintype.card J`, equality `(sparkNat Φ : ℝ) = 1 + b / a` holds if and only if
`binder Φ` is nonempty. -/
theorem IsEquiangular.sparkNat_eq_one_add_div_iff_binder_nonempty [Fintype I] [Fintype J]
    {Φ : Matrix I J 𝕜} {b a : ℝ} (hΦ : IsEquiangular Φ b a) (ha : 0 < a)
    (hcard : Fintype.card I < Fintype.card J) :
    (sparkNat Φ : ℝ) = 1 + b / a ↔ (binder Φ).Nonempty := by
  refine ⟨fun hsp ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · obtain ⟨S, hScard, hSdep⟩ := exists_isLinearlyDependentSubfamily_card_eq_sparkNat Φ hcard
    exact ⟨S, mem_binder_iff.mpr (isSimplexSubfamily_of_equiangular_card_eq_one_add_div
      hΦ ha hSdep (by rw [hScard, hsp]))⟩
  · have hsim : IsSimplexSubfamily Φ S := mem_binder_iff.mp hS
    obtain ⟨b₀, a₀, _, _, hnorm, hinner, hScard⟩ := isSimplexSubfamily_card_eq_one_add_div hsim
    obtain ⟨j₁, j₂, hj₁, hj₂, hne⟩ := Finset.one_lt_card_iff.mp hsim.two_le_card
    have hb_eq : b₀ = b := (hnorm j₁ hj₁).symm.trans (hΦ.norm_frameCol_sq j₁)
    have ha_eq : a₀ = a := (hinner j₁ hj₁ j₂ hj₂ hne).symm.trans (hΦ.norm_inner_frameCol_of_ne hne)
    have hsp : (sparkNat Φ : ℝ) = (S.card : ℝ) := by
      exact_mod_cast (hΦ.card_eq_sparkNat_of_mem_binder hS).symm
    rw [hsp, hScard, hb_eq, ha_eq]

/-- **Binder saturation theorem for ETFs**: for an `(A, b, a)`-ETF `Φ` with
`Fintype.card I < Fintype.card J`, equality
`(sparkNat Φ : ℝ) = 1 + √(card I * (card J - 1) / (card J - card I))` holds if and only if
`(binder Φ).Nonempty`. -/
theorem IsETF.sparkNat_eq_one_add_sqrt_iff_binder_nonempty [Fintype I] [DecidableEq I] [Fintype J]
    {Φ : Matrix I J 𝕜} {A b a : ℝ} (hΦ : IsETF Φ A b a)
    (hcard : Fintype.card I < Fintype.card J) :
    (sparkNat Φ : ℝ) = 1 + √((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) /
        ((Fintype.card J : ℝ) - Fintype.card I)) ↔ (binder Φ).Nonempty := by
  obtain ⟨ha, hsqrt⟩ := hΦ.div_coherence_eq_sqrt hcard
  rw [← hsqrt]
  exact hΦ.isEquiangular.sparkNat_eq_one_add_div_iff_binder_nonempty ha hcard

end BinderSaturation

/-! ### Bender and block design theorems -/

section BenderAndDesigns

variable {𝕜 I J : Type*}

/-- The *bender* of `Φ : Matrix I J 𝕜` is the set of short circuits, i.e., linearly dependent
column subsets `S : Finset J` of minimum cardinality `S.card = sparkNat Φ`. -/
@[expose]
def bender [Ring 𝕜] (Φ : Matrix I J 𝕜) : Set (Finset J) :=
  {S | S.card = sparkNat Φ ∧ IsLinearlyDependentSubfamily Φ S}

/-- Definitional equation for `Matrix.bender`. -/
theorem bender_def [Ring 𝕜] (Φ : Matrix I J 𝕜) :
    bender Φ = {S | S.card = sparkNat Φ ∧ IsLinearlyDependentSubfamily Φ S} := rfl

/-- Membership characterization for `Matrix.bender`. -/
@[simp, grind =]
theorem mem_bender_iff [Ring 𝕜] {Φ : Matrix I J 𝕜} {S : Finset J} :
    S ∈ bender Φ ↔ S.card = sparkNat Φ ∧ IsLinearlyDependentSubfamily Φ S := Iff.rfl

/-- When `Fintype.card I < Fintype.card J`, `bender Φ` is nonempty. -/
theorem bender_nonempty_of_card_lt [DivisionRing 𝕜] [Fintype I] [Fintype J] (Φ : Matrix I J 𝕜)
    (h : Fintype.card I < Fintype.card J) : (bender Φ).Nonempty :=
  exists_isLinearlyDependentSubfamily_card_eq_sparkNat Φ h

/-- The finite set of short circuits (`bender Φ`) when `J` is finite. -/
@[expose]
noncomputable def benderFinset [Ring 𝕜] [Fintype J] (Φ : Matrix I J 𝕜) : Finset (Finset J) := by
  classical
  exact Finset.univ.filter (· ∈ bender Φ)

/-- Definitional equation for `Matrix.benderFinset`. -/
theorem benderFinset_def [Ring 𝕜] [Fintype J] (Φ : Matrix I J 𝕜) :
    benderFinset Φ = (by classical exact Finset.univ.filter (· ∈ bender Φ)) := rfl

/-- Membership characterization for `Matrix.benderFinset`. -/
@[simp, grind =]
theorem mem_benderFinset_iff [Ring 𝕜] [Fintype J] {Φ : Matrix I J 𝕜} {S : Finset J} :
    S ∈ benderFinset Φ ↔ S ∈ bender Φ := by
  classical
  simp [benderFinset_def]

/-- Coercion of `benderFinset Φ` to `Set (Finset J)` equals `bender Φ`. -/
@[simp]
theorem coe_benderFinset [Ring 𝕜] [Fintype J] (Φ : Matrix I J 𝕜) :
    (benderFinset Φ : Set (Finset J)) = bender Φ := by
  ext S; simp

/-- When `Fintype.card I < Fintype.card J`, `benderFinset Φ` is nonempty. -/
theorem benderFinset_nonempty_of_card_lt [DivisionRing 𝕜] [Fintype I] [Fintype J]
    (Φ : Matrix I J 𝕜) (h : Fintype.card I < Fintype.card J) :
    (benderFinset Φ).Nonempty := by
  obtain ⟨S, hS⟩ := bender_nonempty_of_card_lt Φ h
  exact ⟨S, mem_benderFinset_iff.mpr hS⟩

section BinderBenderEq

variable [RCLike 𝕜] [Fintype I]

/-- For an equiangular matrix `Φ`, every simplex subfamily lies in `bender Φ`. -/
theorem IsEquiangular.binder_subset_bender {Φ : Matrix I J 𝕜} {b a : ℝ}
    (hΦ : IsEquiangular Φ b a) : binder Φ ⊆ bender Φ := fun _ hS ↦
  mem_bender_iff.mpr ⟨hΦ.card_eq_sparkNat_of_mem_binder hS,
    (mem_binder_iff.mp hS).isLinearlyDependentSubfamily⟩

/-- If an equiangular matrix `Φ` has a nonempty binder, then `bender Φ = binder Φ`. -/
theorem IsEquiangular.bender_eq_binder_of_binder_nonempty {Φ : Matrix I J 𝕜} {b a : ℝ}
    (hΦ : IsEquiangular Φ b a) (hne : (binder Φ).Nonempty) : bender Φ = binder Φ := by
  refine Set.Subset.antisymm ?_ hΦ.binder_subset_bender
  obtain ⟨S₀, hS₀⟩ := hne
  have hsim₀ := mem_binder_iff.mp hS₀
  obtain ⟨b₀, a₀, _, ha₀, hnorm, hinner, hS₀card⟩ := isSimplexSubfamily_card_eq_one_add_div hsim₀
  obtain ⟨j₁, j₂, hj₁, hj₂, hne_j⟩ := Finset.one_lt_card_iff.mp hsim₀.two_le_card
  have hb_eq : b₀ = b := (hnorm j₁ hj₁).symm.trans (hΦ.norm_frameCol_sq j₁)
  have ha_eq : a₀ = a :=
    (hinner j₁ hj₁ j₂ hj₂ hne_j).symm.trans (hΦ.norm_inner_frameCol_of_ne hne_j)
  subst hb_eq ha_eq
  have hsp : (sparkNat Φ : ℝ) = 1 + b₀ / a₀ := by
    rw [← hΦ.card_eq_sparkNat_of_mem_binder hS₀]; exact hS₀card
  intro S hS
  obtain ⟨hScard, hSdep⟩ := mem_bender_iff.mp hS
  exact mem_binder_iff.mpr (isSimplexSubfamily_of_equiangular_card_eq_one_add_div hΦ ha₀ hSdep
    (by rw [hScard, hsp]))

/-- If an ETF `Φ` has a nonempty binder, then `bender Φ = binder Φ`. -/
theorem IsETF.bender_eq_binder_of_binder_nonempty [DecidableEq I] [Fintype J]
    {Φ : Matrix I J 𝕜} {A b a : ℝ} (hΦ : IsETF Φ A b a) (hne : (binder Φ).Nonempty) :
    bender Φ = binder Φ :=
  hΦ.isEquiangular.bender_eq_binder_of_binder_nonempty hne

end BinderBenderEq

section FullSparkBender

variable [DivisionRing 𝕜] [Fintype I] [Fintype J]

/-- For a full-spark matrix `Φ`, `S ∈ bender Φ` iff `S.card = Fintype.card I + 1`. -/
theorem IsFullSpark.mem_bender_iff {Φ : Matrix I J 𝕜} (h : IsFullSpark Φ) (S : Finset J) :
    S ∈ bender Φ ↔ S.card = Fintype.card I + 1 := by
  rw [Matrix.mem_bender_iff, h.sparkNat_eq]
  exact ⟨fun hS ↦ hS.1, fun hS ↦ ⟨hS, isLinearlyDependentSubfamily_of_card_lt (by omega)⟩⟩

/-- For a full-spark matrix `Φ`, `benderFinset Φ = Finset.univ.powersetCard (Fintype.card I + 1)`.
-/
theorem IsFullSpark.benderFinset_eq {Φ : Matrix I J 𝕜} (h : IsFullSpark Φ) :
    benderFinset Φ = Finset.univ.powersetCard (Fintype.card I + 1) := by
  ext S
  simp [h.mem_bender_iff]

/-- For a full-spark matrix `Φ` and any `t ≤ Fintype.card I + 1`, `benderFinset Φ` forms a
`t`-`(card J, card I + 1, (card J - t).choose (card I + 1 - t))`-design. -/
theorem IsFullSpark.isTDesign_benderFinset {Φ : Matrix I J 𝕜} (h : IsFullSpark Φ) {t : ℕ}
    (ht : t ≤ Fintype.card I + 1) :
    (benderFinset Φ).IsTDesign t (Fintype.card J) (Fintype.card I + 1)
      ((Fintype.card J - t).choose (Fintype.card I + 1 - t)) := by
  rw [h.benderFinset_eq]
  exact Finset.isTDesign_powersetCard_univ ht h.card_lt

/-- For a full-spark matrix `Φ` with `1 ≤ Fintype.card I`, `benderFinset Φ` forms a
`(Fintype.card J, Fintype.card I + 1, (Fintype.card J - 2).choose (Fintype.card I - 1))`-BIBD.
-/
theorem IsFullSpark.isBIBD_benderFinset {Φ : Matrix I J 𝕜} (h : IsFullSpark Φ)
    (hI : 1 ≤ Fintype.card I) :
    (benderFinset Φ).IsBIBD (Fintype.card J) (Fintype.card I + 1)
      ((Fintype.card J - 2).choose (Fintype.card I - 1)) := by
  rw [Finset.isBIBD_def]
  have hsub : Fintype.card I + 1 - 2 = Fintype.card I - 1 := by omega
  simpa [hsub] using h.isTDesign_benderFinset (t := 2) (by omega)

end FullSparkBender

section HomogeneousBenderDesign

/-- **Bender block design theorem**: if `G : Subgroup (Equiv.Perm J)` preserves linear dependence of
column subfamilies of `Φ` and acts `k`-homogeneously on `J`
(`MulAction.IsPretransitive G (Set.powersetCard J k)`), with `Fintype.card I < Fintype.card J`
and `k ≤ sparkNat Φ`, then `benderFinset Φ` forms a
`k`-`(card J, sparkNat Φ, #bender * (sparkNat Φ).choose k / (card J).choose k)`-design. -/
theorem isTDesign_benderFinset_of_isPretransitive_powersetCard [DivisionRing 𝕜]
    [Fintype I] [Fintype J] [DecidableEq J] {Φ : Matrix I J 𝕜} {k : ℕ}
    (G : Subgroup (Equiv.Perm J))
    (hcard : Fintype.card I < Fintype.card J) (hk : k ≤ sparkNat Φ)
    (hG : ∀ g ∈ G, ∀ S : Finset J,
      IsLinearlyDependentSubfamily Φ S → IsLinearlyDependentSubfamily Φ (S.image g))
    (hhom : MulAction.IsPretransitive G (Set.powersetCard J k)) :
    (benderFinset Φ).IsTDesign k (Fintype.card J) (sparkNat Φ)
      ((benderFinset Φ).card * (sparkNat Φ).choose k / (Fintype.card J).choose k) := by
  refine Finset.isTDesign_of_mulAction_homogeneous (G := G) rfl
    (benderFinset_nonempty_of_card_lt Φ hcard) hk
    (fun β hβ ↦ (mem_bender_iff.mp (mem_benderFinset_iff.mp hβ)).1)
    (fun g β hβ ↦ ?_) (fun S₁ S₂ hS₁ hS₂ ↦ ?_)
  · obtain ⟨hβcard, hβdep⟩ := mem_bender_iff.mp (mem_benderFinset_iff.mp hβ)
    rw [mem_benderFinset_iff, mem_bender_iff]
    have himg : β.image (g • ·) = β.image g.1 := rfl
    rw [himg, Finset.card_image_of_injective β g.1.injective]
    exact ⟨hβcard, hG g.1 g.2 β hβdep⟩
  · let A₁ : Set.powersetCard J k := ⟨S₁, hS₁⟩
    let A₂ : Set.powersetCard J k := ⟨S₂, hS₂⟩
    obtain ⟨g, hg⟩ := hhom.exists_smul_eq A₁ A₂
    refine ⟨g, ?_⟩
    have hval : ((g • A₁ : Set.powersetCard J k) : Finset J) = S₂ := congrArg Subtype.val hg
    have hcoe : ((g • A₁ : Set.powersetCard J k) : Finset J) = g • S₁ := Set.powersetCard.coe_smul
    rw [hcoe, Finset.smul_finset_def] at hval
    simpa using hval

/-- BIBD specialization (`k = 2`) of
`Matrix.isTDesign_benderFinset_of_isPretransitive_powersetCard`. -/
theorem isBIBD_benderFinset_of_isPretransitive_powersetCard_two [DivisionRing 𝕜]
    [Fintype I] [Fintype J] [DecidableEq J] {Φ : Matrix I J 𝕜}
    (G : Subgroup (Equiv.Perm J))
    (hcard : Fintype.card I < Fintype.card J) (hk : 2 ≤ sparkNat Φ)
    (hG : ∀ g ∈ G, ∀ S : Finset J,
      IsLinearlyDependentSubfamily Φ S → IsLinearlyDependentSubfamily Φ (S.image g))
    (hhom : MulAction.IsPretransitive G (Set.powersetCard J 2)) :
    (benderFinset Φ).IsBIBD (Fintype.card J) (sparkNat Φ)
      ((benderFinset Φ).card * (sparkNat Φ).choose 2 / (Fintype.card J).choose 2) :=
  isTDesign_benderFinset_of_isPretransitive_powersetCard G hcard hk hG hhom

/-- For an equiangular matrix `Φ` with `Fintype.card I < Fintype.card J`, `2 ≤ sparkNat Φ` holds
automatically, so any `2`-homogeneous subgroup preserving linear dependence makes `benderFinset Φ`
a BIBD. -/
theorem IsEquiangular.isBIBD_benderFinset_of_isPretransitive_powersetCard_two [RCLike 𝕜]
    [Fintype I] [Fintype J] [DecidableEq J] {Φ : Matrix I J 𝕜} {b a : ℝ}
    (hΦ : IsEquiangular Φ b a) (G : Subgroup (Equiv.Perm J))
    (hcard : Fintype.card I < Fintype.card J)
    (hG : ∀ g ∈ G, ∀ S : Finset J,
      IsLinearlyDependentSubfamily Φ S → IsLinearlyDependentSubfamily Φ (S.image g))
    (hhom : MulAction.IsPretransitive G (Set.powersetCard J 2)) :
    (benderFinset Φ).IsBIBD (Fintype.card J) (sparkNat Φ)
      ((benderFinset Φ).card * (sparkNat Φ).choose 2 / (Fintype.card J).choose 2) :=
  Matrix.isBIBD_benderFinset_of_isPretransitive_powersetCard_two G hcard
    (hΦ.two_le_sparkNat_of_card_lt hcard) hG hhom

/-- Line symmetries preserve and reflect linear dependence of column subfamilies. -/
theorem isLinearlyDependentSubfamily_image_iff_mem_lineSymmetryGroup [RCLike 𝕜] [Fintype I]
    [DecidableEq I] [Finite J] [DecidableEq J] {Φ : Matrix I J 𝕜} {σ : Equiv.Perm J}
    (hσ : σ ∈ lineSymmetryGroup Φ) (S : Finset J) :
    IsLinearlyDependentSubfamily Φ (S.image σ) ↔ IsLinearlyDependentSubfamily Φ S := by
  have : Fintype J := Fintype.ofFinite J
  obtain ⟨U, hline⟩ := mem_lineSymmetryGroup.mp hσ
  obtain ⟨η, hη, hact⟩ := isLineAutomorphism_iff.mp hline
  have hmat : U.1 * Φ * Matrix.diagonal (star η) = Φ.submatrix (Equiv.refl I) σ := by
    ext i j
    have hcol := congrArg (fun v : EuclideanSpace 𝕜 I ↦ v i)
      (frameCol_unitary_mul_diagonal U Φ (star η) j)
    rw [hact j] at hcol
    have h1 : (starRingEnd 𝕜) (η j) * η j = 1 := by
      rw [RCLike.conj_mul, hη j, RCLike.ofReal_one, one_pow]
    simpa [frameCol_apply, RCLike.star_def, ← mul_assoc, h1] using hcol
  have hne : ∀ j : J, (star η) j ≠ 0 := fun j ↦
    norm_ne_zero_iff.mp (by rw [Pi.star_apply, norm_star, hη j]; exact one_ne_zero)
  rw [← isLinearlyDependentSubfamily_submatrix_equiv_image_iff Φ (Equiv.refl I) σ S,
    ← hmat, isLinearlyDependentSubfamily_unitary_mul_diagonal_iff U Φ hne S]

/-- Every line symmetry preserves and reflects membership in `Matrix.benderFinset Φ`. -/
theorem mem_benderFinset_image_iff_mem_lineSymmetryGroup [RCLike 𝕜] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {Φ : Matrix I J 𝕜} {σ : Equiv.Perm J}
    (hσ : σ ∈ lineSymmetryGroup Φ) (S : Finset J) :
    S.image σ ∈ benderFinset Φ ↔ S ∈ benderFinset Φ := by
  rw [mem_benderFinset_iff, mem_benderFinset_iff, mem_bender_iff, mem_bender_iff,
    Finset.card_image_of_injective S σ.injective,
    isLinearlyDependentSubfamily_image_iff_mem_lineSymmetryGroup hσ S]

/-- If `card I < card J`, `k ≤ sparkNat Φ`, and `lineSymmetryGroup Φ` is `k`-homogeneous, then
`benderFinset Φ` forms a `k`-design. -/
theorem isTDesign_benderFinset_of_lineSymmetryGroup [RCLike 𝕜] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {Φ : Matrix I J 𝕜} {k : ℕ}
    (hcard : Fintype.card I < Fintype.card J) (hk : k ≤ sparkNat Φ)
    (hhom : MulAction.IsPretransitive (lineSymmetryGroup Φ) (Set.powersetCard J k)) :
    (benderFinset Φ).IsTDesign k (Fintype.card J) (sparkNat Φ)
      ((benderFinset Φ).card * (sparkNat Φ).choose k / (Fintype.card J).choose k) :=
  isTDesign_benderFinset_of_isPretransitive_powersetCard (lineSymmetryGroup Φ)
    hcard hk (fun _ hg S hS ↦
      (isLinearlyDependentSubfamily_image_iff_mem_lineSymmetryGroup hg S).mpr hS) hhom

/-- For an ETF `Φ` with `card I < card J` and `2`-homogeneous `lineSymmetryGroup Φ`,
`benderFinset Φ` forms a BIBD. -/
theorem IsETF.isBIBD_benderFinset_of_two_homogeneous_lineSymmetryGroup [RCLike 𝕜] [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (hΦ : IsETF Φ A b a) (hcard : Fintype.card I < Fintype.card J)
    (hhom : MulAction.IsPretransitive (lineSymmetryGroup Φ) (Set.powersetCard J 2)) :
    (benderFinset Φ).IsBIBD (Fintype.card J) (sparkNat Φ)
      ((benderFinset Φ).card * (sparkNat Φ).choose 2 / (Fintype.card J).choose 2) :=
  hΦ.isEquiangular.isBIBD_benderFinset_of_isPretransitive_powersetCard_two
    (lineSymmetryGroup Φ) hcard (fun _ hg S hS ↦
      (isLinearlyDependentSubfamily_image_iff_mem_lineSymmetryGroup hg S).mpr hS) hhom

end HomogeneousBenderDesign

end BenderAndDesigns

/-! ### Positive and negative ETF witnesses -/

section Witnesses

/-- The `3 × 4` real regular tetrahedron ETF matrix with entries `±1`. -/
@[expose]
def tetrahedronETFMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
    | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1

/-- Definitional equation for `Matrix.tetrahedronETFMatrix`. -/
theorem tetrahedronETFMatrix_def :
    tetrahedronETFMatrix = Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
      | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1 := rfl

/-- Entrywise evaluation for `Matrix.tetrahedronETFMatrix`. -/
@[simp, grind =]
theorem tetrahedronETFMatrix_apply (i : Fin 3) (j : Fin 4) :
    tetrahedronETFMatrix i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
      | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `tetrahedronETFMatrix` is a regular `(4, 3, 1)`-simplex ETF over `ℝ`. -/
theorem isRegularSimplexETF_tetrahedronETFMatrix :
    IsRegularSimplexETF tetrahedronETFMatrix 4 3 1 := by
  refine ⟨⟨⟨⟨by norm_num, ?_⟩, ⟨by norm_num, by norm_num, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩,
    by decide⟩, fun j k hjk ↦ ?_⟩
  · ext i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · fin_cases j <;>
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;> norm_num
  · fin_cases j <;> fin_cases k <;>
      simp_all [PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases j <;> fin_cases k <;>
      simp_all [PiLp.inner_apply, Fin.sum_univ_three]

private lemma tightFrame_tetrahedron_cols :
    InnerProductSpace.IsTightFrame ℝ (frameCol tetrahedronETFMatrix) 4 :=
  isTightFrame_frameCol_iff_isTightFrameMatrix.mpr
    isRegularSimplexETF_tetrahedronETFMatrix.isSimplexETF.isETF.isTightFrameMatrix

/-- `Finset.univ` lies in `binder tetrahedronETFMatrix`. -/
theorem univ_mem_binder_tetrahedronETFMatrix :
    (Finset.univ : Finset (Fin 4)) ∈ binder tetrahedronETFMatrix := by
  rw [mem_binder_iff, isSimplexSubfamily_iff_isTightFrame]
  have hrecon (x : EuclideanSpace ℝ (Fin 3)) :
      ∑ j : Fin 4, ⟪frameCol tetrahedronETFMatrix j, x⟫_ℝ • frameCol tetrahedronETFMatrix j =
        (4 : ℝ) • x := by
    refine PiLp.ext fun i ↦ ?_
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      frameCol_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    fin_cases i <;>
      simp [Fin.sum_univ_four, Fin.sum_univ_three] <;> ring
  let V := Submodule.span ℝ (frameCol tetrahedronETFMatrix '' ((Finset.univ : Finset (Fin 4)) :
    Set (Fin 4)))
  have hVtop : V = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : Fin 4,
        ((4 : ℝ)⁻¹ * ⟪frameCol tetrahedronETFMatrix j, x⟫_ℝ) • frameCol tetrahedronETFMatrix j := by
      have h4 := congrArg ((4 : ℝ)⁻¹ • ·) (hrecon x)
      rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, Finset.smul_sum] at h4
      simpa [smul_smul] using h4.symm
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩)
  have hfinrank : Module.finrank ℝ V = 3 := by
    rw [hVtop, finrank_top, (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have htight := InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isTightFrame_iff.mp tightFrame_tetrahedron_cols)
  let e : (Finset.univ : Finset (Fin 4)) ≃ Fin 4 :=
    ⟨Subtype.val, fun j ↦ ⟨j, Finset.mem_univ j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨⟨4, ?_⟩, ⟨3, 1, by norm_num, by norm_num, fun j _ ↦
      isRegularSimplexETF_tetrahedronETFMatrix.isSimplexETF.isETF.isEquiangular.norm_frameCol_sq j,
      fun j _ k _ hjk ↦ isRegularSimplexETF_tetrahedronETFMatrix.isSimplexETF.isETF.isEquiangular
        |>.norm_inner_frameCol_of_ne hjk⟩, by rw [hfinrank]; decide⟩
  rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨by norm_num, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩ <;>
  · obtain ⟨_, hlo, hhi⟩ := htight.2.2 (x : EuclideanSpace ℝ (Fin 3))
    rw [tsum_fintype] at hlo hhi ⊢
    have hsum_eq : ∑ j : (Finset.univ : Finset (Fin 4)),
        ‖⟪(⟨frameCol tetrahedronETFMatrix j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩ : V),
          x⟫_ℝ‖ ^ 2 =
        ∑ j : Fin 4, ‖⟪frameCol tetrahedronETFMatrix j, (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ‖ ^ 2 :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hsum_eq, ← Submodule.norm_coe x]
    exact le_of_eq (by linarith)

/-- The `3 × 6` real icosahedron diagonal ETF matrix built from the golden ratio `(1 + √5) / 2`. -/
@[expose]
noncomputable def icosahedronETFMatrix : Matrix (Fin 3) (Fin 6) ℝ :=
  let φ : ℝ := (1 + √5) / 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => -1 | 0, 4 => φ  | 0, 5 => φ
    | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => φ  | 1, 3 => φ  | 1, 4 => 0  | 1, 5 => 0
    | 2, 0 => φ  | 2, 1 => φ  | 2, 2 => 0  | 2, 3 => 0  | 2, 4 => 1  | 2, 5 => -1

/-- Definitional equation for `Matrix.icosahedronETFMatrix`. -/
theorem icosahedronETFMatrix_def :
    icosahedronETFMatrix =
      let φ : ℝ := (1 + √5) / 2
      Matrix.of fun (i : Fin 3) (j : Fin 6) ↦
        match i, j with
        | 0, 0 => 0  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => -1 | 0, 4 => φ  | 0, 5 => φ
        | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => φ  | 1, 3 => φ  | 1, 4 => 0  | 1, 5 => 0
        | 2, 0 => φ  | 2, 1 => φ  | 2, 2 => 0  | 2, 3 => 0  | 2, 4 => 1  | 2, 5 => -1 := rfl

/-- Entrywise evaluation for `Matrix.icosahedronETFMatrix`. -/
@[simp, grind =]
theorem icosahedronETFMatrix_apply (i : Fin 3) (j : Fin 6) :
    icosahedronETFMatrix i j =
      match i, j with
      | 0, 0 => 0  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => -1 | 0, 4 => (1 + √5) / 2
      | 0, 5 => (1 + √5) / 2
      | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => (1 + √5) / 2 | 1, 3 => (1 + √5) / 2
      | 1, 4 => 0  | 1, 5 => 0
      | 2, 0 => (1 + √5) / 2 | 2, 1 => (1 + √5) / 2 | 2, 2 => 0 | 2, 3 => 0
      | 2, 4 => 1  | 2, 5 => -1 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma golden_sq : ((1 + √5) / 2) ^ 2 = (1 + √5) / 2 + 1 := by
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  linarith [show ((1 + √5) / 2) ^ 2 = (1 + 2 * √5 + √5 ^ 2) / 4 by ring]

private lemma norm_eq_of_sq_eq_sq {x a : ℝ} (ha : 0 ≤ a) (h : x ^ 2 = a ^ 2) : ‖x‖ = a :=
  (sq_eq_sq₀ (norm_nonneg x) ha).mp (by rw [Real.norm_eq_abs, sq_abs, h])

/-- `icosahedronETFMatrix` is an ETF over `ℝ` with parameters `(2 * φ + 4, φ + 2, φ)` where
`φ = (1 + √5) / 2`. -/
theorem isETF_icosahedronETFMatrix :
    let φ : ℝ := (1 + √5) / 2
    IsETF icosahedronETFMatrix (2 * φ + 4) (φ + 2) φ := by
  dsimp only
  have hφ_pos : 0 < (1 + √5) / 2 := by positivity
  have hgs : ((1 + √5) / 2) ^ 2 = (1 + √5) / 2 + 1 := golden_sq
  refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, hφ_pos.le, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
  · ext i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_six] <;> linarith
  · fin_cases j <;>
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;> linarith
  · apply norm_eq_of_sq_eq_sq hφ_pos.le
    fin_cases j <;> fin_cases k <;>
      simp_all [PiLp.inner_apply, Fin.sum_univ_three] <;> nlinarith

/-- Negative binder witness: `binder icosahedronETFMatrix = ∅`. -/
theorem binder_icosahedronETFMatrix_eq_empty :
    binder icosahedronETFMatrix = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro S hS
  have hETF : IsETF icosahedronETFMatrix (2 * ((1 + √5) / 2) + 4) ((1 + √5) / 2 + 2)
      ((1 + √5) / 2) := isETF_icosahedronETFMatrix
  obtain ⟨b₀, a₀, _, _, hnorm, hinner, hScard⟩ :=
    isSimplexSubfamily_card_eq_one_add_div (mem_binder_iff.mp hS)
  obtain ⟨j₁, j₂, hj₁, hj₂, hne⟩ :=
    Finset.one_lt_card_iff.mp (mem_binder_iff.mp hS).two_le_card
  have hb_eq : b₀ = (1 + √5) / 2 + 2 :=
    (hnorm j₁ hj₁).symm.trans (hETF.isEquiangular.norm_frameCol_sq j₁)
  have ha_eq : a₀ = (1 + √5) / 2 :=
    (hinner j₁ hj₁ j₂ hj₂ hne).symm.trans (hETF.isEquiangular.norm_inner_frameCol_of_ne hne)
  rw [hb_eq, ha_eq] at hScard
  have hφ_pos : 0 < (1 + √5) / 2 := by positivity
  have hgs : ((1 + √5) / 2) ^ 2 = (1 + √5) / 2 + 1 := golden_sq
  have hdiv : 1 + ((1 + √5) / 2 + 2) / ((1 + √5) / 2) = 1 + √5 := by
    field_simp [hφ_pos.ne']
    nlinarith
  rw [hdiv] at hScard
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h2_lt : (2 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h_lt3 : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have h3_lt_card : 3 < S.card := by exact_mod_cast (by linarith : (3 : ℝ) < S.card)
  have hcard_lt4 : S.card < 4 := by exact_mod_cast (by linarith : (S.card : ℝ) < 4)
  omega

/-- Existence of a real `3 × 4` matrix with nonempty binder. -/
theorem exists_nontrivial_binder_nonempty :
    ∃ Φ : Matrix (Fin 3) (Fin 4) ℝ, (binder Φ).Nonempty :=
  ⟨tetrahedronETFMatrix, ⟨Finset.univ, univ_mem_binder_tetrahedronETFMatrix⟩⟩

/-- Existence of a real `3 × 6` matrix with empty binder. -/
theorem exists_nontrivial_binder_empty :
    ∃ Φ : Matrix (Fin 3) (Fin 6) ℝ, binder Φ = ∅ :=
  ⟨icosahedronETFMatrix, binder_icosahedronETFMatrix_eq_empty⟩

/-- Existence of a real `3 × 4` matrix with nonempty `benderFinset`. -/
theorem exists_nontrivial_benderFinset_nonempty :
    ∃ Φ : Matrix (Fin 3) (Fin 4) ℝ, (benderFinset Φ).Nonempty :=
  ⟨tetrahedronETFMatrix, benderFinset_nonempty_of_card_lt tetrahedronETFMatrix (by decide)⟩

/-- Existence of a real `2 × 2` matrix with empty `benderFinset`. -/
theorem exists_nontrivial_benderFinset_empty :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ, benderFinset Φ = ∅ := by
  refine ⟨1, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  have hdep := (mem_bender_iff.mp (mem_benderFinset_iff.mp hS)).2
  apply hdep
  have hli1 : LinearIndependent ℝ (frameCol (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun (congrArg WithLp.ofLp hg) i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, frameCol_apply, Matrix.one_apply] at hi
    fin_cases i <;> simpa [Fin.sum_univ_two] using hi
  exact hli1.comp Subtype.val Subtype.coe_injective

end Witnesses

end Matrix
