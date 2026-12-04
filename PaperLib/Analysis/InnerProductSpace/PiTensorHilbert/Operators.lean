module

public import PaperLib.Analysis.InnerProductSpace.PiTensorHilbert.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Tensor Product Operators on `PiTensorHilbert` and `CompletedPiTensorHilbert`

Bounded factorwise tensor product operators `InnerProductSpace.PiTensorHilbert.mapL` and
`InnerProductSpace.CompletedPiTensorHilbert.mapL` induced by families of continuous linear maps
`T : ∀ i, H i →L[𝕜] K i` over any `[RCLike 𝕜]` and `[Fintype ι]`:

1. Uncompleted operator `InnerProductSpace.PiTensorHilbert.mapL` constructed by reducing
   factorwise maps to
   endomorphisms on `WithLp 2 (H i × K i)` and proving the operator-norm bound via
   `Finset.induction_on`, `InnerProductSpace.PiTensorHilbert.singleSlotInsertIsometry`, and
   `ContinuousLinearMap.norm_rTensor_le`, together with
   `InnerProductSpace.PiTensorHilbert.mapIsometry` for
   factorwise linear isometries.
2. Completed operator `InnerProductSpace.CompletedPiTensorHilbert.mapL T := (PiTensorHilbert.mapL
   T).completion`.
3. Full operator API for both uncompleted and completed spaces: `mapL_def`, `mapL_tprod`,
   `norm_mapL_le`, the unconditional exact norm equality `norm_mapL : ‖mapL T‖ = ∏ i, ‖T i‖`,
   functoriality (`mapL_id`, `mapL_comp`), multilinear coordinate laws (`mapL_zero_at`,
   `mapL_add_at`, `mapL_smul_at`), Hilbert adjoint `adjoint_mapL`, compatibility with
   `reindexIsometry` (`mapL_comp_reindexIsometry`, `mapL_reindexIsometry_apply`), telescoping
   difference bounds (`norm_mapL_sub_mapL_le`, `norm_mapL_sub_mapL_le_of_norm_le_one`), and
   orthogonal-projection preservation (`isIdempotentElem_mapL`, `isSelfAdjoint_mapL`).
4. Concrete non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)`.

## Main declarations

* `InnerProductSpace.PiTensorHilbert.mapIsometry`, `InnerProductSpace.PiTensorHilbert.mapL`,
  `InnerProductSpace.PiTensorHilbert.mapL_def`,
  `InnerProductSpace.PiTensorHilbert.mapL_tprod`,
  `InnerProductSpace.PiTensorHilbert.norm_mapL_le`, `InnerProductSpace.PiTensorHilbert.norm_mapL`,
  `InnerProductSpace.PiTensorHilbert.mapL_id`, `InnerProductSpace.PiTensorHilbert.mapL_comp`,
  `InnerProductSpace.PiTensorHilbert.mapL_zero_at`,
  `InnerProductSpace.PiTensorHilbert.mapL_add_at`, `InnerProductSpace.PiTensorHilbert.mapL_smul_at`,
  `InnerProductSpace.PiTensorHilbert.mapL_comp_reindexIsometry`,
  `InnerProductSpace.PiTensorHilbert.mapL_reindexIsometry_apply`,
  `InnerProductSpace.PiTensorHilbert.norm_mapL_sub_mapL_le`,
  `InnerProductSpace.PiTensorHilbert.isIdempotentElem_mapL`.
* `InnerProductSpace.CompletedPiTensorHilbert.mapIsometry`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL_def`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL_tprod`,
  `InnerProductSpace.CompletedPiTensorHilbert.norm_mapL_le`,
  `InnerProductSpace.CompletedPiTensorHilbert.norm_mapL`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL_id`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL_comp`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL_zero_at`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL_add_at`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL_smul_at`,
  `InnerProductSpace.CompletedPiTensorHilbert.adjoint_mapL`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL_comp_reindexIsometry`,
  `InnerProductSpace.CompletedPiTensorHilbert.mapL_reindexIsometry_apply`,
  `InnerProductSpace.CompletedPiTensorHilbert.norm_mapL_sub_mapL_le`,
  `InnerProductSpace.CompletedPiTensorHilbert.isIdempotentElem_mapL`,
  `InnerProductSpace.CompletedPiTensorHilbert.isSelfAdjoint_mapL`,
  `InnerProductSpace.CompletedPiTensorHilbert.exists_nontrivial_mapL_euclideanFinTwo`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProduct InnerProductSpace TensorProduct Topology

namespace InnerProductSpace

private lemma prod_opNorm_le_of_map_tprod {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {H K : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace 𝕜 (H i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace 𝕜 (K i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {tprodFun : (∀ i, H i) → E} (htprod : ∀ x, ‖tprodFun x‖ ≤ ∏ i, ‖x i‖)
    {K' : Type*} [NormedAddCommGroup K'] [NormedSpace 𝕜 K']
    {F : E →L[𝕜] K'} {T : ∀ i, H i →L[𝕜] K i}
    (hF : ∀ x : ∀ i, H i, ‖F (tprodFun x)‖ = ∏ i, ‖T i (x i)‖) :
    ∏ i, ‖T i‖ ≤ ‖F‖ := by
  by_cases hzero : ∃ i₀, ‖T i₀‖ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀]
    exact norm_nonneg F
  · push Not at hzero
    have hpos : ∀ i, 0 < ‖T i‖ := fun i ↦ lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hzero i))
    have hθ_bound : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        θ ^ Fintype.card ι * (∏ i, ‖T i‖) ≤ ‖F‖ := by
      rintro θ ⟨hθ0, hθ1⟩
      have hex : ∀ i, ∃ v : H i, ‖v‖ < 1 ∧ θ * ‖T i‖ < ‖T i v‖ := fun i ↦
        (T i).exists_lt_apply_of_lt_opNorm (mul_lt_of_lt_one_left (hpos i) hθ1)
      choose v hv_norm hv_val using hex
      calc
        θ ^ Fintype.card ι * (∏ i, ‖T i‖)
            = ∏ i : ι, (θ * ‖T i‖) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        _ ≤ ∏ i : ι, ‖T i (v i)‖ := Finset.prod_le_prod₀
                (fun i _ ↦ mul_nonneg hθ0.le (norm_nonneg _))
                (fun i _ ↦ (hv_val i).le)
        _ = ‖F (tprodFun v)‖ := (hF v).symm
        _ ≤ ‖F‖ * ‖tprodFun v‖ := F.le_opNorm _
        _ ≤ ‖F‖ * ∏ i, ‖v i‖ := mul_le_mul_of_nonneg_left (htprod v) (norm_nonneg _)
        _ ≤ ‖F‖ * 1 := mul_le_mul_of_nonneg_left
                (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (hv_norm i).le)
                (norm_nonneg _)
        _ = ‖F‖ := mul_one _
    have hcont : Continuous (fun θ : ℝ ↦ θ ^ Fintype.card ι * ∏ i, ‖T i‖) := by fun_prop
    have hlim : Filter.Tendsto (fun θ : ℝ ↦ θ ^ Fintype.card ι * ∏ i, ‖T i‖)
        (𝓝[<] (1 : ℝ)) (𝓝 (1 ^ Fintype.card ι * ∏ i, ‖T i‖)) :=
      hcont.continuousWithinAt
    have hev : ∀ᶠ θ in 𝓝[<] (1 : ℝ), θ ^ Fintype.card ι * (∏ i, ‖T i‖) ≤ ‖F‖ :=
      Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) hθ_bound
    simpa only [one_pow, one_mul] using le_of_tendsto hlim hev

/-! ### 1. Factorwise Operators on `PiTensorHilbert` -/

namespace PiTensorHilbert

section MapLinear

variable {𝕜 ι : Type*} [RCLike 𝕜]
  {H K L : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
  [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace 𝕜 (L i)]

/-- Algebraic `𝕜`-linear map on `PiTensorHilbert` induced by a family of continuous linear maps
`T : ∀ i, H i →L[𝕜] K i`. -/
def mapLM (T : ∀ i, H i →L[𝕜] K i) : PiTensorHilbert 𝕜 H →ₗ[𝕜] PiTensorHilbert 𝕜 K :=
  (equiv 𝕜 K).symm.toLinearMap.comp
    ((PiTensorProduct.map fun i ↦ (T i).toLinearMap).comp (equiv 𝕜 H).toLinearMap)

@[simp]
theorem mapLM_tprod (T : ∀ i, H i →L[𝕜] K i) (x : ∀ i, H i) :
    mapLM T (tprod 𝕜 x) = tprod 𝕜 (fun i ↦ T i (x i)) := by
  simp [mapLM]

variable [Fintype ι]

/-- Linear isometry `PiTensorHilbert 𝕜 H →ₗᵢ[𝕜] PiTensorHilbert 𝕜 K` induced by a family of
linear isometries `u : ∀ i, H i →ₗᵢ[𝕜] K i`. -/
def mapIsometry (u : ∀ i, H i →ₗᵢ[𝕜] K i) :
    PiTensorHilbert 𝕜 H →ₗᵢ[𝕜] PiTensorHilbert 𝕜 K where
  toLinearMap := mapLM (fun i ↦ (u i).toContinuousLinearMap)
  norm_map' z := by
    have hinner : ∀ a b : PiTensorHilbert 𝕜 H,
        ⟪mapLM (fun i ↦ (u i).toContinuousLinearMap) a,
          mapLM (fun i ↦ (u i).toContinuousLinearMap) b⟫_𝕜 = ⟪a, b⟫_𝕜 := by
      intro a b
      induction a using PiTensorHilbert.induction_on with
      | smul_tprod r x =>
        induction b using PiTensorHilbert.induction_on with
        | smul_tprod s y =>
          simp only [map_smul, mapLM_tprod, LinearIsometry.coe_toContinuousLinearMap,
            inner_smul_left, inner_smul_right, inner_tprod_tprod, LinearIsometry.inner_map_map]
        | add b₁ b₂ hb₁ hb₂ => simp only [map_add, inner_add_right, hb₁, hb₂]
      | add a₁ a₂ ha₁ ha₂ => simp only [map_add, inner_add_left, ha₁, ha₂]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      exact congrArg RCLike.re (hinner z z)

@[simp]
theorem mapIsometry_tprod (u : ∀ i, H i →ₗᵢ[𝕜] K i) (x : ∀ i, H i) :
    mapIsometry u (tprod 𝕜 x) = tprod 𝕜 (fun i ↦ u i (x i)) := by
  simp [mapIsometry]

private lemma exists_clm_part_endo [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
    (S : ∀ i, E i →L[𝕜] E i) (s : Finset ι) :
    ∃ F : PiTensorHilbert 𝕜 E →L[𝕜] PiTensorHilbert 𝕜 E,
      (∀ x : ∀ i, E i, F (tprod 𝕜 x) = tprod 𝕜 fun i ↦ if i ∈ s then S i (x i) else x i) ∧
      ‖F‖ ≤ ∏ i ∈ s, ‖S i‖ := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ContinuousLinearMap.id 𝕜 _, fun x ↦ by simp, by simp [ContinuousLinearMap.norm_id_le]⟩
  | @insert j s hjs ih =>
    rcases ih with ⟨F₀, hF₀_tprod, hF₀_norm⟩
    let iso := singleSlotInsertIsometry (𝕜 := 𝕜) (H := E) j
    let singleSlot : PiTensorHilbert 𝕜 E →L[𝕜] PiTensorHilbert 𝕜 E :=
      iso.toLinearIsometry.toContinuousLinearMap ∘L
        ((S j).rTensor (PiTensorHilbert 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ E i))) ∘L
        iso.symm.toLinearIsometry.toContinuousLinearMap
    refine ⟨singleSlot ∘L F₀, fun x ↦ ?_, ?_⟩
    · simp only [ContinuousLinearMap.comp_apply, hF₀_tprod]
      dsimp only [singleSlot, iso]
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, singleSlotInsertIsometry_symm_tprod,
        ContinuousLinearMap.rTensor_tmul]
      let f : ∀ i, E i := fun i ↦ if i ∈ s then S i (x i) else x i
      refine (singleSlotInsertIsometry_tmul_tprod_restriction j (S j (f j)) f).trans ?_
      refine congrArg (tprod 𝕜) (funext fun i ↦ ?_)
      rcases eq_or_ne i j with rfl | hij
      · simp [f, hjs]
      · simp [f, hij]
    · have hsingle_norm : ‖singleSlot‖ ≤ ‖S j‖ := by
        dsimp only [singleSlot]
        have hle1 : ‖iso.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
          LinearIsometry.norm_toContinuousLinearMap_le _
        have hle2 : ‖iso.symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
          LinearIsometry.norm_toContinuousLinearMap_le _
        have hrt : ‖(S j).rTensor (PiTensorHilbert 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ E i))‖ ≤ ‖S j‖ :=
          ContinuousLinearMap.norm_rTensor_le _ _
        calc
          ‖(iso.toLinearIsometry.toContinuousLinearMap ∘L
              (S j).rTensor (PiTensorHilbert 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ E i))) ∘L
              iso.symm.toLinearIsometry.toContinuousLinearMap‖
              ≤ ‖iso.toLinearIsometry.toContinuousLinearMap ∘L
                  (S j).rTensor (PiTensorHilbert 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ E i))‖ *
                ‖iso.symm.toLinearIsometry.toContinuousLinearMap‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖iso.toLinearIsometry.toContinuousLinearMap‖ *
                ‖(S j).rTensor (PiTensorHilbert 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ E i))‖) *
                ‖iso.symm.toLinearIsometry.toContinuousLinearMap‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ (1 * ‖S j‖) * 1 :=
                mul_le_mul (mul_le_mul hle1 hrt (norm_nonneg _) zero_le_one) hle2
                  (norm_nonneg _) (by positivity)
          _ = ‖S j‖ := by rw [one_mul, mul_one]
      rw [Finset.prod_insert hjs]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hsingle_norm hF₀_norm (norm_nonneg _) (norm_nonneg _))

private def prodInl (A B : Type*) [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] :
    A →ₗᵢ[𝕜] WithLp 2 (A × B) where
  toFun a := WithLp.toLp 2 (a, (0 : B))
  map_add' _ _ := by apply WithLp.ofLp_injective; simp
  map_smul' _ _ := by apply WithLp.ofLp_injective; simp
  norm_map' a := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp

private def prodInr (A B : Type*) [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] :
    B →ₗᵢ[𝕜] WithLp 2 (A × B) where
  toFun b := WithLp.toLp 2 ((0 : A), b)
  map_add' _ _ := by apply WithLp.ofLp_injective; simp
  map_smul' _ _ := by apply WithLp.ofLp_injective; simp
  norm_map' b := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp

private lemma norm_fstL_le (A B : Type*) [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] :
    ‖WithLp.fstL 2 𝕜 A B‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Pointwise operator-norm bound for `InnerProductSpace.PiTensorHilbert.mapLM`. -/
theorem norm_mapLM_le (T : ∀ i, H i →L[𝕜] K i) (z : PiTensorHilbert 𝕜 H) :
    ‖mapLM T z‖ ≤ (∏ i, ‖T i‖) * ‖z‖ := by
  classical
  let E := fun i ↦ WithLp 2 (H i × K i)
  let inl : ∀ i, H i →ₗᵢ[𝕜] E i := fun i ↦ prodInl (H i) (K i)
  let inr : ∀ i, K i →ₗᵢ[𝕜] E i := fun i ↦ prodInr (H i) (K i)
  let S : ∀ i, E i →L[𝕜] E i := fun i ↦
    (inr i).toContinuousLinearMap ∘L T i ∘L WithLp.fstL 2 𝕜 (H i) (K i)
  obtain ⟨F, hF_tprod, hF_norm⟩ := exists_clm_part_endo S Finset.univ
  have hS_norm : ∀ i, ‖S i‖ ≤ ‖T i‖ := fun i ↦ by
    dsimp only [S]
    calc
      ‖((inr i).toContinuousLinearMap ∘L T i) ∘L WithLp.fstL 2 𝕜 (H i) (K i)‖
          ≤ ‖(inr i).toContinuousLinearMap ∘L T i‖ * ‖WithLp.fstL 2 𝕜 (H i) (K i)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖(inr i).toContinuousLinearMap‖ * ‖T i‖) * ‖WithLp.fstL 2 𝕜 (H i) (K i)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖T i‖) * 1 := by
            gcongr
            · exact LinearIsometry.norm_toContinuousLinearMap_le _
            · exact norm_fstL_le (H i) (K i)
      _ = ‖T i‖ := by rw [one_mul, mul_one]
  have hcomp :
      (mapIsometry inr).toLinearMap.comp (mapLM T) =
        F.toLinearMap.comp (mapIsometry inl).toLinearMap := by
    apply hom_ext
    intro x
    simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, mapLM_tprod,
      mapIsometry_tprod, ContinuousLinearMap.coe_coe, hF_tprod, Finset.mem_univ, ↓reduceIte]
    refine congrArg (tprod 𝕜) (funext fun i ↦ ?_)
    rfl
  have hnorm_eq : mapIsometry inr (mapLM T z) = F (mapIsometry inl z) :=
    LinearMap.congr_fun hcomp z
  calc
    ‖mapLM T z‖ = ‖mapIsometry inr (mapLM T z)‖ := ((mapIsometry inr).norm_map _).symm
    _ = ‖F (mapIsometry inl z)‖ := by rw [hnorm_eq]
    _ ≤ ‖F‖ * ‖mapIsometry inl z‖ := F.le_opNorm _
    _ = ‖F‖ * ‖z‖ := by rw [(mapIsometry inl).norm_map]
    _ ≤ (∏ i, ‖S i‖) * ‖z‖ := mul_le_mul_of_nonneg_right hF_norm (norm_nonneg _)
    _ ≤ (∏ i, ‖T i‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hS_norm i) (norm_nonneg _)

/-- Bounded `𝕜`-linear tensor-product operator `PiTensorHilbert 𝕜 H →L[𝕜] PiTensorHilbert 𝕜 K`
induced by a family of continuous linear operators `T : ∀ i, H i →L[𝕜] K i`. -/
def mapL (T : ∀ i, H i →L[𝕜] K i) : PiTensorHilbert 𝕜 H →L[𝕜] PiTensorHilbert 𝕜 K :=
  (mapLM T).mkContinuous (∏ i, ‖T i‖) (norm_mapLM_le T)

/-- Unfolding identity for `InnerProductSpace.PiTensorHilbert.mapL`. -/
theorem mapL_def (T : ∀ i, H i →L[𝕜] K i) :
    mapL T = (mapLM T).mkContinuous (∏ i, ‖T i‖) (norm_mapLM_le T) :=
  rfl

@[simp]
theorem toLinearMap_mapL (T : ∀ i, H i →L[𝕜] K i) :
    (mapL T).toLinearMap = mapLM T :=
  rfl

/-- Evaluation of `InnerProductSpace.PiTensorHilbert.mapL` on a pure tensor. -/
@[simp, grind =]
theorem mapL_tprod (T : ∀ i, H i →L[𝕜] K i) (x : ∀ i, H i) :
    mapL T (tprod 𝕜 x) = tprod 𝕜 (fun i ↦ T i (x i)) :=
  mapLM_tprod T x

/-- Operator-norm upper bound for `InnerProductSpace.PiTensorHilbert.mapL`. -/
theorem norm_mapL_le (T : ∀ i, H i →L[𝕜] K i) : ‖mapL T‖ ≤ ∏ i, ‖T i‖ :=
  LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _

/-- Exact operator norm of `InnerProductSpace.PiTensorHilbert.mapL` (unconditional equality). -/
theorem norm_mapL (T : ∀ i, H i →L[𝕜] K i) : ‖mapL T‖ = ∏ i, ‖T i‖ :=
  le_antisymm (norm_mapL_le T)
    (prod_opNorm_le_of_map_tprod (fun x ↦ (norm_tprod x).le) fun x ↦ by simp)

/-- Extensionality for continuous linear maps out of `PiTensorHilbert 𝕜 H` on pure tensors. -/
private theorem clm_ext_tprod {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] {A B : PiTensorHilbert 𝕜 H →L[𝕜] E}
    (h : ∀ x : ∀ i, H i, A (tprod 𝕜 x) = B (tprod 𝕜 x)) : A = B := by
  apply ContinuousLinearMap.coe_inj.mp
  exact DFunLike.coe_injective (congrArg DFunLike.coe (hom_ext h))

@[simp]
theorem mapL_id :
    mapL (fun i ↦ ContinuousLinearMap.id 𝕜 (H i)) = ContinuousLinearMap.id 𝕜 _ :=
  clm_ext_tprod fun x ↦ by simp

theorem mapL_comp (S : ∀ i, K i →L[𝕜] L i) (T : ∀ i, H i →L[𝕜] K i) :
    mapL (fun i ↦ S i ∘L T i) = mapL S ∘L mapL T :=
  clm_ext_tprod fun x ↦ by simp

/-- If any factor map vanishes, then `InnerProductSpace.PiTensorHilbert.mapL` vanishes. -/
theorem mapL_zero_at (T : ∀ i, H i →L[𝕜] K i) (j : ι) (hT : T j = 0) : mapL T = 0 :=
  clm_ext_tprod fun x ↦ by
    rw [mapL_tprod, zero_apply]
    exact tprod_coord_zero _ j (by simp [hT])

/-- Updating a single coordinate of `T` with `0` yields the zero tensor operator. -/
@[simp]
theorem mapL_update_zero [DecidableEq ι] (T : ∀ i, H i →L[𝕜] K i) (j : ι) :
    mapL (Function.update T j 0) = 0 :=
  mapL_zero_at _ j (Function.update_self j 0 T)

/-- Additivity of `InnerProductSpace.PiTensorHilbert.mapL` in a single coordinate. -/
theorem mapL_add_at [DecidableEq ι] (T : ∀ i, H i →L[𝕜] K i) (j : ι) (A B : H j →L[𝕜] K j) :
    mapL (Function.update T j (A + B)) =
      mapL (Function.update T j A) + mapL (Function.update T j B) :=
  clm_ext_tprod fun x ↦ by
    simp only [mapL_tprod, add_apply]
    have hfun : (fun i ↦ Function.update T j (A + B) i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (A (x j) + B (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    have hA : (fun i ↦ Function.update T j A i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (A (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    have hB : (fun i ↦ Function.update T j B i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (B (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    rw [hfun, hA, hB, tprod_update_add]

/-- Scalar homogeneity of `InnerProductSpace.PiTensorHilbert.mapL` in a single coordinate. -/
theorem mapL_smul_at [DecidableEq ι] (T : ∀ i, H i →L[𝕜] K i) (j : ι) (c : 𝕜)
    (A : H j →L[𝕜] K j) :
    mapL (Function.update T j (c • A)) = c • mapL (Function.update T j A) :=
  clm_ext_tprod fun x ↦ by
    simp only [mapL_tprod, smul_apply]
    have hfun : (fun i ↦ Function.update T j (c • A) i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (c • A (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    have hA : (fun i ↦ Function.update T j A i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (A (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    rw [hfun, hA, tprod_update_smul]

/-- Naturality of `InnerProductSpace.PiTensorHilbert.mapL` with respect to
`InnerProductSpace.PiTensorHilbert.reindexIsometry`. -/
theorem mapL_comp_reindexIsometry {ι₂ : Type*} [Fintype ι₂]
    (T : ∀ i, H i →L[𝕜] K i) (e : ι ≃ ι₂) :
    mapL (fun i ↦ T (e.symm i)) ∘L
      (reindexIsometry (𝕜 := 𝕜) (H := H) e).toContinuousLinearEquiv.toContinuousLinearMap =
      (reindexIsometry (𝕜 := 𝕜) (H := K) e).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        mapL T :=
  clm_ext_tprod fun x ↦ by simp

/-- Pointwise naturality of `InnerProductSpace.PiTensorHilbert.mapL` with respect to
`InnerProductSpace.PiTensorHilbert.reindexIsometry`. -/
theorem mapL_reindexIsometry_apply {ι₂ : Type*} [Fintype ι₂]
    (T : ∀ i, H i →L[𝕜] K i) (e : ι ≃ ι₂) (x : PiTensorHilbert 𝕜 H) :
    mapL (fun i ↦ T (e.symm i)) (reindexIsometry e x) = reindexIsometry e (mapL T x) :=
  DFunLike.congr_fun (mapL_comp_reindexIsometry T e) x

/-- Telescoping operator-norm difference bound for `InnerProductSpace.PiTensorHilbert.mapL`. -/
theorem norm_mapL_sub_mapL_le [DecidableEq ι] (S T : ∀ i, H i →L[𝕜] K i) :
    ‖mapL S - mapL T‖ ≤
      ∑ i, ‖S i - T i‖ * ∏ j ∈ Finset.univ.erase i, max ‖S j‖ ‖T j‖ := by
  let mix : Finset ι → ∀ i, H i →L[𝕜] K i := fun s i ↦ if i ∈ s then S i else T i
  have hpart : ∀ s : Finset ι, ‖mapL (mix s) - mapL T‖ ≤
      ∑ i ∈ s, ‖S i - T i‖ * ∏ j ∈ Finset.univ.erase i, max ‖S j‖ ‖T j‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hmix : mix ∅ = T := by ext i v; simp [mix]
      simp [hmix]
    | @insert j s hjs ih =>
      have hupdS : mix (insert j s) = Function.update (mix s) j (S j) := by
        ext i v
        by_cases hij : i = j
        · subst hij; simp [mix]
        · simp [mix, hij]
      have hupdT : mix s = Function.update (mix s) j (T j) := by
        ext i v
        by_cases hij : i = j
        · subst hij; simp [mix, hjs]
        · simp [hij]
      have hdiff : mapL (mix (insert j s)) - mapL (mix s) =
          mapL (Function.update (mix s) j (S j - T j)) := by
        have hS : S j = (S j - T j) + T j := (sub_add_cancel (S j) (T j)).symm
        rw [hupdS]
        nth_rw 1 [hS]
        rw [mapL_add_at, ← hupdT, add_sub_cancel_right]
      have hstep : ‖mapL (mix (insert j s)) - mapL (mix s)‖ ≤
          ‖S j - T j‖ * ∏ k ∈ Finset.univ.erase j, max ‖S k‖ ‖T k‖ := by
        rw [hdiff]
        refine (norm_mapL_le _).trans ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun i hi ↦ ?_) (norm_nonneg _)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        dsimp only [mix]
        split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      calc
        ‖mapL (mix (insert j s)) - mapL T‖
            = ‖(mapL (mix (insert j s)) - mapL (mix s)) + (mapL (mix s) - mapL T)‖ := by
                rw [sub_add_sub_cancel]
        _ ≤ ‖mapL (mix (insert j s)) - mapL (mix s)‖ + ‖mapL (mix s) - mapL T‖ := norm_add_le _ _
        _ ≤ ‖S j - T j‖ * (∏ k ∈ Finset.univ.erase j, max ‖S k‖ ‖T k‖) +
              ∑ i ∈ s, ‖S i - T i‖ * ∏ k ∈ Finset.univ.erase i, max ‖S k‖ ‖T k‖ :=
            add_le_add hstep ih
        _ = ∑ i ∈ insert j s, ‖S i - T i‖ * ∏ k ∈ Finset.univ.erase i, max ‖S k‖ ‖T k‖ := by
            rw [Finset.sum_insert hjs]
  have huniv : mix Finset.univ = S := by ext i v; simp [mix]
  simpa [huniv] using hpart Finset.univ

/-- Telescoping operator-norm difference bound for factorwise contractions. -/
theorem norm_mapL_sub_mapL_le_of_norm_le_one {S T : ∀ i, H i →L[𝕜] K i}
    (hS : ∀ i, ‖S i‖ ≤ 1) (hT : ∀ i, ‖T i‖ ≤ 1) :
    ‖mapL S - mapL T‖ ≤ ∑ i, ‖S i - T i‖ := by
  classical
  refine (norm_mapL_sub_mapL_le S T).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ ↦ le_trans (norm_nonneg _) (le_max_left _ _))
    fun j _ ↦ max_le (hS j) (hT j)

/-- Tensor products of idempotent operators are idempotent on `PiTensorHilbert 𝕜 H`. -/
theorem isIdempotentElem_mapL {P : ∀ i, H i →L[𝕜] H i} (hP : ∀ i, IsIdempotentElem (P i)) :
    IsIdempotentElem (mapL P) := by
  rw [IsIdempotentElem, ContinuousLinearMap.mul_def, ← mapL_comp]
  congr 1
  ext i x
  exact DFunLike.congr_fun (hP i) x

/-- Tensor products of symmetric operators are symmetric on `PiTensorHilbert 𝕜 H`. -/
theorem isSymmetric_mapL {T : ∀ i, H i →L[𝕜] H i}
    (hT : ∀ i, (T i).toLinearMap.IsSymmetric) :
    (mapL T).toLinearMap.IsSymmetric := by
  intro x y
  induction x using PiTensorHilbert.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorHilbert.induction_on with
    | smul_tprod s b =>
      simp only [ContinuousLinearMap.coe_coe, map_smul, mapL_tprod, inner_smul_left,
        inner_smul_right, inner_tprod_tprod]
      congr 2
      exact Finset.prod_congr rfl fun i _ ↦ hT i (a i) (b i)
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, inner_add_right, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, inner_add_left, hx₁, hx₂]

end MapLinear

end PiTensorHilbert

/-! ### 2. Factorwise Operators on `CompletedPiTensorHilbert` -/

namespace CompletedPiTensorHilbert

section MapLinear

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
  {H K L : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
  [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace 𝕜 (L i)]

/-- Linear isometry `CompletedPiTensorHilbert 𝕜 H →ₗᵢ[𝕜] CompletedPiTensorHilbert 𝕜 K` induced
by a family of linear isometries `u : ∀ i, H i →ₗᵢ[𝕜] K i`. -/
def mapIsometry (u : ∀ i, H i →ₗᵢ[𝕜] K i) :
    CompletedPiTensorHilbert 𝕜 H →ₗᵢ[𝕜] CompletedPiTensorHilbert 𝕜 K :=
  (PiTensorHilbert.mapIsometry u).completion

@[simp]
theorem mapIsometry_tprod (u : ∀ i, H i →ₗᵢ[𝕜] K i) (x : ∀ i, H i) :
    mapIsometry u (tprod 𝕜 x) = tprod 𝕜 (fun i ↦ u i (x i)) := by
  rw [tprod_def, tprod_def]
  change (PiTensorHilbert.mapIsometry u).completion
    ((PiTensorHilbert.tprod 𝕜 x : PiTensorHilbert 𝕜 H) : CompletedPiTensorHilbert 𝕜 H) = _
  rw [LinearIsometry.completion_apply_coe, PiTensorHilbert.mapIsometry_tprod]

/-- Bounded `𝕜`-linear tensor-product operator
`CompletedPiTensorHilbert 𝕜 H →L[𝕜] CompletedPiTensorHilbert 𝕜 K` obtained by completing
`InnerProductSpace.PiTensorHilbert.mapL T`. -/
def mapL (T : ∀ i, H i →L[𝕜] K i) :
    CompletedPiTensorHilbert 𝕜 H →L[𝕜] CompletedPiTensorHilbert 𝕜 K :=
  (PiTensorHilbert.mapL T).completion

/-- Unfolding identity for `InnerProductSpace.CompletedPiTensorHilbert.mapL`. -/
theorem mapL_def (T : ∀ i, H i →L[𝕜] K i) :
    mapL T = (PiTensorHilbert.mapL T).completion :=
  rfl

/-- Evaluation of `InnerProductSpace.CompletedPiTensorHilbert.mapL` on a pure tensor. -/
@[simp, grind =]
theorem mapL_tprod (T : ∀ i, H i →L[𝕜] K i) (x : ∀ i, H i) :
    mapL T (tprod 𝕜 x) = tprod 𝕜 (fun i ↦ T i (x i)) := by
  rw [mapL_def, tprod_def, tprod_def, ContinuousLinearMap.completion_apply_coe,
    PiTensorHilbert.mapL_tprod]

private lemma opNorm_completion_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →L[𝕜] F) :
    ‖f.completion‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun z ↦ ?_
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact f.le_opNorm x

/-- Operator-norm upper bound for `InnerProductSpace.CompletedPiTensorHilbert.mapL`. -/
theorem norm_mapL_le (T : ∀ i, H i →L[𝕜] K i) : ‖mapL T‖ ≤ ∏ i, ‖T i‖ :=
  (opNorm_completion_le (PiTensorHilbert.mapL T)).trans (PiTensorHilbert.norm_mapL_le T)

/-- Exact operator norm of `InnerProductSpace.CompletedPiTensorHilbert.mapL` (unconditional
equality). -/
theorem norm_mapL (T : ∀ i, H i →L[𝕜] K i) : ‖mapL T‖ = ∏ i, ‖T i‖ :=
  le_antisymm (norm_mapL_le T)
    (prod_opNorm_le_of_map_tprod (fun x ↦ (norm_tprod x).le) fun x ↦ by simp)

@[simp]
theorem mapL_id :
    mapL (fun i ↦ ContinuousLinearMap.id 𝕜 (H i)) = ContinuousLinearMap.id 𝕜 _ :=
  hom_ext fun x ↦ by simp

theorem mapL_comp (S : ∀ i, K i →L[𝕜] L i) (T : ∀ i, H i →L[𝕜] K i) :
    mapL (fun i ↦ S i ∘L T i) = mapL S ∘L mapL T :=
  hom_ext fun x ↦ by simp

/-- If any factor map vanishes, then `InnerProductSpace.CompletedPiTensorHilbert.mapL` vanishes. -/
theorem mapL_zero_at (T : ∀ i, H i →L[𝕜] K i) (j : ι) (hT : T j = 0) : mapL T = 0 :=
  hom_ext fun x ↦ by
    rw [mapL_tprod, zero_apply]
    exact tprod_coord_zero _ j (by simp [hT])

/-- Updating a single coordinate of `T` with `0` yields the zero tensor operator. -/
@[simp]
theorem mapL_update_zero [DecidableEq ι] (T : ∀ i, H i →L[𝕜] K i) (j : ι) :
    mapL (Function.update T j 0) = 0 :=
  mapL_zero_at _ j (Function.update_self j 0 T)

/-- Additivity of `InnerProductSpace.CompletedPiTensorHilbert.mapL` in a single coordinate. -/
theorem mapL_add_at [DecidableEq ι] (T : ∀ i, H i →L[𝕜] K i) (j : ι) (A B : H j →L[𝕜] K j) :
    mapL (Function.update T j (A + B)) =
      mapL (Function.update T j A) + mapL (Function.update T j B) :=
  hom_ext fun x ↦ by
    simp only [mapL_tprod, add_apply]
    have hfun : (fun i ↦ Function.update T j (A + B) i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (A (x j) + B (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    have hA : (fun i ↦ Function.update T j A i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (A (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    have hB : (fun i ↦ Function.update T j B i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (B (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    rw [hfun, hA, hB, tprod_update_add]

/-- Scalar homogeneity of `InnerProductSpace.CompletedPiTensorHilbert.mapL` in a single
coordinate. -/
theorem mapL_smul_at [DecidableEq ι] (T : ∀ i, H i →L[𝕜] K i) (j : ι) (c : 𝕜)
    (A : H j →L[𝕜] K j) :
    mapL (Function.update T j (c • A)) = c • mapL (Function.update T j A) :=
  hom_ext fun x ↦ by
    simp only [mapL_tprod, smul_apply]
    have hfun : (fun i ↦ Function.update T j (c • A) i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (c • A (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    have hA : (fun i ↦ Function.update T j A i (x i)) =
        Function.update (fun i ↦ T i (x i)) j (A (x j)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
    rw [hfun, hA, tprod_update_smul]

/-- Hilbert adjoint of `InnerProductSpace.CompletedPiTensorHilbert.mapL` equals `mapL` of the
coordinate adjoints. -/
@[simp]
theorem adjoint_mapL [∀ i, CompleteSpace (H i)] [∀ i, CompleteSpace (K i)]
    (T : ∀ i, H i →L[𝕜] K i) :
    (mapL T)† = mapL (fun i ↦ (T i)†) := by
  refine hom_ext fun y ↦ ext_inner_tprod_left fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [mapL_tprod, inner_tprod_tprod]
  exact Finset.prod_congr rfl fun i _ ↦
    (ContinuousLinearMap.adjoint_inner_right (T i) (x i) (y i)).symm

/-- Naturality of `InnerProductSpace.CompletedPiTensorHilbert.mapL` with respect to
`InnerProductSpace.CompletedPiTensorHilbert.reindexIsometry`. -/
theorem mapL_comp_reindexIsometry {ι₂ : Type*} [Fintype ι₂]
    (T : ∀ i, H i →L[𝕜] K i) (e : ι ≃ ι₂) :
    mapL (fun i ↦ T (e.symm i)) ∘L
      (reindexIsometry (𝕜 := 𝕜) (H := H) e).toContinuousLinearEquiv.toContinuousLinearMap =
      (reindexIsometry (𝕜 := 𝕜) (H := K) e).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        mapL T :=
  hom_ext fun x ↦ by simp

/-- Pointwise naturality of `InnerProductSpace.CompletedPiTensorHilbert.mapL` with respect to
`InnerProductSpace.CompletedPiTensorHilbert.reindexIsometry`. -/
theorem mapL_reindexIsometry_apply {ι₂ : Type*} [Fintype ι₂]
    (T : ∀ i, H i →L[𝕜] K i) (e : ι ≃ ι₂) (x : CompletedPiTensorHilbert 𝕜 H) :
    mapL (fun i ↦ T (e.symm i)) (reindexIsometry e x) = reindexIsometry e (mapL T x) :=
  DFunLike.congr_fun (mapL_comp_reindexIsometry T e) x

/-- Telescoping operator-norm difference bound for
`InnerProductSpace.CompletedPiTensorHilbert.mapL`. -/
theorem norm_mapL_sub_mapL_le [DecidableEq ι] (S T : ∀ i, H i →L[𝕜] K i) :
    ‖mapL S - mapL T‖ ≤
      ∑ i, ‖S i - T i‖ * ∏ j ∈ Finset.univ.erase i, max ‖S j‖ ‖T j‖ := by
  have heq : mapL S - mapL T = (PiTensorHilbert.mapL S - PiTensorHilbert.mapL T).completion := by
    refine hom_ext fun x ↦ ?_
    rw [sub_apply, mapL_tprod, mapL_tprod, tprod_def, tprod_def, tprod_def,
      ContinuousLinearMap.completion_apply_coe, sub_apply, PiTensorHilbert.mapL_tprod,
      PiTensorHilbert.mapL_tprod, UniformSpace.Completion.coe_sub]
  rw [heq]
  exact (opNorm_completion_le _).trans (PiTensorHilbert.norm_mapL_sub_mapL_le S T)

/-- Telescoping operator-norm difference bound for factorwise contractions on
`CompletedPiTensorHilbert`. -/
theorem norm_mapL_sub_mapL_le_of_norm_le_one {S T : ∀ i, H i →L[𝕜] K i}
    (hS : ∀ i, ‖S i‖ ≤ 1) (hT : ∀ i, ‖T i‖ ≤ 1) :
    ‖mapL S - mapL T‖ ≤ ∑ i, ‖S i - T i‖ := by
  classical
  refine (norm_mapL_sub_mapL_le S T).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ ↦ le_trans (norm_nonneg _) (le_max_left _ _))
    fun j _ ↦ max_le (hS j) (hT j)

/-- Tensor products of idempotent operators are idempotent on `CompletedPiTensorHilbert 𝕜 H`. -/
theorem isIdempotentElem_mapL {P : ∀ i, H i →L[𝕜] H i} (hP : ∀ i, IsIdempotentElem (P i)) :
    IsIdempotentElem (mapL P) := by
  rw [IsIdempotentElem, ContinuousLinearMap.mul_def, ← mapL_comp]
  congr 1
  ext i x
  exact DFunLike.congr_fun (hP i) x

/-- Tensor products of self-adjoint operators are self-adjoint on `CompletedPiTensorHilbert 𝕜 H`. -/
theorem isSelfAdjoint_mapL [∀ i, CompleteSpace (H i)] {T : ∀ i, H i →L[𝕜] H i}
    (hT : ∀ i, IsSelfAdjoint (T i)) :
    IsSelfAdjoint (mapL T) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_mapL]
  congr 1
  funext i
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (hT i).star_eq

end MapLinear

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)`: scaled rank-one operators attain
non-unit exact tensor norm `6`, while rank-one coordinate projections preserve idempotency and
self-adjointness with nontrivial fixed pure tensor and nontrivial kernel. -/
theorem exists_nontrivial_mapL_euclideanFinTwo (𝕜 : Type*) [RCLike 𝕜] :
    let E := EuclideanSpace 𝕜 (Fin 2)
    ∃ (T P : Fin 2 → (E →L[𝕜] E)) (v w : CompletedPiTensorHilbert 𝕜 (fun _ : Fin 2 ↦ E)),
      ‖mapL T‖ = 6 ∧ IsIdempotentElem (mapL P) ∧ IsSelfAdjoint (mapL P) ∧
        v ≠ 0 ∧ mapL P v = v ∧ w ≠ 0 ∧ mapL P w = 0 := by
  let E := EuclideanSpace 𝕜 (Fin 2)
  let e := EuclideanSpace.basisFun (Fin 2) 𝕜
  let P : Fin 2 → (E →L[𝕜] E) := fun i ↦ InnerProductSpace.rankOne 𝕜 (e i) (e i)
  let T : Fin 2 → (E →L[𝕜] E) := fun i ↦ ((i.val + 2 : ℕ) : 𝕜) • P i
  let v : CompletedPiTensorHilbert 𝕜 (fun _ : Fin 2 ↦ E) := tprod 𝕜 e
  let w : CompletedPiTensorHilbert 𝕜 (fun _ : Fin 2 ↦ E) := tprod 𝕜 (fun _ ↦ e 0)
  refine ⟨T, P, v, w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_mapL, Fin.prod_univ_two]
    have hP0 : ‖P 0‖ = 1 := by simp [P, e.norm_eq_one]
    have hP1 : ‖P 1‖ = 1 := by simp [P, e.norm_eq_one]
    have hT0 : ‖T 0‖ = 2 := by simp [T, norm_smul, hP0]
    have hT1 : ‖T 1‖ = 3 := by simp [T, norm_smul, hP1]; norm_num
    rw [hT0, hT1]
    norm_num
  · exact isIdempotentElem_mapL fun i ↦ InnerProductSpace.isIdempotentElem_rankOne_self
      (e.norm_eq_one i)
  · refine isSelfAdjoint_mapL fun i ↦ ?_
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact InnerProductSpace.adjoint_rankOne (e i) (e i)
  · intro hv
    have hn : ‖v‖ = 1 := by simp [v, e.norm_eq_one]
    rw [hv, norm_zero] at hn
    exact zero_ne_one hn
  · have hP : ∀ i, P i (e i) = e i := fun i ↦ by simp [P, InnerProductSpace.rankOne_apply]
    simp [v, mapL_tprod, hP]
  · intro hw
    have hn : ‖w‖ = 1 := by simp [w, e.norm_eq_one]
    rw [hw, norm_zero] at hn
    exact zero_ne_one hn
  · have h01 : ⟪e 1, e 0⟫_𝕜 = 0 := e.inner_eq_zero (by decide)
    have hP10 : P 1 (e 0) = 0 := by simp [P, InnerProductSpace.rankOne_apply, h01]
    simp only [w, mapL_tprod]
    exact tprod_coord_zero _ 1 hP10

end CompletedPiTensorHilbert

end InnerProductSpace
