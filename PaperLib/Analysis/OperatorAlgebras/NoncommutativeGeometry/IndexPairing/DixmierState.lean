module

public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.OperatorIdeal.Family.DixmierTrace.Measurable
public import TauCeti.Analysis.StarAlgebra.GNS.Basic

import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Compact–Logarithmic Absorption and Connes–Dixmier Tracial States

Products of operators in the Dixmier logarithmic ideal `L^(1,∞)` and compact Hilbert-space
operators have vanishing logarithmic Ky Fan means, so they are Dixmier measurable with zero
Dixmier trace. Positive `L^(1,∞)` operators whose commutators with a `⋆`-representation `π` have
vanishing logarithmic Ky Fan means (`TauCeti.IsDixmierWeight`) induce positive tracial functionals
(`TauCeti.connesDixmierFunctional`, `TauCeti.connesDixmierStarPositiveFunctional`,
`TauCeti.connesDixmierState ∈ TauCeti.stateSpace A`), witnessed on `ℓ²(ℕ, ℂ)` by
`TauCeti.harmonicDiagonalCLM` (`dixmierTrace = 1`), a nonzero trace-class diagonal weight
(`dixmierTrace = 0`), and `1` (`¬ IsDixmierWeight`).

## Main declarations

* `TauCeti.tendsto_kyFanLogMean_comp_of_mem_logarithmic_of_isCompactOperator`,
  `TauCeti.tendsto_kyFanLogMean_comp_left_of_isCompactOperator_of_mem_logarithmic`
* `TauCeti.isDixmierMeasurable_comp_of_mem_logarithmic_of_isCompactOperator`,
  `TauCeti.complexDixmierTrace_comp_eq_zero_of_mem_logarithmic_of_isCompactOperator`
* `TauCeti.IsDixmierWeight`, `TauCeti.connesDixmierFunctional`,
  `TauCeti.connesDixmierStarPositiveFunctional`, `TauCeti.connesDixmierState`
* `TauCeti.connesDixmierFunctional_mul_comm`, `TauCeti.connesDixmierState_mem_stateSpace`
* `TauCeti.isDixmierWeight_harmonicDiagonalCLM`, `TauCeti.not_isDixmierWeight_one`,
  `TauCeti.exists_isDixmierWeight_and_not_isDixmierWeight`
-/

public section
noncomputable section

open Filter Topology ContinuousLinearMap
open scoped NNReal ENNReal ComplexStarModule ComplexOrder lp InnerProductSpace

namespace TauCeti
open OperatorIdealFamily

section CompactLogarithmicAbsorption
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- **Right compact–logarithmic ideal absorption**: `(T ∘L K).kyFanLogMean → 0` for `T ∈ L^(1,∞)`
and compact `K`. -/
theorem tendsto_kyFanLogMean_comp_of_mem_logarithmic_of_isCompactOperator
    {T : F →L[𝕜] G} (hT : T ∈ ((logarithmic 𝕜).operatorGauge F G).finiteSubmodule)
    {K : E →L[𝕜] F} (hK : IsCompactOperator K) :
    Tendsto (T ∘L K).kyFanLogMean atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (mem_finiteSubmodule_logarithmic_iff_bddAbove T).1 hT
  have hC0 : 0 ≤ C := (T.kyFanLogMean_nonneg 0).trans (hC ⟨0, rfl⟩)
  obtain ⟨R, hRrank, hRK⟩ := tendsto_singularValue_nhds_zero_iff.1 hK.tendsto_singularValue
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hnorm : Tendsto (fun n ↦ ‖K - R n‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 hRK
  obtain ⟨m, hm⟩ := (hnorm.eventually
    (gt_mem_nhds (div_pos (half_pos hε) (add_pos_of_nonneg_of_pos hC0 zero_lt_one)))).exists
  have hTR_rank : (T ∘L R m).rank ≤ m := by
    have hle := (LinearMap.lift_rank_comp_le_right (R m : E →ₗ[𝕜] F) (T : F →ₗ[𝕜] G)).trans
      (Cardinal.lift_le.2 (hRrank m))
    rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
  have hTR_sum := (T ∘L R m).nuclearENorm_ne_top_iff_summable.1
    ((T ∘L R m).nuclearENorm_ne_top_of_rank_le hTR_rank)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (tendsto_kyFanLogMean_of_summable hTR_sum)
    (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((T ∘L K).kyFanLogMean_nonneg N)]
  have hsplit : T ∘L K = T ∘L R m + T ∘L (K - R m) := by rw [← comp_add, add_sub_cancel]
  have htail : (T ∘L (K - R m)).kyFanLogMean N < ε / 2 := by
    have hid := kyFanLogMean_comp_comp_le (.id 𝕜 G) T (K - R m) N; rw [id_comp] at hid
    have h1 := hid.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (T.kyFanLogMean_nonneg N) norm_id_le) (norm_nonneg _))
    have h2 : T.kyFanLogMean N * ‖K - R m‖ ≤ (C + 1) * ‖K - R m‖ :=
      mul_le_mul_of_nonneg_right ((hC ⟨N, rfl⟩).trans (by linarith)) (norm_nonneg _)
    linarith [(lt_div_iff₀' (by positivity : 0 < C + 1)).1 hm]
  have hhead : (T ∘L R m).kyFanLogMean N < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg ((T ∘L R m).kyFanLogMean_nonneg N)] using hN₀ N hN
  exact (hsplit ▸ kyFanLogMean_add_le _ _ N).trans_lt
    ((add_lt_add hhead htail).trans_eq (add_halves ε))

/-- **Left compact–logarithmic ideal absorption**: `(K ∘L T).kyFanLogMean → 0` for compact `K` and
`T ∈ L^(1,∞)`. -/
theorem tendsto_kyFanLogMean_comp_left_of_isCompactOperator_of_mem_logarithmic
    {K : F →L[𝕜] G} (hK : IsCompactOperator K)
    {T : E →L[𝕜] F} (hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule) :
    Tendsto (K ∘L T).kyFanLogMean atTop (𝓝 0) := by
  have hsame : SameSingularValues (K ∘L T) (adjoint T ∘L adjoint K) := by
    rw [← adjoint_comp]
    exact sameSingularValues_symm ((sameSingularValues_iff _ _).2 (singularValue_adjoint (K ∘L T)))
  rw [hsame.kyFanLogMean_eq]
  exact tendsto_kyFanLogMean_comp_of_mem_logarithmic_of_isCompactOperator
    (((sameSingularValues_iff (adjoint T) T).2
      (singularValue_adjoint T)).mem_finiteSubmodule_logarithmic_iff.2 hT) hK.adjoint

/-- The real Dixmier trace vanishes on `T ∘L K` whenever `T ∈ L^(1,∞)` and `K` is compact. -/
theorem dixmierTrace_comp_eq_zero_of_mem_logarithmic_of_isCompactOperator (ω : GeneralizedLimit)
    {T : F →L[𝕜] G} (hT : T ∈ ((logarithmic 𝕜).operatorGauge F G).finiteSubmodule)
    {K : E →L[𝕜] F} (hK : IsCompactOperator K) : dixmierTrace ω (T ∘L K) = 0 :=
  dixmierTrace_eq_of_tendsto ω
    (tendsto_kyFanLogMean_comp_of_mem_logarithmic_of_isCompactOperator hT hK)

/-- The real Dixmier trace vanishes on `K ∘L T` whenever `K` is compact and `T ∈ L^(1,∞)`. -/
theorem dixmierTrace_comp_left_eq_zero_of_isCompactOperator_of_mem_logarithmic
    (ω : GeneralizedLimit) {K : F →L[𝕜] G} (hK : IsCompactOperator K)
    {T : E →L[𝕜] F} (hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule) :
    dixmierTrace ω (K ∘L T) = 0 :=
  dixmierTrace_eq_of_tendsto ω
    (tendsto_kyFanLogMean_comp_left_of_isCompactOperator_of_mem_logarithmic hK hT)

private theorem singularValue_self_comp_adjoint_le (X : E →L[𝕜] F) (n : ℕ) :
    (X ∘L adjoint X).singularValue n ≤ (adjoint X ∘L X).singularValue n := by
  obtain ⟨U, hU, hUadj, hUm, -⟩ := exists_contraction_of_gram_eq (A := X.modulus) (T := X)
    (by rw [adjoint_modulus, modulus_comp_modulus])
  have hid : X ∘L adjoint X = U ∘L ((adjoint X ∘L X) ∘L adjoint U) := by
    calc X ∘L adjoint X = (U ∘L X.modulus) ∘L adjoint (U ∘L X.modulus) := by rw [hUm]
      _ = U ∘L ((X.modulus ∘L X.modulus) ∘L adjoint U) := by
        rw [adjoint_comp, adjoint_modulus, comp_assoc, comp_assoc]
      _ = U ∘L ((adjoint X ∘L X) ∘L adjoint U) := by rw [modulus_comp_modulus]
  have hU1 : ‖U‖₊ ≤ 1 := by exact_mod_cast hU
  have hUa1 : ‖adjoint U‖₊ ≤ 1 := by exact_mod_cast hUadj
  rw [hid]; exact (singularValue_comp_comp_le U _ (adjoint U) n).trans
    ((by gcongr : ‖U‖₊ * (adjoint X ∘L X).singularValue n * ‖adjoint U‖₊ ≤
      1 * (adjoint X ∘L X).singularValue n * 1).trans_eq (by simp))

private theorem sameSingularValues_adjoint_comp_self (Z : E →L[𝕜] F) :
    SameSingularValues (adjoint Z ∘L Z) (Z ∘L adjoint Z) :=
  (sameSingularValues_iff _ _).2 fun n ↦ le_antisymm
    (by simpa using singularValue_self_comp_adjoint_le (adjoint Z) n)
    (singularValue_self_comp_adjoint_le Z n)

end CompactLogarithmicAbsorption

section DixmierWeight
variable {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `T ∘L K` is Dixmier measurable when `T ∈ L^(1,∞)` and `K` is compact. -/
theorem isDixmierMeasurable_comp_of_mem_logarithmic_of_isCompactOperator
    {T K : H →L[ℂ] H} (hT : T ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule)
    (hK : IsCompactOperator K) : IsDixmierMeasurable (T ∘L K) :=
  isDixmierMeasurable_of_tendsto_kyFanLogMean_zero
    (tendsto_kyFanLogMean_comp_of_mem_logarithmic_of_isCompactOperator hT hK)

/-- `K ∘L T` is Dixmier measurable when `K` is compact and `T ∈ L^(1,∞)`. -/
theorem isDixmierMeasurable_comp_left_of_isCompactOperator_of_mem_logarithmic
    {K T : H →L[ℂ] H} (hK : IsCompactOperator K)
    (hT : T ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule) :
    IsDixmierMeasurable (K ∘L T) :=
  isDixmierMeasurable_of_tendsto_kyFanLogMean_zero
    (tendsto_kyFanLogMean_comp_left_of_isCompactOperator_of_mem_logarithmic hK hT)

/-- Every complex Dixmier trace vanishes on `T ∘L K` when `T ∈ L^(1,∞)` and `K` is compact. -/
theorem complexDixmierTrace_comp_eq_zero_of_mem_logarithmic_of_isCompactOperator
    (ω : GeneralizedLimit) {T K : H →L[ℂ] H}
    (hT : T ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule) (hK : IsCompactOperator K) :
    complexDixmierTrace ω (T ∘L K) = 0 :=
  complexDixmierTrace_eq_zero_of_tendsto_kyFanLogMean_zero ω
    (tendsto_kyFanLogMean_comp_of_mem_logarithmic_of_isCompactOperator hT hK)

/-- Every complex Dixmier trace vanishes on `K ∘L T` when `K` is compact and `T ∈ L^(1,∞)`. -/
theorem complexDixmierTrace_comp_left_eq_zero_of_isCompactOperator_of_mem_logarithmic
    (ω : GeneralizedLimit) {K T : H →L[ℂ] H} (hK : IsCompactOperator K)
    (hT : T ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule) :
    complexDixmierTrace ω (K ∘L T) = 0 :=
  complexDixmierTrace_eq_zero_of_tendsto_kyFanLogMean_zero ω
    (tendsto_kyFanLogMean_comp_left_of_isCompactOperator_of_mem_logarithmic hK hT)

section NonUnitalNonAssocSemiring
variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]

/-- `W : H →L[ℂ] H` is a **Dixmier weight** for `π` if `W` is positive, lies in `L^(1,∞)`, and each
commutator `W * π b - π b * W` has vanishing logarithmic Ky Fan means. -/
def IsDixmierWeight (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (W : H →L[ℂ] H) : Prop :=
  W.IsPositive ∧ W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule ∧
    ∀ b : A, Tendsto (W * π b - π b * W).kyFanLogMean atTop (𝓝 0)

/-- Definitional equality for `IsDixmierWeight π W`. -/
theorem isDixmierWeight_def (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (W : H →L[ℂ] H) :
    IsDixmierWeight π W = (W.IsPositive ∧ W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule ∧
      ∀ b : A, Tendsto (W * π b - π b * W).kyFanLogMean atTop (𝓝 0)) := by rw [IsDixmierWeight]

/-- Characterization of `IsDixmierWeight π W`: `W` is positive, lies in `L^(1,∞)`, and has
vanishing logarithmic Ky Fan means on all commutators `W * π b - π b * W`. -/
@[grind =] theorem isDixmierWeight_iff {π : A →⋆ₙₐ[ℂ] H →L[ℂ] H} {W : H →L[ℂ] H} :
    IsDixmierWeight π W ↔ W.IsPositive ∧ W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule ∧
      ∀ b : A, Tendsto (W * π b - π b * W).kyFanLogMean atTop (𝓝 0) := by rw [IsDixmierWeight]

/-- Every Dixmier weight is a positive bounded operator. -/
theorem IsDixmierWeight.isPositive {π : A →⋆ₙₐ[ℂ] H →L[ℂ] H} {W : H →L[ℂ] H}
    (hW : IsDixmierWeight π W) : W.IsPositive := hW.1

/-- Every Dixmier weight lies in the logarithmic operator ideal `L^(1,∞)`. -/
theorem IsDixmierWeight.mem_logarithmic {π : A →⋆ₙₐ[ℂ] H →L[ℂ] H} {W : H →L[ℂ] H}
    (hW : IsDixmierWeight π W) : W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule := hW.2.1

/-- For a Dixmier weight `W` for `π` and any `b : A`, the commutator `W * π b - π b * W` has
vanishing logarithmic Ky Fan means. -/
theorem IsDixmierWeight.tendsto_kyFanLogMean_commutator {π : A →⋆ₙₐ[ℂ] H →L[ℂ] H} {W : H →L[ℂ] H}
    (hW : IsDixmierWeight π W) (b : A) : Tendsto (W * π b - π b * W).kyFanLogMean atTop (𝓝 0) :=
  hW.2.2 b

/-- A positive operator in `L^(1,∞)` with trace-class commutators `[W, π(b)]` is a Dixmier
weight. -/
theorem IsDixmierWeight.of_mem_traceClass_commutator {π : A →⋆ₙₐ[ℂ] H →L[ℂ] H} {W : H →L[ℂ] H}
    (hpos : W.IsPositive) (hmem : W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule)
    (htc : ∀ b : A, W * π b - π b * W ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    IsDixmierWeight π W :=
  ⟨hpos, hmem, fun b ↦
    tendsto_kyFanLogMean_of_summable ((mem_finiteSubmodule_traceClass_iff _).1 (htc b))⟩

/-- A positive operator in `L^(1,∞)` commuting with `π(A)` is a Dixmier weight. -/
theorem IsDixmierWeight.of_commute {π : A →⋆ₙₐ[ℂ] H →L[ℂ] H} {W : H →L[ℂ] H}
    (hpos : W.IsPositive) (hmem : W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule)
    (hcomm : ∀ b : A, Commute W (π b)) : IsDixmierWeight π W :=
  ⟨hpos, hmem, fun b ↦ by
    rw [sub_eq_zero.2 (hcomm b).eq, kyFanLogMean_zero]; exact tendsto_const_nhds⟩

/-- The zero operator is a Dixmier weight for any `⋆`-representation `π`. -/
@[simp] theorem isDixmierWeight_zero (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) :
    IsDixmierWeight π (0 : H →L[ℂ] H) :=
  IsDixmierWeight.of_commute isPositive_zero (Submodule.zero_mem _) fun b ↦ Commute.zero_left (π b)

/-- The **Connes–Dixmier linear functional** `a ↦ Tr_ω(π(a) W)`. -/
def connesDixmierFunctional {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) {W : H →L[ℂ] H}
    (hW : W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule) : A →ₗ[ℂ] ℂ where
  toFun a := complexDixmierTrace ω (π a * W)
  map_add' a b := by
    rw [map_add, add_mul, mul_def (π a) W, mul_def (π b) W, complexDixmierTrace_add hω
      ((logarithmic ℂ).comp_left_mem_finiteSubmodule (π a) hW)
      ((logarithmic ℂ).comp_left_mem_finiteSubmodule (π b) hW)]
  map_smul' c a := by simp [map_smul, complexDixmierTrace_smul hω]

/-- Evaluation formula for the Connes–Dixmier functional:
`connesDixmierFunctional hω π hW a = complexDixmierTrace ω (π a * W)`. -/
@[simp, grind =] theorem connesDixmierFunctional_apply {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) {W : H →L[ℂ] H}
    (hW : W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule) (a : A) :
    connesDixmierFunctional hω π hW a = complexDixmierTrace ω (π a * W) := by
  rw [connesDixmierFunctional]; rfl

/-- **Involutive compatibility**: `τ_{ω,π,W}(a⋆) = star (τ_{ω,π,W}(a))`. -/
theorem connesDixmierFunctional_star {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) {W : H →L[ℂ] H} (hW : IsDixmierWeight π W) (a : A) :
    connesDixmierFunctional hω π hW.mem_logarithmic (star a) =
      star (connesDixmierFunctional hω π hW.mem_logarithmic a) := by
  rw [connesDixmierFunctional_apply, connesDixmierFunctional_apply, map_star, mul_def,
    complexDixmierTrace_comp_comm hω (star (π a)) hW.mem_logarithmic, ← mul_def,
    ← hW.isPositive.isSelfAdjoint.star_eq, ← star_mul, hW.isPositive.isSelfAdjoint.star_eq,
    complexDixmierTrace_star]

/-- **Symmetrized square formula**: `τ_{ω,π,W}(a⋆ a) = Tr_ω(W^{1/2} π(a⋆ a) W^{1/2})`. -/
theorem connesDixmierFunctional_star_mul_self_eq {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) {W : H →L[ℂ] H} (hW : IsDixmierWeight π W) (a : A) :
    connesDixmierFunctional hω π hW.mem_logarithmic (star a * a) =
      complexDixmierTrace ω (CFC.sqrt W * π (star a * a) * CFC.sqrt W) := by
  rw [connesDixmierFunctional_apply]
  have hBpos : (π (star a * a)).IsPositive := by
    rw [map_mul, map_star, star_eq_adjoint, mul_def]; exact isPositive_adjoint_comp_self (π a)
  set S := CFC.sqrt (π (star a * a)); set R := CFC.sqrt W; set Z := S * R
  have hSsa : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hRsa : IsSelfAdjoint R := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hSS : S * S = π (star a * a) := CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.2 hBpos)
  have hRR : R * R = W := CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.2 hW.isPositive)
  have hZZ1 : adjoint Z ∘L Z = R * π (star a * a) * R := by
    rw [← mul_def, ← star_eq_adjoint]; simp only [Z, star_mul, hSsa.star_eq, hRsa.star_eq]
    calc R * S * (S * R) = R * (S * S) * R := by noncomm_ring
      _ = R * π (star a * a) * R := by rw [hSS]
  have hZZ2 : Z ∘L adjoint Z = S * W * S := by
    rw [← mul_def, ← star_eq_adjoint]; simp only [Z, star_mul, hSsa.star_eq, hRsa.star_eq]
    calc S * R * (R * S) = S * (R * R) * S := by noncomm_ring
      _ = S * W * S := by rw [hRR]
  have hpos1 : (R * π (star a * a) * R).IsPositive := hZZ1 ▸ isPositive_adjoint_comp_self Z
  have hpos2 : (S * W * S).IsPositive :=
    hZZ2 ▸ (by simpa using isPositive_adjoint_comp_self (adjoint Z))
  have hSW : S * W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule :=
    (logarithmic ℂ).comp_left_mem_finiteSubmodule S hW.mem_logarithmic
  have hcycle : complexDixmierTrace ω (π (star a * a) * W) = complexDixmierTrace ω (S * W * S) := by
    rw [← hSS, mul_assoc, mul_def S (S * W), complexDixmierTrace_comp_comm hω S hSW, ← mul_def]
  rw [hcycle, complexDixmierTrace_of_isPositive ω hpos2, complexDixmierTrace_of_isPositive ω hpos1,
    ← hZZ1, ← hZZ2, dixmierTrace_eq_of_sameSingularValues ω
      (sameSingularValues_symm (sameSingularValues_adjoint_comp_self Z))]

/-- **Algebraic positivity**: `0 ≤ τ_{ω,π,W}(a⋆ a)` for every `a : A`. -/
theorem connesDixmierFunctional_star_mul_self_nonneg {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) {W : H →L[ℂ] H}
    (hW : IsDixmierWeight π W) (a : A) :
    0 ≤ connesDixmierFunctional hω π hW.mem_logarithmic (star a * a) := by
  rw [connesDixmierFunctional_apply, mul_def]
  have hBpos : (π (star a * a)).IsPositive := by
    rw [map_mul, map_star, star_eq_adjoint, mul_def]; exact isPositive_adjoint_comp_self (π a)
  exact complexDixmierTrace_comp_nonneg_of_isPositive hω hBpos hW.isPositive hW.mem_logarithmic

/-- **Ideal norm bound**: `‖τ_{ω,π,W}(a)‖ ≤ ‖π(a)‖ * dixmierTrace ω W`. -/
theorem norm_connesDixmierFunctional_le {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) {W : H →L[ℂ] H}
    (hW : W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule) (a : A) :
    ‖connesDixmierFunctional hω π hW a‖ ≤ ‖π a‖ * dixmierTrace ω W := by
  rw [connesDixmierFunctional_apply, mul_def]; exact norm_complexDixmierTrace_comp_left_le hω _ hW

end NonUnitalNonAssocSemiring

/-- The Connes–Dixmier functional bundled as a `TauCeti.StarPositiveFunctional`. -/
def connesDixmierStarPositiveFunctional [NonUnitalRing A] [Module ℂ A] [StarRing A]
    {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant) (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    {W : H →L[ℂ] H} (hW : IsDixmierWeight π W) : StarPositiveFunctional A where
  toLinearMap := connesDixmierFunctional hω π hW.mem_logarithmic
  square_nonneg := connesDixmierFunctional_star_mul_self_nonneg hω π hW

/-- The underlying linear map of `connesDixmierStarPositiveFunctional hω π hW` is
`connesDixmierFunctional hω π hW.mem_logarithmic`. -/
theorem connesDixmierStarPositiveFunctional_def [NonUnitalRing A] [Module ℂ A] [StarRing A]
    {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant) (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    {W : H →L[ℂ] H} (hW : IsDixmierWeight π W) :
    (connesDixmierStarPositiveFunctional hω π hW).toLinearMap =
      connesDixmierFunctional hω π hW.mem_logarithmic := by rw [connesDixmierStarPositiveFunctional]

/-- Evaluation formula for `connesDixmierStarPositiveFunctional hω π hW`:
`connesDixmierStarPositiveFunctional hω π hW a = complexDixmierTrace ω (π a * W)`. -/
@[simp, grind =] theorem connesDixmierStarPositiveFunctional_apply
    [NonUnitalRing A] [Module ℂ A] [StarRing A] {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) {W : H →L[ℂ] H} (hW : IsDixmierWeight π W) (a : A) :
    connesDixmierStarPositiveFunctional hω π hW a = complexDixmierTrace ω (π a * W) := by
  rw [← StarPositiveFunctional.toLinearMap_apply, connesDixmierStarPositiveFunctional_def,
    connesDixmierFunctional_apply]

/-- **Traciality**: `τ_{ω,π,W}(a * b) = τ_{ω,π,W}(b * a)` for every `a, b : A`. -/
theorem connesDixmierFunctional_mul_comm [NonUnitalSemiring A] [Module ℂ A] [Star A]
    {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant) (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    {W : H →L[ℂ] H} (hW : IsDixmierWeight π W) (a b : A) :
    connesDixmierFunctional hω π hW.mem_logarithmic (a * b) =
      connesDixmierFunctional hω π hW.mem_logarithmic (b * a) := by
  rw [connesDixmierFunctional_apply, connesDixmierFunctional_apply]
  have hcomm_lim : Tendsto (π a * (W * π b - π b * W)).kyFanLogMean atTop (𝓝 0) := by
    have h0 := (hW.tendsto_kyFanLogMean_commutator b).const_mul ‖π a‖; rw [mul_zero] at h0
    refine squeeze_zero ((π a * (W * π b - π b * W)).kyFanLogMean_nonneg) (fun N ↦ ?_) h0
    have hid := kyFanLogMean_comp_comp_le (π a) (W * π b - π b * W) (.id ℂ H) N
    rw [comp_id, ← mul_def] at hid
    exact hid.trans (mul_le_of_le_one_right
      (mul_nonneg (norm_nonneg _) ((W * π b - π b * W).kyFanLogMean_nonneg N)) norm_id_le)
  have hcomm_tr := complexDixmierTrace_eq_zero_of_tendsto_kyFanLogMean_zero ω hcomm_lim
  have hmem_aW : π a * W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule :=
    (logarithmic ℂ).comp_left_mem_finiteSubmodule (π a) hW.mem_logarithmic
  have hmem1 : π a * W * π b ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule :=
    (logarithmic ℂ).comp_right_mem_finiteSubmodule hmem_aW (π b)
  have hmem2 : π a * π b * W ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule :=
    (logarithmic ℂ).comp_left_mem_finiteSubmodule (π a * π b) hW.mem_logarithmic
  have hid : π a * (W * π b - π b * W) = π a * W * π b - π a * π b * W := by
    rw [mul_sub, mul_assoc, mul_assoc]
  rw [hid, complexDixmierTrace_sub hω hmem1 hmem2, sub_eq_zero] at hcomm_tr
  rw [map_mul, ← hcomm_tr, map_mul, mul_def (π a * W) (π b),
    ← complexDixmierTrace_comp_comm hω (π b) hmem_aW, ← mul_def, ← mul_assoc]

/-- The Connes–Dixmier functional on a `C⋆`-algebra bundled in `WeakDual ℂ A`. -/
def connesDixmierState [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant) (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    {W : H →L[ℂ] H} (hW : IsDixmierWeight π W) : WeakDual ℂ A :=
  StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass
    (PositiveLinearMap.mk₀ (connesDixmierFunctional hω π hW.mem_logarithmic) fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
      exact connesDixmierFunctional_star_mul_self_nonneg hω π hW y) : A →L[ℂ] ℂ)

/-- Evaluation formula for `connesDixmierState hω π hW`:
`connesDixmierState hω π hW a = complexDixmierTrace ω (π a * W)`. -/
@[simp, grind =] theorem connesDixmierState_apply
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) {W : H →L[ℂ] H}
    (hW : IsDixmierWeight π W) (a : A) :
    connesDixmierState hω π hW a = complexDixmierTrace ω (π a * W) := by
  simp only [connesDixmierState, StrongDual.toWeakDual_apply,
    PositiveContinuousLinearMap.coe_toContinuousLinearMap,
    PositiveContinuousLinearMap.coe_ofClass, ← PositiveLinearMap.coe_toLinearMap,
    PositiveLinearMap.mk₀, connesDixmierFunctional_apply]

/-- **Connes–Dixmier tracial state theorem**: on a unital `C⋆`-algebra `A`, if `π(1) = 1` and
`dixmierTrace ω W = 1`, then `connesDixmierState hω π hW ∈ TauCeti.stateSpace A`. -/
theorem connesDixmierState_mem_stateSpace [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant) (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    {W : H →L[ℂ] H} (hW : IsDixmierWeight π W) (hπ : π 1 = 1) (hW1 : dixmierTrace ω W = 1) :
    connesDixmierState hω π hW ∈ stateSpace A := by
  refine mem_stateSpace_iff_map_one.2 ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    rw [connesDixmierState_apply, ← connesDixmierFunctional_apply hω π hW.mem_logarithmic]
    exact connesDixmierFunctional_star_mul_self_nonneg hω π hW y
  · rw [connesDixmierState_apply, hπ, one_mul, complexDixmierTrace_of_isPositive ω hW.isPositive,
      hW1, Complex.ofReal_one]

end DixmierWeight

section Witnesses

/-- `harmonicDiagonalCLM` on `ℓ²(ℕ, ℂ)` is a Dixmier weight with Dixmier trace `1`. -/
theorem isDixmierWeight_harmonicDiagonalCLM :
    IsDixmierWeight (StarAlgHom.ofId ℂ (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))).toNonUnitalStarAlgHom
      harmonicDiagonalCLM :=
  IsDixmierWeight.of_commute isPositive_harmonicDiagonalCLM harmonicDiagonalCLM_mem_logarithmic
    fun z ↦ by simp [Algebra.algebraMap_eq_smul_one, Commute, SemiconjBy]

private noncomputable def rankOneDiagonalCLM : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
  lp.diagonalTruncation (p := 2) (lp.single ∞ (0 : ℕ) (1 : ℂ)) (Finset.range 1)

private theorem rankOneDiagonalCLM_mem_traceClass :
    rankOneDiagonalCLM ∈ ((traceClass ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule :=
  (mem_finiteSubmodule_traceClass_iff _).2 <|
    (rankOneDiagonalCLM.nuclearENorm_ne_top_iff_summable).1 <|
      rankOneDiagonalCLM.nuclearENorm_ne_top_of_rank_le (lp.rank_diagonalTruncation_range_le _ 1)

/-- `1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` is positive yet fails `IsDixmierWeight`. -/
theorem not_isDixmierWeight_one :
    ¬ IsDixmierWeight (StarAlgHom.ofId ℂ (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))).toNonUnitalStarAlgHom
      (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) := by
  intro h
  obtain ⟨K, hKc, hsub⟩ := (isCompactOperator_of_mem_finiteSubmodule_logarithmic
    h.mem_logarithmic).image_closedBall_subset_compact 1
  have _ : FiniteDimensional ℂ ℓ^2(ℕ, ℂ) := FiniteDimensional.of_isCompact_closedBall ℂ zero_lt_one
    (hKc.of_isClosed_subset Metric.isClosed_closedBall fun x hx ↦ hsub ⟨x, hx, rfl⟩)
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
    refine linearIndependent_iff'.2 fun s g hsum i hi ↦ ?_
    have h0 := congr_fun (congr_arg Subtype.val hsum) i
    rw [lp.coeFn_sum, Finset.sum_apply] at h0
    simpa [lp.coeFn_smul, lp.single_apply, Pi.single_apply, hi] using h0
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- Existence of a Dixmier weight with Dixmier trace `1`, a nonzero trace-class diagonal Dixmier
weight with Dixmier trace `0`, and a positive bounded operator failing `IsDixmierWeight`. -/
theorem exists_isDixmierWeight_and_not_isDixmierWeight :
    let π := (StarAlgHom.ofId ℂ (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))).toNonUnitalStarAlgHom
    (∃ W, IsDixmierWeight π W ∧ ∀ ω : GeneralizedLimit, dixmierTrace ω W = 1) ∧
      (∃ W, W ≠ 0 ∧ W ∈ ((traceClass ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
        IsDixmierWeight π W ∧ ∀ ω : GeneralizedLimit, dixmierTrace ω W = 0) ∧
      (∃ W, W.IsPositive ∧ ¬ IsDixmierWeight π W) :=
  ⟨⟨harmonicDiagonalCLM, isDixmierWeight_harmonicDiagonalCLM, dixmierTrace_harmonicDiagonalCLM⟩,
    ⟨rankOneDiagonalCLM, fun h ↦ by
        have h0 := congr_fun (congr_arg Subtype.val (congr($h (lp.single 2 0 1)))) 0
        simp [rankOneDiagonalCLM] at h0,
      rankOneDiagonalCLM_mem_traceClass,
      IsDixmierWeight.of_commute
        ((lp.isPositive_diagonalTruncation_iff _ _).2 fun i hi ↦ by
          obtain rfl : i = 0 := by simpa using hi
          simp)
        (finiteSubmodule_traceClass_le_logarithmic _ _ rankOneDiagonalCLM_mem_traceClass)
        (fun z ↦ by simp [Algebra.algebraMap_eq_smul_one, Commute, SemiconjBy]),
      fun ω ↦ dixmierTrace_eq_zero_of_mem_traceClass ω rankOneDiagonalCLM_mem_traceClass⟩,
    ⟨1, isPositive_one, not_isDixmierWeight_one⟩⟩

end Witnesses
end TauCeti
