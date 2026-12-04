module

public import PaperLib.Analysis.Sobolev.CompactBesselPotential.RestrictionUpper

import TauCeti.Analysis.Fourier.LpSpace

/-!
# Compactness of Supercritical Fractional Sobolev Restriction Embeddings

Develops the abstract Kolmogorov-number compactness criterion for bounded linear operators and
applies it to prove compactness of the supercritical fractional Sobolev restriction embeddings on
bounded sets `T ⊆ E`.

1. **Abstract Kolmogorov-decay compactness criterion**
   (`ContinuousLinearMap.isCompactOperator_of_tendsto_kolmogorovNumber`,
   `ContinuousLinearMap.isCompactOperator_of_forall_kolmogorovNumber_lt`):
   any bounded linear map `T : X →L[𝕜] Y` into a Banach space `Y` over a locally compact
   nontrivially normed field `𝕜` whose Kolmogorov numbers `d_n(T)` tend to `0` is a compact
   operator.
2. **Bounded-continuous and continuous-map restriction embeddings**
   (`TauCeti.RealFracSobolevOn.toBCFCLM`, `TauCeti.RealFracSobolevOn.toContinuousMapCLM`):
   continuous linear embeddings from `RealFracSobolevOn E s T` (`dim E / 2 < s`) into `T →ᵇ ℝ`
   (for arbitrary `T : Set E`) and into `C(T, ℝ)` (for compact `T : Set E`).
3. **Compactness and sequential compactness on bounded sets**:
   on any bounded set `T ⊆ E` in a finite-dimensional real inner product space `E` (including
   `dim E = 0`), `embCLM` (`dim E / 2 < r < s`), `toLpCLM` (measurable `T`, `dim E / 2 < s`),
   `toBCFCLM` (`dim E / 2 < s`), and `toContinuousMapCLM` (compact `T`, `dim E / 2 < s`) are
   compact operators, yielding uniform and `L²(T)` convergent subsequences from norm-bounded
   sequences.
4. **Positive and sharpness witnesses**:
   * `TauCeti.RealFracSobolevOn.exists_nonzero_compact_witness_Icc`: nontrivial compact-operator
     witnesses on `[-1, 1]` at `s = 5/8`, including `1` and the nondifferentiable `3/4`-Hölder
     function `x ↦ |x| ^ (3/4)`.
   * `TauCeti.RealFracSobolevOn.not_isCompactOperator_toBCFCLM_univ`,
     `TauCeti.RealFracSobolevOn.not_isCompactOperator_embCLM_univ`,
     `TauCeti.RealFracSobolevOn.not_isCompactOperator_toLpCLM_univ`: sharpness of boundedness of
     `T` via translated smooth bumps on `Set.univ` when `[Nontrivial E]`.
   * `TauCeti.RealFracSobolevOn.not_isCompactOperator_embCLM_self`: sharpness of `r < s` on sets
     with nonempty interior when `[Nontrivial E]`.

## Main declarations

* `ContinuousLinearMap.isCompactOperator_of_forall_kolmogorovNumber_lt`,
  `ContinuousLinearMap.isCompactOperator_of_tendsto_kolmogorovNumber`.
* `TauCeti.RealFracSobolevOn.toBCFCLM`, `TauCeti.RealFracSobolevOn.toBCFCLM_def`,
  `TauCeti.RealFracSobolevOn.toBCFCLM_apply`, `TauCeti.RealFracSobolevOn.toBCFCLM_injective`,
  `TauCeti.RealFracSobolevOn.toBCFCLM_comp_embCLM`.
* `TauCeti.RealFracSobolevOn.toContinuousMapCLM`,
  `TauCeti.RealFracSobolevOn.toContinuousMapCLM_def`,
  `TauCeti.RealFracSobolevOn.toContinuousMapCLM_apply`,
  `TauCeti.RealFracSobolevOn.toContinuousMapCLM_injective`,
  `TauCeti.RealFracSobolevOn.toContinuousMapCLM_comp_embCLM`.
* `TauCeti.RealFracSobolevOn.isCompactOperator_embCLM`,
  `TauCeti.RealFracSobolevOn.isCompactOperator_toLpCLM`,
  `TauCeti.RealFracSobolevOn.isCompactOperator_toBCFCLM`,
  `TauCeti.RealFracSobolevOn.isCompactOperator_toContinuousMapCLM`.
* `TauCeti.RealFracSobolevOn.exists_subseq_tendsto_embCLM_of_bounded`,
  `TauCeti.RealFracSobolevOn.exists_subseq_tendsto_toLpCLM_of_bounded`,
  `TauCeti.RealFracSobolevOn.exists_subseq_tendsto_toBCFCLM_of_bounded`,
  `TauCeti.RealFracSobolevOn.exists_subseq_tendstoUniformly_of_bounded`,
  `TauCeti.RealFracSobolevOn.exists_subseq_tendsto_continuousMap_of_bounded`.
* `TauCeti.RealFracSobolevOn.exists_nonzero_compact_witness_Icc`,
  `TauCeti.RealFracSobolevOn.not_isCompactOperator_toBCFCLM_univ`,
  `TauCeti.RealFracSobolevOn.not_isCompactOperator_embCLM_univ`,
  `TauCeti.RealFracSobolevOn.not_isCompactOperator_toLpCLM_univ`,
  `TauCeti.RealFracSobolevOn.not_isCompactOperator_embCLM_self`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BesselPotentialSpace BoundedContinuousFunction ENNReal FourierTransform
  InnerProductSpace NNReal Real Topology

/-! ### 1. Abstract Kolmogorov-Decay Compactness Criterion -/

namespace ContinuousLinearMap

section KolmogorovCompact

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- **Kolmogorov-number compactness criterion (epsilon-N form)**: a bounded linear operator `T`
into a Banach space `Y` over a locally compact nontrivially normed field `𝕜` is compact whenever
for every `ε > 0` there exists `n : ℕ` with `(T.kolmogorovNumber n : ℝ) < ε`. -/
theorem isCompactOperator_of_forall_kolmogorovNumber_lt (T : X →L[𝕜] Y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, (T.kolmogorovNumber n : ℝ) < ε) :
    IsCompactOperator T := by
  change IsCompactOperator ((T : X →ₗ[𝕜] Y) : X → Y)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T : X →ₗ[𝕜] Y) zero_lt_one]
  suffices TotallyBounded (T '' Metric.closedBall (0 : X) 1) from
    this.closure.isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro δ hδ
  obtain ⟨n, hn⟩ := h (δ / 3) (by positivity)
  have hn_nn : T.kolmogorovNumber n < ⟨δ / 3, by positivity⟩ := by exact_mod_cast hn
  obtain ⟨V, hV_rank, hV_norm⟩ := T.exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt hn_nn
  have hV_fin : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp (hV_rank.trans_lt Cardinal.natCast_lt_aleph0)
  have hV_prop : ProperSpace V := FiniteDimensional.proper 𝕜 V
  have hK_tb : TotallyBounded (Metric.closedBall (0 : V) (‖T‖ + δ / 3)) :=
    (isCompact_closedBall (0 : V) (‖T‖ + δ / 3)).totallyBounded
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp hK_tb (δ / 3) (by positivity)
  refine ⟨(fun w : V ↦ (w : Y)) '' s, hs_fin.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hTx_norm : ‖T x‖ ≤ ‖T‖ :=
    (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T) hx1)
  have hdist_V : Metric.infDist (T x) (V : Set Y) < δ / 3 := by
    rw [← V.norm_mkQL_apply (T x)]
    have hq_le : ‖V.mkQL (T x)‖ ≤ ‖V.mkQL ∘L T‖ :=
      ((V.mkQL ∘L T).le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx1)
    exact hq_le.trans_lt (by exact_mod_cast hV_norm)
  obtain ⟨v, hv_mem, hv_dist⟩ := (Metric.infDist_lt_iff ⟨0, V.zero_mem⟩).mp hdist_V
  have hv_ball : (⟨v, hv_mem⟩ : V) ∈ Metric.closedBall (0 : V) (‖T‖ + δ / 3) := by
    rw [mem_closedBall_zero_iff]
    change ‖v‖ ≤ ‖T‖ + δ / 3
    calc ‖v‖ = dist v 0 := (dist_zero_right v).symm
      _ ≤ dist v (T x) + dist (T x) 0 := dist_triangle v (T x) 0
      _ = dist (T x) v + ‖T x‖ := by rw [dist_comm, dist_zero_right]
      _ ≤ δ / 3 + ‖T‖ := add_le_add hv_dist.le hTx_norm
      _ = ‖T‖ + δ / 3 := add_comm _ _
  obtain ⟨w, hw_mem, hw_ball⟩ := mem_iUnion₂.mp (hs_cov hv_ball)
  refine mem_iUnion₂.mpr ⟨(w : Y), ⟨w, hw_mem, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hw_ball ⊢
  change dist (⟨v, hv_mem⟩ : V) w < δ / 3 at hw_ball
  have hvw_dist : dist v (w : Y) < δ / 3 := hw_ball
  calc dist (T x) (w : Y) ≤ dist (T x) v + dist v (w : Y) := dist_triangle (T x) v (w : Y)
    _ < δ / 3 + δ / 3 := add_lt_add hv_dist hvw_dist
    _ < δ := by linarith

/-- **Kolmogorov-number compactness criterion**: if the Kolmogorov numbers of `T : X →L[𝕜] Y`
(into a Banach space `Y` over a locally compact nontrivially normed field `𝕜`) tend to `0`, then
`T` is a compact operator. -/
theorem isCompactOperator_of_tendsto_kolmogorovNumber (T : X →L[𝕜] Y)
    (h : Filter.Tendsto (fun n ↦ (T.kolmogorovNumber n : ℝ)) Filter.atTop (𝓝 0)) :
    IsCompactOperator T :=
  isCompactOperator_of_forall_kolmogorovNumber_lt T fun _ hε ↦
    (h.eventually (gt_mem_nhds hε)).exists

end KolmogorovCompact

end ContinuousLinearMap

/-! ### 2. Continuous-Map Embeddings of `RealFracSobolevOn` -/

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolevOn

section ContinuousEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section FixedOrder

/-- Canonical continuous real-linear embedding `RealFracSobolevOn E s T →L[ℝ] (T →ᵇ ℝ)` for
`dim E / 2 < s`. -/
def toBCFCLM {s : ℝ} (T : Set E) [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    RealFracSobolevOn E s T →L[ℝ] (T →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ BoundedContinuousFunction.ofNormedAddCommGroup (u : T → ℝ)
        (continuous u) ((exists_abs_le_mul_norm (E := E) (s := s)).choose * ‖u‖)
        fun x ↦ (exists_abs_le_mul_norm (E := E) (s := s)).choose_spec.2 T u x
      map_add' := fun u v ↦ by ext x; simp
      map_smul' := fun c u ↦ by ext x; simp }
    (exists_abs_le_mul_norm (E := E) (s := s)).choose
    fun u ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (continuous u)
      (mul_nonneg (exists_abs_le_mul_norm (E := E) (s := s)).choose_spec.1 (norm_nonneg u))
      fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (exists_abs_le_mul_norm (E := E) (s := s)).choose_spec.2 T u x

/-- Unfolding equation for `RealFracSobolevOn.toBCFCLM`. -/
theorem toBCFCLM_def {s : ℝ} (T : Set E) [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : RealFracSobolevOn E s T) :
    toBCFCLM (E := E) (s := s) T u =
      BoundedContinuousFunction.ofNormedAddCommGroup (u : T → ℝ) (continuous u)
        ((exists_abs_le_mul_norm (E := E) (s := s)).choose * ‖u‖)
        fun x ↦ (exists_abs_le_mul_norm (E := E) (s := s)).choose_spec.2 T u x := by
  rfl

/-- Pointwise evaluation of `toBCFCLM T u` agrees with `u`. -/
@[simp, grind =]
theorem toBCFCLM_apply {s : ℝ} (T : Set E) [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : RealFracSobolevOn E s T) (x : T) :
    toBCFCLM (E := E) (s := s) T u x = u x := by
  rfl

/-- The embedding `toBCFCLM T` is injective. -/
theorem toBCFCLM_injective {s : ℝ} (T : Set E) [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    Function.Injective (toBCFCLM (E := E) (s := s) T) := fun u v huv ↦ by
  ext x
  exact congrArg (fun g : T →ᵇ ℝ ↦ g x) huv

/-- Canonical continuous real-linear embedding `RealFracSobolevOn E s T →L[ℝ] C(T, ℝ)` when
`T : Set E` is compact and `dim E / 2 < s`. -/
def toContinuousMapCLM {s : ℝ} {T : Set E} (hTc : IsCompact T)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    RealFracSobolevOn E s T →L[ℝ] C(T, ℝ) :=
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  (ContinuousMap.linearIsometryBoundedOfCompact T ℝ ℝ).symm.toLinearIsometry
    |>.toContinuousLinearMap.comp (toBCFCLM T)

/-- Unfolding equation for `RealFracSobolevOn.toContinuousMapCLM`. -/
theorem toContinuousMapCLM_def {s : ℝ} {T : Set E} (hTc : IsCompact T)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] (u : RealFracSobolevOn E s T) :
    toContinuousMapCLM (E := E) (s := s) hTc u = (toBCFCLM T u).toContinuousMap := by
  rfl

/-- Pointwise evaluation of `toContinuousMapCLM hTc u` agrees with `u`. -/
@[simp, grind =]
theorem toContinuousMapCLM_apply {s : ℝ} {T : Set E} (hTc : IsCompact T)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] (u : RealFracSobolevOn E s T) (x : T) :
    toContinuousMapCLM (E := E) (s := s) hTc u x = u x := by
  rfl

/-- The embedding `toContinuousMapCLM hTc` is injective. -/
theorem toContinuousMapCLM_injective {s : ℝ} {T : Set E} (hTc : IsCompact T)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    Function.Injective (toContinuousMapCLM (E := E) (s := s) hTc) := fun u v huv ↦ by
  ext x
  exact congrArg (fun g : C(T, ℝ) ↦ g x) huv

end FixedOrder

section OrderCompat

/-- Compatibility of `toBCFCLM` with `embCLM`: `toBCFCLM T ∘L embCLM T hrs = toBCFCLM T`. -/
theorem toBCFCLM_comp_embCLM {r s : ℝ} (T : Set E) (hrs : r ≤ s)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    toBCFCLM (E := E) (s := r) T ∘L embCLM (E := E) (r := r) (s := s) T hrs =
      toBCFCLM (E := E) (s := s) T := by
  ext u x
  simp

/-- Compatibility of `toContinuousMapCLM` with `embCLM` for compact `T`. -/
theorem toContinuousMapCLM_comp_embCLM {r s : ℝ} {T : Set E} (hTc : IsCompact T) (hrs : r ≤ s)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    toContinuousMapCLM (E := E) (s := r) hTc ∘L embCLM (E := E) (r := r) (s := s) T hrs =
      toContinuousMapCLM (E := E) (s := s) hTc := by
  ext u x
  simp

end OrderCompat

end ContinuousEmbeddings

/-! ### 3. Compactness of Supercritical Restriction Embeddings -/

section RestrictionCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma finiteDimensional_of_finrank_zero {s : ℝ}
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] (T : Set E)
    (h0 : Module.finrank ℝ E = 0) :
    FiniteDimensional ℝ (RealFracSobolevOn E s T) := by
  have hsub : Subsingleton E := Module.finrank_zero_iff.mp h0
  have hsubT : Subsingleton T := ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  have hfinT : Finite T := Finite.of_subsingleton
  exact Module.Finite.of_injective
    (RKHS.coeCLM ℝ : RealFracSobolevOn E s T →L[ℝ] (T → ℝ)).toLinearMap
    (RKHS.coeCLM_injective (𝕜 := ℝ) (H := RealFracSobolevOn E s T))

private lemma tendsto_const_mul_add_one_rpow_neg_atTop {C α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (-α)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa only [mul_zero, Function.comp_def] using
    ((tendsto_rpow_neg_atTop hα).comp hnat).const_mul C

/-- **Compactness of the Sobolev order embedding `embCLM`**: on any bounded set `T ⊆ E` and
`dim E / 2 < r < s`, `embCLM : RealFracSobolevOn E s T →L[ℝ] RealFracSobolevOn E r T` is a
compact operator. -/
theorem isCompactOperator_embCLM {r s : ℝ} {T : Set E} (hT_bd : Bornology.IsBounded T)
    (hrs : r < s) [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)]
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    IsCompactOperator (embCLM (E := E) (r := r) (s := s) T hrs.le) := by
  by_cases h0 : Module.finrank ℝ E = 0
  · have : FiniteDimensional ℝ (RealFracSobolevOn E s T) := finiteDimensional_of_finrank_zero T h0
    exact isCompactOperator_of_locallyCompactSpace_rng _
  · set d : ℕ := Module.finrank ℝ E
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero h0
    obtain ⟨C, _, hC⟩ := exists_kolmogorovNumber_embCLM_le (s := s) (r := r) hd1 rfl hrs hT_bd
    refine ContinuousLinearMap.isCompactOperator_of_tendsto_kolmogorovNumber _ ?_
    refine squeeze_zero (fun _ ↦ NNReal.coe_nonneg _) hC ?_
    have hexp : 0 < (s - r) / (d : ℝ) := div_pos (sub_pos.mpr hrs) (Nat.cast_pos.mpr hd1)
    simpa only [neg_div] using tendsto_const_mul_add_one_rpow_neg_atTop (C := C) hexp

/-- **Compactness of the `L²(T)` restriction embedding `toLpCLM`**: on any bounded measurable set
`T ⊆ E` and `dim E / 2 < s`, `toLpCLM : RealFracSobolevOn E s T →L[ℝ] Lp ℝ 2 (volume.restrict T)`
is a compact operator. -/
theorem isCompactOperator_toLpCLM {s : ℝ} {T : Set E} (hT_bd : Bornology.IsBounded T)
    (hTm : MeasurableSet T) [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    IsCompactOperator (toLpCLM (E := E) (s := s) hTm) := by
  by_cases h0 : Module.finrank ℝ E = 0
  · have : FiniteDimensional ℝ (RealFracSobolevOn E s T) := finiteDimensional_of_finrank_zero T h0
    exact isCompactOperator_of_locallyCompactSpace_rng _
  · set d : ℕ := Module.finrank ℝ E
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero h0
    have hs_pos : 0 < s := by
      have hs_d : (d : ℝ) / 2 < s := Fact.out
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      linarith
    obtain ⟨C, _, hC⟩ := exists_kolmogorovNumber_toLpCLM_le (s := s) hd1 rfl hT_bd hTm
    refine ContinuousLinearMap.isCompactOperator_of_tendsto_kolmogorovNumber _ ?_
    refine squeeze_zero (fun _ ↦ NNReal.coe_nonneg _) hC ?_
    have hexp : 0 < s / (d : ℝ) := div_pos hs_pos (Nat.cast_pos.mpr hd1)
    simpa only [neg_div] using tendsto_const_mul_add_one_rpow_neg_atTop (C := C) hexp

/-- **Compactness of the bounded-continuous restriction embedding `toBCFCLM`**: on any bounded set
`T ⊆ E` and `dim E / 2 < s`, `toBCFCLM : RealFracSobolevOn E s T →L[ℝ] (T →ᵇ ℝ)` is a compact
operator. -/
theorem isCompactOperator_toBCFCLM {s : ℝ} {T : Set E} (hT_bd : Bornology.IsBounded T)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    IsCompactOperator (toBCFCLM (E := E) (s := s) T) := by
  set r : ℝ := ((Module.finrank ℝ E : ℝ) / 2 + s) / 2
  have hs : (Module.finrank ℝ E : ℝ) / 2 < s := Fact.out
  have hr : (Module.finrank ℝ E : ℝ) / 2 < r := by dsimp [r]; linarith
  have hrs : r < s := by dsimp [r]; linarith
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < r) := ⟨hr⟩
  have heq : (toBCFCLM (E := E) (s := s) T : RealFracSobolevOn E s T → (T →ᵇ ℝ)) =
      (toBCFCLM (E := E) (s := r) T) ∘ (embCLM (E := E) (r := r) (s := s) T hrs.le) := by
    ext u x
    simp
  rw [heq]
  exact (isCompactOperator_embCLM hT_bd hrs).clm_comp (toBCFCLM (E := E) (s := r) T)

/-- **Compactness of the continuous-map restriction embedding `toContinuousMapCLM`**: on any
compact set `T ⊆ E` and `dim E / 2 < s`,
`toContinuousMapCLM hTc : RealFracSobolevOn E s T →L[ℝ] C(T, ℝ)` is a compact operator. -/
theorem isCompactOperator_toContinuousMapCLM {s : ℝ} {T : Set E} (hTc : IsCompact T)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    IsCompactOperator (toContinuousMapCLM (E := E) (s := s) hTc) := by
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have heq : (toContinuousMapCLM (E := E) (s := s) hTc :
        RealFracSobolevOn E s T → C(T, ℝ)) =
      ((ContinuousMap.linearIsometryBoundedOfCompact T ℝ ℝ).symm.toLinearIsometry
        |>.toContinuousLinearMap) ∘ (toBCFCLM (E := E) (s := s) T) := by
    ext u x
    rfl
  rw [heq]
  exact (isCompactOperator_toBCFCLM hTc.isBounded).clm_comp _

private lemma exists_subseq_tendsto_of_isCompactOperator {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) {u : ℕ → X} {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (y₀ : Y) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 y₀) := by
  have hbd : Bornology.IsBounded (Set.range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hu n⟩
  have hcomp : IsCompact (closure (T '' Set.range u)) :=
    hT.isCompact_closure_image_of_bounded hbd
  obtain ⟨y₀, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq fun n ↦ subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩
  exact ⟨y₀, φ, hφ, hlim⟩

/-- Sequential compactness of `embCLM` on any bounded set `T ⊆ E` for `dim E / 2 < r < s`. -/
theorem exists_subseq_tendsto_embCLM_of_bounded {r s : ℝ} {T : Set E}
    (hT_bd : Bornology.IsBounded T) (hrs : r < s)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : ℕ → RealFracSobolevOn E s T) {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v : RealFracSobolevOn E r T) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ embCLM (E := E) (r := r) (s := s) T hrs.le (u (φ k))) atTop (𝓝 v) :=
  exists_subseq_tendsto_of_isCompactOperator (isCompactOperator_embCLM hT_bd hrs) hu

/-- Sequential compactness of `toLpCLM` on any bounded measurable set `T ⊆ E` for
`dim E / 2 < s`. -/
theorem exists_subseq_tendsto_toLpCLM_of_bounded {s : ℝ} {T : Set E}
    (hT_bd : Bornology.IsBounded T) (hTm : MeasurableSet T)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : ℕ → RealFracSobolevOn E s T) {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v : Lp ℝ 2 (volume.restrict T)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toLpCLM (E := E) (s := s) hTm (u (φ k))) atTop (𝓝 v) :=
  exists_subseq_tendsto_of_isCompactOperator (isCompactOperator_toLpCLM hT_bd hTm) hu

/-- Sequential compactness of `toBCFCLM` in `T →ᵇ ℝ` on any bounded set `T ⊆ E` for
`dim E / 2 < s`. -/
theorem exists_subseq_tendsto_toBCFCLM_of_bounded {s : ℝ} {T : Set E}
    (hT_bd : Bornology.IsBounded T) [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : ℕ → RealFracSobolevOn E s T) {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (g : T →ᵇ ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toBCFCLM (E := E) (s := s) T (u (φ k))) atTop (𝓝 g) :=
  exists_subseq_tendsto_of_isCompactOperator (isCompactOperator_toBCFCLM hT_bd) hu

/-- Uniform sequential compactness on any bounded set `T ⊆ E` for `dim E / 2 < s`: every
norm-bounded sequence in `RealFracSobolevOn E s T` has a subsequence converging uniformly on `T`
to a bounded continuous function. -/
theorem exists_subseq_tendstoUniformly_of_bounded {s : ℝ} {T : Set E}
    (hT_bd : Bornology.IsBounded T) [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : ℕ → RealFracSobolevOn E s T) {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (g : T →ᵇ ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformly (fun k (x : T) ↦ u (φ k) x) g atTop := by
  obtain ⟨g, φ, hφ, hlim⟩ := exists_subseq_tendsto_toBCFCLM_of_bounded hT_bd u hu
  refine ⟨g, φ, hφ, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine eventually_atTop.mpr ⟨N, fun k hk x ↦ ?_⟩
  rw [dist_comm]
  have hdist : dist (u (φ k) x) (g x) ≤
      dist (toBCFCLM (E := E) (s := s) T (u (φ k))) g := by
    simpa only [toBCFCLM_apply] using BoundedContinuousFunction.dist_coe_le_dist
      (f := toBCFCLM (E := E) (s := s) T (u (φ k))) (g := g) x
  exact hdist.trans_lt (hN k hk)

/-- Sequential compactness in `C(T, ℝ)` on any compact set `T ⊆ E` for `dim E / 2 < s`. -/
theorem exists_subseq_tendsto_continuousMap_of_bounded {s : ℝ} {T : Set E} (hTc : IsCompact T)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : ℕ → RealFracSobolevOn E s T) {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (g : C(T, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toContinuousMapCLM (E := E) (s := s) hTc (u (φ k))) atTop (𝓝 g) := by
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  exact exists_subseq_tendsto_of_isCompactOperator (isCompactOperator_toContinuousMapCLM hTc) hu

end RestrictionCompactness

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Positive compactness witness on `[-1, 1]`**: for `s = 5/8` and `r = 9/16`, all four
restriction embeddings (`toBCFCLM`, `toContinuousMapCLM`, `toLpCLM`, `embCLM`) are nonzero compact
operators on `RealFracSobolevOn ℝ (5/8) [-1, 1]`, witnessed by both the constant function `1` and
the nondifferentiable `3/4`-Hölder function `x ↦ |x| ^ (3/4)`. -/
theorem exists_nonzero_compact_witness_Icc :
    let : Fact ((Module.finrank ℝ ℝ : ℝ) / 2 < (5 / 8 : ℝ)) := ⟨by simp; norm_num⟩
    let : Fact ((Module.finrank ℝ ℝ : ℝ) / 2 < (9 / 16 : ℝ)) := ⟨by simp; norm_num⟩
    let T : Set ℝ := Set.Icc (-1 : ℝ) 1
    IsCompactOperator (toBCFCLM (E := ℝ) (s := 5 / 8) T) ∧
      IsCompactOperator (toContinuousMapCLM (E := ℝ) (s := 5 / 8)
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) ∧
      IsCompactOperator (toLpCLM (E := ℝ) (s := 5 / 8)
        (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))) ∧
      IsCompactOperator (embCLM (E := ℝ) (r := 9 / 16) (s := 5 / 8) T (by norm_num)) ∧
      ∃ u₁ u₂ : RealFracSobolevOn ℝ (5 / 8) T,
        u₁ ≠ 0 ∧ (∀ x, toContinuousMapCLM (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) u₁ x = 1) ∧
          toLpCLM (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) u₁ ≠ 0 ∧
          embCLM (E := ℝ) (r := 9 / 16) (s := 5 / 8) T (by norm_num) u₁ ≠ 0 ∧
          u₂ ≠ 0 ∧ (∀ x, toContinuousMapCLM (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) u₂ x =
            |x.1| ^ (3 / 4 : ℝ)) ∧
          ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x| ^ (3 / 4 : ℝ)) 0 := by
  let : Fact ((Module.finrank ℝ ℝ : ℝ) / 2 < (5 / 8 : ℝ)) := ⟨by simp; norm_num⟩
  let : Fact ((Module.finrank ℝ ℝ : ℝ) / 2 < (9 / 16 : ℝ)) := ⟨by simp; norm_num⟩
  let T : Set ℝ := Set.Icc (-1 : ℝ) 1
  refine ⟨isCompactOperator_toBCFCLM (isBounded_Icc (-1 : ℝ) 1),
    isCompactOperator_toContinuousMapCLM (isCompact_Icc (a := (-1 : ℝ)) (b := 1)),
    isCompactOperator_toLpCLM (isBounded_Icc (-1 : ℝ) 1)
      (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)),
    isCompactOperator_embCLM (isBounded_Icc (-1 : ℝ) 1) (by norm_num), ?_⟩
  obtain ⟨u₁, hu₁_ne, hu₁_eq⟩ := exists_nonzero_const_one (E := ℝ) (s := 5 / 8)
    (isBounded_Icc (-1 : ℝ) 1) ⟨0, by norm_num, by norm_num⟩
  obtain ⟨u₂, hu₂_ne, hu₂_eq, hu₂_nd⟩ := exists_holder_nonDifferentiable_mem
  refine ⟨u₁, u₂, hu₁_ne, fun x ↦ by simpa using hu₁_eq x, ?_, ?_,
    hu₂_ne, fun x ↦ by simpa using hu₂_eq x, hu₂_nd⟩
  · intro h0
    have hae_toLp :
        (toLpCLM (E := ℝ) (s := 5 / 8) measurableSet_Icc u₁ : ℝ → ℝ) =ᵐ[volume.restrict T]
          (minNormExtCLM T u₁).toSobolev.toLp := by
      conv_lhs => rw [← mkCLM_minNormExtCLM T u₁]
      exact toLpCLM_mk_ae measurableSet_Icc (minNormExtCLM T u₁)
    have hae_rep : (minNormExtCLM T u₁).toSobolev.toLp =ᵐ[volume]
        (minNormExtCLM T u₁ : ℝ → ℝ) := by
      have hae0 := RealFracSobolev.toLp_ae_eq_toZeroAtInftyCLM
        (Fact.out : (Module.finrank ℝ ℝ : ℝ) / 2 < 5 / 8) (minNormExtCLM T u₁).toSobolev
      filter_upwards [hae0] with x hx
      rw [hx, RealFracSobolevRKHS.coe_apply]
    have hae_one : ((0 : Lp ℝ 2 (volume.restrict T)) : ℝ → ℝ) =ᵐ[volume.restrict T]
        fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [hae_toLp, ae_restrict_of_ae hae_rep,
        ae_restrict_mem measurableSet_Icc] with x hx1 hx2 hxT
      rw [← h0, hx1, hx2, minNormExtCLM_apply T u₁ ⟨x, hxT⟩, hu₁_eq ⟨x, hxT⟩]
    have hzero_ae : ∀ᵐ x ∂(volume.restrict T), (0 : ℝ) = 1 := by
      filter_upwards [hae_one, Lp.coeFn_zero ℝ 2 (volume.restrict T)] with x hx1 hx0
      exact hx0.symm.trans hx1
    have hmeas : volume T ≠ 0 := by
      rw [Real.volume_Icc]
      norm_num
    have hnull : volume.restrict T Set.univ = 0 := by
      simpa using ae_iff.mp hzero_ae
    rw [Measure.restrict_apply_univ] at hnull
    exact hmeas hnull
  · intro h0
    have h1 := congrArg (fun v : RealFracSobolevOn ℝ (9 / 16) T ↦ v ⟨0, by norm_num, by norm_num⟩)
      h0
    rw [embCLM_apply, hu₁_eq ⟨0, by norm_num, by norm_num⟩, RKHS.coe_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1

private lemma exists_translated_bump_seq [Nontrivial E] (s : ℝ)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    ∃ (M : ℝ) (u : ℕ → RealFracSobolevOn E s Set.univ) (e : E),
      0 < M ∧ ‖e‖ = 1 ∧ (∀ n, ‖u n‖ ≤ M) ∧
      (∀ m n : ℕ, u n ⟨(m : ℝ) • e, trivial⟩ = if m = n then 1 else 0) ∧
      ∀ n x, u n ⟨x, trivial⟩ =
        if ‖x - (n : ℝ) • e‖ ≤ 1 / 4 then 1 else
          (if 1 / 2 ≤ ‖x - (n : ℝ) • e‖ then 0 else u n ⟨x, trivial⟩) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let e : E := ‖x₀‖⁻¹ • x₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  let φ : ContDiffBump (0 : E) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hs0 : 0 ≤ s := by
    have hs : (Module.finrank ℝ E : ℝ) / 2 < s := Fact.out
    have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  let f₀ : RealFracSobolev E s := RealFracSobolev.ofCompactSupport φ.contDiff φ.hasCompactSupport
  let g : ℕ → E → ℝ := fun n x ↦ φ (x - (n : ℝ) • e)
  have hg_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g n) :=
    φ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hg_cs (n : ℕ) : HasCompactSupport (g n) :=
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight ((n : ℝ) • e))
  let f : ℕ → RealFracSobolev E s := fun n ↦ RealFracSobolev.ofCompactSupport (hg_cd n) (hg_cs n)
  let M : ℝ := Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖f₀.toBessel‖ + 1
  have hM_pos : 0 < M := by positivity
  have hf_norm (n : ℕ) : ‖f n‖ ≤ M := by
    have hbes_eq : ‖(f n).toBessel‖ = ‖f₀.toBessel‖ := by
      have hn1 : eLpNorm ((𝓕 (f n).toBessel.toLp : Lp ℂ 2 volume) : E → ℂ) 2 volume =
          eLpNorm (fun ξ : E ↦ ‖(𝓕 (f n).toBessel.toLp : Lp ℂ 2 volume) ξ‖) 2 volume := by
        rw [eLpNorm_norm]
        exact Lp.aestronglyMeasurable _
      have hn2 : eLpNorm ((𝓕 f₀.toBessel.toLp : Lp ℂ 2 volume) : E → ℂ) 2 volume =
          eLpNorm (fun ξ : E ↦ ‖(𝓕 f₀.toBessel.toLp : Lp ℂ 2 volume) ξ‖) 2 volume := by
        rw [eLpNorm_norm]
        exact Lp.aestronglyMeasurable _
      rw [← BesselPotentialSpace.norm_fourier_toLp_eq,
        ← BesselPotentialSpace.norm_fourier_toLp_eq, Lp.norm_def, Lp.norm_def, hn1, hn2]
      congr 1
      refine eLpNorm_congr_ae ?_
      have hg_int (h : E → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hcs : HasCompactSupport h) :
          Integrable (fun x : E ↦ (h x : ℂ)) volume :=
        (Complex.continuous_ofReal.comp hc.continuous).integrable_of_hasCompactSupport
          (hcs.comp_left Complex.ofReal_zero)
      have hg_m2 (h : E → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hcs : HasCompactSupport h) :
          MemLp (fun x : E ↦ (h x : ℂ)) 2 volume :=
        (Complex.continuous_ofReal.comp hc.continuous).memLp_of_hasCompactSupport
          (hcs.comp_left Complex.ofReal_zero)
      have hcomp_eq (h : E → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hcs : HasCompactSupport h) :
          Complex.ofRealCLM.compLp (RealFracSobolev.ofCompactSupport (s := s) hc hcs).toLp =
            (hg_m2 h hc hcs).toLp _ := Lp.ext <| by
        filter_upwards [Complex.ofRealCLM.coeFn_compLp _,
          RealFracSobolev.ofCompactSupport_toLp_ae (s := s) hc hcs,
          (hg_m2 h hc hcs).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, h3]; rfl
      have hf_n := Integrable.coeFn_fourier_toLp (hg_int (g n) (hg_cd n) (hg_cs n))
        (hg_m2 (g n) (hg_cd n) (hg_cs n))
      have hf_0 := Integrable.coeFn_fourier_toLp (hg_int φ φ.contDiff φ.hasCompactSupport)
        (hg_m2 φ φ.contDiff φ.hasCompactSupport)
      rw [← hcomp_eq (g n) (hg_cd n) (hg_cs n)] at hf_n
      rw [← hcomp_eq φ φ.contDiff φ.hasCompactSupport] at hf_0
      filter_upwards [RealFracSobolev.fourier_toBessel_toLp_ae (f n),
        RealFracSobolev.fourier_toBessel_toLp_ae f₀, hf_n, hf_0] with ξ h1 h2 h3 h4
      rw [h1, h2, RealFracSobolev.fourierLp_def, RealFracSobolev.fourierLp_def, h3, h4,
        norm_smul, norm_smul]
      congr 1
      have hshift : 𝓕 (fun x : E ↦ (g n x : ℂ)) ξ =
          Real.fourierChar ⟪-((n : ℝ) • e), ξ⟫_ℝ • 𝓕 (fun x : E ↦ (φ x : ℂ)) ξ := by
        have hfn : (fun x : E ↦ (g n x : ℂ)) =
            (fun x : E ↦ (φ x : ℂ)) ∘ fun x : E ↦ x + (-((n : ℝ) • e)) := by
          ext x; simp [g, sub_eq_add_neg]
        conv_lhs => rw [hfn]
        rw [Real.fourier_eq, Real.fourier_eq]
        exact congrFun
          (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
            (innerₗ E) (fun x : E ↦ (φ x : ℂ)) (-((n : ℝ) • e))) ξ
      rw [hshift, Circle.norm_smul]
    calc ‖f n‖ ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖(f n).toBessel‖ :=
          RealFracSobolev.norm_le_norm_toBessel hs0 (f n)
      _ = Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖f₀.toBessel‖ := by rw [hbes_eq]
      _ ≤ M := by dsimp [M]; linarith
  let u : ℕ → RealFracSobolevOn E s Set.univ :=
    fun n ↦ mkCLM Set.univ (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s (f n))
  refine ⟨M, u, e, hM_pos, he_norm, fun n ↦ ?_, fun m n ↦ ?_, fun n x ↦ ?_⟩
  · dsimp [u]
    rw [mkCLM_def]
    refine ((RKHS.pullbackKer (RealFracSobolevRKHS E s)
      (Subtype.val : Set.univ → E)).mkQL.le_opNorm _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_mkQL_le _)).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact hf_norm n
  · dsimp [u, f]
    rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply,
      RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
      RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
    dsimp [g]
    by_cases hmn : m = n
    · subst hmn
      simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))]
    · simp only [hmn, ↓reduceIte]
      refine φ.zero_of_le_dist ?_
      rw [dist_zero_right, ← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs]
      have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
        have hne : (m : ℤ) ≠ n := by exact_mod_cast hmn
        have habs : (1 : ℤ) ≤ |(m : ℤ) - n| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast habs
      change (1 / 2 : ℝ) ≤ |(m : ℝ) - (n : ℝ)|
      linarith
  · by_cases h1 : ‖x - (n : ℝ) • e‖ ≤ 1 / 4
    · simp only [h1, ↓reduceIte]
      dsimp [u, f]
      rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply,
        RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
        RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
      exact φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h1)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 1 / 2 ≤ ‖x - (n : ℝ) • e‖
      · simp only [h2, ↓reduceIte]
        dsimp [u, f]
        rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply,
          RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
          RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
        refine φ.zero_of_le_dist ?_
        rw [dist_zero_right]
        exact h2
      · simp only [h2, ↓reduceIte]

/-- **Sharpness of boundedness for `toBCFCLM`**: whenever `[Nontrivial E]` (`1 ≤ dim E`) and
`dim E / 2 < s`, the embedding `toBCFCLM Set.univ` is not a compact operator. -/
theorem not_isCompactOperator_toBCFCLM_univ [Nontrivial E] (s : ℝ)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    ¬ IsCompactOperator (toBCFCLM (E := E) (s := s) Set.univ) := by
  intro hcomp
  obtain ⟨M, u, e, _, _, hu_norm, hu_eval, _⟩ := exists_translated_bump_seq (E := E) s
  have hbd : Bornology.IsBounded (Set.range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hu_norm n⟩
  have hk : IsCompact (closure (toBCFCLM (E := E) (s := s) Set.univ '' Set.range u)) :=
    hcomp.isCompact_closure_image_of_bounded hbd
  obtain ⟨_, -, φ, hφ, hlim⟩ :=
    hk.tendsto_subseq fun n ↦ subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩
  have hcauchy : CauchySeq (fun k ↦ toBCFCLM (E := E) (s := s) Set.univ (u (φ k))) :=
    hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy 1 zero_lt_one
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  have hdist : (1 : ℝ) ≤ dist (toBCFCLM (E := E) (s := s) Set.univ (u (φ N)))
      (toBCFCLM (E := E) (s := s) Set.univ (u (φ (N + 1)))) := by
    have hcoe := BoundedContinuousFunction.dist_coe_le_dist
      (f := toBCFCLM (E := E) (s := s) Set.univ (u (φ N)))
      (g := toBCFCLM (E := E) (s := s) Set.univ (u (φ (N + 1))))
      ⟨(φ N : ℝ) • e, trivial⟩
    rw [toBCFCLM_apply, toBCFCLM_apply, hu_eval (φ N) (φ N), hu_eval (φ N) (φ (N + 1)),
      Real.dist_eq] at hcoe
    simpa [hne] using hcoe
  linarith

/-- **Sharpness of boundedness for `embCLM`**: whenever `[Nontrivial E]` (`1 ≤ dim E`) and
`dim E / 2 < r ≤ s`, the embedding `embCLM Set.univ hrs` is not a compact operator. -/
theorem not_isCompactOperator_embCLM_univ [Nontrivial E] {r s : ℝ} (hrs : r ≤ s)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    ¬ IsCompactOperator (embCLM (E := E) (r := r) (s := s) Set.univ hrs) := by
  intro hcomp
  have hbcf : IsCompactOperator (toBCFCLM (E := E) (s := s) Set.univ) := by
    have heq : (toBCFCLM (E := E) (s := s) Set.univ :
          RealFracSobolevOn E s Set.univ → (Set.univ →ᵇ ℝ)) =
        (toBCFCLM (E := E) (s := r) Set.univ) ∘
          (embCLM (E := E) (r := r) (s := s) Set.univ hrs) := by
      ext u x
      simp
    rw [heq]
    exact hcomp.clm_comp (toBCFCLM (E := E) (s := r) Set.univ)
  exact not_isCompactOperator_toBCFCLM_univ s hbcf

/-- **Sharpness of boundedness for `toLpCLM`**: whenever `[Nontrivial E]` (`1 ≤ dim E`) and
`dim E / 2 < s`, the embedding `toLpCLM MeasurableSet.univ` is not a compact operator. -/
theorem not_isCompactOperator_toLpCLM_univ [Nontrivial E] (s : ℝ)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    ¬ IsCompactOperator (toLpCLM (E := E) (s := s) MeasurableSet.univ) := by
  intro hcomp
  obtain ⟨M, u, e, _, he_norm, hu_norm, _, hu_bump⟩ := exists_translated_bump_seq (E := E) s
  have hbd : Bornology.IsBounded (Set.range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hu_norm n⟩
  have hk : IsCompact (closure (toLpCLM (E := E) (s := s) MeasurableSet.univ '' Set.range u)) :=
    hcomp.isCompact_closure_image_of_bounded hbd
  obtain ⟨_, -, φ, hφ, hlim⟩ :=
    hk.tendsto_subseq fun n ↦ subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩
  have hvol_pos : 0 < volume.real (Metric.ball (0 : E) (1 / 4)) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by norm_num)).ne'
      measure_ball_lt_top.ne
  let c : ℝ := Real.sqrt (volume.real (Metric.ball (0 : E) (1 / 4)))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hvol_pos
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq c hc_pos
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  let zN : E := (φ N : ℝ) • e
  let zM : E := (φ (N + 1) : ℝ) • e
  let B : Set E := Metric.ball zN (1 / 4)
  have h_ae (k : ℕ) :
      (toLpCLM (E := E) (s := s) MeasurableSet.univ (u k) : E → ℝ) =ᵐ[volume]
        fun x ↦ u k ⟨x, trivial⟩ := by
    have hae_mk :=
      toLpCLM_mk_ae (E := E) (s := s) MeasurableSet.univ (minNormExtCLM Set.univ (u k))
    rw [mkCLM_minNormExtCLM] at hae_mk
    have hae_mk' :
        (toLpCLM (E := E) (s := s) MeasurableSet.univ (u k) : E → ℝ) =ᵐ[volume]
          (minNormExtCLM Set.univ (u k)).toSobolev.toLp := by
      simpa only [Measure.restrict_univ] using hae_mk
    have hae_rep := RealFracSobolev.toLp_ae_eq_toZeroAtInftyCLM
      (Fact.out : (Module.finrank ℝ E : ℝ) / 2 < s) (minNormExtCLM Set.univ (u k)).toSobolev
    filter_upwards [hae_mk', hae_rep] with x hx1 hx2
    rw [hx1, hx2, ← RealFracSobolevRKHS.coe_apply, minNormExtCLM_apply Set.univ (u k) ⟨x, trivial⟩]
  have hsub_ae :
      (fun x : E ↦ (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) x -
        toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))) x) ^ 2) =ᵐ[volume]
        fun x : E ↦ (u (φ N) ⟨x, trivial⟩ - u (φ (N + 1)) ⟨x, trivial⟩) ^ 2 := by
    filter_upwards [h_ae (φ N), h_ae (φ (N + 1))] with x h1 h2
    rw [h1, h2]
  have hsub_lp :
      ((toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) -
        toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))) :
          Lp ℝ 2 (volume.restrict Set.univ)) : E → ℝ) =ᵐ[volume]
        ((toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) : E → ℝ) -
          (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))) : E → ℝ)) := by
    simpa only [Measure.restrict_univ] using Lp.coeFn_sub
      (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)))
      (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))))
  have hint_diff : Integrable (fun x : E ↦
      (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) x -
        toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))) x) ^ 2) volume := by
    have hm : Integrable (fun x : E ↦
        ‖(toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) -
          toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1)))) x‖ ^ 2) volume := by
      simpa only [Measure.restrict_univ] using
        (Lp.memLp (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) -
          toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))))).integrable_norm_pow
          two_ne_zero
    refine hm.congr ?_
    filter_upwards [hsub_lp] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have hnorm_sq_eq :
      dist (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)))
        (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1)))) ^ 2 =
        ∫ x : E, (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) x -
          toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))) x) ^ 2 := by
    rw [dist_eq_norm]
    have hre := L2.inner_def (𝕜 := ℝ)
      (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) -
        toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))))
      (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) -
        toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))))
    rw [real_inner_self_eq_norm_sq, setIntegral_univ] at hre
    rw [hre]
    refine integral_congr_ae ?_
    filter_upwards [hsub_lp] with x hx
    rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, ← sq]
  have hB_lb : volume.real B ≤
      ∫ x : E, (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) x -
        toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))) x) ^ 2 := by
    have h1 : volume.real B = ∫ _ in B, (1 : ℝ) := by simp
    have h2 : ∫ _ in B, (1 : ℝ) ≤ ∫ x in B,
        (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)) x -
          toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1))) x) ^ 2 := by
      refine integral_mono_ae (integrableOn_const (measure_ball_lt_top.ne))
        hint_diff.integrableOn ?_
      filter_upwards [ae_restrict_of_ae hsub_ae,
        ae_restrict_mem measurableSet_ball] with x hx_eq hxB
      rw [hx_eq]
      have hx_le : ‖x - zN‖ ≤ 1 / 4 := (dist_eq_norm x zN ▸ mem_ball.mp hxB).le
      have hx_ge : 1 / 2 ≤ ‖x - zM‖ := by
        have hzm : (1 : ℝ) ≤ ‖zN - zM‖ := by
          change 1 ≤ ‖(φ N : ℝ) • e - (φ (N + 1) : ℝ) • e‖
          rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs]
          have hne_z : (φ N : ℤ) ≠ φ (N + 1) := by exact_mod_cast hne
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_z)
        have htri : ‖zN - zM‖ ≤ ‖x - zN‖ + ‖x - zM‖ := by
          calc ‖zN - zM‖ = ‖(x - zM) - (x - zN)‖ := by congr 1; abel
            _ ≤ ‖x - zM‖ + ‖x - zN‖ := norm_sub_le _ _
            _ = ‖x - zN‖ + ‖x - zM‖ := add_comm _ _
        linarith
      have huN := hu_bump (φ N) x
      have huM := hu_bump (φ (N + 1)) x
      change u (φ N) ⟨x, trivial⟩ = _ at huN
      dsimp only [zN] at hx_le
      simp only [hx_le, ↓reduceIte] at huN
      have hM_not : ¬ ‖x - zM‖ ≤ 1 / 4 := by linarith
      dsimp only [zM] at hM_not hx_ge
      change u (φ (N + 1)) ⟨x, trivial⟩ = _ at huM
      simp only [hM_not, ↓reduceIte, hx_ge] at huM
      rw [huN, huM, sub_zero, one_pow]
    exact h1.trans_le
      (h2.trans (setIntegral_le_integral hint_diff (.of_forall fun _ ↦ sq_nonneg _)))
  have hB_eq : volume.real B = volume.real (Metric.ball (0 : E) (1 / 4)) := by
    have hpre : B = (fun x : E ↦ x - zN) ⁻¹' Metric.ball (0 : E) (1 / 4) := by
      ext x; simp [B, Metric.mem_ball, dist_eq_norm]
    rw [Measure.real_def, Measure.real_def, hpre,
      (measurePreserving_sub_right volume zN).measure_preimage
        measurableSet_ball.nullMeasurableSet]
  have hdist_ge : c ≤ dist (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ N)))
      (toLpCLM (E := E) (s := s) MeasurableSet.univ (u (φ (N + 1)))) := by
    refine (Real.sqrt_le_sqrt (hB_eq ▸ hB_lb.trans_eq hnorm_sq_eq.symm)).trans_eq ?_
    exact Real.sqrt_sq dist_nonneg
  dsimp only [Function.comp_apply] at hlt
  linarith

/-- **Sharpness of `r < s` for `embCLM`**: whenever `[Nontrivial E]` (`1 ≤ dim E`),
`dim E / 2 < s`, and `T : Set E` has nonempty interior, the identity embedding
`embCLM T (le_rfl : s ≤ s)` is not a compact operator. -/
theorem not_isCompactOperator_embCLM_self [Nontrivial E] {s : ℝ} {T : Set E}
    (hT_int : (interior T).Nonempty) [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    ¬ IsCompactOperator (embCLM (E := E) (r := s) (s := s) T le_rfl) := by
  intro hcomp
  have hid_eq : (embCLM (E := E) (r := s) (s := s) T le_rfl :
        RealFracSobolevOn E s T → RealFracSobolevOn E s T) = id := by
    ext u x
    simp
  have hid_comp : IsCompactOperator (id : RealFracSobolevOn E s T → RealFracSobolevOn E s T) :=
    hid_eq ▸ hcomp
  have hball_comp : IsCompact (Metric.closedBall (0 : RealFracSobolevOn E s T) 1) := by
    have hc := (isCompactOperator_iff_isCompact_closure_image_closedBall
      (LinearMap.id : RealFracSobolevOn E s T →ₗ[ℝ] RealFracSobolevOn E s T) zero_lt_one).mp
      hid_comp
    simpa [LinearMap.id_coe, Set.image_id, isClosed_closedBall.closure_eq] using hc
  have hfin : FiniteDimensional ℝ (RealFracSobolevOn E s T) :=
    FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one hball_comp
  set N : ℕ := Module.finrank ℝ (RealFracSobolevOn E s T)
  obtain ⟨x₀, hx₀⟩ := hT_int
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : E := ‖v₀‖⁻¹ • v₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  let r₀ : ℝ := δ / (4 * ((N : ℝ) + 1))
  have hr₀_pos : 0 < r₀ := by positivity
  let p : Fin (N + 1) → E := fun k ↦ x₀ + (((k : ℝ) * (2 * r₀)) • e)
  have hp_mem (k : Fin (N + 1)) : p k ∈ T := by
    apply interior_subset
    apply hδ_ball
    rw [Metric.mem_ball, dist_eq_norm, show p k - x₀ = ((k : ℝ) * (2 * r₀)) • e by simp [p],
      norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
    calc (k : ℝ) * (2 * r₀) ≤ (N : ℝ) * (2 * r₀) := by gcongr
      _ < ((N : ℝ) + 1) * (2 * (δ / (4 * ((N : ℝ) + 1)))) := by
          refine mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = δ / 2 := by
          have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hN1]
          norm_num
      _ < δ := half_lt_self hδ_pos
  let φ : Fin (N + 1) → ContDiffBump (0 : E) := fun _ ↦
    { rIn := r₀ / 2, rOut := r₀, rIn_pos := half_pos hr₀_pos, rIn_lt_rOut := half_lt_self hr₀_pos }
  let g : Fin (N + 1) → E → ℝ := fun k x ↦ φ k (x - p k)
  have hg_cd (k : Fin (N + 1)) : ContDiff ℝ (⊤ : ℕ∞) (g k) :=
    (φ k).contDiff.comp (contDiff_id.sub contDiff_const)
  have hg_cs (k : Fin (N + 1)) : HasCompactSupport (g k) :=
    (φ k).hasCompactSupport.comp_homeomorph (Homeomorph.subRight (p k))
  let u : Fin (N + 1) → RealFracSobolevOn E s T := fun k ↦
    mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s
      (RealFracSobolev.ofCompactSupport (hg_cd k) (hg_cs k)))
  have hu_eval (j k : Fin (N + 1)) : u k ⟨p j, hp_mem j⟩ = if j = k then 1 else 0 := by
    dsimp [u]
    rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply,
      RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
      RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
    dsimp [g]
    by_cases hjk : j = k
    · subst hjk
      simp [(φ j).one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    · simp only [hjk, ↓reduceIte]
      refine (φ k).zero_of_le_dist ?_
      rw [dist_zero_right]
      have hdiff_eq : p j - p k = (((j : ℝ) - (k : ℝ)) * (2 * r₀)) • e := by
        dsimp [p]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        ring_nf
      rw [hdiff_eq, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * r₀)]
      have hjk_int : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
        have hne : (j : ℤ) ≠ k := by exact_mod_cast Fin.val_ne_of_ne hjk
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      change r₀ ≤ |(j : ℝ) - (k : ℝ)| * (2 * r₀)
      nlinarith
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congrArg (fun v : RealFracSobolevOn E s T ↦ v ⟨p k, hp_mem k⟩) hc
    rw [RKHS.coe_zero, Pi.zero_apply] at h0
    have hsum : (∑ i : Fin (N + 1), c i • u i) ⟨p k, hp_mem k⟩ = c k := by
      have hcoe (F : Finset (Fin (N + 1))) :
          (∑ i ∈ F, c i • u i : RealFracSobolevOn E s T) ⟨p k, hp_mem k⟩ =
            ∑ i ∈ F, c i * u i ⟨p k, hp_mem k⟩ := by
        classical
        induction F using Finset.induction_on with
        | empty => simp
        | insert i s' hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, RKHS.coe_add, Pi.add_apply,
              RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
      rw [hcoe Finset.univ]
      simp [hu_eval]
    linarith
  have hle := hu_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

end Witnesses

end TauCeti.RealFracSobolevOn
