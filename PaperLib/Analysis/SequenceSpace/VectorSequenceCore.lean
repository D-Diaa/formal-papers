/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.KoetheDual

/-!
# Vector-Valued Strong, Weak, and Weak-* Sequence Spaces

Core definitions, algebraic structure, operator/coordinate norms, completeness, finite-support
embeddings, and section truncations for the vector-valued strong sequence space
`SequenceSpace.StrongSeqSpace`, weak sequence space `SequenceSpace.WeakSeqSpace`, and weak-*
sequence space `SequenceSpace.WeakStarSeqSpace` associated to a sequence space `(E, ι)` and a
normed space `X`.

## Main declarations

* **Strong vector sequence space $\lambda^s(X)$**: `SequenceSpace.StrongSeqSpace`,
  `SequenceSpace.StrongSeqSpace.normElem`, `SequenceSpace.StrongSeqSpace.ι_normElem`,
  `SequenceSpace.StrongSeqSpace.instNormedAddCommGroup`,
  `SequenceSpace.StrongSeqSpace.instNormedSpace`, `SequenceSpace.StrongSeqSpace.instCompleteSpace`,
  `SequenceSpace.StrongSeqSpace.norm_def`, `SequenceSpace.StrongSeqSpace.ofFin`,
  `SequenceSpace.StrongSeqSpace.prefixSeq`, `SequenceSpace.StrongSeqSpace.prefix_norm_le`,
  `SequenceSpace.StrongSeqSpace.tendsto_prefix`,
  `SequenceSpace.StrongSeqSpace.tendsto_prefix_norm`.
* **Weak vector sequence space $\lambda^w(X)$**: `SequenceSpace.WeakSeqSpace`,
  `SequenceSpace.WeakSeqSpace.evalCLM`, `SequenceSpace.WeakSeqSpace.ι_evalCLM`,
  `SequenceSpace.WeakSeqSpace.instNormedAddCommGroup`,
  `SequenceSpace.WeakSeqSpace.instNormedSpace`, `SequenceSpace.WeakSeqSpace.instCompleteSpace`,
  `SequenceSpace.WeakSeqSpace.norm_def`, `SequenceSpace.WeakSeqSpace.norm_eval_le`,
  `SequenceSpace.WeakSeqSpace.ofFin`, `SequenceSpace.WeakSeqSpace.prefixSeq`,
  `SequenceSpace.WeakSeqSpace.prefix_norm_le`.
* **Weak-* vector sequence space $\lambda^{w^*}(X^*)$**: `SequenceSpace.WeakStarSeqSpace`,
  `SequenceSpace.WeakStarSeqSpace.evalCLM`, `SequenceSpace.WeakStarSeqSpace.ι_evalCLM`,
  `SequenceSpace.WeakStarSeqSpace.instNormedAddCommGroup`,
  `SequenceSpace.WeakStarSeqSpace.instNormedSpace`,
  `SequenceSpace.WeakStarSeqSpace.instCompleteSpace`, `SequenceSpace.WeakStarSeqSpace.norm_def`,
  `SequenceSpace.WeakStarSeqSpace.norm_eval_le`, `SequenceSpace.WeakStarSeqSpace.ofFin`,
  `SequenceSpace.WeakStarSeqSpace.prefixSeq`, `SequenceSpace.WeakStarSeqSpace.prefix_norm_le`,
  `SequenceSpace.WeakStarSeqSpace.singleFunctional`,
  `SequenceSpace.WeakStarSeqSpace.norm_singleFunctional`.
-/

public section

open Filter Topology

namespace SequenceSpace

/-! ### Private shared helpers -/

private theorem unitSeq_ne' {𝕜 : Type*} [Semiring 𝕜] {n k : ℕ} (h : k ≠ n) :
    (unitSeq n : ℕ → 𝕜) k = 0 := unitSeq_ne h

private theorem sum_fin_unitVec_apply {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (hSpan : HasFinSpanSeq ι) {n : ℕ} (α : Fin n → 𝕜) (k : ℕ) :
    ι (∑ j : Fin n, α j • hSpan.unitVec j.1) k = if hk : k < n then α ⟨k, hk⟩ else 0 := by
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul]
  by_cases hk : k < n
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hjk; rw [unitSeq_ne' (fun h : k = j.1 ↦ hjk (Fin.ext h.symm)), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk, Finset.sum_eq_zero]
    intro j _; have hj := j.2; rw [unitSeq_ne' (by omega), mul_zero]

private noncomputable def closedGraphSeqCLM {𝕜 E Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hBK : IsBKSpace ι) (u : ℕ → Z) (eval : Y → Z → 𝕜)
    (hadd : ∀ y₁ y₂ z, eval (y₁ + y₂) z = eval y₁ z + eval y₂ z)
    (hsmul : ∀ c y z, eval (c • y) z = c * eval y z)
    (hcont : ∀ z, Continuous fun y ↦ eval y z)
    (hmem : ∀ y : Y, (fun n ↦ eval y (u n)) ∈ Set.range ι) : Y →L[𝕜] E := by
  let L : Y →ₗ[𝕜] E :=
    { toFun y := (hmem y).choose
      map_add' y₁ y₂ := hBK.injective (funext fun n ↦ by
        rw [map_add, Pi.add_apply, congrFun (hmem (y₁ + y₂)).choose_spec n,
          congrFun (hmem y₁).choose_spec n, congrFun (hmem y₂).choose_spec n, hadd])
      map_smul' c y := hBK.injective (funext fun n ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          congrFun (hmem (c • y)).choose_spec n, congrFun (hmem y).choose_spec n, hsmul]) }
  refine ContinuousLinearMap.ofSeqClosedGraph (g := L) fun s y e hsy hse ↦
    hBK.injective (funext fun n ↦ ?_)
  have h1 : Tendsto (fun m ↦ eval (s m) (u n)) atTop (𝓝 (ι e n)) := by
    have hlim : Tendsto (fun m ↦ hBK.coordCLM n (L (s m))) atTop (𝓝 (hBK.coordCLM n e)) :=
      ((hBK.coordCLM n).continuous.tendsto e).comp hse
    have hfn : (fun m ↦ hBK.coordCLM n (L (s m))) = fun m ↦ eval (s m) (u n) :=
      funext fun m ↦ by rw [hBK.coordCLM_apply]; exact congrFun (hmem (s m)).choose_spec n
    rw [hfn, hBK.coordCLM_apply] at hlim; exact hlim
  have h2 : Tendsto (fun m ↦ eval (s m) (u n)) atTop (𝓝 (eval y (u n))) :=
    ((hcont (u n)).tendsto y).comp hsy
  rw [← congrFun (hmem y).choose_spec n] at h2; exact tendsto_nhds_unique h1 h2

private theorem tendsto_of_cauchySeq_evalCLM {𝕜 E S Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup S]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {u : ℕ → S} (hu : CauchySeq u)
    (toSeq : S → ℕ → Z) (evalCLM : S → Y →L[𝕜] E) (evalYZ : Y → Z → 𝕜)
    (hBK : IsBKSpace ι) (hMono : IsMonotoneSeqNorm ι) (hSpan : HasFinSpanSeq ι)
    (h_norm_le_dual : ∀ z : Z, ∀ M ≥ 0, (∀ y : Y, ‖evalYZ y z‖ ≤ M * ‖y‖) → ‖z‖ ≤ M)
    (h_cont_z : ∀ y : Y, Continuous fun z : Z ↦ evalYZ y z)
    (h_toSeq_sub : ∀ s₁ s₂ k, toSeq (s₁ - s₂) k = toSeq s₁ k - toSeq s₂ k)
    (h_clm_sub : ∀ s₁ s₂, evalCLM (s₁ - s₂) = evalCLM s₁ - evalCLM s₂)
    (h_norm_def : ∀ s, ‖s‖ = ‖evalCLM s‖)
    (h_ι_eval : ∀ s y k, ι (evalCLM s y) k = evalYZ y (toSeq s k))
    (h_mk : ∀ f : ℕ → Z, (∀ y : Y, (fun k ↦ evalYZ y (f k)) ∈ Set.range ι) →
      ∃ s : S, toSeq s = f) : ∃ s : S, Tendsto u atTop (𝓝 s) := by
  have h_eval_le (s : S) (y : Y) : ‖evalCLM s y‖ ≤ ‖s‖ * ‖y‖ := by
    rw [h_norm_def]; exact (evalCLM s).le_opNorm y
  have hcoord_cauchy (k : ℕ) : CauchySeq fun n ↦ toSeq (u n) k := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    have hpos : 0 < ‖hSpan.unitVec k‖ := hSpan.norm_unitVec_pos k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε * ‖hSpan.unitVec k‖) (mul_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hdist : ‖u m - u n‖ < ε * ‖hSpan.unitVec k‖ := by
      simpa only [dist_eq_norm] using hN m hm n hn
    have hle : ‖toSeq (u m) k - toSeq (u n) k‖ ≤ ‖u m - u n‖ / ‖hSpan.unitVec k‖ := by
      refine h_norm_le_dual _ _ (div_nonneg (norm_nonneg _) hpos.le) fun y ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      have hc := hMono.coord_mul_norm_unit_le (hSpan.apply_unitVec k) (evalCLM (u m - u n) y)
      rw [h_ι_eval, h_toSeq_sub] at hc; exact hc.trans (h_eval_le (u m - u n) y)
    exact hle.trans_lt ((div_lt_iff₀ hpos).2 hdist)
  choose f hf_lim using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  have heval_cauchy (y : Y) : CauchySeq fun n ↦ evalCLM (u n) y := by
    rcases eq_or_ne ‖y‖ 0 with hy0 | hypos
    · refine Metric.cauchySeq_iff.2 fun ε hε ↦ ⟨0, fun m _ n _ ↦ ?_⟩
      rw [dist_eq_norm, ← sub_apply, ← h_clm_sub]
      have hle := h_eval_le (u m - u n) y; rw [hy0, mul_zero] at hle; exact hle.trans_lt hε
    · have hypos' : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hypos)
      refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / ‖y‖) (div_pos hε hypos')
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm, ← sub_apply, ← h_clm_sub]
      have hdist : ‖u m - u n‖ < ε / ‖y‖ := by simpa only [dist_eq_norm] using hN m hm n hn
      exact (h_eval_le (u m - u n) y).trans_lt
        ((mul_lt_mul_of_pos_right hdist hypos').trans_eq (div_mul_cancel₀ ε hypos'.ne'))
  choose w hw_lim using fun y ↦ cauchySeq_tendsto_of_complete (heval_cauchy y)
  have hw_coord (y : Y) (k : ℕ) : ι (w y) k = evalYZ y (f k) := by
    have h1 : Tendsto (fun n ↦ evalYZ y (toSeq (u n) k)) atTop (𝓝 (ι (w y) k)) := by
      have hlim : Tendsto (fun n ↦ hBK.coordCLM k (evalCLM (u n) y)) atTop
          (𝓝 (hBK.coordCLM k (w y))) :=
        ((hBK.coordCLM k).continuous.tendsto (w y)).comp (hw_lim y)
      have hfn : (fun n ↦ hBK.coordCLM k (evalCLM (u n) y)) =
          fun n ↦ evalYZ y (toSeq (u n) k) :=
        funext fun n ↦ by rw [hBK.coordCLM_apply]; exact h_ι_eval (u n) y k
      rw [hfn, hBK.coordCLM_apply] at hlim; exact hlim
    exact tendsto_nhds_unique h1 (((h_cont_z y).tendsto (f k)).comp (hf_lim k))
  obtain ⟨s, hs_seq⟩ := h_mk f fun y ↦ ⟨w y, funext (hw_coord y)⟩
  have hs_eval (y : Y) : evalCLM s y = w y :=
    hBK.injective (funext fun k ↦ by rw [h_ι_eval, hs_seq, hw_coord y k])
  refine ⟨s, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨K, fun m hm ↦ ?_⟩; rw [dist_eq_norm, h_norm_def, h_clm_sub]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun y ↦ ?_).trans_lt
    (half_lt_self hε)
  have hlim_sub : Tendsto (fun n ↦ ‖evalCLM (u m) y - evalCLM (u n) y‖)
      atTop (𝓝 ‖evalCLM (u m) y - evalCLM s y‖) := by
    rw [hs_eval y]; exact (tendsto_const_nhds.sub (hw_lim y)).norm
  refine le_of_tendsto hlim_sub ?_; filter_upwards [eventually_ge_atTop K] with n hn
  have hdist : ‖u m - u n‖ ≤ ε / 2 := by simpa only [dist_eq_norm] using (hK m hm n hn).le
  rw [← sub_apply, ← h_clm_sub]
  exact (h_eval_le (u m - u n) y).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg y))

/-! ### Section 1: Vector-valued strong sequence spaces `StrongSeqSpace ι X` -/

/-- The vector-valued strong sequence space $\lambda^s(X)$ associated to `(E, ι)` and `X`:
sequences `(x_n)` in `X` whose coordinate norm sequence `(‖x_n‖)` lies in `Set.range ι`. -/
structure StrongSeqSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- The underlying `X`-valued sequence. -/
  toSeq : ℕ → X
  /-- Proof that the sequence of coordinate norms lies in `Set.range ι`. -/
  mem_strongSeq : (fun n ↦ (‖toSeq n‖ : 𝕜)) ∈ Set.range ι

namespace StrongSeqSpace

section BasicAndAlgebra

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Two elements of `StrongSeqSpace ι X` are equal if their underlying sequences agree. -/
@[ext] theorem ext {x y : StrongSeqSpace ι X} (h : x.toSeq = y.toSeq) : x = y := by
  cases x; cases y; simp_all

/-- The element `e : E` representing the coordinate norm sequence `(‖x.toSeq n‖)` of `x`. -/
noncomputable def normElem (x : StrongSeqSpace ι X) : E := x.mem_strongSeq.choose

/-- Applying `ι` to `x.normElem` recovers the sequence `(‖x.toSeq n‖)`. -/
@[simp] theorem ι_normElem (x : StrongSeqSpace ι X) :
    ι x.normElem = fun n ↦ (‖x.toSeq n‖ : 𝕜) := x.mem_strongSeq.choose_spec

/-- Uniqueness of the representing norm element in `E` when `ι` is injective. -/
theorem normElem_eq (hBK : IsBKSpace ι) (x : StrongSeqSpace ι X) {e : E}
    (he : ι e = fun n ↦ (‖x.toSeq n‖ : 𝕜)) : x.normElem = e :=
  hBK.injective (by rw [ι_normElem, he])

omit [NormedSpace 𝕜 X] in
private theorem add_mem_strongSeq [Fact (IsNormalSeqSpace ι)]
    (u v : ℕ → X) (hu : (fun n ↦ (‖u n‖ : 𝕜)) ∈ Set.range ι)
    (hv : (fun n ↦ (‖v n‖ : 𝕜)) ∈ Set.range ι) :
    (fun n ↦ (‖(u + v) n‖ : 𝕜)) ∈ Set.range ι := by
  obtain ⟨eu, heu⟩ := hu; obtain ⟨ev, hev⟩ := hv
  refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le ⟨eu + ev, rfl⟩ fun n ↦ ?_
  rw [map_add, Pi.add_apply, heu, hev, Pi.add_apply, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), ← RCLike.ofReal_add, RCLike.norm_ofReal,
    abs_of_nonneg (by positivity)]
  exact norm_add_le _ _

private theorem smul_mem_strongSeq [Fact (IsNormalSeqSpace ι)] (c : 𝕜)
    (u : ℕ → X) (hu : (fun n ↦ (‖u n‖ : 𝕜)) ∈ Set.range ι) :
    (fun n ↦ (‖(c • u) n‖ : 𝕜)) ∈ Set.range ι := by
  obtain ⟨eu, heu⟩ := hu
  refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le ⟨c • eu, rfl⟩ fun n ↦ ?_
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, heu, norm_smul, RCLike.norm_ofReal, norm_mul]
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg (u n))),
    abs_of_nonneg (norm_nonneg (u n))]

/-- `AddCommGroup` instance on `StrongSeqSpace ι X`. -/
instance instAddCommGroup [Fact (IsNormalSeqSpace ι)] :
    AddCommGroup (StrongSeqSpace ι X) where
  zero := ⟨0, ⟨0, funext fun _ ↦ by simp⟩⟩
  add x y := ⟨x.toSeq + y.toSeq, by exact add_mem_strongSeq x.toSeq y.toSeq x.2 y.2⟩
  neg x := ⟨-x.toSeq, by simpa only [Pi.neg_apply, norm_neg] using x.2⟩
  sub x y := ⟨x.toSeq - y.toSeq, by
    rw [sub_eq_add_neg]; exact add_mem_strongSeq x.toSeq (-y.toSeq) x.2
      (by simpa only [Pi.neg_apply, norm_neg] using y.2)⟩
  nsmul n x := ⟨n • x.toSeq, by
    simpa only [← Nat.cast_smul_eq_nsmul 𝕜 n x.toSeq] using smul_mem_strongSeq (n : 𝕜) x.toSeq x.2⟩
  zsmul n x := ⟨n • x.toSeq, by
    simpa only [← Int.cast_smul_eq_zsmul 𝕜 n x.toSeq] using smul_mem_strongSeq (n : 𝕜) x.toSeq x.2⟩
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n x := ext (succ_nsmul x.toSeq n)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change (((n + 1 : ℕ) : ℤ) • x.toSeq) = (n : ℤ) • x.toSeq + x.toSeq
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n • x.toSeq) = -((n.succ : ℤ) • x.toSeq)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)
  add_assoc _ _ _ := ext (add_assoc _ _ _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- `Module 𝕜` instance on `StrongSeqSpace ι X`. -/
instance instModule [Fact (IsNormalSeqSpace ι)] : Module 𝕜 (StrongSeqSpace ι X) where
  smul c x := ⟨c • x.toSeq, by exact smul_mem_strongSeq c x.toSeq x.2⟩
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul x := ext (zero_smul 𝕜 x.toSeq)

@[simp] theorem toSeq_zero [Fact (IsNormalSeqSpace ι)] :
    (0 : StrongSeqSpace ι X).toSeq = 0 := (rfl)

@[simp] theorem toSeq_add [Fact (IsNormalSeqSpace ι)] (x y : StrongSeqSpace ι X) :
    (x + y).toSeq = x.toSeq + y.toSeq := (rfl)

@[simp] theorem toSeq_neg [Fact (IsNormalSeqSpace ι)] (x : StrongSeqSpace ι X) :
    (-x).toSeq = -x.toSeq := (rfl)

@[simp] theorem toSeq_sub [Fact (IsNormalSeqSpace ι)] (x y : StrongSeqSpace ι X) :
    (x - y).toSeq = x.toSeq - y.toSeq := (rfl)

@[simp] theorem toSeq_smul [Fact (IsNormalSeqSpace ι)] (c : 𝕜) (x : StrongSeqSpace ι X) :
    (c • x).toSeq = c • x.toSeq := (rfl)

end BasicAndAlgebra

section NormedAndComplete

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem norm_add_le_strongSeq [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (x y : StrongSeqSpace ι X) : ‖(x + y).normElem‖ ≤ ‖x.normElem‖ + ‖y.normElem‖ := by
  have hle : ∀ n, ‖ι (x + y).normElem n‖ ≤ ‖ι (x.normElem + y.normElem) n‖ := fun n ↦ by
    rw [map_add, Pi.add_apply, ι_normElem, ι_normElem, ι_normElem, toSeq_add]; dsimp only
    rw [Pi.add_apply, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), ← RCLike.ofReal_add,
      RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    exact norm_add_le _ _
  exact ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle).trans
    (norm_add_le x.normElem y.normElem)

/-- `NormedAddCommGroup` instance on `StrongSeqSpace ι X`. -/
noncomputable instance instNormedAddCommGroup [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] : NormedAddCommGroup (StrongSeqSpace ι X) where
  norm x := ‖x.normElem‖
  dist x y := ‖(x - y).normElem‖
  dist_self x := by
    have heq : (x - x).normElem = 0 :=
      (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)
    rw [heq, norm_zero]
  dist_comm x y := by
    have heq : (x - y).normElem = (y - x).normElem :=
      (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp [norm_sub_rev])
    rw [heq]
  dist_triangle x y z := by
    have h : x - z = (x - y) + (y - z) := by abel
    rw [h]; exact norm_add_le_strongSeq _ _
  eq_of_dist_eq_zero {x y} h := by
    change ‖(x - y).normElem‖ = 0 at h; rw [norm_eq_zero] at h; ext n
    have h0 : (‖(x - y).toSeq n‖ : 𝕜) = 0 := by
      have hn := congrFun (ι_normElem (x - y)) n
      rw [h, map_zero, Pi.zero_apply] at hn; exact hn.symm
    exact sub_eq_zero.1 (norm_eq_zero.1 (RCLike.ofReal_eq_zero.1 h0))
  dist_eq x y := by
    change ‖(x - y).normElem‖ = ‖(-x + y).normElem‖; rw [neg_add_eq_sub]
    have heq : (x - y).normElem = (y - x).normElem :=
      (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp [norm_sub_rev])
    rw [heq]

/-- Definitional unfolding of the norm on `StrongSeqSpace ι X`. -/
theorem norm_def [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (x : StrongSeqSpace ι X) : ‖x‖ = ‖x.normElem‖ := (rfl)

/-- `NormedSpace 𝕜` instance on `StrongSeqSpace ι X`. -/
noncomputable instance instNormedSpace [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] : NormedSpace 𝕜 (StrongSeqSpace ι X) where
  norm_smul_le c x := by
    have heq : (c • x).normElem = (‖c‖ : 𝕜) • x.normElem :=
      (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by
        simp only [ι_normElem, toSeq_smul, Pi.smul_apply, norm_smul, RCLike.ofReal_mul,
          map_smul, smul_eq_mul])
    rw [norm_def, norm_def, heq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg c)]

private theorem tendsto_strongSeq_of_subseq [CompleteSpace E]
    [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    {u : ℕ → StrongSeqSpace ι X} {x : ℕ → X}
    (hx_lim : ∀ k, Tendsto (fun n ↦ (u n).toSeq k) atTop (𝓝 (x k)))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_fast : ∀ j : ℕ, ‖u (φ (j + 1)) - u (φ j)‖ ≤ (1 / 2 : ℝ) ^ j) :
    ∃ hx : (fun k ↦ (‖x k‖ : 𝕜)) ∈ Set.range ι,
      Tendsto (fun j ↦ u (φ j)) atTop (𝓝 ⟨x, hx⟩) := by
  have hBK : IsBKSpace ι := Fact.out; have hNorm : IsNormalSeqSpace ι := Fact.out
  have hMono : IsMonotoneSeqNorm ι := Fact.out
  let d : ℕ → StrongSeqSpace ι X := fun j ↦ u (φ (j + 1)) - u (φ j)
  have hd_norm : Summable fun j ↦ ‖(d j).normElem‖ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hφ_fast
  have hd_sum : Summable fun j ↦ (d j).normElem := hd_norm.of_norm
  have hsum_d (J k : ℕ) : Summable fun j ↦ ‖(d (J + j)).toSeq k‖ := by
    have h1 : Summable fun j ↦ hBK.coordCLM k (d (J + j)).normElem :=
      (hBK.coordCLM k).summable (hd_sum.comp_injective (add_right_injective J))
    simpa only [hBK.coordCLM_apply, ι_normElem, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] using h1.norm
  have htel_eq (J M k : ℕ) :
      (u (φ (J + M))).toSeq k - (u (φ J)).toSeq k = ∑ j ∈ Finset.range M, (d (J + j)).toSeq k := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ← ih]; simp [d, toSeq_sub, add_assoc]
  have hx_mem : (fun k ↦ (‖x k‖ : 𝕜)) ∈ Set.range ι := by
    refine hNorm.mem_of_norm_le ⟨(u (φ 0)).normElem + ∑' j, (d j).normElem, rfl⟩ fun k ↦ ?_
    rw [map_add, Pi.add_apply, ι_normElem, ← hBK.coordCLM_apply k,
      (hBK.coordCLM k).map_tsum hd_sum]
    have hterm : (fun j ↦ hBK.coordCLM k (d j).normElem) = fun j ↦ (‖(d j).toSeq k‖ : 𝕜) :=
      funext fun j ↦ by rw [hBK.coordCLM_apply, ι_normElem]
    rw [hterm, ← RCLike.ofReal_tsum, ← RCLike.ofReal_add, RCLike.norm_ofReal,
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    refine le_of_tendsto ((hx_lim k).comp hφ_mono.tendsto_atTop).norm
      (Eventually.of_forall fun J ↦ ?_)
    have htel := htel_eq 0 J k; simp_rw [zero_add] at htel; rw [sub_eq_iff_eq_add] at htel
    have hsum0 : Summable fun j ↦ ‖(d j).toSeq k‖ := by simpa only [zero_add] using hsum_d 0 k
    change ‖(u (φ J)).toSeq k‖ ≤ _; rw [htel, add_comm]
    exact (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
      (hsum0.sum_le_tsum (Finset.range J) fun _ _ ↦ norm_nonneg _)) ‖(u (φ 0)).toSeq k‖)
  let xSeq : StrongSeqSpace ι X := ⟨x, hx_mem⟩
  refine ⟨hx_mem, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have htail_norm (J : ℕ) : ‖u (φ J) - xSeq‖ ≤ ∑' j, (1 / 2 : ℝ) ^ (J + j) := by
    have hd_tail : Summable fun j ↦ (d (J + j)).normElem :=
      hd_sum.comp_injective (add_right_injective J)
    have hle_k : ∀ k, ‖ι (u (φ J) - xSeq).normElem k‖ ≤
        ‖ι (∑' j, (d (J + j)).normElem) k‖ := fun k ↦ by
      rw [ι_normElem, toSeq_sub]; dsimp only
      rw [Pi.sub_apply, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        ← hBK.coordCLM_apply k, (hBK.coordCLM k).map_tsum hd_tail]
      have hterm : (fun j ↦ hBK.coordCLM k (d (J + j)).normElem) =
          fun j ↦ (‖(d (J + j)).toSeq k‖ : 𝕜) :=
        funext fun j ↦ by rw [hBK.coordCLM_apply, ι_normElem]
      rw [hterm, ← RCLike.ofReal_tsum, RCLike.norm_ofReal,
        abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
      refine le_of_tendsto ((tendsto_const_nhds.sub ((hx_lim k).comp
        (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat J)))).norm)
        (Eventually.of_forall fun M ↦ ?_)
      change ‖(u (φ J)).toSeq k - (u (φ (M + J))).toSeq k‖ ≤ _
      rw [add_comm M J, ← norm_neg, neg_sub, htel_eq J M k]
      exact (norm_sum_le _ _).trans ((hsum_d J k).sum_le_tsum (Finset.range M)
        fun _ _ ↦ norm_nonneg _)
    have hgJ : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ (J + j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_right_injective J)
    exact (hMono.norm_le_of_forall_le hle_k).trans
      (tsum_of_norm_bounded hgJ.hasSum fun j ↦ hφ_fast (J + j))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) htail_norm ?_
  have hg : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail_lim : Tendsto (fun J ↦ (∑' j : ℕ, (1 / 2 : ℝ) ^ j) -
      ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' j : ℕ, (1 / 2 : ℝ) ^ j)).sub hg.hasSum.tendsto_sum_nat
  refine htail_lim.congr fun J ↦ ?_
  rw [sub_eq_iff_eq_add', ← hg.sum_add_tsum_nat_add J]
  exact congrArg (_ + ·) (tsum_congr fun j ↦ by rw [add_comm])

/-- `CompleteSpace` instance on `StrongSeqSpace ι X`. -/
noncomputable instance instCompleteSpace [CompleteSpace E] [CompleteSpace X]
    [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    [Fact (HasFinSpanSeq ι)] : CompleteSpace (StrongSeqSpace ι X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hMono : IsMonotoneSeqNorm ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
  have hcoord_cauchy (k : ℕ) : CauchySeq fun n ↦ (u n).toSeq k := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    have hpos : 0 < ‖hSpan.unitVec k‖ := hSpan.norm_unitVec_pos k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε * ‖hSpan.unitVec k‖) (mul_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hle := hMono.coord_mul_norm_unit_le (hSpan.apply_unitVec k) (u m - u n).normElem
    rw [ι_normElem, toSeq_sub] at hle; dsimp only at hle
    rw [Pi.sub_apply, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), ← norm_def] at hle
    have hdist : ‖u m - u n‖ < ε * ‖hSpan.unitVec k‖ := by
      simpa only [dist_eq_norm] using hN m hm n hn
    exact ((le_div_iff₀ hpos).2 hle).trans_lt ((div_lt_iff₀ hpos).2 hdist)
  choose x hx_lim using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := hu.subseq_mem
    (V := fun n ↦ {p | dist p.1 p.2 < (1 / 2 : ℝ) ^ n})
    fun n ↦ Metric.dist_mem_uniformity (by positivity)
  obtain ⟨hx_mem, hsub_lim⟩ := tendsto_strongSeq_of_subseq hx_lim hφ_mono
    fun j ↦ by simpa only [dist_eq_norm] using (hφ_mem j).le
  exact ⟨⟨x, hx_mem⟩, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hsub_lim⟩

end NormedAndComplete

section PrefixAndOfFin

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Embed a finite tuple `v : Fin n → X` into `StrongSeqSpace ι X` by padding with zeros. -/
def ofFin (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)] {n : ℕ} (v : Fin n → X) :
    StrongSeqSpace ι X where
  toSeq k := if hk : k < n then v ⟨k, hk⟩ else 0
  mem_strongSeq := by
    have hSpan : HasFinSpanSeq ι := Fact.out
    refine ⟨∑ j : Fin n, (‖v j‖ : 𝕜) • hSpan.unitVec j.1, funext fun k ↦ ?_⟩
    rw [sum_fin_unitVec_apply ι hSpan (fun j ↦ (‖v j‖ : 𝕜)) k]; split_ifs <;> simp

/-- Coordinate evaluation of `StrongSeqSpace.ofFin`. -/
@[simp] theorem ofFin_toSeq (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)] {n : ℕ}
    (v : Fin n → X) (k : ℕ) :
    (ofFin ι v).toSeq k = if hk : k < n then v ⟨k, hk⟩ else 0 := (rfl)

/-- Truncate `x : StrongSeqSpace ι X` to coordinates `k < N`, zeroing `k ≥ N`. -/
def prefixSeq [Fact (IsNormalSeqSpace ι)] (x : StrongSeqSpace ι X) (N : ℕ) :
    StrongSeqSpace ι X where
  toSeq k := if k < N then x.toSeq k else 0
  mem_strongSeq := by
    have hle : ∀ k, ‖(‖if k < N then x.toSeq k else 0‖ : 𝕜)‖ ≤ ‖ι x.normElem k‖ := fun k ↦ by
      rw [ι_normElem]; split_ifs <;> simp
    exact (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le ⟨x.normElem, rfl⟩ hle

/-- Coordinate evaluation of `StrongSeqSpace.prefixSeq`. -/
@[simp] theorem prefixSeq_toSeq [Fact (IsNormalSeqSpace ι)] (x : StrongSeqSpace ι X) (N k : ℕ) :
    (x.prefixSeq N).toSeq k = if k < N then x.toSeq k else 0 := (rfl)

/-- Truncating an element of `StrongSeqSpace ι X` does not increase its norm. -/
theorem prefix_norm_le [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] (x : StrongSeqSpace ι X) (N : ℕ) : ‖x.prefixSeq N‖ ≤ ‖x‖ := by
  have hle : ∀ k, ‖ι (x.prefixSeq N).normElem k‖ ≤ ‖ι x.normElem k‖ := fun k ↦ by
    rw [ι_normElem, ι_normElem]; dsimp only; rw [prefixSeq_toSeq]; split_ifs <;> simp
  rw [norm_def, norm_def]; exact (Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle

/-- When `(E, ι)` is an AK-space, finite truncations converge to `x` in `StrongSeqSpace ι X`. -/
theorem tendsto_prefix [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] (hAK : IsAKSpace ι) (x : StrongSeqSpace ι X) :
    Tendsto (fun N ↦ x.prefixSeq N) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : (fun N ↦ dist (x.prefixSeq N) x) =
      fun N ↦ dist (∑ k ∈ Finset.range N, ι x.normElem k • hAK.unitVec k) x.normElem := by
    ext N; rw [dist_comm, dist_eq_norm, norm_def, dist_comm, dist_eq_norm]; congr 1
    refine hAK.isBKSpace.injective (funext fun k ↦ ?_)
    rw [ι_normElem, toSeq_sub]; dsimp only
    rw [Pi.sub_apply, prefixSeq_toSeq, map_sub, Pi.sub_apply, ι_normElem]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hAK.apply_unitVec, smul_eq_mul]
    by_cases hk : k < N
    · rw [ite_eq_left hk, sub_self, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; rw [unitSeq_ne' hjk.symm, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_range.2 hk)).elim
    · rw [ite_eq_right hk, sub_zero, Finset.sum_eq_zero]
      · simp
      · intro j hj; have := Finset.mem_range.1 hj; rw [unitSeq_ne' (by omega), mul_zero]
  rw [hdist, ← tendsto_iff_dist_tendsto_zero]; exact hAK.tendsto_sum_unitVec x.normElem

/-- When `(E, ι)` is an AK-space, norms of finite truncations converge to `‖x‖`. -/
theorem tendsto_prefix_norm [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] (hAK : IsAKSpace ι) (x : StrongSeqSpace ι X) :
    Tendsto (fun N ↦ ‖x.prefixSeq N‖) atTop (𝓝 ‖x‖) :=
  (continuous_norm.tendsto x).comp (tendsto_prefix hAK x)

end PrefixAndOfFin

end StrongSeqSpace

/-! ### Section 2: Vector-valued weak sequence spaces `WeakSeqSpace ι X` -/

/-- The vector-valued weak sequence space $\lambda^w(X)$ associated to `(E, ι)` and `X`:
sequences `(x_n)` in `X` such that `(f (x_n))` lies in `Set.range ι` for every
`f : StrongDual 𝕜 X`. -/
structure WeakSeqSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- The underlying `X`-valued sequence. -/
  toSeq : ℕ → X
  /-- Proof that `(f (toSeq n))` lies in `Set.range ι` for every `f : StrongDual 𝕜 X`. -/
  mem_weakSeq : ∀ f : StrongDual 𝕜 X, (fun n ↦ f (toSeq n)) ∈ Set.range ι

namespace WeakSeqSpace

section BasicAndAlgebra

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Two elements of `WeakSeqSpace ι X` are equal if their underlying sequences agree. -/
@[ext] theorem ext {x y : WeakSeqSpace ι X} (h : x.toSeq = y.toSeq) : x = y := by
  cases x; cases y; simp_all

/-- `AddCommGroup` instance on `WeakSeqSpace ι X`. -/
instance instAddCommGroup : AddCommGroup (WeakSeqSpace ι X) where
  zero := ⟨0, fun _ ↦ ⟨0, funext fun _ ↦ by simp⟩⟩
  add x y := ⟨x.toSeq + y.toSeq, fun f ↦ by
    obtain ⟨ex, hex⟩ := x.mem_weakSeq f; obtain ⟨ey, hey⟩ := y.mem_weakSeq f
    exact ⟨ex + ey, funext fun n ↦ by simp [map_add, hex, hey]⟩⟩
  neg x := ⟨-x.toSeq, fun f ↦ by
    obtain ⟨e, he⟩ := x.mem_weakSeq f; exact ⟨-e, funext fun n ↦ by simp [he]⟩⟩
  sub x y := ⟨x.toSeq - y.toSeq, fun f ↦ by
    obtain ⟨ex, hex⟩ := x.mem_weakSeq f; obtain ⟨ey, hey⟩ := y.mem_weakSeq f
    exact ⟨ex - ey, funext fun n ↦ by simp [hex, hey]⟩⟩
  nsmul n x := ⟨n • x.toSeq, fun f ↦ by
    obtain ⟨e, he⟩ := x.mem_weakSeq f; exact ⟨n • e, funext fun k ↦ by simp [he]⟩⟩
  zsmul n x := ⟨n • x.toSeq, fun f ↦ by
    obtain ⟨e, he⟩ := x.mem_weakSeq f; exact ⟨n • e, funext fun k ↦ by simp [he]⟩⟩
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n x := ext (succ_nsmul x.toSeq n)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change (((n + 1 : ℕ) : ℤ) • x.toSeq) = (n : ℤ) • x.toSeq + x.toSeq
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n • x.toSeq) = -((n.succ : ℤ) • x.toSeq)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)
  add_assoc _ _ _ := ext (add_assoc _ _ _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- `Module 𝕜` instance on `WeakSeqSpace ι X`. -/
instance instModule : Module 𝕜 (WeakSeqSpace ι X) where
  smul c x := ⟨c • x.toSeq, fun f ↦ by
    obtain ⟨e, he⟩ := x.mem_weakSeq f; exact ⟨c • e, funext fun n ↦ by simp [map_smul, he]⟩⟩
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul x := ext (zero_smul 𝕜 x.toSeq)

@[simp] theorem toSeq_zero : (0 : WeakSeqSpace ι X).toSeq = 0 := (rfl)

@[simp] theorem toSeq_add (x y : WeakSeqSpace ι X) : (x + y).toSeq = x.toSeq + y.toSeq := (rfl)

@[simp] theorem toSeq_neg (x : WeakSeqSpace ι X) : (-x).toSeq = -x.toSeq := (rfl)

@[simp] theorem toSeq_sub (x y : WeakSeqSpace ι X) : (x - y).toSeq = x.toSeq - y.toSeq := (rfl)

@[simp] theorem toSeq_smul (c : 𝕜) (x : WeakSeqSpace ι X) : (c • x).toSeq = c • x.toSeq := (rfl)

end BasicAndAlgebra

section EvalCLMAndNorm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The continuous linear evaluation operator `StrongDual 𝕜 X →L[𝕜] E` associated to
`x : WeakSeqSpace ι X` via the Closed Graph Theorem. -/
noncomputable def evalCLM (x : WeakSeqSpace ι X) : StrongDual 𝕜 X →L[𝕜] E :=
  closedGraphSeqCLM Fact.out x.toSeq (fun f v ↦ f v)
    (fun f₁ f₂ v ↦ add_apply f₁ f₂ v) (fun _ _ _ ↦ rfl)
    (fun v ↦ (ContinuousLinearMap.apply 𝕜 𝕜 v).continuous) x.mem_weakSeq

/-- Applying `ι` to `x.evalCLM f` yields `fun n ↦ f (x.toSeq n)`. -/
@[simp] theorem ι_evalCLM (x : WeakSeqSpace ι X) (f : StrongDual 𝕜 X) (n : ℕ) :
    ι (x.evalCLM f) n = f (x.toSeq n) := congrFun (x.mem_weakSeq f).choose_spec n

/-- `evalCLM` maps `0` to `0`. -/
theorem evalCLM_zero : (0 : WeakSeqSpace ι X).evalCLM = 0 := by
  ext f; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

/-- `evalCLM` is additive in `x : WeakSeqSpace ι X`. -/
theorem evalCLM_add (x y : WeakSeqSpace ι X) : (x + y).evalCLM = x.evalCLM + y.evalCLM := by
  ext f; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

/-- `evalCLM` negates cleanly in `x : WeakSeqSpace ι X`. -/
theorem evalCLM_neg (x : WeakSeqSpace ι X) : (-x).evalCLM = -x.evalCLM := by
  ext f; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

/-- `evalCLM` is subtractive in `x : WeakSeqSpace ι X`. -/
theorem evalCLM_sub (x y : WeakSeqSpace ι X) : (x - y).evalCLM = x.evalCLM - y.evalCLM := by
  ext f; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

/-- `evalCLM` is `𝕜`-homogeneous in `x : WeakSeqSpace ι X`. -/
theorem evalCLM_smul (c : 𝕜) (x : WeakSeqSpace ι X) : (c • x).evalCLM = c • x.evalCLM := by
  ext f; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

private theorem evalCLM_injective : Function.Injective (evalCLM (ι := ι) (X := X)) := by
  intro x y hxy; ext n; by_contra h0
  obtain ⟨f, _, hf⟩ := exists_dual_vector 𝕜 (x.toSeq n - y.toSeq n)
    (norm_ne_zero_iff.2 (sub_ne_zero.2 h0))
  have h1 : f (x.toSeq n) = f (y.toSeq n) := by rw [← ι_evalCLM, ← ι_evalCLM, hxy]
  rw [map_sub, h1, sub_self] at hf
  exact sub_ne_zero.2 h0 (norm_eq_zero.1 (RCLike.ofReal_eq_zero.1 hf.symm))

/-- `NormedAddCommGroup` instance on `WeakSeqSpace ι X`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeakSeqSpace ι X) where
  norm x := ‖x.evalCLM‖
  dist x y := ‖(x - y).evalCLM‖
  dist_self x := by rw [sub_self, evalCLM_zero, norm_zero]
  dist_comm x y := by rw [← neg_sub, evalCLM_neg, norm_neg]
  dist_triangle x y z := by
    have h : x - z = (x - y) + (y - z) := by abel
    rw [h, evalCLM_add]; exact norm_add_le _ _
  eq_of_dist_eq_zero {x y} h := by
    change ‖(x - y).evalCLM‖ = 0 at h; rw [norm_eq_zero] at h
    exact sub_eq_zero.1 (evalCLM_injective (by rw [h, evalCLM_zero]))
  dist_eq x y := by rw [neg_add_eq_sub, ← neg_sub x y, evalCLM_neg, norm_neg]

/-- Definitional unfolding of the norm on `WeakSeqSpace ι X`. -/
theorem norm_def (x : WeakSeqSpace ι X) : ‖x‖ = ‖x.evalCLM‖ := (rfl)

/-- Operator norm bound `‖x.evalCLM f‖ ≤ ‖x‖ * ‖f‖`. -/
theorem norm_eval_le (x : WeakSeqSpace ι X) (f : StrongDual 𝕜 X) :
    ‖x.evalCLM f‖ ≤ ‖x‖ * ‖f‖ := x.evalCLM.le_opNorm f

/-- `NormedSpace 𝕜` instance on `WeakSeqSpace ι X`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (WeakSeqSpace ι X) where
  norm_smul_le c x := by rw [norm_def, norm_def, evalCLM_smul, norm_smul]

/-- `CompleteSpace` instance on `WeakSeqSpace ι X`. -/
noncomputable instance instCompleteSpace [CompleteSpace X]
    [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)] :
    CompleteSpace (WeakSeqSpace ι X) :=
  Metric.complete_of_cauchySeq_tendsto fun _ hu ↦
    tendsto_of_cauchySeq_evalCLM hu toSeq evalCLM (fun f v ↦ f v)
      Fact.out Fact.out Fact.out
      (fun _ _ hM h ↦ NormedSpace.norm_le_dual_bound 𝕜 _ hM h)
      (fun f ↦ f.continuous) (fun _ _ _ ↦ rfl) evalCLM_sub norm_def ι_evalCLM
      (fun f hf ↦ ⟨⟨f, hf⟩, rfl⟩)

end EvalCLMAndNorm

section PrefixAndOfFin

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Embed a finite tuple `v : Fin n → X` into `WeakSeqSpace ι X` by padding with zeros. -/
def ofFin (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)] {n : ℕ} (v : Fin n → X) :
    WeakSeqSpace ι X where
  toSeq k := if hk : k < n then v ⟨k, hk⟩ else 0
  mem_weakSeq f := by
    have hSpan : HasFinSpanSeq ι := Fact.out
    refine ⟨∑ j : Fin n, f (v j) • hSpan.unitVec j.1, funext fun k ↦ ?_⟩
    rw [sum_fin_unitVec_apply ι hSpan (fun j ↦ f (v j)) k]; split_ifs <;> simp

/-- Coordinate evaluation of `WeakSeqSpace.ofFin`. -/
@[simp] theorem ofFin_toSeq (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)] {n : ℕ}
    (v : Fin n → X) (k : ℕ) :
    (ofFin ι v).toSeq k = if hk : k < n then v ⟨k, hk⟩ else 0 := (rfl)

/-- Truncate `x : WeakSeqSpace ι X` to coordinates `k < N`, zeroing `k ≥ N`. -/
def prefixSeq [Fact (IsNormalSeqSpace ι)] (x : WeakSeqSpace ι X) (N : ℕ) :
    WeakSeqSpace ι X where
  toSeq k := if k < N then x.toSeq k else 0
  mem_weakSeq f := by
    obtain ⟨e, he⟩ := x.mem_weakSeq f
    exact (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le ⟨e, rfl⟩
      fun k ↦ by split_ifs <;> simp [he]

/-- Coordinate evaluation of `WeakSeqSpace.prefixSeq`. -/
@[simp] theorem prefixSeq_toSeq [Fact (IsNormalSeqSpace ι)] (x : WeakSeqSpace ι X) (N k : ℕ) :
    (x.prefixSeq N).toSeq k = if k < N then x.toSeq k else 0 := (rfl)

/-- Truncating an element of `WeakSeqSpace ι X` does not increase its norm. -/
theorem prefix_norm_le [CompleteSpace E] [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] (x : WeakSeqSpace ι X) (N : ℕ) : ‖x.prefixSeq N‖ ≤ ‖x‖ := by
  rw [norm_def, norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  have hle : ∀ k, ‖ι ((x.prefixSeq N).evalCLM f) k‖ ≤ ‖ι (x.evalCLM f) k‖ := fun k ↦ by
    rw [ι_evalCLM, ι_evalCLM, prefixSeq_toSeq]; split_ifs <;> simp
  exact ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle).trans (x.norm_eval_le f)

end PrefixAndOfFin

end WeakSeqSpace

/-! ### Section 3: Vector-valued weak-* sequence spaces `WeakStarSeqSpace ι X` -/

/-- The vector-valued weak-* sequence space $\lambda^{w^*}(X^*)$ associated to `(E, ι)` and `X`:
sequences `(F_n)` in `StrongDual 𝕜 X` such that `(F_n x)` lies in `Set.range ι` for every
`x : X`. -/
structure WeakStarSeqSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- The underlying sequence of continuous linear functionals. -/
  toSeq : ℕ → StrongDual 𝕜 X
  /-- Proof that `(toSeq n x)` lies in `Set.range ι` for every `x : X`. -/
  mem_weakStarSeq : ∀ x : X, (fun n ↦ toSeq n x) ∈ Set.range ι

namespace WeakStarSeqSpace

section BasicAndAlgebra

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Two elements of `WeakStarSeqSpace ι X` are equal if their underlying sequences agree. -/
@[ext] theorem ext {F G : WeakStarSeqSpace ι X} (h : F.toSeq = G.toSeq) : F = G := by
  cases F; cases G; simp_all

/-- `AddCommGroup` instance on `WeakStarSeqSpace ι X`. -/
instance instAddCommGroup : AddCommGroup (WeakStarSeqSpace ι X) where
  zero := ⟨0, fun _ ↦ ⟨0, funext fun _ ↦ by simp⟩⟩
  add F G := ⟨F.toSeq + G.toSeq, fun x ↦ by
    obtain ⟨eF, heF⟩ := F.mem_weakStarSeq x; obtain ⟨eG, heG⟩ := G.mem_weakStarSeq x
    exact ⟨eF + eG, funext fun n ↦ by simp [heF, heG]⟩⟩
  neg F := ⟨-F.toSeq, fun x ↦ by
    obtain ⟨e, he⟩ := F.mem_weakStarSeq x; exact ⟨-e, funext fun n ↦ by simp [he]⟩⟩
  sub F G := ⟨F.toSeq - G.toSeq, fun x ↦ by
    obtain ⟨eF, heF⟩ := F.mem_weakStarSeq x; obtain ⟨eG, heG⟩ := G.mem_weakStarSeq x
    exact ⟨eF - eG, funext fun n ↦ by simp [heF, heG]⟩⟩
  nsmul n F := ⟨n • F.toSeq, fun x ↦ by
    obtain ⟨e, he⟩ := F.mem_weakStarSeq x; exact ⟨n • e, funext fun k ↦ by simp [he]⟩⟩
  zsmul n F := ⟨n • F.toSeq, fun x ↦ by
    obtain ⟨e, he⟩ := F.mem_weakStarSeq x; exact ⟨n • e, funext fun k ↦ by simp [he]⟩⟩
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n F := ext (succ_nsmul F.toSeq n)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n F := ext (by
    change (((n + 1 : ℕ) : ℤ) • F.toSeq) = (n : ℤ) • F.toSeq + F.toSeq
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n F := ext (by
    change (Int.negSucc n • F.toSeq) = -((n.succ : ℤ) • F.toSeq)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)
  add_assoc _ _ _ := ext (add_assoc _ _ _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- `Module 𝕜` instance on `WeakStarSeqSpace ι X`. -/
instance instModule : Module 𝕜 (WeakStarSeqSpace ι X) where
  smul c F := ⟨c • F.toSeq, fun x ↦ by
    obtain ⟨eF, heF⟩ := F.mem_weakStarSeq x; exact ⟨c • eF, funext fun n ↦ by simp [heF]⟩⟩
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul F := ext (zero_smul 𝕜 F.toSeq)

@[simp] theorem toSeq_zero : (0 : WeakStarSeqSpace ι X).toSeq = 0 := (rfl)

@[simp] theorem toSeq_add (F G : WeakStarSeqSpace ι X) :
    (F + G).toSeq = F.toSeq + G.toSeq := (rfl)

@[simp] theorem toSeq_neg (F : WeakStarSeqSpace ι X) : (-F).toSeq = -F.toSeq := (rfl)

@[simp] theorem toSeq_sub (F G : WeakStarSeqSpace ι X) :
    (F - G).toSeq = F.toSeq - G.toSeq := (rfl)

@[simp] theorem toSeq_smul (c : 𝕜) (F : WeakStarSeqSpace ι X) :
    (c • F).toSeq = c • F.toSeq := (rfl)

end BasicAndAlgebra

section EvalCLMAndNorm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- The continuous linear operator `X →L[𝕜] E` associated to `F : WeakStarSeqSpace ι X` via
the Closed Graph Theorem. -/
noncomputable def evalCLM (F : WeakStarSeqSpace ι X) : X →L[𝕜] E :=
  closedGraphSeqCLM Fact.out F.toSeq (fun x f ↦ f x)
    (fun x₁ x₂ f ↦ map_add f x₁ x₂) (fun c x f ↦ map_smul f c x)
    (fun f ↦ f.continuous) F.mem_weakStarSeq

/-- Applying `ι` to `F.evalCLM x` yields `fun n ↦ F.toSeq n x`. -/
@[simp] theorem ι_evalCLM (F : WeakStarSeqSpace ι X) (x : X) (n : ℕ) :
    ι (F.evalCLM x) n = F.toSeq n x := congrFun (F.mem_weakStarSeq x).choose_spec n

/-- `evalCLM` maps `0` to `0`. -/
theorem evalCLM_zero : (0 : WeakStarSeqSpace ι X).evalCLM = 0 := by
  ext x; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

/-- `evalCLM` is additive in `F : WeakStarSeqSpace ι X`. -/
theorem evalCLM_add (F G : WeakStarSeqSpace ι X) : (F + G).evalCLM = F.evalCLM + G.evalCLM := by
  ext x; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

/-- `evalCLM` negates cleanly in `F : WeakStarSeqSpace ι X`. -/
theorem evalCLM_neg (F : WeakStarSeqSpace ι X) : (-F).evalCLM = -F.evalCLM := by
  ext x; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

/-- `evalCLM` is subtractive in `F : WeakStarSeqSpace ι X`. -/
theorem evalCLM_sub (F G : WeakStarSeqSpace ι X) : (F - G).evalCLM = F.evalCLM - G.evalCLM := by
  ext x; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

/-- `evalCLM` is `𝕜`-homogeneous in `F : WeakStarSeqSpace ι X`. -/
theorem evalCLM_smul (c : 𝕜) (F : WeakStarSeqSpace ι X) : (c • F).evalCLM = c • F.evalCLM := by
  ext x; refine (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)

private theorem evalCLM_injective : Function.Injective (evalCLM (ι := ι) (X := X)) := by
  intro F G hFG; ext n x; rw [← ι_evalCLM, ← ι_evalCLM, hFG]

/-- `NormedAddCommGroup` instance on `WeakStarSeqSpace ι X`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeakStarSeqSpace ι X) where
  norm F := ‖F.evalCLM‖
  dist F G := ‖(F - G).evalCLM‖
  dist_self F := by rw [sub_self, evalCLM_zero, norm_zero]
  dist_comm F G := by rw [← neg_sub, evalCLM_neg, norm_neg]
  dist_triangle F G H := by
    have h : F - H = (F - G) + (G - H) := by abel
    rw [h, evalCLM_add]; exact norm_add_le _ _
  eq_of_dist_eq_zero {F G} h := by
    change ‖(F - G).evalCLM‖ = 0 at h; rw [norm_eq_zero] at h
    exact sub_eq_zero.1 (evalCLM_injective (by rw [h, evalCLM_zero]))
  dist_eq F G := by rw [neg_add_eq_sub, ← neg_sub F G, evalCLM_neg, norm_neg]

/-- Definitional unfolding of the norm on `WeakStarSeqSpace ι X`. -/
theorem norm_def (F : WeakStarSeqSpace ι X) : ‖F‖ = ‖F.evalCLM‖ := (rfl)

/-- Operator norm bound `‖F.evalCLM x‖ ≤ ‖F‖ * ‖x‖`. -/
theorem norm_eval_le (F : WeakStarSeqSpace ι X) (x : X) :
    ‖F.evalCLM x‖ ≤ ‖F‖ * ‖x‖ := F.evalCLM.le_opNorm x

/-- `NormedSpace 𝕜` instance on `WeakStarSeqSpace ι X`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (WeakStarSeqSpace ι X) where
  norm_smul_le c F := by rw [norm_def, norm_def, evalCLM_smul, norm_smul]

/-- `CompleteSpace` instance on `WeakStarSeqSpace ι X`. -/
noncomputable instance instCompleteSpace [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)] :
    CompleteSpace (WeakStarSeqSpace ι X) :=
  Metric.complete_of_cauchySeq_tendsto fun _ hu ↦
    tendsto_of_cauchySeq_evalCLM hu toSeq evalCLM (fun x f ↦ f x)
      Fact.out Fact.out Fact.out
      (fun f _ hM h ↦ ContinuousLinearMap.opNorm_le_bound f hM h)
      (fun x ↦ (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous)
      (fun _ _ _ ↦ rfl) evalCLM_sub norm_def ι_evalCLM
      (fun f hf ↦ ⟨⟨f, hf⟩, rfl⟩)

end EvalCLMAndNorm

section PrefixOfFinAndSingle

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Embed a finite tuple `v : Fin n → StrongDual 𝕜 X` into `WeakStarSeqSpace ι X` by padding
with zeros. -/
def ofFin (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)]
    {n : ℕ} (v : Fin n → StrongDual 𝕜 X) : WeakStarSeqSpace ι X where
  toSeq k := if hk : k < n then v ⟨k, hk⟩ else 0
  mem_weakStarSeq x := by
    have hSpan : HasFinSpanSeq ι := Fact.out
    refine ⟨∑ j : Fin n, v j x • hSpan.unitVec j.1, funext fun k ↦ ?_⟩
    rw [sum_fin_unitVec_apply ι hSpan (fun j ↦ v j x) k]; split_ifs <;> simp

/-- Coordinate evaluation of `WeakStarSeqSpace.ofFin`. -/
@[simp] theorem ofFin_toSeq (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)]
    {n : ℕ} (v : Fin n → StrongDual 𝕜 X) (k : ℕ) :
    (ofFin ι v).toSeq k = if hk : k < n then v ⟨k, hk⟩ else 0 := (rfl)

/-- Truncate `F : WeakStarSeqSpace ι X` to coordinates `k < N`, zeroing `k ≥ N`. -/
def prefixSeq [Fact (IsNormalSeqSpace ι)] (F : WeakStarSeqSpace ι X) (N : ℕ) :
    WeakStarSeqSpace ι X where
  toSeq k := if k < N then F.toSeq k else 0
  mem_weakStarSeq x := by
    obtain ⟨e, he⟩ := F.mem_weakStarSeq x
    exact (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le ⟨e, rfl⟩
      fun k ↦ by split_ifs <;> simp [he]

/-- Coordinate evaluation of `WeakStarSeqSpace.prefixSeq`. -/
@[simp] theorem prefixSeq_toSeq [Fact (IsNormalSeqSpace ι)] (F : WeakStarSeqSpace ι X) (N k : ℕ) :
    (F.prefixSeq N).toSeq k = if k < N then F.toSeq k else 0 := (rfl)

/-- Truncating an element of `WeakStarSeqSpace ι X` does not increase its norm. -/
theorem prefix_norm_le [CompleteSpace E] [CompleteSpace X] [Fact (IsBKSpace ι)]
    [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (F : WeakStarSeqSpace ι X) (N : ℕ) : ‖F.prefixSeq N‖ ≤ ‖F‖ := by
  rw [norm_def, norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hle : ∀ k, ‖ι ((F.prefixSeq N).evalCLM x) k‖ ≤ ‖ι (F.evalCLM x) k‖ := fun k ↦ by
    rw [ι_evalCLM, ι_evalCLM, prefixSeq_toSeq]; split_ifs <;> simp
  exact ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle).trans (F.norm_eval_le x)

/-- Place a continuous linear functional `f : StrongDual 𝕜 X` at coordinate `0` and `0` elsewhere
in `WeakStarSeqSpace ι X`. -/
def singleFunctional (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)]
    (f : StrongDual 𝕜 X) : WeakStarSeqSpace ι X where
  toSeq n := if n = 0 then f else 0
  mem_weakStarSeq x := by
    have hSpan : HasFinSpanSeq ι := Fact.out
    refine ⟨f x • hSpan.unitVec 0, funext fun n ↦ ?_⟩
    simp only [map_smul, Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul, unitSeq_apply]
    split_ifs <;> simp

/-- Coordinate evaluation of `WeakStarSeqSpace.singleFunctional`. -/
@[simp] theorem singleFunctional_toSeq (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)]
    (f : StrongDual 𝕜 X) (n : ℕ) :
    (singleFunctional ι f).toSeq n = if n = 0 then f else 0 := (rfl)

/-- Exact norm of `WeakStarSeqSpace.singleFunctional ι f`: `‖f‖ * ‖unitVec 0‖`. -/
theorem norm_singleFunctional [CompleteSpace E] [CompleteSpace X] [Fact (IsBKSpace ι)]
    [Fact (HasFinSpanSeq ι)] (f : StrongDual 𝕜 X) :
    ‖singleFunctional ι f‖ = ‖f‖ * ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ := by
  have hBK : IsBKSpace ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
  have heval (x : X) : (singleFunctional ι f).evalCLM x = f x • hSpan.unitVec 0 :=
    hBK.injective (funext fun n ↦ by
      simp only [ι_evalCLM, singleFunctional_toSeq, map_smul, Pi.smul_apply,
        hSpan.apply_unitVec, smul_eq_mul, unitSeq_apply]
      split_ifs <;> simp)
  rw [norm_def]; refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [heval x, norm_smul]
    exact (mul_le_mul_of_nonneg_right (f.le_opNorm x) (norm_nonneg _)).trans_eq (by ring)
  · have hpos : 0 < ‖hSpan.unitVec 0‖ := hSpan.norm_unitVec_pos 0
    refine (le_div_iff₀ hpos).1 (ContinuousLinearMap.opNorm_le_bound f (by positivity) fun x ↦ ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, ← norm_smul, ← heval x]
    exact (singleFunctional ι f).evalCLM.le_opNorm x

end PrefixOfFinAndSingle

end WeakStarSeqSpace

end SequenceSpace
