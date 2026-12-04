/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.PoissonCube

/-!
# Orthogonal Counting Additivity and Cube Weyl Asymptotics

Establishes Steps 1–2 of the Birman–Solomyak weak-Schatten Weyl asymptotics
 on $L^2(\mathbb{R}^d)$
($d \ge 1$, $\tau > 0$, $p = d / \tau$):

1. **Orthogonal counting-function additivity & periodic adjoints**: exact counting-function
   additivity `ContinuousLinearMap.singularValueCount_sum_eq_of_pairwise_orthogonal`, additive
   weak-Schatten limits `ContinuousLinearMap.tendsto_asymptotic_sum_of_pairwise_orthogonal`,
   and right-side collar bounds via `adjoint_periodicCubeOperatorCLM`.
2. **Single-cube Weyl asymptotics (Step 1)**: on an open cube $Q = Q^\circ_{c, L}$,
   $\mathbf{1}_Q (B_0 T_{b(2\pi \cdot)} A_0) \mathbf{1}_Q - P_{c, L} \in
   \mathcal{S}_{d/\tau, \infty}^0$,
   transferring `periodicCubeAsymptotics_cutoffHomog` to `cubeAsymptotics_cutoffHomog`.
3. **Disjoint-cube off-diagonal pseudolocality & finite-union asymptotics (Step 2)**: for disjoint
   open cubes $Q_1, Q_2$, $\mathbf{1}_{Q_2} (B_0 T_{b(2\pi \cdot)} A_0) \mathbf{1}_{Q_1} \in
   \mathcal{S}_{d/\tau, \infty}^0$, so finite pairwise-disjoint cube families add their Weyl limits
   in `disjointCubesAsymptotics_cutoffHomog`.

## Main declarations

- `ContinuousLinearMap.singularValueCount_sum_eq_of_pairwise_orthogonal`
- `ContinuousLinearMap.tendsto_asymptotic_sum_of_pairwise_orthogonal`
- `MeasureTheory.Lp.exists_right_collar_weakSchattenENorm_operatorFourierMultiplierCLM_le`
- `MeasureTheory.Lp.memWeakSchattenZero_openEuclideanCube_sub_periodic_cutoffHomog`
- `MeasureTheory.Lp.cubeAsymptotics_cutoffHomog`
- `MeasureTheory.Lp.memWeakSchattenZero_offDiagonal_openEuclideanCube_cutoffHomog`
- `MeasureTheory.Lp.disjointCubesAsymptotics_cutoffHomog`
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Module Set Topology
open scoped BigOperators BoundedContinuousFunction ComplexConjugate ComplexInnerProductSpace
  ContDiff ENNReal FourierTransform InnerProduct InnerProductSpace lp NNReal Pointwise
  RealInnerProductSpace

namespace ContinuousLinearMap

section PairwiseOrthogonalEq

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem norm_sum_sq_of_pairwise_inner_zero {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_𝕜 = 0) :
    ‖∑ k ∈ s, f k‖ ^ 2 = ∑ k ∈ s, ‖f k‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hinner : ⟪f a, ∑ k ∈ s, f k⟫_𝕜 = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun k hk ↦
        horth a (Finset.mem_insert_self a s) k (Finset.mem_insert_of_mem hk) fun h ↦ ha (h ▸ hk)
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ k ∈ s, f k) hinner
    simp only [← sq] at hpyth
    rw [hpyth, ih fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

omit [CompleteSpace E] in
private theorem rank_iSup_of_pairwise_inner_zero {ι : Type*} (s : Finset ι)
    (W : ι → Submodule 𝕜 E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_𝕜 = 0) :
    Module.rank 𝕜 ↥(⨆ k ∈ s, W k : Submodule 𝕜 E) = ∑ k ∈ s, Module.rank 𝕜 (W k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ k ∈ insert a s, W k) = W a ⊔ ⨆ k ∈ s, W k := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    have horth_sup : ∀ u ∈ W a, ∀ v ∈ ⨆ k ∈ s, W k, ⟪u, v⟫_𝕜 = 0 := fun u hu v hv ↦ by
      have hv_orth : v ∈ (Submodule.span 𝕜 {u})ᗮ := by
        refine IsConcreteLE.le_iff.mp (iSup₂_le fun k hk w hw ↦ ?_) hv
        rw [Submodule.mem_orthogonal]; intro z hz
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [inner_smul_left,
          horth a (Finset.mem_insert_self a s) k (Finset.mem_insert_of_mem hk)
            (fun h ↦ ha (h ▸ hk)) u hu w hw, mul_zero]
      exact (Submodule.mem_orthogonal (Submodule.span 𝕜 {u}) v).mp hv_orth u
        (Submodule.subset_span rfl)
    have hdisj : Disjoint (W a) (⨆ k ∈ s, W k) := Submodule.disjoint_def.mpr fun x hx1 hx2 ↦
      inner_self_eq_zero.mp (horth_sup x hx1 x hx2)
    have hr := Submodule.rank_sup_add_rank_inf_eq (W a) (⨆ k ∈ s, W k)
    rw [hdisj.eq_bot, rank_bot, add_zero] at hr
    rw [hsup, hr, ih fun i hi j hj hij u hu v hv ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij u hu v hv]

omit [CompleteSpace E] in
private theorem mem_iSup_of_pairwise_inner_zero {ι : Type*} (s : Finset ι)
    (W : ι → Submodule 𝕜 E) {x : E} (hx : x ∈ ⨆ k ∈ s, W k) :
    ∃ w : ι → E, (∀ k ∈ s, w k ∈ W k) ∧ x = ∑ k ∈ s, w k := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [hx]⟩
  | @insert a s ha ih =>
    have hsup : (⨆ k ∈ insert a s, W k) = W a ⊔ ⨆ k ∈ s, W k := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    rw [hsup, Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := ih hv
    refine ⟨fun k ↦ if k = a then u else w k, fun k hk ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hk with rfl | hk'
      · simpa using hu
      · simp [ne_of_mem_of_not_mem hk' ha, hw k hk']
    · rw [Finset.sum_insert ha]; simp only [↓reduceIte]
      exact congrArg (u + ·) (Finset.sum_congr rfl fun k hk ↦ by
        simp [ne_of_mem_of_not_mem hk ha])

/-- **Counting-function additivity for pairwise orthogonal finite sums:** if `X k` have pairwise
orthogonal ranges (`(X i)† ∘L X j = 0`) and co-ranges (`X i ∘L (X j)† = 0`) for `i ≠ j` in `s`,
then `N(t; ∑ k ∈ s, X k) = ∑ k ∈ s, N(t; X k)` for every `0 ≤ t`. -/
theorem singularValueCount_sum_eq_of_pairwise_orthogonal {ι : Type*} (s : Finset ι)
    (X : ι → E →L[𝕜] F) (hrange : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (X i)† ∘L X j = 0)
    (hdom : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i ∘L (X j)† = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∑ k ∈ s, X k).singularValueCount t = ∑ k ∈ s, (X k).singularValueCount t := by
  classical
  refine le_antisymm (singularValueCount_sum_le_of_pairwise_orthogonal s X hrange hdom ht) ?_
  have hbound : ∀ n : ι → ℕ, (∀ k ∈ s, (n k : ℕ∞) ≤ (X k).singularValueCount t) →
      ((∑ k ∈ s, n k : ℕ) : ℕ∞) ≤ (∑ k ∈ s, X k).singularValueCount t := fun n hn ↦ by
    by_cases hsum0 : ∑ k ∈ s, n k = 0
    · simp [hsum0]
    set s' := s.filter fun k ↦ 0 < n k
    have hs'_ne : s'.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      apply hsum0; refine Finset.sum_eq_zero fun k hk ↦ Nat.eq_zero_of_not_pos fun hpos ↦ ?_
      have : k ∈ s' := Finset.mem_filter.mpr ⟨hk, hpos⟩
      rw [hem] at this; exact Finset.notMem_empty k this
    have hlt_t : ∀ k ∈ s', t < ((X k).singularValue (n k - 1) : ℝ) := fun k hk ↦ by
      have hk_mem : k ∈ s := (Finset.mem_filter.mp hk).1
      have hk_pos : 0 < n k := (Finset.mem_filter.mp hk).2
      have hlt_cnt : ((n k - 1 : ℕ) : ℕ∞) < (X k).singularValueCount t :=
        lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hk_pos Nat.zero_lt_one) (hn k hk_mem)
      exact lt_singularValueCount_iff.mp hlt_cnt
    obtain ⟨k₀, hk₀, hmin⟩ := s'.exists_min_image (fun k ↦ ((X k).singularValue (n k - 1) : ℝ))
      hs'_ne
    set c : ℝ := (t + ((X k₀).singularValue (n k₀ - 1) : ℝ)) / 2
    have htc : t < c := by dsimp only [c]; linarith [hlt_t k₀ hk₀]
    have hc_pos : 0 < c := ht.trans_lt htc
    have hc_lt : ∀ k ∈ s', ∀ m < n k, c < ((X k).singularValue m : ℝ) := fun k hk m hm ↦ by
      have hle_m : ((X k).singularValue (n k - 1) : ℝ) ≤ (X k).singularValue m :=
        NNReal.coe_le_coe.mpr ((X k).antitone_singularValue (Nat.le_pred_of_lt hm))
      dsimp only [c]; linarith [hmin k hk, hle_m, hlt_t k₀ hk₀]
    let K : ι → Submodule 𝕜 E := fun k ↦ (LinearMap.ker (X k : E →ₗ[𝕜] F))ᗮ
    have hK_proj (k : ι) : (K k).HasOrthogonalProjection :=
      let _ : CompleteSpace (K k) := (Submodule.isClosed_orthogonal _).completeSpace_coe
      Submodule.HasOrthogonalProjection.ofCompleteSpace (K k)
    let P : ι → E →L[𝕜] E := fun k ↦ let _ := hK_proj k; (K k).starProjection
    have hXP (k : ι) (x : E) : X k (P k x) = X k x := by
      let _ := hK_proj k
      have hsub' : x - P k x ∈ (K k)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have hker_cl : (LinearMap.ker (X k : E →ₗ[𝕜] F)).topologicalClosure =
          LinearMap.ker (X k : E →ₗ[𝕜] F) :=
        le_antisymm
          (Submodule.topologicalClosure_minimal _ le_rfl
            (isClosed_eq (X k).continuous continuous_const))
          (Submodule.le_topologicalClosure _)
      rw [show (K k)ᗮ = LinearMap.ker (X k : E →ₗ[𝕜] F) from by
        dsimp only [K]; rw [Submodule.orthogonal_orthogonal_eq_closure, hker_cl]] at hsub'
      have hker : X k (x - P k x) = 0 := hsub'
      rw [map_sub, sub_eq_zero] at hker; exact hker.symm
    have hW_exists (k : ι) (hk : k ∈ s) :
        ∃ W : Submodule 𝕜 E, W ≤ K k ∧ Module.rank 𝕜 W = n k ∧
          ∀ y ∈ W, c * ‖y‖ ≤ ‖X k y‖ := by
      by_cases hk0 : n k = 0
      · exact ⟨⊥, bot_le, by simp [hk0], fun y hy ↦ by simp at hy; simp [hy]⟩
      · have hk' : k ∈ s' := Finset.mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hk0⟩
        obtain ⟨V, hVr, hVc⟩ :=
          (TauCeti.HasMinMaxLowerBound.of_completeSpace
            (𝕜 := 𝕜) (E := E) (F := F)).exists_rank_eq_coercive
            (X k) hc_pos.le (fun m hm ↦ hc_lt k hk' m hm)
        refine ⟨V.map (P k : E →ₗ[𝕜] E), ?_, ?_, ?_⟩
        · rintro _ ⟨x, _, rfl⟩; let _ := hK_proj k; exact Submodule.starProjection_apply_mem _ x
        · let f : V →ₗ[𝕜] E := (P k : E →ₗ[𝕜] E).comp V.subtype
          have hf : Function.Injective f := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ Subtype.ext <| by
            have hPx : P k (x - y) = 0 := by
              change (P k : E →ₗ[𝕜] E) (x - y) = 0; rw [map_sub, sub_eq_zero]; exact hxy
            have hXx : X k (x - y) = 0 := by rw [← hXP k (x - y), hPx, map_zero]
            have hnorm : c * ‖x - y‖ ≤ 0 := (hVc (x - y) (V.sub_mem hx hy)).trans
              (by rw [hXx, norm_zero])
            exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
              (nonpos_of_mul_nonpos_right hnorm hc_pos) (norm_nonneg (x - y))))
          have hmap : V.map (P k : E →ₗ[𝕜] E) = (⊤ : Submodule 𝕜 V).map f := by
            ext z; simp [f]
          rw [hmap, rank_map_eq hf, rank_top]; exact hVr
        · rintro _ ⟨x, hx, rfl⟩
          change c * ‖P k x‖ ≤ ‖X k (P k x)‖
          rw [hXP k x]
          let _ := hK_proj k
          exact (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ x)
            hc_pos.le).trans (hVc x hx)
    choose W hWK hWr hWc using fun k : {k // k ∈ s} ↦ hW_exists k.1 k.2
    let W' : ι → Submodule 𝕜 E := fun k ↦ if hk : k ∈ s then W ⟨k, hk⟩ else ⊥
    have hker_orth : ∀ j : ι,
        K j = (LinearMap.range ((X j)† : F →ₗ[𝕜] E)).topologicalClosure := fun j ↦ by
      have h1 : LinearMap.ker (X j : E →ₗ[𝕜] F) =
          (LinearMap.range ((X j)† : F →ₗ[𝕜] E))ᗮ := by
        ext a; simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range,
          forall_exists_index, forall_apply_eq_imp_iff]
        refine ⟨fun ha w ↦ ?_, fun ha ↦ ext_inner_left 𝕜 fun w ↦ ?_⟩
        · change ⟪((X j)†) w, a⟫_𝕜 = 0
          rw [(X j).adjoint_inner_left a w, show X j a = 0 from ha, inner_zero_right]
        · change ⟪w, X j a⟫_𝕜 = ⟪w, 0⟫_𝕜
          rw [inner_zero_right, ← (X j).adjoint_inner_left a w]; exact ha w
      dsimp only [K]; rw [h1, Submodule.orthogonal_orthogonal_eq_closure]
    have hX_kill_K : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ y ∈ K j, X i y = 0 :=
      fun i hi j hj hij y hy ↦ by
        have hrange_le : LinearMap.range ((X j)† : F →ₗ[𝕜] E) ≤
            LinearMap.ker (X i : E →ₗ[𝕜] F) := by
          rintro _ ⟨w, rfl⟩; change (X i ∘L (X j)†) w = 0; rw [hdom i hi j hj hij]; simp
        exact Submodule.topologicalClosure_minimal _ hrange_le
          (isClosed_eq (X i).continuous continuous_const) (hker_orth j ▸ hy)
    have hW'_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ W' i, ∀ v ∈ W' j, ⟪u, v⟫_𝕜 = 0 :=
      fun i hi j hj hij u hu v hv ↦ by
        have hu' : u ∈ K i := hWK ⟨i, hi⟩ (by simpa [W', hi] using hu)
        have hv' : v ∈ K j := hWK ⟨j, hj⟩ (by simpa [W', hj] using hv)
        exact inner_eq_zero_symm.mp (hu' v (hX_kill_K i hi j hj hij v hv'))
    have hX_kill : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ v ∈ W' j, X i v = 0 :=
      fun i hi j hj hij v hv ↦
        hX_kill_K i hi j hj hij v (hWK ⟨j, hj⟩ (by simpa [W', hj] using hv))
    set Wtot : Submodule 𝕜 E := ⨆ k ∈ s, W' k
    have hWtot_rank : ((∑ k ∈ s, n k - 1 : ℕ) : Cardinal) < Module.rank 𝕜 Wtot := by
      rw [rank_iSup_of_pairwise_inner_zero s W' hW'_orth]
      have hreq : ∑ k ∈ s, Module.rank 𝕜 (W' k) = ((∑ k ∈ s, n k : ℕ) : Cardinal) := by
        rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hW'k : W' k = W ⟨k, hk⟩ := by simp [W', hk]
        rw [hW'k]; exact hWr ⟨k, hk⟩
      rw [hreq]; exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero hsum0) Nat.zero_lt_one
    have hWtot_coerc : ∀ x ∈ Wtot, c * ‖x‖ ≤ ‖(∑ k ∈ s, X k) x‖ := fun x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := mem_iSup_of_pairwise_inner_zero s W' hx
      have hXw : (∑ i ∈ s, X i) (∑ j ∈ s, w j) = ∑ k ∈ s, X k (w k) := by
        rw [sum_apply]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_sum, Finset.sum_eq_single i (fun j hj hji ↦ hX_kill i hi j hj hji.symm (w j)
          (hw j hj)) (fun h ↦ absurd hi h)]
      have horth_X : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪X i (w i), X j (w j)⟫_𝕜 = 0 :=
        fun i hi j hj hij ↦ by
          rw [← adjoint_inner_right]
          change ⟪w i, ((X i)† ∘L X j) (w j)⟫_𝕜 = 0
          rw [hrange i hi j hj hij, zero_apply, inner_zero_right]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hXw, mul_pow, norm_sum_sq_of_pairwise_inner_zero s _ horth_X,
        norm_sum_sq_of_pairwise_inner_zero s w fun i hi j hj hij ↦
          hW'_orth i hi j hj hij (w i) (hw i hi) (w j) (hw j hj), Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (hWc ⟨k, hk⟩ (w k) (by simpa [W', hk] using hw k hk)) 2
    have hsv := (∑ k ∈ s, X k).le_singularValue_of_lt_rank hWtot_rank hWtot_coerc
    have hlt_sv : t < ((∑ k ∈ s, X k).singularValue (∑ k ∈ s, n k - 1) : ℝ) := htc.trans_le hsv
    have hlt_cnt : ((∑ k ∈ s, n k - 1 : ℕ) : ℕ∞) < (∑ k ∈ s, X k).singularValueCount t :=
      lt_singularValueCount_iff.mpr hlt_sv
    have heq_cnt : ((∑ k ∈ s, n k : ℕ) : ℕ∞) = ((∑ k ∈ s, n k - 1 : ℕ) : ℕ∞) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero hsum0)).symm
    rw [heq_cnt]; exact Order.add_one_le_of_lt hlt_cnt
  by_cases htop : ∃ k ∈ s, (X k).singularValueCount t = ⊤
  · obtain ⟨k₀, hk₀, hkt⟩ := htop
    have htop_sum : ∑ i ∈ s, (X i).singularValueCount t = ⊤ :=
      top_unique (hkt ▸ Finset.single_le_sum (f := fun i ↦ (X i).singularValueCount t)
        (fun _ _ ↦ zero_le) hk₀)
    rw [htop_sum, top_le_iff, eq_top_iff, ← ENat.iSup_natCast]
    refine iSup_le fun N ↦ ?_
    have hN := hbound (fun k ↦ if k = k₀ then N else 0) fun k _ ↦ by
      split_ifs with h
      · subst h; rw [hkt]; exact le_top
      · simp
    simpa [Finset.sum_ite_eq', hk₀] using hN
  · push Not at htop
    let n : ι → ℕ := fun k ↦ ((X k).singularValueCount t).toNat
    have hn_coe (k : ι) (hk : k ∈ s) : (n k : ℕ∞) = (X k).singularValueCount t :=
      ENat.natCast_toNat (htop k hk)
    rw [show ∑ k ∈ s, (X k).singularValueCount t = ((∑ k ∈ s, n k : ℕ) : ℕ∞) by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun k hk ↦ (hn_coe k hk).symm]
    exact hbound n fun k hk ↦ (hn_coe k hk).le

/-- Asymptotic Weyl functionals add over finite pairwise-orthogonal operator sums whose summands
each admit matching upper and lower weak-Schatten limits. -/
theorem tendsto_asymptotic_sum_of_pairwise_orthogonal {ι : Type*} (s : Finset ι)
    {p : ℝ} (hp : 0 < p) (X : ι → E →L[𝕜] F) (L : ι → ℝ)
    (hL : ∀ k ∈ s, 0 ≤ L k)
    (hrange : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (X i)† ∘L X j = 0)
    (hdom : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i ∘L (X j)† = 0)
    (hmem : ∀ k ∈ s, (X k).MemWeakSchatten p)
    (hsup : ∀ k ∈ s, (X k).limsupWeakSchatten p ^ p = L k)
    (hinf : ∀ k ∈ s, (X k).liminfWeakSchatten p ^ p = L k) :
    (∑ k ∈ s, X k).MemWeakSchatten p ∧
      (∑ k ∈ s, X k).limsupWeakSchatten p ^ p = ∑ k ∈ s, L k ∧
      (∑ k ∈ s, X k).liminfWeakSchatten p ^ p = ∑ k ∈ s, L k := by
  classical
  have hS_mem : (∑ k ∈ s, X k).MemWeakSchatten p := MemWeakSchatten.sum hp hmem
  have ht_k : ∀ k ∈ s,
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p * ((X k).singularValueCount (t : ℝ) : ℝ≥0∞))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (L k))) := fun k hk ↦ by
    have hs_enn : (X k).limsupWeakSchattenENorm p ^ p = ENNReal.ofReal (L k) := by
      rw [← hsup k hk, limsupWeakSchatten_def,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
        ENNReal.ofReal_toReal (hmem k hk).limsupWeakSchattenENorm_ne_top]
    have hi_enn : (X k).liminfWeakSchattenENorm p ^ p = ENNReal.ofReal (L k) := by
      rw [← hinf k hk, liminfWeakSchatten_def,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
        ENNReal.ofReal_toReal (hmem k hk).liminfWeakSchattenENorm_ne_top]
    exact tendsto_of_liminf_eq_limsup
      ((X k).liminfWeakSchattenENorm_rpow_eq_liminf_singularValueCount hp ▸ hi_enn)
      ((X k).limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp ▸ hs_enn)
  have ht_sum : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p *
      ((∑ k ∈ s, X k).singularValueCount (t : ℝ) : ℝ≥0∞)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (∑ k ∈ s, L k))) := by
    have hsum_fn : (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p *
        ((∑ k ∈ s, X k).singularValueCount (t : ℝ) : ℝ≥0∞)) =
        fun t : ℝ≥0 ↦ ∑ k ∈ s, (t : ℝ≥0∞) ^ p * ((X k).singularValueCount (t : ℝ) : ℝ≥0∞) := by
      ext t
      rw [singularValueCount_sum_eq_of_pairwise_orthogonal s X hrange hdom t.coe_nonneg]
      have hcast : ∀ (u : Finset ι) (f : ι → ℕ∞),
          ((∑ k ∈ u, f k : ℕ∞) : ℝ≥0∞) = ∑ k ∈ u, (f k : ℝ≥0∞) := fun u f ↦ by
        induction u using Finset.induction_on with
        | empty => simp
        | @insert a u ha ih =>
          rw [Finset.sum_insert ha, ENat.toENNReal_add, ih,
            Finset.sum_insert ha]
      rw [hcast, Finset.mul_sum]
    rw [hsum_fn, ENNReal.ofReal_sum_of_nonneg hL]
    exact tendsto_finsetSum s ht_k
  have hsup_enn : (∑ k ∈ s, X k).limsupWeakSchattenENorm p ^ p =
      ENNReal.ofReal (∑ k ∈ s, L k) :=
    ((∑ k ∈ s, X k).limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp).trans
      ht_sum.limsup_eq
  have hinf_enn : (∑ k ∈ s, X k).liminfWeakSchattenENorm p ^ p =
      ENNReal.ofReal (∑ k ∈ s, L k) :=
    ((∑ k ∈ s, X k).liminfWeakSchattenENorm_rpow_eq_liminf_singularValueCount hp).trans
      ht_sum.liminf_eq
  refine ⟨hS_mem, ?_, ?_⟩
  · rw [limsupWeakSchatten_def, ENNReal.toReal_rpow, hsup_enn,
      ENNReal.toReal_ofReal (Finset.sum_nonneg hL)]
  · rw [liminfWeakSchatten_def, ENNReal.toReal_rpow, hinf_enn,
      ENNReal.toReal_ofReal (Finset.sum_nonneg hL)]

end PairwiseOrthogonalEq

end ContinuousLinearMap

namespace MeasureTheory.Lp

section AdjointCollarAndPeriodic

private theorem adjoint_toSpanSingleton_compLpL {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (v : E) :
    ((ContinuousLinearMap.toSpanSingleton ℂ v).compLpL 2 μ)† =
      (innerSL ℂ v).compLpL 2 μ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(innerSL ℂ v).coeFn_compLpL f,
    (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLpL g] with x h1 h2
  rw [h1, h2, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply, inner_smul_right,
    RCLike.inner_apply, inner_conj_symm, mul_comm]

private theorem adjoint_innerSL_compLpL {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (v : E) :
    ((innerSL ℂ v).compLpL 2 μ)† =
      (ContinuousLinearMap.toSpanSingleton ℂ v).compLpL 2 μ := by
  rw [← adjoint_toSpanSingleton_compLpL v, ContinuousLinearMap.adjoint_adjoint]

private theorem adjoint_extendByZeroComapₗᵢ {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : Set α} (hS : MeasurableSet S) :
    ((extendByZeroComapₗᵢ (E := E) ℂ μ (p := 2) hS).toContinuousLinearMap)† =
      restrictComapCLM ℂ μ 2 hS := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  have hf : ∀ᵐ x ∂μ.comap ((↑) : S → α),
      ⟪(restrictComapCLM (E := E) ℂ μ 2 hS f : S → E) x, (g : S → E) x⟫_ℂ =
      ⟪(f : α → E) x.1, (g : S → E) x⟫_ℂ :=
    (coeFn_restrictComapCLM (𝕜 := ℂ) hS f).mono fun x hx ↦ by rw [hx, Function.comp_apply]
  rw [integral_congr_ae hf]
  have hg : (fun x : α ↦ ⟪(f : α → E) x,
      ((extendByZeroComapₗᵢ (E := E) ℂ μ (p := 2) hS).toContinuousLinearMap g :
        Lp E 2 μ) x⟫_ℂ) =ᵐ[μ]
      S.indicator (fun x ↦ ⟪(f : α → E) x,
        Function.extend ((↑) : S → α) (⇑g) 0 x⟫_ℂ) := by
    filter_upwards [coeFn_extendByZeroComapₗᵢ (𝕜 := ℂ) hS g] with x hx
    rw [LinearIsometry.coe_toContinuousLinearMap, hx]
    by_cases hxS : x ∈ S
    · simp [hxS]
    · have hnot : ¬∃ z : S, (z : α) = x := fun ⟨z, hz⟩ ↦ hxS (hz ▸ z.2)
      rw [Set.indicator_of_notMem hxS, Function.extend_apply' _ _ _ hnot, Pi.zero_apply,
        inner_zero_right]
  rw [integral_congr_ae hg, integral_indicator hS, ← integral_subtype_comap hS]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [Subtype.coe_injective.extend_apply _ _ x])

private theorem eq_of_forall_cubeFourierBasis {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {T₁ T₂ : Lp ℂ 2 (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))) →L[ℂ] G}
    (h : ∀ k : Fin d → ℤ, T₁ (cubeFourierBasis c hL k) = T₂ (cubeFourierBasis c hL k)) :
    T₁ = T₂ := by
  ext1 f; have h1 := ((cubeFourierBasis c hL).hasSum_repr f).mapL T₁
  have h2 := ((cubeFourierBasis c hL).hasSum_repr f).mapL T₂
  have hcongr : (fun k ↦ T₁ ((cubeFourierBasis c hL).repr f k • cubeFourierBasis c hL k)) =
      (fun k ↦ T₂ ((cubeFourierBasis c hL).repr f k • cubeFourierBasis c hL k)) :=
    funext fun k ↦ by simp only [map_smul, h]
  rw [hcongr] at h1; exact h1.unique h2

private theorem inner_cubeFourierBasis_periodicFourierMultiplierCLM
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (σ : ℓ^∞(Fin d → ℤ, ℂ)) (k : Fin d → ℤ)
    (g : Lp ℂ 2 (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d)))) :
    ⟪cubeFourierBasis c hL k, periodicFourierMultiplierCLM c hL σ g⟫_ℂ =
      σ k * ⟪cubeFourierBasis c hL k, g⟫_ℂ := by
  have heq : (innerSL ℂ (cubeFourierBasis c hL k)).comp
        (periodicFourierMultiplierCLM c hL σ) =
      σ k • innerSL ℂ (cubeFourierBasis c hL k) := by
    refine eq_of_forall_cubeFourierBasis c hL fun m ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      innerSL_apply_apply, periodicFourierMultiplierCLM_cubeFourierBasis, inner_smul_right,
      smul_eq_mul]
    by_cases hmk : m = k
    · subst hmk; rfl
    · have h0 := (cubeFourierBasis c hL).orthonormal.inner_eq_zero (Ne.symm hmk)
      rw [h0, mul_zero, mul_zero]
  exact congrArg (fun T ↦ T g) heq

private theorem adjoint_periodicFourierMultiplierCLM {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) (σ : ℓ^∞(Fin d → ℤ, ℂ)) :
    (periodicFourierMultiplierCLM c hL σ)† =
      periodicFourierMultiplierCLM c hL
        (mkBoundedSeq (fun k ↦ star (σ k)) (C := ‖σ‖) fun k ↦ by
          rw [norm_star]; exact lp.norm_apply_le_norm (by simp) σ k) := by
  let σ' := mkBoundedSeq (fun k ↦ star (σ k)) (C := ‖σ‖) fun k ↦ by
    rw [norm_star]; exact lp.norm_apply_le_norm (by simp) σ k
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  have h1 : ∀ u, ⟪g, periodicFourierMultiplierCLM c hL σ' u⟫_ℂ =
      ⟪periodicFourierMultiplierCLM c hL σ g, u⟫_ℂ := by
    have heq : (innerSL ℂ g).comp (periodicFourierMultiplierCLM c hL σ') =
        innerSL ℂ (periodicFourierMultiplierCLM c hL σ g) := by
      refine eq_of_forall_cubeFourierBasis c hL fun k ↦ ?_
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        periodicFourierMultiplierCLM_cubeFourierBasis, inner_smul_right,
        innerSL_apply_apply]
      dsimp only [σ']
      rw [mkBoundedSeq_apply, ← inner_conj_symm g (cubeFourierBasis c hL k),
        ← inner_conj_symm (periodicFourierMultiplierCLM c hL σ g) (cubeFourierBasis c hL k),
        inner_cubeFourierBasis_periodicFourierMultiplierCLM, map_mul]
      rfl
    exact fun u ↦ congrArg (fun T ↦ T u) heq
  calc ⟪periodicFourierMultiplierCLM c hL σ' f, g⟫_ℂ
      = starRingEnd ℂ ⟪g, periodicFourierMultiplierCLM c hL σ' f⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪periodicFourierMultiplierCLM c hL σ g, f⟫_ℂ := congrArg _ (h1 f)
    _ = ⟪f, periodicFourierMultiplierCLM c hL σ g⟫_ℂ := inner_conj_symm _ _

private theorem adjoint_restrictComapCLM {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : Set α} (hS : MeasurableSet S) :
    (restrictComapCLM (E := E) ℂ μ 2 hS)† =
      (extendByZeroComapₗᵢ (E := E) ℂ μ (p := 2) hS).toContinuousLinearMap := by
  rw [← adjoint_extendByZeroComapₗᵢ μ hS, ContinuousLinearMap.adjoint_adjoint]

private theorem periodicCubeOperatorCLM_summand_adjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (v₁ : H₁) (v₂ : H₂)
    (σ_orig σ_adj : ℓ^∞(Fin d → ℤ, ℂ))
    (hseq : ∀ k, σ_adj k = star (σ_orig k)) :
    let hQ := measurableSet_openEuclideanCube c L
    ((ContinuousLinearMap.toSpanSingleton ℂ v₂).compLpL 2 volume ∘L
      (extendByZeroComapₗᵢ ℂ volume (p := 2) hQ).toContinuousLinearMap ∘L
      periodicFourierMultiplierCLM c hL σ_orig ∘L
      restrictComapCLM ℂ volume 2 hQ ∘L
      (innerSL ℂ v₁).compLpL 2 volume)† =
    ((ContinuousLinearMap.toSpanSingleton ℂ v₁).compLpL 2 volume ∘L
      (extendByZeroComapₗᵢ ℂ volume (p := 2) hQ).toContinuousLinearMap ∘L
      periodicFourierMultiplierCLM c hL σ_adj ∘L
      restrictComapCLM ℂ volume 2 hQ ∘L
      (innerSL ℂ v₂).compLpL 2 volume) := by
  intro hQ
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
    adjoint_toSpanSingleton_compLpL, adjoint_extendByZeroComapₗᵢ,
    adjoint_periodicFourierMultiplierCLM, adjoint_restrictComapCLM, adjoint_innerSL_compLpL]
  refine congrArg (_ ∘L ·) (congrArg (_ ∘L ·) (congrArg (· ∘L _) ?_))
  congr 1
  ext k
  exact (hseq k).symm

private theorem adjoint_periodicCubeOperatorCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (M : (Fin d → ℤ) → H₁ →L[ℂ] H₂) {C : ℝ} (hM : ∀ k, ‖M k‖ ≤ C) :
    (periodicCubeOperatorCLM c hL M hM)† =
      periodicCubeOperatorCLM c hL (fun k ↦ (M k)†) (fun k ↦ by simpa using hM k) := by
  rw [periodicCubeOperatorCLM_def, periodicCubeOperatorCLM_def]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine periodicCubeOperatorCLM_summand_adjoint c hL _ _ _ _ fun k ↦ ?_
  rw [mkBoundedSeq_apply, mkBoundedSeq_apply, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm]
  rfl

theorem exists_right_collar_weakSchattenENorm_operatorFourierMultiplierCLM_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {Q' : Set (EuclideanSpace ℝ (Fin d))} (hQ' : MeasurableSet Q')
    (hQ'_bdd : Bornology.IsBounded Q') :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S),
      volume S ≠ ⊤ → ∀ {R M₀ : ℝ}, 0 < R → 0 ≤ M₀ →
      ∀ M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ η ∂volume, R ≤ ‖η‖ → ‖M η‖ ≤ M₀ * ‖η‖ ^ (-τ)) →
      (indicatorMulCLM (F := H₂) Q' hQ' ∘L operatorFourierMultiplierCLM M ∘L
        indicatorMulCLM (F := H₁) S hS).weakSchattenENorm ((d : ℝ) / τ) ≤
        ENNReal.ofReal (C * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖M‖ * (1 + R ^ 2) ^ (τ / 2)) *
          (volume.real S) ^ (min (τ / 2) ((d : ℝ) / 4) / (d : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_collar_weakSchattenENorm_indicator_operatorFourierMultiplierCLM_le
      (H₁ := H₂) (H₂ := H₁) hd hτ hQ' hQ'_bdd
  refine ⟨C, hC_pos, fun {S} hS hS_fin {R M₀} hR hM₀ M hM ↦ ?_⟩
  let M_adj : Lp (H₂ →L[ℂ] H₁) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ContinuousLinearMap.adjointRealCLM.compLp M
  have hnorm_adj_ae : ∀ᵐ η ∂volume, ‖M_adj η‖ ≤ ‖M η‖ := by
    filter_upwards [ContinuousLinearMap.adjointRealCLM.coeFn_compLp M] with η h1
    rw [h1, ContinuousLinearMap.adjointRealCLM_apply]; simp
  have hnorm_adj : ‖M_adj‖ ≤ ‖M‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top M)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable M_adj) hnorm_adj_ae)
  have hM_adj_ae : ∀ᵐ η ∂volume, R ≤ ‖η‖ → ‖M_adj η‖ ≤ M₀ * ‖η‖ ^ (-τ) := by
    filter_upwards [ContinuousLinearMap.adjointRealCLM.coeFn_compLp M, hM] with η h1 h2 hRη
    rw [h1, ContinuousLinearMap.adjointRealCLM_apply]; simpa using h2 hRη
  have h_eq_adj : (indicatorMulCLM (F := H₂) Q' hQ' ∘L operatorFourierMultiplierCLM M ∘L
      indicatorMulCLM (F := H₁) S hS)† =
      indicatorMulCLM (F := H₁) S hS ∘L operatorFourierMultiplierCLM M_adj ∘L
        indicatorMulCLM (F := H₂) Q' hQ' := by
    simp only [adjoint_comp, adjoint_indicatorMulCLM, adjoint_operatorFourierMultiplierCLM,
      comp_assoc]
    rfl
  rw [← weakSchattenENorm_adjoint, h_eq_adj]
  refine (hC hS hS_fin hR hM₀ M_adj hM_adj_ae).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

private theorem exists_right_collar_weakSchattenENorm_periodicCubeOperatorCLM_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    ∃ C_per : ℝ, 0 < C_per ∧
      ∀ {C₀ M₀ : ℝ}, 0 ≤ C₀ → 0 ≤ M₀ →
        ∀ (M : (Fin d → ℤ) → H₁ →L[ℂ] H₂) (hM : ∀ k, ‖M k‖ ≤ C₀),
        (∀ k, k ≠ 0 → ‖M k‖ ≤ M₀ * ‖intLatticePoint k‖ ^ (-τ)) →
        ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S), volume S ≠ ⊤ →
        (periodicCubeOperatorCLM c hL M hM ∘L
          indicatorMulCLM (F := H₁) S hS).weakSchattenENorm ((d : ℝ) / τ) ≤
          ENNReal.ofReal (C_per * (C₀ + M₀) *
            (volume.real S) ^ (min (τ / 2) ((d : ℝ) / 4) / (d : ℝ))) := by
  obtain ⟨C_per, hC_pos, hC⟩ :=
    exists_collar_weakSchattenENorm_periodicCubeOperatorCLM_le (H₁ := H₂) (H₂ := H₁) hd hτ c hL
  refine ⟨C_per, hC_pos, fun {C₀ M₀} hC₀ hM₀ M hM hM_hi {S} hS hS_fin ↦ ?_⟩
  have h_eq_adj : (periodicCubeOperatorCLM c hL M hM ∘L indicatorMulCLM (F := H₁) S hS)† =
      indicatorMulCLM (F := H₁) S hS ∘L
        periodicCubeOperatorCLM c hL (fun k ↦ (M k)†) (fun k ↦ by simpa using hM k) := by
    rw [adjoint_comp, adjoint_indicatorMulCLM hS, adjoint_periodicCubeOperatorCLM]
  rw [← weakSchattenENorm_adjoint, h_eq_adj]
  exact hC hC₀ hM₀ (fun k ↦ (M k)†) (fun k ↦ by simpa using hM k)
    (fun k hk ↦ by simpa using hM_hi k hk) hS hS_fin

private theorem tendsto_openEuclideanCube_diff_volume_real {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun δ : ℝ ↦
        volume.real (openEuclideanCube c L \ openEuclideanCube c (L - 2 * δ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun δ : ℝ ↦ volume.real (openEuclideanCube c L \ openEuclideanCube c (L - 2 * δ)))
      =ᶠ[𝓝[>] 0] fun δ : ℝ ↦ L ^ d - (L - 2 * δ) ^ d := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with δ hδ
    have hLδ : 0 < L - 2 * δ := by linarith [hδ.2]
    have hsub : openEuclideanCube c (L - 2 * δ) ⊆ openEuclideanCube c L :=
      openEuclideanCube_mono c (by linarith [hδ.1])
    rw [measureReal_sdiff hsub (measurableSet_openEuclideanCube c _)
        (volume_openEuclideanCube_lt_top c L).ne,
      volume_real_openEuclideanCube c hL.le, volume_real_openEuclideanCube c hLδ.le]
  have ht : Tendsto (fun δ : ℝ ↦ L ^ d - (L - 2 * δ) ^ d) (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun δ : ℝ ↦ L - 2 * δ) (𝓝[>] 0) (𝓝 L) := by
      have h0 : ContinuousAt (fun δ : ℝ ↦ L - 2 * δ) 0 := by fun_prop
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    simpa [sub_self] using (tendsto_const_nhds (x := L ^ d)).sub (ht1.pow d)
  exact ht.congr' hev.symm

end AdjointCollarAndPeriodic

section SingleCubeStep1

private lemma cube_split_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {I₁ Q₁ C₁ : E →L[ℂ] E} {I₂ Q₂ C₂ : F →L[ℂ] F} (T P : E →L[ℂ] F)
    (h1 : I₁ = Q₁ + C₁) (h2 : I₂ = Q₂ + C₂)
    (hQP : I₂ ∘L P = P) (hPQ : P ∘L I₁ = P) :
    I₂ ∘L T ∘L I₁ - P =
      (Q₂ ∘L (T - P) ∘L Q₁) +
      (C₂ ∘L T ∘L I₁ + Q₂ ∘L T ∘L C₁ + -(C₂ ∘L P) + -(Q₂ ∘L P ∘L C₁)) := by
  have hL : I₂ ∘L T ∘L I₁ = Q₂ ∘L T ∘L Q₁ + Q₂ ∘L T ∘L C₁ + C₂ ∘L T ∘L I₁ := by
    conv_lhs => rw [h2, add_comp]
    conv_lhs => arg 1; rw [h1, comp_add, comp_add, ← comp_assoc]
    rfl
  have hP₁ : P = Q₂ ∘L P + C₂ ∘L P := by conv_lhs => rw [← hQP, h2, add_comp]
  have hP₂ : Q₂ ∘L P = Q₂ ∘L P ∘L Q₁ + Q₂ ∘L P ∘L C₁ := by
    conv_lhs => rw [← hPQ, h1, comp_add, comp_add]
  rw [hL]
  conv_lhs => rhs; rw [hP₁, hP₂]
  ext1 u
  simp only [add_apply, sub_apply, neg_apply, comp_apply, map_sub]
  abel

private lemma memWeakSchattenZero_comp_sub_swap {D E F G : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (L : F →L[ℂ] G) (A B : E →L[ℂ] F) (R : D →L[ℂ] E) {p : ℝ}
    (h : (L ∘L (B - A) ∘L R).MemWeakSchattenZero p) :
    (L ∘L (A - B) ∘L R).MemWeakSchattenZero p := by
  have heq : L ∘L (A - B) ∘L R = (-1 : ℂ) • (L ∘L (B - A) ∘L R) := by
    rw [neg_one_smul]
    ext1 u
    simp only [comp_apply, sub_apply, neg_apply, map_sub, neg_sub]
  rw [heq]
  have hiff := ContinuousLinearMap.memWeakSchattenZero_iff.mp h
  refine ContinuousLinearMap.memWeakSchattenZero_iff.mpr ⟨hiff.1, ?_⟩
  rw [limsupWeakSchattenENorm_smul hiff.1, eNorm_neg, eNorm_one, one_mul]
  exact hiff.2

private lemma four_term_limsup_rpow_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {p : ℝ} (hp : 0 < p) (A B C D : E →L[ℂ] F) {bound : ℝ≥0∞}
    (hA : A.weakSchattenENorm p ≤ bound) (hB : B.weakSchattenENorm p ≤ bound)
    (hC : C.weakSchattenENorm p ≤ bound) (hD : D.weakSchattenENorm p ≤ bound) :
    (A + B + C + D).limsupWeakSchattenENorm p ^ (p / (p + 1)) ≤ 4 * bound ^ (p / (p + 1)) := by
  have hr : 0 ≤ p / (p + 1) := (div_pos hp (by linarith)).le
  calc (A + B + C + D).limsupWeakSchattenENorm p ^ (p / (p + 1))
      ≤ (A + B + C + D).weakSchattenENorm p ^ (p / (p + 1)) :=
        ENNReal.rpow_le_rpow (limsupWeakSchattenENorm_le_weakSchattenENorm _ _) hr
    _ ≤ (A + B + C).weakSchattenENorm p ^ (p / (p + 1)) + D.weakSchattenENorm p ^ (p / (p + 1)) :=
        weakSchattenENorm_add_rpow_le hp _ _
    _ ≤ ((A + B).weakSchattenENorm p ^ (p / (p + 1)) + C.weakSchattenENorm p ^ (p / (p + 1))) +
          bound ^ (p / (p + 1)) :=
        add_le_add (weakSchattenENorm_add_rpow_le hp _ _) (ENNReal.rpow_le_rpow hD hr)
    _ ≤ ((A.weakSchattenENorm p ^ (p / (p + 1)) + B.weakSchattenENorm p ^ (p / (p + 1))) +
          bound ^ (p / (p + 1))) + bound ^ (p / (p + 1)) :=
        add_le_add (add_le_add (weakSchattenENorm_add_rpow_le hp _ _) (ENNReal.rpow_le_rpow hC hr))
          le_rfl
    _ ≤ ((bound ^ (p / (p + 1)) + bound ^ (p / (p + 1))) + bound ^ (p / (p + 1))) +
          bound ^ (p / (p + 1)) :=
        add_le_add (add_le_add (add_le_add (ENNReal.rpow_le_rpow hA hr)
          (ENNReal.rpow_le_rpow hB hr)) le_rfl) le_rfl
    _ = 4 * bound ^ (p / (p + 1)) := by ring

private lemma cube_collar_tendsto_zero {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (K_tot θ r : ℝ) (hθ : 0 < θ) (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ (4 : ℝ≥0∞) * ENNReal.ofReal (K_tot *
      (volume.real (openEuclideanCube c L \ openEuclideanCube c (L - 2 * δ))) ^ θ) ^ r)
      (𝓝[>] 0) (𝓝 0) := by
  have ht_real : Tendsto (fun δ : ℝ ↦
      K_tot * (volume.real (openEuclideanCube c L \ openEuclideanCube c (L - 2 * δ))) ^ θ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hθ.ne', mul_zero] using
      ((tendsto_openEuclideanCube_diff_volume_real c hL).rpow_const (Or.inr hθ.le)).const_mul K_tot
  have h0 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (K_tot *
      (volume.real (openEuclideanCube c L \ openEuclideanCube c (L - 2 * δ))) ^ θ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht_real
  have ht_enn : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (K_tot *
      (volume.real (openEuclideanCube c L \ openEuclideanCube c (L - 2 * δ))) ^ θ) ^ r)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hr] using
      (ENNReal.continuous_rpow_const (y := r)).tendsto 0 |>.comp h0
  simpa [mul_zero] using ENNReal.Tendsto.const_mul ht_enn (Or.inr (by norm_num))

private lemma delta_collar_limsup_bound
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (hp_pos : 0 < (d : ℝ) / τ)
    (T_Q P T_amb : Lp H₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp H₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {Q Qδ Cδ : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : MeasurableSet Q) (hQδ : MeasurableSet Qδ) (hCδ : MeasurableSet Cδ) (hsub : Qδ ⊆ Q)
    (hind1 : indicatorMulCLM (μ := volume) (F := H₁) Q hQ =
      indicatorMulCLM (μ := volume) (F := H₁) Qδ hQδ +
        indicatorMulCLM (μ := volume) (F := H₁) Cδ hCδ)
    (hind2 : indicatorMulCLM (μ := volume) (F := H₂) Q hQ =
      indicatorMulCLM (μ := volume) (F := H₂) Qδ hQδ +
        indicatorMulCLM (μ := volume) (F := H₂) Cδ hCδ)
    (hQP : indicatorMulCLM (F := H₂) Q hQ ∘L P = P)
    (hPQ : P ∘L indicatorMulCLM (F := H₁) Q hQ = P)
    (hT_Q : T_Q = indicatorMulCLM (F := H₂) Q hQ ∘L T_amb ∘L indicatorMulCLM (F := H₁) Q hQ)
    (hinterior_mem : (indicatorMulCLM (F := H₂) Qδ hQδ ∘L (T_amb - P) ∘L
      indicatorMulCLM (F := H₁) Qδ hQδ).MemWeakSchattenZero ((d : ℝ) / τ))
    {E_col : ℝ≥0∞}
    (h1 : (indicatorMulCLM (F := H₂) Cδ hCδ ∘L T_amb ∘L
      indicatorMulCLM (F := H₁) Q hQ).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col)
    (h2 : (indicatorMulCLM (F := H₂) Q hQ ∘L T_amb ∘L
      indicatorMulCLM (F := H₁) Cδ hCδ).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col)
    (h3 : (indicatorMulCLM (F := H₂) Cδ hCδ ∘L P).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col)
    (h4 : (P ∘L indicatorMulCLM (F := H₁) Cδ hCδ).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col) :
    (T_Q - P).limsupWeakSchattenENorm ((d : ℝ) / τ) ^ (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) ≤
      4 * E_col ^ (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) := by
  have hT_split' : T_Q - P =
      (indicatorMulCLM (F := H₂) Qδ hQδ ∘L (T_amb - P) ∘L indicatorMulCLM (F := H₁) Qδ hQδ) +
      (indicatorMulCLM (F := H₂) Cδ hCδ ∘L T_amb ∘L indicatorMulCLM (F := H₁) Q hQ +
        indicatorMulCLM (F := H₂) Qδ hQδ ∘L T_amb ∘L indicatorMulCLM (F := H₁) Cδ hCδ +
        -(indicatorMulCLM (F := H₂) Cδ hCδ ∘L P) +
        -(indicatorMulCLM (F := H₂) Qδ hQδ ∘L P ∘L indicatorMulCLM (F := H₁) Cδ hCδ)) := by
    rw [hT_Q]
    exact cube_split_eq T_amb P hind1 hind2 hQP hPQ
  have hdrop : (T_Q - P).limsupWeakSchattenENorm ((d : ℝ) / τ) =
      (indicatorMulCLM (F := H₂) Cδ hCδ ∘L T_amb ∘L indicatorMulCLM (F := H₁) Q hQ +
        indicatorMulCLM (F := H₂) Qδ hQδ ∘L T_amb ∘L indicatorMulCLM (F := H₁) Cδ hCδ +
        -(indicatorMulCLM (F := H₂) Cδ hCδ ∘L P) +
        -(indicatorMulCLM (F := H₂) Qδ hQδ ∘L P ∘L indicatorMulCLM (F := H₁) Cδ hCδ)
      ).limsupWeakSchattenENorm ((d : ℝ) / τ) := by
    rw [hT_split', add_comm]
    exact limsupWeakSchattenENorm_add_of_memWeakSchattenZero _ hinterior_mem
  have hQδ_sub : indicatorMulCLM (μ := volume) (F := H₂) Qδ hQδ ∘L
      indicatorMulCLM (μ := volume) (F := H₂) Q hQ =
      indicatorMulCLM (μ := volume) (F := H₂) Qδ hQδ :=
    indicatorMulCLM_comp_of_subset_left hQδ hQ hsub
  have hid : ‖indicatorMulCLM (μ := volume) (F := H₂) Qδ hQδ‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    exact norm_indicatorMulCLM_le hQδ
  have h2' : (indicatorMulCLM (F := H₂) Qδ hQδ ∘L T_amb ∘L
      indicatorMulCLM (F := H₁) Cδ hCδ).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col := by
    have hfac : indicatorMulCLM (F := H₂) Qδ hQδ ∘L T_amb ∘L indicatorMulCLM (F := H₁) Cδ hCδ =
        indicatorMulCLM (F := H₂) Qδ hQδ ∘L
          (indicatorMulCLM (F := H₂) Q hQ ∘L T_amb ∘L indicatorMulCLM (F := H₁) Cδ hCδ) := by
      conv_rhs => rw [← comp_assoc, hQδ_sub]
    rw [hfac]
    refine (weakSchattenENorm_comp_le_right hp_pos _ _).trans ?_
    exact ((mul_le_mul_of_nonneg_right hid zero_le).trans_eq
      (one_mul _)).trans h2
  have h3' :
      (-(indicatorMulCLM (F := H₂) Cδ hCδ ∘L P)).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col := by
    rwa [weakSchattenENorm_neg]
  have h4' : (-(indicatorMulCLM (F := H₂) Qδ hQδ ∘L P ∘L
      indicatorMulCLM (F := H₁) Cδ hCδ)).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col := by
    rw [weakSchattenENorm_neg]
    refine (weakSchattenENorm_comp_le_right hp_pos _ _).trans ?_
    exact ((mul_le_mul_of_nonneg_right hid zero_le).trans_eq (one_mul _)).trans h4
  rw [hdrop]
  exact four_term_limsup_rpow_le hp_pos _ _ _ _ h1 h2' h3' h4'

/-- **Step 1 (Cube interior-periodic equivalence):** on any open cube $Q = Q^\circ_{c, L}$
($L > 0$), the difference between $\mathbf{1}_Q \circ (B_0 \circ T_{b(2\pi \cdot)} \circ A_0)
\circ \mathbf{1}_Q$ and `periodicCubeOperatorCLM c hL M_lat hM_b` lies in
$\mathcal{S}_{d/\tau, \infty}^0$. -/
theorem memWeakSchattenZero_openEuclideanCube_sub_periodic_cutoffHomog
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [CompleteSpace M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [CompleteSpace M₂]
    {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (A₀ : H₁ →L[ℂ] M₁) (B₀ : M₂ →L[ℂ] H₂)
    (X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ)
    {C_b : ℝ} (hM_b : ∀ k : Fin d → ℤ,
      ‖B₀ ∘L cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀‖ ≤
        C_b) :
    let hQ := measurableSet_openEuclideanCube c L
    let Q := openEuclideanCube c L
    let hb_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
    let M_b := hb_lp.toLp (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))
    let M_lat := fun k : Fin d → ℤ ↦
      B₀ ∘L cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀
    (indicatorMulCLM (F := H₂) Q hQ ∘L
        (B₀.compLpL 2 volume ∘L operatorFourierMultiplierCLM M_b ∘L A₀.compLpL 2 volume) ∘L
        indicatorMulCLM (F := H₁) Q hQ -
      periodicCubeOperatorCLM c hL M_lat hM_b).MemWeakSchattenZero ((d : ℝ) / τ) := by
  intro hQ Q hb_lp M_b M_lat
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  let Φ_BA : (M₁ →L[ℂ] M₂) →L[ℂ] (H₁ →L[ℂ] H₂) :=
    (ContinuousLinearMap.compL ℂ H₁ M₂ H₂ B₀).comp
      ((ContinuousLinearMap.compL ℂ H₁ M₁ M₂).flip A₀)
  let M_Y : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := Φ_BA.compLp M_b
  let T_amb : Lp H₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp H₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    B₀.compLpL 2 volume ∘L operatorFourierMultiplierCLM M_b ∘L A₀.compLpL 2 volume
  have hT_eq : T_amb = operatorFourierMultiplierCLM M_Y := by
    dsimp [T_amb, M_Y, Φ_BA]
    rw [operatorFourierMultiplierCLM_comp_compLpL, compLpL_comp_operatorFourierMultiplierCLM]
    congr 1
  obtain ⟨M₀, hM₀_nn, hM₀_bd⟩ := exists_high_freq_cutoffHomogFreq_two_pi_le hτ X_inf hX_cd hX_hom
  have hΦ_norm : ‖Φ_BA‖ ≤ ‖B₀‖ * ‖A₀‖ := opNorm_le_bound _ (by positivity) fun T ↦ by
    simp only [Φ_BA, comp_apply, compL_apply, flip_apply]
    exact ((opNorm_comp_le B₀ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le T A₀)
      (norm_nonneg B₀))).trans_eq (by ring)
  have hMY_decay : ∀ᵐ η ∂volume, 1 ≤ ‖η‖ →
      ‖M_Y η‖ ≤ (‖B₀‖ * ‖A₀‖ * M₀) * ‖η‖ ^ (-τ) := by
    filter_upwards [Φ_BA.coeFn_compLp M_b, hb_lp.coeFn_toLp] with η h1 h2 hη1
    rw [h1, h2]
    calc ‖Φ_BA (cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))‖
        ≤ ‖Φ_BA‖ * ‖cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η)‖ := Φ_BA.le_opNorm _
      _ ≤ (‖B₀‖ * ‖A₀‖) * (M₀ * ‖η‖ ^ (-τ)) := mul_le_mul hΦ_norm (hM₀_bd η hη1)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  let P := periodicCubeOperatorCLM c hL M_lat hM_b
  let T_Q := indicatorMulCLM (F := H₂) Q hQ ∘L T_amb ∘L indicatorMulCLM (F := H₁) Q hQ
  obtain ⟨C_freq, hCf_nn, hCf_jap, _⟩ := exists_norm_cutoffHomogFreq_le hτ X_inf hX_cd hX_hom
  have hCb_nn : 0 ≤ C_b := (norm_nonneg _).trans (hM_b 0)
  have hM_hi : ∀ k : Fin d → ℤ, k ≠ 0 →
      ‖M_lat k‖ ≤ (‖B₀‖ * C_freq * (2 * Real.pi / L) ^ (-τ) * ‖A₀‖) *
        ‖intLatticePoint k‖ ^ (-τ) := fun k hk ↦ by
    have hk0 : intLatticePoint k ≠ 0 := by rwa [ne_eq, intLatticePoint_eq_zero_iff]
    have hsc_pos : 0 < 2 * Real.pi / L := div_pos Real.two_pi_pos hL
    have hjap : (1 + ‖(2 * Real.pi / L) • intLatticePoint k‖ ^ 2) ^ (-τ / 2) ≤
        (2 * Real.pi / L) ^ (-τ) * ‖intLatticePoint k‖ ^ (-τ) := by
      have hpos_sq : 0 < ‖(2 * Real.pi / L) • intLatticePoint k‖ ^ 2 :=
        sq_pos_of_pos (by rw [norm_smul, Real.norm_of_nonneg hsc_pos.le]; positivity)
      refine (Real.rpow_le_rpow_of_nonpos hpos_sq (by linarith) (by linarith : -τ / 2 ≤ 0)).trans_eq
        ?_
      rw [norm_smul, Real.norm_of_nonneg hsc_pos.le,
        ← Real.rpow_natCast (2 * Real.pi / L * ‖intLatticePoint k‖) 2,
        ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (-τ / 2) = -τ by push_cast; ring,
        Real.mul_rpow hsc_pos.le (norm_nonneg _)]
    calc ‖M_lat k‖ ≤ ‖B₀‖ * ‖cutoffHomogFreq X_inf hX_cd hX_hom
          ((2 * Real.pi / L) • intLatticePoint k)‖ * ‖A₀‖ :=
          ((opNorm_comp_le B₀ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ A₀)
            (norm_nonneg B₀))).trans_eq (by ring)
      _ ≤ ‖B₀‖ * (C_freq * (1 + ‖(2 * Real.pi / L) • intLatticePoint k‖ ^ 2) ^ (-τ / 2)) * ‖A₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCf_jap _) (norm_nonneg B₀))
            (norm_nonneg A₀)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hjap hCf_nn) (norm_nonneg B₀)) (norm_nonneg A₀) |>.trans_eq
            (by ring)
  obtain ⟨C_colL, hC_colL_pos, hC_colL⟩ :=
    exists_collar_weakSchattenENorm_indicator_operatorFourierMultiplierCLM_le
      (H₁ := H₁) (H₂ := H₂) hd hτ hQ (isBounded_openEuclideanCube c L)
  obtain ⟨C_colR, hC_colR_pos, hC_colR⟩ :=
    exists_right_collar_weakSchattenENorm_operatorFourierMultiplierCLM_le
      (H₁ := H₁) (H₂ := H₂) hd hτ hQ (isBounded_openEuclideanCube c L)
  obtain ⟨C_perL, hC_perL_pos, hC_perL⟩ :=
    exists_collar_weakSchattenENorm_periodicCubeOperatorCLM_le (H₁ := H₁) (H₂ := H₂) hd hτ c hL
  obtain ⟨C_perR, hC_perR_pos, hC_perR⟩ :=
    exists_right_collar_weakSchattenENorm_periodicCubeOperatorCLM_le
      (H₁ := H₁) (H₂ := H₂) hd hτ c hL
  let θ : ℝ := min (τ / 2) ((d : ℝ) / 4) / (d : ℝ)
  have hθ_pos : 0 < θ := div_pos (lt_min (by positivity) (by positivity)) hd_pos
  let M_per_const : ℝ := ‖B₀‖ * C_freq * (2 * Real.pi / L) ^ (-τ) * ‖A₀‖
  let K_amb : ℝ := ‖B₀‖ * ‖A₀‖ * M₀ * (1 + (1 : ℝ)⁻¹ ^ 2) ^ (τ / 2) +
    ‖M_Y‖ * (1 + (1 : ℝ) ^ 2) ^ (τ / 2)
  let K_tot : ℝ := C_colL * K_amb + C_colR * K_amb +
    C_perL * (C_b + M_per_const) + C_perR * (C_b + M_per_const)
  have hK_nn : 0 ≤ K_tot := by positivity
  have hr_pos : 0 < ((d : ℝ) / τ) / (((d : ℝ) / τ) + 1) := div_pos hp_pos (by linarith)
  have hP_ind : indicatorMulCLM (F := H₂) Q hQ ∘L P ∘L indicatorMulCLM (F := H₁) Q hQ = P :=
    indicatorMulCLM_comp_periodicCubeOperatorCLM_comp c hL M_lat hM_b
  have hQP : indicatorMulCLM (F := H₂) Q hQ ∘L P = P := by
    have hcomp := congrArg (indicatorMulCLM (F := H₂) Q hQ ∘L ·) hP_ind.symm
    rw [← comp_assoc, indicatorMulCLM_comp_self, hP_ind] at hcomp
    exact hcomp
  have hPQ : P ∘L indicatorMulCLM (F := H₁) Q hQ = P := by
    have hcomp := congrArg (· ∘L indicatorMulCLM (F := H₁) Q hQ) hP_ind.symm
    rw [comp_assoc, comp_assoc, indicatorMulCLM_comp_self, hP_ind] at hcomp
    exact hcomp
  have hδ_bd : ∀ δ ∈ Ioo 0 (L / 2),
      (T_Q - P).limsupWeakSchattenENorm ((d : ℝ) / τ) ^
        (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) ≤
      4 * ENNReal.ofReal (K_tot * (volume.real (Q \ openEuclideanCube c (L - 2 * δ))) ^ θ) ^
        (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) := fun δ hδ ↦ by
    let Qδ := openEuclideanCube c (L - 2 * δ)
    let Cδ := Q \ Qδ
    have hQδ : MeasurableSet Qδ := measurableSet_openEuclideanCube c (L - 2 * δ)
    have hCδ : MeasurableSet Cδ := hQ.diff hQδ
    have hsub : Qδ ⊆ Q := openEuclideanCube_mono c (by linarith [hδ.1])
    have hCδ_fin : volume Cδ ≠ ⊤ :=
      (measure_mono Set.sdiff_subset |>.trans_lt (volume_openEuclideanCube_lt_top c L)).ne
    have hind_split1 : indicatorMulCLM (μ := volume) (F := H₁) Q hQ =
        indicatorMulCLM (μ := volume) (F := H₁) Qδ hQδ +
          indicatorMulCLM (μ := volume) (F := H₁) Cδ hCδ := by
      rw [indicatorMulCLM_diff hQ hQδ hsub]; abel
    have hind_split2 : indicatorMulCLM (μ := volume) (F := H₂) Q hQ =
        indicatorMulCLM (μ := volume) (F := H₂) Qδ hQδ +
          indicatorMulCLM (μ := volume) (F := H₂) Cδ hCδ := by
      rw [indicatorMulCLM_diff hQ hQδ hsub]; abel
    have hinterior_mem : (indicatorMulCLM (F := H₂) Qδ hQδ ∘L (T_amb - P) ∘L
        indicatorMulCLM (F := H₁) Qδ hQδ).MemWeakSchattenZero ((d : ℝ) / τ) := by
      have hneg : (indicatorMulCLM (F := H₂) Qδ hQδ ∘L (P - T_amb) ∘L
          indicatorMulCLM (F := H₁) Qδ hQδ).MemWeakSchattenZero ((d : ℝ) / τ) :=
        memWeakSchattenZero_interior_sub_periodic_operatorHomog hd hτ c hL hδ.1
          (by linarith [hδ.2]) A₀ B₀ X_inf hX_cd hX_hom hM_b hp_pos
      exact memWeakSchattenZero_comp_sub_swap (indicatorMulCLM (F := H₂) Qδ hQδ) T_amb P
        (indicatorMulCLM (F := H₁) Qδ hQδ) hneg
    let volΘ := (volume.real Cδ) ^ θ
    let E_col := ENNReal.ofReal (K_tot * volΘ)
    have hKamb_nn : 0 ≤ K_amb := by positivity
    have h1 : (indicatorMulCLM (F := H₂) Cδ hCδ ∘L T_amb ∘L
        indicatorMulCLM (F := H₁) Q hQ).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col := by
      rw [hT_eq]
      refine (hC_colL hCδ hCδ_fin zero_lt_one (by positivity) M_Y hMY_decay).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hK_le : C_colL * (‖B₀‖ * ‖A₀‖ * M₀ * (1 + (1 : ℝ)⁻¹ ^ 2) ^ (τ / 2) +
          ‖M_Y‖ * (1 + (1 : ℝ) ^ 2) ^ (τ / 2)) ≤ K_tot := by
        change C_colL * K_amb ≤
          C_colL * K_amb + C_colR * K_amb + C_perL * (C_b + M_per_const) +
            C_perR * (C_b + M_per_const)
        linarith [mul_nonneg hC_colR_pos.le hKamb_nn,
          show 0 ≤ C_perL * (C_b + M_per_const) by positivity,
          show 0 ≤ C_perR * (C_b + M_per_const) by positivity]
      exact mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg measureReal_nonneg _)
    have h2 : (indicatorMulCLM (F := H₂) Q hQ ∘L T_amb ∘L
        indicatorMulCLM (F := H₁) Cδ hCδ).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col := by
      rw [hT_eq]
      refine (hC_colR hCδ hCδ_fin zero_lt_one (by positivity) M_Y hMY_decay).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hK_le : C_colR * (‖B₀‖ * ‖A₀‖ * M₀ * (1 + (1 : ℝ)⁻¹ ^ 2) ^ (τ / 2) +
          ‖M_Y‖ * (1 + (1 : ℝ) ^ 2) ^ (τ / 2)) ≤ K_tot := by
        change C_colR * K_amb ≤
          C_colL * K_amb + C_colR * K_amb + C_perL * (C_b + M_per_const) +
            C_perR * (C_b + M_per_const)
        linarith [mul_nonneg hC_colL_pos.le hKamb_nn,
          show 0 ≤ C_perL * (C_b + M_per_const) by positivity,
          show 0 ≤ C_perR * (C_b + M_per_const) by positivity]
      exact mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg measureReal_nonneg _)
    have h3 : (indicatorMulCLM (F := H₂) Cδ hCδ ∘L P).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col := by
      refine (hC_perL hCb_nn (by positivity) M_lat hM_b hM_hi hCδ hCδ_fin).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right
        (by dsimp [K_tot]; linarith [show 0 ≤ C_colL * K_amb by positivity,
          show 0 ≤ C_colR * K_amb by positivity,
          show 0 ≤ C_perR * (C_b + M_per_const) by positivity])
        (Real.rpow_nonneg measureReal_nonneg _)
    have h4 : (P ∘L indicatorMulCLM (F := H₁) Cδ hCδ).weakSchattenENorm ((d : ℝ) / τ) ≤ E_col := by
      refine (hC_perR hCb_nn (by positivity) M_lat hM_b hM_hi hCδ hCδ_fin).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right
        (by dsimp [K_tot]; linarith [show 0 ≤ C_colL * K_amb by positivity,
          show 0 ≤ C_colR * K_amb by positivity,
          show 0 ≤ C_perL * (C_b + M_per_const) by positivity])
        (Real.rpow_nonneg measureReal_nonneg _)
    exact delta_collar_limsup_bound hp_pos T_Q P T_amb hQ hQδ hCδ hsub
      hind_split1 hind_split2 hQP hPQ rfl hinterior_mem h1 h2 h3 h4
  have htend_rhs : Tendsto (fun δ : ℝ ↦
      (4 : ℝ≥0∞) * ENNReal.ofReal (K_tot *
        (volume.real (Q \ openEuclideanCube c (L - 2 * δ))) ^ θ) ^
        (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1))) (𝓝[>] 0) (𝓝 0) :=
    cube_collar_tendsto_zero c hL K_tot θ (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) hθ_pos hr_pos
  have hle_zero : (T_Q - P).limsupWeakSchattenENorm ((d : ℝ) / τ) ^
      (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) ≤ 0 :=
    ge_of_tendsto htend_rhs <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos hL)) fun δ hδ ↦ hδ_bd δ hδ
  refine ContinuousLinearMap.memWeakSchattenZero_iff.mpr ⟨hp_pos, ?_⟩
  rcases ENNReal.rpow_eq_zero_iff.mp (le_antisymm hle_zero zero_le) with ⟨h0, _⟩ | ⟨_, hy⟩
  · exact h0
  · exact absurd hy hr_pos.not_gt

/-- **Step 1 (Single-cube Weyl asymptotics):** $\mathbf{1}_Q \circ (B_0 \circ T_{b(2\pi \cdot)}
\circ A_0) \circ \mathbf{1}_Q \in \mathcal{S}_{d/\tau, \infty}$ with Weyl limit equal to
$\frac{L^d}{(2\pi)^d} \sum_j \mathrm{vol}\{\xi : a_j(B_0 X_\infty(\xi) A_0) > 1\}$. -/
theorem cubeAsymptotics_cutoffHomog
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [CompleteSpace M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [CompleteSpace M₂]
    {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (A₀ : H₁ →L[ℂ] M₁) (B₀ : M₂ →L[ℂ] H₂)
    (X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    let hQ := measurableSet_openEuclideanCube c L
    let Q := openEuclideanCube c L
    let hb_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
    let M_b := hb_lp.toLp (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))
    let T_Q := indicatorMulCLM (F := H₂) Q hQ ∘L
      (B₀.compLpL 2 volume ∘L operatorFourierMultiplierCLM M_b ∘L A₀.compLpL 2 volume) ∘L
      indicatorMulCLM (F := H₁) Q hQ
    T_Q.MemWeakSchatten ((d : ℝ) / τ) ∧
      T_Q.limsupWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) =
        L ^ d / (2 * Real.pi) ^ d * ∑ j : Fin (Module.finrank ℂ H₁),
          volume.real {ξ : EuclideanSpace ℝ (Fin d) |
            ((B₀ ∘L X_inf ξ ∘L A₀ : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1} ∧
      T_Q.liminfWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) =
        L ^ d / (2 * Real.pi) ^ d * ∑ j : Fin (Module.finrank ℂ H₁),
          volume.real {ξ : EuclideanSpace ℝ (Fin d) |
            ((B₀ ∘L X_inf ξ ∘L A₀ : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1} := by
  intro hQ Q hb_lp M_b T_Q
  obtain ⟨C_b, hM_b, hP_ws, hP_sup, hP_inf⟩ :=
    periodicCubeAsymptotics_cutoffHomog hτ c hL A₀ B₀ X_inf hX_cd hX_hom
  set P := periodicCubeOperatorCLM c hL
    (fun k ↦ B₀ ∘L cutoffHomogFreq X_inf hX_cd hX_hom
      ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀) hM_b
  have hdiff := memWeakSchattenZero_openEuclideanCube_sub_periodic_cutoffHomog
    hτ c hL A₀ B₀ X_inf hX_cd hX_hom hM_b
  have hT_eq : T_Q = P + (T_Q - P) := by abel
  refine ⟨hT_eq ▸ hP_ws.add hdiff.memWeakSchatten, ?_, ?_⟩
  · rw [hT_eq, limsupWeakSchatten_add_of_memWeakSchattenZero P hdiff, hP_sup]
  · rw [hT_eq, liminfWeakSchatten_add_of_memWeakSchattenZero P hdiff, hP_inf]

end SingleCubeStep1

section DisjointCubesStep2

/-- **Step 2 (Off-diagonal pseudolocality between disjoint open cubes):** if $Q_1, Q_2$ are
disjoint open cubes, then $\mathbf{1}_{Q_2} \circ (B_0 \circ T_{b(2\pi \cdot)} \circ A_0) \circ
\mathbf{1}_{Q_1} \in \mathcal{S}_{d/\tau, \infty}^0$. -/
theorem memWeakSchattenZero_offDiagonal_openEuclideanCube_cutoffHomog
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [CompleteSpace M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [CompleteSpace M₂]
    {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    (c₁ c₂ : EuclideanSpace ℝ (Fin d)) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hdisj : Disjoint (openEuclideanCube c₁ L₁) (openEuclideanCube c₂ L₂))
    (A₀ : H₁ →L[ℂ] M₁) (B₀ : M₂ →L[ℂ] H₂)
    (X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    let hQ₁ := measurableSet_openEuclideanCube c₁ L₁
    let hQ₂ := measurableSet_openEuclideanCube c₂ L₂
    let hb_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
    let M_b := hb_lp.toLp (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))
    (indicatorMulCLM (F := H₂) (openEuclideanCube c₂ L₂) hQ₂ ∘L
      (B₀.compLpL 2 volume ∘L operatorFourierMultiplierCLM M_b ∘L A₀.compLpL 2 volume) ∘L
      indicatorMulCLM (F := H₁) (openEuclideanCube c₁ L₁) hQ₁).MemWeakSchattenZero
      ((d : ℝ) / τ) := by
  intro hQ₁ hQ₂ hb_lp M_b
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  let Φ_BA : (M₁ →L[ℂ] M₂) →L[ℂ] (H₁ →L[ℂ] H₂) :=
    (ContinuousLinearMap.compL ℂ H₁ M₂ H₂ B₀).comp
      ((ContinuousLinearMap.compL ℂ H₁ M₁ M₂).flip A₀)
  let M_Y := Φ_BA.compLp M_b
  let T_amb := B₀.compLpL 2 volume ∘L operatorFourierMultiplierCLM M_b ∘L A₀.compLpL 2 volume
  have hT_eq : T_amb = operatorFourierMultiplierCLM M_Y := by
    dsimp [T_amb, M_Y, Φ_BA]
    rw [operatorFourierMultiplierCLM_comp_compLpL, compLpL_comp_operatorFourierMultiplierCLM]
    congr 1
  obtain ⟨M₀, _, hM₀_bd⟩ := exists_high_freq_cutoffHomogFreq_two_pi_le hτ X_inf hX_cd hX_hom
  have hΦ_norm : ‖Φ_BA‖ ≤ ‖B₀‖ * ‖A₀‖ := opNorm_le_bound _ (by positivity) fun T ↦ by
    simp only [Φ_BA, comp_apply, compL_apply, flip_apply]
    exact ((opNorm_comp_le B₀ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le T A₀)
      (norm_nonneg B₀))).trans_eq (by ring)
  have hMY_decay : ∀ᵐ η ∂volume, 1 ≤ ‖η‖ →
      ‖M_Y η‖ ≤ (‖B₀‖ * ‖A₀‖ * M₀) * ‖η‖ ^ (-τ) := by
    filter_upwards [Φ_BA.coeFn_compLp M_b, hb_lp.coeFn_toLp] with η h1 h2 hη1
    rw [h1, h2]
    calc ‖Φ_BA (cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))‖
        ≤ ‖Φ_BA‖ * ‖cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η)‖ := Φ_BA.le_opNorm _
      _ ≤ (‖B₀‖ * ‖A₀‖) * (M₀ * ‖η‖ ^ (-τ)) := mul_le_mul hΦ_norm (hM₀_bd η hη1)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_collar_weakSchattenENorm_indicator_operatorFourierMultiplierCLM_le
      (H₁ := H₁) (H₂ := H₂) hd hτ hQ₁ (isBounded_openEuclideanCube c₁ L₁)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_right_collar_weakSchattenENorm_operatorFourierMultiplierCLM_le
      (H₁ := H₁) (H₂ := H₂) hd hτ hQ₂ (isBounded_openEuclideanCube c₂ L₂)
  let T_off := indicatorMulCLM (F := H₂) (openEuclideanCube c₂ L₂) hQ₂ ∘L T_amb ∘L
    indicatorMulCLM (F := H₁) (openEuclideanCube c₁ L₁) hQ₁
  let S_int : ℝ → Lp H₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp H₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun δ ↦
    indicatorMulCLM (F := H₂) (openEuclideanCube c₂ (L₂ - 2 * δ))
      (measurableSet_openEuclideanCube c₂ (L₂ - 2 * δ)) ∘L T_amb ∘L
    indicatorMulCLM (F := H₁) (openEuclideanCube c₁ (L₁ - 2 * δ))
      (measurableSet_openEuclideanCube c₁ (L₁ - 2 * δ))
  have hS_zero : ∀ᶠ δ : ℝ in 𝓝[>] 0, (S_int δ).MemWeakSchattenZero ((d : ℝ) / τ) := by
    let Y_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂ := fun ξ ↦ Φ_BA (X_inf ξ)
    have hY_cd : ContDiffOn ℝ ∞ Y_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ :=
      (Φ_BA.restrictScalars ℝ).contDiff.comp_contDiffOn hX_cd
    have hY_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, Y_inf (t • ξ) = t ^ (-τ) • Y_inf ξ :=
      fun t ht ξ hξ ↦ by
        simp only [Y_inf, hX_hom t ht ξ hξ, ContinuousLinearMap.map_smul_of_tower]
    let X_Y : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂ :=
      fun ξ ↦ Φ_BA (cutoffHomogFreq X_inf hX_cd hX_hom ξ)
    have hXY_lp : MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ X_Y ((2 * Real.pi) • η)) ∞ volume :=
      (Lp.memLp M_Y).ae_eq (by
        filter_upwards [Φ_BA.coeFn_compLp M_b, hb_lp.coeFn_toLp] with η h1 h2
        rw [h1, h2])
    have hMY_eq_lp : M_Y = hXY_lp.toLp (fun η ↦ X_Y ((2 * Real.pi) • η)) := by
      refine Lp.ext ?_
      filter_upwards [Φ_BA.coeFn_compLp M_b, hb_lp.coeFn_toLp, hXY_lp.coeFn_toLp] with
        η h1 h2 h3
      rw [h1, h2, h3]
    have hXY_asymp : Tendsto (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖X_Y ξ - Y_inf ξ‖ * ‖ξ‖ ^ τ)
        (Bornology.cobounded _) (𝓝 0) := by
      have hcb : ∀ᶠ ξ : EuclideanSpace ℝ (Fin d) in Bornology.cobounded _,
          ‖X_Y ξ - Y_inf ξ‖ * ‖ξ‖ ^ τ = 0 := by
        rw [Filter.hasBasis_cobounded_norm.eventually_iff]
        refine ⟨2, trivial, fun ξ hξ ↦ ?_⟩
        dsimp only [X_Y, Y_inf]
        simp [cutoffHomogFreq_of_two_le_norm X_inf hX_cd hX_hom hξ]
      exact tendsto_const_nhds.congr' (hcb.mono fun _ h ↦ h.symm)
    let hbY_lp := memLp_cutoffHomogFreq_two_pi hτ Y_inf hY_cd hY_hom
    let M_Y' := hbY_lp.toLp (fun η ↦ cutoffHomogFreq Y_inf hY_cd hY_hom ((2 * Real.pi) • η))
    filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min hL₁ hL₂))] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hcl₁ : closure (openEuclideanCube c₁ (L₁ - 2 * δ)) ⊆ openEuclideanCube c₁ L₁ :=
      (closure_minimal (openEuclideanCube_subset_euclideanCube c₁ (L₁ - 2 * δ))
        (isCompact_euclideanCube c₁ (L₁ - 2 * δ)).isClosed).trans fun x hx ↦
        mem_openEuclideanCube.mpr fun i ↦ (mem_euclideanCube.mp hx i).trans_lt (by linarith)
    have hcl₂ : closure (openEuclideanCube c₂ (L₂ - 2 * δ)) ⊆ openEuclideanCube c₂ L₂ :=
      (closure_minimal (openEuclideanCube_subset_euclideanCube c₂ (L₂ - 2 * δ))
        (isCompact_euclideanCube c₂ (L₂ - 2 * δ)).isClosed).trans fun x hx ↦
        mem_openEuclideanCube.mpr fun i ↦ (mem_euclideanCube.mp hx i).trans_lt (by linarith)
    have hdisj_cl : Disjoint (closure (openEuclideanCube c₂ (L₂ - 2 * δ)))
        (closure (openEuclideanCube c₁ (L₁ - 2 * δ))) :=
      (hdisj.symm.mono hcl₂ hcl₁)
    have hM_Y_zero := memWeakSchattenZero_offDiagonal_operatorHomog hd hτ Y_inf hY_cd hY_hom
      (measurableSet_openEuclideanCube c₂ (L₂ - 2 * δ))
      (isBounded_openEuclideanCube c₂ (L₂ - 2 * δ))
      (measurableSet_openEuclideanCube c₁ (L₁ - 2 * δ))
      (isBounded_openEuclideanCube c₁ (L₁ - 2 * δ)) hdisj_cl hp_pos
    have hM_sub_zero := memWeakSchattenZero_indicator_sub_cutoffHomogFreq hd hτ
      (measurableSet_openEuclideanCube c₂ (L₂ - 2 * δ))
      (isBounded_openEuclideanCube c₂ (L₂ - 2 * δ)) hXY_lp hY_cd hY_hom hXY_asymp
    have hsplit_S : S_int δ =
        (indicatorMulCLM (F := H₂) (openEuclideanCube c₂ (L₂ - 2 * δ))
            (measurableSet_openEuclideanCube c₂ (L₂ - 2 * δ)) ∘L
          operatorFourierMultiplierCLM M_Y' ∘L
          indicatorMulCLM (F := H₁) (openEuclideanCube c₁ (L₁ - 2 * δ))
            (measurableSet_openEuclideanCube c₁ (L₁ - 2 * δ))) +
        ContinuousLinearMap.id ℂ _ ∘L
          (indicatorMulCLM (F := H₂) (openEuclideanCube c₂ (L₂ - 2 * δ))
              (measurableSet_openEuclideanCube c₂ (L₂ - 2 * δ)) ∘L
            (operatorFourierMultiplierCLM (hXY_lp.toLp (fun η ↦ X_Y ((2 * Real.pi) • η))) -
              operatorFourierMultiplierCLM M_Y')) ∘L
          indicatorMulCLM (F := H₁) (openEuclideanCube c₁ (L₁ - 2 * δ))
            (measurableSet_openEuclideanCube c₁ (L₁ - 2 * δ)) := by
      dsimp only [S_int]
      rw [hT_eq, hMY_eq_lp]
      simp only [comp_sub, sub_comp, comp_assoc, ContinuousLinearMap.id_comp]
      abel
    rw [hsplit_S]
    exact hM_Y_zero.add (hM_sub_zero.comp_comp _ _)
  let θ : ℝ := min (τ / 2) ((d : ℝ) / 4) / (d : ℝ)
  have hθ_pos : 0 < θ := div_pos (lt_min (by positivity) (by positivity)) hd_pos
  let K_amb : ℝ := ‖B₀‖ * ‖A₀‖ * M₀ * (1 + (1 : ℝ)⁻¹ ^ 2) ^ (τ / 2) +
    ‖M_Y‖ * (1 + (1 : ℝ) ^ 2) ^ (τ / 2)
  have hr_pos : 0 < ((d : ℝ) / τ) / (((d : ℝ) / τ) + 1) := div_pos hp_pos (by linarith)
  have htend_err : Tendsto (fun δ : ℝ ↦ (T_off - S_int δ).weakSchattenENorm ((d : ℝ) / τ))
      (𝓝[>] 0) (𝓝 0) := by
    have hbd : ∀ᶠ δ : ℝ in 𝓝[>] 0, (T_off - S_int δ).weakSchattenENorm ((d : ℝ) / τ) ≤
        (ENNReal.ofReal (C₁ * K_amb *
            (volume.real (openEuclideanCube c₂ L₂ \ openEuclideanCube c₂ (L₂ - 2 * δ))) ^ θ) ^
            (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) +
          ENNReal.ofReal (C₂ * K_amb *
            (volume.real (openEuclideanCube c₁ L₁ \ openEuclideanCube c₁ (L₁ - 2 * δ))) ^ θ) ^
            (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1))) ^
          ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ)) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min hL₁ hL₂))] with δ hδ
      let C₁δ := openEuclideanCube c₁ L₁ \ openEuclideanCube c₁ (L₁ - 2 * δ)
      let C₂δ := openEuclideanCube c₂ L₂ \ openEuclideanCube c₂ (L₂ - 2 * δ)
      have hQ₁δ := measurableSet_openEuclideanCube c₁ (L₁ - 2 * δ)
      have hQ₂δ := measurableSet_openEuclideanCube c₂ (L₂ - 2 * δ)
      have hC₁δ : MeasurableSet C₁δ := hQ₁.diff hQ₁δ
      have hC₂δ : MeasurableSet C₂δ := hQ₂.diff hQ₂δ
      have hsub₁ : openEuclideanCube c₁ (L₁ - 2 * δ) ⊆ openEuclideanCube c₁ L₁ :=
        openEuclideanCube_mono c₁ (by linarith [hδ.1])
      have hsub₂ : openEuclideanCube c₂ (L₂ - 2 * δ) ⊆ openEuclideanCube c₂ L₂ :=
        openEuclideanCube_mono c₂ (by linarith [hδ.1])
      have hsplit1 : indicatorMulCLM (μ := volume) (F := H₁) (openEuclideanCube c₁ L₁) hQ₁ =
          indicatorMulCLM (μ := volume) (F := H₁) (openEuclideanCube c₁ (L₁ - 2 * δ)) hQ₁δ +
            indicatorMulCLM (μ := volume) (F := H₁) C₁δ hC₁δ := by
        rw [indicatorMulCLM_diff hQ₁ hQ₁δ hsub₁]; abel
      have hsplit2 : indicatorMulCLM (μ := volume) (F := H₂) (openEuclideanCube c₂ L₂) hQ₂ =
          indicatorMulCLM (μ := volume) (F := H₂) (openEuclideanCube c₂ (L₂ - 2 * δ)) hQ₂δ +
            indicatorMulCLM (μ := volume) (F := H₂) C₂δ hC₂δ := by
        rw [indicatorMulCLM_diff hQ₂ hQ₂δ hsub₂]; abel
      have hdiff_eq : T_off - S_int δ =
          indicatorMulCLM (F := H₂) C₂δ hC₂δ ∘L T_amb ∘L
            indicatorMulCLM (F := H₁) (openEuclideanCube c₁ L₁) hQ₁ +
          indicatorMulCLM (F := H₂) (openEuclideanCube c₂ (L₂ - 2 * δ)) hQ₂δ ∘L T_amb ∘L
            indicatorMulCLM (F := H₁) C₁δ hC₁δ := by
        dsimp only [T_off, S_int]
        rw [hsplit2, add_comp, hsplit1]
        simp only [comp_add]
        abel
      have h1 : (indicatorMulCLM (F := H₂) C₂δ hC₂δ ∘L T_amb ∘L
          indicatorMulCLM (F := H₁) (openEuclideanCube c₁ L₁) hQ₁).weakSchattenENorm
            ((d : ℝ) / τ) ≤ ENNReal.ofReal (C₁ * K_amb * (volume.real C₂δ) ^ θ) := by
        rw [hT_eq]
        exact hC₁ hC₂δ (measure_mono Set.sdiff_subset |>.trans_lt
          (volume_openEuclideanCube_lt_top c₂ L₂)).ne zero_lt_one (by positivity) M_Y hMY_decay
      have h2 : (indicatorMulCLM (F := H₂) (openEuclideanCube c₂ (L₂ - 2 * δ)) hQ₂δ ∘L T_amb ∘L
          indicatorMulCLM (F := H₁) C₁δ hC₁δ).weakSchattenENorm ((d : ℝ) / τ) ≤
            ENNReal.ofReal (C₂ * K_amb * (volume.real C₁δ) ^ θ) := by
        have hfac : indicatorMulCLM (F := H₂) (openEuclideanCube c₂ (L₂ - 2 * δ)) hQ₂δ ∘L T_amb ∘L
              indicatorMulCLM (F := H₁) C₁δ hC₁δ =
            indicatorMulCLM (F := H₂) (openEuclideanCube c₂ (L₂ - 2 * δ)) hQ₂δ ∘L
              (indicatorMulCLM (F := H₂) (openEuclideanCube c₂ L₂) hQ₂ ∘L
                operatorFourierMultiplierCLM M_Y ∘L indicatorMulCLM (F := H₁) C₁δ hC₁δ) := by
          conv_lhs =>
            rw [← indicatorMulCLM_comp_of_subset_left hQ₂δ hQ₂ hsub₂, hT_eq, comp_assoc]
        rw [hfac]
        refine (weakSchattenENorm_comp_le_right hp_pos _ _).trans ?_
        have hid : ‖indicatorMulCLM (μ := volume) (F := H₂)
            (openEuclideanCube c₂ (L₂ - 2 * δ)) hQ₂δ‖ₑ ≤ 1 := by
          rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
            coe_nnNorm]
          exact norm_indicatorMulCLM_le hQ₂δ
        exact ((mul_le_mul_of_nonneg_right hid zero_le).trans_eq (one_mul _)).trans
          (hC₂ hC₁δ (measure_mono Set.sdiff_subset |>.trans_lt
            (volume_openEuclideanCube_lt_top c₁ L₁)).ne zero_lt_one (by positivity) M_Y hMY_decay)
      rw [hdiff_eq]
      have hsum_rpow := (weakSchattenENorm_add_rpow_le hp_pos _ _).trans
        (add_le_add (ENNReal.rpow_le_rpow h1 hr_pos.le) (ENNReal.rpow_le_rpow h2 hr_pos.le))
      have hinv := ENNReal.rpow_le_rpow hsum_rpow
        (div_nonneg (show 0 ≤ (d : ℝ) / τ + 1 by positivity) hp_pos.le)
      have hexp1 : ((d : ℝ) / τ) / (((d : ℝ) / τ) + 1) * ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ)) =
          1 := by
        field_simp [hp_pos.ne']
      rwa [← ENNReal.rpow_mul, hexp1, ENNReal.rpow_one] at hinv
    have hinv_pos : 0 < (((d : ℝ) / τ) + 1) / ((d : ℝ) / τ) := div_pos (by linarith) hp_pos
    have ht1 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (C₁ * K_amb *
        (volume.real (openEuclideanCube c₂ L₂ \ openEuclideanCube c₂ (L₂ - 2 * δ))) ^ θ) ^
        (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1))) (𝓝[>] 0) (𝓝 0) := by
      have ht_r : Tendsto (fun δ : ℝ ↦ C₁ * K_amb *
          (volume.real (openEuclideanCube c₂ L₂ \ openEuclideanCube c₂ (L₂ - 2 * δ))) ^ θ)
          (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hθ_pos.ne', mul_zero] using
          ((tendsto_openEuclideanCube_diff_volume_real c₂ hL₂).rpow_const
            (Or.inr hθ_pos.le)).const_mul (C₁ * K_amb)
      have h0 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (C₁ * K_amb *
          (volume.real (openEuclideanCube c₂ L₂ \ openEuclideanCube c₂ (L₂ - 2 * δ))) ^ θ))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp ht_r
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hr_pos] using
        (ENNReal.continuous_rpow_const (y := ((d : ℝ) / τ) / (((d : ℝ) / τ) + 1))).tendsto 0
          |>.comp h0
    have ht2 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (C₂ * K_amb *
        (volume.real (openEuclideanCube c₁ L₁ \ openEuclideanCube c₁ (L₁ - 2 * δ))) ^ θ) ^
        (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1))) (𝓝[>] 0) (𝓝 0) := by
      have ht_r : Tendsto (fun δ : ℝ ↦ C₂ * K_amb *
          (volume.real (openEuclideanCube c₁ L₁ \ openEuclideanCube c₁ (L₁ - 2 * δ))) ^ θ)
          (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hθ_pos.ne', mul_zero] using
          ((tendsto_openEuclideanCube_diff_volume_real c₁ hL₁).rpow_const
            (Or.inr hθ_pos.le)).const_mul (C₂ * K_amb)
      have h0 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (C₂ * K_amb *
          (volume.real (openEuclideanCube c₁ L₁ \ openEuclideanCube c₁ (L₁ - 2 * δ))) ^ θ))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp ht_r
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hr_pos] using
        (ENNReal.continuous_rpow_const (y := ((d : ℝ) / τ) / (((d : ℝ) / τ) + 1))).tendsto 0
          |>.comp h0
    have ht_tot : Tendsto (fun δ : ℝ ↦
        (ENNReal.ofReal (C₁ * K_amb *
            (volume.real (openEuclideanCube c₂ L₂ \ openEuclideanCube c₂ (L₂ - 2 * δ))) ^ θ) ^
            (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) +
          ENNReal.ofReal (C₂ * K_amb *
            (volume.real (openEuclideanCube c₁ L₁ \ openEuclideanCube c₁ (L₁ - 2 * δ))) ^ θ) ^
            (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1))) ^
          ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ))) (𝓝[>] 0) (𝓝 0) := by
      have ht12 : Tendsto (fun δ : ℝ ↦
          ENNReal.ofReal (C₁ * K_amb *
              (volume.real (openEuclideanCube c₂ L₂ \ openEuclideanCube c₂ (L₂ - 2 * δ))) ^ θ) ^
              (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) +
            ENNReal.ofReal (C₂ * K_amb *
              (volume.real (openEuclideanCube c₁ L₁ \ openEuclideanCube c₁ (L₁ - 2 * δ))) ^ θ) ^
              (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [add_zero] using ht1.add ht2
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hinv_pos] using
        (ENNReal.continuous_rpow_const (y := (((d : ℝ) / τ) + 1) / ((d : ℝ) / τ))).tendsto 0
          |>.comp ht12
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_tot
      (.of_forall fun _ ↦ zero_le) hbd
  exact MemWeakSchattenZero.of_tendsto_weakSchattenENorm hp_pos hS_zero htend_err

private lemma disjointCubes_sum_split {ι H₁ H₂ M₁ M₂ : Type*} [DecidableEq ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂]
    {d : ℕ} (I : Finset ι) (c : ι → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (A₀ : ι → H₁ →L[ℂ] M₁) (B₀ : ι → M₂ →L[ℂ] H₂)
    (T_b : Lp M₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp M₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let blk : ι → ι → Lp H₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp H₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun α β ↦
      indicatorMulCLM (F := H₂) (openEuclideanCube (c β) L)
          (measurableSet_openEuclideanCube (c β) L) ∘L
        ((B₀ β).compLpL 2 volume ∘L T_b ∘L (A₀ α).compLpL 2 volume) ∘L
        indicatorMulCLM (F := H₁) (openEuclideanCube (c α) L)
          (measurableSet_openEuclideanCube (c α) L)
    ((∑ β ∈ I, indicatorMulCLM (F := H₂) (openEuclideanCube (c β) L)
        (measurableSet_openEuclideanCube (c β) L) ∘L (B₀ β).compLpL 2 volume) ∘L
      T_b ∘L
      (∑ α ∈ I, (A₀ α).compLpL 2 volume ∘L indicatorMulCLM (F := H₁) (openEuclideanCube (c α) L)
        (measurableSet_openEuclideanCube (c α) L))) =
      (∑ α ∈ I, blk α α) + ∑ p ∈ (I ×ˢ I).filter (fun p ↦ p.1 ≠ p.2), blk p.1 p.2 := by
  intro blk
  have h1 : (∑ β ∈ I, indicatorMulCLM (F := H₂) (openEuclideanCube (c β) L)
        (measurableSet_openEuclideanCube (c β) L) ∘L (B₀ β).compLpL 2 volume) ∘L
      T_b ∘L
      (∑ α ∈ I, (A₀ α).compLpL 2 volume ∘L indicatorMulCLM (F := H₁) (openEuclideanCube (c α) L)
        (measurableSet_openEuclideanCube (c α) L)) =
      ∑ α ∈ I, ∑ β ∈ I, blk α β := by
    ext1 u
    simp only [blk, comp_apply, sum_apply, map_sum]
  rw [h1, ← Finset.sum_product']
  have hpart := Finset.sum_filter_add_sum_filter_not (I ×ˢ I) (fun p : ι × ι ↦ p.1 = p.2)
    (fun p ↦ blk p.1 p.2)
  have hdiag : ∑ p ∈ (I ×ˢ I).filter (fun p : ι × ι ↦ p.1 = p.2), blk p.1 p.2 =
      ∑ α ∈ I, blk α α := by
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h12 ↦ Prod.ext h12
        ((Finset.mem_filter.mp hp₁).2.symm.trans (h12.trans (Finset.mem_filter.mp hp₂).2)))
      (fun α hα ↦ ⟨(α, α), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hα, hα⟩, rfl⟩, rfl⟩)
      fun p hp ↦ by simp only [(Finset.mem_filter.mp hp).2]
  rw [← hpart, hdiag]

private lemma adjoint_triple_comp_eq_zero_left {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (X₁ : E →L[ℂ] E) (Y₁ : E →L[ℂ] F) (I₁ I₂ : F →L[ℂ] F)
    (Y₂ : E →L[ℂ] F) (X₂ : E →L[ℂ] E) (hI : I₁† ∘L I₂ = 0) :
    (I₁ ∘L Y₁ ∘L X₁)† ∘L (I₂ ∘L Y₂ ∘L X₂) = 0 := by
  calc (I₁ ∘L Y₁ ∘L X₁)† ∘L (I₂ ∘L Y₂ ∘L X₂)
      = X₁† ∘L Y₁† ∘L (I₁† ∘L I₂) ∘L Y₂ ∘L X₂ := by simp only [adjoint_comp, comp_assoc]
    _ = 0 := by rw [hI]; simp only [zero_comp, comp_zero]

private lemma triple_comp_adjoint_eq_zero_right {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (X₁ : E →L[ℂ] E) (Y₁ : E →L[ℂ] F) (I₁ I₂ : F →L[ℂ] F)
    (Y₂ : E →L[ℂ] F) (X₂ : E →L[ℂ] E) (hX : X₁ ∘L X₂† = 0) :
    (I₁ ∘L Y₁ ∘L X₁) ∘L (I₂ ∘L Y₂ ∘L X₂)† = 0 := by
  calc (I₁ ∘L Y₁ ∘L X₁) ∘L (I₂ ∘L Y₂ ∘L X₂)†
      = I₁ ∘L Y₁ ∘L (X₁ ∘L X₂†) ∘L Y₂† ∘L I₂† := by simp only [adjoint_comp, comp_assoc]
    _ = 0 := by rw [hX]; simp only [zero_comp, comp_zero]

/-- **Step 2 (Finite pairwise-disjoint cubes):** for a finite pairwise-disjoint family of open
cubes $\{Q^\circ_{c_\alpha, L}\}_{\alpha \in I}$ and constant coefficient operators
$A_\alpha, B_\alpha$, the full double sum agrees with the diagonal sum modulo
$\mathcal{S}_{d/\tau, \infty}^0$ and has matching Weyl limits equal to the sum across
$\alpha \in I$. -/
theorem disjointCubesAsymptotics_cutoffHomog
    {ι H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [CompleteSpace M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [CompleteSpace M₂]
    {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    (I : Finset ι) (c : ι → EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hdisj : (I : Set ι).PairwiseDisjoint fun α ↦ openEuclideanCube (c α) L)
    (A₀ : ι → H₁ →L[ℂ] M₁) (B₀ : ι → M₂ →L[ℂ] H₂)
    (X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    let hb_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
    let T_b := operatorFourierMultiplierCLM
      (hb_lp.toLp (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η)))
    let T_tot := (∑ β ∈ I, indicatorMulCLM (F := H₂) (openEuclideanCube (c β) L)
        (measurableSet_openEuclideanCube (c β) L) ∘L (B₀ β).compLpL 2 volume) ∘L
      T_b ∘L
      (∑ α ∈ I, (A₀ α).compLpL 2 volume ∘L indicatorMulCLM (F := H₁) (openEuclideanCube (c α) L)
        (measurableSet_openEuclideanCube (c α) L))
    T_tot.MemWeakSchatten ((d : ℝ) / τ) ∧
      T_tot.limsupWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) =
        ∑ α ∈ I, L ^ d / (2 * Real.pi) ^ d * ∑ j : Fin (Module.finrank ℂ H₁),
          volume.real {ξ : EuclideanSpace ℝ (Fin d) |
            ((B₀ α ∘L X_inf ξ ∘L A₀ α : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1} ∧
      T_tot.liminfWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) =
        ∑ α ∈ I, L ^ d / (2 * Real.pi) ^ d * ∑ j : Fin (Module.finrank ℂ H₁),
          volume.real {ξ : EuclideanSpace ℝ (Fin d) |
            ((B₀ α ∘L X_inf ξ ∘L A₀ α : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1} := by
  classical
  intro hb_lp T_b T_tot
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  let blk : ι → ι → Lp H₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp H₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun α β ↦
    indicatorMulCLM (F := H₂) (openEuclideanCube (c β) L)
        (measurableSet_openEuclideanCube (c β) L) ∘L
      ((B₀ β).compLpL 2 volume ∘L T_b ∘L (A₀ α).compLpL 2 volume) ∘L
      indicatorMulCLM (F := H₁) (openEuclideanCube (c α) L)
        (measurableSet_openEuclideanCube (c α) L)
  have hsplit : T_tot = (∑ α ∈ I, blk α α) +
      ∑ p ∈ (I ×ˢ I).filter (fun p ↦ p.1 ≠ p.2), blk p.1 p.2 :=
    disjointCubes_sum_split I c L A₀ B₀ T_b
  have hoff_zero : (∑ p ∈ (I ×ˢ I).filter (fun p ↦ p.1 ≠ p.2), blk p.1 p.2).MemWeakSchattenZero
      ((d : ℝ) / τ) := by
    refine ContinuousLinearMap.MemWeakSchattenZero.sum hp_pos fun ⟨α, β⟩ hmem ↦ ?_
    have hp_mem := Finset.mem_filter.mp hmem
    have hα : α ∈ I := (Finset.mem_product.mp hp_mem.1).1
    have hβ : β ∈ I := (Finset.mem_product.mp hp_mem.1).2
    exact memWeakSchattenZero_offDiagonal_openEuclideanCube_cutoffHomog hτ (c α) (c β) hL hL
      (hdisj hα hβ hp_mem.2) (A₀ α) (B₀ β) X_inf hX_cd hX_hom
  have hdiag_range : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (blk i i)† ∘L blk j j = 0 :=
    fun i hi j hj hij ↦ adjoint_triple_comp_eq_zero_left _ _ _ _ _ _ (by
      rw [adjoint_indicatorMulCLM]
      exact indicatorMulCLM_comp_of_disjoint (μ := volume) (F := H₂)
        (measurableSet_openEuclideanCube (c i) L)
        (measurableSet_openEuclideanCube (c j) L) (hdisj hi hj hij))
  have hdiag_dom : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → blk i i ∘L (blk j j)† = 0 :=
    fun i hi j hj hij ↦ triple_comp_adjoint_eq_zero_right _ _ _ _ _ _ (by
      rw [adjoint_indicatorMulCLM]
      exact indicatorMulCLM_comp_of_disjoint (μ := volume) (F := H₁)
        (measurableSet_openEuclideanCube (c i) L)
        (measurableSet_openEuclideanCube (c j) L) (hdisj hi hj hij))
  let L_val : ι → ℝ := fun α ↦ L ^ d / (2 * Real.pi) ^ d * ∑ j : Fin (Module.finrank ℂ H₁),
    volume.real {ξ : EuclideanSpace ℝ (Fin d) |
      ((B₀ α ∘L X_inf ξ ∘L A₀ α : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1}
  have hL_nn : ∀ α ∈ I, 0 ≤ L_val α := fun α _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have hcube := fun α (_ : α ∈ I) ↦ cubeAsymptotics_cutoffHomog hτ (c α) hL (A₀ α) (B₀ α)
    X_inf hX_cd hX_hom
  obtain ⟨hD_mem, hD_sup, hD_inf⟩ :=
    ContinuousLinearMap.tendsto_asymptotic_sum_of_pairwise_orthogonal I hp_pos
      (fun α ↦ blk α α) L_val hL_nn hdiag_range hdiag_dom
      (fun α hα ↦ (hcube α hα).1) (fun α hα ↦ (hcube α hα).2.1) (fun α hα ↦ (hcube α hα).2.2)
  rw [hsplit]
  refine ⟨hD_mem.add hoff_zero.memWeakSchatten, ?_, ?_⟩
  · rw [limsupWeakSchatten_add_of_memWeakSchattenZero _ hoff_zero, hD_sup]
  · rw [liminfWeakSchatten_add_of_memWeakSchattenZero _ hoff_zero, hD_inf]

end DisjointCubesStep2


end MeasureTheory.Lp

end
